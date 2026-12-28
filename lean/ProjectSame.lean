-- SPDX-License-Identifier: Apache-2.0
import Projection

namespace Dual

-- Layout changes the PC and inactive envelopes overwrite dead temporaries.
-- All other live inputs, flags and externally visible state must agree.
structure LiveEq (live : List Nat) (s t : State) : Prop where
  storage : t.storage = s.storage
  flags : t.flags = s.flags
  regs : ∀ r ∈ live, t.reg r = s.reg r

inductive PayloadStep (env : Kernel) : ISA → Packet → State → State → Prop where
  | x {p : Packet} {op s t} (family : p.family = "X") (decode : X64.Decodes (payload p) op)
    (eval : X64.eval env op ((State.advance s (xPadding p)).advance (payload p).length) = some t)
    (fall : t.pc = (s.advance (xPadding p)).pc + (payload p).length) :
    PayloadStep env .amd64 p s (t.advance 1)
  | arm {a b c d op s t} (decode : A64.decodeWord a b c d = some op)
    (eval : A64.eval env op (wrapper s) = some t) (fall : t.pc = s.pc+8) :
    PayloadStep env .arm64 (.arm a b c d) s t

variable {a : ISA} {env : Kernel} {p : Packet} {s t u : State} {live out : List Nat} {ps : Code}

theorem PayloadStep.family (h : PayloadStep env a p s t) :
    p.family = (if a.arm then "A" else "X") := by
  cases h with
  | x family => exact family
  | arm => rfl

theorem PayloadStep.straight (h : PayloadStep env a p s t) (ha : s.pc%4 = 0) :
    ∃ n, Straight (a.machine env) n s p.bytes t := by
  cases h with
  | x family decode eval fall =>
    refine ⟨xPadding p + 2,?_,?_⟩
    · rw [x_shape p family]; simp only [State.advance,List.length_append,List.length_replicate,
        List.length_cons,List.length_nil,fall,Nat.add_assoc]
    · intro rom atPC
      obtain ⟨lead,head,tail⟩ := x_view_X env family atPC decode
      rw [← fall] at tail
      exact steps_append lead (.next (head.trans eval) (.next (xnop env tail) (.refl _)))
  | arm decode eval fall => exact ⟨2,arm_straight env s ha _ _ _ _ _ _ decode eval fall⟩

-- Each retained instruction is relocatable on its live inputs. This excludes
-- branches, PC materialization and reads of discarded scratch values. There
-- is no premise about execution of a projected packet sequence.
inductive StraightLine (a : ISA) (env : Kernel) :
    List Nat → State → Code → List Nat → State → Prop where
  | done (live s) : StraightLine a env live s [] live s
  | emit {live mid out s u t p ps}
    (step : PayloadStep env a p s u)
    (locality : ∀ x, LiveEq live s x → ∃ y, PayloadStep env a p x y ∧
      y.reg a.fp = x.reg a.fp ∧ y.reg a.sp = x.reg a.sp ∧ LiveEq mid u y)
    (rest : StraightLine a env mid u ps out t) : StraightLine a env live s (p::ps) out t
  | skip {live out s t p ps} (other : Packet.family p = (if a.arm then "X" else "A"))
    (safe : a = .arm64 → accepts [29,31] p = true)
    (dead : ∀ r ∈ live, if a.arm then r ∉ incidental p else r ≠ 10)
    (rest : StraightLine a env live s ps out t) : StraightLine a env live s (p::ps) out t

theorem StraightLine.execute (h : StraightLine a env live s ps out t) (b : Bool)
    (ha : u.pc%4 = 0) (init : LiveEq live s u) :
    ∃ v, CodePath a b env u ps v ∧ LiveEq out t v := by
  induction h generalizing u with
  | done => exact ⟨u,.nil _ _ _ _,init⟩
  | @emit live mid out s x t p ps step locality rest ih =>
    obtain ⟨y,k,bp,sp,next⟩ := locality u init
    have one : CodePath a b env u [p] y := by
      have sel : selectCode a b [p] = [p] := by cases b <;> simp [selectCode,project,step.family]
      refine ⟨⟨?_,bp,sp⟩⟩
      rw [sel,show raw [p] = p.bytes by simp [raw]]
      exact k.straight ha
    obtain ⟨v,g,z⟩ := ih (one.align ha) next
    exact ⟨v,one.append g,z⟩
  | @skip live out s t p ps other safe dead rest ih =>
    have off : project a.arm [p] = [] := by cases a <;> simp [project,other,ISA.arm]
    cases b
    · obtain ⟨v,k,m,f,r⟩ := project_other a env u ha [p] (by
        intro arm q hq _; cases List.mem_singleton.mp hq; exact safe arm)
      have eq : project (!a.arm) [p] = [p] := by cases a <;> simp [project,other,ISA.arm]
      rw [eq] at k
      have z : LiveEq live s v := by
        refine ⟨m.trans init.storage,f.trans init.flags,?_⟩
        intro j hj
        refine (r j ?_).trans (init.regs j hj)
        have d := dead j hj
        split at d
        · rename_i arm; rw [if_pos arm]
          intro q hq; cases List.mem_singleton.mp (List.mem_filter.mp hq).1; exact d
        · rename_i x; rw [if_neg x]; exact d
      obtain ⟨w,g,post⟩ := ih (k.align ha) z
      exact ⟨w,⟨k.append g.toChain⟩,post⟩
    · obtain ⟨w,g,post⟩ := ih ha init
      have k : CodePath a true env u [p] u := by
        constructor; change Chain a env u (project a.arm [p]) u; rw [off]; exact .nil _ _ _
      exact ⟨w,k.append g,post⟩

theorem project_same (h : StraightLine a env live s ps out t) (ha : s.pc%4 = 0) :
    ∃ u v, Chain a env s ps u ∧ Chain a env s (project a.arm ps) v ∧ LiveEq out u v := by
  have init : LiveEq live s s := ⟨rfl,rfl,fun _ _ => rfl⟩
  obtain ⟨u,k,m⟩ := h.execute false ha init
  obtain ⟨v,g,n⟩ := h.execute true ha init
  exact ⟨u,v,k.toChain,g.toChain,n.storage.trans m.storage.symm,n.flags.trans m.flags.symm,
    fun r hr => (n.regs r hr).trans (m.regs r hr).symm⟩

end Dual
