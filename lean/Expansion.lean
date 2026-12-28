-- SPDX-License-Identifier: Apache-2.0
import Frames
import Lower

namespace Dual

-- A chain uses the committed width of the fresh key and comparison vregs.
def switchChain (bits : Nat) (x : W) (fallback : Nat) : List (Nat × Nat) → Nat
  | [] => fallback
  | (v,b)::rest =>
    let y := zext bits (word v)
    let test := zext 32 ((IR.compare "eq" bits x y).getD 0)
    if test == 0 then switchChain bits x fallback rest else b

theorem switch_ordered (bits : Nat) (width : bits ≤ 64) (x : W) (fallback : Nat)
    (cases : List (Nat × Nat)) (fits : ∀ p ∈ cases, p.1 < 2^bits) :
    switchChain bits x fallback cases = IR.chooseCase cases x.toNat fallback := by
  induction cases with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨v,b⟩ := pair
    have small : v < 2^bits := fits (v,b) (by simp)
    have nat : (word v).toNat = v :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) width))
    have z : zext bits (word v) = word v := zext_same (by rw [nat]; exact small)
    have tail := ih (fun p hp => fits p (by simp [hp]))
    by_cases hit : v = x.toNat
    · have e : x = word v := BitVec.eq_of_toNat_eq (by rw [nat,hit])
      rw [switchChain,z,show IR.compare "eq" bits x (word v) = some 1 by
        rw [← e]; change some (if x == x then (1 : W) else 0) = _; simp]
      simp only [IR.chooseCase,List.find?_cons,beq_iff_eq.mpr hit,if_true]
      rfl
    · have e : (x == word v) = false := beq_eq_false_iff_ne.mpr (by
        intro h; exact hit (nat.symm.trans (congrArg BitVec.toNat h.symm)))
      rw [switchChain,z,show IR.compare "eq" bits x (word v) = some 0 by
        change some (if x == word v then (1 : W) else 0) = _; rw [e]; rfl]
      simp only [IR.chooseCase,List.find?_cons,beq_eq_false_iff_ne.mpr hit,Bool.false_eq_true,if_false]
      exact tail

theorem unique_case {xs : List (Nat × Nat)} (distinct : (xs.map Prod.fst).Nodup)
    {x y} (mx : x ∈ xs) (my : y ∈ xs) (eq : x.1 = y.1) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp mx with rfl|hx <;> rcases List.mem_cons.mp my with rfl|hy
    · rfl
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨y,hy,eq.symm⟩))
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨x,hx,eq⟩))
    · exact ih distinct.2 hx hy

theorem switch_expansion (bits : Nat) (width : bits ≤ 64) (x : W) (fallback : Nat)
    (cases : List (Nat × Nat)) (distinct : (cases.map Prod.fst).Nodup)
    (fits : ∀ p ∈ cases, p.1 < 2^bits) :
    switchChain bits x fallback (cases.mergeSort fun a b => a.1 ≤ b.1) =
      IR.chooseCase cases x.toNat fallback := by
  let order := fun a b : Nat × Nat => decide (a.1 ≤ b.1)
  have perm := List.mergeSort_perm cases order
  rw [switch_ordered bits width _ _ _ (fun p hp => fits p (perm.mem_iff.mp hp))]
  unfold IR.chooseCase
  have same : (cases.mergeSort order).find? (·.1 == x.toNat) = cases.find? (·.1 == x.toNat) := by
    cases p : (cases.mergeSort order).find? (·.1 == x.toNat) with
    | none =>
      exact (List.find?_eq_none.mpr (fun e h => List.find?_eq_none.mp p e (perm.mem_iff.mpr h))).symm
    | some e =>
      have mem := perm.mem_iff.mp (List.mem_of_find?_eq_some p)
      have eq := List.find?_some p
      cases q : cases.find? (·.1 == x.toNat) with
      | none => exact False.elim (List.find?_eq_none.mp q e mem eq)
      | some v =>
        have eq2 := List.find?_some q
        exact congrArg some (unique_case distinct mem (List.mem_of_find?_eq_some q)
          ((beq_iff_eq.mp eq).trans (beq_iff_eq.mp eq2).symm))
  rw [same]

theorem fneg_expansion (bits : Nat) (width : bits = 32 ∨ bits = 64)
    (x : W) (bound : x.toNat < 2^bits) :
    let src := zext bits x
    let mask := zext bits (word (2^(bits-1)))
    let out := zext bits ((IR.intOp "xor" bits src mask).getD 0)
    zext bits out = x ^^^ (1 <<< (bits-1)) := by
  have mask : zext bits (word (2^(bits-1))) = (1 : W) <<< (bits-1) := by
    rcases width with rfl|rfl <;> rfl
  have lt : ((1 : W) <<< (bits-1)).toNat < 2^bits := by
    rcases width with rfl|rfl <;> decide
  have b : (x ^^^ (1 <<< (bits-1))).toNat < 2^bits := by
    rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow bound lt
  dsimp only
  rw [zext_same bound,mask]
  change zext bits (zext bits (x ^^^ (1 <<< (bits-1)))) = _
  rw [zext_same b,zext_same b]

end Dual

namespace Dual

def helperArgs (i : Ins) :=
  if i.tag == .copy || i.tag == .fill then #[i.d,i.a,i.b]
  else if i.tag == .cast then #[i.a] else #[i.a,i.b]

def directHelper (i : Ins) (id sig : Nat) : Ins :=
  {tag := .call,a := id,d := i.d,discard := i.tag == .copy || i.tag == .fill,
   sig,args := helperArgs i}

theorem helper_operands {f : Func} {i : Ins} {name : String} (h : i.helper f = some name)
    (m : Module) : (i.operands m).1 = (helperArgs i).toList ∧
      (i.operands m).2.isNone = (i.tag == .copy || i.tag == .fill) := by
  cases e : i.tag <;> simp only [Ins.helper,e] at h <;>
    first | contradiction | (simp only [Ins.operands,helperArgs,e]; exact ⟨rfl,rfl⟩)

theorem helper_shape {m : Module} {f : Func} {i c : Ins} {name : String}
    (h : i.helper f = some name) (exp : expandCall m f i = .ok c) :
    ∃ g, m.funcs.find? (fun g => g.id == m.lookup name) = some g ∧
      c = directHelper i (m.lookup name) g.sig := by
  simp only [expandCall,h] at exp
  cases e : m.funcs.find? (fun g => g.id == m.lookup name) with
  | none => simp [e,throw,MonadExceptOf.throw] at exp
  | some g =>
    refine ⟨g,rfl,?_⟩
    cases p : m.sigs[g.sig]? with
    | none => simp [e,p,throw,MonadExceptOf.throw] at exp
    | some sig =>
      simp only [e,p,ensure,bind,Except.bind,pure,Except.pure] at exp
      split at exp
      · contradiction
      · exact (Except.ok.inj exp).symm

end Dual

namespace Dual

theorem helper_enter (w : IR.World) (q next : IR.Config) (i : Ins) (id : Nat) (g : Func)
    (args : List W) :
    IR.enter w q next {i with discard := i.tag == .copy || i.tag == .fill} g args =
      IR.enter w q next (directHelper i id g.sig) g args := by rfl

theorem helper_call_step {m : Module} {f : Func} {i c : Ins} {name : String}
    (w : IR.World) (q : IR.Config) (h : i.helper f = some name) (exp : expandCall m f i = .ok c)
    (names : ∀ g, m.funcs.find? (fun g => g.id == m.lookup name) = some g →
      m.funcs.find? (fun g => m.name g.id == name) = some g)
    (symbols : ∀ g, m.funcs.find? (fun g => g.id == m.lookup name) = some g →
      m.funcs.find? (fun g => w.symbol g.id == w.symbol (m.lookup name)) = some g)
    (scalar : (m.sigs[c.sig]?.getD default).result.any Ty.object = false)
    (signature : matchesSig m (m.sigs[c.sig]?.getD default) (m.sigs[c.sig]?.getD default) = true) :
    IR.evaluate m w q f i = IR.evaluate m w q f c := by
  obtain ⟨g,find,rfl⟩ := helper_shape h exp
  obtain ⟨args,dst⟩ := helper_operands h m
  change (m.sigs[g.sig]?.getD default).result.any Ty.object = false at scalar
  change matchesSig m (m.sigs[g.sig]?.getD default) (m.sigs[g.sig]?.getD default) = true at signature
  have hn := names g find
  have hs := symbols g find
  have op : (directHelper i (m.lookup name) g.sig).helper f = none := rfl
  have tag : (directHelper i (m.lookup name) g.sig).tag = .call := rfl
  have a : (directHelper i (m.lookup name) g.sig).a = m.lookup name := rfl
  have sig : (directHelper i (m.lookup name) g.sig).sig = g.sig := rfl
  have vs : (directHelper i (m.lookup name) g.sig).args = helperArgs i := rfl
  have operands : ((directHelper i (m.lookup name) g.sig).operands m).1 = (helperArgs i).toList := by
    simp only [Ins.operands,tag,sig,scalar,vs]; rfl
  simp only [IR.evaluate,h,op,tag,a,sig,vs,operands,args,dst,hn,hs,signature]
  cases (helperArgs i).toList.mapM q.active.values <;>
    simp only [show (Tag.call == Tag.icall) = false by rfl, Bool.false_eq_true,if_false,bind,Option.bind,hs,signature] <;> rfl

end Dual
