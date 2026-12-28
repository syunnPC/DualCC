-- SPDX-License-Identifier: Apache-2.0
import NativeEnv

namespace Dual

def envPart (src : Int) (j bit : Nat) :=
  imm (-24) "lshr" src j ++ imm (-24) "and" (-24) 1 ++ imm (-24) "shl" (-24) bit ++
  binary (-16) "or" (-16) (-24)

def envLoop (src : Int) (write : Bool) (order : List (Nat × Nat)) :=
  order.flatMap fun (bit,j) => envPart src (if write then j else bit) (if write then bit else j)

def envFold (x : W) (write : Bool) (order : List (Nat × Nat)) (start : W) :=
  order.foldl (fun y p => y ||| envBit x (if write then p.2 else p.1) (if write then p.1 else p.2)) start

def envCalc (a flags write : Bool) (r : Nat) :=
  (if write then imm (-16) "and" (-8) (-1-((envMask a flags) : Int)) else literal (-16) 0) ++
    envLoop (if write then slot r else -8) write (envOrder a flags write)

theorem shift_count (i : Nat) (hi : i < 64) : (word (residue i)).toNat%64 = i := by
  rw [residue_word,BitVec.ofInt_natCast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt hi]

theorem env_part_run {src : Int} {v : Words} {x y : W} (hx : v src = some x) (hy : v (-16) = some y)
    (hs : src = -8 ∨ src ≤ -320) (j bit : Nat) (hj : j < 64) (hb : bit < 64) :
    ∃ w, Calc v (envPart src j bit) w ∧ w src = some x ∧ w (-16) = some (y ||| envBit x j bit) := by
  have k := imm_run (.scalar .lshr) (d := -24) (by decide) hx (by omega) j
  have g := k.append (imm_run (.scalar .band) (d := -24) (by decide) (e := -24) rfl (by decide) 1)
  have h := g.append (imm_run (.scalar .shl) (d := -24) (by decide) (e := -24) rfl (by decide) bit)
  have z := h.append (binary_run (.scalar .bor) (d := -16) (by decide) (e := -16)
    (x := y) (by simp [setWord,hy]) (f := -24) rfl)
  refine ⟨_,z,?_,?_⟩
  · simp [setWord,hx,show src ≠ -16 by omega,show src ≠ -24 by omega,show src ≠ -104 by omega]
  · simp only [setWord,if_pos rfl,CellOp.eval,Scalar.value,shift_count j hj,shift_count bit hb]
    rfl

theorem env_loop_run {src : Int} {v : Words} {x y : W} (hx : v src = some x) (hy : v (-16) = some y)
    (hs : src = -8 ∨ src ≤ -320) (write : Bool) (ps : List (Nat × Nat))
    (small : ∀ p ∈ ps, p.1 < 64 ∧ p.2 < 64) :
    ∃ w, Calc v (envLoop src write ps) w ∧ w (-16) = some (envFold x write ps y) := by
  induction ps generalizing v y with
  | nil => exact ⟨v,.nil v,hy⟩
  | cons p ps ih =>
    obtain ⟨hj,hb⟩ := small p (by simp)
    obtain ⟨u,k,e,f⟩ := env_part_run hx hy hs (if write then p.2 else p.1)
      (if write then p.1 else p.2) (by split <;> assumption) (by split <;> assumption)
    obtain ⟨w,l,g⟩ := ih e f (fun b h => small b (by simp [h]))
    exact ⟨w,k.append l,g⟩

def envResult (a flags write : Bool) (old x : W) :=
  if write then envWrite a flags old x else envRead a flags old

theorem env_calc_run (a flags write : Bool) {v : Words} {old x : W} {r : Nat}
    (raw : v (-8) = some old) (input : v (slot r) = some x) :
    ∃ w, Calc v (envCalc a flags write r) w ∧ w (-16) = some (envResult a flags write old x) := by
  have small (p) (hp : p ∈ envOrder a flags write) : p.1 < 64 ∧ p.2 < 64 := by
    cases a <;> cases flags <;> cases write <;>
      simp [envOrder,envMap,List.zipIdx] at hp <;>
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  cases write
  · have k := literal_run v (d := -16) (by decide) 0
    obtain ⟨w,l,g⟩ := env_loop_run (v := setWord v (-16) 0) (src := -8) (x := old)
      (by simp [setWord,raw]) rfl (.inl rfl) false _ small
    exact ⟨w,k.append l,g⟩
  · have hs : slot r ≤ -320 := by unfold slot; omega
    have k := imm_run (.scalar .band) (d := -16) (by decide) raw (by decide) (-1-(envMask a flags : Int))
    obtain ⟨w,l,g⟩ := env_loop_run
      (v := setWord (setWord v (-104) (envKeep a flags)) (-16) (old &&& envKeep a flags))
      (src := slot r) (x := x)
      (by simp [setWord,input,show slot r ≠ -16 by omega,show slot r ≠ -104 by omega]) rfl
      (.inr hs) true _ small
    exact ⟨w,k.append l,g⟩

theorem mxcsr_bound (flags : Bool) (old x : W) (h : old.toNat < 65536) :
    (envWrite false flags old x).toNat < 65536 := by
  have e : zext 16 (envWrite false flags old x) = envWrite false flags old x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [zext,BitVec.getLsbD_setWidth,BitVec.getLsbD_setWidth,decide_eq_true hj,Bool.true_and]
    by_cases lo : j < 16
    · simp [lo]
    rw [env_untouched _ _ _ _ _ (by cases flags <;> simp [envMap] <;> omega)]
    have k := congrArg (fun w : W => w.getLsbD j) (zext_same (x := old) (n := 16) h)
    simpa only [zext,BitVec.getLsbD_setWidth,decide_eq_true hj,Bool.true_and] using k
  rw [← e]
  simp only [zext,BitVec.toNat_setWidth]
  omega

theorem env_disjoint (flags : Bool) (old x : W) :
    envRead false (!flags) (envWrite false flags old x) = envRead false (!flags) old := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases lo : j < (envMap false (!flags)).length
  · have e := List.getElem?_eq_getElem lo
    rw [env_read_bit _ _ _ _ _ e,env_read_bit false (!flags) old _ _ e,env_untouched]
    have mem := List.getElem_mem lo
    generalize (envMap false (!flags))[j] = k at mem ⊢
    cases flags <;> simp [envMap] at * <;> omega
  · rw [env_read_high _ _ _ _ (by omega) hj,env_read_high _ _ _ _ (by omega) hj]

theorem FPRel.update {a mode fl st} (h : FPRel a mode fl st) (flags : Bool) (x : W)
    (fit : x.toNat < 2^(envMap a.arm flags).length) :
    FPRel a (if flags then mode else x) (if flags then x else fl)
      (st.replaceEnv a flags (envWrite a.arm flags (nativeEnv a flags st) x)) := by
  have fresh := (env_roundtrip a.arm flags (nativeEnv a flags st) x).trans (zext_same fit)
  cases a with
  | amd64 =>
    have lim := mxcsr_bound flags st.control x (h.reserved rfl)
    have other := env_disjoint flags st.control x
    cases flags
    · exact ⟨fresh.symm,h.flags_eq.trans other.symm,fun _ => lim⟩
    · exact ⟨h.mode_eq.trans other.symm,fresh.symm,fun _ => lim⟩
  | arm64 =>
    cases flags
    · exact ⟨fresh.symm,h.flags_eq,by nofun⟩
    · exact ⟨h.mode_eq,fresh.symm,by nofun⟩

end Dual
