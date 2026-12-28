-- SPDX-License-Identifier: Apache-2.0
import Sequences

namespace Dual

def binaryCode (d b : Int) (w : Nat) (compare : Bool) (name : String) :=
  two d b w (signedOperands compare name) (name == "ashr") ++
    if compare then cmp name else alu name

def lhs (w : Nat) (cmp : Bool) (op : String) (x : W) :=
  if signedOperands cmp op then sext (w*8) x else x

def rhs (w : Nat) (cmp : Bool) (op : String) (y : W) :=
  if signedOperands cmp op && !(op == "ashr") then sext (w*8) y else y

theorem signed_safe (w : Nat) (hw : Width w) (x y : W)
    (h : ¬ ((sext (w*8) x).toInt = -(2^(w*8-1) : Int) ∧ sext (w*8) y = -1)) :
    sext (w*8) x ≠ BitVec.intMin 64 ∨ sext (w*8) y ≠ -1 := by
  by_cases eq : sext (w*8) x = BitVec.intMin 64
  · have value := congrArg BitVec.toInt eq
    rw [show (BitVec.intMin 64).toInt = -(2^63:Int) by decide] at value
    have small := BitVec.le_toInt (x.setWidth (w*8))
    simp only [Width,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    all_goals try
      rw [sext,BitVec.toInt_signExtend_of_le (by decide)] at value
      omega
    exact .inr fun e => h ⟨value,e⟩
  · exact .inl eq

def RegisterOp (op : String) (x y z : W) :=
  (∃ k : Scalar, op = k.name ∧ k.value x y = z) ∨
  (∃ sign rem, op = divName sign rem ∧ divValid sign x y ∧
    (if rem then remainder sign x y else quotient sign x y) = z)

theorem guard_ok {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (do guard p; pure x : Option α) = some y ↔ p ∧ x = y := by
  by_cases h : p <;> simp [guard,h] <;> exact nofun

theorem integer_operands {w : Nat} (hw : Width w) {x y z : W} {op : String}
    (h : IR.intOp op (w*8) x y = some z) :
    RegisterOp op (lhs w false op x) (rhs w false op y) z := by
  have bound : w*8 ≤ 64 := by
    simp only [Width,List.mem_cons,List.not_mem_nil,or_false] at hw
    omega
  unfold IR.intOp at h
  dsimp only at h
  split at h
  · exact .inl ⟨.add,rfl,Option.some.inj h⟩
  · exact .inl ⟨.sub,rfl,Option.some.inj h⟩
  · exact .inl ⟨.mul,rfl,Option.some.inj h⟩
  · exact .inl ⟨.band,rfl,Option.some.inj h⟩
  · exact .inl ⟨.bor,rfl,Option.some.inj h⟩
  · exact .inl ⟨.bxor,rfl,Option.some.inj h⟩
  · refine .inl ⟨.shl,rfl,?_⟩
    rw [guard_ok] at h
    change x <<< (y.toNat%64) = z
    rw [Nat.mod_eq_of_lt (by omega),h.2]
  · refine .inl ⟨.lshr,rfl,?_⟩
    rw [guard_ok] at h
    change x >>> (y.toNat%64) = z
    rw [Nat.mod_eq_of_lt (by omega),h.2]
  · refine .inl ⟨.ashr,rfl,?_⟩
    rw [guard_ok] at h
    change (sext (w*8) x).sshiftRight (y.toNat%64) = z
    rw [Nat.mod_eq_of_lt (by omega),h.2]
  · rw [guard_ok] at h
    exact .inr ⟨false,false,rfl,⟨bne_iff_ne.mp h.1,by simp⟩,h.2⟩
  · rw [guard_ok] at h
    exact .inr ⟨false,true,rfl,⟨bne_iff_ne.mp h.1,by simp⟩,h.2⟩
  · rw [guard_ok] at h
    exact .inr ⟨true,false,rfl,⟨bne_iff_ne.mp (Bool.and_eq_true_iff.mp h.1).1,
      fun _ => signed_safe w hw x y (by
        have g := (Bool.and_eq_true_iff.mp h.1).2
        simp at g; exact fun k => g.elim (· k.1) (· k.2))⟩,h.2⟩
  · rw [guard_ok] at h
    exact .inr ⟨true,true,rfl,⟨bne_iff_ne.mp (Bool.and_eq_true_iff.mp h.1).1,
      fun _ => signed_safe w hw x y (by
        have g := (Bool.and_eq_true_iff.mp h.1).2
        simp at g; exact fun k => g.elim (· k.1) (· k.2))⟩,h.2⟩
  · contradiction

theorem comparison_operands {w : Nat} {x y z : W} {op : String}
    (h : IR.compare op (w*8) x y = some z) :
    ∃ p : Predicate, op = p.name ∧
      IR.compare op 64 (lhs w true op x) (rhs w true op y) = some z := by
  unfold IR.compare at h
  dsimp only at h
  split at h
  · refine ⟨.eq,rfl,?_⟩
    rw [lhs,rhs,show signedOperands true "eq" = false by decide]
    simpa [IR.compare,sext] using h
  · refine ⟨.ne,rfl,?_⟩
    rw [lhs,rhs,show signedOperands true "ne" = false by decide]
    simpa [IR.compare,sext] using h
  · refine ⟨.slt,rfl,?_⟩
    rw [lhs,rhs,show signedOperands true "slt" = true by decide]
    simpa [IR.compare,sext] using h
  · refine ⟨.sle,rfl,?_⟩
    rw [lhs,rhs,show signedOperands true "sle" = true by decide]
    simpa [IR.compare,sext] using h
  · refine ⟨.sgt,rfl,?_⟩
    rw [lhs,rhs,show signedOperands true "sgt" = true by decide]
    simpa [IR.compare,sext] using h
  · refine ⟨.sge,rfl,?_⟩
    rw [lhs,rhs,show signedOperands true "sge" = true by decide]
    simpa [IR.compare,sext] using h
  · refine ⟨.ult,rfl,?_⟩
    rw [lhs,rhs,show signedOperands true "ult" = false by decide]
    simpa [IR.compare,sext] using h
  · refine ⟨.ule,rfl,?_⟩
    rw [lhs,rhs,show signedOperands true "ule" = false by decide]
    simpa [IR.compare,sext] using h
  · refine ⟨.ugt,rfl,?_⟩
    rw [lhs,rhs,show signedOperands true "ugt" = false by decide]
    simpa [IR.compare,sext] using h
  · refine ⟨.uge,rfl,?_⟩
    rw [lhs,rhs,show signedOperands true "uge" = false by decide]
    simpa [IR.compare,sext] using h
  · contradiction

namespace Seq

theorem binary (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (d b : Int) (x y z : W) (w : Nat) (hw : Width w) (test : Bool) (op : String)
    (left : QuietRead s (cell (s.reg a.fp) d) x) (right : QuietRead s (cell (s.reg a.fp) b) y)
    (spec : (if test then IR.compare else IR.intOp) op (w*8) x y = some z) :
    ∃ t, Chain a env s (binaryCode d b w test op) t ∧ t.reg 0 = z ∧ t.storage = s.storage := by
  obtain ⟨u,k,e,f,m⟩ := pair_load a env s ha d b x y w (signedOperands test op) (op == "ashr") hw left right
  change u.reg 0 = lhs w test op x at e
  change u.reg 1 = Dual.rhs w test op y at f
  cases test with
  | false =>
    have ok := integer_operands hw (op := op) (x := x) (y := y) spec
    rw [← e,← f] at ok
    rcases ok with ⟨p,rfl,h⟩|⟨sg,rem,rfl,valid,h⟩
    · obtain ⟨t,l,v,n⟩ := scalar a env u (k.align ha) p
      exact ⟨t,k.append l,v.trans h,n.trans m⟩
    · obtain ⟨t,l,v,n⟩ := divide a env u (k.align ha) sg rem valid
      rw [ir_div sg rem _ _ valid] at v
      exact ⟨t,k.append l,(Option.some.inj v).symm.trans h,n.trans m⟩
  | true =>
    obtain ⟨p,rfl,h⟩ := comparison_operands (w := w) (op := op) (x := x) (y := y) spec
    obtain ⟨t,l,v,n⟩ := compare a env u (k.align ha) p
    rw [e,f,h] at v
    exact ⟨t,k.append l,(Option.some.inj v).symm,n.trans m⟩

end Seq
end Dual
