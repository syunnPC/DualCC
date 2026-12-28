-- SPDX-License-Identifier: Apache-2.0
import Projection
import EffectsMath

namespace Dual

abbrev Words := Int → Option W
def setWord (v : Words) (d : Int) (x : W) : Words := fun j => if j = d then some x else v j
def oneWord (d : Int) (x : W) := setWord (fun _ => none) d x

def Known (l : StackMap) (st : Storage) (v : Words) :=
  ∀ d x, v d = some x →
    (Scratch d ∨ ∃ r < l.level.count, d = slot r) ∧
    st.valid (l.atCell d) 8 false x ∧ st.obs (l.atCell d).toNat = false

variable {l : StackMap} {s t : State} {a : ISA} {b : Bool} {env : Kernel} {v u w : Words}
  {d e f : Int} {x y : W} {ps qs : Code}

theorem Known.read (h : Known l s.storage v) (fp : s.reg a.fp = word l.level.fp)
    (hx : v d = some x) : QuietRead s (cell (s.reg a.fp) d) x := by
  rw [fp]; exact (h d x hx).2

theorem Known.single {r : Nat} (hr : r < l.level.count)
    (h : QuietRead s (l.atCell (slot r)) x) : Known l s.storage (oneWord (slot r) x) := by
  intro d y val
  simp only [oneWord,setWord] at val
  split at val
  · rename_i eq; subst d; cases val; exact ⟨.inr ⟨r,hr,rfl⟩,h⟩
  · contradiction

theorem Known.write {st : Storage} (h : Known l st v) (p : Perms l st) (hd : Scratch d) (x : W) :
    Known l (st.putCell l d x) (setWord v d x) := by
  intro e y val
  simp only [setWord] at val
  split at val
  · rename_i eq; subst e; cases val
    obtain ⟨bound,perm⟩ := p.scratch_access hd
    exact ⟨.inl hd,⟨bound,fun j hj => (perm j hj).1,fun _ => readLE_writeLE _ _ _ _ x.isLt⟩,
      (perm 0 (by decide)).2.2⟩
  · rename_i ne
    obtain ⟨area,⟨sz,perm,read⟩,obs⟩ := h _ _ val
    refine ⟨area,⟨sz,perm,fun _ => Eq.trans (readLE_disjoint _ _ ?_) (read rfl)⟩,obs⟩
    rcases area with he|⟨r,hr,rfl⟩
    · exact p.valid.scratch_disjoint hd he (Ne.symm ne)
    · rw [show l.atCell (slot r) = l.level.slotAddr r from p.valid.level.slot_eq r]
      have := p.valid.level.addr hr
      have := p.valid.scratch_offset hd
      unfold Scratch at hd
      omega

-- Each arithmetic instruction changes only aligned private words. The temporary
-- map records initialized operands, allowing destination and input to coincide.
def Calc (v : Words) (ps : Code) (w : Words) :=
  ∀ (a : ISA) (b : Bool) (env : Kernel) (l : StackMap) (s : State), s.pc%4 = 0 →
    s.reg a.fp = word l.level.fp → Perms l s.storage → Known l s.storage v →
    ∃ t, CodePath a b env s ps t ∧ PrivateEdit l s.storage t.storage ∧ Known l t.storage w

theorem PrivateEdit.perms {st u : Storage} (h : PrivateEdit l st u) (p : Perms l st) : Perms l u := by
  rw [h.same]; exact ⟨p.valid,p.rd,p.wr,p.obs⟩

theorem Calc.append (h : Calc v ps u) (g : Calc u qs w) : Calc v (ps++qs) w := by
  intro a b env l s ha fp p init
  obtain ⟨r,k,m,i⟩ := h a b env l s ha fp p init
  obtain ⟨t,n,z,f⟩ := g a b env l r (k.align ha) (k.fp.trans fp) (m.perms p) i
  exact ⟨t,k.append n,m.trans z,f⟩

theorem Calc.nil (v : Words) : Calc v [] v :=
  fun a b env _ s _ _ _ h => ⟨s,CodePath.nil a b env s,PrivateEdit.refl _ _,h⟩

theorem scratch_write (a : ISA) (b : Bool) (env : Kernel) (ha : s.pc%4 = 0)
    (fp : s.reg a.fp = word l.level.fp) (p : Perms l s.storage) (hd : Scratch d) :
    ∃ t, CodePath a b env s (writeSlot d) t ∧ t.storage = s.storage.putCell l d (s.reg 0) := by
  obtain ⟨ok,obs⟩ := p.scratch_writable hd (s.reg 0)
  obtain ⟨t,k,m⟩ := Projected.write a b env s ha d (by rw [fp]; exact ok)
  rw [fp] at m
  refine ⟨t,k,m.trans ?_⟩
  simp only [Storage.after,← show l.atCell d = cell (word l.level.fp) d from rfl,obs,if_true,
    Bool.false_eq_true,if_false,Storage.putCell]

theorem Calc.store (hd : Scratch d)
    (pre : ∀ (a : ISA) (b : Bool) (env : Kernel) (l : StackMap) (s : State), s.pc%4 = 0 →
      s.reg a.fp = word l.level.fp → Known l s.storage v →
      ∃ t, CodePath a b env s ps t ∧ t.reg 0 = x ∧ t.storage = s.storage) :
    Calc v (ps ++ writeSlot d) (setWord v d x) := by
  intro a b env l s ha fp p init
  obtain ⟨r,k,z,m⟩ := pre a b env l s ha fp init
  obtain ⟨t,n,h⟩ := scratch_write a b env (k.align ha) (k.fp.trans fp) (by rw [m]; exact p) hd
  rw [m,z] at h
  exact ⟨t,k.append n,by rw [h]; exact .write p.valid hd x,by rw [h]; exact init.write p hd x⟩

theorem literal_run (v : Words) (hd : Scratch d) (n : Int) :
    Calc v (literal d n) (setWord v d (word (residue n))) := by
  apply Calc.store hd
  intro a b env l s ha _ _
  exact Projected.const a b env s ha n

theorem binary_value (a : ISA) (b : Bool) (env : Kernel) (ha : s.pc%4 = 0) (op : CellOp)
    (e f : Int) (x y : W) (left : QuietRead s (cell (s.reg a.fp) e) x)
    (right : QuietRead s (cell (s.reg a.fp) f) y) :
    ∃ t, CodePath a b env s (two e f ++
      (if op.name == "eq" || op.name == "sle" then cmp op.name else alu op.name)) t ∧
        t.reg 0 = op.eval x y ∧ t.storage = s.storage := by
  obtain ⟨r,k,z,q,m⟩ := Projected.pair a b env s ha _ _ _ _ left right
  cases op with
  | scalar op =>
    obtain ⟨t,n,g,h⟩ := Projected.scalar a b env r (k.align ha) op
    have eq : (op.name == "eq" || op.name == "sle") = false := by cases op <;> rfl
    simp only [CellOp.name,eq,Bool.false_eq_true,if_false]
    exact ⟨t,k.append n,by rw [g,z,q]; rfl,h.trans m⟩
  | eq =>
    obtain ⟨t,n,g,h⟩ := Projected.compare a b env r (k.align ha) .eq
    rw [z,q] at g
    exact ⟨t,k.append n,(Option.some.inj g).symm,h.trans m⟩
  | sle =>
    obtain ⟨t,n,g,h⟩ := Projected.compare a b env r (k.align ha) .sle
    rw [z,q] at g
    refine ⟨t,k.append n,?_,h.trans m⟩
    simp [Predicate.name,IR.compare,sext] at g
    simp [CellOp.eval,← g]

theorem binary_run (op : CellOp) (hd : Scratch d) (hx : v e = some x) (hy : v f = some y) :
    Calc v (binary d op.name e f) (setWord v d (op.eval x y)) := by
  apply Calc.store hd
  intro a b env l s ha fp init
  exact binary_value a b env ha op e f x y (init.read fp hx) (init.read fp hy)

theorem imm_run (op : CellOp) (hd : Scratch d) (hx : v e = some x) (ne : e ≠ -104) (n : Int) :
    Calc v (imm d op.name e n)
      (setWord (setWord v (-104) (word (residue n))) d (op.eval x (word (residue n)))) :=
  (literal_run v (d := -104) (by decide) n).append
    (binary_run op hd (e := e) (by simp [setWord,ne,hx]) (f := -104) rfl)

end Dual
