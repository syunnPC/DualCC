-- SPDX-License-Identifier: Apache-2.0
import Copies

namespace Dual

structure PublicSpan (l : StackMap) (p : W) (n : Nat) (writing : Bool) : Prop where
  range : p.toNat+n ≤ 2^64
  visible : ∀ j < n, l.public (p.toNat+j)
  permitted : ∀ j < n, (if writing then l.wr else l.rd) (p.toNat+j) = true
  silent : ∀ j < n, l.obs (p.toNat+j) = false

variable {l : StackMap} {p : W} {n : Nat} {writing : Bool} {s : State} {a : ISA}
  {v : IR.Registers} {m : Memory} {tr : List Event} {view : EventView} {mode flags : W}

theorem cell_zero (p : W) : cell p 0 = p := by rw [cell,residue_word]; simp

theorem cell_field (h : p.toNat+n ≤ 2^64) {off : Nat} (lo : off < n) :
    (cell p off).toNat = p.toNat+off := by
  simpa only [cell_zero,Int.zero_add] using cell_nat p 0 off (by rw [cell_zero]; omega)

theorem PublicSpan.field (h : PublicSpan l p n writing) (off : Nat) (size : off+8 ≤ n) :
    AccessOK l (cell p off) 8 writing false := by
  have e := cell_field h.range (off := off) (by omega)
  refine ⟨by rw [e]; have := h.range; omega,?_,?_,by rw [e]; exact h.silent _ (by omega)⟩
  · intro j hj; rw [e,Nat.add_assoc]; exact h.visible _ (by omega)
  · intro j hj; rw [e,Nat.add_assoc]; exact h.permitted _ (by omega)

theorem PublicSpan.span {st : Storage} (h : PublicSpan l p n writing) (perm : Perms l st) :
    Span st p n writing :=
  ⟨h.range,by rw [perm.rd,perm.wr]; exact h.permitted,by rw [perm.obs]; exact h.silent⟩

theorem PublicSpan.slot (h : PublicSpan l p n writing) (ok : l.Valid) (pos : 0 < n)
    {r : Nat} (hr : r < l.level.count) :
    DisjointBytes p.toNat n (l.atCell (Dual.slot r)).toNat 8 := by
  rw [show l.atCell (Dual.slot r) = l.level.slotAddr r from ok.level.slot_eq r]
  unfold DisjointBytes
  apply Classical.byContradiction; intro bad
  let j := max p.toNat (l.level.slotAddr r).toNat
  have pub : l.public j := by
    have e : p.toNat + (j-p.toNat) = j := by unfold j; omega
    rw [← e]; exact h.visible _ (by unfold j; omega)
  exact pub.1 (ok.level.inside hr (by unfold j; omega) (by unfold j; omega)).1

theorem DataRel.storeField (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (b : Bool) (env : Kernel) (ha : s.pc%4 = 0)
    {r : Nat} (ptr : v r = some p) (span : PublicSpan l p n true) (off : Nat) (sz : off+8 ≤ n) :
    ∃ t, CodePath a b env s (storeV (slot r) off) t ∧
      DataRel l v (writeLE m (p.toNat+off) 8 (s.reg 0).toNat) tr t.storage view a mode flags := by
  have rd := h.slot_read ok ptr
  obtain ⟨wr,post⟩ := h.store (x := s.reg 0) ok (span.field off sz) (s.reg 0).isLt
  obtain ⟨t,k,z⟩ := storeV_run a b env s ha (slot r) off p (by rw [fp,ok.level.slot_eq]; exact rd) wr
  rw [cell_field span.range (off := off) (by omega)] at post
  exact ⟨t,k,by rw [z]; exact post⟩

theorem DataRel.frameField (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (b : Bool) (env : Kernel) (ha : s.pc%4 = 0)
    {r : Nat} (ptr : v r = some p) (span : PublicSpan l p n true) (off : Nat) (sz : off+8 ≤ n) (d : Int) :
    ∃ t, CodePath a b env s (frame d ++ toV ++ storeV (slot r) off) t ∧
      DataRel l v (writeLE m (p.toNat+off) 8 (l.atCell d).toNat) tr t.storage view a mode flags := by
  obtain ⟨u,k,e,_,z⟩ := Projected.addr a b env s ha d
  obtain ⟨w,g,r0,m',_⟩ := Projected.toValue a b env u (k.align ha)
  have hw : DataRel l v m tr w.storage view a mode flags := by rw [m',z]; exact h
  obtain ⟨t,j,last⟩ := hw.storeField ok ((k.append g).fp.trans fp) b env ((k.append g).align ha) ptr span off sz
  rw [r0,e,fp] at last
  exact ⟨t,(k.append g).append j,last⟩

def startMemory (l : StackMap) (cur : Cursor) (m : Memory) (p : W) :=
  writeLE (IR.jumpRecord m p (l.atCell (16+(firstStack cur : Int))) (l.atCell (-256)) (l.atCell (-128)))
    (p.toNat+24) 8 (word (residue (packedOffsets cur))).toNat

theorem vastart_run (a : ISA) (b : Bool) (env : Kernel) (ha : s.pc%4 = 0)
    (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) {r : Nat} (ptr : v r = some p)
    (span : PublicSpan l p 32 true) (cur : Cursor) :
    ∃ t, CodePath a b env s (cursorStart cur (slot r)) t ∧
      DataRel l v (startMemory l cur m p) tr t.storage view a mode flags := by
  obtain ⟨u,k,h1⟩ := h.frameField ok fp b env ha ptr span 0 (by decide) (16+(firstStack cur : Int))
  obtain ⟨w,g,h2⟩ := h1.frameField ok (k.fp.trans fp) b env (k.align ha) ptr span 8 (by decide) (-256)
  have pre := k.append g
  obtain ⟨y,j,h3⟩ := h2.frameField ok (pre.fp.trans fp) b env (pre.align ha) ptr span 16 (by decide) (-128)
  have pre' := pre.append j
  obtain ⟨z,f,r0,m'⟩ := Projected.const a b env y (pre'.align ha) (packedOffsets cur)
  rw [← m'] at h3
  have head := pre'.append f
  obtain ⟨t,i,last⟩ := h3.storeField ok (head.fp.trans fp) b env (head.align ha) ptr span 24 (by decide)
  rw [r0] at last
  refine ⟨t,?_,last⟩
  simpa only [cursorStart,List.append_assoc,firstStack,packedOffsets] using head.append i

theorem vacopy_run (a : ISA) (b : Bool) (env : Kernel) (ha : s.pc%4 = 0)
    (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) {r k : Nat} {q : W} (dst : v r = some p) (src : v k = some q)
    (wr : PublicSpan l p 32 true) (rd : PublicSpan l q 32 false)
    (init : ∀ j < 32, (m (q.toNat+j)).isSome = true) (sep : DisjointBytes p.toNat 32 q.toNat 32) :
    ∃ t, CodePath a b env s (copyCells (slot r) true 0 (slot k) true 0 32) t ∧
      DataRel l v (blit m p.toNat q.toNat 32) tr t.storage view a mode flags := by
  have permit := h.perms ok
  have valid : CopyOK s (s.reg a.fp) (slot r) true 0 (slot k) true 0 p q 32 := by
    rw [fp]
    constructor
    · unfold Source; rw [ok.level.slot_eq]; exact h.slot_read ok dst
    · unfold Source; rw [ok.level.slot_eq]; exact h.slot_read ok src
    · rw [cell_zero]; exact rd.span permit
    · rw [cell_zero]; exact wr.span permit
    · intro j hj; rw [cell_zero]
      change (s.storage.mem _).isSome = _
      rw [h.user _ (rd.visible j hj)]; exact init j hj
    · rw [cell_zero,cell_zero]; exact sep
    · rw [cell_zero]; exact fun _ => wr.slot ok (by decide) (h.slots _ _ dst).1
    · rw [cell_zero]; exact fun _ => wr.slot ok (by decide) (h.slots _ _ src).1
  obtain ⟨t,c,st⟩ := copyCells_run a b env s ha valid
  rw [cell_zero,cell_zero] at st
  have pub (j) (a : p.toNat ≤ j ∧ j < p.toNat+32) : l.public j := by
    simpa [Nat.add_sub_of_le a.1] using wr.visible (j-p.toNat) (by omega)
  refine ⟨t,c,?_⟩
  rw [st]
  refine ⟨?_,?_,?_,h.trace,h.rd,h.wr,h.obs,⟨h.fp.mode_eq,h.fp.flags_eq,h.fp.reserved⟩,?_⟩
  · intro r x hv
    obtain ⟨hr,read⟩ := h.slots _ _ hv
    refine ⟨hr,Eq.trans ?_ read⟩
    apply readLE_ext
    intro j lo hi
    exact if_neg (fun a => (pub j a).1 (ok.level.inside hr lo hi).1)
  · intro j vis
    change blit s.storage.mem _ _ _ _ = _
    unfold blit
    split
    · exact h.user _ (rd.visible _ (by omega))
    · exact h.user _ vis
  · intro j pin
    exact (if_neg (fun a => (pub j a).2.1 pin)).trans (h.pinned j pin)
  · intro j lo hi
    change (blit s.storage.mem _ _ _ j).isSome = _
    have np := (ok.work_private (j := j) (by unfold StackMap.work; omega)).1
    rw [blit,if_neg (fun a => np (pub j a))]
    exact h.warm j lo hi

end Dual
