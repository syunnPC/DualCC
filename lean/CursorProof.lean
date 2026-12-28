-- SPDX-License-Identifier: Apache-2.0
import CursorExec

namespace Dual

open CursorAction

structure CursorInput (l : StackMap) (v : IR.Registers) (m image : Memory) : Prop where
  public : ∀ j, l.public j → image j = m j
  origin : ∀ j b, image j = some b →
    (l.public j ∧ m j = some b) ∨ (l.pinned j ∧ l.saved j = some b) ∨
    ∃ r x k, v r = some x ∧ k < 8 ∧ j = (l.level.slotAddr r).toNat+k ∧ b = (x.toNat / 256^k).toUInt8

variable {l : StackMap} {i : Ins} {m image : Memory} {v : IR.Registers} {tr : List Event}
  {a : ISA} {view : EventView} {mode flags : W} {s : State} {st : Storage}

theorem CursorInput.start (input : CursorInput l v m image) (i : Ins)
    (h : DataRel l v m tr st view a mode flags) : Match l i st.mem image st.mem := by
  refine ⟨?_,fun j vis => (h.user j vis).trans (input.public j vis).symm,h.warm,fun _ _ => rfl⟩
  intro j b val
  rcases input.origin _ _ val with ⟨vis,r⟩|⟨pin,r⟩|⟨r,x,k,hv,hk,rfl,rfl⟩
  · exact (h.user j vis).trans r
  · exact (h.pinned j pin).trans r
  · exact readLE_byte (h.slots _ _ hv).2 hk

def argValues (l : StackMap) (v : IR.Registers) (i : Ins) (out : Memory) :=
  if i.ty.object then v else putValue v i.d (get (word l.level.fp) out (slot i.d))

-- The result of a scalar lane layout must fit the declared register width.
def ScalarLayout (l : StackMap) (f : Func) (i : Ins) (out : Memory) :=
  i.ty.object = false → i.d < l.level.count ∧ Defined out (l.atCell (slot i.d)) 8 ∧
    (get (word l.level.fp) out (slot i.d)).toNat < 2^((f.reg i.d).width*8)

theorem CursorAction.Match.data {f : Func} {out real : Memory}
    (h : Match l i st.mem out real) (ok : l.Valid) (count : l.level.count = f.regs.size)
    (init : DataRel l v m tr st view a mode flags) (layout : ScalarLayout l f i out) :
    DataRel l (argValues l v i out) (IR.argMemory (word l.level.fp) f m out) tr
      {st with mem := real} view a mode flags := by
  have keep (r x) (hv : v r = some x) (ne : i.ty.object = false → r ≠ i.d) :
      r < l.level.count ∧ readLE real (l.level.slotAddr r).toNat 8 = some x.toNat := by
    obtain ⟨hr,rd⟩ := init.slots _ _ hv
    refine ⟨hr,Eq.trans ?_ rd⟩
    apply readLE_ext
    intro j lo hi
    apply h.kept
    rintro (pub|work|⟨scalar,dlo,dhi⟩)
    · exact pub.1 (ok.level.inside hr lo hi).1
    · exact ok.work_slot work hr lo hi
    · have := ok.level.disjoint hr (layout scalar).1 (ne scalar)
      omega
  refine ⟨?_,?_,?_,init.trace,init.rd,init.wr,init.obs,
    ⟨init.fp.mode_eq,init.fp.flags_eq,init.fp.reserved⟩,h.warm⟩
  · intro r x hv
    simp only [argValues,putValue,beq_iff_eq] at hv
    split at hv
    · rename_i obj; exact keep _ _ hv (by simp [obj])
    · rename_i obj
      have scalar := Bool.eq_false_iff.mpr obj
      simp only [putValue,beq_iff_eq] at hv
      split at hv
      · rename_i e; subst r; cases hv
        obtain ⟨hr,rd,_⟩ := layout scalar
        rw [← ok.level.slot_eq]
        exact ⟨hr,(readLE_ext (h.equal rd)).trans (read_word rd)⟩
      · rename_i ne; exact keep _ _ hv (fun _ => ne)
  · intro j pub
    have fp : (word l.level.fp).toNat = l.level.fp := Nat.mod_eq_of_lt (by have := ok.level.2.2.1; omega)
    have off := pub.1; unfold Level.privateAt at off
    rw [IR.argMemory,fp,← count,if_neg off]; exact h.user j pub
  · intro j pin
    refine Eq.trans (h.kept j ?_) (init.pinned _ pin)
    rintro (pub|work|⟨scalar,lo,hi⟩)
    · exact pub.2.1 pin
    · exact (ok.work_private work).2 pin
    · have := ok.level.addr (layout scalar).1
      rcases pin with k|⟨c,mem,k⟩
      · omega
      · have := ok.above c mem j k
        omega

end Dual
