-- SPDX-License-Identifier: Apache-2.0
import CellAddr
import Bytes

namespace Dual

theorem chunk_run (a : ISA) (b : Bool) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    {dst di src si dp sp} (doff soff : Int) {w : Nat} (hw : Width w)
    (d : Source s (s.reg a.fp) dst di dp) (r : Source s (s.reg a.fp) src si sp) (x : W)
    (rd : s.storage.valid (cell sp soff) w false x) (wr : s.storage.valid (cell dp doff) w true x)
    (qs : s.storage.obs (cell sp soff).toNat = false) (qd : s.storage.obs (cell dp doff).toNat = false) :
    ∃ t, CodePath a b env s (chunk dst di doff src si soff w) t ∧
      t.storage = {s.storage with mem := writeLE s.mem (cell dp doff).toNat w x.toNat} := by
  obtain ⟨u,k,p,_,m⟩ := cellAddr_run a b env s ha _ _ soff _ r
  obtain ⟨v,g,q,n,_⟩ := Projected.memPtr a b env u (k.align ha)
  obtain ⟨w',h,z,y⟩ := Projected.memory a b env v ((k.append g).align ha) w false x hw
    (by rw [q,p,n,m]; exact rd) (by simp)
  rw [q,p,n,m] at z
  have kept : w'.storage = s.storage := z.trans (by simp [Storage.after,qs])
  have pre := (k.append g).append h
  obtain ⟨u',j,val,same⟩ := Projected.save a b env w' (pre.align ha)
  have m1 := same.trans kept
  have pre1 := pre.append j
  obtain ⟨v',i,addr,r2,m2⟩ := cellAddr_run a b env u' (pre1.align ha) dst di doff dp
    (by rw [pre1.fp]; exact d.transport m1)
  have pre2 := pre1.append i
  obtain ⟨z',f,e,m3,r3⟩ := Projected.memPtr a b env v' (pre2.align ha)
  have pre3 := pre2.append f
  obtain ⟨t,l,last,_⟩ := Projected.memory a b env z' (pre3.align ha) w true x hw
    (by rw [e,addr,m3,m2,m1]; exact wr) (fun _ => r3.trans (r2.trans (val.trans (y rfl))))
  rw [e,addr,m3,m2,m1] at last
  exact ⟨t,pre3.append l,last.trans (by simp [Storage.after,qd]; rfl)⟩

theorem move_width (a b : Int) {n : Nat} (hn : 0 < n) :
    Width (moveWidth a b n) ∧ 0 < moveWidth a b n ∧ moveWidth a b n ≤ n := by
  unfold moveWidth
  cases h : List.find? _ _ with
  | none => exact ⟨by decide,by decide,hn⟩
  | some w =>
    have mem := List.mem_of_find?_eq_some h
    have hw := List.find?_some h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
    exact ⟨by rcases mem with rfl|rfl|rfl <;> decide,by change 0 < w; omega,hw.1.1⟩

theorem Source.blit {s u : State} {fp d ind base dst src pos n}
    (h : Source s fp d ind base) (st : u.storage = {s.storage with mem := blit s.mem dst src pos})
    (le : pos ≤ n) (sep : ind = true → DisjointBytes dst n (cell fp d).toNat 8) :
    Source u fp d ind base := by
  cases ind
  · exact h
  change QuietRead s _ _ at h
  change u.storage.valid (cell fp d) 8 false base ∧ u.storage.obs _ = false
  rw [st]
  refine ⟨⟨h.1.1,h.1.2.1,fun _ => Eq.trans ?_ (h.1.2.2 rfl)⟩,h.2⟩
  have dis := sep rfl
  unfold DisjointBytes at dis
  apply readLE_ext
  intro j lo hi
  exact blit_outside (by omega)

structure CopyOK (s : State) (fp : W) (dst : Int) (di : Bool) (doff src : Int)
    (si : Bool) (soff : Int) (dp sp : W) (n : Nat) : Prop where
  dest : Source s fp dst di dp
  source : Source s fp src si sp
  rd : Span s.storage (cell sp soff) n false
  wr : Span s.storage (cell dp doff) n true
  init : ∀ j < n, (s.mem ((cell sp soff).toNat+j)).isSome = true
  distinct : DisjointBytes (cell dp doff).toNat n (cell sp soff).toNat n
  keepDst : di = true → DisjointBytes (cell dp doff).toNat n (cell fp dst).toNat 8
  keepSrc : si = true → DisjointBytes (cell dp doff).toNat n (cell fp src).toNat 8

theorem copyCells_run (a : ISA) (b : Bool) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    {dst di doff src si soff dp sp n}
    (ok : CopyOK s (s.reg a.fp) dst di doff src si soff dp sp n) :
    ∃ t, CodePath a b env s (copyCells dst di doff src si soff n) t ∧
      t.storage = {s.storage with mem := blit s.mem (cell dp doff).toNat (cell sp soff).toNat n} := by
  let D := (cell dp doff).toNat
  let S := (cell sp soff).toNat
  let result := fun pos => {s.storage with mem := blit s.mem D S pos}
  suffices go : ∀ fuel pos, pos ≤ n → n ≤ pos+fuel → ∀ u : State, u.pc%4 = 0 →
      u.reg a.fp = s.reg a.fp → u.storage = result pos →
      ∃ t, CodePath a b env u (copyCells.copy dst di doff src si soff n fuel pos) t ∧
        t.storage = result n by
    exact go n 0 (by omega) (by omega) s ha rfl (by simp [result,blit_zero]; rfl)
  intro fuel
  induction fuel with
  | zero =>
    intro pos le lim u _ _ m
    exact ⟨u,.nil _ _ _ _,by rw [m,show pos = n by omega]⟩
  | succ k ih =>
    intro pos le lim u ua fp st
    rw [copyCells.copy.eq_2]
    split
    · exact ⟨u,.nil _ _ _ _,by rw [st,show pos = n by omega]⟩
    let w := moveWidth ((if di then 0 else dst)+doff+pos) ((if si then 0 else src)+soff+pos) (n-pos)
    obtain ⟨hw,hpos,small⟩ : Width w ∧ 0 < w ∧ w ≤ n-pos := move_width _ _ (by omega)
    have dsize : D+n ≤ 2^64 := ok.wr.size
    have ssize : S+n ≤ 2^64 := ok.rd.size
    have ds : (cell dp (doff+pos)).toNat = D+pos :=
      cell_nat _ _ _ (by change D+pos < _; omega)
    have ss : (cell sp (soff+pos)).toNat = S+pos :=
      cell_nat _ _ _ (by change S+pos < _; omega)
    obtain ⟨x,read⟩ := readLE_exists (m := s.mem) (p := S+pos) (n := w)
      (by intro j hj; rw [Nat.add_assoc]; exact ok.init _ (by omega))
    have fit : (word x).toNat = x := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (readLE_bound read) (width_bound hw))
    have rd : u.storage.valid (cell sp (soff+pos)) w false (word x) := by
      unfold Storage.valid
      rw [ss,st,fit]
      refine ⟨by omega,?_,fun _ => Eq.trans ?_ read⟩
      · intro j hj; rw [Nat.add_assoc]; exact ok.rd.perm _ (by omega)
      have distinct : DisjointBytes D n S n := ok.distinct
      unfold DisjointBytes at distinct
      apply readLE_ext
      intro j lo hi; exact blit_outside (by omega)
    have wr : u.storage.valid (cell dp (doff+pos)) w true (word x) := by
      unfold Storage.valid
      rw [ds,st]
      refine ⟨by omega,?_,by simp⟩
      intro j hj; rw [Nat.add_assoc]; exact ok.wr.perm _ (by omega)
    have dest := ok.dest.blit (u := u) st le ok.keepDst
    have source := ok.source.blit (u := u) st le ok.keepSrc
    rw [← fp] at dest source
    obtain ⟨v,g,m⟩ := chunk_run a b env u ua (doff+pos) (soff+pos) hw dest source (word x) rd wr
      (by rw [st,ss]; exact ok.rd.silent pos (by omega))
      (by rw [st,ds]; exact ok.wr.silent pos (by omega))
    have next : v.storage = result (pos+w) := by
      rw [m,ds,fit,st,show u.mem = blit s.mem D S pos from congrArg Storage.mem st,blit_step read]
    obtain ⟨t,h,e⟩ := ih (pos+w) (by omega) (by omega) v (g.align ua) (g.fp.trans fp) next
    exact ⟨t,g.append h,e⟩

end Dual
