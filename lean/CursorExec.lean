-- SPDX-License-Identifier: Apache-2.0
import CursorMem

namespace Dual.CursorAction

theorem prefix_read {m : Memory} {p k n x y : Nat} (lo : readLE m p k = some x)
    (hi : readLE m p (k+n) = some y) : ∃ z, y = x + 256^k*z := by
  induction k generalizing p x y with
  | zero => simp only [readLE,Option.some.injEq] at lo; exact ⟨y,by simp [← lo]⟩
  | succ k ih =>
    rw [Nat.succ_add] at hi
    simp only [readLE,bind,Option.bind_eq_some,pure,Option.some.injEq] at lo hi
    obtain ⟨b,hb,x,hx,rfl⟩ := lo
    obtain ⟨c,hc,y,hy,rfl⟩ := hi
    obtain ⟨z,rfl⟩ := ih hx hy
    rw [← Option.some.inj (hb.symm.trans hc)]
    exact ⟨z,by rw [Nat.mul_add,Nat.pow_succ',Nat.mul_assoc,Nat.add_assoc]⟩

theorem sign_low {m : Memory} {p x y : Nat} (lo : readLE m p 4 = some x)
    (hi : readLE m p 8 = some y) : sext 32 (word y) = sext 32 (word x) := by
  obtain ⟨z,rfl⟩ := prefix_read (n := 4) lo hi
  apply congrArg (BitVec.signExtend 64)
  apply BitVec.eq_of_toNat_eq
  have pow : 256^4 = 2^32 := by decide
  simp only [word,BitVec.toNat_setWidth,BitVec.toNat_ofNat,pow]
  rw [Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 by decide),
      Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 by decide),Nat.add_mul_mod_self_left]

variable {l : StackMap} {i : Ins} {old m : Memory} {s : State} {a : ISA}
  {d e f : Int} {env : Kernel} {b : Bool} {ps : Code} {x : W}

theorem Match.signed (h : Match l i old m s.storage.mem) (perm : Perms l s.storage)
    (rd : Range l (l.atCell e) 8 false) (init : Defined m (l.atCell e) 4)
    (lo : l.level.fp ≤ (l.atCell e).toNat+40) (hi : (l.atCell e).toNat+7+24 < l.level.fp) :
    ∃ y, QuietRead s (l.atCell e) y ∧ sext 32 y = sext 32 (get32 (word l.level.fp) m e) := by
  have full : Defined s.storage.mem (l.atCell e) 8 := by
    intro j hj; exact h.warm _ (by omega) (by omega)
  obtain ⟨v,hv⟩ := readLE_exists init
  have hl := (readLE_ext (h.equal init)).trans hv
  obtain ⟨y,hy⟩ := readLE_exists full
  have r := rd.span perm
  refine ⟨word y,⟨⟨r.size,r.perm,fun _ => ?_⟩,r.silent 0 (by decide)⟩,?_⟩
  · exact hy.trans (congrArg some (Nat.mod_eq_of_lt (show y < 2^64 from readLE_bound hy)).symm)
  · change sext 32 (word y) = sext 32 (word ((readLE m (l.atCell e).toNat 4).getD 0))
    rw [hv,Option.getD_some]; exact sign_low hl hy

def Executes (a : ISA) (b : Bool) (env : Kernel) (l : StackMap) (i : Ins) (old : Memory)
    (s : State) (ps : Code) (out : Memory) :=
  ∃ t, CodePath a b env s ps t ∧ t.storage = {s.storage with mem := t.storage.mem} ∧
    Match l i old out t.storage.mem

theorem store_result (ha : s.pc%4 = 0) (fp : s.reg a.fp = word l.level.fp) (perm : Perms l s.storage)
    (h : Match l i old m s.storage.mem) (wr : Writable l i (l.atCell d) 8)
    (pre : ∃ u, CodePath a b env s ps u ∧ u.reg 0 = x ∧ u.storage = s.storage) :
    Executes a b env l i old s (ps ++ writeSlot d) (put (word l.level.fp) m d x) := by
  obtain ⟨u,k,val,st⟩ := pre
  have p := wr.1.span perm
  obtain ⟨t,g,post⟩ := Projected.write a b env u (k.align ha) d
    (by rw [k.fp,fp,st]; exact ⟨p.size,p.perm,by simp⟩)
  rw [k.fp,fp,st,val] at post
  have eq : t.storage = {s.storage with mem := writeLE s.storage.mem (l.atCell d).toNat 8 x.toNat} := by
    have q : s.storage.obs (cell (word l.level.fp) d).toNat = false := p.silent 0 (by decide)
    rw [post]; simp only [Storage.after,q,if_true,Bool.false_eq_true,if_false]; rfl
  exact ⟨t,k.append g,by rw [eq],by rw [eq]; exact h.write wr x⟩

theorem evalSigned (a : ISA) (b : Bool) (env : Kernel) (ha : s.pc%4 = 0) :
    ∃ t, CodePath a b env s (norm 4 true) t ∧ t.reg 0 = sext 32 (s.reg 0) ∧ t.storage = s.storage := by
  cases b
  · obtain ⟨t,k,r,z,_⟩ := Seq.extend a env s ha 4 true (by decide)
    exact ⟨t,⟨k⟩,r,z⟩
  · exact Projected.norm32 a env s ha true

theorem evalCopy (a : ISA) (b : Bool) (env : Kernel) (ha : s.pc%4 = 0)
    (fp : s.reg a.fp = word l.level.fp) (perm : Perms l s.storage)
    (h : Match l i old m s.storage.mem) {di si off delta n}
    (safe : Safe l i m (.copy d di off e si delta n)) :
    Executes a b env l i old s (copyCells d di off e si delta n)
      (eval (word l.level.fp) m (.copy d di off e si delta n)) := by
  obtain ⟨dst,src,wr,rd,dis,stable⟩ := safe
  let dp := ptr l m d di
  let sp := ptr l m e si
  have r := rd.1.span perm
  have w := wr.1.span perm
  have init := h.init rd.2
  have dptr : Source s (s.reg a.fp) d di dp := by rw [fp]; exact h.source perm dst
  have sptr : Source s (s.reg a.fp) e si sp := by rw [fp]; exact h.source perm src
  suffices ∃ t, CodePath a b env s (copyCells d di off e si delta n) t ∧
      t.storage = {s.storage with mem := blit s.storage.mem (cell dp off).toNat (cell sp delta).toNat n} by
    obtain ⟨t,k,st⟩ := this
    exact ⟨t,k,by rw [st],by rw [st]; exact h.copy wr rd.2⟩
  rcases stable with ⟨dd,ds⟩|⟨rfl,od,os⟩
  · exact copyCells_run a b env s ha ⟨dptr,sptr,r,w,init,dis,by rw [fp]; exact dd,by rw [fp]; exact ds⟩
  · rw [single_copy od os]
    let x := word ((readLE s.storage.mem (cell sp delta).toNat 8).getD 0)
    have read : readLE s.storage.mem (cell sp delta).toNat 8 = some x.toNat := read_word init
    rw [blit_word read]
    exact chunk_run a b env s ha off delta (by decide) dptr sptr x
      ⟨r.size,r.perm,fun _ => read⟩ ⟨w.size,w.perm,by simp⟩ (r.silent 0 (by decide)) (w.silent 0 (by decide))

theorem action_run (a : ISA) (b : Bool) (env : Kernel) (ha : s.pc%4 = 0)
    (fp : s.reg a.fp = word l.level.fp) (perm : Perms l s.storage)
    (h : Match l i old m s.storage.mem) {op : CursorAction} (safe : Safe l i m op) :
    Executes a b env l i old s op.code (eval (word l.level.fp) m op) := by
  cases op with
  | lit d n =>
    exact store_result ha fp perm h safe (Projected.const a b env s ha n)
  | bin d op e f =>
    obtain ⟨wr,le,ri⟩ := safe
    exact store_result ha fp perm h wr (binary_value a b env ha op e f _ _
      (by rw [fp]; exact h.read perm le) (by rw [fp]; exact h.read perm ri))
  | unary d op e =>
    cases op with
    | move =>
      obtain ⟨wr,rd⟩ := safe
      obtain ⟨t,k,r,_,z⟩ := Projected.read a b env s ha e _ (by rw [fp]; exact h.read perm rd)
      exact store_result ha fp perm h wr ⟨t,k,r,z⟩
    | neg =>
      obtain ⟨wr,rd⟩ := safe
      obtain ⟨u,k,r,_,z⟩ := Projected.read a b env s ha e _ (by rw [fp]; exact h.read perm rd)
      obtain ⟨t,g,val,st⟩ := Projected.scalar a b env u (k.align ha) .neg
      rw [r] at val
      exact store_result ha fp perm h wr ⟨t,k.append g,val,st.trans z⟩
    | signed32 =>
      obtain ⟨wr,rd,init,lo,hi⟩ := safe
      obtain ⟨y,read,eq⟩ := h.signed perm rd init lo hi
      obtain ⟨u,k,r,_,z⟩ := Projected.read a b env s ha e y (by rw [fp]; exact read)
      obtain ⟨t,g,val,st⟩ := evalSigned a b env (k.align ha)
      rw [r,eq] at val
      exact store_result ha fp perm h wr ⟨t,k.append g,val,st.trans z⟩
  | copy => exact evalCopy a b env ha fp perm h safe

theorem actions_run (a : ISA) (b : Bool) (env : Kernel) (ha : s.pc%4 = 0)
    (fp : s.reg a.fp = word l.level.fp) (perm : Perms l s.storage)
    (h : Match l i old m s.storage.mem) {ops : List CursorAction} (safe : SafeList l i m ops) :
    Executes a b env l i old s (ops.flatMap code) (ops.foldl (eval (word l.level.fp)) m) := by
  induction ops generalizing m s with
  | nil => exact ⟨s,CodePath.nil _ _ _ _,rfl,h⟩
  | cons op ops ih =>
    obtain ⟨hd,tl⟩ := safe
    obtain ⟨u,k,z,r⟩ := action_run a b env ha fp perm h hd
    have p : Perms l u.storage := by rw [z]; exact ⟨perm.valid,perm.rd,perm.wr,perm.obs⟩
    obtain ⟨t,g,y,q⟩ := ih (k.align ha) (k.fp.trans fp) p r tl
    exact ⟨t,k.append g,y.trans (by rw [z]),q⟩

end Dual.CursorAction
