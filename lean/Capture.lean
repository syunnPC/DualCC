-- SPDX-License-Identifier: Apache-2.0
import Records
import Templates

namespace Dual

def savePointer (fp : Bool) :=
  if fp then [x86 0x4889e8,arm 0xaa1d03e0] else [x86 0x4889e0,arm 0x910003e0]

theorem save_pointer_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (bp : Bool) :
    ∃ t, Chain a env s (savePointer bp) t ∧
      t.reg 0 = s.reg (if bp then a.fp else a.sp) ∧ t.storage = s.storage := by
  cases a <;> cases bp
  · have k := move_X env s 72 137 224 4 0 (by intro; rfl)
    have g := norm_tail_X env ((s.advance 4).put 0 (s.reg 4)) 0x910003e0
    exact ⟨_,⟨⟨_,k.append g⟩,rfl,rfl⟩,rfl,rfl⟩
  · have k := move_X env s 72 137 232 5 0 (by intro; rfl)
    have g := norm_tail_X env ((s.advance 4).put 0 (s.reg 5)) 0xaa1d03e0
    exact ⟨_,⟨⟨_,k.append g⟩,rfl,rfl⟩,rfl,rfl⟩
  · let u := page s 72 137 224
    have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
    have k := skip_one_A env s ha 72 137 224
    have g := arm_straight env u ua 224 3 0 145 (.mov 0 31)
      (((wrapper u).advance 4).put 0 (s.reg 31)) rfl rfl rfl
    exact ⟨_,⟨⟨_,k.append g⟩,rfl,rfl⟩,rfl,rfl⟩
  · let u := page s 72 137 232
    have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
    have k := skip_one_A env s ha 72 137 232
    have g := arm_straight env u ua 224 3 29 170 (.mov 0 29)
      (((wrapper u).advance 4).put 0 (s.reg 29)) rfl rfl rfl
    exact ⟨_,⟨⟨_,k.append g⟩,rfl,rfl⟩,rfl,rfl⟩

variable {l : StackMap} {s : State} {v : IR.Registers} {m : Memory} {tr : List Event}
  {mode flags p : W} {view : EventView}

theorem DataRel.putReg {a : ISA} (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (env : Kernel) (ha : s.pc%4 = 0) (f : Func)
    {r : Nat} (hr : r < l.level.count) (hw : Width (f.reg r).width) :
    ∃ t, Chain a env s (writeReg f r) t ∧
      DataRel l (putValue v r (zext ((f.reg r).width*8) (s.reg 0))) m tr t.storage view a mode flags := by
  obtain ⟨t,k,e⟩ := Seq.writeReg_value a env s ha f r hw
    (by rw [fp,ok.level.slot_eq]; exact h.slot_writable ok hr)
  rw [fp,ok.level.slot_eq] at e
  exact ⟨t,k,by rw [e]; exact h.write ok hr _⟩

theorem capture_run (a : ISA) (env : Kernel) (ha : s.pc%4 = 0)
    (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (f : Func) (i : Ins) (ptr : v i.a = some p)
    (span : PublicSpan l p 24 true) (dest : i.d < l.level.count) (width : Width (f.reg i.d).width) :
    ∃ t, Chain a env s (capture f i) t ∧ DataRel l (putValue v i.d 0)
      (IR.jumpRecord m p (s.reg a.tmp) (s.reg a.sp) (s.reg a.fp)) tr t.storage view a mode flags := by
  obtain ⟨u,k,r,m1,_⟩ := Seq.toValue a env s ha
  rw [← m1] at h
  obtain ⟨u',g,h1⟩ := h.storeField ok (k.fp.trans fp) false env (k.align ha) ptr span 0 (by decide)
  rw [r] at h1
  have pre := k.append (show Chain a env u (storeV (slot i.a) 0) u' from g.toChain)
  obtain ⟨w,j,y,m2⟩ := save_pointer_run a env u' (pre.align ha) false
  have head := pre.append j
  rw [← m2] at h1
  obtain ⟨w',z,h2⟩ := h1.storeField ok (head.fp.trans fp) false env (head.align ha) ptr span 8 (by decide)
  rw [show w.reg 0 = s.reg a.sp from y.trans pre.sp] at h2
  have pre2 := head.append (show Chain a env w (storeV (slot i.a) 8) w' from z.toChain)
  obtain ⟨y',g',e,m3⟩ := save_pointer_run a env w' (pre2.align ha) true
  have head2 := pre2.append g'
  rw [← m3] at h2
  obtain ⟨z',j',h3⟩ := h2.storeField ok (head2.fp.trans fp) false env (head2.align ha) ptr span 16 (by decide)
  rw [show y'.reg 0 = s.reg a.fp from e.trans pre2.fp] at h3
  have pre3 := head2.append (show Chain a env y' (storeV (slot i.a) 16) z' from j'.toChain)
  obtain ⟨w0,g0,r0,m0,_⟩ := Seq.literal a env z' (pre3.align ha) 0
  rw [← m0] at h3
  have last := pre3.append g0
  obtain ⟨t,g4,h4⟩ := h3.putReg ok (last.fp.trans fp) env (last.align ha) f dest width
  rw [r0,show zext ((f.reg i.d).width*8) (word (residue 0)) = 0 by
    change zext _ 0 = 0; simp [zext]] at h4
  exact ⟨t,last.append g4,h4⟩

theorem save_run (a : ISA) (env : Kernel) (ha : s.pc%4 = 0)
    (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (f : Func) (i : Ins) (ptr : v i.a = some p)
    (span : PublicSpan l p 24 true) (dest : i.d < l.level.count) (width : Width (f.reg i.d).width)
    {rom : ROM} {base pc target : Nat} (hp : s.pc = base+pc) (fit : base+target < 2^64)
    (code : At rom s.pc (raw (saveCode f i pc target))) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧ t.pc = base+target ∧
      t.reg a.fp = s.reg a.fp ∧ t.reg a.sp = s.reg a.sp ∧ DataRel l (putValue v i.d 0)
      (IR.jumpRecord m p (word (base+stubPC f i pc)) (s.reg a.sp) (s.reg a.fp))
      tr t.storage view a mode flags := by
  obtain ⟨u,k,q,m1,_⟩ := Seq.symbol a env s ha base pc (stubPC f i pc) hp
  rw [← m1] at h
  obtain ⟨v',g,post⟩ := capture_run a env (k.align ha) h ok (k.fp.trans fp) f i ptr span dest width
  rw [q,k.sp,k.fp] at post
  have kg := k.append g
  unfold saveCode at code
  obtain ⟨n,run,tail⟩ := kg.split code
  have pos : v'.pc = base+(pc+128+(raw (capture f i)).length) := by
    rw [kg.pc,hp,raw_append,List.length_append,show (raw (address pc (stubPC f i pc))).length = 128 from rfl]
    simp only [Nat.add_assoc]
  obtain ⟨j,t,hj,r,e,z⟩ := Seq.go a env (kg.align ha) _ _ _ pos fit tail
  exact ⟨_,t,by omega,steps_append run r,e,z.fp.trans kg.fp,z.sp.trans kg.sp,by rw [z.storage]; exact post⟩

theorem stub_run (a : ISA) (env : Kernel) (ha : s.pc%4 = 0)
    (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (f : Func) (d : Nat)
    (dest : d < l.level.count) (width : Width (f.reg d).width)
    {rom : ROM} {base pc target : Nat} (hp : s.pc = base+pc) (fit : base+target < 2^64)
    (code : At rom s.pc (raw (stubCode f d pc target))) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧ t.pc = base+target ∧
      t.reg a.fp = s.reg a.fp ∧ t.reg a.sp = s.reg a.sp ∧
      DataRel l (putValue v d (zext ((f.reg d).width*8) (s.reg 0))) m tr t.storage view a mode flags := by
  obtain ⟨u,k,post⟩ := h.putReg ok fp env ha f dest width
  unfold stubCode at code
  obtain ⟨n,run,tail⟩ := k.split code
  obtain ⟨j,t,hj,r,e,z⟩ := Seq.go a env (k.align ha) base (pc+(raw (writeReg f d)).length) target
    (by rw [k.pc,hp,Nat.add_assoc]) fit tail
  exact ⟨_,t,by omega,steps_append run r,e,z.fp.trans k.fp,z.sp.trans k.sp,by rw [z.storage]; exact post⟩

end Dual
