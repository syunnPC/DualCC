-- SPDX-License-Identifier: Apache-2.0
import CallTransfer
import EffectsMath

namespace Dual

def resumeLoad (bp : Bool) :=
  if bp then [x86 0x498b2b,arm 0xf940023d] else [x86 0x4d8b1b,arm 0xf9400231]

theorem resume_load (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (bp : Bool) (x : W)
    (ld : QuietRead s (s.reg a.tmp) x) :
    ∃ n t, Straight (a.machine env) n s (raw (resumeLoad bp)) t ∧
      t.storage = s.storage ∧ t.reg 2 = s.reg 2 ∧ t.reg a.sp = s.reg a.sp ∧
      t.reg a.fp = (if bp then x else s.reg a.fp) ∧ (bp = false → t.reg a.tmp = x) := by
  cases a with
  | amd64 =>
    let w := s.advance 3
    let r := if bp then 5 else 11
    have shape : ∃ a b c n, raw (resumeLoad bp) = [a,b,c,0x90] ++ (arm n).bytes ∧
        X64.Decodes [a,b,c] (.mem true false 8 r 11) := by
      cases bp
      · exact ⟨77,139,27,0xf9400231,rfl,by intro; rfl⟩
      · exact ⟨73,139,43,0xf940023d,rfl,by intro; rfl⟩
    obtain ⟨b,c,d,n,eq,dec⟩ := shape
    have e : X64.eval env (.mem true false 8 r 11) w = some (w.put r x) := by
      have read : w.load (w.reg 11) 8 = some (x.toNat,w) := (ld.transport (t := w) rfl).load
      simp [X64.eval,State.memOp,read,word]
    have k := x3_straight env s _ _ _ _ _ dec e rfl
    have l := norm_tail_X env ((w.put r x).advance 1) n
    rw [eq]
    refine ⟨_,_,k.append l,rfl,?_,?_,?_,?_⟩
    all_goals cases bp <;> first | rfl | (intro; rfl) | nofun
  | arm64 =>
    cases bp
    · let u := page s 77 139 27
      have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
      let w := (wrapper u).advance 4
      have read : w.load ((wrapper u).reg 17) 8 = some (x.toNat,w) := (ld.transport (t := w) rfl).load
      have e : A64.eval env (.mem true false 8 17 17) (wrapper u) = some (w.put 17 x) := by
        change w.memOp true false 17 ((wrapper u).reg 17) 8 = _
        simp [State.memOp,read,word]
      have l := skip_one_A env s ha 77 139 27
      have m := arm_straight env u ua 0x31 2 0x40 0xf9 _ _ rfl e rfl
      exact ⟨_,_,l.append m,rfl,rfl,rfl,rfl,fun _ => rfl⟩
    · let u := page s 73 139 43
      have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
      let w := (wrapper u).advance 4
      have read : w.load ((wrapper u).reg 17) 8 = some (x.toNat,w) := (ld.transport (t := w) rfl).load
      have e : A64.eval env (.mem true false 8 29 17) (wrapper u) = some (w.put 29 x) := by
        change w.memOp true false 29 ((wrapper u).reg 17) 8 = _
        simp [State.memOp,read,word]
      have l := skip_one_A env s ha 73 139 43
      have m := arm_straight env u ua 0x3d 2 0x40 0xf9 _ _ rfl e rfl
      exact ⟨_,_,l.append m,rfl,rfl,rfl,rfl,by nofun⟩

def resumeSP := [x86 0x4889d4,arm 0x9100005f]

theorem resume_sp (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) :
    ∃ n t, Straight (a.machine env) n s (raw resumeSP) t ∧
      t.storage = s.storage ∧ t.reg a.sp = s.reg 2 ∧ t.reg a.fp = s.reg a.fp := by
  cases a with
  | amd64 =>
    have k := move_X env s 72 137 212 2 4 (by intro; rfl)
    have l := norm_tail_X env ((s.advance 4).put 4 (s.reg 2)) 0x9100005f
    exact ⟨_,_,k.append l,rfl,rfl,rfl⟩
  | arm64 =>
    let u := page s 72 137 212
    have ua : u.pc%4 = 0 := by unfold u; rw [page_pc]; omega
    have k := skip_one_A env s ha 72 137 212
    have l := arm_straight env u ua 0x5f 0 0 0x91 (.mov 31 2)
      (((wrapper u).advance 4).put 31 (s.reg 2)) rfl rfl rfl
    exact ⟨_,_,k.append l,rfl,rfl,rfl⟩

end Dual

namespace Dual

def resumeCode :=
  (transfer (-16) ++ frame (-24) ++ resumeLoad true ++ resumeSP) ++
  (transfer (-40) ++ frame (-48) ++ resumeLoad false ++ back) ++ jump

def restoreSetup (i : Ins) :=
  ([0,8,16].flatMap fun j : Int => copyCells (-8-j) false 0 (slot i.a) true j 8) ++
  imm (-32) "eq" (slot i.b) 0 ++ binary (-32) "or" (slot i.b) (-32) ++
  copyCells (-24) true (-40) (-32) false 0 8 ++ copyCells (-24) true (-48) (-8) false 0 8

theorem restore_split (i : Ins) : restore i = restoreSetup i ++ resumeCode := by
  simp only [restore,restoreSetup,resumeCode,resumeLoad,resumeSP,List.append_assoc]
  rfl

theorem aligned_end {a : ISA} {env : Kernel} {n s ps t}
    (k : Straight (a.machine env) n s (raw ps) t) (ha : s.pc%4 = 0) : t.pc%4 = 0 := by
  rw [k.1,Nat.add_mod,ha,raw_aligned]

theorem resume_frame (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (fp sp : W)
    (b : QuietRead s (cell (s.reg a.fp) (-24)) fp)
    (p : QuietRead s (cell (s.reg a.fp) (-16)) sp) :
    ∃ n t, Straight (a.machine env) n s (raw (transfer (-16) ++ frame (-24) ++ resumeLoad true ++ resumeSP)) t ∧
      t.reg a.fp = fp ∧ t.reg a.sp = sp ∧ t.storage = s.storage := by
  obtain ⟨u,k,y,m⟩ := Seq.transferSlot a env s ha _ sp p
  obtain ⟨v,l,addr,val,st⟩ := Seq.addr a env u (k.align ha) (-24)
  rw [k.fp] at addr
  have kl := k.append l
  have rd := b.transport (st.trans m)
  rw [← addr] at rd
  obtain ⟨n,w,g,mem,r,_,bp,_⟩ := resume_load a env v (kl.align ha) true fp rd
  obtain ⟨j,t,h,storage,stack,base⟩ := resume_sp a env w (aligned_end g (kl.align ha))
  obtain ⟨c,pre⟩ := kl.steps
  refine ⟨c+n+j,t,?_,base.trans bp,stack.trans (r.trans (val.trans y)),storage.trans (mem.trans (st.trans m))⟩
  rw [raw_append,raw_append]
  exact (pre.append g).append h

theorem resume_dest (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (pc x : W)
    (target : QuietRead s (cell (s.reg a.fp) (-48)) pc)
    (value : QuietRead s (cell (s.reg a.fp) (-40)) x) :
    ∃ t, Chain a env s (transfer (-40) ++ frame (-48) ++ resumeLoad false ++ back) t ∧
      t.reg a.tmp = pc ∧ t.reg 0 = x ∧ t.storage = s.storage := by
  obtain ⟨u,k,y,m⟩ := Seq.transferSlot a env s ha _ x value
  obtain ⟨v,l,addr,val,st⟩ := Seq.addr a env u (k.align ha) (-48)
  rw [k.fp] at addr
  have kl := k.append l
  have rd := target.transport (st.trans m)
  rw [← addr] at rd
  obtain ⟨n,w,g,mem,r,sp,bp,j⟩ := resume_load a env v (kl.align ha) false pc rd
  have next : Chain a env v (resumeLoad false) w := ⟨⟨n,g⟩,bp,sp⟩
  obtain ⟨t,h,z,storage,kept⟩ := Seq.restore a env w (next.align (kl.align ha))
  exact ⟨t,(kl.append next).append h,kept.trans (j rfl),z.trans (r.trans (val.trans y)),
    storage.trans (mem.trans (st.trans m))⟩

-- The last two reads are relative to the reinstated frame, even for a
-- transfer across several callers or a jump to the current activation.
theorem resume_run (a : ISA) (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    (fp sp pc x : W) (b : QuietRead s (cell (s.reg a.fp) (-24)) fp)
    (p : QuietRead s (cell (s.reg a.fp) (-16)) sp)
    (target : QuietRead s (cell fp (-48)) pc)
    (value : QuietRead s (cell fp (-40)) (if x == 0 then 1 else x))
    (code : At rom s.pc (raw resumeCode)) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧ t.pc = pc.toNat ∧ t.reg a.fp = fp ∧
      t.reg a.sp = sp ∧ t.reg 0 = (if x == 0 then 1 else x) ∧ t.storage = s.storage := by
  obtain ⟨n,u,k,bp,stack,st⟩ := resume_frame a env s ha fp sp b p
  have ua := aligned_end k ha
  rw [← bp] at target value
  obtain ⟨v,h,addr,r,m⟩ := resume_dest a env u ua pc _ (target.transport st) (value.transport st)
  obtain ⟨j,l⟩ := h.steps
  rw [resumeCode,raw_append,raw_append] at code
  obtain ⟨pre,tail⟩ := code.split
  have first := k.append l
  rw [← first.1] at tail
  have run := first.2 rom pre
  have va := h.align ua
  have base := h.fp.trans bp
  have saved := h.sp.trans stack
  rw [← addr]
  cases a with
  | amd64 => exact ⟨_,_,by omega,steps_append run (jump_X env tail),rfl,base,saved,r,m.trans st⟩
  | arm64 => exact ⟨_,_,by omega,steps_append run (jump_A env va tail),rfl,base,saved,r,m.trans st⟩

end Dual
