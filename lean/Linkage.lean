-- SPDX-License-Identifier: Apache-2.0
import Frames

namespace Dual

theorem QuietRead.load {s : State} {p v : W} (h : QuietRead s p v) :
    s.load p 8 = some (v.toNat,s) := by
  obtain ⟨⟨bound,perm,init⟩,silent⟩ := h
  have ok : (List.range 8).all (fun i => s.readable (p.toNat+i)) = true :=
    List.all_eq_true.mpr fun i hi => perm i (List.mem_range.mp hi)
  have rd : readLE s.mem p.toNat 8 = some v.toNat := init rfl
  simp [State.load,guard,bound,ok,rd,State.record,silent]

theorem x1_straight (env : Kernel) (s : State) (b : UInt8) (op : X64.Instr) (t : State)
    (hd : X64.Decodes [b] op) (he : X64.eval env op (s.advance 3) = some t)
    (pc : t.pc = s.pc+3) : Straight (X64.step env) 4 s (Packet.x1 b).bytes (t.advance 1) := by
  refine ⟨by simp [State.advance,pc,Packet.bytes,Nat.add_assoc],?_⟩
  intro rom h
  obtain ⟨p,r⟩ := At.split (bs := [0x90,0x90]) (cs := [b,0x90]) h
  obtain ⟨q,z⟩ := At.split (bs := [b]) (cs := [0x90]) r
  refine steps_append (nops env s 2 p) (.next ((X64.eval_opcode_X env (s := s.advance 2) q hd).trans he)
    (.next (xnop env ?_) (.refl _)))
  rw [pc]; exact z

structure Returned (a : ISA) (s t : State) (fp parent link : W) : Prop where
  pc : t.pc = link.toNat
  sp : t.reg a.sp = fp+16
  bp : t.reg a.fp = parent
  value : t.reg 0 = s.reg 0
  storage : t.storage = s.storage
  secondary : t.reg (if a.arm then 1 else 2) = s.reg (if a.arm then 1 else 2)

theorem epilog_X (env : Kernel) {rom : ROM} {s : State} {parent link : W}
    (fp : QuietRead s (s.reg 5) parent) (ret : QuietRead s (s.reg 5+8) link)
    (code : At rom s.pc (raw epilog)) :
    ∃ t, Run (X64.step env rom) 15 s t ∧ Returned .amd64 s t (s.reg 5) parent link := by
  let u := (s.advance 4).put 4 (s.reg 5)
  have k := move_X env s 0x48 0x89 0xec 5 4 (by intro; rfl)
  let v := ((u.advance 3).put 4 (s.reg 5+8)).put 5 parent
  have e : X64.eval env .popBP (u.advance 3) = some v := by
    have ld : (u.advance 3).load ((u.advance 3).reg 4) 8 = some (parent.toNat,u.advance 3) :=
      (fp.transport (t := u.advance 3) rfl).load
    simp only [X64.eval,X64.pop,ld,bind,Option.bind,pure,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have l := x1_straight env u 0x5d .popBP v (by intro; rfl) e rfl
  have g := norm_tail_X env (v.advance 1) 0x910003bf
  let w := leaScratch (v.advance 1) 0x910003bf
  have j := norm_tail_X env w 0xa8c17bfd
  let z := leaScratch w 0xa8c17bfd
  let p := (leaScratch z 0xd65f03c0).advance 3
  let t := (p.put 4 ((s.reg 5+8)+8)).branch link
  have pop : X64.pop p true = some t := by
    have ld : p.load (p.reg 4) 8 = some (link.toNat,p) := (ret.transport (t := p) rfl).load
    simp only [X64.pop,ld,bind,Option.bind,pure,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  let head := [x86 0x4889ec,x86 0x5d,arm 0x910003bf,arm 0xa8c17bfd]
  have pre : Straight (X64.step env) 10 s (raw head) z := ((k.append l).append g).append j
  obtain ⟨h1,h2⟩ := At.split (bs := raw head) (cs := raw bareReturn) code
  rw [← pre.1] at h2
  refine ⟨t,steps_append (pre.2 rom h1) (return_X env h2 pop),rfl,?_,rfl,rfl,rfl,rfl⟩
  change s.reg 5 + 8 + 8 = s.reg 5 + 16
  rw [BitVec.add_assoc]; rfl

theorem epilog_A (env : Kernel) {rom : ROM} {s : State} {parent link : W}
    (ha : s.pc%4 = 0) (fp : QuietRead s (s.reg 29) parent) (ret : QuietRead s (s.reg 29+8) link)
    (code : At rom s.pc (raw epilog)) :
    ∃ t, Run (A64.step env rom) 8 s t ∧ Returned .arm64 s t (s.reg 29) parent link := by
  let u := page s 0x48 0x89 0xec
  let v := page u 0x90 0x90 0x5d
  have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have va : v.pc%4 = 0 := by change (s.pc+8)%4 = 0; omega
  have k := skip_one_A env s ha 0x48 0x89 0xec
  have l := skip_one_A env u ua 0x90 0x90 0x5d
  let w := ((wrapper v).advance 4).put 31 (s.reg 29)
  have g := arm_straight env v va 0xbf 3 0 0x91 (.mov 31 29) w rfl rfl rfl
  have wa : w.pc%4 = 0 := by change (s.pc+16)%4 = 0; omega
  let z := (wrapper w).advance 4
  let t := ((z.put 31 (s.reg 29+16)).put 29 parent).put 30 link
  have e : A64.eval env .ldp (wrapper w) = some t := by
    have ld : z.load ((wrapper w).reg 31) 8 = some (parent.toNat,z) := (fp.transport (t := z) rfl).load
    have rd : z.load ((wrapper w).reg 31 + 8) 8 = some (link.toNat,z) := (ret.transport (t := z) rfl).load
    simp only [A64.eval,show (wrapper w).advance 4 = z by rfl,ld,rd,bind,Option.bind,
      pure,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have j := arm_straight env w wa 0xfd 0x7b 0xc1 0xa8 .ldp t rfl e rfl
  let head := [x86 0x4889ec,x86 0x5d,arm 0x910003bf,arm 0xa8c17bfd]
  have pre : Straight (A64.step env) 6 s (raw head) t := ((k.append l).append g).append j
  obtain ⟨h1,h2⟩ := At.split (bs := raw head) (cs := raw bareReturn) code
  rw [← pre.1] at h2
  have ta : t.pc%4 = 0 := by change (s.pc+24)%4 = 0; omega
  exact ⟨_,steps_append (pre.2 rom h1) (return_A env ta h2),rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem epilog_run (a : ISA) (env : Kernel) {rom : ROM} {s : State} {parent link : W}
    (ha : s.pc%4 = 0) (fp : QuietRead s (s.reg a.fp) parent) (ret : QuietRead s (s.reg a.fp+8) link)
    (code : At rom s.pc (raw epilog)) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧ Returned a s t (s.reg a.fp) parent link := by
  cases a with
  | amd64 =>
    obtain ⟨t,k,r⟩ := epilog_X env fp ret code
    exact ⟨15,t,by decide,k,r⟩
  | arm64 =>
    obtain ⟨t,k,r⟩ := epilog_A env ha fp ret code
    exact ⟨8,t,by decide,k,r⟩

end Dual

namespace Dual

def QuietWrite (s : State) (p : W) :=
  s.storage.valid p 8 true 0 ∧ s.observable p.toNat = false

def State.poke (s : State) (p x : W) :=
  {s with mem := writeLE s.mem p.toNat 8 x.toNat}

def Storage.poke (s : Storage) (p x : W) :=
  {s with mem := writeLE s.mem p.toNat 8 x.toNat}

theorem QuietWrite.store {s : State} {p : W} (h : QuietWrite s p) (x : W) :
    s.store p 8 x.toNat = some (s.poke p x) := by
  obtain ⟨⟨bound,perm,_⟩,silent⟩ := h
  have ok : (List.range 8).all (fun i => s.writable (p.toNat+i)) = true :=
    List.all_eq_true.mpr fun i hi => perm i (List.mem_range.mp hi)
  simp [State.store,guard,ok,bound,State.record,silent,State.poke]

theorem QuietWrite.transfer {s t : State} {p : W} (h : QuietWrite s p)
    (wr : t.writable = s.writable) (obs : t.observable = s.observable) : QuietWrite t p := by
  unfold QuietWrite Storage.valid State.storage
  simp only [wr,obs]
  exact ⟨⟨h.1.1,h.1.2.1,by simp⟩,h.2⟩

def targetCell (a : ISA) (s : State) :=
  match a with
  | .amd64 => s.reg 5-112
  | .arm64 => s.reg 29-120

theorem stage_X (env : Kernel) (s : State) (dest : QuietWrite s (s.reg 5-112)) :
    ∃ t, Chain .amd64 env s stageCall t ∧ t.storage = s.storage.poke (s.reg 5-112) (s.reg 11) := by
  let p := s.reg 5-112
  let u := (s.advance 4).put 0 (s.reg 5)
  let v := (u.advance 4).put 2 (s.reg 5)
  have k := move_X env s 72 137 232 5 0 (by intro; rfl)
  have l := move_X env u 72 137 194 0 2 (by intro; rfl)
  let z := {((v.advance 3).put 0 0) with flags := resultFlags 0}
  have e : X64.eval env (.bin 0x31 0 0) (v.advance 3) = some z := by simp [X64.eval,z]
  have m := x2_fall env (a := 0x31) (b := 0xc0) (by intro; rfl) e rfl
  let w := (z.advance 4).put 0 112
  have n := x2_fall env (s := z.advance 1) (t := w) (a := 0xb0) (b := 112)
    (op := .mov8 0 112) (by intro; rfl) (by simp [X64.eval,X64.putByte,z,w,State.advance,State.put,word]) rfl
  let q := {((w.advance 4).put 2 p) with flags := subFlags (s.reg 5) 112}
  have g := x3_straight env (w.advance 1) 72 41 194 (.bin 0x29 2 0) q (by intro; rfl) rfl rfl
  let z' := q.advance 4
  have write := (dest.transfer (t := z') rfl rfl).store (s.reg 11)
  have h := x3_straight env (q.advance 1) 76 137 26 (.mem false false 8 11 2)
    (z'.poke p (s.reg 11)) (by intro; rfl) write rfl
  let ps := [arm 0xaa1103e2] ++ ka 15 (-120) ++ [arm 0x8b0f03b1,arm 0xf9000222]
  obtain ⟨t,run,r,st⟩ := skip_arm_X env ((z'.poke p (s.reg 11)).advance 1) ps
    (by simp only [ps,List.forall_mem_append]; simp [arm,ka,Packet.family])
  have pre := ((((k.append l).append m).append n).append g).append h
  refine ⟨t,⟨⟨14+2*ps.length,?_⟩,r 5 (by decide),r 4 (by decide)⟩,st⟩
  have eq : stageCall = [x86 0x4889e8,x86 0x4889c2,x86 0x31c0,x86 0xb070,x86 0x4829c2,
      x86 0x4c891a] ++ ps := by rfl
  rw [eq,raw_append]
  exact pre.append run

theorem stage_A (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (dest : QuietWrite s (s.reg 29-120)) :
    ∃ t, Chain .arm64 env s stageCall t ∧ t.storage = s.storage.poke (s.reg 29-120) (s.reg 17) := by
  let ps := [x86 0x4889e8,x86 0x4889c2,x86 0x31c0,x86 0xb070,x86 0x4829c2,x86 0x4c891a]
  obtain ⟨u,k,ua,m,r⟩ := skip_x_A env s ha ps (by simp [ps,x86,Packet.bytes,byteAt])
  let v := ((wrapper u).advance 4).put 2 (u.reg 17)
  have l := arm_straight env u ua 0xe2 3 0x11 0xaa (.mov 2 17) v rfl rfl rfl
  have va : v.pc%4 = 0 := by change (u.pc+8)%4 = 0; omega
  obtain ⟨w,g,y,st,b⟩ := ka_value env v va (-120) 15 (by decide) (by decide)
  have wa : w.pc%4 = 0 := by have : w.pc = v.pc+32 := g.1; omega
  have j := arm_add env w wa 29 (.inr rfl)
  let q := ((wrapper w).advance 4).put 17 (w.reg 29+w.reg 15)
  have qa : q.pc%4 = 0 := by change (w.pc+8)%4 = 0; omega
  let z := (wrapper q).advance 4
  have addr : (wrapper q).reg 17 = s.reg 29-120 := by
    change w.reg 29 + w.reg 15 = _
    rw [b 29 (by decide) (by decide),y]
    change u.reg 29 + (-120) = _
    rw [r 29 (by decide),BitVec.add_neg_eq_sub]
  have data : z.reg 2 = s.reg 17 := (b 2 (by decide) (by decide)).trans (r 17 (by decide))
  have wr : z.storage = s.storage := st.trans m
  have e : A64.eval env (.mem false false 8 2 17) (wrapper q) =
      some (z.poke (s.reg 29-120) (s.reg 17)) := by
    change z.store ((wrapper q).reg 17) 8 (z.reg 2).toNat = _
    rw [addr,data]
    exact (dest.transfer (congrArg Storage.wr wr) (congrArg Storage.obs wr)).store _
  have a := arm_straight env q qa 0x22 2 0 0xf9 _ _ rfl e rfl
  refine ⟨z.poke (s.reg 29-120) (s.reg 17),⟨⟨ps.length+2+8+(2+2),?_⟩,
    (b 29 (by decide) (by decide)).trans (r 29 (by decide)),
    (b 31 (by decide) (by decide)).trans (r 31 (by decide))⟩,?_⟩
  · have eq : stageCall = (ps ++ [arm 0xaa1103e2]) ++ ka 15 (-120) ++
        [arm 0x8b0f03b1,arm 0xf9000222] := by rfl
    rw [eq,raw_append,raw_append,raw_append]
    exact ((k.append l).append g).append (j.append a)
  · exact congrArg (fun t : Storage => t.poke (s.reg 29-120) (s.reg 17)) wr

theorem stage_target (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (dest : QuietWrite s (targetCell a s)) :
    ∃ t, Chain a env s stageCall t ∧ t.storage = s.storage.poke (targetCell a s) (s.reg a.tmp) := by
  cases a with
  | amd64 => exact stage_X env s dest
  | arm64 => exact stage_A env s ha dest

end Dual

namespace Dual

def callHead := ka 15 (-120) ++ [arm 0x8b0f03b1,arm 0xf9400231]

theorem invoke_X (env : Kernel) {s : State} {rom : ROM} {target : W}
    (ld : QuietRead s (s.reg 5-112) target) (wr : QuietWrite s (s.reg 4-8))
    (code : At rom s.pc (raw invoke)) :
    ∃ t, Run (X64.step env rom) 18 s t ∧ t.pc = target.toNat ∧
      t.reg 4 = s.reg 4-8 ∧ t.storage = s.storage.poke (s.reg 4-8) (word (s.pc+68)) ∧
      ∀ j, j ≠ 4 → j ≠ 10 → t.reg j = s.reg j := by
  obtain ⟨u,k,r,m⟩ := skip_arm_X env s callHead
    (by rw [callHead,List.forall_mem_append]; simp [ka,arm,Packet.family])
  rw [show invoke = callHead ++ callTail from rfl,raw_append] at code
  obtain ⟨h1,h2⟩ := code.split
  rw [← k.1] at h2
  let v := (callScratch u).advance 4
  have p : v.reg 4 = s.reg 4 := r 4 (by decide)
  have load : v.load (u.reg 5-112) 8 = some (target.toNat,v) := by
    rw [r 5 (by decide)]; exact (ld.transport (t := v) m).load
  let w := (v.poke (s.reg 4-8) (word (u.pc+20))).put 4 (s.reg 4-8)
  have push : X64.push v (word (u.pc+20)) = some w := by
    have store := (wr.transfer (t := v) (congrArg Storage.wr m) (congrArg Storage.obs m)).store
      (word (u.pc+20))
    simp only [X64.push,p,store,bind,Option.bind,pure]
    rfl
  have run := call_X env h2 load push
  have eq : word target.toNat = target := by simp [word]
  rw [eq] at run
  refine ⟨_,steps_append (k.2 rom h1) run,rfl,rfl,?_,?_⟩
  · have up : u.pc = s.pc+48 := k.1
    change Storage.poke u.storage _ (word (u.pc+20)) = _
    rw [up,m]
  · intro j h4 h10
    simp [w,v,callScratch,leaScratch,State.branch,State.poke,State.advance,h4,h10,r j h10]

theorem invoke_A (env : Kernel) {s : State} {rom : ROM} {target : W} (ha : s.pc%4 = 0)
    (ld : QuietRead s (s.reg 29-120) target) (code : At rom s.pc (raw invoke)) :
    ∃ t, Run (A64.step env rom) 16 s t ∧ t.pc = target.toNat ∧
      t.reg 30 = word (s.pc+68) ∧ t.storage = s.storage ∧
      ∀ j, j ≠ 15 → j ≠ 16 → j ≠ 17 → j ≠ 30 → t.reg j = s.reg j := by
  obtain ⟨u,k,y,m,r⟩ := ka_value env s ha (-120) 15 (by decide) (by decide)
  have ua : u.pc%4 = 0 := by have : u.pc = s.pc+32 := k.1; omega
  have l := arm_add env u ua 29 (.inr rfl)
  let v := ((wrapper u).advance 4).put 17 (u.reg 29+u.reg 15)
  have va : v.pc%4 = 0 := by change (u.pc+8)%4 = 0; omega
  let w := (wrapper v).advance 4
  have p : (wrapper v).reg 17 = s.reg 29-120 := by
    change u.reg 29+u.reg 15 = _
    rw [r 29 (by decide) (by decide),y]
    change s.reg 29 + (-120) = _
    rw [BitVec.add_neg_eq_sub]
  have read : w.load ((wrapper v).reg 17) 8 = some (target.toNat,w) := by
    rw [p]; exact (ld.transport (t := w) m).load
  let t := w.put 17 target
  have e : A64.eval env (.mem true false 8 17 17) (wrapper v) = some t := by
    change w.memOp true false 17 ((wrapper v).reg 17) 8 = _
    simp [State.memOp,read,t,word]
  have h := arm_straight env v va 0x31 2 0x40 0xf9 _ _ rfl e rfl
  have pre : Straight (A64.step env) 12 s (raw callHead) t := by
    rw [callHead,raw_append]; exact k.append (l.append h)
  rw [show invoke = callHead ++ callTail from rfl,raw_append] at code
  obtain ⟨h1,h2⟩ := code.split
  rw [← pre.1] at h2
  have pc : t.pc = s.pc+48 := pre.1
  have ta : t.pc%4 = 0 := by omega
  obtain ⟨a,b⟩ := At.split (bs := (arm 0x1000009e).bytes)
    (cs := (arm 0xd61f0220).bytes ++ Packet.call.bytes) h2
  have adr := a_view_A env ta (a := 0x9e) (b := 0) (c := 0) (d := 0x10) a (op := .adr 30 16) rfl
  let z := ((wrapper t).advance 4).put 30 (word (t.pc+4)+16)
  have g : Run (A64.step env rom) 2 t z := .next adr.1 (.next adr.2 (.refl _))
  have za : z.pc%4 = 0 := by change (t.pc+8)%4 = 0; omega
  have br := a_view_A env za (a := 0x20) (b := 2) (c := 0x1f) (d := 0xd6) b.split.1
    (op := .br 17) rfl
  have last : Run (A64.step env rom) 2 z ((wrapper z).branch target) := .next br.1 (.next br.2 (.refl _))
  refine ⟨_,steps_append (pre.2 rom h1) (steps_append g last),rfl,?_,m,?_⟩
  · change word (t.pc+4)+16 = _
    rw [pc,word,word,← show s.pc+48+4+16 = s.pc+68 from rfl,BitVec.ofNat_add (s.pc+48+4)]
    rfl
  · intro j h15 h16 h17 h30
    simp [z,t,w,v,wrapper,page,A64.adrp,A64.setRd,State.branch,State.advance,h16,h17,h30,r j h15 h16]
end Dual
