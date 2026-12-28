-- SPDX-License-Identifier: Apache-2.0
import Relocation
import Call

namespace Dual.Startup

def args (crt : Bool) :=
  if crt then frame 16 ++ toV ++ [x86 0x4889c7]
  else frame 24 ++ toV ++ [x86 0x4889c6,arm 0xaa0003e1] ++ readSlot 16 ++ [x86 0x4889c7,x86 0x31c0]

def first (a : ISA) := if a.arm then 0 else 7
def second (a : ISA) := if a.arm then 1 else 6

def Args (a : ISA) (t : State) (crt : Bool) (kernelSP argc : W) :=
  t.reg (first a) = (if crt then kernelSP else argc) ∧
    (crt = false → t.reg (second a) = kernelSP+8 ∧ (a = .amd64 → t.reg 0 = 0))

theorem move_argv (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) :
    ∃ t, Chain a env s [x86 0x4889c6,arm 0xaa0003e1] t ∧ t.reg (second a) = s.reg 0 ∧
      t.storage = s.storage := by
  cases a with
  | amd64 =>
    have k := move_X env s 0x48 0x89 0xc6 0 6 (by intro; rfl)
    have g := norm_tail_X env ((s.advance 4).put 6 (s.reg 0)) 0xaa0003e1
    exact ⟨_,⟨⟨4,k.append g⟩,rfl,rfl⟩,rfl,rfl⟩
  | arm64 =>
    let u := page s 0x48 0x89 0xc6
    have k := skip_one_A env s ha 0x48 0x89 0xc6
    have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
    have g := arm_straight env u ua 0xe1 3 0 0xaa (.mov 1 0)
      (((wrapper u).advance 4).put 1 (s.reg 0)) rfl rfl rfl
    exact ⟨_,⟨⟨3,k.append g⟩,rfl,rfl⟩,rfl,rfl⟩

theorem read_argc (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (x : W)
    (rd : QuietRead s (cell (s.reg a.fp) 16) x) :
    ∃ t, Chain a env s (readSlot 16) t ∧ t.reg 0 = x ∧
      t.reg (second a) = s.reg (second a) ∧ t.storage = s.storage := by
  cases a with
  | amd64 =>
    obtain ⟨_,t,_,h,e,fp,_,st,sp,keep⟩ := slot_read_X env s 16 x rd.1
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,keep,st.trans rd.after⟩
  | arm64 =>
    obtain ⟨_,t,_,h,e,fp,_,st,sp,keep⟩ := slot_read_A env s ha 16 x rd.1
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,keep,st.trans rd.after⟩

theorem move_argc (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) :
    ∃ t, Chain a env s [x86 0x4889c7,x86 0x31c0] t ∧ t.reg (first a) = s.reg 0 ∧
      t.reg (second a) = s.reg (second a) ∧ t.storage = s.storage ∧ (a = .amd64 → t.reg 0 = 0) := by
  cases a with
  | amd64 =>
    let u := (s.advance 4).put 7 (s.reg 0)
    have k := move_X env s 0x48 0x89 0xc7 0 7 (by intro; rfl)
    let t := {((u.advance 3).put 0 0) with flags := resultFlags 0}
    have e : X64.eval env (.bin 0x31 0 0) (u.advance 3) = some t := by simp [X64.eval,t]
    have h := x2_fall env (a := 0x31) (b := 0xc0) (by intro; rfl) e rfl
    exact ⟨_,⟨⟨5,k.append h⟩,rfl,rfl⟩,rfl,rfl,rfl,fun _ => rfl⟩
  | arm64 =>
    let u := page s 0x48 0x89 0xc7
    have k := skip_one_A env s ha 0x48 0x89 0xc7
    have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
    have g := skip_one_A env u ua 0x90 0x31 0xc0
    exact ⟨_,⟨⟨2,k.append g⟩,rfl,rfl⟩,rfl,rfl,rfl,by nofun⟩

theorem args_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (crt : Bool) (kernelSP argc : W) (fp : s.reg a.fp = kernelSP-16)
    (rd : crt = false → QuietRead s kernelSP argc) :
    ∃ t, Chain a env s (args crt) t ∧ Args a t crt kernelSP argc ∧ t.storage = s.storage := by
  obtain ⟨u,k,p,_,m⟩ := Seq.addr a env s ha (if crt then 16 else 24)
  obtain ⟨v,g,val,n,_⟩ := Seq.toValue a env u (k.align ha)
  have head := k.append g
  rw [p,fp] at val
  cases crt with
  | true =>
    have x : v.reg 0 = kernelSP := val.trans (show kernelSP-16+16 = kernelSP from BitVec.sub_add_cancel _ _)
    cases a with
    | amd64 =>
      have h := move_X env v 0x48 0x89 0xc7 0 7 (by intro; rfl)
      have j : Chain .amd64 env v [x86 0x4889c7] _ := ⟨⟨_,h⟩,rfl,rfl⟩
      exact ⟨_,head.append j,⟨x,by nofun⟩,n.trans m⟩
    | arm64 =>
      have h := skip_one_A env v (head.align ha) 0x48 0x89 0xc7
      have j : Chain .arm64 env v [x86 0x4889c7] _ := ⟨⟨_,h⟩,rfl,rfl⟩
      exact ⟨_,head.append j,⟨x,by nofun⟩,n.trans m⟩
  | false =>
    have x : v.reg 0 = kernelSP+8 := by
      rw [val]; change kernelSP-16+(16+8) = _
      rw [← BitVec.add_assoc,BitVec.sub_add_cancel]
    obtain ⟨z,j,argv,st⟩ := move_argv a env v (head.align ha)
    have pre := head.append j
    obtain ⟨b,l,value,keep,sb⟩ := read_argc a env z (pre.align ha) argc (by
      rw [pre.fp,fp,show cell (kernelSP-16) 16 = kernelSP from BitVec.sub_add_cancel kernelSP 16]
      exact (rd rfl).transport (st.trans (n.trans m)))
    have read := pre.append l
    obtain ⟨t,last,first',second',out,zero⟩ := move_argc a env b (read.align ha)
    exact ⟨t,read.append last,⟨first'.trans value,fun _ => ⟨second'.trans (keep.trans (argv.trans x)),zero⟩⟩,
      out.trans (sb.trans (st.trans (n.trans m)))⟩

end Dual.Startup

namespace Dual.Startup

def pad (a : ISA) (s : State) :=
  match a with
  | .amd64 => ((((s.advance 3).poke (s.reg 4-8) (s.reg 5)).put 4 (s.reg 4-8))).advance 1
  | .arm64 => page s 0x90 0x90 0x55

theorem pad_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (space : a = .amd64 → QuietWrite s (s.reg 4-8)) :
    ∃ n, Straight (a.machine env) n s (raw [x86 0x55]) (pad a s) ∧
      newFrame a (pad a s) = s.reg a.sp-16 := by
  cases a with
  | arm64 => exact ⟨1,skip_one_A env s ha 0x90 0x90 0x55,rfl⟩
  | amd64 =>
    let p := s.reg 4-8
    let t := ((s.advance 3).poke p (s.reg 5)).put 4 p
    have push : X64.eval env .pushBP (s.advance 3) = some t := by
      have wr := ((space rfl).transfer (t := s.advance 3) rfl rfl).store (s.reg 5)
      change ((s.advance 3).store p 8 (s.reg 5).toNat).bind _ = _
      rw [show (s.advance 3).store p 8 (s.reg 5).toNat = _ from wr]; rfl
    refine ⟨4,x1_straight env s 0x55 .pushBP t (by intro; rfl) push rfl,?_⟩
    change s.reg 4-8-8 = s.reg 4-16
    rw [← BitVec.add_neg_eq_sub,← BitVec.add_neg_eq_sub,BitVec.add_assoc,← BitVec.add_neg_eq_sub]; rfl

def prefixCode (shared : Bool) := (if shared then [] else [x86 0x55]) ++ prolog 352
def before (a : ISA) (s : State) (shared : Bool) := if shared then s else pad a s

def initial (a : ISA) (s : State) (shared pie : Bool) (base n : Nat) (pairs : Nat → W × W) :=
  let u := before a s shared
  let st := openedImage a u 352
  if pie then Reloc.image base (newFrame a u) st pairs n else st

structure OpenOK (a : ISA) (s : State) : Prop where
  savedFP : QuietWrite s (newFrame a s)
  savedLR : a = .arm64 → QuietWrite s (s.reg 31-8)
  probes : ∀ j < (352+4095)/4096, QuietWrite s (probeAt (newFrame a s) 352 (j+1))

def head (shared pie : Bool) (n : Nat) :=
  [Frag.fixed (prefixCode shared)] ++ (if pie then relocate n else [])

theorem start_head (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (shared pie : Bool) (base n : Nat) (pairs : Nat → W × W) (l : Link) (fn next pc : Nat)
    (hp : s.pc = base+pc)
    (space : shared = false → a = .amd64 → QuietWrite s (s.reg 4-8))
    (ok : OpenOK a (before a s shared))
    (safe : pie = true → Reloc.Safe base l.fixups (newFrame a (before a s shared))
      (openedImage a (before a s shared) 352) pairs n) :
    ∃ ps k t, resolveCode l fn next pc (head shared pie n) = some ps ∧
      0 < k ∧ Straight (a.machine env) k s (raw ps) t ∧
      t.reg a.fp = newFrame a (before a s shared) ∧ t.reg a.sp = t.reg a.fp-word 352 ∧
      t.storage = initial a s shared pie base n pairs := by
  let b := before a s shared
  have padSteps : ∃ j, Straight (a.machine env) j s (raw (if shared then [] else [x86 0x55])) b := by
    cases shared
    · obtain ⟨j,k,_⟩ := pad_run a env s ha (space rfl); exact ⟨j,k⟩
    · exact ⟨0,Straight.empty _ _⟩
  obtain ⟨j,h⟩ := padSteps
  have ba : b.pc%4 = 0 := by rw [h.1,Nat.add_mod,ha,raw_aligned]
  obtain ⟨k,u,pos,r,mem,fp,sp,_⟩ := prolog_run a env b ba 352 ok.savedFP ok.savedLR ok.probes
  have st : u.storage = openedImage a b 352 := mem
  have run : Straight (a.machine env) (j+k) s (raw (prefixCode shared)) u := by
    rw [prefixCode,raw_append]; exact h.append r
  have first : resolveCode l fn next pc [.fixed (prefixCode shared)] = some (prefixCode shared) := by
    simp only [resolveCode,bind,Option.bind,pure,encodeFrag,List.append_nil]
  cases pie with
  | false =>
    rw [head,if_neg (by decide),List.append_nil]
    exact ⟨_,_,u,first,by omega,run,fp,by rw [fp]; exact sp,st⟩
  | true =>
    have ua : u.pc%4 = 0 := by rw [run.1,Nat.add_mod,ha,raw_aligned]
    obtain ⟨t,part,out⟩ := pie_reloc_run a env base l fn next u ua (by rw [run.1,hp]; omega) pairs n
      (by rw [fp,st]; exact safe rfl)
    obtain ⟨ps,eq,g⟩ := part.body
    rw [run.1,hp,show base+pc+(raw (prefixCode shared)).length-base =
      pc+(raw (prefixCode shared)).length by omega] at eq
    obtain ⟨count,steps⟩ := g.steps
    rw [fp,st] at out
    refine ⟨_,j+k+count,t,resolve_append first eq,by omega,?_,g.fp.trans fp,?_,out⟩
    · rw [raw_append]; exact run.append steps
    · rw [g.sp,g.fp,fp]; exact sp

def Loaded (rom : ROM) (l : Link) (fn next base pc : Nat) (fs : List Frag) :=
  ∃ ps, resolveCode l fn next pc fs = some ps ∧ At rom (base+pc) (raw ps)

theorem Loaded.code {rom l fn next base pc fs} (h : Loaded rom l fn next base pc fs)
    {ps : Code} (eq : resolveCode l fn next pc fs = some ps) : At rom (base+pc) (raw ps) := by
  obtain ⟨_,e,code⟩ := h
  cases Option.some.inj (e.symm.trans eq); exact code

end Dual.Startup

namespace Dual

open Startup in
theorem dso_init_run (a : ISA) (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    {base pc n l fn next} (hp : s.pc = base+pc) (pairs : Nat → W × W)
    (ok : OpenOK a s)
    (safe : Reloc.Safe base l.fixups (newFrame a s) (openedImage a s 352) pairs n)
    (link : W) (ret : Reloc.Read (initial a s true true base n pairs) (newFrame a s+8) link)
    (parent : Reloc.Read (initial a s true true base n pairs) (newFrame a s) (s.reg a.fp))
    (code : Loaded rom l fn next base pc (head true true n ++ [.fixed epilog])) :
    ∃ k t, 0 < k ∧ Run (a.machine env rom) k s t ∧ t.pc = link.toNat ∧
      t.reg a.fp = s.reg a.fp ∧ t.reg a.sp = newFrame a s+16 ∧
      t.storage = initial a s true true base n pairs := by
  obtain ⟨ps,k,u,eq,pos,run,fp,_,st⟩ := start_head a env s ha true true base n pairs l fn next pc hp
    (by nofun) ok (fun _ => safe)
  have bytes := code.code (resolve_append (qs := epilog) eq (by
    simp only [resolveCode,encodeFrag,bind,Option.bind,pure,List.append_nil]))
  rw [← hp,raw_append] at bytes
  obtain ⟨first,last⟩ := bytes.split
  rw [← run.1] at last
  have ua : u.pc%4 = 0 := by rw [run.1,Nat.add_mod,ha,raw_aligned]
  obtain ⟨j,t,_,r,result⟩ := epilog_run a env (parent := s.reg a.fp) (link := link) ua
    (by change Reloc.Read u.storage _ _; rw [st,fp]; exact parent)
    (by change Reloc.Read u.storage _ _; rw [st,fp]; exact ret) last
  exact ⟨_,t,by omega,steps_append (run.2 _ first) r,result.pc,result.bp,
    by rw [result.sp,fp]; rfl,result.storage.trans st⟩

end Dual

namespace Dual.Startup

def callCode (pc rva : Nat) (crt : Bool) := address pc rva ++ stageCall ++ args crt ++ invoke

def tail (target : Nat) (crt : Bool) : List Frag :=
  [.addr (.sym target),.fixed (stageCall ++ args crt ++ invoke),.fixed haltTail]

theorem tail_resolve (l : Link) (fn next pc target : Nat) (crt : Bool)
    (defined : (l.sym target).len ≠ 0) (fit : (l.sym target).pc < 2^64) :
    resolveCode l fn next pc (tail target crt) =
      some (callCode pc (l.sym target).pc crt ++ haltTail) := by
  simp only [tail,resolveCode,resolve,beq_eq_false_iff_ne.mpr defined,if_false,Bool.false_eq_true,
    encodeFrag,bind,Option.bind,pure,Except.toOption,Nat.add_zero,Nat.mod_eq_of_lt fit,callCode,
    List.append_nil,List.append_assoc]

structure Jumped (a : ISA) (rom : ROM) (s t : State) (target : W) (crt : Bool)
    (kernelSP argc : W) (link : Nat) : Prop where
  pc : t.pc = target.toNat
  fp : t.reg a.fp = s.reg a.fp
  sp : t.reg a.sp = if a.arm then s.reg a.sp else s.reg a.sp-8
  lr : a = .arm64 → t.reg 30 = word link
  storage : t.storage = nativeLink a (staged a s target) (s.reg a.sp) (word link)
  argv : Args a t crt kernelSP argc
  aligned : link%4 = 0
  exit : At rom link (raw haltTail)

theorem jump_run (a : ISA) (env : Kernel) {rom : ROM} (s : State) (ha : s.pc%4 = 0)
    (base pc rva : Nat) (hp : s.pc = base+pc) (crt : Bool) (kernelSP argc : W)
    (fp : s.reg a.fp = kernelSP-16) (ok : CallSpace a s)
    (rd : crt = false → Reloc.Read (staged a s (word (base+rva))) kernelSP argc)
    (code : At rom s.pc (raw (callCode pc rva crt ++ haltTail))) :
    ∃ n t, 0 < n ∧ Run (a.machine env rom) n s t ∧
      Jumped a rom s t (word (base+rva)) crt kernelSP argc (s.pc+(raw (callCode pc rva crt)).length) := by
  obtain ⟨u,k,addr,m,_⟩ := Seq.symbol a env s ha base pc rva hp
  obtain ⟨v,g,st⟩ := stage_target a env u (k.align ha) (by
    rw [k.cell_eq]
    exact ok.write.transfer (congrArg Storage.wr m) (congrArg Storage.obs m))
  rw [addr,k.cell_eq,m] at st
  have start := k.append g
  obtain ⟨z,j,vals,out⟩ := args_run a env v (start.align ha) crt kernelSP argc (start.fp.trans fp)
    (by intro no; change Reloc.Read v.storage _ _; rw [st]; exact rd no)
  have pre := start.append j
  rw [st] at out
  have target : QuietRead z (targetCell a z) (word (base+rva)) := by
    change Reloc.Read z.storage _ _
    rw [out,pre.cell_eq]
    exact ⟨⟨ok.write.1.1,ok.read,fun _ => readLE_writeLE _ _ _ _ (word (base+rva)).isLt⟩,ok.write.2⟩
  have push : a = .amd64 → QuietWrite z (z.reg a.sp-8) := by
    intro arch
    rw [pre.sp,arch]; exact (ok.ret arch).transfer (congrArg Storage.wr out) (congrArg Storage.obs out)
  rw [raw_append] at code
  obtain ⟨call,exit⟩ := code.split
  obtain ⟨count,run,last⟩ := pre.split (qs := invoke) call
  obtain ⟨n,t,pos,step,res⟩ := invoke_run a env (pre.align ha) _ target push last
  have link : s.pc+(raw (callCode pc rva crt)).length = z.pc+68 := by
    rw [callCode,raw_append,List.length_append,pre.pc,Nat.add_assoc]; rfl
  have reg1 := res.regs (first a) (by cases a <;> simp [ISA.arm,first,gpX])
  have reg2 := res.regs (second a) (by cases a <;> simp [ISA.arm,second,gpX])
  rw [link] at exit ⊢
  refine ⟨_,t,by omega,steps_append run step,res.pc,res.fp.trans pre.fp,
    by rw [res.sp,pre.sp],res.lr,by rw [res.mem,out,pre.sp]; rfl,⟨reg1.trans vals.1,?_⟩,
    by have := pre.align ha; omega,exit⟩
  intro no
  exact ⟨reg2.trans (vals.2 no).1,fun x =>
    (res.regs 0 (by cases a <;> simp [ISA.arm,gpX])).trans ((vals.2 no).2 x)⟩

structure EntryOK (a : ISA) (s : State) (base : Nat) (l : Link) (id n : Nat)
    (crt pie : Bool) (argc : W) (pairs : Nat → W × W) : Prop where
  aligned : s.pc%4 = 0
  padding : a = .amd64 → QuietWrite s (s.reg 4-8)
  frame : OpenOK a (pad a s)
  safe : pie = true → Reloc.Safe base l.fixups (newFrame a (pad a s))
    (openedImage a (pad a s) 352) pairs n
  defined : (l.sym id).len ≠ 0
  fit : base+(l.sym id).pc < 2^64
  call : ∀ u : State, u.reg a.fp = s.reg a.sp-16 → u.reg a.sp = u.reg a.fp-word 352 →
    u.storage = initial a s false pie base n pairs →
    CallSpace a u ∧ (crt = false → Reloc.Read (staged a u (word (base+(l.sym id).pc))) (s.reg a.sp) argc)

def Started (a : ISA) (env : Kernel) (rom : ROM) (s : State) (base : Nat) (l : Link)
    (id n : Nat) (crt pie : Bool) (argc : W) (pairs : Nat → W × W) :=
  ∃ count u t link, 0 < count ∧ Run (a.machine env rom) count s t ∧
    u.reg a.fp = s.reg a.sp-16 ∧ u.reg a.sp = u.reg a.fp-word 352 ∧
    u.storage = initial a s false pie base n pairs ∧
    Jumped a rom u t (word (base+(l.sym id).pc)) crt (s.reg a.sp) argc link

theorem entry {a : ISA} (env : Kernel) {rom s base pc l fn next id n crt pie argc pairs}
    (hp : s.pc = base+pc) (ok : EntryOK a s base l id n crt pie argc pairs)
    (code : Loaded rom l fn next base pc (head false pie n ++ tail id crt)) :
    Started a env rom s base l id n crt pie argc pairs := by
  obtain ⟨ps,k,u,eq,pos,run,fp,sp,st⟩ := start_head a env s ok.aligned false pie base n pairs l fn next pc hp
    (fun _ => ok.padding) ok.frame ok.safe
  have bytes := code.code (resolve_append eq (tail_resolve l fn next _ id crt ok.defined
    (by have := ok.fit; omega)))
  rw [← hp,raw_append] at bytes
  obtain ⟨left,right⟩ := bytes.split
  rw [← run.1] at right
  have ua : u.pc%4 = 0 := by rw [run.1,Nat.add_mod,ok.aligned,raw_aligned]
  obtain ⟨_,_,frame⟩ := pad_run a env s ok.aligned ok.padding
  have f := fp.trans frame
  obtain ⟨space,read⟩ := ok.call _ f sp st
  obtain ⟨j,t,_,last,result⟩ := jump_run a env u ua base (pc+(raw ps).length) _
    (by rw [run.1,hp,Nat.add_assoc]) crt _ _ f space read right
  exact ⟨_,u,t,_,by omega,steps_append (run.2 _ left) last,f,sp,st,result⟩

theorem exit_group {a rom s t dest crt kernelSP argc link} (env : Kernel)
    (h : Jumped a rom s t dest crt kernelSP argc link) {u : State} (ret : u.pc = link)
    (nr : NoExitReturn a env) :
    ∃ k v, 0 < k ∧ Run (a.machine env rom) k u v ∧ ExitAt a rom v (u.reg 0) ∧
      a.machine env rom v = none ∧ v.storage = u.storage := by
  have tail := h.exit
  rw [← ret] at tail
  cases a with
  | amd64 =>
    obtain ⟨k,v,pos,r,exit,st⟩ := halt_X env tail
    exact ⟨k,v,pos,r,exit,exit.stop nr,st.1⟩
  | arm64 =>
    obtain ⟨k,v,pos,r,exit,st⟩ := halt_A env (by rw [ret]; exact h.aligned) tail
    exact ⟨k,v,pos,r,exit,exit.stop nr,st.1⟩

end Dual.Startup

namespace Dual

open Startup

theorem entry_X (env : Kernel) {rom s base pc l fn next id n crt pie argc pairs}
    (hp : s.pc = base+pc) (ok : EntryOK .amd64 s base l id n crt pie argc pairs)
    (code : Loaded rom l fn next base pc (head false pie n ++ tail id crt)) :
    Started .amd64 env rom s base l id n crt pie argc pairs := entry env hp ok code

theorem entry_A (env : Kernel) {rom s base pc l fn next id n crt pie argc pairs}
    (hp : s.pc = base+pc) (ok : EntryOK .arm64 s base l id n crt pie argc pairs)
    (code : Loaded rom l fn next base pc (head false pie n ++ tail id crt)) :
    Started .arm64 env rom s base l id n crt pie argc pairs := entry env hp ok code

end Dual

namespace Dual.Startup

def crt (m : Module) := m.funcs.any (·.id == m.lookup "__dualcc_crt_start")
def target (m : Module) := if crt m then m.lookup "__dualcc_crt_start" else m.lookup "main"

theorem startup_shape {m : Module} {cfg : Config} {fs : List Frag} (linux : m.win = false)
    (h : startup m cfg false = .ok fs) :
    fs = head m.shared cfg.biased m.relocs ++
      if m.shared then [.fixed epilog] else tail (target m) (crt m) := by
  cases hs : m.shared <;>
    simp only [startup,linux,hs,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,if_true,
      Bool.false_eq_true,if_false,exitValue,ensure,bind,Except.bind,pure,Except.pure] at h
  all_goals
    repeat' first | split at h | contradiction
    all_goals cases h <;> simp_all only [head,prefixCode,tail,args,target,crt,if_true,if_false,
      Bool.false_eq_true,List.append_assoc,List.cons_append,List.nil_append,haltTail]

theorem lower_startup {c : Certificate} (lowered : lower c.m c.cfg = .ok c.out)
    (layout : siteCheck c.out = true) (linux : c.m.win = false) (base : Nat) :
    ∃ fn next, Loaded (c.rom base) c.out.link fn next base c.m.page
      (head c.m.shared c.cfg.biased c.m.relocs ++
        if c.m.shared then [.fixed epilog] else tail (target c.m) (crt c.m)) := by
  have check := (lower_checked lowered).2.2
  cases site : c.out.sites[0]? with
  | none => simp [startupCheck,linux,site] at check
  | some s =>
    simp only [startupCheck,linux,site,Option.any_some,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at check
    obtain ⟨⟨pc,_⟩,code⟩ := check
    cases h : startup c.m c.cfg false with
    | error e => simp [h,Except.toOption] at code
    | ok fs =>
      have shape := startup_shape linux h
      simp only [h,Except.toOption,Option.bind_some] at code
      cases z : resolveCode c.out.link s.group.fn (s.pc+s.group.size) s.pc fs with
      | none => simp [z] at code
      | some ps =>
        have eq : raw s.code = raw ps := by simpa [z] using code
        have loaded := site_loaded layout (Array.mem_of_getElem? site) base
        rw [eq,pc] at loaded
        rw [shape,pc] at z
        exact ⟨_,_,ps,z,loaded⟩

end Dual.Startup

namespace Dual.Startup

theorem lower_dso_init {c : Certificate} (lowered : lower c.m c.cfg = .ok c.out)
    (layout : siteCheck c.out = true) (linux : c.m.win = false)
    (shared : c.m.shared = true) (pie : c.cfg.biased = true)
    (a : ISA) (env : Kernel) {s : State} (ha : s.pc%4 = 0)
    {base} (pc : s.pc = base+c.m.page) (pairs : Nat → W × W)
    (ok : OpenOK a s)
    (safe : Reloc.Safe base c.out.link.fixups (newFrame a s) (openedImage a s 352) pairs c.m.relocs)
    (link : W) (ret : Reloc.Read (initial a s true true base c.m.relocs pairs) (newFrame a s+8) link)
    (parent : Reloc.Read (initial a s true true base c.m.relocs pairs) (newFrame a s) (s.reg a.fp)) :
    ∃ k t, 0 < k ∧ Run (a.machine env (c.rom base)) k s t ∧ t.pc = link.toNat ∧
      t.reg a.fp = s.reg a.fp ∧ t.reg a.sp = (if a.arm then s.reg a.sp else s.reg a.sp+8) ∧
      t.storage = initial a s true true base c.m.relocs pairs := by
  obtain ⟨_,_,code⟩ := lower_startup lowered layout linux base
  simp only [shared,pie,if_true] at code
  obtain ⟨k,t,pos,r,back,fp,sp,st⟩ := dso_init_run a env ha pc pairs ok safe link ret parent code
  refine ⟨k,t,pos,r,back,fp,sp.trans ?_,st⟩
  cases a
  · change s.reg 4 - 8 + 16 = s.reg 4 + 8
    rw [show (16 : W) = 8+8 by decide,← BitVec.add_assoc,BitVec.sub_add_cancel]
  · change s.reg 31 - 16 + 16 = s.reg 31
    rw [BitVec.sub_add_cancel]

end Dual.Startup

namespace Dual.Startup

-- The saved frame is installed by the prolog. The AMD64 return address
-- was pushed by the caller, whereas AArch64 spills X30 on entry.
structure Record (a : ISA) (s : State) (link : W) : Prop where
  space : 352 ≤ (newFrame a s).toNat
  bound : (newFrame a s).toNat+16 ≤ 2^64
  readable : ∀ i < 16, s.storage.rd ((newFrame a s).toNat+i) = true
  quiet : ∀ i ∈ [0,8], s.storage.obs ((newFrame a s).toNat+i) = false
  fromCaller : a = .amd64 → readLE s.storage.mem ((newFrame a s).toNat+8) 8 = some link.toNat
  fromLR : a = .arm64 → s.reg 30 = link

def OutsideRecord (base : Nat) (fp : W) (pairs : Nat → W × W) (n : Nat) :=
  ∀ j < n, (word base+(pairs j).1).toNat+8 ≤ fp.toNat ∨
    fp.toNat+16 ≤ (word base+(pairs j).1).toNat


theorem scratch_below {fp : W} (space : 352 ≤ fp.toNat) {d : Int} (h : Scratch d) :
    (cell fp d).toNat+8 ≤ fp.toNat := by
  have cap := fp.isLt
  unfold Scratch at h
  have lo : 0 ≤ (fp.toNat : Int)+d := by omega
  have hi : (fp.toNat : Int)+d < ((2^64 : Nat) : Int) := by omega
  have eq : BitVec.ofNat 64 fp.toNat = fp := by simp
  rw [cell,residue_word,← eq,← BitVec.ofInt_natCast,
    ← BitVec.ofInt_add,BitVec.toNat_ofInt,Int.emod_eq_of_lt lo hi]
  simp only [BitVec.ofInt_natCast,eq]
  omega

theorem untouched {p : Nat} {d : W} (st : Storage) (v : W) (h : d.toNat+8 ≤ p) :
    (st.poke d v).mem p = st.mem p := by
  simp only [Storage.poke,writeLE,if_neg (show ¬(d.toNat ≤ p ∧ p < d.toNat+8) by omega)]

theorem record_unmodified {fp : W} (space : 352 ≤ fp.toNat)
    (base : Nat) (st : Storage) (pairs : Nat → W × W) (n : Nat)
    (out : OutsideRecord base fp pairs n) {p : Nat} (lo : fp.toNat ≤ p) (hi : p < fp.toNat+16) :
    (Reloc.image base fp st pairs n).mem p = st.mem p := by
  have prior (d : Int) (hd : d ∈ [(-8 : Int),-16,-24,-32]) : (cell fp d).toNat+8 ≤ p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    exact Nat.le_trans (scratch_below space (by unfold Scratch; omega)) lo
  induction n with
  | zero =>
    rw [Reloc.image]; exact untouched _ _ (prior _ (by simp))
  | succ n ih =>
    rw [Reloc.image,Reloc.patched_other,ih (fun j h => out j (by omega))]
    refine ⟨fun d hd => Or.inr (prior d (List.mem_cons_of_mem _ hd)),?_⟩
    have := out n (by omega); omega

theorem saved_record {a : ISA} {s : State} {link : W} (h : Record a s link)
    : readLE (headerMem a s).mem (newFrame a s).toNat 8 = some (s.reg a.fp).toNat ∧
      readLE (headerMem a s).mem ((newFrame a s).toNat+8) 8 = some link.toNat := by
  have cap := h.bound
  have ptr : (newFrame a s+8).toNat = (newFrame a s).toNat+8 := by simp [BitVec.toNat_add]; omega
  cases a
  · change readLE (writeLE _ _ _ _) _ 8 = _ ∧ readLE (writeLE _ _ _ _) _ 8 = _
    refine ⟨readLE_writeLE _ _ _ _ (s.reg 5).isLt,Eq.trans ?_ (h.fromCaller rfl)⟩
    apply readLE_ext
    intro p lo _
    change (s.reg 4-8).toNat+8 ≤ p at lo
    exact if_neg (by omega)
  · have eq : s.reg 31-8 = newFrame .arm64 s+8 := by
      change s.reg 31-8 = s.reg 31-16+8
      rw [BitVec.sub_eq_iff_eq_add,BitVec.add_assoc,show (8:W)+8 = 16 by decide,BitVec.sub_add_cancel]
    simp only [headerMem,Storage.poke,eq,h.fromLR rfl,ptr]
    refine ⟨?_,readLE_writeLE _ _ _ _ link.isLt⟩
    refine Eq.trans ?_ (readLE_writeLE s.storage.mem (s.reg 31-16).toNat 8 _ (s.reg 29).isLt)
    apply readLE_ext
    intro p _ hi
    change p < (newFrame .arm64 s).toNat+8 at hi
    exact if_neg (by omega)

def Attributes (st post : Storage) := post.rd = st.rd ∧ post.obs = st.obs

theorem attributes_poke {st post : Storage} (p v : W) (h : Attributes st post) :
    Attributes st (post.poke p v) := h

theorem attributes_value {st post : Storage} (base : Nat) (fp v : W) (d : Int)
    (h : Attributes st post) : Attributes st (Reloc.valueAt base fp post v d) :=
  attributes_poke _ _ (attributes_poke _ _ h)

theorem attributes_patch {st post : Storage} (base : Nat) (fp dst v : W)
    (h : Attributes st post) : Attributes st (Reloc.patched base fp post dst v) :=
  attributes_poke _ _ (attributes_value _ _ _ _ (attributes_value _ _ _ _ h))

theorem image_attributes (base : Nat) (fp : W) (st : Storage) (pairs : Nat → W × W) (n : Nat) :
    Attributes st (Reloc.image base fp st pairs n) := by
  induction n with
  | zero => rw [Reloc.image]; exact attributes_poke _ _ ⟨rfl,rfl⟩
  | succ n ih => rw [Reloc.image]; exact attributes_patch _ _ _ _ ih

theorem record_attributes (a : ISA) (s : State) (base : Nat) (pairs : Nat → W × W) (n : Nat) :
    (initial a s true true base n pairs).rd = s.storage.rd ∧
    (initial a s true true base n pairs).obs = s.storage.obs := by
  simp only [initial,if_true,before]
  have ha := image_attributes base (newFrame a s) (openedImage a s 352) pairs n
  have o := opened_nonmem a s 352
  have rd := congrArg Storage.rd o
  have ob := congrArg Storage.obs o
  exact ⟨ha.1.trans rd,ha.2.trans ob⟩

theorem record_probe (fp : W) (space : 352 ≤ fp.toNat) : (probeAt fp 352 1).toNat+8 ≤ fp.toNat := by
  simp [probeAt,word,BitVec.toNat_sub]; omega

theorem record_reads {a : ISA} {s : State} {link : W} (h : Record a s link)
    (base : Nat) (pairs : Nat → W × W) (n : Nat)
    (out : OutsideRecord base (newFrame a s) pairs n) :
    let st := initial a s true true base n pairs
    Reloc.Read st (newFrame a s) (s.reg a.fp) ∧ Reloc.Read st (newFrame a s+8) link := by
  let fp := newFrame a s
  let mem := headerMem a s
  let final := initial a s true true base n pairs
  have space : 352 ≤ fp.toNat := h.space
  have cap : fp.toNat+16 ≤ 2^64 := h.bound
  have ptr : (fp+8).toNat = fp.toNat+8 := by simp [BitVec.toNat_add]; omega
  have saved := saved_record h
  have reads : ∀ p, fp.toNat ≤ p → p < fp.toNat+16 → final.mem p = mem.mem p := by
    intro p lo hi
    refine Eq.trans (record_unmodified space base (openedImage a s 352) pairs n out lo hi) ?_
    have prev := record_probe fp space
    change (mem.poke (probeAt fp 352 1) (probeValue a s)).mem p = mem.mem p
    exact untouched _ _ (Nat.le_trans prev lo)
  have attr := record_attributes a s base pairs
  have rd : final.rd = s.storage.rd := (attr n).1
  have obs : final.obs = s.storage.obs := (attr n).2
  change Reloc.Read final fp _ ∧ Reloc.Read final (fp+8) _
  simp only [Reloc.Read,Storage.valid,rd,obs,ptr,Bool.false_eq_true,↓reduceIte]
  have perm (i : Nat) (lt : i < 16) : s.storage.rd (fp.toNat+i) = true := h.readable i lt
  exact ⟨⟨⟨by omega,fun i hi => perm i (by omega),fun _ =>
    (readLE_ext (fun p l u => reads p l (by omega))).trans saved.1⟩,h.quiet 0 (by simp)⟩,
    ⟨⟨by omega,fun i hi => by rw [Nat.add_assoc]; exact perm _ (by omega),fun _ =>
      (readLE_ext (fun p l u => reads p (by omega) (by omega))).trans saved.2⟩,
    h.quiet 8 (by simp)⟩⟩

theorem lower_dso_record {c : Certificate} (lowered : lower c.m c.cfg = .ok c.out)
    (layout : siteCheck c.out = true) (linux : c.m.win = false)
    (shared : c.m.shared = true) (pie : c.cfg.biased = true)
    (a : ISA) (env : Kernel) {s : State} (ha : s.pc%4 = 0)
    {base} (pc : s.pc = base+c.m.page) (pairs : Nat → W × W)
    (ok : OpenOK a s)
    (safe : Reloc.Safe base c.out.link.fixups (newFrame a s) (openedImage a s 352) pairs c.m.relocs)
    {link : W} (record : Record a s link)
    (out : OutsideRecord base (newFrame a s) pairs c.m.relocs) :
    ∃ k t, 0 < k ∧ Run (a.machine env (c.rom base)) k s t ∧ t.pc = link.toNat ∧
      t.reg a.fp = s.reg a.fp ∧ t.reg a.sp = (if a.arm then s.reg a.sp else s.reg a.sp+8) ∧
      t.storage = initial a s true true base c.m.relocs pairs := by
  obtain ⟨parent,ret⟩ := record_reads record base pairs c.m.relocs out
  exact lower_dso_init lowered layout linux shared pie a env ha pc pairs ok safe link ret parent

end Dual.Startup
