-- SPDX-License-Identifier: Apache-2.0
import Linkage

namespace Dual

def probeCode (z : Nat) := kx z ++ [x86 0x4829c4,x86 0x4889e0,x86 0x488910] ++ ka 15 z ++
    [arm 0xcb2f63ff,arm 0xf90003ff]

def probeValue (a : ISA) (s : State) := if a == .amd64 then s.reg 2 else 0

-- RCX and X8 cross the page probes in R11 and X17.
def BankGP (a : ISA) (j : Nat) : Prop :=
  match a with
  | .amd64 => j ∈ [2,6,7,8,9]
  | .arm64 => j < 8

structure Probed (a : ISA) (s t : State) (sp : W) (st : Storage) : Prop where
  mem : t.storage = st
  stack : t.reg a.sp = sp
  frame : t.reg a.fp = s.reg a.fp
  saved : t.reg a.tmp = s.reg a.tmp
  data : probeValue a t = probeValue a s
  gp : ∀ j, BankGP a j → t.reg j = s.reg j

theorem probe_X (env : Kernel) (s : State) (z : Nat)
    (ok : QuietWrite s (s.reg 4-word z)) :
    ∃ t, Straight (X64.step env) 62 s (raw (probeCode z)) t ∧
      Probed .amd64 s t (s.reg 4-word z) (s.storage.poke (s.reg 4-word z) (s.reg 2)) := by
  obtain ⟨u,k,y,m,r⟩ := kx_value env s z
  let p := s.reg 4 - word z
  rw [residue_word,BitVec.ofInt_natCast] at y
  let v := {((u.advance 3).put 4 p) with flags := subFlags (u.reg 4) (u.reg 0)}
  have he : X64.eval env (.bin 0x29 4 0) (u.advance 3) = some v := by
    simp [X64.eval,v,State.advance,p,y,r 4 (by decide) (by decide),word]
  have l := x3_straight env u 72 41 196 _ v (by intro; rfl) he rfl
  let w := (v.advance 5).put 0 p
  have g := move_X env (v.advance 1) 72 137 224 4 0 (by intro; rfl)
  let t := w.advance 3
  have e : X64.eval env (.mem false false 8 2 0) t = some (t.poke p (s.reg 2)) := by
    change t.store p 8 (u.reg 2).toNat = _
    rw [r 2 (by decide) (by decide)]
    exact (ok.transfer (t := t) (congrArg Storage.wr m) (congrArg Storage.obs m)).store _
  have h := x3_straight env w 72 137 16 _ _ (by intro; rfl) e rfl
  let ps := ka 15 z ++ [arm 0xcb2f63ff,arm 0xf90003ff]
  obtain ⟨b,run,reg,st⟩ := skip_arm_X env ((t.poke p (s.reg 2)).advance 1) ps
    (by unfold ps; rw [List.forall_mem_append]; simp [ka,arm,Packet.family])
  refine ⟨b,?_,?_,reg 4 (by decide),(reg 5 (by decide)).trans (r 5 (by decide) (by decide)),
    (reg 11 (by decide)).trans (r 11 (by decide) (by decide)),
    (reg 2 (by decide)).trans (r 2 (by decide) (by decide)),?_⟩
  · rw [probeCode,List.append_assoc _ (ka 15 _),raw_append,raw_append]
    exact (k.append ((l.append g).append h)).append run
  · exact st.trans (congrArg (fun x : Storage => x.poke p (s.reg 2)) m)

  · intro j hj
    simp only [BankGP,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;>
      exact (reg _ (by decide)).trans (r _ (by decide) (by decide))

theorem probe_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (z : Nat)
    (ok : QuietWrite s (s.reg 31-word z)) :
    ∃ t, Straight (A64.step env) 32 s (raw (probeCode z)) t ∧
      Probed .arm64 s t (s.reg 31-word z) (s.storage.poke (s.reg 31-word z) 0) := by
  let ps := kx z ++ [x86 0x4829c4,x86 0x4889e0,x86 0x488910]
  obtain ⟨u,k,ua,m,r⟩ := skip_x_preserve (fun j => j ≥ 17 ∨ j < 8) env s ha ps (by
    intro p hp
    simp [ps,kx] at hp
    rcases hp with rfl|rfl|rfl|⟨_,_,rfl|rfl⟩|rfl|rfl|rfl <;> simp [x86,byteAt,Packet.bytes])
  obtain ⟨v,l,y,n,b⟩ := ka_value env u ua z 15 (by decide) (by decide)
  have va : v.pc%4 = 0 := by have : v.pc = u.pc+32 := l.1; omega
  let p := s.reg 31 - word z
  let w := ((wrapper v).advance 4).put 31 p
  have eq : v.reg 31-v.reg 15 = p := by
    rw [b 31 (by decide) (by decide),r 31 (by decide),y,residue_word,BitVec.ofInt_natCast]; rfl
  have e : A64.eval env (.alu 0xcb000000 31 31 15) (wrapper v) = some w := by
    change some (((wrapper v).advance 4).put 31 (v.reg 31-v.reg 15)) = _
    rw [eq]
  have j := arm_straight env v va 0xff 0x63 0x2f 0xcb _ _ rfl e rfl
  have wa : w.pc%4 = 0 := by change (v.pc+8)%4 = 0; omega
  let t := (wrapper w).advance 4
  have st := n.trans m
  have write : A64.eval env .probe (wrapper w) = some (t.poke p 0) :=
    (ok.transfer (t := t) (congrArg Storage.wr st) (congrArg Storage.obs st)).store 0
  have g := arm_straight env w wa 0xff 3 0 0xf9 _ _ rfl write rfl
  refine ⟨t.poke p 0,?_,congrArg (fun x : Storage => x.poke p 0) st,rfl,
    (b 29 (by decide) (by decide)).trans (r 29 (by decide)),
    (b 17 (by decide) (by decide)).trans (r 17 (by decide)),rfl,?_⟩
  · rw [probeCode,raw_append,raw_append]
    exact ((k.append l).append (j.append g))
  · intro i hi
    change i < 8 at hi
    simp [t,w,State.poke,wrapper,page,A64.adrp,A64.setRd,State.advance,
      show i ≠ 16 by omega,show i ≠ 31 by omega,b i (by omega) (by omega),r i (.inr hi)]

def probeAt (p : W) (depth j : Nat) := p-word (min depth (4096*j))

def probeList (depth n : Nat) :=
  (List.range n).flatMap fun j => probeCode (min 4096 (depth-4096*j))

def probeMem (st : Storage) (p x : W) (depth n : Nat) :=
  (List.range n).foldl (fun m j => m.poke (probeAt p depth (j+1)) x) st

theorem probe_next (p : W) (depth n : Nat) :
    probeAt p depth n - word (min 4096 (depth-4096*n)) = probeAt p depth (n+1) := by
  rw [probeAt,probeAt,show min depth (4096*(n+1)) =
    min depth (4096*n)+min 4096 (depth-4096*n) by omega,word,word,word,BitVec.ofNat_add]
  rw [← BitVec.add_neg_eq_sub,← BitVec.add_neg_eq_sub,← BitVec.add_neg_eq_sub,BitVec.neg_add,
    ← BitVec.add_neg_eq_sub,BitVec.add_assoc]

theorem probe_mem_permissions (st : Storage) (p x : W) (depth n : Nat) :
    (probeMem st p x depth n).wr = st.wr ∧ (probeMem st p x depth n).obs = st.obs := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [probeMem,List.range_succ,List.foldl_append]
    exact ih

theorem probe_stack (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (depth n : Nat)
    (ok : ∀ j < n, QuietWrite s (probeAt (s.reg a.sp) depth (j+1))) :
    ∃ count t, Straight (a.machine env) count s (raw (probeList depth n)) t ∧
      Probed a s t (probeAt (s.reg a.sp) depth n)
        (probeMem s.storage (s.reg a.sp) (probeValue a s) depth n) := by
  induction n with
  | zero =>
    refine ⟨0,s,Straight.empty _ _,rfl,?_,rfl,rfl,rfl,fun _ _ => rfl⟩
    simp [probeAt,word]
  | succ n ih =>
    obtain ⟨count,u,k,b⟩ := ih (fun j hj => ok _ (by omega))
    have ua : u.pc%4 = 0 := by rw [k.1,Nat.add_mod,ha,raw_aligned]
    let z := min 4096 (depth-4096*n)
    let p := u.reg a.sp-word z
    have addr : p = probeAt (s.reg a.sp) depth (n+1) := by unfold p; rw [b.stack,probe_next]
    have perms := probe_mem_permissions s.storage (s.reg a.sp) (probeValue a s) depth n
    have valid : QuietWrite u p := by
      rw [addr]
      exact (ok n (by omega)).transfer ((congrArg Storage.wr b.mem).trans perms.1)
        ((congrArg Storage.obs b.mem).trans perms.2)
    have next : ∃ j t, Straight (a.machine env) j u (raw (probeCode z)) t ∧
        Probed a u t p (u.storage.poke p (probeValue a u)) := by
      cases a with
      | amd64 => exact ⟨62,probe_X env u z valid⟩
      | arm64 => exact ⟨32,probe_A env u ua z valid⟩
    obtain ⟨j,t,l,r⟩ := next
    refine ⟨count+j,t,?_,?_,r.stack.trans addr,r.frame.trans b.frame,r.saved.trans b.saved,
      r.data.trans b.data,fun i hi => (r.gp i hi).trans (b.gp i hi)⟩
    · rw [probeList,List.range_succ,List.flatMap_append,List.flatMap_singleton,raw_append]
      exact k.append l
    · rw [r.mem,b.mem,addr,b.data]
      unfold probeMem
      rw [List.range_succ,List.foldl_append]; rfl

end Dual

namespace Dual

def headerCode := [arm 0xa9bf7bfd,arm 0x910003fd,arm 0xaa0803f1,x86 0x55,x86 0x4889e5,x86 0x4989cb]

def newFrame (a : ISA) (s : State) : W :=
  match a with
  | .amd64 => s.reg 4-8
  | .arm64 => s.reg 31-16

def headerMem (a : ISA) (s : State) :=
  match a with
  | .amd64 => s.storage.poke (s.reg 4-8) (s.reg 5)
  | .arm64 => (s.storage.poke (s.reg 31-16) (s.reg 29)).poke (s.reg 31-8) (s.reg 30)

def savedArg (a : ISA) (s : State) :=
  match a with
  | .amd64 => s.reg 1
  | .arm64 => s.reg 8

structure Opened (a : ISA) (s t : State) : Prop where
  mem : t.storage = headerMem a s
  stack : t.reg a.sp = newFrame a s
  frame : t.reg a.fp = newFrame a s
  saved : t.reg a.tmp = savedArg a s
  data : probeValue a t = probeValue a s
  gp : ∀ j, BankGP a j → t.reg j = s.reg j

theorem header_X (env : Kernel) (s : State) (fp : QuietWrite s (s.reg 4-8)) :
    ∃ t, Straight (X64.step env) 14 s (raw headerCode) t ∧ Opened .amd64 s t := by
  let u := leaScratch s 0xa9bf7bfd
  let v := leaScratch u 0x910003fd
  let w := leaScratch v 0xaa0803f1
  have k := norm_tail_X env s 0xa9bf7bfd
  have l := norm_tail_X env u 0x910003fd
  have m := norm_tail_X env v 0xaa0803f1
  let p := s.reg 4-8
  let z := ((w.advance 3).poke p (s.reg 5)).put 4 p
  have push : X64.eval env .pushBP (w.advance 3) = some z := by
    have write := (fp.transfer (t := w.advance 3) rfl rfl).store (s.reg 5)
    change ((w.advance 3).store p 8 (s.reg 5).toNat).bind _ = _
    rw [show (w.advance 3).store p 8 (s.reg 5).toNat = _ from write]
    rfl
  have n := x1_straight env w 0x55 .pushBP z (by intro; rfl) push rfl
  have g := move_X env (z.advance 1) 72 137 229 4 5 (by intro; rfl)
  have j := move_X env ((z.advance 5).put 5 p) 73 137 203 1 11 (by intro; rfl)
  refine ⟨_,((((k.append l).append m).append n).append g).append j,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  simp [BankGP] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem header_A (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (fp : QuietWrite s (s.reg 31-16)) (lr : QuietWrite s (s.reg 31-8)) :
    ∃ t, Straight (A64.step env) 9 s (raw headerCode) t ∧ Opened .arm64 s t := by
  let p := s.reg 31-16
  let q := s.reg 31-8
  let u := (wrapper s).advance 4
  let v := u.poke p (s.reg 29)
  let w := (v.poke q (s.reg 30)).put 31 p
  have e : A64.eval env .stp (wrapper s) = some w := by
    have w1 : u.store p 8 (s.reg 29).toNat = some v := (fp.transfer (t := u) rfl rfl).store _
    have w2 : v.store q 8 (s.reg 30).toNat = some (v.poke q (s.reg 30)) :=
      (lr.transfer (t := v) rfl rfl).store _
    change (u.store p 8 (s.reg 29).toNat).bind (fun b =>
      (b.store q 8 (s.reg 30).toNat).bind (fun c => some (c.put 31 p))) = _
    rw [w1]; exact congrArg (fun t : Option State => t.bind (fun c => some (c.put 31 p))) w2
  have k := arm_straight env s ha 0xfd 0x7b 0xbf 0xa9 .stp w rfl e rfl
  have wa : w.pc%4 = 0 := by change (s.pc+8)%4 = 0; omega
  let z := ((wrapper w).advance 4).put 29 p
  have l := arm_straight env w wa 0xfd 3 0 0x91 (.mov 29 31) z rfl rfl rfl
  have za : z.pc%4 = 0 := by change (s.pc+16)%4 = 0; omega
  let b := ((wrapper z).advance 4).put 17 (s.reg 8)
  have m := arm_straight env z za 0xf1 3 8 0xaa (.mov 17 8) b rfl rfl rfl
  have ba : b.pc%4 = 0 := by change (s.pc+24)%4 = 0; omega
  let c := page b 0x90 0x90 0x55
  let d := page c 0x48 0x89 0xe5
  have ca : c.pc%4 = 0 := by change (s.pc+28)%4 = 0; omega
  have da : d.pc%4 = 0 := by change (s.pc+32)%4 = 0; omega
  have n := skip_one_A env b ba 0x90 0x90 0x55
  have g := skip_one_A env c ca 0x48 0x89 0xe5
  have j := skip_one_A env d da 0x49 0x89 0xcb
  refine ⟨_,((((k.append l).append m).append n).append g).append j,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  change i < 8 at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Dual

namespace Dual

def keptArg (a : ISA) : Nat := match a with | .amd64 => 11 | .arm64 => 8

theorem keep_arg (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) :
    ∃ t, Straight (a.machine env) 2 s (raw [arm 0xaa1103e8]) t ∧
      t.storage = s.storage ∧ t.reg a.fp = s.reg a.fp ∧ t.reg a.sp = s.reg a.sp ∧
      t.reg (keptArg a) = s.reg a.tmp ∧ ∀ j, BankGP a j → t.reg j = s.reg j := by
  cases a with
  | amd64 =>
    refine ⟨_,norm_tail_X env s 0xaa1103e8,rfl,rfl,rfl,rfl,?_⟩
    intro i hi
    simp [BankGP] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl
  | arm64 =>
    refine ⟨_,arm_straight env s ha 0xe8 3 0x11 0xaa (.mov 8 17)
      (((wrapper s).advance 4).put 8 (s.reg 17)) rfl rfl rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i hi
    change i < 8 at hi
    simp [wrapper,page,A64.adrp,A64.setRd,State.advance,show i ≠ 8 by omega,show i ≠ 16 by omega]

theorem prolog_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (depth : Nat)
    (fp : QuietWrite s (newFrame a s)) (ret : a = .arm64 → QuietWrite s (s.reg 31-8))
    (ok : ∀ j < (depth+4095)/4096, QuietWrite s (probeAt (newFrame a s) depth (j+1))) :
    ∃ n t, n > 0 ∧ Straight (a.machine env) n s (raw (prolog depth)) t ∧
      t.storage = probeMem (headerMem a s) (newFrame a s) (probeValue a s) depth ((depth+4095)/4096) ∧
      t.reg a.fp = newFrame a s ∧ t.reg a.sp = newFrame a s-word depth ∧
      t.reg (keptArg a) = savedArg a s ∧ ∀ j, BankGP a j → t.reg j = s.reg j := by
  have pre : ∃ n u, Straight (a.machine env) n s (raw headerCode) u ∧ Opened a s u := by
    cases a with
    | amd64 => exact ⟨14,header_X env s fp⟩
    | arm64 => exact ⟨9,header_A env s ha fp (ret rfl)⟩
  obtain ⟨n,u,k,b⟩ := pre
  have ua : u.pc%4 = 0 := by rw [k.1,Nat.add_mod,ha,raw_aligned]
  let pages := (depth+4095)/4096
  obtain ⟨m,v,l,r⟩ := probe_stack a env u ua depth pages (by
    intro j hj
    rw [b.stack]
    apply (ok j hj).transfer
    · exact (congrArg Storage.wr b.mem).trans (by cases a <;> rfl)
    · exact (congrArg Storage.obs b.mem).trans (by cases a <;> rfl))
  have va : v.pc%4 = 0 := by rw [l.1,Nat.add_mod,ua,raw_aligned]
  obtain ⟨t,g,st,tf,ts,val,gp⟩ := keep_arg a env v va
  refine ⟨n+m+2,t,by omega,?_,?_,tf.trans (r.frame.trans b.frame),?_,val.trans (r.saved.trans b.saved),
    fun i hi => (gp i hi).trans ((r.gp i hi).trans (b.gp i hi))⟩
  · change Straight _ _ _ (raw (headerCode ++ probeList depth pages ++ [arm 0xaa1103e8])) _
    rw [raw_append,raw_append]
    exact (k.append l).append g
  · rw [st,r.mem,b.mem,b.stack,b.data]
  · rw [ts,r.stack,b.stack,probeAt,show min depth (4096*pages) = depth by unfold pages; omega]

end Dual
