-- SPDX-License-Identifier: Apache-2.0
import Control

namespace Dual

theorem x3_fall (env : Kernel) {rom : ROM} {s t : State} {a b c : UInt8} {op : X64.Instr}
    (hd : X64.Decodes [a,b,c] op) (h : At rom s.pc [a,b,c,0x90])
    (he : X64.eval env op (s.advance 3) = some t) (pc : t.pc = s.pc+3) :
    Run (X64.step env rom) 2 s (t.advance 1) := by
  obtain ⟨h1,h2⟩ := At.split (bs := [a,b,c]) (cs := [0x90]) h
  refine .next ((X64.eval_opcode_X env h1 hd).trans he) (.next (xnop env ?_) (.refl _))
  rw [pc]; exact h2

def repaired (s : State) := (s.advance 12).put 10 (s.reg 11)

theorem decode_repair : X64.Decodes [0x4d,0x89,0xda] (.mov 10 11 false) := by intro; rfl

theorem decode_syscall : X64.Decodes [0x0f,0x05] .syscall := by intro; rfl
theorem bytes_repair : raw (sysTail true) = [0x90,0x44,0x8d,0x90,1,0,0,0xd4,0x4d,0x89,0xda,0x90,0x90,0x0f,0x05,0x90] := by rfl

theorem repair_packet_X (env : Kernel) {rom : ROM} {s : State}
    (h : At rom s.pc [0x4d,0x89,0xda,0x90,0x90,0x0f,0x05,0x90]) :
    ∃ t, Run (X64.step env rom) 3 s t ∧ t.reg 10 = s.reg 11 ∧
      t.pc = s.pc+5 ∧ X64.decode (rom t.pc) = some (.syscall,2) := by
  obtain ⟨h2,h3⟩ := At.split (bs := [0x4d,0x89,0xda,0x90]) (cs := [0x90,0x0f,0x05,0x90]) h
  obtain ⟨h3,h4⟩ := At.split (bs := [0x90]) (cs := [0x0f,0x05,0x90]) h3
  let v := (s.advance 3).put 10 (s.reg 11)
  have k := x3_fall env (s := s) (t := v) decode_repair h2 rfl rfl
  refine ⟨v.advance 2,steps_append k (.next (xnop env (s := v.advance 1) h3) (.refl _)),rfl,rfl,?_⟩
  exact X64.fetch_exact_X (s := v.advance 2) (At.split (bs := [0x0f,0x05]) (cs := [0x90]) h4).1 decode_syscall

theorem sys_arg4_X (env : Kernel) {rom : ROM} {s : State}
    (h : At rom s.pc (raw (sysTail true))) :
    ∃ t, Run (X64.step env rom) 5 s t ∧ t.reg 10 = s.reg 11 ∧
      t.pc = s.pc+13 ∧ X64.decode (rom t.pc) = some (.syscall,2) := by
  rw [bytes_repair] at h
  obtain ⟨h1,h2⟩ := At.split (bs := [0x90,0x44,0x8d,0x90,1,0,0,0xd4])
    (cs := [0x4d,0x89,0xda,0x90,0x90,0x0f,0x05,0x90]) h
  have r := lea_envelope env (s := s) (a := 1) (b := 0) (c := 0) (d := 0xd4) h1
  obtain ⟨t,k,hreg,hpc,hd⟩ := repair_packet_X env (s := leaScratch s (join32 1 0 0 0xd4)) h2
  exact ⟨t,steps_append r k,hreg,hpc,hd⟩

theorem jump_X (env : Kernel) {rom : ROM} {s : State} (h : At rom s.pc (raw jump)) :
    Run (X64.step env rom) 3 s ((leaScratch s 0xd61f0220).branch (s.reg 11)) := by
  obtain ⟨h1,h2⟩ := At.split (bs := (arm 0xd61f0220).bytes) (cs := [0x41,0xff,0xe3,0x90]) h
  have k := lea_envelope env (a := 0x20) (b := 2) (c := 0x1f) (d := 0xd6) h1
  let t := leaScratch s 0xd61f0220
  refine steps_append k (.next (t := t.branch (s.reg 11)) ?_ (.refl _))
  change X64.step env rom t = _
  rw [X64.eval_opcode_X env (s := t) (At.split (bs := [0x41,0xff,0xe3]) (cs := [0x90]) h2).1
    (i := .jump) (by intro; rfl)]
  rfl

def callScratch (s : State) := leaScratch (leaScratch s 0x1000009e) 0xd61f0220

theorem call_X (env : Kernel) {rom : ROM} {s : State} (h : At rom s.pc (raw callTail))
    {target : Nat} {t u : State}
    (ld : ((callScratch s).advance 4).load (s.reg 5 - 112) 8 = some (target,t))
    (st : X64.push t (word (s.pc+20)) = some u) :
    Run (X64.step env rom) 6 s (u.branch (word target)) := by
  obtain ⟨h1,h2⟩ := At.split (bs := (arm 0x1000009e).bytes)
    (cs := (arm 0xd61f0220).bytes ++ Packet.call.bytes) h
  obtain ⟨h2,h3⟩ := h2.split
  have a := lea_envelope env (a := 0x9e) (b := 0) (c := 0) (d := 0x10) h1
  have b := lea_envelope env (s := leaScratch s 0x1000009e)
    (a := 0x20) (b := 2) (c := 0x1f) (d := 0xd6) h2
  exact steps_append (steps_append a b) (call_tail_X env (s := callScratch s) h3 ld st)

theorem return_X (env : Kernel) {rom : ROM} {s t : State} (h : At rom s.pc (raw bareReturn))
    (ld : X64.pop ((leaScratch s 0xd65f03c0).advance 3) true = some t) :
    Run (X64.step env rom) 5 s t := by
  obtain ⟨h1,h2⟩ := At.split (bs := (arm 0xd65f03c0).bytes) (cs := [0x90,0x90,0xc3,0x90]) h
  obtain ⟨h2,h3⟩ := At.split (bs := [0x90,0x90]) (cs := [0xc3,0x90]) h2
  let u := leaScratch s 0xd65f03c0
  have k := lea_envelope env (a := 0xc0) (b := 3) (c := 0x5f) (d := 0xd6) h1
  refine steps_append (steps_append k (nops env u 2 h2)) (.next (t := t) ?_ (.refl _))
  rw [X64.eval_opcode_X env (s := u.advance 2) (At.split (bs := [0xc3]) (cs := [0x90]) h3).1
    (i := .ret) (by intro; rfl)]
  exact ld

def tested (s : State) := {s.advance 4 with flags := resultFlags (s.reg 0)}
def beforeJZ (s : State) := (leaScratch (tested s) 0xb40000a0).advance 1

theorem nz_X (env : Kernel) {rom : ROM} {s : State} (h : At rom s.pc (raw nz))
    (fits : s.pc+28 < 2^64) :
    ∃ n t, n > 0 ∧ Run (X64.step env rom) n s t ∧
      t.pc = (if s.reg 0 == 0 then s.pc+28 else (s.reg 11).toNat) ∧ t.trace = s.trace ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 := by
  obtain ⟨h1,h2⟩ := At.split (bs := [0x48,0x85,0xc0,0x90])
    (cs := (arm 0xb40000a0).bytes ++ ([0x90,0x74,0x0d,0x90] ++ raw jump)) h
  obtain ⟨h2,h3⟩ := h2.split
  obtain ⟨h3,h4⟩ := h3.split
  obtain ⟨h3,h5⟩ := At.split (bs := [0x90]) (cs := [0x74,0x0d,0x90]) h3
  obtain ⟨h5,h6⟩ := At.split (bs := [0x74,0x0d]) (cs := [0x90]) h5
  have r : Run (X64.step env rom) 2 s (tested s) :=
    x3_fall env (op := .test) (t := {(s.advance 3) with flags := resultFlags (s.reg 0)})
      (by intro; rfl) h1 rfl rfl
  have l := lea_envelope env (s := tested s) (a := 0xa0) (b := 0) (c := 0) (d := 0xb4) h2
  have k : Run (X64.step env rom) 5 s (beforeJZ s) :=
    steps_append (steps_append r l) (.next (xnop env h3) (.refl _))
  have e := X64.eval_opcode_X env (s := beforeJZ s) h5 (i := .jz 13) (by intro; rfl)
  let t := (beforeJZ s).advance 2
  change X64.step env rom (beforeJZ s) = some (if s.reg 0 == 0 then
    t.branch (word (s.pc+15) + 13) else t) at e
  split at e
  · rename_i hz
    refine ⟨6,_,by decide,steps_append k (.next e (.refl _)),?_,rfl,rfl,rfl,rfl⟩
    rw [if_pos hz]
    simp [State.branch,word,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rename_i hn
    have j := jump_X env (s := t.advance 1) h4
    refine ⟨10,_,by decide,steps_append k (.next e (.next (xnop env h6) j)),?_,rfl,rfl,rfl,rfl⟩
    rw [if_neg hn]
    rfl
end Dual

namespace Dual

theorem x2_fall (env : Kernel) {s t : State} {a b : UInt8} {op : X64.Instr}
    (hd : X64.Decodes [a,b] op) (he : X64.eval env op (s.advance 3) = some t) (pc : t.pc = s.pc+3) :
    Straight (X64.step env) 3 s [0x90,a,b,0x90] (t.advance 1) := by
  refine ⟨by simp [State.advance,pc,Nat.add_assoc],?_⟩
  intro rom h
  obtain ⟨h0,h1⟩ := At.split (bs := [0x90]) (cs := [a,b,0x90]) h
  obtain ⟨h1,h2⟩ := At.split (bs := [a,b]) (cs := [0x90]) h1
  refine .next (xnop env h0) (.next ((X64.eval_opcode_X env (s := s.advance 1) h1 hd).trans he)
    (.next (xnop env ?_) (.refl _)))
  rw [pc]; exact h2

def kxStart (s : State) (b : UInt8) :=
  let t := {(s.advance 12) with flags := resultFlags 0}
  let c := word ((s.reg 1).toNat / 256 * 256 + 8)
  ((t.put 0 0).put 1 c).put 0 (word b.toNat)

theorem kx_start (env : Kernel) (s : State) (b : UInt8) :
    Straight (X64.step env) 9 s (raw [x86 0x31c0,x86 0xb108,.x2 0xb0 b]) (kxStart s b) := by
  let t := {((s.advance 3).put 0 0) with flags := resultFlags 0}
  have e : X64.eval env (.bin 0x31 0 0) (s.advance 3) = some t := by
    simp [X64.eval,t]
  have h := x2_fall env (a := 0x31) (b := 0xc0) (by intro; rfl) e rfl
  let u := X64.putByte (t.advance 4) 1 8
  have k := x2_fall env (s := t.advance 1) (a := 0xb1) (b := 8) (t := u)
    (op := .mov8 1 8) (by intro; rfl) rfl rfl
  let v := X64.putByte (u.advance 4) 0 b
  have l := x2_fall env (s := u.advance 1) (a := 0xb0) (b := b) (t := v)
    (op := .mov8 0 b) (by intro; rfl) rfl rfl
  have he : v.advance 1 = kxStart s b := by
    simp [v,u,t,kxStart,X64.putByte,State.advance,State.put]
  rw [← he]
  exact (h.append k).append l

def xShift (s : State) :=
  let r := s.reg 0 <<< 8
  let carry := (s.reg 0).getLsbD 56
  {((s.advance 4).put 0 r) with flags := {resultFlags r with carry,overflow := r.msb != carry}}

def xDigit (s : State) (b : UInt8) :=
  X64.putByte ((xShift s).advance 4) 0 b

theorem x_digit (env : Kernel) (s : State) (b : UInt8) (h : (s.reg 1).toNat%64 = 8) :
    Straight (X64.step env) 5 s (raw [x86 0x48d3e0,.x2 0xb0 b]) (xDigit s b) := by
  have a : Straight (X64.step env) 2 s [0x48,0xd3,0xe0,0x90] (xShift s) := by
    refine ⟨rfl,?_⟩
    intro rom ha
    let r := s.reg 0 <<< 8
    let c := (s.reg 0).getLsbD 56
    let t := {((s.advance 3).put 0 r) with flags := {resultFlags r with carry := c,overflow := r.msb != c}}
    refine x3_fall env (op := .shift 4) (t := t) (by intro; rfl) ha ?_ rfl
    simp [X64.eval,State.advance,h,t,r,c]
  have k := x2_fall env (s := xShift s) (t := X64.putByte ((xShift s).advance 3) 0 b)
    (a := 0xb0) (b := b) (op := .mov8 0 b) (by intro; rfl) rfl rfl
  exact a.append k

def digitCode (bs : List UInt8) := bs.flatMap (fun b => [x86 0x48d3e0,Packet.x2 0xb0 b])

theorem x_digits (env : Kernel) (s : State) (bs : List UInt8) (h : (s.reg 1).toNat%64 = 8) :
    Straight (X64.step env) (5*bs.length) s (raw (digitCode bs)) (bs.foldl xDigit s) := by
  induction bs generalizing s with
  | nil => exact Straight.empty _ _
  | cons b bs ih =>
    have k := (x_digit env s b h).append (ih (xDigit s b) h)
    simp only [List.length_cons,Nat.mul_succ,Nat.add_comm (5*bs.length) 5,List.foldl_cons]
    simpa only [raw,digitCode,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
      List.append_assoc] using k

def radix (n : Nat) (b : UInt8) := (n*256+b.toNat)%2^64

theorem x_digit_value (s : State) (b : UInt8) :
    ((xDigit s b).reg 0).toNat = radix (s.reg 0).toNat b := by
  simp [xDigit,xShift,X64.putByte,State.advance,word,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,radix]
  omega

theorem x_digits_value (s : State) (bs : List UInt8) :
    ((bs.foldl xDigit s).reg 0).toNat = bs.foldl radix (s.reg 0).toNat := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons,ih,x_digit_value]

def lowerBytes (n : Nat) := (List.range 7).map (fun j => byteAt n (6-j))

theorem bytes_value (n : Nat) (h : n < 2^64) :
    (lowerBytes n).foldl radix (byteAt n 7).toNat = n := by
  change ([byteAt n 6,byteAt n 5,byteAt n 4,byteAt n 3,byteAt n 2,byteAt n 1,byteAt n 0] : List UInt8).foldl
    radix (byteAt n 7).toNat = n
  simp [radix,byteAt,Nat.shiftRight_eq_div_pow,Nat.toUInt8,UInt8.toNat_ofNat']
  omega

theorem x_digits_frame (s : State) (bs : List UInt8) (r : Nat) (hr : r ≠ 0) :
    (bs.foldl xDigit s).reg r = s.reg r := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons,ih]
    simp [xDigit,xShift,X64.putByte,State.advance,hr]

theorem digits_storage (s : State) (bs : List UInt8) : (bs.foldl xDigit s).storage = s.storage := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => exact ih (xDigit s b)

theorem kx_value (env : Kernel) (s : State) (v : Int) :
    ∃ t, Straight (X64.step env) 44 s (raw (kx v)) t ∧ t.reg 0 = word (residue v) ∧
      t.storage = s.storage ∧ ∀ r ≠ 0, r ≠ 1 → t.reg r = s.reg r := by
  let n := residue v
  let b := byteAt n 7
  let t := kxStart s b
  have cl : (t.reg 1).toNat%64 = 8 := by
    simp [t,kxStart,word]
    omega
  have chain := (kx_start env s b).append (x_digits env t (lowerBytes n) cl)
  refine ⟨(lowerBytes n).foldl xDigit t,chain,?_,digits_storage t _,?_⟩
  case refine_2 =>
    intro r h0 h1
    rw [x_digits_frame t _ _ h0]
    simp [t,kxStart,h0,h1,State.advance]
  have hn : n < 2^64 := by
    unfold n residue
    have := Int.emod_lt_of_pos v (by decide : (0:Int) < 2^64)
    omega
  apply BitVec.eq_of_toNat_eq
  rw [x_digits_value]
  have hb : (t.reg 0).toNat = b.toNat := by
    simp [t,kxStart,word]
  rw [hb,bytes_value n hn]
  exact (Nat.mod_eq_of_lt hn).symm
end Dual

namespace Dual

theorem skip_flags_X (env : Kernel) (s : State) (ps : Code) (h : ∀ p ∈ ps, p.family = "A") :
    ∃ t, Straight (X64.step env) (2*ps.length) s (raw ps) t ∧
      (∀ r ≠ 10, t.reg r = s.reg r) ∧ t.storage = s.storage ∧ t.flags = s.flags := by
  induction ps generalizing s with
  | nil => exact ⟨s,Straight.empty _ _,fun _ _ => rfl,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, p = Packet.arm a b c d := by
      have hp := h p (by simp)
      cases p <;> simp [Packet.family] at hp ⊢
    let t := leaScratch s (join32 a b c d)
    have k : Straight (X64.step env) 2 s (Packet.arm a b c d).bytes t :=
      ⟨rfl,fun _ ht => lea_envelope env ht⟩
    obtain ⟨u,hu,r,m,f⟩ := ih t (fun p hp => h p (List.mem_cons_of_mem _ hp))
    refine ⟨u,?_,?_,m,f⟩
    · simpa only [raw,List.flatMap_cons,List.length_cons,Nat.mul_succ,Nat.add_comm (2*ps.length) 2]
        using k.append hu
    · intro j hj
      rw [r j hj]
      simp [t,leaScratch,hj,State.advance]

theorem skip_arm_X (env : Kernel) (s : State) (ps : Code) (h : ∀ p ∈ ps, p.family = "A") :
    ∃ t, Straight (X64.step env) (2*ps.length) s (raw ps) t ∧
      (∀ r ≠ 10, t.reg r = s.reg r) ∧ t.storage = s.storage := by
  obtain ⟨t,k,r,m,_⟩ := skip_flags_X env s ps h
  exact ⟨t,k,r,m⟩

theorem constant_X (env : Kernel) (s : State) (v : Int) :
    ∃ t, Straight (X64.step env) 52 s (raw (constant v)) t ∧ t.reg 0 = word (residue v) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨t,ht,e,st,rs⟩ := kx_value env s v
  obtain ⟨u,hu,regs,su⟩ := skip_arm_X env t (ka 0 v) (by simp [ka,arm,Packet.family])
  refine ⟨u,?_,(regs 0 (by decide)).trans e,su.trans st,
    (regs 5 (by decide)).trans (rs 5 (by decide) (by decide)),
    (regs 4 (by decide)).trans (rs 4 (by decide) (by decide)),
    (regs 2 (by decide)).trans (rs 2 (by decide) (by decide))⟩
  unfold constant raw
  rw [List.flatMap_append]
  exact ht.append hu
end Dual

namespace Dual

theorem move_X (env : Kernel) (s : State) (a b c : UInt8) (r d : Nat)
    (hd : X64.Decodes [a,b,c] (.mov d r false)) :
    Straight (X64.step env) 2 s [a,b,c,0x90] ((s.advance 4).put d (s.reg r)) :=
  ⟨rfl,fun _ h => x3_fall env (t := (s.advance 3).put d (s.reg r)) hd h rfl rfl⟩

def added (s : State) (d r : Nat) :=
  let x := s.reg d
  let y := s.reg r
  let v := x+y
  {((s.advance 4).put d v) with flags := {resultFlags v with carry := decide (v < x), overflow := x.msb == y.msb && x.msb != v.msb}}

theorem add_X (env : Kernel) (s : State) (a b c : UInt8) (d r : Nat)
    (hd : X64.Decodes [a,b,c] (.bin 1 d r)) :
    Straight (X64.step env) 2 s [a,b,c,0x90] (added s d r) := by
  let t := {(added s d r) with pc := s.pc+3}
  exact ⟨rfl,fun _ h => x3_fall env (t := t) hd h rfl rfl⟩

theorem frame_addr_X (env : Kernel) (s : State) (d : Int) :
    ∃ t, Straight (X64.step env) 58 s (raw (frame d)) t ∧
      t.reg 11 = s.reg 5 + word (residue d) ∧ t.reg 2 = s.reg 2 ∧ t.reg 5 = s.reg 5 ∧ t.storage = s.storage ∧ t.reg 4 = s.reg 4 ∧ t.reg 6 = s.reg 6 := by
  obtain ⟨u,ku,vu,su,ru⟩ := kx_value env s d
  have mv := move_X env u 0x49 0x89 0xc3 0 11 (by intro; rfl)
  let v := (u.advance 4).put 11 (u.reg 0)
  have k := add_X env v 0x49 1 0xeb 11 5 (by intro; rfl)
  let ps := ka 15 d ++ [arm 0x8b0f03b1]
  obtain ⟨t,ht,rt,st⟩ := skip_arm_X env (added v 11 5) ps (by simp only [ps,List.forall_mem_append]; simp [ka,arm,Packet.family])
  refine ⟨t,?_,?_,?_,?_,st.trans su,
    (rt 4 (by decide)).trans (ru 4 (by decide) (by decide)),
    (rt 6 (by decide)).trans (ru 6 (by decide) (by decide))⟩
  · have chain := ku.append (mv.append (k.append ht))
    simpa only [raw,frame,ps,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc] using chain
  · rw [rt 11 (by decide)]
    change u.reg 0 + u.reg 5 = _
    rw [vu,ru 5 (by decide) (by decide),BitVec.add_comm]
  · rw [rt 2 (by decide)]
    exact ru 2 (by decide) (by decide)
  · rw [rt 5 (by decide)]
    exact ru 5 (by decide) (by decide)

theorem symbol_addr_X (env : Kernel) (s : State) (base pc target : Nat) (hp : s.pc = base+pc) :
    ∃ t, Straight (X64.step env) 60 s (raw (address pc target)) t ∧ t.reg 11 = word (base+target) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 ∧ t.reg 2 = s.reg 2 := by
  let d := (target : Int)-pc-75+0x6f6f6f70
  obtain ⟨u,ku,vu,su,ru⟩ := kx_value env s d
  have up : u.pc = s.pc+68 := ku.1
  let v := (u.advance 8).put 11 (word (u.pc+7)-0x6f6f6f70)
  have kv : Straight (X64.step env) 2 u Packet.anchor.bytes v := ⟨rfl,fun _ => anchor_X env⟩
  have k := add_X env v 0x49 1 0xc3 11 0 (by intro; rfl)
  let ps := [arm 0x10000011] ++ ka 15 ((target:Int)-pc-84) ++ [arm 0x8b0f0231]
  obtain ⟨t,ht,rt,st⟩ := skip_arm_X env (added v 11 0) ps (by simp only [ps,List.forall_mem_append]; simp [ka,arm,Packet.family])
  refine ⟨t,?_,?_,st.trans su,
    (rt 5 (by decide)).trans (ru 5 (by decide) (by decide)),
    (rt 4 (by decide)).trans (ru 4 (by decide) (by decide)),
    (rt 2 (by decide)).trans (ru 2 (by decide) (by decide))⟩
  · have chain := ku.append (kv.append (k.append ht))
    simpa only [address,ps,raw,d,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc] using chain
  · rw [rt 11 (by decide)]
    change word (u.pc+7) - 0x6f6f6f70 + u.reg 0 = _
    rw [vu,up,hp]
    exact anchor_add_X base pc target
end Dual

namespace Dual

def Scalar.xInstr : Scalar → X64.Instr
  | .add => .bin 1 0 1 | .sub => .bin 0x29 0 1 | .mul => .mul
  | .band => .bin 0x21 0 1 | .bor => .bin 9 0 1 | .bxor => .bin 0x31 0 1
  | .shl => .shift 4 | .lshr => .shift 5 | .ashr => .shift 7
  | .neg => .unary 3 | .inv => .unary 2

theorem scalar_eval_X (env : Kernel) (s : State) (op : Scalar) :
    ∃ t, X64.eval env op.xInstr (s.advance 3) = some t ∧ t.pc = s.pc+3 ∧
      t.reg 0 = op.value (s.reg 0) (s.reg 1) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 := by
  cases op <;> simp [Scalar.xInstr,Scalar.value,X64.eval,State.advance,State.put,State.storage]
  all_goals split <;> simp_all

theorem scalar_shape_X (op : Scalar) :
    ∃ a b c d e f g, raw (alu op.name) = [a,b,c,0x90] ++ (Packet.arm d e f g).bytes ∧
      X64.Decodes [a,b,c] op.xInstr := by
  cases op <;> simp only [Scalar.name,alu,raw,List.flatMap_cons,List.flatMap_nil,
    x86,arm,byteAt,Packet.bytes] <;> simp
  all_goals exact ⟨_,_,_,⟨rfl,rfl,rfl⟩,by intro; rfl⟩

theorem integer_X (env : Kernel) (s : State) (op : Scalar) :
    ∃ t, Straight (X64.step env) 4 s (raw (alu op.name)) t ∧
      t.reg 0 = op.value (s.reg 0) (s.reg 1) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 := by
  obtain ⟨a,b,c,d,e,f,g,eq,hd⟩ := scalar_shape_X op
  obtain ⟨t,he,pc,hv,st⟩ := scalar_eval_X env s op
  have k : Straight (X64.step env) 2 s [a,b,c,0x90] (t.advance 1) :=
    ⟨by simp [State.advance,pc,Nat.add_assoc],fun _ h => x3_fall env hd h he pc⟩
  let u := leaScratch (t.advance 1) (join32 d e f g)
  have l : Straight (X64.step env) 2 (t.advance 1) (Packet.arm d e f g).bytes u :=
    ⟨rfl,fun _ h => lea_envelope env h⟩
  rw [eq]
  exact ⟨u,k.append l,hv,st⟩
end Dual

namespace Dual

def MemPair.xOp (op : MemPair) := X64.Instr.mem (!op.writing) false op.width op.data op.baseX

theorem mem_shape_X (op : MemPair) (hw : op.width ∈ [1,2,4,8]) :
    ∃ a b c d e f g, op.bytes = [a,b,c,0x90] ++ (Packet.arm d e f g).bytes ∧
      ((a = 0x90 ∧ X64.Decodes [b,c] op.xOp) ∨ X64.Decodes [a,b,c] op.xOp) := by
  cases op <;> simp only [MemPair.width,List.mem_cons,List.not_mem_nil,or_false] at hw
  all_goals try rcases hw with rfl|rfl|rfl|rfl
  · exact ⟨0x0f,0xb6,0x00,0x60,0x00,0x40,0x39,rfl,.inr (by intro; rfl)⟩
  · exact ⟨0x0f,0xb7,0x00,0x60,0x00,0x40,0x79,rfl,.inr (by intro; rfl)⟩
  · exact ⟨0x90,0x8b,0x00,0x60,0x00,0x40,0xb9,rfl,.inl ⟨rfl,by intro; rfl⟩⟩
  · exact ⟨0x48,0x8b,0x00,0x60,0x00,0x40,0xf9,rfl,.inr (by intro; rfl)⟩
  · exact ⟨0x90,0x88,0x10,0x62,0x00,0x00,0x39,rfl,.inl ⟨rfl,by intro; rfl⟩⟩
  · exact ⟨0x66,0x89,0x10,0x62,0x00,0x00,0x79,rfl,.inr (by intro; rfl)⟩
  · exact ⟨0x90,0x89,0x10,0x62,0x00,0x00,0xb9,rfl,.inl ⟨rfl,by intro; rfl⟩⟩
  · exact ⟨0x48,0x89,0x10,0x62,0x00,0x00,0xf9,rfl,.inr (by intro; rfl)⟩
  · exact ⟨0x49,0x8b,0x03,0x20,0x02,0x40,0xf9,rfl,.inr (by intro; rfl)⟩
  · exact ⟨0x49,0x89,0x13,0x22,0x02,0x00,0xf9,rfl,.inr (by intro; rfl)⟩
  · exact ⟨0x49,0x8b,0x13,0x22,0x02,0x40,0xf9,rfl,.inr (by intro; rfl)⟩

theorem access_X_argv (env : Kernel) (s : State) (op : MemPair) (v : W)
    (hw : op.width ∈ [1,2,4,8])
    (valid : s.storage.valid (s.reg op.baseX) op.width op.writing v)
    (src : op.writing = true → s.reg op.data = v) :
    ∃ n t, n > 0 ∧ Straight (X64.step env) n s op.bytes t ∧ memResult op s t (s.reg op.baseX) v 6 := by
  obtain ⟨a,b,c,d,e,f,g,eq,hd⟩ := mem_shape_X op hw
  obtain ⟨t,he,hp,st,reg,frame⟩ :=
    mem_effect (s.advance 3) (s.reg op.baseX) op.width op.writing v op.data valid src
  have hx : ∃ n, Straight (X64.step env) n s [a,b,c,0x90] (t.advance 1) := by
    rcases hd with ⟨rfl,h⟩|h
    · exact ⟨_,x2_fall env h he hp⟩
    · exact ⟨2,by simp [State.advance,hp,Nat.add_assoc],fun _ atPC => x3_fall env h atPC he hp⟩
  obtain ⟨n,k⟩ := hx
  let u := leaScratch (t.advance 1) (join32 d e f g)
  have l : Straight (X64.step env) 2 (t.advance 1) (Packet.arm d e f g).bytes u :=
    ⟨rfl,fun _ h => lea_envelope env h⟩
  rw [eq]
  refine ⟨n+2,u,by omega,k.append l,st,?_,?_⟩
  · have neq : op.data ≠ 10 := by cases op <;> simp [MemPair.data]
    simpa only [u,leaScratch,reg_put,beq_eq_false_iff_ne.mpr neq,Bool.false_eq_true,if_false,State.advance] using reg
  · intro j hj live
    have neq : j ≠ 10 := by omega
    simpa [u,leaScratch,neq,State.advance] using frame j hj

theorem access_X (env : Kernel) (s : State) (op : MemPair) (v : W)
    (hw : op.width ∈ [1,2,4,8])
    (valid : s.storage.valid (s.reg op.baseX) op.width op.writing v)
    (src : op.writing = true → s.reg op.data = v) :
    ∃ n t, n > 0 ∧ Straight (X64.step env) n s op.bytes t ∧ memResult op s t (s.reg op.baseX) v := by
  obtain ⟨n,t,pos,k,m,r,g⟩ := access_X_argv env s op v hw valid src
  exact ⟨n,t,pos,k,m,r,fun j hj live => g j hj (by omega)⟩
end Dual

namespace Dual

theorem keep_X (env : Kernel) (s : State) :
    ∃ u, Straight (X64.step env) 4 s (raw keep) u ∧ u.reg 2 = s.reg 0 ∧
      u.reg 5 = s.reg 5 ∧ u.storage = s.storage ∧ u.reg 4 = s.reg 4 := by
  have k := move_X env s 0x48 0x89 0xc2 0 2 (by intro; rfl)
  let u := (s.advance 4).put 2 (s.reg 0)
  have l : Straight (X64.step env) 2 u (arm 0xaa0003e2).bytes (leaScratch u 0xaa0003e2) :=
    ⟨rfl,fun _ h => lea_envelope env (a := 0xe2) (b := 3) (c := 0) (d := 0xaa) h⟩
  exact ⟨_,k.append l,rfl,rfl,rfl,rfl⟩

theorem slot_read_X (env : Kernel) (s : State) (d : Int) (v : W)
    (valid : s.storage.valid (s.reg 5 + word (residue d)) 8 false v) :
    ∃ n t, n > 0 ∧ Straight (X64.step env) n s (raw (readSlot d)) t ∧ t.reg 0 = v ∧
      t.reg 5 = s.reg 5 ∧ t.reg 2 = s.reg 2 ∧
      t.storage = s.storage.after (s.reg 5 + word (residue d)) 8 false v ∧
      t.reg 4 = s.reg 4 ∧ t.reg 6 = s.reg 6 := by
  obtain ⟨u,k,addr,r2,fp,storage,sp,keep⟩ := frame_addr_X env s d
  obtain ⟨n,t,_,l,st,read,regs⟩ := access_X_argv env u .slotRead v (by decide)
    (by change u.storage.valid (u.reg 11) 8 false v; rw [addr,storage]; exact valid) (by simp [MemPair.writing])
  refine ⟨_,t,by omega,k.append l,read rfl,(regs 5 (by decide) (by decide)).trans fp,
    (regs 2 (by decide) (by decide)).trans r2,?_,
    (regs 4 (by decide) (by decide)).trans sp,(regs 6 (by decide) (by decide)).trans keep⟩
  change t.storage = u.storage.after (u.reg 11) 8 false v at st
  rw [st,storage,addr]

theorem slot_write_X (env : Kernel) (s : State) (d : Int)
    (valid : s.storage.valid (s.reg 5 + word (residue d)) 8 true (s.reg 0)) :
    ∃ n t, n > 0 ∧ Straight (X64.step env) n s (raw (writeSlot d)) t ∧
      t.reg 5 = s.reg 5 ∧
      t.storage = s.storage.after (s.reg 5 + word (residue d)) 8 true (s.reg 0) ∧
      t.reg 4 = s.reg 4 := by
  obtain ⟨u,k,rc,fp,storage,saved⟩ := keep_X env s
  obtain ⟨v,j,addr,r2,fp',storage',sp,_⟩ := frame_addr_X env u d
  obtain ⟨n,t,_,l,st,_,regs⟩ := access_X env v .slotWrite (s.reg 0) (by decide)
    (by change v.storage.valid (v.reg 11) 8 true (s.reg 0); rw [addr,fp,storage',storage]; exact valid)
    (fun _ => r2.trans rc)
  refine ⟨_,t,by omega,(k.append j).append l,(regs 5 (by decide) (by decide)).trans (fp'.trans fp),?_,
    (regs 4 (by decide) (by decide)).trans (sp.trans saved)⟩
  change t.storage = v.storage.after (v.reg 11) 8 true (s.reg 0) at st
  rw [st,storage',storage,addr,fp]
end Dual

namespace Dual

def xSysArgs (s : State) (repair : Bool) :=
  [s.reg 7, s.reg 6, s.reg 2, if repair then s.reg 11 else (leaScratch s 0xd4000001).reg 10,
   s.reg 8, s.reg 9]

theorem kernel_prepare_X (env : Kernel) {rom : ROM} {s : State} (repair : Bool)
    (h : At rom s.pc (raw (sysTail repair))) :
    ∃ n t, Run (X64.step env rom) n s t ∧
      At rom t.pc [0x90,0x0f,0x05,0x90] ∧ t.reg 0 = s.reg 0 ∧
      [7,6,2,10,8,9].map t.reg = xSysArgs s repair ∧ t.mem = s.mem ∧ t.trace = s.trace ∧
      t.pc+4 = s.pc+(raw (sysTail repair)).length ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 := by
  let u := leaScratch s 0xd4000001
  let suffix := if repair then [0x4d,0x89,0xda,0x90] else ([] : Bytes)
  have eq : raw (sysTail repair) = (arm 0xd4000001).bytes ++ (suffix ++ [0x90,0x0f,0x05,0x90]) := by
    cases repair <;> rfl
  rw [eq] at h
  obtain ⟨h1,h2⟩ := h.split
  have k := lea_envelope env (a := 1) (b := 0) (c := 0) (d := 0xd4) h1
  cases repair with
  | false =>
    refine ⟨2,u,k,h2,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp [xSysArgs,u,leaScratch,State.put,State.advance]
  | true =>
    obtain ⟨h2,h3⟩ := h2.split
    let v := (u.advance 3).put 10 (s.reg 11)
    have j := x3_fall env (s := u) (t := v) decode_repair h2 rfl rfl
    refine ⟨4,v.advance 1,steps_append k j,h3,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp [xSysArgs,v,u,leaScratch,State.put,State.advance]

theorem kernel_X (env : Kernel) {rom : ROM} {s : State} (repair : Bool)
    (h : At rom s.pc (raw (sysTail repair))) {result : W} {mem : Memory}
    (response : env (s.reg 0) (xSysArgs s repair) s.mem = some (result,mem)) :
    ∃ n t, n > 0 ∧ Run (X64.step env rom) n s t ∧ t.reg 0 = result ∧ t.mem = mem ∧
      t.trace = s.trace ++ [Event.kernel (s.reg 0) (xSysArgs s repair) result] ∧
      t.pc = s.pc+(raw (sysTail repair)).length ∧
      t.storage = {s.storage with mem,trace := t.trace} ∧ t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 := by
  obtain ⟨n,t,run,ht,nr,args,ms,tr,hp,st,fp,sp⟩ := kernel_prepare_X env repair h
  let v := t.advance 3
  let a := [7,6,2,10,8,9].map v.reg
  let w := {(v.put 0 result) with mem,trace := v.trace ++ [Event.kernel (v.reg 0) a result]}
  let z := (w.put 1 (word v.pc)).put 11 0
  have resp : env (v.reg 0) a v.mem = some (result,mem) := by
    change env (t.reg 0) ([7,6,2,10,8,9].map t.reg) t.mem = _
    rw [nr,args,ms,response]
  have eval : X64.eval env .syscall v = some z := by
    have event : sysEvent env v 0 [7,6,2,10,8,9] = some w := by
      unfold a at resp
      simp only [sysEvent,resp]
      rfl
    simp only [X64.eval,event]
    rfl
  have k := x2_fall env (s := t) (t := z) decode_syscall eval rfl
  refine ⟨n+3,z.advance 1,by omega,steps_append run (k.2 rom ht),rfl,rfl,?_,hp,?_,fp,sp⟩
  case refine_2 =>
    rw [← st]
    rfl
  change t.trace ++ [Event.kernel (t.reg 0) ([7,6,2,10,8,9].map t.reg) result] = _
  rw [tr,nr,args]
end Dual

namespace Dual
def setCode (p : Predicate) := (0x90+p.xcc).toUInt8
def csetWord (p : Predicate) := 0x9a9f07e0+(p.acc ^^^ 1)*4096

theorem cmp_bytes_X (p : Predicate) :
    raw (cmp p.name) = [0x48,0x39,0xc8,0x90] ++ [0x0f,setCode p,0xc0,0x90] ++
      [0x0f,0xb6,0xc0,0x90] ++ raw [arm 0xeb01001f,arm (csetWord p)] ∧
    X64.Decodes [0x0f,setCode p,0xc0] (.set p.xcc) := by
  cases p <;> exact ⟨rfl,by intro; rfl⟩

theorem x3_straight (env : Kernel) (s : State) (a b c : UInt8) (op : X64.Instr) (t : State)
    (hd : X64.Decodes [a,b,c] op) (he : X64.eval env op (s.advance 3) = some t)
    (pc : t.pc = s.pc+3) : Straight (X64.step env) 2 s [a,b,c,0x90] (t.advance 1) :=
  ⟨by simp [State.advance,pc,Nat.add_assoc],fun _ h => x3_fall env hd h he pc⟩

theorem byte_low (s : State) (b : UInt8) :
    zext 8 ((X64.putByte s 0 b).reg 0) = word b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [X64.putByte,zext,word]

theorem compare_X (env : Kernel) (s : State) (op : Predicate) :
    ∃ t, Straight (X64.step env) 10 s (raw (cmp op.name)) t ∧
      IR.compare op.name 64 (s.reg 0) (s.reg 1) = some (t.reg 0) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 := by
  obtain ⟨eq,hd⟩ := cmp_bytes_X op
  let u := {s.advance 3 with flags := subFlags (s.reg 0) (s.reg 1)}
  have k := x3_straight env s 0x48 0x39 0xc8 .cmp u (by intro; rfl) rfl rfl
  let b : UInt8 := if X64.condition u.flags op.xcc then 1 else 0
  let v := X64.putByte (u.advance 4) 0 b
  have l := x3_straight env (u.advance 1) 0x0f (setCode op) 0xc0 (.set op.xcc) v hd rfl rfl
  let z := (v.advance 4).put 0 (zext 8 (v.reg 0))
  have j := x3_straight env (v.advance 1) 0x0f 0xb6 0xc0 (.ext 8 false) z (by intro; rfl) rfl rfl
  obtain ⟨t,h,regs,storage⟩ := skip_arm_X env (z.advance 1) [arm 0xeb01001f,arm (csetWord op)]
    (by simp [arm,Packet.family])
  rw [eq]
  refine ⟨t,((k.append l).append j).append h,?_,storage,regs 5 (by decide),regs 4 (by decide)⟩
  rw [regs 0 (by decide),compare_flags_X]
  change some (if X64.condition u.flags op.xcc then (1 : W) else 0) = some (zext 8 (v.reg 0))
  unfold v
  rw [byte_low]
  unfold b
  split <;> rfl
end Dual

namespace Dual

def divHigh (sign : Bool) (x : W) : W := if sign && x.msb then -1 else 0

theorem cqo_exact (x : W) : (divHigh true x ++ x).toInt = x.toInt := by
  have eq : (divHigh true x ++ x) = x.signExtend 128 := by
    rw [BitVec.signExtend_eq_append_of_le (by decide)]
    cases h : x.msb <;> simp [divHigh,h] <;> rfl
  rw [eq,BitVec.toInt_signExtend_of_le (by decide)]

def divState (s : State) (sign : Bool) :=
  ((s.put 0 (quotient sign (s.reg 0) (s.reg 1))).put 2 (remainder sign (s.reg 0) (s.reg 1)))

theorem divide_eval_X (s : State) (sign : Bool)
    (valid : divValid sign (s.reg 0) (s.reg 1))
    (hi : s.reg 2 = divHigh sign (s.reg 0)) :
    X64.divide s sign = some (divState s sign) := by
  let x := s.reg 0
  let y := s.reg 1
  have nz : s.reg 1 ≠ 0#64 := valid.1
  cases sign with
  | false =>
    have bound : x.toNat/y.toNat < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
    have high : s.reg 2 = 0#64 := hi
    have low : (s.reg 2 ++ s.reg 0).toNat = x.toNat := by rw [high,BitVec.toNat_append]; simp [x]
    have eq : word (x.toNat/y.toNat) = x/y := by rw [← BitVec.toNat_udiv,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    have er : word (x.toNat%y.toNat) = x%y := by rw [← BitVec.toNat_umod,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    dsimp only [x,y] at bound low eq er
    simp [X64.divide,guard,nz,low,bound,eq,er,divState,quotient,remainder]
  | true =>
    have low : (s.reg 2 ++ s.reg 0).toInt = x.toInt := by rw [hi,cqo_exact]
    have eq := BitVec.toInt_sdiv_of_ne_or_ne x y (valid.2 rfl)
    have bounds : -2^63 ≤ x.toInt.tdiv y.toInt ∧ x.toInt.tdiv y.toInt < 2^63 :=
      eq ▸ And.intro (BitVec.le_toInt (x.sdiv y)) (BitVec.toInt_lt (x := x.sdiv y))
    have q : BitVec.ofInt 64 (x.toInt.tdiv y.toInt) = x.sdiv y := by rw [← eq,BitVec.ofInt_toInt]
    have r : BitVec.ofInt 64 (x.toInt.tmod y.toInt) = x.srem y := by
      rw [← BitVec.toInt_srem,BitVec.ofInt_toInt]
    dsimp only [x,y] at bounds low q r
    simp [X64.divide,guard,nz,low,bounds.1,bounds.2,q,r,divState,quotient,remainder]
    split
    · rfl
    · omega
end Dual

namespace Dual

def highState (s : State) (sign : Bool) :=
  {((s.advance 4).put 2 (divHigh sign (s.reg 0))) with flags := if sign then s.flags else resultFlags 0}

def divPrefix (sign : Bool) := if sign then [0x90,0x48,0x99,0x90] else ([0x90,0x31,0xd2,0x90] : Bytes)

theorem div_start_X (env : Kernel) (s : State) (sign : Bool) :
    Straight (X64.step env) 3 s (divPrefix sign) (highState s sign) := by
  cases sign with
  | false =>
    let u := {((s.advance 3).put 2 0) with flags := resultFlags 0}
    have eval : X64.eval env (.bin 0x31 2 2) (s.advance 3) = some u := by simp [X64.eval,u]
    exact x2_fall env (a := 0x31) (b := 0xd2) (by intro; rfl) eval rfl
  | true =>
    let u := (s.advance 3).put 2 (if (s.reg 0).msb then -1 else 0)
    exact x2_fall env (a := 0x48) (b := 0x99) (op := .cqo) (t := u) (by intro; rfl) rfl rfl

def divArm (sign rem : Bool) : Code :=
  [arm ((if sign then 0x9ac10c00 else 0x9ac10800) + if rem then 2 else 0)] ++
  (if rem then [arm 0x9b018040] else [])

theorem division_X (env : Kernel) (s : State) (sign rem : Bool)
    (valid : divValid sign (s.reg 0) (s.reg 1)) :
    ∃ n t, n > 0 ∧ Straight (X64.step env) n s (raw (alu (divName sign rem))) t ∧
      IR.intOp (divName sign rem) 64 (s.reg 0) (s.reg 1) = some (t.reg 0) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 := by
  let u := highState s sign
  let c : UInt8 := if sign then 0xf9 else 0xf1
  have hd : X64.Decodes [0x48,0xf7,c] (.divide sign) := by unfold c; cases sign <;> intro <;> rfl
  have h := div_start_X env s sign
  have k := x3_straight env u 0x48 0xf7 c (.divide sign) (divState (u.advance 3) sign) hd
    (divide_eval_X (u.advance 3) sign valid rfl) rfl
  let v := (divState (u.advance 3) sign).advance 1
  have eq : raw (alu (divName sign rem)) = divPrefix sign ++ [0x48,0xf7,c,0x90] ++
      (if rem then [0x48,0x89,0xd0,0x90] else []) ++ raw (divArm sign rem) := by
    cases sign <;> cases rem <;> rfl
  have ps : ∀ p ∈ divArm sign rem, p.family = "A" := by
    cases rem <;> simp [divArm,arm,Packet.family]
  rw [eq,ir_div sign rem _ _ valid]
  cases rem with
  | false =>
    obtain ⟨t,g,reg,st⟩ := skip_arm_X env v _ ps
    rw [if_neg (by decide : ¬false = true),List.append_nil]
    refine ⟨_,t,by omega,(h.append k).append g,?_,st,reg 5 (by decide),reg 4 (by decide)⟩
    rw [reg 0 (by decide)]; rfl
  | true =>
    let w := (v.advance 4).put 0 (v.reg 2)
    have l := move_X env v 0x48 0x89 0xd0 2 0 (by intro; rfl)
    obtain ⟨t,g,reg,st⟩ := skip_arm_X env w _ ps
    refine ⟨_,t,by omega,((h.append k).append l).append g,?_,st,reg 5 (by decide),reg 4 (by decide)⟩
    rw [reg 0 (by decide)]; rfl
end Dual

namespace Dual

theorem norm_tail_X (env : Kernel) (s : State) (n : Nat) :
    Straight (X64.step env) 2 s (arm n).bytes
      (leaScratch s (join32 n.toUInt8 (byteAt n 1) (byteAt n 2) (byteAt n 3))) :=
  ⟨rfl,fun _ h => lea_envelope env h⟩

theorem extend_unsigned8_X (env : Kernel) (s : State) :
    ∃ n t, Straight (X64.step env) n s (raw (norm 1 false)) t ∧
      t.reg 0 = extendValue 1 false (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 ∧ t.reg 2 = s.reg 2 := by
    rw [show extendValue 1 false (s.reg 0) = zext 8 (s.reg 0) from rfl]
    let u := (s.advance 3).put 0 (zext 8 (s.reg 0))
    have k := x3_straight env s 15 182 192 (.ext 8 false) u (by intro; rfl) rfl rfl
    have g := norm_tail_X env (u.advance 1) 0x53001c00
    exact ⟨_,_,k.append g,rfl,rfl,rfl,rfl,rfl⟩

theorem extend_unsigned16_X (env : Kernel) (s : State) :
    ∃ n t, Straight (X64.step env) n s (raw (norm 2 false)) t ∧
      t.reg 0 = extendValue 2 false (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 ∧ t.reg 2 = s.reg 2 := by
    rw [show extendValue 2 false (s.reg 0) = zext 16 (s.reg 0) from rfl]
    let u := (s.advance 3).put 0 (zext 16 (s.reg 0))
    have k := x3_straight env s 15 183 192 (.ext 16 false) u (by intro; rfl) rfl rfl
    have g := norm_tail_X env (u.advance 1) 0x53003c00
    exact ⟨_,_,k.append g,rfl,rfl,rfl,rfl,rfl⟩

theorem extend_unsigned32_X (env : Kernel) (s : State) :
    ∃ n t, Straight (X64.step env) n s (raw (norm 4 false)) t ∧
      t.reg 0 = extendValue 4 false (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 ∧ t.reg 2 = s.reg 2 := by
    rw [show extendValue 4 false (s.reg 0) = zext 32 (s.reg 0) from rfl]
    let u := (s.advance 3).put 0 (zext 32 (s.reg 0))
    have k := x2_fall env (s := s) (t := u) (a := 137) (b := 192)
      (op := .mov 0 0 true) (by intro; rfl) rfl rfl
    have g := norm_tail_X env (u.advance 1) 0x2a0003e0
    exact ⟨_,_,k.append g,rfl,rfl,rfl,rfl,rfl⟩

theorem extend_signed8_X (env : Kernel) (s : State) :
    ∃ n t, Straight (X64.step env) n s (raw (norm 1 true)) t ∧
      t.reg 0 = extendValue 1 true (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 ∧ t.reg 2 = s.reg 2 := by
    let u := (s.advance 3).put 0 (zext 32 (sext 8 (s.reg 0)))
    have k := x3_straight env s 15 190 192 (.ext 8 true) u (by intro; rfl) rfl rfl
    let v := (u.advance 4).put 0 (sext 32 (u.reg 0))
    have l := x2_fall env (s := u.advance 1) (t := v) (a := 0x48) (b := 0x98)
      (op := .ext 32 true) (by intro; rfl) rfl rfl
    have g := norm_tail_X env (v.advance 1) 0x93401c00
    exact ⟨_,_,(k.append l).append g,sext_twice 8 (by decide) _,rfl,rfl,rfl,rfl⟩

theorem extend_signed16_X (env : Kernel) (s : State) :
    ∃ n t, Straight (X64.step env) n s (raw (norm 2 true)) t ∧
      t.reg 0 = extendValue 2 true (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 ∧ t.reg 2 = s.reg 2 := by
    let u := (s.advance 3).put 0 (zext 32 (sext 16 (s.reg 0)))
    have k := x3_straight env s 15 191 192 (.ext 16 true) u (by intro; rfl) rfl rfl
    let v := (u.advance 4).put 0 (sext 32 (u.reg 0))
    have l := x2_fall env (s := u.advance 1) (t := v) (a := 0x48) (b := 0x98)
      (op := .ext 32 true) (by intro; rfl) rfl rfl
    have g := norm_tail_X env (v.advance 1) 0x93403c00
    exact ⟨_,_,(k.append l).append g,sext_twice 16 (by decide) _,rfl,rfl,rfl,rfl⟩

theorem extend_signed32_X (env : Kernel) (s : State) :
    ∃ n t, Straight (X64.step env) n s (raw (norm 4 true)) t ∧
      t.reg 0 = extendValue 4 true (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 ∧ t.reg 2 = s.reg 2 := by
    let u := (s.advance 3).put 0 (sext 32 (s.reg 0))
    have k := x2_fall env (s := s) (t := u) (a := 72) (b := 152)
      (op := .ext 32 true) (by intro; rfl) rfl rfl
    have g := norm_tail_X env (u.advance 1) 0x93407c00
    exact ⟨_,_,k.append g,rfl,rfl,rfl,rfl,rfl⟩

theorem extension_X (env : Kernel) (s : State) (w : Nat) (sign : Bool)
    (hw : w ∈ [1,2,4,8]) :
    ∃ n t, Straight (X64.step env) n s (raw (norm w sign)) t ∧
      t.reg 0 = extendValue w sign (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 5 = s.reg 5 ∧ t.reg 4 = s.reg 4 ∧ t.reg 2 = s.reg 2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  cases sign <;> rcases hw with rfl|rfl|rfl|rfl
  · exact extend_unsigned8_X env s
  · exact extend_unsigned16_X env s
  · exact extend_unsigned32_X env s
  · exact ⟨0,s,Straight.empty _ _,by simp [extendValue,zext],rfl,rfl,rfl,rfl⟩
  · exact extend_signed8_X env s
  · exact extend_signed16_X env s
  · exact extend_signed32_X env s
  · exact ⟨0,s,Straight.empty _ _,by simp [extendValue,sext],rfl,rfl,rfl,rfl⟩
end Dual
