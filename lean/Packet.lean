-- SPDX-License-Identifier: Apache-2.0
import MachineX64
import MachineA64
import Encoding

namespace Dual

def incidental : Packet → List Nat
  | .x3 a _ _ => [a.toNat % 32]
  | .x1 _ | .x2 .. | .arm .. | .call => [16]
  | .anchor => [12,16]
  | .f2 .. => [16,15]

def accepts (live : List Nat) (p : Packet) :=
  (incidental p).all fun r => (r == 1 || r == 6 || (r ≥ 8 && r ≤ 16)) && !live.contains r

theorem scratch_dead {live : List Nat} {p : Packet} (h : accepts live p = true) :
    ∀ r ∈ incidental p, r ∉ live := by
  intro r hr
  have hh := List.all_eq_true.mp h r hr
  simp at hh
  exact hh.2

theorem adrp_90 (a b c : UInt8) :
    A64.decodeWord a b c 0x90 = some (.adrp (a.toNat%32) (A64.pageImm (join32 a b c 0x90))) ∧
    join32 a b c 0x90 / 2^24 = 0x90 := by
  refine ⟨rfl,?_⟩
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  simp [join32]
  omega

theorem adrp_frame (s : State) (d : Nat) (imm : W) :
    let t := A64.adrp s d imm
    t.pc = s.pc+4 ∧ t.flags = s.flags ∧ t.mem = s.mem ∧ t.vec = s.vec ∧
    t.trace = s.trace ∧ t.control = s.control ∧ t.status = s.status ∧
    ∀ j ≠ d, t.reg j = s.reg j := by
  simp only [A64.adrp,A64.setRd]
  split <;> simp [State.advance,State.put] <;> intros <;> simp_all

theorem movk16_frame (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    (h : At rom s.pc [0x90,0x90,0x90,0xf2]) :
    A64.step env rom s = some ((s.advance 4).put 16
      (word ((s.reg 16).toNat / 65536 * 65536 + 0x8484))) := by
  rw [A64.eval_opcode_A env ha h (op := .wide true 16 0x8484 0) (by rfl)]
  simp [A64.eval,A64.setRd,A64.movWide,Nat.mod_one]

theorem xnop (env : Kernel) {rom : ROM} {s : State} (h : At rom s.pc [0x90]) :
    X64.step env rom s = some (s.advance 1) := by
  rw [X64.eval_opcode_X env h (i := .nop) (by intro; rfl)]
  rfl

def leaScratch (s : State) (w : Nat) :=
  (s.advance 8).put 10 (zext 32 (s.reg 0 + sext 32 (word w)))

theorem lea_envelope (env : Kernel) {rom : ROM} {s : State} {a b c d : UInt8}
    (h : At rom s.pc (Packet.arm a b c d).bytes) :
    Run (X64.step env rom) 2 s (leaScratch s (join32 a b c d)) := by
  obtain ⟨h1,h2⟩ := At.split (bs := [0x90]) (cs := [0x44,0x8d,0x90,a,b,c,d]) h
  refine .next (xnop env h1) (.next (t := leaScratch s (join32 a b c d)) ?_ (.refl _))
  rw [X64.eval_opcode_X env (s := s.advance 1) h2 (i := .lea false (join32 a b c d)) (by intro; rfl)]
  rfl

theorem a_view_X (env : Kernel) {rom : ROM} {s : State} {a b c d : UInt8}
    (h : At rom s.pc (Packet.arm a b c d).bytes) :
    ∃ t, Run (X64.step env rom) 2 s t ∧ t.pc = s.pc+8 ∧ t.flags = s.flags ∧
      t.mem = s.mem ∧ t.trace = s.trace ∧ t.vec = s.vec ∧
      ∀ j ≠ 10, t.reg j = s.reg j := by
  refine ⟨_,lea_envelope env h,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j hj
  simp [leaScratch,hj,State.advance]

def page (s : State) (a b c : UInt8) :=
  A64.adrp s (a.toNat%32) (A64.pageImm (join32 a b c 0x90))

theorem page_step (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    {a b c : UInt8} (h : At rom s.pc [a,b,c,0x90]) :
    A64.step env rom s = some (page s a b c) := by
  rw [A64.eval_opcode_A env ha h (adrp_90 a b c).1]
  rfl

theorem page_pc (s : State) (a b c : UInt8) : (page s a b c).pc = s.pc+4 :=
  (adrp_frame s _ _).1

theorem a_view_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    {a b c d : UInt8} (h : At rom s.pc (Packet.arm a b c d).bytes)
    {op : A64.Instr} (hd : A64.decodeWord a b c d = some op) :
    let t := page s 0x90 0x44 0x8d
    A64.step env rom s = some t ∧ A64.step env rom t = A64.eval env op t := by
  obtain ⟨h1,h2⟩ := At.split (bs := [0x90,0x44,0x8d,0x90]) (cs := [a,b,c,d]) h
  refine ⟨page_step env ha h1,A64.eval_opcode_A env ?_ ?_ hd⟩
  · rw [page_pc]; omega
  · rw [page_pc]; exact h2

def movkScratch (s : State) :=
  (s.advance 4).put 16 (word ((s.reg 16).toNat / 65536 * 65536 + 0x8484))

theorem f2_view_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    {op mr : UInt8} (h : At rom s.pc (Packet.f2 op mr).bytes) :
    Run (A64.step env rom) 2 s (page (movkScratch s) 0x0f op mr) := by
  obtain ⟨h1,h2⟩ := At.split (bs := [0x90,0x90,0x90,0xf2]) (cs := [0x0f,op,mr,0x90]) h
  refine .next (movk16_frame env ha h1) (.next (page_step env ?_ h2) (.refl _))
  change (s.pc+4)%4 = 0
  omega

theorem x_view_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    (p : Packet) (hx : p.family = "X") (h : At rom s.pc p.bytes) :
    ∃ n t, n > 0 ∧ Run (A64.step env rom) n s t ∧ t.pc = s.pc+p.size ∧
      t.flags = s.flags ∧ t.mem = s.mem ∧ t.trace = s.trace ∧ t.vec = s.vec ∧
      ∀ j ∉ incidental p, t.reg j = s.reg j := by
  cases p with
  | x1 op =>
    refine ⟨1,_,by decide,.next (page_step env ha (a := 0x90) (b := 0x90) (c := op) h) (.refl _),
      rfl,rfl,rfl,rfl,rfl,?_⟩
    simp [incidental,page,A64.adrp,A64.setRd,State.advance,State.put]
    intro j hj; simp [hj]
  | x2 op arg =>
    refine ⟨1,_,by decide,.next (page_step env ha (a := 0x90) (b := op) (c := arg) h) (.refl _),
      rfl,rfl,rfl,rfl,rfl,?_⟩
    simp [incidental,page,A64.adrp,A64.setRd,State.advance,State.put]
    intro j hj; simp [hj]
  | x3 a b c =>
    have fr := adrp_frame s (a.toNat%32) (A64.pageImm (join32 a b c 0x90))
    obtain ⟨pc,flags,mem,vec,tr,_,_,r⟩ := fr
    refine ⟨1,_,by decide,.next (page_step env ha (a := a) (b := b) (c := c) h) (.refl _),
      pc,flags,mem,tr,vec,?_⟩
    simpa [incidental,page] using r
  | f2 op mr =>
    refine ⟨2,_,by decide,f2_view_A env ha h,rfl,rfl,rfl,rfl,rfl,?_⟩
    simp [incidental,page,A64.adrp,A64.setRd,State.advance,State.put,movkScratch]
    intro j hj hk; simp [hj,hk]
  | arm | anchor | call => simp [Packet.family] at hx

theorem anchor_X (env : Kernel) {rom : ROM} {s : State} (h : At rom s.pc Packet.anchor.bytes) :
    Run (X64.step env rom) 2 s ((s.advance 8).put 11 (word (s.pc+7)-0x6f6f6f70)) := by
  obtain ⟨h1,h2⟩ := At.split (bs := [0x4c,0x8d,0x1d,0x90,0x90,0x90,0x90]) (cs := [0x90]) h
  let t := (s.advance 7).put 11 (word (s.pc+7)-0x6f6f6f70)
  refine .next (t := t) ?_ (.next (xnop env (s := t) h2) (.refl _))
  rw [X64.eval_opcode_X env h1 (i := .lea true 0x90909090) (by intro; rfl)]
  change some ((s.advance 7).put 11 (word (s.pc+7)+sext 32 (word 0x90909090))) = _
  rw [show sext 32 (word 0x90909090) = -0x6f6f6f70 by decide,BitVec.add_neg_eq_sub]

theorem anchor_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    (h : At rom s.pc Packet.anchor.bytes) :
    Run (A64.step env rom) 2 s (page (page s 0x4c 0x8d 0x1d) 0x90 0x90 0x90) := by
  obtain ⟨h1,h2⟩ := At.split (bs := [0x4c,0x8d,0x1d,0x90]) (cs := [0x90,0x90,0x90,0x90]) h
  refine .next (page_step env ha h1) (.next (page_step env ?_ h2) (.refl _))
  rw [page_pc]; omega

theorem call_tail_X (env : Kernel) {rom : ROM} {s : State} (h : At rom s.pc Packet.call.bytes)
    {target : Nat} {t u : State} (ld : (s.advance 4).load (s.reg 5-112) 8 = some (target,t))
    (st : X64.push t (word (s.pc+4)) = some u) :
    Run (X64.step env rom) 2 s (u.branch (word target)) := by
  obtain ⟨h1,h2⟩ := At.split (bs := [0x90]) (cs := [0xff,0x55,0x90]) h
  refine .next (xnop env h1) (.next (t := u.branch (word target)) ?_ (.refl _))
  rw [X64.eval_opcode_X env (s := s.advance 1) h2 (i := .callBP 0x90) (by intro; rfl)]
  change X64.eval env (.callBP 0x90) (s.advance 4) = _
  rw [← BitVec.add_neg_eq_sub] at ld
  have e : sext 8 (word (0x90 : UInt8).toNat) = -112 := by decide
  simp only [X64.eval,e,show (s.advance 4).reg = s.reg by rfl,ld,
    show (s.advance 4).pc = s.pc+4 by rfl,st]
  simp [st]

theorem call_tail_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    (h : At rom s.pc Packet.call.bytes) :
    A64.step env rom s = some (page s 0x90 0xff 0x55) := page_step env ha h

end Dual

namespace Dual

def xPadding : Packet → Nat
  | .x1 _ => 2 | .x2 .. => 1 | .f2 .. => 3 | _ => 0

def payload : Packet → StreamBytes
  | .x1 op => [op] | .x2 a b => [a,b] | .x3 a b c => [a,b,c]
  | .f2 op mr => [0xf2,0x0f,op,mr] | _ => []

theorem x_shape (p : Packet) (h : p.family = "X") :
    p.bytes = List.replicate (xPadding p) 0x90 ++ (payload p ++ [0x90]) := by
  cases p <;> first | rfl | simp [Packet.family] at h

theorem nops (env : Kernel) {rom : ROM} (s : State) (n : Nat)
    (h : At rom s.pc (List.replicate n 0x90)) :
    Run (X64.step env rom) n s (s.advance n) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    rw [List.replicate_succ] at h
    obtain ⟨h1,h2⟩ := At.split (bs := [0x90]) (cs := List.replicate n 0x90) h
    have e : (s.advance 1).advance n = s.advance (n+1) := by
      simp [State.advance,Nat.add_assoc,Nat.add_comm 1]
    rw [← e]
    exact .next (xnop env h1) (ih _ h2)

-- Taken transfers and traps leave the trailing NOP unexecuted.
theorem x_view_X (env : Kernel) {rom : ROM} {s : State} {p : Packet} {op : X64.Instr}
    (hx : p.family = "X") (h : At rom s.pc p.bytes) (hd : X64.Decodes (payload p) op) :
    let t := s.advance (xPadding p)
    Run (X64.step env rom) (xPadding p) s t ∧
    X64.step env rom t = X64.eval env op (t.advance (payload p).length) ∧
    At rom (t.pc + (payload p).length) [0x90] := by
  rw [x_shape p hx] at h
  obtain ⟨h1,h2⟩ := h.split
  rw [List.length_replicate] at h2
  obtain ⟨h3,h4⟩ := h2.split
  exact ⟨nops env s _ h1,X64.eval_opcode_X env (s := s.advance (xPadding p)) h3 hd,h4⟩

inductive PacketSteps (step : Stepper) (rom : ROM) : Code → Nat → State → State → Prop where
  | nil (s) : PacketSteps step rom [] 0 s s
  | cons {p : Packet} {ps : Code} {s t u : State} {n m : Nat} :
      At rom s.pc p.bytes → Run step n s t → t.pc = s.pc+p.size →
      PacketSteps step rom ps m t u → PacketSteps step rom (p::ps) (n+m) s u

theorem packet_chain {step : Stepper} {rom : ROM} {ps : Code} {s t : State} {n : Nat}
    (h : PacketSteps step rom ps n s t) :
    Run step n s t ∧ t.pc = s.pc + (ps.map Packet.size).sum := by
  induction h with
  | nil => exact ⟨.refl _,rfl⟩
  | cons _ h pc _ ih =>
    refine ⟨steps_append h ih.1,?_⟩
    simp [ih.2,pc,Nat.add_assoc]
end Dual

namespace Dual

def Packet.validEncoding (p : Packet) : Bool :=
  accepts [] p &&
    match p with
    | .arm a b c d => (A64.decodeWord a b c d).isSome
    | .call | .anchor => true
    | _ => (X64.decode (payload p)).any (fun op => op.2 == (payload p).length)

theorem x_payload_valid {p : Packet} (valid : p.validEncoding = true) (family : p.family = "X") :
    ∃ op, X64.decode (payload p) = some (op,(payload p).length) := by
  have h : (X64.decode (payload p)).any (fun op => op.2 == (payload p).length) = true := by
    cases p <;> simp [Packet.family] at family
    all_goals exact (Bool.and_eq_true_iff.mp valid).2
  cases he : X64.decode (payload p) with
  | none => simp [he] at h
  | some pair =>
    simp [he] at h
    exact ⟨pair.1,by rw [← h]⟩

theorem f2_decode_X (load : Bool) (r : Nat) (hr : r < 8) :
    X64.Decodes (payload (.f2 (if load then 0x10 else 0x11) (r*8).toUInt8))
      (.mem load true 8 r 0) := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;> cases load <;> intro <;> rfl

theorem f2_view_X (env : Kernel) {rom : ROM} {s t : State} (load : Bool) (r : Nat) (hr : r < 8)
    (bytes : At rom s.pc (Packet.f2 (if load then 0x10 else 0x11) (r*8).toUInt8).bytes)
    (access : (s.advance 7).memOp load true r (s.reg 0) 8 = some t) (pc : t.pc = s.pc+7) :
    Run (X64.step env rom) 5 s (t.advance 1) := by
  have k := x_view_X env (p := .f2 (if load then 0x10 else 0x11) (r*8).toUInt8)
    rfl bytes (f2_decode_X load r hr)
  refine steps_append k.1 (.next (t := t) (k.2.1.trans access) (.next (xnop env ?_) (.refl _)))
  rw [pc]; exact k.2.2
end Dual
