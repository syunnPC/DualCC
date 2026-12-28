-- SPDX-License-Identifier: Apache-2.0
import Replay

namespace Dual

abbrev LiveSet := List Nat

def uses (live kill gen : LiveSet) :=
  gen ++ live.filter (fun j => !kill.contains j && !gen.contains j)

def armIn (i : A64.Instr) (call : LiveSet) (live : LiveSet) : LiveSet :=
  match i with
  | .adrp d _ | .adr d _ => uses live [d] []
  | .wide keep d _ _ => uses live [d] (if keep then [d] else [])
  | .mov d n => uses live [d] [n]
  | .alu _ d n r => uses live [d] [n,r]
  | .neg | .inv | .ext .. => uses live [0] [0]
  | .msub => uses live [0] [0,1,2]
  | .div _ d => uses live [d] [0,1]
  | .cmp => uses live [] [0,1]
  | .cset _ => uses live [0] []
  | .mem load vec _ d n =>
    if vec then uses live [] [n] else if load then uses live [d] [n] else uses live [] [d,n]
  | .stp => uses live [31] [29,30,31]
  | .ldp => uses live [29,30,31] [31]
  | .probe => uses live [] [31]
  | .cbz _ => uses live [] [0]
  | .br r => [r,29,31] ++ call
  | .ret => [0,1,29,30,31]
  | .env load _ => if load then uses live [0] [] else uses live [] [0]
  | .svc => uses live [0] [0,1,2,3,4,5,8]
  | .brk => [29,31]

def xIn (i : X64.Instr) (arg4 : Bool) (live : LiveSet) : LiveSet :=
  match i with
  | .nop | .jz _ => live
  | .pushBP => uses live [4] [4,5]
  | .popBP => uses live [4,5] [4]
  | .ret => [0,2,4,5]
  | .callBP _ => [0,1,2,4,5,6,7,8,9]
  | .lea rip _ => if rip then uses live [11] [] else uses live [10] [0]
  | .jump => [4,5,11]
  | .mov d r _ => uses live [d] [r]
  | .mov8 d _ => uses live [d] [d]
  | .ext .. | .unary _ | .set _ => uses live [0] [0]
  | .mem load vec _ d n =>
    if vec then uses live [] [n] else if load then uses live [d] [n] else uses live [] [d,n]
  | .mxcsr _ | .test => uses live [] [0]
  | .bin op d r => uses live [d] (if op == 0x31 && d == r then [] else [d,r])
  | .shift _ => uses live [0] [0,1]
  | .cqo => uses live [2] [0]
  | .mul => uses live [0,2] [0,1]
  | .divide _ => uses live [0,2] [0,1,2]
  | .cmp => uses live [] [0,1]
  | .syscall => uses live [0,1,11] ([0,2,6,7,8,9] ++ if arg4 then [10] else [])
  | .ud2 => [4,5]

structure LiveRegs where
  x : LiveSet
  a : LiveSet

-- Liveness at the payload boundary. An A packet has a leading ADRP on
-- AArch64 and is an incidental LEA on AMD64. Taken transfers reset live-out
-- to the registers consumed by the destination convention.
def liveBefore (arg4 : Bool) (call : LiveSet) (p : Packet) (out : LiveRegs) : LiveRegs :=
  match p with
  | .arm a b c d => ⟨out.x, (A64.decodeWord a b c d).elim out.a (fun i => armIn i call out.a)⟩
  | .call => ⟨xIn (.callBP 0x90) arg4 out.x,out.a⟩
  | .anchor => ⟨xIn (.lea true 0x90909090) arg4 out.x,out.a⟩
  | .x1 .. | .x2 .. | .x3 .. | .f2 .. =>
    ⟨(X64.decode (payload p)).elim out.x (fun i => xIn i.1 arg4 out.x),out.a⟩

def liveTail (arg4 : Bool) (call : LiveSet) (ps : Code) :=
  ps.foldr (liveBefore arg4 call) (LiveRegs.mk [4,5] [29,31])

def safePacket (p : Packet) (live : LiveRegs) :=
  accepts live.a p && (p.family != "A" || !live.x.contains 10)

def scanLive (arg4 : Bool) (call : LiveSet) (ps : Code) :=
  ps.foldr (fun p acc =>
    let live := liveBefore arg4 call p acc.1
    (live,safePacket p live && acc.2)) (LiveRegs.mk [4,5] [29,31],true)

def hasRepair (s : Site) :=
  s.group.plans.any fun rows => rows.1.contains (row ⟨"gp",11,0⟩ ⟨"gp",10,0⟩)

-- X8 carries an indirect result buffer only for signatures with a hidden
-- output. In all other calls the general-purpose argument bank ends at X7.
def callInputs (s : Site) : LiveSet :=
  if !s.code.any (· == Packet.call) then [] else
  let hidden := s.group.plans.any fun rows => rows.2.any fun r =>
    r.endsWith ("," ++ quoted "gp" ++ ",8," ++ hex64 0 ++ ",8," ++ quoted "none" ++ "]")
  [0,1,2,3,4,5,6,7,30] ++ (if hidden then [8] else [])
def liveCheck (o : Output) :=
  o.sites.all fun s => (scanLive (hasRepair s) (callInputs s) s.code).2

theorem scanLive_regs (arg4 : Bool) (call : LiveSet) (ps : Code) :
    (scanLive arg4 call ps).1 = liveTail arg4 call ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change liveBefore _ _ p (scanLive _ _ ps).1 = liveBefore _ _ p (liveTail _ _ ps)
    rw [ih]

theorem live_packet {arg4 call p} {before after : Code}
    (ok : (scanLive arg4 call (before ++ p::after)).2 = true) :
    safePacket p (liveTail arg4 call (p::after)) = true := by
  induction before with
  | nil =>
    have h := (Bool.and_eq_true_iff.mp ok).1
    change safePacket p (liveBefore _ _ p (scanLive arg4 call after).1) = true at h
    rw [scanLive_regs] at h
    exact h
  | cons _ _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

theorem scratch_dead_at {o : Output} (check : liveCheck o = true)
    {s : Site} (member : s ∈ o.sites) {p : Packet} {before after : Code}
    (atPacket : s.code = before ++ p::after) :
    let live := liveTail (hasRepair s) (callInputs s) (p::after)
    (∀ j ∈ incidental p, j ∉ live.a) ∧ (p.family = "A" → 10 ∉ live.x) := by
  have ok := Array.all_eq_true_iff_forall_mem.mp check s member
  rw [atPacket] at ok
  have safe := Bool.and_eq_true_iff.mp (live_packet ok)
  refine ⟨scratch_dead safe.1,?_⟩
  intro arm
  simpa [arm] using safe.2

end Dual
