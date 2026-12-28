-- SPDX-License-Identifier: Apache-2.0
import Linkage
import ControlFlow

namespace Dual

structure CallSpace (a : ISA) (s : State) : Prop where
  write : QuietWrite s (targetCell a s)
  read : ∀ j < 8, s.readable ((targetCell a s).toNat+j) = true
  ret : a = .amd64 → QuietWrite s (s.reg 4-8)

def callStorage (a : ISA) (s : State) (target link : W) :=
  let st := s.storage.poke (targetCell a s) target
  match a with
  | .amd64 => st.poke (s.reg 4-8) link
  | .arm64 => st

structure Called (a : ISA) (s t : State) (target link : W) : Prop where
  pc : t.pc = target.toNat
  fp : t.reg a.fp = s.reg a.fp
  sp : t.reg a.sp = if a == .amd64 then s.reg 4-8 else s.reg 31
  lr : a = .arm64 → t.reg 30 = link
  mem : t.storage = callStorage a s target link

theorem Chain.cell_eq {a env s ps t} (k : Chain a env s ps t) : targetCell a t = targetCell a s := by
  have h := k.fp
  cases a <;> exact congrArg (fun x => x - _) h

theorem call_transfer (a : ISA) (env : Kernel) {s : State} {rom : ROM} (ha : s.pc%4 = 0)
    (space : CallSpace a s) (precode : Code) (target : W)
    (setup : ∃ t, Chain a env s precode t ∧ t.reg a.tmp = target ∧ t.storage = s.storage)
    (code : At rom s.pc (raw (precode ++ stageCall ++ invoke))) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧
      Called a s t target (word (s.pc+(raw (precode ++ stageCall ++ invoke)).length)) := by
  obtain ⟨u,k,val,mem⟩ := setup
  have ok : QuietWrite u (targetCell a u) := by
    rw [k.cell_eq]
    exact space.write.transfer (congrArg Storage.wr mem) (congrArg Storage.obs mem)
  obtain ⟨v,l,st⟩ := stage_target a env u (k.align ha) ok
  rw [k.cell_eq,val,mem] at st
  have kl := k.append l
  have ld : QuietRead v (targetCell a v) target := by
    rw [kl.cell_eq]
    change v.storage.valid _ _ _ _ ∧ v.storage.obs _ = false
    rw [st]
    exact ⟨⟨space.write.1.1,space.read,fun _ => readLE_writeLE _ _ _ _ target.isLt⟩,space.write.2⟩
  obtain ⟨n,run,tail⟩ := kl.split code
  have eq : s.pc+(raw (precode ++ stageCall ++ invoke)).length = v.pc+68 := by
    rw [kl.pc,raw_append,List.length_append,Nat.add_assoc]; rfl
  rw [eq]
  cases a with
  | amd64 =>
    have wr : QuietWrite v (v.reg 4-8) := by
      rw [show v.reg 4 = s.reg 4 from kl.sp]
      exact (space.ret rfl).transfer (congrArg Storage.wr st) (congrArg Storage.obs st)
    obtain ⟨t,g,p,b,m,r⟩ := invoke_X env ld wr tail
    have sp : v.reg 4 = s.reg 4 := kl.sp
    rw [st,sp] at m
    exact ⟨_,t,by omega,steps_append run g,p,(r 5 (by decide) (by decide)).trans kl.fp,
      by change t.reg 4 = s.reg 4-8; rw [b,sp],by nofun,m⟩
  | arm64 =>
    obtain ⟨t,g,p,b,m,r⟩ := invoke_A env (kl.align ha) ld tail
    exact ⟨_,t,by omega,steps_append run g,p,(r 29 (by decide) (by decide) (by decide) (by decide)).trans kl.fp,
      (r 31 (by decide) (by decide) (by decide) (by decide)).trans kl.sp,fun _ => b,m.trans st⟩

theorem call_direct (a : ISA) (env : Kernel) {s : State} {rom : ROM} (ha : s.pc%4 = 0)
    (space : CallSpace a s) (base pc rva : Nat) (hp : s.pc = base+pc)
    (code : At rom s.pc (raw (address pc rva ++ stageCall ++ invoke))) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧
      Called a s t (word (base+rva)) (word (s.pc+(raw (address pc rva ++ stageCall ++ invoke)).length)) := by
  obtain ⟨u,k,val,m,_⟩ := Seq.symbol a env s ha base pc rva hp
  exact call_transfer a env ha space _ _ ⟨u,k,val,m⟩ code

theorem call_indirect (a : ISA) (env : Kernel) {s : State} {rom : ROM} (ha : s.pc%4 = 0)
    (space : CallSpace a s) (r : Nat) (target : W)
    (ptr : QuietRead s (cell (s.reg a.fp) (slot r)) target)
    (code : At rom s.pc (raw (ptrReg r ++ stageCall ++ invoke))) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧
      Called a s t target (word (s.pc+(raw (ptrReg r ++ stageCall ++ invoke)).length)) := by
  obtain ⟨u,k,val,m,_⟩ := Seq.pointer a env s ha r target ptr
  exact call_transfer a env ha space _ _ ⟨u,k,val,m⟩ code

end Dual
