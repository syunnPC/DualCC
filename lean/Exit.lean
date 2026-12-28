-- SPDX-License-Identifier: Apache-2.0
import ControlFlow

namespace Dual

-- A process exit is observed at the non-returning system service. The
-- argument and number are read from the actual registers at the trap PC.
def ExitAt (a : ISA) (rom : ROM) (s : State) (code : W) : Prop :=
  match a with
  | .amd64 => X64.decode (rom s.pc) = some (.syscall,2) ∧ s.reg 0 = 231 ∧ s.reg 7 = code
  | .arm64 => s.pc%4 = 0 ∧ A64.decode (rom s.pc) = some .svc ∧ s.reg 8 = 94 ∧ s.reg 0 = code

def NoExitReturn (a : ISA) (env : Kernel) :=
  ∀ args m, env (if a == .amd64 then 231 else 94) args m = none

theorem ExitAt.stop {a : ISA} {env rom s code} (exit : ExitAt a rom s code) (nr : NoExitReturn a env) :
    a.machine env rom s = none := by
  cases a with
  | amd64 =>
    obtain ⟨hd,h,_⟩ := exit
    have k : ∀ args m, env 231#64 args m = none := nr
    simp [ISA.machine,X64.step,hd,X64.eval,sysEvent,State.advance,h,k]
  | arm64 =>
    obtain ⟨ha,hd,h,_⟩ := exit
    have k : ∀ args m, env 94#64 args m = none := nr
    simp [ISA.machine,A64.step,ha,guard,hd,A64.eval,sysEvent,State.advance,h,k]

theorem skip_flags_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (ps : Code)
    (live : List Nat) (ok : ∀ p ∈ ps, p.family = "X" ∧ accepts live p = true) :
    ∃ n t, Straight (A64.step env) n s (raw ps) t ∧ t.pc%4 = 0 ∧ t.storage = s.storage ∧ t.flags = s.flags ∧
      ∀ j, (∀ p ∈ ps, j ∉ incidental p) → t.reg j = s.reg j := by
  induction ps generalizing s with
  | nil => exact ⟨0,s,Straight.empty _ _,ha,rfl,rfl,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨fam,_⟩ := ok p (by simp)
    have first : ∃ n u, Straight (A64.step env) n s p.bytes u ∧ u.storage = s.storage ∧ u.flags = s.flags ∧
        ∀ j ∉ incidental p, u.reg j = s.reg j := by
      have step (b c d : UInt8) (hp : p.bytes = [b,c,d,0x90]) (hb : b.toNat%32 ∈ incidental p) :
          ∃ n u, Straight (A64.step env) n s p.bytes u ∧ u.storage = s.storage ∧ u.flags = s.flags ∧
            ∀ j ∉ incidental p, u.reg j = s.reg j := by
        rw [hp]
        refine ⟨1,_,skip_one_A env s ha b c d,?_,?_,?_⟩
        · unfold page A64.adrp A64.setRd; split <;> rfl
        · exact (adrp_frame s _ _).2.1
        · intro j hj
          exact (adrp_frame s _ _).2.2.2.2.2.2.2 j (by intro e; subst j; exact hj hb)
      cases p with
      | x1 b => exact step 0x90 0x90 b rfl (by simp [incidental])
      | x2 b c => exact step 0x90 b c rfl (by simp [incidental])
      | x3 b c d => exact step b c d rfl (by simp [incidental])
      | f2 op mr =>
        refine ⟨2,_,⟨rfl,fun _ => f2_view_A env ha⟩,rfl,rfl,?_⟩
        intro j hj
        have ne : j ≠ 16 := by intro e; subst j; exact hj (by simp [incidental])
        have nf : j ≠ 15 := by intro e; subst j; exact hj (by simp [incidental])
        simp [page,A64.adrp,A64.setRd,movkScratch,State.put,State.advance,ne,nf]
      | arm | anchor | call => simp [Packet.family] at fam
    obtain ⟨n,u,k,m,f,r⟩ := first
    have ua : u.pc%4 = 0 := by rw [k.1,Nat.add_mod,ha,packet_aligned]
    obtain ⟨j,t,l,ta,z,y,g⟩ := ih u ua (fun b h => ok b (List.mem_cons_of_mem _ h))
    exact ⟨_,t,k.append l,ta,z.trans m,y.trans f,fun i hi => (g i (fun q h => hi q (by simp [h]))).trans (r i (hi p (by simp)))⟩

theorem skip_live_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (ps : Code)
    (live : List Nat) (ok : ∀ p ∈ ps, p.family = "X" ∧ accepts live p = true) :
    ∃ n t, Straight (A64.step env) n s (raw ps) t ∧ t.pc%4 = 0 ∧ t.storage = s.storage ∧
      ∀ j ∈ live, t.reg j = s.reg j := by
  obtain ⟨n,t,k,l,m,_,r⟩ := skip_flags_A env s ha ps live ok
  exact ⟨n,t,k,l,m,fun j hj => r j (fun p hp hr => scratch_dead (ok p hp).2 j hr hj)⟩

def haltTail := [x86 0x4889c7] ++ doSys 231 94 false ++ trap

theorem halt_X (env : Kernel) {rom s} (h : At rom s.pc (raw haltTail)) :
    ∃ n t, n > 0 ∧ Run (X64.step env rom) n s t ∧ ExitAt .amd64 rom t (s.reg 0) ∧
      Unchanged .amd64 s t := by
  let u := (s.advance 4).put 7 (s.reg 0)
  have k := move_X env s 0x48 0x89 0xc7 0 7 (by intro; rfl)
  obtain ⟨v,l,e,m,r⟩ := kx_value env u 231
  obtain ⟨w,g,b,z⟩ := skip_arm_X env v (ka 8 94 ++ [arm 0xd4000001]) (by rw [List.forall_mem_append]; simp [ka,arm,Packet.family])
  have pre := (k.append l).append g
  let t := w.advance 1
  have shape : raw haltTail = ([0x48,0x89,0xc7,0x90] ++ raw (kx 231) ++
      raw (ka 8 94 ++ [arm 0xd4000001])) ++ ([0x90] ++ ([0x0f,5] ++ (0x90 :: raw trap))) := by
        simp only [haltTail,doSys,sysTail,raw_append,List.append_assoc]; rfl
  rw [shape] at h
  obtain ⟨h1,h2⟩ := h.split
  rw [← pre.1] at h2
  obtain ⟨p,q⟩ := h2.split
  refine ⟨_,t,by decide,steps_append (pre.2 rom h1) (.next (xnop env p) (.refl _)),
    ⟨X64.fetch_exact_X q.split.1 decode_syscall,?_,?_⟩,z.trans m,?_,?_⟩
  · exact (b 0 (by decide)).trans e
  · exact (b 7 (by decide)).trans (r 7 (by decide) (by decide))
  · exact (b 5 (by decide)).trans (r 5 (by decide) (by decide))
  · exact (b 4 (by decide)).trans (r 4 (by decide) (by decide))

theorem halt_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    (h : At rom s.pc (raw haltTail)) :
    ∃ n t, n > 0 ∧ Run (A64.step env rom) n s t ∧ ExitAt .arm64 rom t (s.reg 0) ∧
      Unchanged .arm64 s t := by
  let ps := [x86 0x4889c7] ++ kx 231
  obtain ⟨n,u,k,ua,m,r⟩ := skip_live_A env s ha ps [0,29,31] (by
    intro p hp
    simp [ps,kx] at hp
    rcases hp with rfl|rfl|rfl|rfl|⟨j,_,rfl|rfl⟩ <;> exact ⟨rfl,rfl⟩)
  obtain ⟨v,l,e,z,b⟩ := ka_value env u ua 94 8 (by decide) (by decide)
  have pre := k.append l
  have va : v.pc%4 = 0 := by have : v.pc = u.pc+32 := l.1; omega
  have shape : raw haltTail = (raw ps ++ raw (ka 8 94)) ++
      ([0x90,0x44,0x8d,0x90] ++ ([1,0,0,0xd4] ++ (raw [x86 0x0f05] ++ raw trap))) := by
        simp only [ps,haltTail,doSys,sysTail,raw_append,List.append_assoc]; rfl
  rw [shape] at h
  obtain ⟨h1,h2⟩ := h.split
  rw [← pre.1] at h2
  obtain ⟨p,q⟩ := h2.split
  have wa : (wrapper v).pc%4 = 0 := by change (v.pc+4)%4 = 0; omega
  exact ⟨_,wrapper v,by omega,steps_append (pre.2 rom h1) (.next (page_step env va p) (.refl _)),
    ⟨wa,(A64.fetch_exact_A (s := wrapper v) q.split.1).trans rfl,e,
      (b 0 (by decide) (by decide)).trans (r 0 (by decide))⟩,
    z.trans m,(b 29 (by decide) (by decide)).trans (r 29 (by decide)),
    (b 31 (by decide) (by decide)).trans (r 31 (by decide))⟩

end Dual
