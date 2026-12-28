-- SPDX-License-Identifier: Apache-2.0
import Control

namespace Dual

def wrapper (s : State) := page s 0x90 0x44 0x8d

theorem jump_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    (h : At rom s.pc (raw jump)) :
    Run (A64.step env rom) 2 s ((wrapper s).branch (s.reg 17)) := by
  have hw := (At.split (bs := (arm 0xd61f0220).bytes) (cs := (x86 0x41ffe3).bytes) h).1
  have k := a_view_A env ha (a := 0x20) (b := 2) (c := 0x1f) (d := 0xd6) hw
    (op := .br 17) (by rfl)
  exact .next k.1 (.next k.2 (.refl _))

theorem call_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    (h : At rom s.pc (raw callTail)) :
    ∃ t, Run (A64.step env rom) 4 s t ∧ t.pc = (s.reg 17).toNat ∧
      t.reg 30 = word (s.pc+20) ∧ t.mem = s.mem ∧ t.trace = s.trace := by
  obtain ⟨h1,h2⟩ := At.split (bs := (arm 0x1000009e).bytes)
    (cs := (arm 0xd61f0220).bytes ++ Packet.call.bytes) h
  have k := a_view_A env ha (a := 0x9e) (b := 0) (c := 0) (d := 0x10) h1
    (op := .adr 30 16) (by rfl)
  let t := ((wrapper s).advance 4).put 30 (word (s.pc+4) + 16)
  have k' : Run (A64.step env rom) 2 s t := .next k.1 (.next k.2 (.refl _))
  have hk : t.pc%4 = 0 := by change (s.pc+8)%4 = 0; omega
  have j := a_view_A env hk (a := 0x20) (b := 2) (c := 0x1f) (d := 0xd6) h2.split.1
    (op := .br 17) (by rfl)
  let u := (wrapper t).branch (s.reg 17)
  have j' : Run (A64.step env rom) 2 t u := .next j.1 (.next j.2 (.refl _))
  refine ⟨u,steps_append k' j',rfl,?_,rfl,rfl⟩
  change word (s.pc+4) + 16 = word ((s.pc+4)+16)
  rw [word,word,BitVec.ofNat_add (s.pc+4)]
  rfl

theorem return_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    (h : At rom s.pc (raw bareReturn)) :
    Run (A64.step env rom) 2 s ((wrapper s).branch (s.reg 30)) := by
  have hw := (At.split (bs := (arm 0xd65f03c0).bytes) (cs := (x86 0xc3).bytes) h).1
  have k := a_view_A env ha (a := 0xc0) (b := 3) (c := 0x5f) (d := 0xd6) hw
    (op := .ret) (by rfl)
  exact .next k.1 (.next k.2 (.refl _))

def postSvc (repair : Bool) : Bytes :=
  (if repair then [0x4d,0x89,0xda,0x90] else []) ++ [0x90,0x0f,0x05,0x90]

theorem sys_result_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0) (repair : Bool)
    (h : At rom s.pc (postSvc repair)) :
    ∃ t, Run (A64.step env rom) (if repair then 2 else 1) s t ∧
      t.reg 0 = s.reg 0 ∧ t.trace = s.trace ∧ t.mem = s.mem ∧ t.pc = s.pc+(postSvc repair).length ∧
      t.storage = s.storage ∧ t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 := by
  cases repair with
  | false =>
    have k := page_step env ha (a := 0x90) (b := 0x0f) (c := 5) h
    exact ⟨_,.next k (.refl _),rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | true =>
    obtain ⟨h1,h2⟩ := At.split (bs := [0x4d,0x89,0xda,0x90]) (cs := [0x90,0x0f,5,0x90]) h
    have k := page_step env ha h1
    have ht : (page s 0x4d 0x89 0xda).pc%4 = 0 := by rw [page_pc]; omega
    exact ⟨_,.next k (.next (page_step env ht h2) (.refl _)),rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem kernel_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0) (repair : Bool)
    (h : At rom s.pc (raw (sysTail repair))) {result : W} {mem : Memory}
    (response : env (s.reg 8) ([0,1,2,3,4,5].map s.reg) s.mem = some (result,mem)) :
    ∃ n t, n > 0 ∧ Run (A64.step env rom) n s t ∧ t.reg 0 = result ∧ t.mem = mem ∧
      t.trace = s.trace ++ [Event.kernel (s.reg 8) ([0,1,2,3,4,5].map s.reg) result] ∧
      t.pc = s.pc+(raw (sysTail repair)).length ∧
      t.storage = {s.storage with mem,trace := t.trace} ∧ t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 := by
  have eq : raw (sysTail repair) = (arm 0xd4000001).bytes ++ postSvc repair := by cases repair <;> rfl
  rw [eq] at h
  obtain ⟨h1,h2⟩ := h.split
  have k := a_view_A env ha (a := 1) (b := 0) (c := 0) (d := 0xd4) h1 (op := .svc) (by rfl)
  let t := (wrapper s).advance 4
  let u := {(t.put 0 result) with mem,trace := s.trace ++ [Event.kernel (s.reg 8) ([0,1,2,3,4,5].map s.reg) result]}
  have event : A64.eval env .svc (wrapper s) = some u := by
    change sysEvent env t 8 [0,1,2,3,4,5] = some u
    have r : env (t.reg 8) ([0,1,2,3,4,5].map t.reg) t.mem = some (result,mem) := response
    simp only [sysEvent,r]
    rfl
  have hu : u.pc%4 = 0 := by change (s.pc+8)%4 = 0; omega
  obtain ⟨v,run,reg,tr,mem',pc,st,fp,sp⟩ := sys_result_A env hu repair h2
  refine ⟨_,v,by omega,.next k.1 (.next (k.2.trans event) run),reg,mem',tr,?_,?_,fp,sp⟩
  · rw [pc,eq,List.length_append,← Nat.add_assoc]; rfl
  · rw [tr,st]; rfl

theorem nz_A (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
    (h : At rom s.pc (raw nz)) (fits : s.pc+28 < 2^64) :
    ∃ n t, n > 0 ∧ Run (A64.step env rom) n s t ∧
      t.pc = (if s.reg 0 == 0 then s.pc+28 else (s.reg 17).toNat) ∧ t.trace = s.trace ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 := by
  obtain ⟨h1,h2⟩ := At.split (bs := [0x48,0x85,0xc0,0x90])
    (cs := (arm 0xb40000a0).bytes ++ ([0x90,0x74,0x0d,0x90] ++ raw jump)) h
  obtain ⟨h2,h3⟩ := h2.split
  obtain ⟨h3,h4⟩ := h3.split
  have f := page_step env ha h1
  let u := page s 0x48 0x85 0xc0
  have hu : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have k := a_view_A env hu (a := 0xa0) (b := 0) (c := 0) (d := 0xb4) h2 (op := .cbz 20) (by rfl)
  let t := wrapper u
  have e : A64.step env rom t = some (if s.reg 0 == 0 then t.branch (word (s.pc+8)+20)
      else t.advance 4) := k.2
  split at e
  · rename_i hz
    refine ⟨3,_,by decide,.next f (.next k.1 (.next e (.refl _))),?_,rfl,rfl,rfl,rfl⟩
    rw [if_pos hz]
    simp [State.branch,word,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rename_i hn
    have ht : (t.advance 4).pc%4 = 0 := by change (s.pc+12)%4 = 0; omega
    have skip := page_step env ht h3
    have hv : (page (t.advance 4) 0x90 0x74 0x0d).pc%4 = 0 := by rw [page_pc]; omega
    refine ⟨6,_,by decide,.next f (.next k.1 (.next e (.next skip (jump_A env hv h4)))),?_,rfl,rfl,rfl,rfl⟩
    rw [if_neg hn]
    rfl
end Dual

namespace Dual

def wideWord (keep : Bool) (r j imm : Nat) :=
  (if keep then 0xf2800000 else 0xd2800000) + j*0x200000 + imm*32 + r

theorem join_bytes (n : Nat) (h : n < 2^32) :
    join32 n.toUInt8 (byteAt n 1) (byteAt n 2) (byteAt n 3) = n := by
  simp [join32,byteAt,Nat.shiftRight_eq_div_pow,Nat.toUInt8,UInt8.toNat_ofNat']
  omega

theorem decode_wide (keep : Bool) (r j imm : Nat) (hr : r < 31) (hj : j < 4) (hi : imm < 65536) :
    let n := wideWord keep r j imm
    A64.decodeWord n.toUInt8 (byteAt n 1) (byteAt n 2) (byteAt n 3) =
      some (.wide keep r imm (j*16)) := by
  intro n
  have h : n < 2^32 := by unfold n wideWord; split <;> omega
  have hd : byteAt n 3 ≠ 0x90 := by
    intro e
    have := congrArg UInt8.toNat e
    simp [byteAt,Nat.shiftRight_eq_div_pow,Nat.toUInt8,UInt8.toNat_ofNat'] at this
    unfold n wideWord at this
    split at this <;> omega
  simp only [A64.decodeWord,join_bytes n h,beq_eq_false_iff_ne.mpr hd,Bool.false_eq_true,if_false]
  have h1 : n%32 = r := by unfold n wideWord; split <;> omega
  have h2 : (n/32)%65536 = imm := by unfold n wideWord; split <;> omega
  have h3 : (n/2097152)%4 = j := by unfold n wideWord; split <;> omega
  have h4 : n/8388608 = if keep then 0x1e5 else 0x1a5 := by
    unfold n wideWord; split <;> omega
  rw [h1,h2,h3,h4]
  cases keep <;> rfl

theorem wide_step (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (keep : Bool) (r j imm : Nat) (hr : r < 31) (hj : j < 4) (hi : imm < 65536) :
    ∃ t, Straight (A64.step env) 2 s (arm (wideWord keep r j imm)).bytes t ∧
      t.reg r = A64.movWide keep ((wrapper s).reg r) imm (j*16) ∧
      t.storage = s.storage ∧ (∀ k ≠ r, k ≠ 16 → t.reg k = s.reg k) := by
  let t := ((wrapper s).advance 4).put r (A64.movWide keep ((wrapper s).reg r) imm (j*16))
  refine ⟨t,⟨rfl,?_⟩,by simp [t],rfl,?_⟩
  case refine_2 =>
    intro k h1 h2
    simp [t,wrapper,page,A64.adrp,A64.setRd,State.advance,State.put,h1,h2]
  intro rom h
  have k := a_view_A env ha (a := (wideWord keep r j imm).toUInt8)
    (b := byteAt (wideWord keep r j imm) 1) (c := byteAt (wideWord keep r j imm) 2)
    (d := byteAt (wideWord keep r j imm) 3) h (decode_wide keep r j imm hr hj hi)
  refine .next k.1 (.next (t := t) ?_ (.refl _))
  rw [k.2]
  simp [A64.eval,A64.setRd,show r ≠ 31 by omega,t,wrapper]

def piece (v j : Nat) := (v >>> (16*j))%65536

theorem wide_value (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (r : Nat) (hr : r < 31) (hne : r ≠ 16) (j : Nat) (hj : j < 4)
    (n : Nat) (old : j ≠ 0 → (s.reg r).toNat = n%2^(16*j)) :
    ∃ t, Straight (A64.step env) 2 s (arm (wideWord (j != 0) r j (piece n j))).bytes t ∧
      (t.reg r).toNat = n%2^(16*(j+1)) ∧ t.pc%4 = 0 ∧
      t.storage = s.storage ∧ (∀ k ≠ r, k ≠ 16 → t.reg k = s.reg k) := by
  obtain ⟨t,h,e,st,pres⟩ := wide_step env s ha (j != 0) r j (piece n j) hr hj (Nat.mod_lt _ (by decide))
  refine ⟨t,h,?_,?_,st,pres⟩
  · rw [e]
    have hs : (wrapper s).reg r = s.reg r := by
      simp [wrapper,page,A64.adrp,A64.setRd,State.put,State.advance,hne]
    rw [hs]
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with h|h|h|h <;> subst j
    · simp [A64.movWide,word,piece,Nat.shiftRight_eq_div_pow]; omega
    all_goals
      have k := old (by decide)
      simp [A64.movWide,word,piece,Nat.shiftRight_eq_div_pow,k] <;> omega
  · have hp : t.pc = s.pc+8 := h.1
    omega
end Dual

namespace Dual

theorem ka_value (env : Kernel) (s : State) (ha : s.pc%4 = 0) (v : Int) (r : Nat)
    (hr : r < 31) (hne : r ≠ 16) :
    ∃ t, Straight (A64.step env) 8 s (raw (ka r v)) t ∧ t.reg r = word (residue v) ∧
      t.storage = s.storage ∧ (∀ k ≠ r, k ≠ 16 → t.reg k = s.reg k) := by
  let n := residue v
  obtain ⟨t1,k1,h1,a1,s1,p1⟩ := wide_value env s ha r hr hne 0 (by decide) n (by simp)
  obtain ⟨t2,k2,h2,a2,s2,p2⟩ := wide_value env t1 a1 r hr hne 1 (by decide) n (fun _ => h1)
  obtain ⟨t3,k3,h3,a3,s3,p3⟩ := wide_value env t2 a2 r hr hne 2 (by decide) n (fun _ => h2)
  obtain ⟨t4,k4,h4,_,s4,p4⟩ := wide_value env t3 a3 r hr hne 3 (by decide) n (fun _ => h3)
  exact ⟨t4,k1.append (k2.append (k3.append k4)),BitVec.eq_of_toNat_eq h4,
    s4.trans (s3.trans (s2.trans s1)),
    fun k hr h => (p4 k hr h).trans ((p3 k hr h).trans ((p2 k hr h).trans (p1 k hr h)))⟩

theorem skip_x_preserve (P : Nat → Prop) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (ps : Code)
    (h : ∀ p ∈ ps, ∃ a b c, p.bytes = [a,b,c,0x90] ∧ a.toNat%32 < 17 ∧ ¬P (a.toNat%32)) :
    ∃ t, Straight (A64.step env) ps.length s (raw ps) t ∧ t.pc%4 = 0 ∧
      t.storage = s.storage ∧ (∀ k, P k → t.reg k = s.reg k) := by
  induction ps generalizing s with
  | nil => exact ⟨s,Straight.empty _ _,ha,rfl,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨a,b,c,hb,hr,h2⟩ := h p (by simp)
    let t := page s a b c
    have ht : t.pc%4 = 0 := by unfold t; rw [page_pc]; omega
    have k : Straight (A64.step env) 1 s [a,b,c,0x90] t :=
      ⟨page_pc s a b c,fun _ atPC => .next (page_step env ha atPC) (.refl _)⟩
    obtain ⟨u,hu,e,st,pres⟩ := ih t ht (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have eq : t.storage = s.storage := by
      simp [t,page,A64.adrp,A64.setRd,show a.toNat%32 ≠ 31 by omega,State.storage,State.put,State.advance]
    refine ⟨u,?_,e,st.trans eq,?_⟩
    case refine_2 =>
      intro j hj
      rw [pres j hj]
      obtain ⟨_,_,_,_,_,_,_,regs⟩ := adrp_frame s (a.toNat%32) (A64.pageImm (join32 a b c 0x90))
      exact regs j (fun e => h2 (e ▸ hj))
    simpa only [raw,List.flatMap_cons,hb,List.length_cons,Nat.add_comm 1 ps.length] using k.append hu

theorem skip_x_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (ps : Code)
    (h : ∀ p ∈ ps, ∃ a b c, p.bytes = [a,b,c,0x90] ∧ a.toNat%32 < 17 ∧ a.toNat%32 ≠ 2) :
    ∃ t, Straight (A64.step env) ps.length s (raw ps) t ∧ t.pc%4 = 0 ∧
      t.storage = s.storage ∧ (∀ k, k ≥ 17 ∨ k = 2 → t.reg k = s.reg k) := by
  apply skip_x_preserve (fun j => j ≥ 17 ∨ j = 2) env s ha
  intro p hp
  obtain ⟨a,b,c,eq,small,ne⟩ := h p hp
  exact ⟨a,b,c,eq,small,by omega⟩

theorem kx_pages (v : Int) : ∀ p ∈ kx v, ∃ a b c, p.bytes = [a,b,c,0x90] ∧ a.toNat%32 < 17 ∧ a.toNat%32 ≠ 2 := by
    intro p hp
    simp [kx] at hp
    rcases hp with rfl|rfl|rfl|⟨j,_,rfl|rfl⟩ <;> simp [x86,byteAt,Packet.bytes]

theorem constant_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (v : Int) :
    ∃ t, Straight (A64.step env) 25 s (raw (constant v)) t ∧ t.reg 0 = word (residue v) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨u,h,hu,su,ru⟩ := skip_x_A env s ha (kx v) (kx_pages v)
  obtain ⟨t,k,ht,st,rt⟩ := ka_value env u hu v 0 (by decide) (by decide)
  refine ⟨t,?_,ht,st.trans su,(rt 29 (by decide) (by decide)).trans (ru 29 (by decide)),
    (rt 31 (by decide) (by decide)).trans (ru 31 (by decide)),
    (rt 2 (by decide) (by decide)).trans (ru 2 (by decide))⟩
  unfold constant raw
  rw [List.flatMap_append]
  exact h.append k
end Dual

namespace Dual

theorem arm_add (env : Kernel) (s : State) (ha : s.pc%4 = 0) (base : Nat)
    (h : base = 17 ∨ base = 29) :
    let w := if base == 17 then 0x8b0f0231 else 0x8b0f03b1
    Straight (A64.step env) 2 s (arm w).bytes
      (((wrapper s).advance 4).put 17 (s.reg base+s.reg 15)) := by
  intro w
  refine ⟨rfl,?_⟩
  intro rom atPC
  have hd : A64.decodeWord w.toUInt8 (byteAt w 1) (byteAt w 2) (byteAt w 3) =
      some (.alu 0x8b000000 17 base 15) := by
        unfold w
        rcases h with rfl|rfl <;> simp only [beq_self_eq_true,if_true,show (29 == (17:Nat)) = false by decide,Bool.false_eq_true,if_false] <;> rfl
  have k := a_view_A env ha atPC hd
  refine .next k.1 (.next (t := (((wrapper s).advance 4).put 17 (s.reg base+s.reg 15))) ?_ (.refl _))
  rw [k.2]
  rcases h with rfl|rfl <;> rfl

theorem frame_addr_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (d : Int) :
    ∃ t, Straight (A64.step env) 29 s (raw (frame d)) t ∧
      t.reg 17 = s.reg 29 + word (residue d) ∧ t.reg 29 = s.reg 29 ∧
      t.reg 2 = s.reg 2 ∧ t.storage = s.storage ∧ t.reg 31 = s.reg 31 ∧ t.reg 1 = s.reg 1 := by
  let ps := kx d ++ [x86 0x4989c3,x86 0x4901eb]
  have hx : ∀ p ∈ ps, ∃ a b c, p.bytes = [a,b,c,0x90] ∧ a.toNat%32 < 17 ∧
      ¬(a.toNat%32 ≥ 17 ∨ a.toNat%32 = 2 ∨ a.toNat%32 = 1) := by
    rw [List.forall_mem_append]
    refine ⟨?_,by simp [x86,Packet.bytes,byteAt]⟩
    intro p hp
    simp [kx] at hp
    rcases hp with rfl|rfl|rfl|⟨j,_,rfl|rfl⟩ <;> simp [x86,byteAt,Packet.bytes]
  obtain ⟨u,hu,ua,su,ur⟩ := skip_x_preserve (fun j => j ≥ 17 ∨ j = 2 ∨ j = 1) env s ha ps hx
  obtain ⟨v,hv,vd,sv,vr⟩ := ka_value env u ua d 15 (by decide) (by decide)
  have va : v.pc%4 = 0 := by have h : v.pc = u.pc+32 := hv.1; omega
  have k := arm_add env v va 29 (.inr rfl)
  have r := (vr 29 (by decide) (by decide)).trans (ur 29 (by decide))
  refine ⟨((wrapper v).advance 4).put 17 (v.reg 29+v.reg 15),?_,?_,?_,?_,sv.trans su,
    (vr 31 (by decide) (by decide)).trans (ur 31 (by decide)),
    (vr 1 (by decide) (by decide)).trans (ur 1 (by decide))⟩
  · exact (hu.append hv).append k
  · change v.reg 29 + v.reg 15 = _
    rw [r,vd]
  · exact r
  · exact (vr 2 (by decide) (by decide)).trans (ur 2 (by decide))

theorem symbol_addr_A (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (base pc target : Nat) (hp : s.pc = base+pc) :
    ∃ t, Straight (A64.step env) 32 s (raw (address pc target)) t ∧ t.reg 17 = word (base+target) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 ∧ t.reg 2 = s.reg 2 := by
  let d := (target : Int)-pc-75+0x6f6f6f70
  obtain ⟨u,hu,ua,su,ru⟩ := skip_x_A env s ha (kx d) (kx_pages d)
  let v := page (page u 0x4c 0x8d 0x1d) 0x90 0x90 0x90
  have kv : Straight (A64.step env) 2 u Packet.anchor.bytes v := ⟨rfl,fun _ => anchor_A env ua⟩
  have va : v.pc%4 = 0 := by change (u.pc+8)%4 = 0; omega
  let w := page v 0x49 1 0xc3
  have kw : Straight (A64.step env) 1 v (x86 0x4901c3).bytes w :=
    ⟨rfl,fun _ h => .next (page_step env va (a := 0x49) (b := 1) (c := 0xc3) h) (.refl _)⟩
  have wa : w.pc%4 = 0 := by change (u.pc+12)%4 = 0; omega
  let t := ((wrapper w).advance 4).put 17 (word (w.pc+4))
  have kt : Straight (A64.step env) 2 w (arm 0x10000011).bytes t := by
    refine ⟨rfl,?_⟩
    intro rom h
    have k := a_view_A env wa (a := 0x11) (b := 0) (c := 0) (d := 0x10) h
      (op := .adr 17 0) (by rfl)
    refine .next k.1 (.next (t := t) ?_ (.refl _))
    rw [k.2]
    simp [A64.eval,A64.setRd,t,wrapper,page_pc]
  have ta : t.pc%4 = 0 := by change (w.pc+8)%4 = 0; omega
  obtain ⟨z,kz,zd,sz,zr⟩ := ka_value env t ta ((target : Int)-pc-84) 15 (by decide) (by decide)
  have za : z.pc%4 = 0 := by have h : z.pc = t.pc+32 := kz.1; omega
  have k := arm_add env z za 17 (.inl rfl)
  let final := ((wrapper z).advance 4).put 17 (z.reg 17+z.reg 15)
  refine ⟨final,?_,?_,sz.trans su,
    (zr 29 (by decide) (by decide)).trans (ru 29 (by decide)),
    (zr 31 (by decide) (by decide)).trans (ru 31 (by decide)),
    (zr 2 (by decide) (by decide)).trans (ru 2 (by decide))⟩
  · have chain := hu.append (kv.append (kw.append (kt.append (kz.append k))))
    simpa only [raw,address,d,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc] using chain
  · change z.reg 17 + z.reg 15 = _
    rw [zd,zr 17 (by decide) (by decide)]
    change word (u.pc+16) + _ = _
    have up : u.pc = s.pc+68 := hu.1
    rw [up,hp]
    exact anchor_add_A base pc target
end Dual

namespace Dual

def Scalar.aInstr : Scalar → A64.Instr
  | .add => .alu 0x8b000000 0 0 1 | .sub => .alu 0xcb000000 0 0 1
  | .mul => .alu 0x9b007c00 0 0 1 | .band => .alu 0x8a000000 0 0 1
  | .bor => .alu 0xaa000000 0 0 1 | .bxor => .alu 0xca000000 0 0 1
  | .shl => .alu 0x9ac02000 0 0 1 | .lshr => .alu 0x9ac02400 0 0 1
  | .ashr => .alu 0x9ac02800 0 0 1 | .neg => .neg | .inv => .inv

theorem scalar_shape_A (op : Scalar) :
    ∃ b c d e f g, raw (alu op.name) = [0x48,b,c,0x90] ++ (Packet.arm d e f g).bytes ∧
      A64.decodeWord d e f g = some op.aInstr := by
  cases op <;> simp only [Scalar.name,alu,raw,List.flatMap_cons,List.flatMap_nil,
    x86,arm,byteAt,Packet.bytes] <;> simp
  all_goals exact ⟨_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem integer_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (op : Scalar) :
    ∃ t, Straight (A64.step env) 3 s (raw (alu op.name)) t ∧
      t.reg 0 = op.value (s.reg 0) (s.reg 1) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 := by
  obtain ⟨b,c,d,e,f,g,eq,hd⟩ := scalar_shape_A op
  let u := page s 0x48 b c
  let t := ((wrapper u).advance 4).put 0 (op.value (s.reg 0) (s.reg 1))
  rw [eq]
  refine ⟨t,⟨rfl,?_⟩,by simp [t],rfl,rfl,rfl⟩
  intro rom h
  obtain ⟨h1,h2⟩ := h.split
  have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have k := a_view_A env ua h2 hd
  refine .next (page_step env ha h1) (.next k.1 (.next (t := t) ?_ (.refl _)))
  rw [k.2]
  cases op <;> rfl
end Dual

namespace Dual

def MemPair.aOp (op : MemPair) := A64.Instr.mem (!op.writing) false op.width op.data op.baseA

theorem mem_shape_A (op : MemPair) (hw : op.width ∈ [1,2,4,8]) :
    ∃ a b c d e f g, op.bytes = [a,b,c,0x90] ++ (Packet.arm d e f g).bytes ∧
      A64.decodeWord d e f g = some op.aOp ∧ a.toNat%32 ≥ 6 ∧ a.toNat%32 < 17 := by
  cases op <;> simp only [MemPair.width,List.mem_cons,List.not_mem_nil,or_false] at hw
  all_goals try rcases hw with rfl|rfl|rfl|rfl
  · exact ⟨0x0f,0xb6,0x00,0x60,0x00,0x40,0x39,rfl,rfl,by decide⟩
  · exact ⟨0x0f,0xb7,0x00,0x60,0x00,0x40,0x79,rfl,rfl,by decide⟩
  · exact ⟨0x90,0x8b,0x00,0x60,0x00,0x40,0xb9,rfl,rfl,by decide⟩
  · exact ⟨0x48,0x8b,0x00,0x60,0x00,0x40,0xf9,rfl,rfl,by decide⟩
  · exact ⟨0x90,0x88,0x10,0x62,0x00,0x00,0x39,rfl,rfl,by decide⟩
  · exact ⟨0x66,0x89,0x10,0x62,0x00,0x00,0x79,rfl,rfl,by decide⟩
  · exact ⟨0x90,0x89,0x10,0x62,0x00,0x00,0xb9,rfl,rfl,by decide⟩
  · exact ⟨0x48,0x89,0x10,0x62,0x00,0x00,0xf9,rfl,rfl,by decide⟩
  · exact ⟨0x49,0x8b,0x03,0x20,0x02,0x40,0xf9,rfl,rfl,by decide⟩
  · exact ⟨0x49,0x89,0x13,0x22,0x02,0x00,0xf9,rfl,rfl,by decide⟩
  · exact ⟨0x49,0x8b,0x13,0x22,0x02,0x40,0xf9,rfl,rfl,by decide⟩

theorem access_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (op : MemPair) (v : W)
    (hw : op.width ∈ [1,2,4,8])
    (valid : s.storage.valid (s.reg op.baseA) op.width op.writing v)
    (src : op.writing = true → s.reg op.data = v) :
    ∃ n t, n > 0 ∧ Straight (A64.step env) n s op.bytes t ∧ memResult op s t (s.reg op.baseA) v := by
  obtain ⟨a,b,c,d,e,f,g,eq,hd,lo,hi⟩ := mem_shape_A op hw
  let u := page s a b c
  let w := (wrapper u).advance 4
  have storage : w.storage = s.storage := by
    simp [w,wrapper,u,page,A64.adrp,A64.setRd,show a.toNat%32 ≠ 31 by omega,State.storage,State.put,State.advance]
  have regs (j : Nat) (live : j < 6 ∨ j ≥ 17) : w.reg j = s.reg j := by
    simp [w,wrapper,u,page,A64.adrp,A64.setRd,show a.toNat%32 ≠ 31 by omega,
      show j ≠ 16 by omega,show j ≠ a.toNat%32 by omega,State.put,State.advance]
  have addr := regs op.baseA (by cases op <;> simp [MemPair.baseA])
  have input := regs op.data (by cases op <;> simp [MemPair.data])
  obtain ⟨t,he,hp,st,reg,frame⟩ :=
    mem_effect w (s.reg op.baseA) op.width op.writing v op.data (storage.symm ▸ valid) (fun h => input.trans (src h))
  rw [eq]
  refine ⟨3,t,by decide,⟨?_,?_⟩,by rw [st,storage],reg,fun j hj live => (frame j hj).trans (regs j (by omega))⟩
  · rw [hp]
    change u.pc+8 = s.pc+12
    simp [u,page_pc,Nat.add_assoc]
  · intro rom atPC
    obtain ⟨h1,h2⟩ := atPC.split
    have ua : u.pc%4 = 0 := by unfold u; rw [page_pc]; omega
    have pu : u.pc = s.pc+[a,b,c,0x90].length := page_pc s a b c
    rw [← pu] at h2
    have k := a_view_A env ua h2 hd
    refine .next (page_step env ha h1) (.next k.1 (.next (t := t) ?_ (.refl _)))
    rw [k.2]
    change w.memOp (!op.writing) false op.data (w.reg op.baseA) op.width = some t
    rw [addr,he]
end Dual

namespace Dual

theorem keep_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) :
    ∃ u, Straight (A64.step env) 3 s (raw keep) u ∧ u.reg 2 = s.reg 0 ∧
      u.reg 29 = s.reg 29 ∧ u.storage = s.storage ∧ u.reg 31 = s.reg 31 := by
  let u := page s 0x48 0x89 0xc2
  let t := ((wrapper u).advance 4).put 2 (s.reg 0)
  refine ⟨t,⟨rfl,?_⟩,rfl,rfl,rfl,rfl⟩
  intro rom h
  obtain ⟨hx,hw⟩ := At.split (bs := [0x48,0x89,0xc2,0x90]) (cs := (arm 0xaa0003e2).bytes) h
  have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have k := a_view_A env ua (a := 0xe2) (b := 3) (c := 0) (d := 0xaa) hw (op := .mov 2 0) (by rfl)
  exact .next (page_step env ha hx) (.next k.1 (.next k.2 (.refl _)))

theorem slot_read_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (d : Int) (v : W)
    (valid : s.storage.valid (s.reg 29 + word (residue d)) 8 false v) :
    ∃ n t, n > 0 ∧ Straight (A64.step env) n s (raw (readSlot d)) t ∧ t.reg 0 = v ∧
      t.reg 29 = s.reg 29 ∧ t.reg 2 = s.reg 2 ∧
      t.storage = s.storage.after (s.reg 29 + word (residue d)) 8 false v ∧
      t.reg 31 = s.reg 31 ∧ t.reg 1 = s.reg 1 := by
  obtain ⟨u,k,addr,fp,r2,storage,sp,keep⟩ := frame_addr_A env s ha d
  have ua : u.pc%4 = 0 := by have h : u.pc = s.pc+116 := k.1; omega
  obtain ⟨n,t,_,l,st,read,regs⟩ := access_A env u ua .slotRead v (by decide)
    (by change u.storage.valid (u.reg 17) 8 false v; rw [addr,storage]; exact valid) (by simp [MemPair.writing])
  refine ⟨_,t,by omega,k.append l,read rfl,(regs 29 (by decide) (by decide)).trans fp,
    (regs 2 (by decide) (by decide)).trans r2,?_,
    (regs 31 (by decide) (by decide)).trans sp,(regs 1 (by decide) (by decide)).trans keep⟩
  change t.storage = u.storage.after (u.reg 17) 8 false v at st
  rw [st,storage,addr]

theorem slot_write_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (d : Int)
    (valid : s.storage.valid (s.reg 29 + word (residue d)) 8 true (s.reg 0)) :
    ∃ n t, n > 0 ∧ Straight (A64.step env) n s (raw (writeSlot d)) t ∧
      t.reg 29 = s.reg 29 ∧
      t.storage = s.storage.after (s.reg 29 + word (residue d)) 8 true (s.reg 0) ∧
      t.reg 31 = s.reg 31 := by
  obtain ⟨u,k,rc,fp,storage,saved⟩ := keep_A env s ha
  have ua : u.pc%4 = 0 := by have h : u.pc = s.pc+12 := k.1; omega
  obtain ⟨v,j,addr,fp',r2,storage',sp,_⟩ := frame_addr_A env u ua d
  have va : v.pc%4 = 0 := by have h : v.pc = u.pc+116 := j.1; omega
  obtain ⟨n,t,_,l,st,_,regs⟩ := access_A env v va .slotWrite (s.reg 0) (by decide)
    (by change v.storage.valid (v.reg 17) 8 true (s.reg 0); rw [addr,fp,storage',storage]; exact valid)
    (fun _ => r2.trans rc)
  refine ⟨_,t,by omega,(k.append j).append l,(regs 29 (by decide) (by decide)).trans (fp'.trans fp),?_,
    (regs 31 (by decide) (by decide)).trans (sp.trans saved)⟩
  change t.storage = v.storage.after (v.reg 17) 8 true (s.reg 0) at st
  rw [st,storage',storage,addr,fp]
end Dual

namespace Dual

theorem cmp_bytes_A (p : Predicate) :
    ∃ b d e f g, raw (cmp p.name) = [0x48,0x39,0xc8,0x90] ++ [0x0f,b,0xc0,0x90] ++
      [0x0f,0xb6,0xc0,0x90] ++ (arm 0xeb01001f).bytes ++ (Packet.arm d e f g).bytes ∧
      A64.decodeWord d e f g = some (.cset p.acc) := by
  cases p
  · exact ⟨0x94,0xe0,0x17,0x9f,0x9a,rfl,rfl⟩
  · exact ⟨0x95,0xe0,0x07,0x9f,0x9a,rfl,rfl⟩
  · exact ⟨0x9c,0xe0,0xa7,0x9f,0x9a,rfl,rfl⟩
  · exact ⟨0x9e,0xe0,0xc7,0x9f,0x9a,rfl,rfl⟩
  · exact ⟨0x9f,0xe0,0xd7,0x9f,0x9a,rfl,rfl⟩
  · exact ⟨0x9d,0xe0,0xb7,0x9f,0x9a,rfl,rfl⟩
  · exact ⟨0x92,0xe0,0x27,0x9f,0x9a,rfl,rfl⟩
  · exact ⟨0x96,0xe0,0x87,0x9f,0x9a,rfl,rfl⟩
  · exact ⟨0x97,0xe0,0x97,0x9f,0x9a,rfl,rfl⟩
  · exact ⟨0x93,0xe0,0x37,0x9f,0x9a,rfl,rfl⟩

theorem skip_one_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (a b c : UInt8) :
    Straight (A64.step env) 1 s [a,b,c,0x90] (page s a b c) :=
  ⟨page_pc s a b c,fun _ h => .next (page_step env ha h) (.refl _)⟩

theorem arm_straight (env : Kernel) (s : State) (ha : s.pc%4 = 0) (a b c d : UInt8)
    (op : A64.Instr) (t : State) (hd : A64.decodeWord a b c d = some op)
    (he : A64.eval env op (wrapper s) = some t) (pc : t.pc = s.pc+8) :
    Straight (A64.step env) 2 s (Packet.arm a b c d).bytes t := by
  refine ⟨pc,?_⟩
  intro rom h
  have k := a_view_A env ha h hd
  exact .next k.1 (.next (k.2.trans he) (.refl _))

theorem compare_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (op : Predicate) :
    ∃ t, Straight (A64.step env) 7 s (raw (cmp op.name)) t ∧
      IR.compare op.name 64 (s.reg 0) (s.reg 1) = some (t.reg 0) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 := by
  obtain ⟨b,d,e,f,g,eq,hd⟩ := cmp_bytes_A op
  let u := page s 0x48 0x39 0xc8
  let v := page u 0x0f b 0xc0
  let w := page v 0x0f 0xb6 0xc0
  let flags := cmpFlagsA (s.reg 0) (s.reg 1)
  let z := {(wrapper w).advance 4 with flags}
  let t := ((wrapper z).advance 4).put 0 (if A64.condition flags op.acc then 1 else 0)
  have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have va : v.pc%4 = 0 := by change (s.pc+8)%4 = 0; omega
  have wa : w.pc%4 = 0 := by change (s.pc+12)%4 = 0; omega
  have za : z.pc%4 = 0 := by change (s.pc+20)%4 = 0; omega
  have k := skip_one_A env s ha 0x48 0x39 0xc8
  have l := skip_one_A env u ua 0x0f b 0xc0
  have j := skip_one_A env v va 0x0f 0xb6 0xc0
  have m := arm_straight env w wa 0x1f 0 1 0xeb .cmp z rfl rfl rfl
  have n := arm_straight env z za d e f g (.cset op.acc) t hd rfl rfl
  rw [eq]
  exact ⟨t,(((k.append l).append j).append m).append n,compare_flags_A op _ _,rfl,rfl,rfl⟩
end Dual

namespace Dual

theorem division_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (sign rem : Bool)
    (valid : divValid sign (s.reg 0) (s.reg 1)) :
    ∃ n t, n > 0 ∧ Straight (A64.step env) n s (raw (alu (divName sign rem))) t ∧
      IR.intOp (divName sign rem) 64 (s.reg 0) (s.reg 1) = some (t.reg 0) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 := by
  let b : UInt8 := if sign then 0x48 else 0x31
  let c : UInt8 := if sign then 0x99 else 0xd2
  let d : UInt8 := if sign then 0xf9 else 0xf1
  let e : UInt8 := if sign then 0x0c else 0x08
  let r : Nat := if rem then 2 else 0
  let u := page s 0x90 b c
  let v := page u 0x48 0xf7 d
  let w := if rem then page v 0x48 0x89 0xd0 else v
  have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have va : v.pc%4 = 0 := by change (s.pc+8)%4 = 0; omega
  have wa : w.pc%4 = 0 := by
    cases rem
    · exact va
    · change (s.pc+12)%4 = 0; omega
  have k := (skip_one_A env s ha 0x90 b c).append (skip_one_A env u ua 0x48 0xf7 d)
  have hd : A64.decodeWord r.toUInt8 e 0xc1 0x9a = some (.div sign r) := by
    unfold r e; cases sign <;> cases rem <;> rfl
  let q := quotient sign (s.reg 0) (s.reg 1)
  let t := ((wrapper w).advance 4).put r q
  have he : A64.eval env (.div sign r) (wrapper w) = some t := by
    have nz : s.reg 1 ≠ 0#64 := valid.1
    have x : (wrapper w).reg 0 = s.reg 0 := by cases rem <;> rfl
    have y : (wrapper w).reg 1 = s.reg 1 := by cases rem <;> rfl
    simp [A64.eval,x,y,nz,t,q,quotient]
  have j := arm_straight env w wa r.toUInt8 e 0xc1 0x9a (.div sign r) t hd he rfl
  rw [ir_div sign rem _ _ valid]
  cases rem with
  | false =>
    have eq : raw (alu (divName sign false)) =
        [0x90,b,c,0x90] ++ [0x48,0xf7,d,0x90] ++ (Packet.arm 0 e 0xc1 0x9a).bytes := by
      cases sign <;> rfl
    rw [eq]
    exact ⟨4,t,by decide,k.append j,rfl,rfl,rfl,rfl⟩
  | true =>
    have eq : raw (alu (divName sign true)) =
        [0x90,b,c,0x90] ++ [0x48,0xf7,d,0x90] ++ [0x48,0x89,0xd0,0x90] ++
        (Packet.arm 2 e 0xc1 0x9a).bytes ++ (arm 0x9b018040).bytes := by cases sign <;> rfl
    rw [eq]
    have ta : t.pc%4 = 0 := by change (s.pc+20)%4 = 0; omega
    let z := ((wrapper t).advance 4).put 0 (s.reg 0 - q*s.reg 1)
    have m := arm_straight env t ta 0x40 0x80 1 0x9b .msub z rfl rfl rfl
    have l := skip_one_A env v va 0x48 0x89 0xd0
    refine ⟨7,z,by decide,((k.append l).append j).append m,?_,rfl,rfl,rfl⟩
    exact congrArg some (remainder_msub sign _ _ valid).symm
end Dual

namespace Dual

theorem extend_unsigned8_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) :
    ∃ n t, Straight (A64.step env) n s (raw (norm 1 false)) t ∧
      t.reg 0 = extendValue 1 false (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 ∧ t.reg 2 = s.reg 2 := by
  let u := page s 15 182 192
  have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have k := skip_one_A env s ha 15 182 192
  let t := ((wrapper u).advance 4).put 0 (zext 8 (s.reg 0))
  have l := arm_straight env u ua 0x00 0x1c 0x00 0x53 (.ext 8 false) t rfl rfl rfl
  exact ⟨_,t,k.append l,rfl,rfl,rfl,rfl,rfl⟩

theorem extend_unsigned16_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) :
    ∃ n t, Straight (A64.step env) n s (raw (norm 2 false)) t ∧
      t.reg 0 = extendValue 2 false (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 ∧ t.reg 2 = s.reg 2 := by
  let u := page s 15 183 192
  have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have k := skip_one_A env s ha 15 183 192
  let t := ((wrapper u).advance 4).put 0 (zext 16 (s.reg 0))
  have l := arm_straight env u ua 0x00 0x3c 0x00 0x53 (.ext 16 false) t rfl rfl rfl
  exact ⟨_,t,k.append l,rfl,rfl,rfl,rfl,rfl⟩

theorem extend_unsigned32_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) :
    ∃ n t, Straight (A64.step env) n s (raw (norm 4 false)) t ∧
      t.reg 0 = extendValue 4 false (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 ∧ t.reg 2 = s.reg 2 := by
  let u := page s 144 137 192
  have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have k := skip_one_A env s ha 144 137 192
  let t := ((wrapper u).advance 4).put 0 (zext 32 (s.reg 0))
  have l := arm_straight env u ua 0xe0 0x03 0x00 0x2a (.ext 32 false) t rfl rfl rfl
  exact ⟨_,t,k.append l,rfl,rfl,rfl,rfl,rfl⟩

theorem extend_signed8_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) :
    ∃ n t, Straight (A64.step env) n s (raw (norm 1 true)) t ∧
      t.reg 0 = extendValue 1 true (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 ∧ t.reg 2 = s.reg 2 := by
  let u := page s 15 190 192
  have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have k := skip_one_A env s ha 15 190 192
  let v := page u 0x90 0x48 0x98
  have va : v.pc%4 = 0 := by change (s.pc+8)%4 = 0; omega
  have j := skip_one_A env u ua 0x90 0x48 0x98
  let t := ((wrapper v).advance 4).put 0 (sext 8 (s.reg 0))
  have l := arm_straight env v va 0x00 0x1c 0x40 0x93 (.ext 8 true) t rfl rfl rfl
  exact ⟨_,t,(k.append j).append l,rfl,rfl,rfl,rfl,rfl⟩

theorem extend_signed16_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) :
    ∃ n t, Straight (A64.step env) n s (raw (norm 2 true)) t ∧
      t.reg 0 = extendValue 2 true (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 ∧ t.reg 2 = s.reg 2 := by
  let u := page s 15 191 192
  have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have k := skip_one_A env s ha 15 191 192
  let v := page u 0x90 0x48 0x98
  have va : v.pc%4 = 0 := by change (s.pc+8)%4 = 0; omega
  have j := skip_one_A env u ua 0x90 0x48 0x98
  let t := ((wrapper v).advance 4).put 0 (sext 16 (s.reg 0))
  have l := arm_straight env v va 0x00 0x3c 0x40 0x93 (.ext 16 true) t rfl rfl rfl
  exact ⟨_,t,(k.append j).append l,rfl,rfl,rfl,rfl,rfl⟩

theorem extend_signed32_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) :
    ∃ n t, Straight (A64.step env) n s (raw (norm 4 true)) t ∧
      t.reg 0 = extendValue 4 true (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 ∧ t.reg 2 = s.reg 2 := by
  let u := page s 144 72 152
  have ua : u.pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
  have k := skip_one_A env s ha 144 72 152
  let t := ((wrapper u).advance 4).put 0 (sext 32 (s.reg 0))
  have l := arm_straight env u ua 0x00 0x7c 0x40 0x93 (.ext 32 true) t rfl rfl rfl
  exact ⟨_,t,k.append l,rfl,rfl,rfl,rfl,rfl⟩

theorem extension_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (w : Nat) (sign : Bool)
    (hw : w ∈ [1,2,4,8]) :
    ∃ n t, Straight (A64.step env) n s (raw (norm w sign)) t ∧
      t.reg 0 = extendValue w sign (s.reg 0) ∧ t.storage = s.storage ∧
      t.reg 29 = s.reg 29 ∧ t.reg 31 = s.reg 31 ∧ t.reg 2 = s.reg 2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  cases sign <;> rcases hw with rfl|rfl|rfl|rfl
  · exact extend_unsigned8_A env s ha
  · exact extend_unsigned16_A env s ha
  · exact extend_unsigned32_A env s ha
  · exact ⟨0,s,Straight.empty _ _,by simp [extendValue,zext],rfl,rfl,rfl,rfl⟩
  · exact extend_signed8_A env s ha
  · exact extend_signed16_A env s ha
  · exact extend_signed32_A env s ha
  · exact ⟨0,s,Straight.empty _ _,by simp [extendValue,sext],rfl,rfl,rfl,rfl⟩
end Dual
