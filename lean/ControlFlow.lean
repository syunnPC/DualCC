-- SPDX-License-Identifier: Apache-2.0
import Sequences

namespace Dual

def gotoCode (pc target : Nat) := address pc target ++ jump

def branchCode (pc r yes no : Nat) :=
  (transfer (slot r) ++ address (pc+128) yes ++ back) ++ (nz ++ gotoCode (pc+296) no)

structure Unchanged (a : ISA) (s t : State) : Prop where
  storage : t.storage = s.storage
  fp : t.reg a.fp = s.reg a.fp
  sp : t.reg a.sp = s.reg a.sp

theorem Unchanged.trans {a s t u} (h : Unchanged a s t) (k : Unchanged a t u) : Unchanged a s u :=
  ⟨k.storage.trans h.storage,k.fp.trans h.fp,k.sp.trans h.sp⟩

theorem Chain.unchanged {a env s ps t} (h : Chain a env s ps t) (st : t.storage = s.storage) :
    Unchanged a s t := ⟨st,h.fp,h.sp⟩

namespace Seq
variable (a : ISA) (env : Kernel) {rom : ROM} {s : State} (ha : s.pc%4 = 0)
include ha

theorem jump_run (code : At rom s.pc (raw jump)) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧
      t.pc = (s.reg a.tmp).toNat ∧ Unchanged a s t := by
  cases a with
  | amd64 => exact ⟨3,_,by decide,jump_X env code,rfl,rfl,rfl,rfl⟩
  | arm64 => exact ⟨2,_,by decide,jump_A env ha code,rfl,rfl,rfl,rfl⟩

theorem go (base pc target : Nat) (hp : s.pc = base+pc) (fit : base+target < 2^64)
    (code : At rom s.pc (raw (gotoCode pc target))) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧ t.pc = base+target ∧ Unchanged a s t := by
  obtain ⟨u,h,p,m,_⟩ := symbol a env s ha base pc target hp
  obtain ⟨n,k,tail⟩ := h.split (qs := jump) code
  obtain ⟨j,t,hj,r,e,st⟩ := jump_run a env (h.align ha) tail
  rw [p] at e
  exact ⟨_,t,by omega,steps_append k r,e.trans (Nat.mod_eq_of_lt fit),(h.unchanged m).trans st⟩

theorem indirect (r : Nat) (p : W) (ptr : QuietRead s (cell (s.reg a.fp) (slot r)) p)
    (code : At rom s.pc (raw (ptrReg r ++ jump))) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧ t.pc = p.toNat ∧ Unchanged a s t := by
  obtain ⟨u,h,v,m,_⟩ := pointer a env s ha r p ptr
  obtain ⟨n,k,tail⟩ := h.split code
  obtain ⟨j,t,hj,r,e,st⟩ := jump_run a env (h.align ha) tail
  rw [v] at e
  exact ⟨_,t,by omega,steps_append k r,e,(h.unchanged m).trans st⟩

theorem conditional (fit : s.pc+28 < 2^64) (code : At rom s.pc (raw nz)) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧
      t.pc = (if s.reg 0 == 0 then s.pc+28 else (s.reg a.tmp).toNat) ∧ Unchanged a s t := by
  cases a with
  | amd64 =>
    obtain ⟨n,t,p,k,r,_,m,f,b⟩ := nz_X env code fit
    exact ⟨n,t,p,k,r,m,f,b⟩
  | arm64 =>
    obtain ⟨n,t,p,k,r,_,m,f,b⟩ := nz_A env ha code fit
    exact ⟨n,t,p,k,r,m,f,b⟩

theorem branch (base pc r yes no : Nat) (x : W) (hp : s.pc = base+pc)
    (fy : base+yes < 2^64) (fn : base+no < 2^64) (skip : base+pc+296 < 2^64)
    (valid : QuietRead s (cell (s.reg a.fp) (slot r)) x)
    (code : At rom s.pc (raw (branchCode pc r yes no))) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧
      t.pc = base+(if x == 0 then no else yes) ∧ Unchanged a s t := by
  obtain ⟨u,h,e,m⟩ := transferSlot a env s ha _ x valid
  have up : u.pc = s.pc+128 := h.pc
  obtain ⟨v,k,y,n,z⟩ := symbol a env u (h.align ha) base (pc+128) yes (by omega)
  have vp : v.pc = u.pc+128 := k.pc
  obtain ⟨w,l,b,o,g⟩ := restore a env v (k.align (h.align ha))
  have wp : w.pc = v.pc+12 := l.pc
  have pre := (h.append k).append l
  have st := pre.unchanged (o.trans (n.trans m))
  obtain ⟨j,first,rest⟩ := pre.split (qs := nz ++ gotoCode (pc+296) no) code
  rw [raw_append] at rest
  obtain ⟨left,right⟩ := rest.split
  obtain ⟨i,t,hi,test,pc',ok⟩ := conditional a env (pre.align ha) (by omega) left
  rw [b,z,e,g,y] at pc'
  split at pc'
  · rename_i zero
    have tpc : t.pc = base+(pc+296) := by omega
    have ta : t.pc%4 = 0 := by omega
    rw [show (raw nz).length = 28 from rfl,← pc'] at right
    obtain ⟨d,q,_,last,qpc,final⟩ := go a env ta base _ no tpc fn right
    rw [if_pos zero]
    exact ⟨_,q,by omega,steps_append (steps_append first test) last,qpc,(st.trans ok).trans final⟩
  · rename_i ne
    rw [if_neg ne]
    exact ⟨_,t,by omega,steps_append first test,pc'.trans (Nat.mod_eq_of_lt fy),st.trans ok⟩

theorem trap_run (code : At rom s.pc (raw trap)) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧
      a.machine env rom t = none ∧ Unchanged a s t := by
  obtain ⟨l,r⟩ := At.split (bs := (arm 0xd4200000).bytes) (cs := [0x90,0x0f,0x0b,0x90]) code
  cases a with
  | amd64 =>
    let u := leaScratch s 0xd4200000
    have h := lea_envelope env (a := 0) (b := 0) (c := 0x20) (d := 0xd4) l
    obtain ⟨p,b⟩ := At.split (bs := [0x90]) (cs := [0x0f,0x0b,0x90]) r
    exact ⟨3,u.advance 1,by decide,steps_append h (.next (xnop env p) (.refl _)),
      X64.fault_opcode_X env (At.split (bs := [0x0f,0x0b]) (cs := [0x90]) b).1,rfl,rfl,rfl⟩
  | arm64 =>
    obtain ⟨p,b⟩ := At.split (bs := [0x90,0x44,0x8d,0x90]) (cs := [0,0,0x20,0xd4]) l
    have ua : (wrapper s).pc%4 = 0 := by change (s.pc+4)%4 = 0; omega
    exact ⟨1,wrapper s,by decide,.next (page_step env ha p) (.refl _),
      A64.fault_opcode_A env ua b,rfl,rfl,rfl⟩

end Seq
end Dual
