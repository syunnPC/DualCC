-- SPDX-License-Identifier: Apache-2.0
import SimX64
import SimA64

namespace Dual

inductive ISA where | amd64 | arm64
  deriving BEq, DecidableEq

def ISA.machine : ISA → Kernel → ROM → Stepper
  | .amd64 => X64.step
  | .arm64 => A64.step

def ISA.arm : ISA → Bool | .amd64 => false | .arm64 => true

def ISA.fp : ISA → Nat | .amd64 => 5 | .arm64 => 29
def ISA.sp : ISA → Nat | .amd64 => 4 | .arm64 => 31
def ISA.tmp : ISA → Nat | .amd64 => 11 | .arm64 => 17
def ISA.addr : ISA → Nat | .amd64 => 0 | .arm64 => 3

theorem raw_append (a b : Code) : raw (a++b) = raw a ++ raw b := List.flatMap_append

theorem raw_aligned (ps : Code) : (raw ps).length % 4 = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (p.bytes ++ raw ps).length % 4 = 0
    rw [List.length_append,Nat.add_mod,packet_aligned,ih]

-- A straight-line sequence may clobber temporaries but not the stack or frame pointer.
structure Chain (a : ISA) (env : Kernel) (s : State) (ps : Code) (t : State) : Prop where
  steps : ∃ n, Straight (a.machine env) n s (raw ps) t
  fp : t.reg a.fp = s.reg a.fp
  sp : t.reg a.sp = s.reg a.sp

namespace Chain
variable {a : ISA} {env : Kernel} {s t u : State} {ps qs : Code}

theorem pc (h : Chain a env s ps t) : t.pc = s.pc + (raw ps).length := h.steps.choose_spec.1

theorem align (h : Chain a env s ps t) (ha : s.pc%4 = 0) : t.pc%4 = 0 := by
  rw [h.pc,Nat.add_mod,ha,raw_aligned]

theorem append (h : Chain a env s ps t) (g : Chain a env t qs u) : Chain a env s (ps++qs) u := by
  refine ⟨⟨h.steps.choose + g.steps.choose,?_⟩,g.fp.trans h.fp,g.sp.trans h.sp⟩
  rw [raw_append]
  exact h.steps.choose_spec.append g.steps.choose_spec

theorem nil (a : ISA) (env : Kernel) (s : State) : Chain a env s [] s :=
  ⟨⟨0,Straight.empty _ _⟩,rfl,rfl⟩

theorem run (h : Chain a env s ps t) {rom : ROM} (code : At rom s.pc (raw ps)) :
    ∃ n, Run (a.machine env rom) n s t ∧ (n > 0 ∨ s.pc = t.pc) := by
  obtain ⟨n,k⟩ := h.steps
  have r := k.2 rom code
  refine ⟨n,r,?_⟩
  cases n with
  | zero => cases r; exact .inr rfl
  | succ => exact .inl (by omega)

theorem split (h : Chain a env s ps t) {rom : ROM} (code : At rom s.pc (raw (ps++qs))) :
    ∃ n, Run (a.machine env rom) n s t ∧ At rom t.pc (raw qs) := by
  rw [raw_append] at code
  obtain ⟨l,r⟩ := code.split
  exact ⟨_,h.steps.choose_spec.2 rom l,h.pc.symm ▸ r⟩

end Chain

abbrev Width (w : Nat) := w ∈ [1,2,4,8]

def QuietRead (s : State) (p v : W) :=
  s.storage.valid p 8 false v ∧ s.observable p.toNat = false

theorem QuietRead.after {s : State} {p v : W} (h : QuietRead s p v) :
    s.storage.after p 8 false v = s.storage := by
  simp [Storage.after,show s.storage.obs p.toNat = false from h.2]

theorem QuietRead.transport {s t : State} {p v : W} (h : QuietRead s p v)
    (st : t.storage = s.storage) : QuietRead t p v := by
  change t.storage.valid p 8 false v ∧ t.storage.obs p.toNat = false
  rw [st]; exact h

namespace Seq

variable (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
include ha

theorem literal (v : Int) :
    ∃ t, Chain a env s (constant v) t ∧ t.reg 0 = word (residue v) ∧ t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  cases a with
  | amd64 =>
    obtain ⟨t,h,v,st,fp,sp,r⟩ := constant_X env s v
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,v,st,r⟩
  | arm64 =>
    obtain ⟨t,h,v,st,fp,sp,r⟩ := constant_A env s ha v
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,v,st,r⟩

theorem symbol (base pc target : Nat) (hp : s.pc = base+pc) :
    ∃ t, Chain a env s (address pc target) t ∧ t.reg a.tmp = word (base+target) ∧
      t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  cases a with
  | amd64 =>
    obtain ⟨t,h,v,st,fp,sp,r⟩ := symbol_addr_X env s base pc target hp
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,v,st,r⟩
  | arm64 =>
    obtain ⟨t,h,v,st,fp,sp,r⟩ := symbol_addr_A env s ha base pc target hp
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,v,st,r⟩

theorem addr (d : Int) :
    ∃ t, Chain a env s (frame d) t ∧ t.reg a.tmp = cell (s.reg a.fp) d ∧
      t.reg 2 = s.reg 2 ∧ t.storage = s.storage := by
  cases a with
  | amd64 =>
    obtain ⟨t,h,v,r,fp,st,sp,_⟩ := frame_addr_X env s d
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,v,r,st⟩
  | arm64 =>
    obtain ⟨t,h,v,fp,r,st,sp,_⟩ := frame_addr_A env s ha d
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,v,r,st⟩

theorem read (d : Int) (v : W) (valid : QuietRead s (cell (s.reg a.fp) d) v) :
    ∃ t, Chain a env s (readSlot d) t ∧ t.reg 0 = v ∧ t.reg 2 = s.reg 2 ∧
      t.storage = s.storage := by
  cases a with
  | amd64 =>
    obtain ⟨_,t,_,h,e,fp,r,st,sp,_⟩ := slot_read_X env s d v valid.1
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,r,st.trans valid.after⟩
  | arm64 =>
    obtain ⟨_,t,_,h,e,fp,r,st,sp,_⟩ := slot_read_A env s ha d v valid.1
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,r,st.trans valid.after⟩

theorem write (d : Int) (valid : s.storage.valid (cell (s.reg a.fp) d) 8 true (s.reg 0)) :
    ∃ t, Chain a env s (writeSlot d) t ∧
      t.storage = s.storage.after (cell (s.reg a.fp) d) 8 true (s.reg 0) := by
  cases a with
  | amd64 =>
    obtain ⟨_,t,_,h,fp,st,sp⟩ := slot_write_X env s d valid
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,st⟩
  | arm64 =>
    obtain ⟨_,t,_,h,fp,st,sp⟩ := slot_write_A env s ha d valid
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,st⟩

theorem extend (w : Nat) (sign : Bool) (hw : Width w) :
    ∃ t, Chain a env s (norm w sign) t ∧ t.reg 0 = extendValue w sign (s.reg 0) ∧
      t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  cases a with
  | amd64 =>
    obtain ⟨_,t,h,e,st,fp,sp,r⟩ := extension_X env s w sign hw
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,st,r⟩
  | arm64 =>
    obtain ⟨_,t,h,e,st,fp,sp,r⟩ := extension_A env s ha w sign hw
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,st,r⟩

theorem scalar (op : Scalar) :
    ∃ t, Chain a env s (alu op.name) t ∧ t.reg 0 = op.value (s.reg 0) (s.reg 1) ∧
      t.storage = s.storage := by
  cases a with
  | amd64 =>
    obtain ⟨t,h,e,st,fp,sp⟩ := integer_X env s op
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,st⟩
  | arm64 =>
    obtain ⟨t,h,e,st,fp,sp⟩ := integer_A env s ha op
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,st⟩

theorem compare (op : Predicate) :
    ∃ t, Chain a env s (cmp op.name) t ∧ IR.compare op.name 64 (s.reg 0) (s.reg 1) =
      some (t.reg 0) ∧ t.storage = s.storage := by
  cases a with
  | amd64 =>
    obtain ⟨t,h,e,st,fp,sp⟩ := compare_X env s op
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,st⟩
  | arm64 =>
    obtain ⟨t,h,e,st,fp,sp⟩ := compare_A env s ha op
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,st⟩

theorem divide (sign rem : Bool) (valid : divValid sign (s.reg 0) (s.reg 1)) :
    ∃ t, Chain a env s (alu (divName sign rem)) t ∧
      IR.intOp (divName sign rem) 64 (s.reg 0) (s.reg 1) = some (t.reg 0) ∧ t.storage = s.storage := by
  cases a with
  | amd64 =>
    obtain ⟨_,t,_,h,e,st,fp,sp⟩ := division_X env s sign rem valid
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,st⟩
  | arm64 =>
    obtain ⟨_,t,_,h,e,st,fp,sp⟩ := division_A env s ha sign rem valid
    exact ⟨t,⟨⟨_,h⟩,fp,sp⟩,e,st⟩

theorem transferSlot (d : Int) (v : W) (valid : QuietRead s (cell (s.reg a.fp) d) v) :
    ∃ t, Chain a env s (transfer d) t ∧ t.reg 2 = v ∧ t.storage = s.storage := by
  obtain ⟨u,h,p,_,st⟩ := addr a env s ha d
  have ok := valid.transport st
  rw [← p] at ok
  cases a with
  | amd64 =>
    obtain ⟨_,t,_,k,m,r,rs⟩ := access_X env u .slotTransfer v (by decide) ok.1 (by simp [MemPair.writing])
    have l : Chain .amd64 env u [x86 0x498b13,arm 0xf9400222] t :=
      ⟨⟨_,k⟩,rs 5 (by decide) (by decide),rs 4 (by decide) (by decide)⟩
    exact ⟨t,h.append l,r rfl,m.trans (ok.after.trans st)⟩
  | arm64 =>
    obtain ⟨_,t,_,k,m,r,rs⟩ := access_A env u (h.align ha) .slotTransfer v (by decide) ok.1 (by simp [MemPair.writing])
    have l : Chain .arm64 env u [x86 0x498b13,arm 0xf9400222] t :=
      ⟨⟨_,k⟩,rs 29 (by decide) (by decide),rs 31 (by decide) (by decide)⟩
    exact ⟨t,h.append l,r rfl,m.trans (ok.after.trans st)⟩

theorem memory (w : Nat) (store : Bool) (v : W) (hw : Width w)
    (valid : s.storage.valid (s.reg a.addr) w store v) (src : store = true → s.reg 2 = v) :
    ∃ t, Chain a env s (access w store) t ∧
      t.storage = s.storage.after (s.reg a.addr) w store v ∧ (store = false → t.reg 0 = v) := by
  cases a <;> cases store
  · obtain ⟨_,t,_,k,m,r,rs⟩ := access_X env s (.load w) v hw valid (by simp [MemPair.writing])
    exact ⟨t,⟨⟨_,k⟩,rs 5 (by simp [MemPair.data]) (by decide),rs 4 (by simp [MemPair.data]) (by decide)⟩,m,r⟩
  · obtain ⟨_,t,_,k,m,_,rs⟩ := access_X env s (.store w) v hw valid src
    exact ⟨t,⟨⟨_,k⟩,rs 5 (by simp [MemPair.data]) (by decide),rs 4 (by simp [MemPair.data]) (by decide)⟩,m,by simp⟩
  · obtain ⟨_,t,_,k,m,r,rs⟩ := access_A env s ha (.load w) v hw valid (by simp [MemPair.writing])
    exact ⟨t,⟨⟨_,k⟩,rs 29 (by simp [MemPair.data]) (by decide),rs 31 (by simp [MemPair.data]) (by decide)⟩,m,r⟩
  · obtain ⟨_,t,_,k,m,_,rs⟩ := access_A env s ha (.store w) v hw valid src
    exact ⟨t,⟨⟨_,k⟩,rs 29 (by simp [MemPair.data]) (by decide),rs 31 (by simp [MemPair.data]) (by decide)⟩,m,by simp⟩

theorem save :
    ∃ t, Chain a env s (keep) t ∧ t.reg 2 = s.reg 0 ∧ t.storage = s.storage := by
  cases a with
  | amd64 =>
    have k := move_X env s 0x48 0x89 0xc2 0 2 (by intro; rfl)
    have l := norm_tail_X env ((s.advance 4).put 2 (s.reg 0)) 0xaa0003e2
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl⟩
  | arm64 =>
    let u := page s 0x48 0x89 0xc2
    have ua : u.pc%4 = 0 := by unfold u; rw [page_pc]; omega
    have k := skip_one_A env s ha 0x48 0x89 0xc2
    have l := arm_straight env u ua 0xe2 0x03 0x00 0xaa (.mov 2 0)
      (((wrapper u).advance 4).put 2 (s.reg 0)) rfl rfl rfl
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl⟩

theorem rhs :
    ∃ t, Chain a env s ([x86 0x4889d1,arm 0xaa0203e1]) t ∧ t.reg 1 = s.reg 2 ∧ t.storage = s.storage ∧ t.reg 0 = s.reg 0 := by
  cases a with
  | amd64 =>
    have k := move_X env s 0x48 0x89 0xd1 2 1 (by intro; rfl)
    have l := norm_tail_X env ((s.advance 4).put 1 (s.reg 2)) 0xaa0203e1
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl,rfl⟩
  | arm64 =>
    let u := page s 0x48 0x89 0xd1
    have ua : u.pc%4 = 0 := by unfold u; rw [page_pc]; omega
    have k := skip_one_A env s ha 0x48 0x89 0xd1
    have l := arm_straight env u ua 0xe1 0x03 0x02 0xaa (.mov 1 2)
      (((wrapper u).advance 4).put 1 (s.reg 2)) rfl rfl rfl
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem toValue :
    ∃ t, Chain a env s (toV) t ∧ t.reg 0 = s.reg a.tmp ∧ t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  cases a with
  | amd64 =>
    have k := move_X env s 0x4c 0x89 0xd8 11 0 (by intro; rfl)
    have l := norm_tail_X env ((s.advance 4).put 0 (s.reg 11)) 0xaa1103e0
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl,rfl⟩
  | arm64 =>
    let u := page s 0x4c 0x89 0xd8
    have ua : u.pc%4 = 0 := by unfold u; rw [page_pc]; omega
    have k := skip_one_A env s ha 0x4c 0x89 0xd8
    have l := arm_straight env u ua 0xe0 0x03 0x11 0xaa (.mov 0 17)
      (((wrapper u).advance 4).put 0 (s.reg 17)) rfl rfl rfl
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem fromValue :
    ∃ t, Chain a env s (fromV) t ∧ t.reg a.tmp = s.reg 0 ∧ t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  cases a with
  | amd64 =>
    have k := move_X env s 0x49 0x89 0xc3 0 11 (by intro; rfl)
    have l := norm_tail_X env ((s.advance 4).put 11 (s.reg 0)) 0xaa0003f1
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl,rfl⟩
  | arm64 =>
    let u := page s 0x49 0x89 0xc3
    have ua : u.pc%4 = 0 := by unfold u; rw [page_pc]; omega
    have k := skip_one_A env s ha 0x49 0x89 0xc3
    have l := arm_straight env u ua 0xf1 0x03 0x00 0xaa (.mov 17 0)
      (((wrapper u).advance 4).put 17 (s.reg 0)) rfl rfl rfl
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem memPtr :
    ∃ t, Chain a env s (memAddr) t ∧ t.reg a.addr = s.reg a.tmp ∧ t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  cases a with
  | amd64 =>
    have k := move_X env s 0x4c 0x89 0xd8 11 0 (by intro; rfl)
    have l := norm_tail_X env ((s.advance 4).put 0 (s.reg 11)) 0xaa1103e3
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl,rfl⟩
  | arm64 =>
    let u := page s 0x4c 0x89 0xd8
    have ua : u.pc%4 = 0 := by unfold u; rw [page_pc]; omega
    have k := skip_one_A env s ha 0x4c 0x89 0xd8
    have l := arm_straight env u ua 0xe3 0x03 0x11 0xaa (.mov 3 17)
      (((wrapper u).advance 4).put 3 (s.reg 17)) rfl rfl rfl
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem restore :
    ∃ t, Chain a env s (back) t ∧ t.reg 0 = s.reg 2 ∧ t.storage = s.storage ∧ t.reg a.tmp = s.reg a.tmp := by
  cases a with
  | amd64 =>
    have k := move_X env s 0x48 0x89 0xd0 2 0 (by intro; rfl)
    have l := norm_tail_X env ((s.advance 4).put 0 (s.reg 2)) 0xaa0203e0
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl,rfl⟩
  | arm64 =>
    let u := page s 0x48 0x89 0xd0
    have ua : u.pc%4 = 0 := by unfold u; rw [page_pc]; omega
    have k := skip_one_A env s ha 0x48 0x89 0xd0
    have l := arm_straight env u ua 0xe0 0x03 0x02 0xaa (.mov 0 2)
      (((wrapper u).advance 4).put 0 (s.reg 2)) rfl rfl rfl
    exact ⟨_,⟨⟨_,k.append l⟩,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem pointer (r : Nat) (p : W) (valid : QuietRead s (cell (s.reg a.fp) (slot r)) p) :
    ∃ t, Chain a env s (ptrReg r) t ∧ t.reg a.tmp = p ∧ t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨u,k,e,r2,m⟩ := read a env s ha _ p valid
  obtain ⟨v,l,f,n,z⟩ := fromValue a env u (k.align ha)
  exact ⟨v,k.append l,f.trans e,n.trans m,z.trans r2⟩

theorem userPtr (r : Nat) (p : W) (valid : QuietRead s (cell (s.reg a.fp) (slot r)) p) :
    ∃ t, Chain a env s (ptrReg r ++ memAddr) t ∧ t.reg a.addr = p ∧
      t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨u,k,e,m,r2⟩ := pointer a env s ha r p valid
  obtain ⟨v,l,f,n,z⟩ := memPtr a env u (k.align ha)
  exact ⟨v,k.append l,f.trans e,n.trans m,z.trans r2⟩

theorem load (r w : Nat) (hw : Width w) (p x : W)
    (ptr : QuietRead s (cell (s.reg a.fp) (slot r)) p)
    (valid : s.storage.valid p w false x) :
    ∃ t, Chain a env s (ptrReg r ++ memAddr ++ access w false) t ∧ t.reg 0 = x ∧
      t.storage = s.storage.after p w false x := by
  obtain ⟨u,k,e,m,_⟩ := userPtr a env s ha r p ptr
  obtain ⟨t,h,n,v⟩ := memory a env u (k.align ha) w false x hw (by rw [e,m]; exact valid) (by simp)
  exact ⟨t,k.append h,v rfl,by rw [n,e,m]⟩

theorem store (r b w : Nat) (hw : Width w) (p x : W)
    (ptr : QuietRead s (cell (s.reg a.fp) (slot r)) p)
    (src : QuietRead s (cell (s.reg a.fp) (slot b)) x)
    (valid : s.storage.valid p w true x) :
    ∃ t, Chain a env s (transfer (slot b) ++ ptrReg r ++ memAddr ++ access w true) t ∧
      t.storage = s.storage.after p w true x := by
  obtain ⟨v,l,y,m⟩ := transferSlot a env s ha _ x src
  obtain ⟨u,k,e,n,z⟩ := userPtr a env v (l.align ha) r p (by rw [l.fp]; exact ptr.transport m)
  obtain ⟨t,h,g,_⟩ := memory a env u (k.align (l.align ha)) w true x hw
    (by rw [e,n,m]; exact valid) (fun _ => z.trans y)
  rw [List.append_assoc (transfer _)]
  exact ⟨t,(l.append k).append h,by rw [g,e,n,m]⟩

theorem cast (d : Int) (x : W) (w : Nat) (sign : Bool) (hw : Width w)
    (valid : QuietRead s (cell (s.reg a.fp) d) x) :
    ∃ t, Chain a env s (readSlot d ++ if sign then norm w true else []) t ∧
      t.reg 0 = (if sign then sext (w*8) x else x) ∧ t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨u,k,e,r,m⟩ := read a env s ha d x valid
  cases sign with
  | false => simp only [Bool.false_eq_true,if_false,List.append_nil]; exact ⟨u,k,e,m,r⟩
  | true =>
    obtain ⟨v,l,f,n,z⟩ := extend a env u (k.align ha) w true hw
    exact ⟨v,k.append l,by simp [f,extendValue,e,Nat.mul_comm],n.trans m,z.trans r⟩

-- A signed shift keeps the count unsigned. Signed comparisons and division
-- sign-extend both inputs before placing them in RAX:RCX or X0:X1.
theorem pair_load (d b : Int) (x y : W) (w : Nat) (sign shift : Bool) (hw : Width w)
    (left : QuietRead s (cell (s.reg a.fp) d) x) (right : QuietRead s (cell (s.reg a.fp) b) y) :
    ∃ t, Chain a env s (two d b w sign shift) t ∧
      t.reg 0 = (if sign then sext (w*8) x else x) ∧
      t.reg 1 = (if sign && !shift then sext (w*8) y else y) ∧ t.storage = s.storage := by
  have second : ∃ u, Chain a env s
      (if sign && !shift then readSlot b ++ norm w true ++ keep else transfer b) u ∧
      u.reg 2 = (if sign && !shift then sext (w*8) y else y) ∧ u.storage = s.storage := by
    split
    · obtain ⟨u,k,e,m,_⟩ := cast a env s ha b y w true hw right
      obtain ⟨t,h,z,n⟩ := save a env u (k.align ha)
      exact ⟨t,k.append h,z.trans e,n.trans m⟩
    · exact transferSlot a env s ha b y right
  obtain ⟨u,h,e,m⟩ := second
  obtain ⟨v,k,f,n,z⟩ := cast a env u (h.align ha) d x w sign hw (by rw [h.fp]; exact left.transport m)
  obtain ⟨t,l,g,o,r⟩ := rhs a env v (k.align (h.align ha))
  unfold two
  rw [List.append_assoc _ (readSlot d)]
  exact ⟨t,(h.append k).append l,r.trans f,g.trans (z.trans e),o.trans (n.trans m)⟩

theorem writeReg_value (f : Func) (d : Nat) (hw : Width (f.reg d).width)
    (valid : ∀ v, s.storage.valid (cell (s.reg a.fp) (slot d)) 8 true v) :
    ∃ t, Chain a env s (writeReg f d) t ∧ t.storage =
      s.storage.after (cell (s.reg a.fp) (slot d)) 8 true (zext ((f.reg d).width*8) (s.reg 0)) := by
  obtain ⟨u,k,e,m,_⟩ := extend a env s ha _ false hw
  obtain ⟨t,l,n⟩ := write a env u (k.align ha) (slot d) (by rw [k.fp,m]; exact valid _)
  exact ⟨t,k.append l,by rw [n,k.fp,m,e]; simp [extendValue,Nat.mul_comm]⟩

end Seq
end Dual
