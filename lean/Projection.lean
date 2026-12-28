-- SPDX-License-Identifier: Apache-2.0
import Exit
import Linkage

namespace Dual

def SafeX (ps : Code) := ∀ p ∈ ps, p.family = "X" → accepts [29,31] p = true

theorem project_other (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (ps : Code) (safe : a = .arm64 → SafeX ps) :
    ∃ t, Chain a env s (project (!a.arm) ps) t ∧ t.storage = s.storage ∧ t.flags = s.flags ∧
      ∀ r, (if a.arm then ∀ p ∈ project false ps, r ∉ incidental p else r ≠ 10) →
        t.reg r = s.reg r := by
  cases a with
  | amd64 =>
    obtain ⟨t,h,r,m,f⟩ := skip_flags_X env s (project true ps)
      (by intro p hp; exact beq_iff_eq.mp (List.mem_filter.mp hp).2)
    exact ⟨t,⟨⟨_,h⟩,r 5 (by decide),r 4 (by decide)⟩,m,f,r⟩
  | arm64 =>
    have ok : ∀ p ∈ project false ps, p.family = "X" ∧ accepts [29,31] p = true := by
      intro p hp
      have hx : p.family = "X" := beq_iff_eq.mp (List.mem_filter.mp hp).2
      exact ⟨hx,safe rfl p (List.mem_filter.mp hp).1 hx⟩
    obtain ⟨n,t,k,_,m,f,r⟩ := skip_flags_A env s ha _ _ ok
    have kept (j) (hj : j ∈ [29,31]) := r j (fun p hp hr => scratch_dead (ok p hp).2 j hr hj)
    exact ⟨t,⟨⟨n,k⟩,kept 29 (by decide),kept 31 (by decide)⟩,m,f,r⟩

def selectCode (a : ISA) (b : Bool) (ps : Code) := if b then project a.arm ps else ps

theorem select_append (a : ISA) (b : Bool) (ps qs : Code) :
    selectCode a b (ps ++ qs) = selectCode a b ps ++ selectCode a b qs := by
  cases b <;> simp [selectCode,project]

structure CodePath (a : ISA) (b : Bool) (env : Kernel) (s : State) (ps : Code) (t : State) : Prop
    extends Chain a env s (selectCode a b ps) t

namespace CodePath
variable {a : ISA} {b : Bool} {env : Kernel} {s u t : State} {ps qs : Code}

theorem append (h : CodePath a b env s ps u) (k : CodePath a b env u qs t) :
    CodePath a b env s (ps++qs) t := by
  constructor; rw [select_append]; exact h.toChain.append k.toChain

theorem nil (a : ISA) (b : Bool) (env : Kernel) (s : State) : CodePath a b env s [] s := by
  cases b <;> exact ⟨Chain.nil _ _ _⟩

end CodePath

namespace Projected

variable (a : ISA) (b : Bool) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
include ha

omit ha in
theorem select_kx (v : Int) : selectCode a true (kx v) = if a.arm then [] else kx v := by
  cases a
  · apply List.filter_eq_self.mpr
    intro p hp
    simp [kx] at hp
    rcases hp with rfl|rfl|rfl|⟨_,_,rfl|rfl⟩ <;> rfl
  · apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp [kx] at hp
    rcases hp with rfl|rfl|rfl|⟨_,_,rfl|rfl⟩ <;> exact Bool.false_ne_true

omit ha in
theorem select_ka (r : Nat) (v : Int) : selectCode a true (ka r v) = if a.arm then ka r v else [] := by
  cases a
  · apply List.filter_eq_nil_iff.mpr
    intro p hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    exact Bool.false_ne_true
  · apply List.filter_eq_self.mpr
    intro p hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    rfl

theorem const_keep (v : Int) : ∃ t, CodePath a b env s (constant v) t ∧
    t.reg 0 = word (residue v) ∧ t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  cases b
  · obtain ⟨t,k,r,m⟩ := Seq.literal a env s ha v
    exact ⟨t,⟨k⟩,r,m⟩
  have eq := select_append a true (kx v) (ka 0 v)
  rw [select_kx,select_ka] at eq
  cases a
  · obtain ⟨t,k,val,m,r⟩ := kx_value env s v
    have e : selectCode .amd64 true (constant v) = kx v := eq.trans (List.append_nil _)
    rw [← e] at k
    exact ⟨t,⟨⟨⟨_,k⟩,r 5 (by decide) (by decide),r 4 (by decide) (by decide)⟩⟩,val,m,r 2 (by decide) (by decide)⟩
  · obtain ⟨t,k,val,m,r⟩ := ka_value env s ha v 0 (by decide) (by decide)
    rw [← (show selectCode .arm64 true (constant v) = ka 0 v from eq)] at k
    exact ⟨t,⟨⟨⟨_,k⟩,r 29 (by decide) (by decide),r 31 (by decide) (by decide)⟩⟩,val,m,r 2 (by decide) (by decide)⟩

theorem const (v : Int) : ∃ t, CodePath a b env s (constant v) t ∧
    t.reg 0 = word (residue v) ∧ t.storage = s.storage := by
  obtain ⟨t,k,r,m,_⟩ := const_keep a b env s ha v
  exact ⟨t,k,r,m⟩

theorem addr (d : Int) : ∃ t, CodePath a b env s (frame d) t ∧
    t.reg a.tmp = cell (s.reg a.fp) d ∧ t.reg 2 = s.reg 2 ∧ t.storage = s.storage := by
  cases b
  · obtain ⟨t,k,r,m⟩ := Seq.addr a env s ha d
    exact ⟨t,⟨k⟩,r,m⟩
  have eq : selectCode a true (frame d) =
      (if a.arm then ka 15 d ++ [arm 0x8b0f03b1] else kx d ++ [x86 0x4989c3,x86 0x4901eb]) := by
    rw [frame,select_append,select_append,select_append,select_kx,select_ka]
    cases a
    · change ((kx d ++ _) ++ []) ++ [] = _
      rw [List.append_nil,List.append_nil]; rfl
    · rfl
  cases a
  · obtain ⟨u,k,v,m,r⟩ := kx_value env s d
    let w := (u.advance 4).put 11 (u.reg 0)
    have l := move_X env u 0x49 0x89 0xc3 0 11 (by intro; rfl)
    have g := add_X env w 0x49 1 0xeb 11 5 (by intro; rfl)
    refine ⟨added w 11 5,⟨⟨⟨48,by rw [eq,if_neg (by decide),raw_append]; exact k.append (l.append g)⟩,r 5 (by decide) (by decide),
      r 4 (by decide) (by decide)⟩⟩,?_,r 2 (by decide) (by decide),m⟩
    change u.reg 0 + u.reg 5 = _
    rw [v,r 5 (by decide) (by decide),BitVec.add_comm]; rfl
  · obtain ⟨u,k,v,m,r⟩ := ka_value env s ha d 15 (by decide) (by decide)
    have ua : u.pc%4 = 0 := by have : u.pc = s.pc+32 := k.1; omega
    have l := arm_add env u ua 29 (.inr rfl)
    refine ⟨((wrapper u).advance 4).put 17 (u.reg 29+u.reg 15),⟨⟨⟨10,by rw [eq,if_pos (by decide),raw_append]; exact k.append l⟩,r 29 (by decide) (by decide),r 31 (by decide) (by decide)⟩⟩,
      ?_,r 2 (by decide) (by decide),m⟩
    change u.reg 29 + u.reg 15 = _
    rw [v,r 29 (by decide) (by decide)]; rfl

theorem save :
    ∃ t, CodePath a b env s (keep) t ∧ t.reg 2 = s.reg 0 ∧ t.storage = s.storage := by
  cases b
  · obtain ⟨t,k,r⟩ := Seq.save a env s ha
    exact ⟨t,⟨k⟩,r⟩
  cases a with
  | amd64 =>
    have k := move_X env s 0x48 0x89 0xc2 0 2 (by intro; rfl)
    exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl⟩
  | arm64 =>
    have l := arm_straight env s ha 0xe2 0x03 0x00 0xaa (.mov 2 0)
      (((wrapper s).advance 4).put 2 (s.reg 0)) rfl rfl rfl
    exact ⟨_,⟨⟨⟨_,l⟩,rfl,rfl⟩⟩,rfl,rfl⟩

theorem rhs :
    ∃ t, CodePath a b env s ([x86 0x4889d1,arm 0xaa0203e1]) t ∧ t.reg 1 = s.reg 2 ∧ t.storage = s.storage ∧ t.reg 0 = s.reg 0 := by
  cases b
  · obtain ⟨t,k,r⟩ := Seq.rhs a env s ha
    exact ⟨t,⟨k⟩,r⟩
  cases a with
  | amd64 =>
    have k := move_X env s 0x48 0x89 0xd1 2 1 (by intro; rfl)
    exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl,rfl⟩
  | arm64 =>
    have l := arm_straight env s ha 0xe1 0x03 0x02 0xaa (.mov 1 2)
      (((wrapper s).advance 4).put 1 (s.reg 2)) rfl rfl rfl
    exact ⟨_,⟨⟨⟨_,l⟩,rfl,rfl⟩⟩,rfl,rfl,rfl⟩

theorem toValue :
    ∃ t, CodePath a b env s (toV) t ∧ t.reg 0 = s.reg a.tmp ∧ t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  cases b
  · obtain ⟨t,k,r⟩ := Seq.toValue a env s ha
    exact ⟨t,⟨k⟩,r⟩
  cases a with
  | amd64 =>
    have k := move_X env s 0x4c 0x89 0xd8 11 0 (by intro; rfl)
    exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl,rfl⟩
  | arm64 =>
    have l := arm_straight env s ha 0xe0 0x03 0x11 0xaa (.mov 0 17)
      (((wrapper s).advance 4).put 0 (s.reg 17)) rfl rfl rfl
    exact ⟨_,⟨⟨⟨_,l⟩,rfl,rfl⟩⟩,rfl,rfl,rfl⟩

theorem fromValue :
    ∃ t, CodePath a b env s (fromV) t ∧ t.reg a.tmp = s.reg 0 ∧ t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  cases b
  · obtain ⟨t,k,r⟩ := Seq.fromValue a env s ha
    exact ⟨t,⟨k⟩,r⟩
  cases a with
  | amd64 =>
    have k := move_X env s 0x49 0x89 0xc3 0 11 (by intro; rfl)
    exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl,rfl⟩
  | arm64 =>
    have l := arm_straight env s ha 0xf1 0x03 0x00 0xaa (.mov 17 0)
      (((wrapper s).advance 4).put 17 (s.reg 0)) rfl rfl rfl
    exact ⟨_,⟨⟨⟨_,l⟩,rfl,rfl⟩⟩,rfl,rfl,rfl⟩

theorem memPtr :
    ∃ t, CodePath a b env s (memAddr) t ∧ t.reg a.addr = s.reg a.tmp ∧ t.storage = s.storage ∧ t.reg 2 = s.reg 2 := by
  cases b
  · obtain ⟨t,k,r⟩ := Seq.memPtr a env s ha
    exact ⟨t,⟨k⟩,r⟩
  cases a with
  | amd64 =>
    have k := move_X env s 0x4c 0x89 0xd8 11 0 (by intro; rfl)
    exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl,rfl⟩
  | arm64 =>
    have l := arm_straight env s ha 0xe3 0x03 0x11 0xaa (.mov 3 17)
      (((wrapper s).advance 4).put 3 (s.reg 17)) rfl rfl rfl
    exact ⟨_,⟨⟨⟨_,l⟩,rfl,rfl⟩⟩,rfl,rfl,rfl⟩

theorem scalar (op : Scalar) :
    ∃ t, CodePath a b env s (alu op.name) t ∧ t.reg 0 = op.value (s.reg 0) (s.reg 1) ∧
      t.storage = s.storage := by
  cases b
  · obtain ⟨t,k,r⟩ := Seq.scalar a env s ha op
    exact ⟨t,⟨k⟩,r⟩
  cases a
  · obtain ⟨x,y,z,d,e,f,g,eq,hd⟩ := scalar_shape_X op
    obtain ⟨t,he,pc,hv,st,bp,sp⟩ := scalar_eval_X env s op
    have cut : raw (selectCode .amd64 true (alu op.name)) = (raw (alu op.name)).take 4 := by
      cases op <;> rfl
    refine ⟨t.advance 1,⟨⟨⟨2,?_⟩,bp,sp⟩⟩,hv,st⟩
    rw [cut,eq]
    exact x3_straight env s _ _ _ _ _ hd he pc
  · obtain ⟨x,y,d,e,f,g,eq,hd⟩ := scalar_shape_A op
    let t := ((wrapper s).advance 4).put 0 (op.value (s.reg 0) (s.reg 1))
    have cut : raw (selectCode .arm64 true (alu op.name)) = (raw (alu op.name)).drop 4 := by
      cases op <;> rfl
    refine ⟨t,⟨⟨⟨2,?_⟩,rfl,rfl⟩⟩,rfl,rfl⟩
    rw [cut,eq]
    exact arm_straight env s ha _ _ _ _ _ t hd (by cases op <;> rfl) rfl

theorem compare (op : Predicate) :
    ∃ t, CodePath a b env s (cmp op.name) t ∧ IR.compare op.name 64 (s.reg 0) (s.reg 1) =
      some (t.reg 0) ∧ t.storage = s.storage := by
  cases b
  · obtain ⟨t,k,r⟩ := Seq.compare a env s ha op
    exact ⟨t,⟨k⟩,r⟩
  cases a
  · obtain ⟨eq,hd⟩ := cmp_bytes_X op
    let u := {s.advance 3 with flags := subFlags (s.reg 0) (s.reg 1)}
    have k := x3_straight env s 0x48 0x39 0xc8 .cmp u (by intro; rfl) rfl rfl
    let c : UInt8 := if X64.condition u.flags op.xcc then 1 else 0
    let v := X64.putByte (u.advance 4) 0 c
    have l := x3_straight env (u.advance 1) 0x0f (setCode op) 0xc0 (.set op.xcc) v hd rfl rfl
    let z := (v.advance 4).put 0 (zext 8 (v.reg 0))
    have j := x3_straight env (v.advance 1) 0x0f 0xb6 0xc0 (.ext 8 false) z (by intro; rfl) rfl rfl
    have cut : raw (selectCode .amd64 true (cmp op.name)) = (raw (cmp op.name)).take 12 := by
      cases op <;> rfl
    refine ⟨z.advance 1,⟨⟨⟨6,by rw [cut,eq]; exact (k.append l).append j⟩,rfl,rfl⟩⟩,?_,rfl⟩
    rw [compare_flags_X]
    change some (if X64.condition u.flags op.xcc then (1 : W) else 0) = some (zext 8 (v.reg 0))
    unfold v
    rw [byte_low]
    unfold c
    split <;> rfl
  · obtain ⟨c,d,e,f,g,eq,hd⟩ := cmp_bytes_A op
    let flags := cmpFlagsA (s.reg 0) (s.reg 1)
    let z := {(wrapper s).advance 4 with flags}
    let t := ((wrapper z).advance 4).put 0 (if A64.condition flags op.acc then 1 else 0)
    have za : z.pc%4 = 0 := by change (s.pc+8)%4 = 0; omega
    have m := arm_straight env s ha 0x1f 0 1 0xeb .cmp z rfl rfl rfl
    have n := arm_straight env z za d e f g (.cset op.acc) t hd rfl rfl
    have cut : raw (selectCode .arm64 true (cmp op.name)) = (raw (cmp op.name)).drop 12 := by
      cases op <;> rfl
    exact ⟨t,⟨⟨⟨4,by rw [cut,eq]; exact m.append n⟩,rfl,rfl⟩⟩,compare_flags_A op _ _,rfl⟩

def pairCode : MemPair → Code
  | .load w => access w false
  | .store w => access w true
  | .slotRead => [x86 0x498b03,arm 0xf9400220]
  | .slotTransfer => [x86 0x498b13,arm 0xf9400222]
  | .slotWrite => [x86 0x498913,arm 0xf9000222]

omit ha in
theorem pair_bytes (op : MemPair) (hw : Width op.width) :
    raw (selectCode a b (pairCode op)) =
      if b then if a.arm then op.bytes.drop 4 else op.bytes.take 4 else op.bytes := by
  cases op <;> simp only [MemPair.width,Width,List.mem_cons,List.not_mem_nil,or_false] at hw
  all_goals try rcases hw with rfl|rfl|rfl|rfl
  all_goals cases b <;> cases a <;> rfl

def base (a : ISA) (op : MemPair) := if a.arm then op.baseA else op.baseX

theorem access_pair (op : MemPair) (v : W) (hw : Width op.width)
    (valid : s.storage.valid (s.reg (base a op)) op.width op.writing v)
    (src : op.writing = true → s.reg op.data = v) :
    ∃ t, CodePath a b env s (pairCode op) t ∧ memResult op s t (s.reg (base a op)) v := by
  suffices h : ∃ n t, Straight (a.machine env) n s (raw (selectCode a b (pairCode op))) t ∧
      memResult op s t (s.reg (base a op)) v by
    obtain ⟨n,t,k,m⟩ := h
    have r := m.2.2
    exact ⟨t,⟨⟨⟨n,k⟩,r a.fp (by cases a <;> cases op <;> simp [MemPair.data,ISA.fp,ISA.sp]) (by cases a <;> decide),
      r a.sp (by cases a <;> cases op <;> simp [MemPair.data,ISA.fp,ISA.sp]) (by cases a <;> decide)⟩⟩,m⟩
  rw [pair_bytes _ _ _ hw]
  cases b
  · cases a
    · obtain ⟨n,t,_,k,m⟩ := access_X env s op v hw valid src
      exact ⟨n,t,k,m⟩
    · obtain ⟨n,t,_,k,m⟩ := access_A env s ha op v hw valid src
      exact ⟨n,t,k,m⟩
  cases a
  · obtain ⟨x,y,z,d,e,f,g,eq,hd⟩ := mem_shape_X op hw
    obtain ⟨t,he,hp,st,reg,frame⟩ :=
      mem_effect (s.advance 3) (s.reg op.baseX) op.width op.writing v op.data valid src
    rw [eq]
    rcases hd with ⟨rfl,h⟩|h
    · exact ⟨_,t.advance 1,x2_fall env h he hp,st,reg,fun j hj _ => frame j hj⟩
    · exact ⟨_,t.advance 1,x3_straight env s _ _ _ _ _ h he hp,st,reg,fun j hj _ => frame j hj⟩
  · obtain ⟨x,y,z,d,e,f,g,eq,hd,_⟩ := mem_shape_A op hw
    let w := (wrapper s).advance 4
    have regs (j : Nat) (live : j ≠ 16) : w.reg j = s.reg j := by
      simp [w,wrapper,page,A64.adrp,A64.setRd,live,State.advance,State.put]
    have addr := regs op.baseA (by cases op <;> simp [MemPair.baseA])
    have input := regs op.data (by cases op <;> simp [MemPair.data])
    obtain ⟨t,he,hp,st,reg,frame⟩ :=
      mem_effect w (s.reg op.baseA) op.width op.writing v op.data valid (fun h => input.trans (src h))
    rw [eq]
    refine ⟨2,t,arm_straight env s ha d e f g _ _ hd ?_ hp,st,reg,fun j hj live =>
      (frame j hj).trans (regs j (by omega))⟩
    change w.memOp (!op.writing) false op.data (w.reg op.baseA) op.width = some t
    rw [addr,he]

theorem memory (w : Nat) (store : Bool) (v : W) (hw : Width w)
    (valid : s.storage.valid (s.reg a.addr) w store v) (src : store = true → s.reg 2 = v) :
    ∃ t, CodePath a b env s (access w store) t ∧
      t.storage = s.storage.after (s.reg a.addr) w store v ∧ (store = false → t.reg 0 = v) := by
  cases store
  · obtain ⟨t,k,m,r,_⟩ := access_pair a b env s ha (.load w) v hw
      (by cases a <;> exact valid) (by simp [MemPair.writing])
    exact ⟨t,k,by cases a <;> exact m,r⟩
  · obtain ⟨t,k,m,_⟩ := access_pair a b env s ha (.store w) v hw
      (by cases a <;> exact valid) src
    exact ⟨t,k,by cases a <;> exact m,by simp⟩

theorem read (d : Int) (v : W) (valid : QuietRead s (cell (s.reg a.fp) d) v) :
    ∃ t, CodePath a b env s (readSlot d) t ∧ t.reg 0 = v ∧ t.reg 2 = s.reg 2 ∧ t.storage = s.storage := by
  obtain ⟨u,k,p,r,m⟩ := addr a b env s ha d
  have ptr : u.reg (base a .slotRead) = cell (s.reg a.fp) d := by cases a <;> exact p
  obtain ⟨t,g,z,y,f⟩ := access_pair a b env u (k.align ha) .slotRead v (by decide)
    (by rw [ptr,m]; exact valid.1) (by simp [MemPair.writing])
  rw [ptr,m] at z
  exact ⟨t,k.append g,y rfl,(f 2 (by decide) (by decide)).trans r,z.trans valid.after⟩

theorem transferSlot (d : Int) (v : W) (valid : QuietRead s (cell (s.reg a.fp) d) v) :
    ∃ t, CodePath a b env s (transfer d) t ∧ t.reg 2 = v ∧ t.storage = s.storage := by
  obtain ⟨u,k,p,_,m⟩ := addr a b env s ha d
  have ptr : u.reg (base a .slotTransfer) = cell (s.reg a.fp) d := by cases a <;> exact p
  obtain ⟨t,g,z,y,_⟩ := access_pair a b env u (k.align ha) .slotTransfer v (by decide)
    (by rw [ptr,m]; exact valid.1) (by simp [MemPair.writing])
  rw [ptr,m] at z
  exact ⟨t,k.append g,y rfl,z.trans valid.after⟩

theorem write (d : Int) (valid : s.storage.valid (cell (s.reg a.fp) d) 8 true (s.reg 0)) :
    ∃ t, CodePath a b env s (writeSlot d) t ∧
      t.storage = s.storage.after (cell (s.reg a.fp) d) 8 true (s.reg 0) := by
  obtain ⟨u,k,r,m⟩ := save a b env s ha
  obtain ⟨v,l,p,y,n⟩ := addr a b env u (k.align ha) d
  rw [k.fp] at p
  have ptr : v.reg (base a .slotWrite) = cell (s.reg a.fp) d := by cases a <;> exact p
  obtain ⟨t,g,z,_⟩ := access_pair a b env v ((k.append l).align ha) .slotWrite (s.reg 0) (by decide)
    (by rw [ptr,n,m]; exact valid) (fun _ => y.trans r)
  exact ⟨t,(k.append l).append g,by rw [z,ptr,n,m]; rfl⟩

theorem pair (d e : Int) (x y : W) (left : QuietRead s (cell (s.reg a.fp) d) x)
    (right : QuietRead s (cell (s.reg a.fp) e) y) :
    ∃ t, CodePath a b env s (two d e) t ∧ t.reg 0 = x ∧ t.reg 1 = y ∧ t.storage = s.storage := by
  obtain ⟨u,k,r,m⟩ := transferSlot a b env s ha _ _ right
  obtain ⟨v,l,p,z,n⟩ := read a b env u (k.align ha) d x (by rw [k.fp]; exact left.transport m)
  obtain ⟨t,g,q,h,y⟩ := rhs a b env v ((k.append l).align ha)
  simp only [two,Bool.false_and,Bool.false_eq_true,if_false,List.append_nil]
  exact ⟨t,(k.append l).append g,y.trans p,q.trans (z.trans r),h.trans (n.trans m)⟩

end Projected
end Dual
