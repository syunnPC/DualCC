-- SPDX-License-Identifier: Apache-2.0
import VectorLanes
import Marshal

namespace Dual

def Storage.plain (st : Storage) := {st with vec := fun _ => 0}

namespace RegCell

def width (c : RegCell) := if c.vec then 16 else 8

def value (c : RegCell) (s : State) := if c.vec then (s.vec c.reg).toNat else (s.reg c.reg).toNat

def valid (c : RegCell) (a : ISA) : Prop :=
  if c.vec then c.reg < 8 else if a.arm then c.reg ≤ 8 else gpX c.reg

def stable (c : RegCell) (a : ISA) : Prop :=
  c.vec = true ∨ (if a.arm then c.reg ≠ 15 ∧ c.reg ≠ 16 ∧ c.reg ≠ 17 else c.reg ≠ 0 ∧ c.reg ≠ 1)

def other (c d : RegCell) := c.vec ≠ d.vec ∨ c.reg ≠ d.reg

def read (c : RegCell) (fp : W) (m : Memory) := readLE m (cell fp c.off).toNat c.width

def store (fp : W) (s : State) (m : Memory) (c : RegCell) :=
  writeLE m (cell fp c.off).toNat c.width (c.value s)

def Access (a : ISA) (fp : W) (st : Storage) (wr : Bool) (c : RegCell) :=
  c.valid a ∧ Span st (cell fp c.off) c.width wr ∧
  (if wr then c.stable a else (c.read fp st.mem).isSome = true)

theorem Access.transport {a fp st st' wr c} (h : Access a fp st wr c)
    (rd : st'.rd = st.rd) (write : st'.wr = st.wr) (obs : st'.obs = st.obs)
    (mem : wr = false → st'.mem = st.mem) : Access a fp st' wr c := by
  obtain ⟨v,⟨b,p,q⟩,init⟩ := h
  refine ⟨v,⟨b,by rw [rd,write]; exact p,by rw [obs]; exact q⟩,?_⟩
  cases wr with
  | true => exact init
  | false => rw [mem rfl]; exact init

theorem load_one (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (c : RegCell)
    (access : Access a (s.reg a.fp) s.storage false c) :
    ∃ t, Chain a env s (nativeLane a.arm c.vec c.reg c.off false) t ∧
      t.storage.plain = s.storage.plain ∧ c.read (s.reg a.fp) s.mem = some (c.value t) ∧
      ∀ j : RegCell, j.stable a → j.other c → j.value t = j.value s := by
  obtain ⟨vec,r,d⟩ := c
  obtain ⟨vr,span,init⟩ := access
  obtain ⟨v,read⟩ := Option.isSome_iff_exists.mp init
  have quiet := span.silent 0 (by cases vec <;> simp [width])
  rw [Nat.add_zero] at quiet
  cases vec with
  | false =>
    have eq : (word v).toNat = v := Nat.mod_eq_of_lt (show v < 2^64 from readLE_bound read)
    have rd : s.storage.valid (cell (s.reg a.fp) d) 8 false (word v) :=
      ⟨span.size,span.perm,fun _ => by rw [eq]; exact read⟩
    have after : s.storage.after (cell (s.reg a.fp) d) 8 false (word v) = s.storage := by
      simp [Storage.after,quiet]
    have go : ∃ t, Chain a env s (nativeLane a.arm false r d false) t ∧ t.storage = s.storage ∧
        t.reg r = word v ∧ ∀ j, (RegCell.mk false j 0).stable a → j ≠ r → t.reg j = s.reg j := by
      cases a with
      | amd64 =>
        obtain ⟨t,k,m,z,rest⟩ := lane_X env s d r vr false _ rd (by simp)
        exact ⟨t,k,m.trans after,z rfl,fun j h => rest j (h.resolve_left (by simp)).1
          (h.resolve_left (by simp)).2⟩
      | arm64 =>
        obtain ⟨t,k,m,z,rest⟩ := lane_A env s ha d r vr false _ rd (by simp)
        exact ⟨t,k,m.trans after,z rfl,fun j h => rest j (h.resolve_left (by simp)).1
          (h.resolve_left (by simp)).2.1 (h.resolve_left (by simp)).2.2⟩
    obtain ⟨t,k,st,val,rest⟩ := go
    refine ⟨t,k,congrArg Storage.plain st,?_,?_⟩
    · change _ = some (t.reg r).toNat
      rw [val,eq]; exact read
    · rintro ⟨b,j,o⟩ stable ne
      cases b
      · exact congrArg BitVec.toNat (rest j stable (ne.resolve_left (by simp)))
      · exact congrArg BitVec.toNat (congrFun (congrArg Storage.vec st) j)
  | true =>
    have eq : (BitVec.ofNat 128 v).toNat = v := Nat.mod_eq_of_lt (show v < 2^128 from readLE_bound read)
    have rd : s.storage.vecValid (cell (s.reg a.fp) d) 16 false (BitVec.ofNat 128 v) :=
      ⟨span.size,span.perm,fun _ => by rw [eq]; exact read⟩
    have go : ∃ t, Chain a env s (nativeLane a.arm true r d false) t ∧
        t.storage = s.storage.vecAfter (cell (s.reg a.fp) d) 16 r false (BitVec.ofNat 128 v) ∧
        ∀ j, (RegCell.mk false j 0).stable a → t.reg j = s.reg j := by
      cases a with
      | amd64 =>
        obtain ⟨t,k,m,rest⟩ := xmm_run env s ha d (.inr rfl) vr false _ rd (by simp)
        rw [xmm_native vr] at k
        exact ⟨t,k,m,fun j h => rest j (h.resolve_left (by simp)).1 (h.resolve_left (by simp)).2⟩
      | arm64 =>
        obtain ⟨t,k,m,rest⟩ := simd_run env s ha d (.inr (.inr rfl)) vr false _ rd (by simp)
        exact ⟨t,k,m,fun j h => rest j (h.resolve_left (by simp)).1
          (h.resolve_left (by simp)).2.1 (h.resolve_left (by simp)).2.2⟩
    obtain ⟨t,k,st,rest⟩ := go
    have vreg (j : Nat) : t.vec j = if j == r then BitVec.ofNat 128 v else s.vec j :=
      congrFun (congrArg Storage.vec st) j
    refine ⟨t,k,?_,?_,?_⟩
    · rw [st]; simp [Storage.plain,Storage.vecAfter,quiet]
    · change _ = some (t.vec r).toNat
      rw [vreg,if_pos (by simp),eq]; exact read
    · rintro ⟨b,j,o⟩ stable ne
      cases b
      · exact congrArg BitVec.toNat (rest j stable)
      · have nj : j ≠ r := ne.resolve_left (by simp)
        change (t.vec j).toNat = _
        rw [vreg,if_neg (by simp [nj])]; rfl

end RegCell
end Dual

namespace Dual.RegCell

def Ordered (a : ISA) (cs : List RegCell) := cs.Pairwise fun c d => c.stable a ∧ c.other d

theorem load_list (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (cs : List RegCell)
    (order : Ordered a cs) (access : ∀ c ∈ cs, Access a (s.reg a.fp) s.storage false c) :
    ∃ t, Chain a env s (regCode a.arm false cs) t ∧ t.storage.plain = s.storage.plain ∧
      (∀ c ∈ cs, c.read (s.reg a.fp) s.mem = some (c.value t)) ∧
      ∀ j : RegCell, (∀ c ∈ cs, j.stable a ∧ j.other c) → j.value t = j.value s := by
  induction cs generalizing s with
  | nil => exact ⟨s,.nil _ _ _,rfl,by simp,fun _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨u,k,st,val,rest⟩ := load_one a env s ha c (access c (by simp))
    have mem : u.mem = s.mem := congrArg Storage.mem st
    obtain ⟨t,g,z,out,kept⟩ := ih u (k.align ha) tail (by
      intro j hj
      rw [k.fp]
      exact (access j (by simp [hj])).transport (by have := congrArg Storage.rd st; exact this) (by have := congrArg Storage.wr st; exact this)
        (by have := congrArg Storage.obs st; exact this) (fun _ => mem))
    rw [k.fp,mem] at out
    refine ⟨t,k.append g,z.trans st,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · rw [kept j head]; exact val
      · exact out j h
    · intro j hj
      obtain ⟨safe,ne⟩ := hj c (by simp)
      exact (kept j (fun x hx => hj x (by simp [hx]))).trans (rest _ safe ne)

theorem store_one (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (c : RegCell)
    (access : Access a (s.reg a.fp) s.storage true c) :
    ∃ t, Chain a env s (nativeLane a.arm c.vec c.reg c.off true) t ∧
      t.storage = {s.storage with mem := store (s.reg a.fp) s s.mem c} ∧
      ∀ j : RegCell, j.stable a → j.other c → j.value t = j.value s := by
  obtain ⟨vec,r,d⟩ := c
  obtain ⟨vr,span,stable⟩ := access
  have quiet := span.silent 0 (by cases vec <;> simp [width])
  rw [Nat.add_zero] at quiet
  cases vec with
  | false =>
    have wr : s.storage.valid (cell (s.reg a.fp) d) 8 true (s.reg r) :=
      ⟨span.size,span.perm,by simp⟩
    have go : ∃ t, Chain a env s (nativeLane a.arm false r d true) t ∧
        t.storage = s.storage.after (cell (s.reg a.fp) d) 8 true (s.reg r) ∧
        ∀ j, (RegCell.mk false j 0).stable a → j ≠ r → t.reg j = s.reg j := by
      cases a with
      | amd64 =>
        have safe : r ≠ 0 ∧ r ≠ 1 := by simpa [RegCell.stable,ISA.arm] using stable
        obtain ⟨t,k,m,_,rest⟩ := lane_X env s d r vr true _ wr (fun _ => ⟨safe.1,safe.2,rfl⟩)
        exact ⟨t,k,m,fun j h => rest j (h.resolve_left (by simp)).1 (h.resolve_left (by simp)).2⟩
      | arm64 =>
        obtain ⟨t,k,m,_,rest⟩ := lane_A env s ha d r vr true _ wr (fun _ => rfl)
        exact ⟨t,k,m,fun j h => rest j (h.resolve_left (by simp)).1
          (h.resolve_left (by simp)).2.1 (h.resolve_left (by simp)).2.2⟩
    obtain ⟨t,k,st,rest⟩ := go
    refine ⟨t,k,?_,?_⟩
    · rw [st]; simp only [Storage.after,quiet,if_true,Bool.false_eq_true,if_false]; rfl
    · rintro ⟨b,j,o⟩ h ne
      cases b
      · exact congrArg BitVec.toNat (rest j h (ne.resolve_left (by simp)))
      · exact congrArg BitVec.toNat (congrFun (congrArg Storage.vec st) j)
  | true =>
    have wr : s.storage.vecValid (cell (s.reg a.fp) d) 16 true (s.vec r) :=
      ⟨span.size,span.perm,by simp⟩
    have go : ∃ t, Chain a env s (nativeLane a.arm true r d true) t ∧
        t.storage = s.storage.vecAfter (cell (s.reg a.fp) d) 16 r true (s.vec r) ∧
        ∀ j, (RegCell.mk false j 0).stable a → t.reg j = s.reg j := by
      cases a with
      | amd64 =>
        obtain ⟨t,k,m,rest⟩ := xmm_run env s ha d (.inr rfl) vr true _ wr (fun _ => rfl)
        rw [xmm_native vr] at k
        exact ⟨t,k,m,fun j h => rest j (h.resolve_left (by simp)).1 (h.resolve_left (by simp)).2⟩
      | arm64 =>
        obtain ⟨t,k,m,rest⟩ := simd_run env s ha d (.inr (.inr rfl)) vr true _ wr (fun _ => rfl)
        exact ⟨t,k,m,fun j h => rest j (h.resolve_left (by simp)).1
          (h.resolve_left (by simp)).2.1 (h.resolve_left (by simp)).2.2⟩
    obtain ⟨t,k,st,rest⟩ := go
    refine ⟨t,k,?_,?_⟩
    · rw [st]; simp only [Storage.vecAfter,quiet,if_true,Bool.false_eq_true,if_false]; rfl
    · rintro ⟨b,j,o⟩ h _
      cases b
      · exact congrArg BitVec.toNat (rest j h)
      · exact congrArg BitVec.toNat (congrFun (congrArg Storage.vec st) j)

theorem fold_same {α β : Type} {xs : List α} {f g : β → α → β} (m : β)
    (h : ∀ j ∈ xs, ∀ acc, f acc j = g acc j) : xs.foldl f m = xs.foldl g m := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,h x (by simp)]
    exact ih _ (fun j hj => h j (by simp [hj]))

theorem store_list (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (cs : List RegCell)
    (distinct : cs.Pairwise other) (access : ∀ c ∈ cs, Access a (s.reg a.fp) s.storage true c) :
    ∃ t, Chain a env s (regCode a.arm true cs) t ∧
      t.storage = {s.storage with mem := cs.foldl (store (s.reg a.fp) s) s.mem} := by
  induction cs generalizing s with
  | nil => exact ⟨s,.nil _ _ _,rfl⟩
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp distinct
    obtain ⟨u,k,st,rest⟩ := store_one a env s ha c (access c (by simp))
    obtain ⟨t,g,z⟩ := ih u (k.align ha) tail (by
      intro j hj
      rw [k.fp]
      exact (access j (by simp [hj])).transport (by have := congrArg Storage.rd st; exact this) (by have := congrArg Storage.wr st; exact this)
        (by have := congrArg Storage.obs st; exact this) (by simp))
    have mem : u.mem = store (s.reg a.fp) s s.mem c := congrArg Storage.mem st
    have eq (m : Memory) : cs.foldl (store (s.reg a.fp) u) m = cs.foldl (store (s.reg a.fp) s) m := by
      apply fold_same
      intro j hj acc
      have safe : j.stable a := (access j (by simp [hj])).2.2
      have ne : j.other c := by
        rcases head j hj with neq|neq
        · exact .inl (Ne.symm neq)
        · exact .inr (Ne.symm neq)
      simp only [store,rest j safe ne]
    refine ⟨t,k.append g,?_⟩
    rw [z,k.fp,mem,eq,st]; rfl

end Dual.RegCell

namespace Dual

theorem al_run (env : Kernel) (s : State) (n : Nat) (bound : n ≤ 8) :
    ∃ t, Chain .amd64 env s [x86 0x31c0,x86 (0xb000+n)] t ∧
      t.reg 0 = word n ∧ t.storage = s.storage ∧ ∀ j ≠ 0, t.reg j = s.reg j := by
  let t := {((s.advance 3).put 0 0) with flags := resultFlags 0}
  have e : X64.eval env (.bin 0x31 0 0) (s.advance 3) = some t := by simp [X64.eval,t]
  have h := x2_fall env (a := 0x31) (b := 0xc0) (by intro; rfl) e rfl
  let u := X64.putByte (t.advance 4) 0 n.toUInt8
  have k := x2_fall env (s := t.advance 1) (a := 0xb0) (b := n.toUInt8) (t := u)
    (op := .mov8 0 n.toUInt8) (by intro; rfl) rfl rfl
  have shape : x86 (0xb000+n) = .x2 0xb0 n.toUInt8 := by
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [shape]
  refine ⟨u.advance 1,⟨⟨6,h.append k⟩,rfl,rfl⟩,?_,rfl,?_⟩
  · simp [u,t,X64.putByte,State.advance,Nat.toUInt8,UInt8.toNat_ofNat',Nat.mod_eq_of_lt
      (show n < 256 by omega)]
  · intro j hj
    simp [u,t,X64.putByte,State.advance,hj]

theorem registers_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (p : Plan) (i : Ins)
    (profile : p.cur.arm = a.arm) (order : RegCell.Ordered a (registerCells p i))
    (access : ∀ c ∈ registerCells p i, RegCell.Access a (s.reg a.fp) s.storage false c)
    (count : !p.cur.arm && !p.cur.win && p.cur.variadic → p.cur.fp ≤ 8)
    (reserve : a = .amd64 → ∀ c ∈ registerCells p i, c.vec = false → c.reg ≠ 0) :
    ∃ t, Chain a env s (registers p i) t ∧ t.storage.plain = s.storage.plain ∧
      (∀ c ∈ registerCells p i, c.read (s.reg a.fp) s.mem = some (c.value t)) ∧
      (!p.cur.arm && !p.cur.win && p.cur.variadic → t.reg 0 = word p.cur.fp) := by
  obtain ⟨u,k,st,vals,_⟩ := RegCell.load_list a env s ha _ order access
  rw [← profile] at k
  by_cases h : (!p.cur.arm && !p.cur.win && p.cur.variadic) = true
  · have arch : a = .amd64 := by cases a <;> simp_all [ISA.arm]
    subst a
    obtain ⟨t,g,al,m,rest⟩ := al_run env u p.cur.fp (count h)
    refine ⟨t,by simp only [registers,h,if_true]; exact k.append g,
      (congrArg Storage.plain m).trans st,?_,fun _ => al⟩
    intro c hc
    rw [vals c hc]
    cases b : c.vec
    · simp only [RegCell.value,b,Bool.false_eq_true,if_false,rest c.reg (reserve rfl c hc b)]
    · have vec : t.vec = u.vec := congrArg Storage.vec m
      simp only [RegCell.value,b,if_true,vec]
  · refine ⟨u,?_,st,vals,fun hh => False.elim (h hh)⟩
    simp only [registers,if_neg h,List.append_nil]; exact k

theorem spill_distinct (s : Cursor) : (spillCells s).Pairwise RegCell.other := by
  obtain ⟨win,arm,v,gp,fp,stack⟩ := s
  change (spillCells ⟨win,arm,false,0,0,0⟩).Pairwise RegCell.other
  cases win <;> cases arm <;> unfold RegCell.other <;> decide

theorem spill_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (c : Cursor) (profile : c.arm = a.arm)
    (access : ∀ j ∈ spillCells c, RegCell.Access a (s.reg a.fp) s.storage true j) :
    ∃ t, Chain a env s (spill c) t ∧
      t.storage = {s.storage with mem := (spillCells c).foldl (RegCell.store (s.reg a.fp) s) s.mem} := by
  rw [spill,profile]; exact RegCell.store_list a env s ha _ (spill_distinct c) access

theorem reg_project (arm store : Bool) (cs : List RegCell) :
    project arm (regCode arm store cs) = regCode arm store cs := by
  apply List.filter_eq_self.mpr
  intro p hp
  obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp hp
  cases arm with
  | false =>
    simp [nativeLane,kx] at mem
    have hx (n : Nat) : (x86 n).family = "X" := by unfold x86; split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
    rcases mem with rfl|rfl|rfl|⟨_,_,rfl|rfl⟩|rfl|rfl <;> first | rfl | exact beq_iff_eq.mpr (hx _)
  | true =>
    simp [nativeLane,ka] at mem
    rcases mem with ⟨_,_,rfl⟩|rfl|rfl <;> rfl

end Dual
