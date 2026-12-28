-- SPDX-License-Identifier: Apache-2.0
import Lanes
import ProjectSame

namespace Dual

abbrev V128 := BitVec 128

def Storage.vecValid (st : Storage) (p : W) (n : Nat) (store : Bool) (x : V128) :=
  p.toNat+n ≤ 2^64 ∧
  (∀ i < n, (if store then st.wr else st.rd) (p.toNat+i) = true) ∧
  (store = false → readLE st.mem p.toNat n = some x.toNat)

def Storage.vecAfter (st : Storage) (p : W) (n r : Nat) (store : Bool) (x : V128) : Storage :=
  let e := if store then Event.write p n (x.toNat%256^n) else Event.read p n x.toNat
  {st with
    mem := if store then writeLE st.mem p.toNat n x.toNat else st.mem,
    trace := if st.obs p.toNat then st.trace ++ [e] else st.trace,
    vec := if store then st.vec else fun j => if j == r then x else st.vec j}

theorem vec_effect (s : State) (p : W) (n r : Nat) (store : Bool) (x : V128)
    (valid : s.storage.vecValid p n store x) (src : store = true → s.vec r = x) :
    ∃ t, s.memOp (!store) true r p n = some t ∧ t.pc = s.pc ∧
      t.storage = s.storage.vecAfter p n r store x ∧ t.reg = s.reg := by
  obtain ⟨bound,perm,init⟩ := valid
  cases store with
  | false =>
    have ok : (List.range n).all (fun i => s.readable (p.toNat+i)) = true :=
      List.all_eq_true.mpr fun i hi => perm i (List.mem_range.mp hi)
    have read : readLE s.mem p.toNat n = some x.toNat := init rfl
    let t := {s.record p (.read p n x.toNat) with vec := fun j => if j == r then x else s.vec j}
    refine ⟨t,?_,?_,?_,?_⟩
    all_goals cases h : s.observable p.toNat <;>
      simp [State.memOp,State.load,guard,bound,ok,read,t,State.storage,Storage.vecAfter,State.record,h]
  | true =>
    have ok : (List.range n).all (fun i => s.writable (p.toNat+i)) = true :=
      List.all_eq_true.mpr fun i hi => perm i (List.mem_range.mp hi)
    let t := {s.record p (.write p n (x.toNat%256^n)) with mem := writeLE s.mem p.toNat n x.toNat}
    refine ⟨t,?_,?_,?_,?_⟩
    all_goals cases h : s.observable p.toNat <;>
      simp [State.memOp,State.store,guard,bound,ok,src,t,State.storage,Storage.vecAfter,State.record,h]

def xmmPacket (n r : Nat) (store : Bool) :=
  if n = 8 then Packet.f2 (if store then 0x11 else 0x10) (r*8).toUInt8
  else Packet.x3 0x0f (if store then 0x11 else 0x10) (r*8).toUInt8

def xmmCode (n r : Nat) (d : Int) (store : Bool) :=
  kx d ++ [x86 0x4801e8,xmmPacket n r store]

def simdWord (n r : Nat) (store : Bool) :=
  (if n = 4 then 0xbd000220 else if n = 8 then 0xfd000220 else 0x3d800220) +
    (if store then 0 else 0x400000) + r

def simdCode (n r : Nat) (d : Int) (store : Bool) :=
  ka 15 d ++ [arm 0x8b0f03b1,arm (simdWord n r store)]

theorem vec_reg {r : Nat} (hr : r < 8) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega

theorem xmm_decode {n r : Nat} (hn : n = 8 ∨ n = 16) (hr : r < 8) (store : Bool) :
    (xmmPacket n r store).family = "X" ∧
    X64.Decodes (payload (xmmPacket n r store)) (.mem (!store) true n r 0) := by
  rcases hn with rfl|rfl <;> rcases vec_reg hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases store <;> exact ⟨rfl,by intro; rfl⟩

theorem simd_decode {n r : Nat} (hn : n = 4 ∨ n = 8 ∨ n = 16) (hr : r < 8) (store : Bool) :
    let w := simdWord n r store
    A64.decodeWord w.toUInt8 (byteAt w 1) (byteAt w 2) (byteAt w 3) =
      some (.mem (!store) true n r 17) := by
  rcases hn with rfl|rfl|rfl <;> rcases vec_reg hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases store <;> rfl

theorem xmm_run (env : Kernel) (s : State) (ha : s.pc%4 = 0) (d : Int) {n r : Nat}
    (hn : n = 8 ∨ n = 16) (hr : r < 8) (store : Bool) (x : V128)
    (valid : s.storage.vecValid (cell (s.reg 5) d) n store x)
    (src : store = true → s.vec r = x) :
    ∃ t, Chain .amd64 env s (xmmCode n r d store) t ∧
      t.storage = s.storage.vecAfter (cell (s.reg 5) d) n r store x ∧
      ∀ j, j ≠ 0 → j ≠ 1 → t.reg j = s.reg j := by
  obtain ⟨u,k,y,m,b⟩ := kx_value env s d
  let v := added u 0 5
  have l := add_X env u 0x48 1 0xe8 0 5 (by intro; rfl)
  let op := xmmPacket n r store
  let w := (v.advance (xPadding op)).advance (payload op).length
  have p : w.reg 0 = cell (s.reg 5) d := by
    change u.reg 0 + u.reg 5 = _
    rw [y,b 5 (by decide) (by decide),BitVec.add_comm]; rfl
  have st : w.storage = s.storage := m
  obtain ⟨t,e,pc,mem,reg⟩ := vec_effect w (w.reg 0) n r store x
    (by rw [p,st]; exact valid) (fun h => (congrFun (congrArg Storage.vec st) r).trans (src h))
  obtain ⟨family,dec⟩ := xmm_decode hn hr store
  have step : PayloadStep env .amd64 op v (t.advance 1) := .x family dec e pc
  have al : v.pc%4 = 0 := by
    have ku : u.pc = s.pc + (raw (kx d)).length := k.1
    have := raw_aligned (kx d)
    change (u.pc+4)%4 = 0; omega
  obtain ⟨count,g⟩ := step.straight al
  have same (j) (h0 : j ≠ 0) (h1 : j ≠ 1) : (t.advance 1).reg j = s.reg j := by
    change t.reg j = _
    rw [reg]
    simp [w,v,added,State.advance,h0,b j h0 h1]
  rw [p,st] at mem
  refine ⟨t.advance 1,⟨⟨44+(2+count),?_⟩,same 5 (by decide) (by decide),
    same 4 (by decide) (by decide)⟩,mem,same⟩
  rw [xmmCode,raw_append,show raw [x86 0x4801e8,xmmPacket n r store] =
    [0x48,1,0xe8,0x90] ++ op.bytes by
      simp only [raw,List.flatMap_cons,List.flatMap_nil,List.append_nil]; rfl]
  exact k.append (l.append g)

theorem simd_run (env : Kernel) (s : State) (ha : s.pc%4 = 0) (d : Int) {n r : Nat}
    (hn : n = 4 ∨ n = 8 ∨ n = 16) (hr : r < 8) (store : Bool) (x : V128)
    (valid : s.storage.vecValid (cell (s.reg 29) d) n store x)
    (src : store = true → s.vec r = x) :
    ∃ t, Chain .arm64 env s (simdCode n r d store) t ∧
      t.storage = s.storage.vecAfter (cell (s.reg 29) d) n r store x ∧
      ∀ j, j ≠ 15 → j ≠ 16 → j ≠ 17 → t.reg j = s.reg j := by
  obtain ⟨u,k,z,m,b⟩ := ka_value env s ha d 15 (by decide) (by decide)
  have ua : u.pc%4 = 0 := by have : u.pc = s.pc+32 := k.1; omega
  have l := arm_add env u ua 29 (.inr rfl)
  let v := ((wrapper u).advance 4).put 17 (u.reg 29+u.reg 15)
  have va : v.pc%4 = 0 := by change (u.pc+8)%4 = 0; omega
  let w := (wrapper v).advance 4
  have p : (wrapper v).reg 17 = cell (s.reg 29) d := by
    change u.reg 29+u.reg 15 = _
    rw [z,b 29 (by decide) (by decide)]; rfl
  have st : w.storage = s.storage := m
  obtain ⟨t,e,pc,mem,reg⟩ := vec_effect w ((wrapper v).reg 17) n r store x
    (by rw [p,st]; exact valid) (fun h => (congrFun (congrArg Storage.vec st) r).trans (src h))
  have g := arm_straight env v va _ _ _ _ _ t (simd_decode hn hr store) e pc
  have same (j) (a : j ≠ 15) (c : j ≠ 16) (f : j ≠ 17) : t.reg j = s.reg j := by
    rw [reg]
    simp [w,v,wrapper,page,A64.adrp,A64.setRd,State.advance,c,f,b j a c]
  rw [p,st] at mem
  refine ⟨t,⟨⟨12,?_⟩,same 29 (by decide) (by decide) (by decide),
    same 31 (by decide) (by decide) (by decide)⟩,mem,same⟩
  rw [simdCode,raw_append]
  exact k.append (l.append g)

theorem xmm_native {r : Nat} (hr : r < 8) (d : Int) (store : Bool) :
    xmmCode 16 r d store = nativeLane false true r d store := by
  rcases vec_reg hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases store <;> rfl

theorem simd_native (r : Nat) (d : Int) (store : Bool) :
    simdCode 16 r d store = nativeLane true true r d store := by rfl

end Dual
