-- SPDX-License-Identifier: Apache-2.0
import CallTransfer
import PlanProof

namespace Dual

def laneOpX (r : Nat) (store : Bool) :=
  (if store then 0x488900 else 0x488b00) + (if r ≥ 8 then 0x40000 else 0) + r%8*8

def gpX (r : Nat) := r ∈ [0,1,2,6,7,8,9,11]

theorem lane_decode_X (r : Nat) (hr : gpX r) (store : Bool) :
    let n := laneOpX r store
    (x86 n).bytes = [byteAt n 2,byteAt n 1,n.toUInt8,0x90] ∧
    X64.Decodes [byteAt n 2,byteAt n 1,n.toUInt8] (.mem (!store) false 8 r 0) := by
  simp only [gpX,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases store <;> exact ⟨rfl,by intro; rfl⟩

theorem lane_X (env : Kernel) (s : State) (d : Int) (r : Nat) (hr : gpX r) (store : Bool) (x : W)
    (valid : s.storage.valid (cell (s.reg 5) d) 8 store x)
    (src : store = true → r ≠ 0 ∧ r ≠ 1 ∧ s.reg r = x) :
    ∃ t, Chain .amd64 env s (nativeLane false false r d store) t ∧
      t.storage = s.storage.after (cell (s.reg 5) d) 8 store x ∧ (store = false → t.reg r = x) ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ r → t.reg j = s.reg j := by
  obtain ⟨u,k,y,m,b⟩ := kx_value env s d
  let v := added u 0 5
  have l := add_X env u 0x48 1 0xe8 0 5 (by intro; rfl)
  let w := v.advance 3
  have p : w.reg 0 = cell (s.reg 5) d := by
    change u.reg 0 + u.reg 5 = _
    rw [y,b 5 (by decide) (by decide),BitVec.add_comm]; rfl
  have kept (j) (h0 : j ≠ 0) (h1 : j ≠ 1) : w.reg j = s.reg j := by
    simp [w,v,added,State.advance,h0,b j h0 h1]
  have st : w.storage = s.storage := m
  obtain ⟨t,e,pc,mem,reg,other⟩ := mem_effect w (w.reg 0) 8 store x r
    (by rw [p,st]; exact valid) (by
      intro h; obtain ⟨n,z,a⟩ := src h; exact (kept r n z).trans a)
  obtain ⟨eq,dec⟩ := lane_decode_X r hr store
  have g := x3_straight env v _ _ _ _ t dec e pc
  have same j h0 h1 ne := (other j ne).trans (kept j h0 h1)
  have f : 5 ≠ r ∧ 4 ≠ r := by simp [gpX] at hr; omega
  rw [p,st] at mem
  refine ⟨t.advance 1,⟨⟨44+(2+2),?_⟩,same 5 (by decide) (by decide) f.1,
    same 4 (by decide) (by decide) f.2⟩,mem,reg,same⟩
  change Straight _ _ _ (raw (kx d ++ [x86 0x4801e8,x86 (laneOpX r store)])) _
  rw [raw_append]
  have shape : raw [x86 0x4801e8,x86 (laneOpX r store)] = [0x48,1,0xe8,0x90] ++ (x86 (laneOpX r store)).bytes := by
    simp only [raw,List.flatMap_cons,List.flatMap_nil,List.append_nil]; rfl
  rw [shape,eq]
  exact k.append (l.append g)

def laneOpA (r : Nat) (store : Bool) := 0xf9000220 + (if store then 0 else 0x400000) + r

theorem lane_decode_A (r : Nat) (hr : r ≤ 8) (store : Bool) :
    let n := laneOpA r store
    A64.decodeWord n.toUInt8 (byteAt n 1) (byteAt n 2) (byteAt n 3) =
      some (.mem (!store) false 8 r 17) := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases store <;> rfl

theorem lane_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (d : Int) (r : Nat) (hr : r ≤ 8)
    (store : Bool) (x : W) (valid : s.storage.valid (cell (s.reg 29) d) 8 store x)
    (src : store = true → s.reg r = x) :
    ∃ t, Chain .arm64 env s (nativeLane true false r d store) t ∧
      t.storage = s.storage.after (cell (s.reg 29) d) 8 store x ∧ (store = false → t.reg r = x) ∧
      ∀ j, j ≠ 15 → j ≠ 16 → j ≠ 17 → j ≠ r → t.reg j = s.reg j := by
  obtain ⟨u,k,z,m,b⟩ := ka_value env s ha d 15 (by decide) (by decide)
  have ua : u.pc%4 = 0 := by have : u.pc = s.pc+32 := k.1; omega
  have l := arm_add env u ua 29 (.inr rfl)
  let v := ((wrapper u).advance 4).put 17 (u.reg 29+u.reg 15)
  have va : v.pc%4 = 0 := by change (u.pc+8)%4 = 0; omega
  let w := (wrapper v).advance 4
  have p : (wrapper v).reg 17 = cell (s.reg 29) d := by
    change u.reg 29+u.reg 15 = _
    rw [z,b 29 (by decide) (by decide)]; rfl
  have kept (j) (a : j ≠ 15) (c : j ≠ 16) (e : j ≠ 17) : w.reg j = s.reg j := by
    simp [w,v,wrapper,page,A64.adrp,A64.setRd,State.advance,c,e,b j a c]
  have st : w.storage = s.storage := m
  obtain ⟨t,e,pc,mem,reg,other⟩ := mem_effect w ((wrapper v).reg 17) 8 store x r
    (by rw [p,st]; exact valid) (fun h => (kept r (by omega) (by omega) (by omega)).trans (src h))
  have g := arm_straight env v va _ _ _ _ _ t (lane_decode_A r hr store) e pc
  rw [p,st] at mem
  have same j a c h ne := (other j ne).trans (kept j a c h)
  refine ⟨t,⟨⟨12,?_⟩,same 29 (by decide) (by decide) (by decide) (by omega),
    same 31 (by decide) (by decide) (by decide) (by omega)⟩,mem,reg,same⟩
  change Straight _ _ _ (raw (ka 15 d ++ [arm 0x8b0f03b1,arm (laneOpA r store)])) _
  rw [raw_append]
  exact k.append (l.append g)

end Dual
