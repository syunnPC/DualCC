-- SPDX-License-Identifier: Apache-2.0
import RuntimeMem
import Relation

namespace Dual.Runtime

-- Registers 0 and 1 hold the current destination and source addresses.
-- Register 2 holds the fill byte or the result of the byte load.
def byteFrame (q : IR.Config) (m : Memory) (d s : Nat) (v : UInt8) :=
  IR.update (IR.update (IR.update {q with memory := m} 0 (word d)) 1 (word s)) 2 (word v.toNat)

def loadByte : Ins := {tag := .load,d := 2,a := 1,b := 1}
def storeByte : Ins := {tag := .store,a := 0,b := 2,imm := 1}

structure ByteCode where
  m : Module
  w : IR.World
  f : Func
  q : IR.Config
  width : f.reg 2 = .i8

def ByteCode.transfer (c : ByteCode) (m : Memory) (d : Nat) (src : Option Nat) (v : UInt8) :
    Option Memory := do
  let q := byteFrame c.q m d (src.getD 0) v
  let t ← if src.isSome then IR.evaluate c.m c.w q c.f loadByte else some q
  let u ← IR.evaluate c.m c.w t c.f storeByte
  return u.memory

def ByteCode.access (c : ByteCode) (p : Nat) (write : Bool) :=
  p < 2^64 ∧ ∀ t, c.w.accessible t (word p) 1 write = true

theorem byte_word (b : UInt8) : (word b.toNat).toNat = b.toNat :=
  Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)

theorem byte_store (m : Memory) (d : Nat) (v : UInt8) :
    writeLE m d 1 v.toNat = put m d (some v) := by
  funext p
  by_cases eq : p = d
  · subst p; simp [writeLE,put]
  · rw [put,if_neg eq,writeLE,if_neg (by omega)]

theorem ByteCode.store {c : ByteCode} {t : IR.Config} {d : Nat} {v : UInt8}
    (hd : c.access d true) (ptr : t.active.values 0 = some (word d))
    (val : t.active.values 2 = some (word v.toNat)) :
    IR.evaluate c.m c.w t c.f storeByte =
      some {(nextIR t) with memory := put t.memory d (some v)} := by
  have addr : (word d).toNat = d := Nat.mod_eq_of_lt hd.1
  have safe : d+1 ≤ 2^64 := hd.1
  simp only [storeByte,IR.evaluate,Ins.operands,Ins.helper,List.mapM_cons,List.mapM_nil,ptr,val,
    bind,Option.bind,c.width,Ty.width,addr,Nat.mod_one,beq_self_eq_true,hd.2,byte_word,
    safe,decide_true,Bool.and_self,byte_store]
  rfl

theorem ByteCode.load {c : ByteCode} {t : IR.Config} {s : Nat} {v : UInt8}
    (hs : c.access s false) (ptr : t.active.values 1 = some (word s))
    (val : t.memory s = some v) :
    IR.evaluate c.m c.w t c.f loadByte =
      some (IR.update (nextIR t) 2 (word v.toNat)) := by
  have addr : (word s).toNat = s := Nat.mod_eq_of_lt hs.1
  have safe : s+1 ≤ 2^64 := hs.1
  have read : readLE t.memory s 1 = some v.toNat := by simp [readLE,val]
  simp only [loadByte,IR.evaluate,Ins.operands,Ins.helper,List.mapM_cons,List.mapM_nil,ptr,
    bind,Option.bind,c.width,Ty.width,addr,Nat.mod_one,beq_self_eq_true,hs.2,read,
    safe,decide_true,Bool.and_self]
  rfl

theorem transfer_move {c : ByteCode} {m : Memory} {d s : Nat} (v : UInt8)
    (hd : c.access d true) (hs : c.access s false) (init : m s = some v) :
    c.transfer m d (some s) 0 = some (put m d (m s)) := by
  let q := byteFrame c.q m d s 0
  have load := ByteCode.load (t := q) hs (by rfl) init
  have store := ByteCode.store (t := IR.update (nextIR q) 2 (word v.toNat)) (v := v) hd rfl rfl
  unfold q at load store
  simp only [ByteCode.transfer,Option.isSome,Option.getD,if_true,load,bind,Option.bind,store,init]
  rfl

theorem transfer_fill {c : ByteCode} {m : Memory} {d : Nat} (v : UInt8)
    (hd : c.access d true) :
    c.transfer m d none v = some (put m d (some v)) := by
  have store := ByteCode.store (t := byteFrame c.q m d 0 v) (v := v) hd rfl rfl
  simp only [ByteCode.transfer,Option.isSome,Option.getD,Bool.false_eq_true,if_false,
    bind,Option.bind,store]
  rfl

def ByteCode.forward (c : ByteCode) (d : Nat) (s : Option Nat) (v : UInt8)
    (m : Memory) (j : Nat) : Nat → Option Memory
  | 0 => some m
  | n+1 => do
    let t ← c.transfer m (d+j) (s.map (· + j)) v
    c.forward d s v t (j+1) n

def ByteCode.backward (c : ByteCode) (d s : Nat) (m : Memory) : Nat → Option Memory
  | 0 => some m
  | n+1 => do
    let t ← c.transfer m (d+n) (some (s+n)) 0
    c.backward d s t n

def ByteCode.copy (c : ByteCode) (m : Memory) (d s n : Nat) :=
  if d > s then c.backward d s m n else c.forward d (some s) 0 m 0 n

def ByteCode.fill (c : ByteCode) (m : Memory) (d : Nat) (v : UInt8) (n : Nat) :=
  c.forward d none v m 0 n

theorem backward_eval {c : ByteCode} {d s : Nat} (lt : s < d) (m : Memory) (n : Nat)
    (ok : ∀ i < n, c.access (d+i) true ∧ c.access (s+i) false ∧ (m (s+i)).isSome) :
    c.backward d s m n = some (descend d s m n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hd,hs,init⟩ := ok n (by omega)
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp init
    rw [ByteCode.backward,transfer_move v hd hs hv,descend]
    apply ih
    intro i hi
    rw [put,if_neg (by omega)]
    exact ok i (by omega)

theorem forward_eval {c : ByteCode} {d s : Nat} (le : d ≤ s) (m : Memory) (j n : Nat)
    (ok : ∀ i, j ≤ i → i < j+n → c.access (d+i) true ∧ c.access (s+i) false ∧ (m (s+i)).isSome) :
    c.forward d (some s) 0 m j n = some (ascend d (fun a k => a (s+k)) m j n) := by
  induction n generalizing m j with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hd,hs,init⟩ := ok j (by omega) (by omega)
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp init
    rw [ByteCode.forward,Option.map,transfer_move v hd hs hv,ascend]
    apply ih
    intro i hi hi'
    rw [put,if_neg (by omega)]
    exact ok i (by omega) (by omega)

theorem fill_eval {c : ByteCode} {d : Nat} (v : UInt8) (m : Memory) (j n : Nat)
    (ok : ∀ i, j ≤ i → i < j+n → c.access (d+i) true) :
    c.forward d none v m j n = some (ascend d (fun _ _ => some v) m j n) := by
  induction n generalizing m j with
  | zero => rfl
  | succ n ih =>
    rw [ByteCode.forward,Option.map,transfer_fill v (ok j (by omega) (by omega)),ascend]
    exact ih _ _ (fun i _ _ => ok i (by omega) (by omega))

theorem copy_ir_correct (c : ByteCode) (m : Memory) (d s n : Nat)
    (ok : ∀ i < n, c.access (d+i) true ∧ c.access (s+i) false ∧ (m (s+i)).isSome) :
    c.copy m d s n = some (blit m d s n) := by
  rw [← memmove_blit,ByteCode.copy,memmove]
  split
  · exact backward_eval ‹_› m n ok
  · exact forward_eval (by omega) m 0 n (fun i _ hi => ok i (by omega))

theorem fill_ir_correct (c : ByteCode) (m : Memory) (d : Nat) (v : UInt8) (n : Nat)
    (ok : ∀ i < n, c.access (d+i) true) :
    c.fill m d v n = some (fill m d v n) := by
  rw [← memset_fill]
  exact fill_eval v m 0 n (fun i _ hi => ok i (by omega))

end Dual.Runtime
