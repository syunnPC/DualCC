-- SPDX-License-Identifier: Apache-2.0
import Std

namespace Dual

abbrev W := BitVec 64
abbrev StreamBytes := List UInt8
abbrev ROM := Nat → StreamBytes
abbrev Memory := Nat → Option UInt8

def word (n : Nat) : W := BitVec.ofNat 64 n
def zext (w : Nat) (x : W) : W := (x.setWidth w).setWidth 64
def sext (w : Nat) (x : W) : W := (x.setWidth w).signExtend 64
def join32 (a b c d : UInt8) := a.toNat + 256*(b.toNat + 256*(c.toNat + 256*d.toNat))

def readLE (m : Memory) (p : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let lo ← m p
    let hi ← readLE m (p+1) n
    return lo.toNat + 256*hi

def writeLE (m : Memory) (p n v : Nat) : Memory := fun j =>
  if p ≤ j ∧ j < p+n then some (v / 256^(j-p)).toUInt8 else m j

theorem readLE_ext {m m' : Memory} {p n : Nat} (h : ∀ j, p ≤ j → j < p+n → m j = m' j) :
    readLE m p n = readLE m' p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [readLE,h p (by omega) (by omega),ih (p := p+1) (by intros; apply h <;> omega)]

theorem readLE_disjoint (m : Memory) {p n q k : Nat} (v : Nat) (h : p+n ≤ q ∨ q+k ≤ p) :
    readLE (writeLE m p n v) q k = readLE m q k := by
  apply readLE_ext
  intro j lo hi
  simp only [writeLE,if_neg (show ¬(p ≤ j ∧ j < p+n) by omega)]

theorem readLE_writeLE (m : Memory) (p n v : Nat) (h : v < 256^n) :
    readLE (writeLE m p n v) p n = some v := by
  induction n generalizing p v with
  | zero => simp at h; simp [readLE,h]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have bound := (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr h
    have tail : readLE (writeLE m p (n+1) v) (p+1) n = some (v/256) := by
      rw [← ih (p+1) (v/256) bound]
      apply readLE_ext
      intro j lo hi
      have eq : j-p = (j-(p+1))+1 := by omega
      simp only [writeLE,if_pos (show p ≤ j ∧ j < p+(n+1) by omega),if_pos (And.intro lo hi),
        eq,Nat.pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm 256]
    have first : writeLE m p (n+1) v p = some v.toUInt8 := by simp [writeLE]
    simp [readLE,first,tail,Nat.toUInt8,UInt8.toNat_ofNat',Nat.mod_add_div]

structure Flags where
  zero : Bool := false
  carry : Bool := false
  neg : Bool := false
  overflow : Bool := false
  deriving Inhabited

def subFlags (a b : W) : Flags :=
  let r := a-b
  ⟨a == b, decide (a < b), r.msb, (a.msb != b.msb && r.msb != a.msb)⟩

def resultFlags (r : W) : Flags := ⟨r == 0,false,r.msb,false⟩

inductive Event where
  | kernel (number : W) (args : List W) (result : W)
  | read (p : W) (size : Nat) (v : Nat)
  | write (p : W) (size : Nat) (v : Nat)
  deriving Inhabited

structure State where
  pc : Nat
  reg : Nat → W
  vec : Nat → BitVec 128
  flags : Flags
  mem : Memory
  readable : Nat → Bool
  writable : Nat → Bool
  observable : Nat → Bool
  control : W
  status : W
  trace : List Event := []

def State.put (s : State) (r : Nat) (v : W) : State :=
  {s with reg := fun j => if j == r then v else s.reg j}
def State.advance (s : State) (n : Nat) := {s with pc := s.pc+n}
def State.branch (s : State) (pc : W) := {s with pc := pc.toNat}

@[simp] theorem reg_put (s : State) (j r : Nat) (v : W) :
    (s.put r v).reg j = if j == r then v else s.reg j := rfl

def State.record (s : State) (p : W) (e : Event) :=
  if s.observable p.toNat then {s with trace := s.trace ++ [e]} else s

def State.load (s : State) (p : W) (n : Nat) : Option (Nat × State) := do
  guard (p.toNat+n ≤ 2^64 && (List.range n).all (fun j => s.readable (p.toNat+j)))
  let v ← readLE s.mem p.toNat n
  return (v,s.record p (.read p n v))

def State.store (s : State) (p : W) (n v : Nat) : Option State := do
  guard (p.toNat+n ≤ 2^64 && (List.range n).all (fun j => s.writable (p.toNat+j)))
  let t := s.record p (.write p n (v%256^n))
  return {t with mem := writeLE s.mem p.toNat n v}

def State.memOp (s : State) (load vector : Bool) (r : Nat) (p : W) (n : Nat) : Option State := do
  if load then
    let (v,t) ← s.load p n
    if vector then
      return {t with vec := fun j => if j == r then BitVec.ofNat 128 v else t.vec j}
    return t.put r (word v)
  s.store p n (if vector then (s.vec r).toNat else (s.reg r).toNat)

abbrev Kernel := W → List W → Memory → Option (W × Memory)

def sysEvent (env : Kernel) (s : State) (nr : Nat) (regs : List Nat) : Option State := do
  let args := regs.map s.reg
  let (v,mem) ← env (s.reg nr) args s.mem
  let t := s.put 0 v
  return {t with mem,trace := s.trace ++ [.kernel (s.reg nr) args v]}

abbrev Stepper := State → Option State

inductive Run (step : Stepper) : Nat → State → State → Prop where
  | refl (s) : Run step 0 s s
  | next {n s t u} : step s = some t → Run step n t u → Run step (n+1) s u

theorem steps_append {step : Stepper} {n m : Nat} {s t u : State}
    (h : Run step n s t) (k : Run step m t u) : Run step (n+m) s u := by
  induction h with
  | refl => simpa
  | next e _ ih => rw [Nat.succ_add]; exact .next e (ih k)

theorem steps_split {step : Stepper} {n m : Nat} {s u : State} (h : Run step (n+m) s u) :
    ∃ t, Run step n s t ∧ Run step m t u := by
  induction n generalizing s with
  | zero => exact ⟨s,.refl _,by simpa using h⟩
  | succ n ih =>
    rw [Nat.succ_add] at h
    cases h with
    | next e hs =>
      obtain ⟨t,f,g⟩ := ih hs
      exact ⟨t,.next e f,g⟩

theorem step_deterministic {step : Stepper} {s t u : State}
    (h : step s = some t) (k : step s = some u) : t = u := Option.some.inj (h.symm.trans k)

def loadROM (base : Nat) (text : StreamBytes) : ROM :=
  fun j => if j < base then [] else text.drop (j-base)

def At (rom : ROM) (p : Nat) (bs : StreamBytes) : Prop :=
  ∃ tail, ∀ j ≤ bs.length, rom (p+j) = bs.drop j ++ tail

theorem loaded_at (base : Nat) (bs suffix : StreamBytes) : At (loadROM base (bs++suffix)) base bs := by
  refine ⟨suffix,fun j hj => ?_⟩
  simp [loadROM,show ¬base+j < base by omega,show base+j-base = j by omega,List.drop_append_of_le_length hj]

theorem At.split {rom : ROM} {p : Nat} {bs cs : StreamBytes} (h : At rom p (bs++cs)) :
    At rom p bs ∧ At rom (p+bs.length) cs := by
  obtain ⟨tail,h⟩ := h
  constructor
  · refine ⟨cs++tail,fun j hj => ?_⟩
    rw [h j (by simp;omega),List.drop_append_of_le_length hj,List.append_assoc]
  · refine ⟨tail,fun j hj => ?_⟩
    rw [Nat.add_assoc,h _ (by simp;omega),← List.drop_drop,List.drop_left]

end Dual
