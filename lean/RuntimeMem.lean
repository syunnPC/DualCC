-- SPDX-License-Identifier: Apache-2.0
import IR
import Bytes

namespace Dual.Runtime

abbrev Read := Memory → Nat → Option UInt8

def put (m : Memory) (p : Nat) (x : Option UInt8) : Memory :=
  fun k => if k = p then x else m k

def ascend (d : Nat) (read : Read) (m : Memory) (j : Nat) : Nat → Memory
  | 0 => m
  | n+1 => ascend d read (put m (d+j) (read m j)) (j+1) n

def descend (d s : Nat) (m : Memory) : Nat → Memory
  | 0 => m
  | n+1 => descend d s (put m (d+n) (m (s+n))) n

def memmove (m : Memory) (d s n : Nat) :=
  if d > s then descend d s m n else ascend d (fun a k => a (s+k)) m 0 n

def memset (m : Memory) (d : Nat) (v : UInt8) (n : Nat) :=
  ascend d (fun _ _ => some v) m 0 n

def Writes (m t : Memory) (d n : Nat) (v : Nat → Option UInt8) :=
  (∀ j < n, t (d+j) = v j) ∧ (∀ p, p < d ∨ d+n ≤ p → t p = m p)

theorem ascend_correct (d : Nat) (read : Read)
    (stable : ∀ m j k, j < k → read (put m (d+j) (read m j)) k = read m k)
    (m : Memory) (j n : Nat) :
    Writes m (ascend d read m j n) (d+j) n (fun i => read m (j+i)) := by
  induction n generalizing m j with
  | zero => exact ⟨fun _ h => by omega,fun _ _ => rfl⟩
  | succ n ih =>
    rw [ascend]
    obtain ⟨inside,outside⟩ := ih (put m (d+j) (read m j)) (j+1)
    constructor
    · rintro (_|i) hi
      · rw [outside _ (by omega)]; simp [put]
      · rw [show d+j+i.succ = d+(j+1)+i by omega,inside i (by omega)]
        simpa [Nat.add_assoc,Nat.add_comm 1] using stable m j (j+1+i) (by omega)
    · intro p hp
      rw [outside _ (by omega),put,if_neg (by omega)]

theorem descend_correct {d s : Nat} (lt : s < d) (m : Memory) (n : Nat) :
    Writes m (descend d s m n) d n (fun i => m (s+i)) := by
  induction n generalizing m with
  | zero => exact ⟨fun _ h => by omega,fun _ _ => rfl⟩
  | succ n ih =>
    rw [descend]
    obtain ⟨inside,outside⟩ := ih (put m (d+n) (m (s+n)))
    constructor
    · intro j hj
      by_cases e : j = n
      · subst j; rw [outside _ (by omega)]; simp [put]
      · rw [inside j (by omega)]; exact if_neg (by omega)
    · intro p hp
      rw [outside _ (by omega),put,if_neg (by omega)]

theorem d_memmove_correct (m : Memory) (d s n : Nat) :
    Writes m (memmove m d s n) d n (fun i => m (s+i)) := by
  unfold memmove
  split
  · exact descend_correct ‹_› _ _
  · have h : ∀ (a : Memory) j k, j < k → put a (d+j) (a (s+j)) (s+k) = a (s+k) :=
      fun _ _ _ _ => if_neg (by omega)
    simpa using ascend_correct d (fun a k => a (s+k)) h m 0 n

theorem d_memset_correct (m : Memory) (d : Nat) (v : UInt8) (n : Nat) :
    Writes m (memset m d v n) d n (fun _ => some v) :=
  ascend_correct d (fun _ _ => some v) (fun _ _ _ _ => rfl) m 0 n

def fill (m : Memory) (d : Nat) (v : UInt8) (n : Nat) : Memory :=
  fun k => if d ≤ k ∧ k < d+n then some v else m k

theorem memmove_blit (m : Memory) (d s n : Nat) : memmove m d s n = blit m d s n := by
  obtain ⟨h,k⟩ := d_memmove_correct m d s n
  funext p
  by_cases off : p < d ∨ d+n ≤ p
  · exact (k p off).trans (blit_outside off).symm
  · obtain ⟨j,rfl⟩ : ∃ j, p = d+j := ⟨p-d,by omega⟩
    exact (h j (by omega)).trans (blit_inside m d s (by omega)).symm

theorem memset_fill (m : Memory) (d : Nat) (v : UInt8) (n : Nat) :
    memset m d v n = fill m d v n := by
  obtain ⟨h,k⟩ := d_memset_correct m d v n
  funext p
  unfold fill
  split
  · obtain ⟨j,rfl⟩ : ∃ j, p = d+j := ⟨p-d,by omega⟩
    exact h j (by omega)
  · exact k _ (by omega)

end Dual.Runtime
