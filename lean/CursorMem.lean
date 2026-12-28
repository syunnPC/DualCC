-- SPDX-License-Identifier: Apache-2.0
import Restore

namespace Dual.CursorAction

def Output (l : StackMap) (i : Ins) (p : Nat) :=
  i.ty.object = false ∧ (l.level.slotAddr i.d).toNat ≤ p ∧ p < (l.level.slotAddr i.d).toNat+8

def Allowed (l : StackMap) (i : Ins) (p : Nat) := l.public p ∨ l.work p ∨ Output l i p

structure Range (l : StackMap) (p : W) (n : Nat) (wr : Bool) : Prop where
  bound : p.toNat+n ≤ 2^64
  perm : ∀ j < n, (if wr then l.wr else l.rd) (p.toNat+j) = true
  quiet : ∀ j < n, l.obs (p.toNat+j) = false

def Defined (m : Memory) (p : W) (n : Nat) :=
  ∀ j < n, (m (p.toNat+j)).isSome = true

def Readable (l : StackMap) (m : Memory) (p : W) (n : Nat) :=
  Range l p n false ∧ Defined m p n

def Writable (l : StackMap) (i : Ins) (p : W) (n : Nat) :=
  Range l p n true ∧ ∀ j, p.toNat ≤ j → j < p.toNat+n → Allowed l i j

def AddrOK (l : StackMap) (m : Memory) (d : Int) (ind : Bool) :=
  ind = true → Readable l m (l.atCell d) 8

def ptr (l : StackMap) (m : Memory) (d : Int) (ind : Bool) :=
  base (word l.level.fp) m d ind

-- A single aligned load precedes its store and can therefore replace its
-- own pointer. For multiple chunks each indirect base must remain stable.
def Stable (l : StackMap) (d : Int) (di : Bool) (off e : Int) (si : Bool) (delta : Int)
    (n : Nat) (p : W) :=
  ((di = true → DisjointBytes p.toNat n (l.atCell d).toNat 8) ∧
   (si = true → DisjointBytes p.toNat n (l.atCell e).toNat 8)) ∨
  (n = 8 ∧ ((if di then 0 else d)+off)%8 = 0 ∧ ((if si then 0 else e)+delta)%8 = 0)

def Safe (l : StackMap) (i : Ins) (m : Memory) : CursorAction → Prop
  | .lit d _ => Writable l i (l.atCell d) 8
  | .unary d .signed32 e => Writable l i (l.atCell d) 8 ∧ Range l (l.atCell e) 8 false ∧
      Defined m (l.atCell e) 4 ∧ l.level.fp ≤ (l.atCell e).toNat+40 ∧ (l.atCell e).toNat+7+24 < l.level.fp
  | .unary d _ e => Writable l i (l.atCell d) 8 ∧ Readable l m (l.atCell e) 8
  | .bin d _ e f => Writable l i (l.atCell d) 8 ∧ Readable l m (l.atCell e) 8 ∧ Readable l m (l.atCell f) 8
  | .copy d di off e si delta n =>
    let dst := cell (ptr l m d di) off
    let src := cell (ptr l m e si) delta
    AddrOK l m d di ∧ AddrOK l m e si ∧ Writable l i dst n ∧ Readable l m src n ∧
    DisjointBytes dst.toNat n src.toNat n ∧ Stable l d di off e si delta n dst

def SafeList (l : StackMap) (i : Ins) (m : Memory) : List CursorAction → Prop
  | [] => True
  | op::ops => Safe l i m op ∧ SafeList l i (eval (word l.level.fp) m op) ops

-- The logical image may omit dead slots and private temporaries. A byte
-- present in the image always has that value in the concrete allocation.
structure Match (l : StackMap) (i : Ins) (old m real : Memory) : Prop where
  filled : ∀ j b, m j = some b → real j = some b
  user : ∀ j, l.public j → real j = m j
  warm : Warm l real
  kept : ∀ j, ¬Allowed l i j → real j = old j

variable {l : StackMap} {i : Ins} {old m real : Memory} {p q : W} {n : Nat} {st : Storage} {s : State}

theorem Range.span {wr} (h : Range l p n wr) (perm : Perms l st) : Span st p n wr := by
  refine ⟨h.bound,?_,?_⟩
  · rw [perm.wr,perm.rd]; exact h.perm
  · rw [perm.obs]; exact h.quiet

theorem Match.init (h : Match l i old m real) (init : Defined m p n) : Defined real p n := by
  intro j hj
  obtain ⟨b,r⟩ := Option.isSome_iff_exists.mp (init j hj)
  rw [h.filled _ b r]; rfl

theorem Match.equal (h : Match l i old m real) (init : Defined m p n)
    (j : Nat) (lo : p.toNat ≤ j) (hi : j < p.toNat+n) : real j = m j := by
  obtain ⟨b,r⟩ := Option.isSome_iff_exists.mp (init (j-p.toNat) (by omega))
  rw [Nat.add_sub_of_le lo] at r
  exact (h.filled _ b r).trans r.symm

theorem Match.write (h : Match l i old m real) (wr : Writable l i p 8) (x : W) :
    Match l i old (writeLE m p.toNat 8 x.toNat) (writeLE real p.toNat 8 x.toNat) := by
  refine ⟨?_,?_,h.warm.write _ _ _,?_⟩
  · intro j b val
    unfold writeLE at *
    split at val
    · rename_i k; rw [if_pos k]; exact val
    · rename_i k; rw [if_neg k]; exact h.filled j b val
  · intro j pub; simp only [writeLE,h.user _ pub]
  · intro j k
    exact (if_neg (fun o => k (wr.2 j o.1 o.2))).trans (h.kept j k)

theorem Match.copy (h : Match l i old m real) (wr : Writable l i p n) (init : Defined m q n) :
    Match l i old (blit m p.toNat q.toNat n) (blit real p.toNat q.toNat n) := by
  have inside (j) (k : p.toNat ≤ j ∧ j < p.toNat+n) :
      real (q.toNat+(j-p.toNat)) = m (q.toNat+(j-p.toNat)) := h.equal init _ (by omega) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro j b val
    unfold blit at *
    split at val
    · rename_i k; rw [if_pos k,inside j k]; exact val
    · rename_i k; rw [if_neg k]; exact h.filled j b val
  · intro j pub
    unfold blit
    split
    · exact inside j (by assumption)
    · exact h.user j pub
  · intro j lo hi
    unfold blit
    split
    · exact h.init init _ (by omega)
    · exact h.warm j lo hi
  · intro j k
    exact (if_neg (fun o => k (wr.2 j o.1 o.2))).trans (h.kept j k)

theorem read_word (init : Defined m p 8) :
    readLE m p.toNat 8 = some (word ((readLE m p.toNat 8).getD 0)).toNat := by
  obtain ⟨x,k⟩ := readLE_exists init
  rw [k,Option.getD_some]
  exact congrArg some (Nat.mod_eq_of_lt (show x < 2^64 from readLE_bound k)).symm

theorem Match.read (h : Match l i old m s.storage.mem) (perm : Perms l s.storage)
    {d} (rd : Readable l m (l.atCell d) 8) :
    QuietRead s (l.atCell d) (get (word l.level.fp) m d) := by
  have r := rd.1.span perm
  exact ⟨⟨r.size,r.perm,fun _ => (readLE_ext (h.equal rd.2)).trans (read_word rd.2)⟩,r.silent 0 (by decide)⟩

theorem Match.source (h : Match l i old m s.storage.mem) (perm : Perms l s.storage)
    {d ind} (rd : AddrOK l m d ind) :
    Source s (word l.level.fp) d ind (ptr l m d ind) := by
  cases ind
  · rfl
  · exact h.read perm (rd rfl)

end Dual.CursorAction
