-- SPDX-License-Identifier: Apache-2.0
import Std

namespace Dual.C11

inductive Ty where
  | bool | char | schar | uchar | short | ushort | int | uint | long | ulong
  | llong | ullong | enum | float | double | ldouble
  deriving DecidableEq

def size : Ty → Nat
  | .bool | .char | .schar | .uchar => 1
  | .short | .ushort => 2
  | .int | .uint | .enum | .float => 4
  | _ => 8

def rank : Ty → Nat
  | .bool => 0
  | .char | .schar | .uchar => 1
  | .short | .ushort => 2
  | .int | .uint | .enum => 3
  | .long | .ulong => 4
  | .llong | .ullong => 5
  | .float => 6
  | .double => 7
  | .ldouble => 8

def unsigned : Ty → Bool
  | .bool | .uchar | .ushort | .uint | .ulong | .ullong => true
  | _ => false

def promote (t : Ty) := if rank t < 3 ∨ t = .enum then Ty.int else t

def asUnsigned : Ty → Ty
  | .int => .uint | .long => .ulong | .llong => .ullong | t => t

def dominant (x y : Ty) :=
  if unsigned x || !unsigned y || size x > size y then x else asUnsigned x

def usual (a b : Ty) :=
  let x := promote a
  let y := promote b
  if 6 ≤ max (rank x) (rank y) then (if rank x > rank y then x else y)
  else if rank x < rank y ∨ (rank x = rank y ∧ unsigned y) then dominant y x
  else dominant x y

def range (t : Ty) : Int × Int :=
  if t = .bool then (0,2)
  else if unsigned t then (0,2^(8*size t))
  else (-(2^(8*size t-1)),2^(8*size t-1))

theorem promotes_exactly (t : Ty) (z : Int) (integer : rank t ≤ 5)
    (v : (range t).1 ≤ z ∧ z < (range t).2) :
    (range (promote t)).1 ≤ z ∧ z < (range (promote t)).2 := by
  have h : rank t ≤ 5 → (range (promote t)).1 ≤ (range t).1 ∧
      (range t).2 ≤ (range (promote t)).2 := by cases t <;> decide
  have := h integer
  omega

theorem promotion (a : Ty) :
    promote (promote a) = promote a ∧ rank a ≤ rank (promote a) ∧
    usual a a = promote a := by cases a <;> decide

theorem conversions (a b : Ty) :
    usual a b = usual b a ∧ rank (usual a b) = max 3 (max (rank a) (rank b)) ∧
    promote (usual a b) = usual a b ∧ usual (usual a b) (usual a b) = usual a b := by
  cases a <;> cases b <;> decide

theorem double_types (a : Ty) :
    size .double = size .ldouble ∧ Ty.double ≠ Ty.ldouble ∧
    usual .ldouble a = .ldouble ∧ (a ≠ .ldouble → usual .double a = .double) := by
  cases a <;> decide

-- Alignment is represented by its base-two exponent.
def align (n a : Nat) := (n+2^a-1)/2^a*2^a

theorem aligned (n a : Nat) : n ≤ align n a ∧ 2^a ∣ align n a ∧ align n a < n+2^a := by
  have h := Nat.mod_add_div (n+2^a-1) (2^a)
  have := Nat.mod_lt (n+2^a-1) (Nat.two_pow_pos a)
  unfold align
  rw [Nat.mul_comm _ (2^a)]
  exact ⟨by omega,Nat.dvd_mul_right _ _,by omega⟩

inductive Member where
  | object (bytes natural requested : Nat)
  | bits (base width : Nat) (fits : width ≤ 8*2^base)

def Member.al : Member → Nat
  | .object _ a b => max a b
  | .bits a .. => a

def Member.bytes : Member → Nat
  | .object n .. => n
  | .bits a w _ => if w = 0 then 0 else 2^a

def Member.width : Member → Nat
  | .object n .. => 8*n
  | .bits _ w _ => w

structure Field where
  m : Member
  off : Nat
  bit : Nat

def Field.first (f : Field) := 8*f.off+f.bit
def Field.stop (f : Field) := f.first+f.m.width

structure Packing where
  size : Nat := 0
  al : Nat := 0
  start : Nat := 0
  unit : Nat := 0
  used : Nat := 0

def Packing.cursor (s : Packing) := if s.unit = 0 then 8*s.size else 8*s.start+s.used

def Packing.Valid (s : Packing) :=
  s.unit ≠ 0 → s.start+s.unit = s.size ∧ s.unit ∣ s.start ∧
    0 < s.used ∧ s.used ≤ 8*s.unit

def place (s : Packing) (m : Member) : Field × Packing :=
  let p := align s.size m.al
  let a := max s.al m.al
  match m with
  | .object n .. => (⟨m,p,0⟩,{size := p+n, al := a})
  | .bits b w _ =>
    if w = 0 then (⟨m,p,0⟩,{size := p, al := a})
    else if s.unit = 2^b ∧ s.used+w ≤ 8*2^b then
      (⟨m,s.start,s.used⟩,{s with al := a, used := s.used+w})
    else (⟨m,p,0⟩,⟨p+2^b,a,p,2^b,w⟩)

def Fits (f : Field) (n a : Nat) :=
  2^f.m.al ∣ f.off ∧ f.m.al ≤ a ∧ f.off+f.m.bytes ≤ n ∧
    f.bit + f.m.width ≤ 8*f.m.bytes

theorem cursor_le {s : Packing} (hs : s.Valid) : s.cursor ≤ 8*s.size := by
  unfold Packing.cursor
  split
  · omega
  · have := hs ‹_›; omega

theorem placement (s : Packing) (m : Member) (hs : s.Valid) :
    let (f,t) := place s m
    t.Valid ∧ f.m = m ∧ Fits f t.size t.al ∧ s.cursor ≤ f.first ∧
      f.stop = t.cursor ∧ s.size ≤ t.size ∧ s.al ≤ t.al := by
  have h := cursor_le hs
  obtain ⟨le,dvd,_⟩ := aligned s.size m.al
  cases m with
  | object n a b =>
    simp only [place,Member.al,Member.bytes,Member.width,Packing.Valid,Packing.cursor,
      Field.stop,Field.first,Fits,if_true,ne_eq,not_true_eq_false,false_implies] at *
    exact ⟨trivial,trivial,⟨dvd,by omega,by omega,by omega⟩,by omega,by omega,by omega,by omega⟩
  | bits b w fit =>
    have pos := Nat.two_pow_pos b
    simp only [place,Member.al] at *
    split
    · rename_i hz
      subst w
      simp only [Member.bytes,Member.al,Member.width,Packing.Valid,Packing.cursor,
        Field.stop,Field.first,Fits,if_true,ne_eq,not_true_eq_false,false_implies] at *
      exact ⟨trivial,trivial,⟨dvd,by omega,by omega,by omega⟩,by omega,by omega,by omega,by omega⟩
    · rename_i nz
      split
      · rename_i reuse
        have su : s.unit ≠ 0 := by omega
        obtain ⟨sz,al,u,_⟩ := hs su
        simp only [Member.bytes,Member.al,Member.width,Packing.Valid,Packing.cursor,
          Field.stop,Field.first,Fits,if_neg nz,if_neg su] at *
        rw [reuse.1] at al
        exact ⟨fun _ => ⟨sz,reuse.1.symm ▸ al,by omega,by omega⟩,trivial,
          ⟨al,by omega,by omega,by omega⟩,by omega,by omega,by omega,by omega⟩
      · simp only [Member.bytes,Member.al,Member.width,Packing.Valid,Packing.cursor,
          Field.stop,Field.first,Fits,if_neg nz,if_neg (Nat.ne_of_gt pos)] at *
        exact ⟨fun _ => ⟨trivial,dvd,by omega,fit⟩,trivial,⟨dvd,by omega,by omega,by omega⟩,
          by omega,by omega,by omega,by omega⟩

def layout (s : Packing) : List Member → List Field × Packing
  | [] => ([],s)
  | m::ms =>
    let (f,t) := place s m
    let (fs,u) := layout t ms
    (f::fs,u)

theorem structure_layout (s : Packing) (ms : List Member) (hs : s.Valid) :
    let (fs,u) := layout s ms
    s.size ≤ u.size ∧ s.al ≤ u.al ∧ fs.map Field.m = ms ∧
    (∀ f ∈ fs, Fits f u.size u.al ∧ s.cursor ≤ f.first) ∧
    fs.Pairwise (fun f g => f.stop ≤ g.first) := by
  induction ms generalizing s with
  | nil => simp [layout]
  | cons m ms ih =>
    have step := placement s m hs
    cases h : place s m with
    | mk f t =>
      rw [h] at step
      obtain ⟨ok,ty,fit,lo,eq,sz,al⟩ := step
      have rest := ih t ok
      cases e : layout t ms with
      | mk fs u =>
        rw [e] at rest
        obtain ⟨sz',al',tys,all,pairs⟩ := rest
        simp only [layout,h,e,List.map_cons,ty,tys,List.pairwise_cons]
        refine ⟨by omega,by omega,trivial,?_,fun g hg => eq ▸ (all g hg).2,pairs⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl|mem
        · unfold Fits at *; exact ⟨⟨fit.1,by omega,by omega,fit.2.2.2⟩,lo⟩
        · have := (all g mem).2
          unfold Field.stop at eq
          exact ⟨(all g mem).1,by omega⟩

theorem alignment_dvd {a b : Nat} (h : a ≤ b) : 2^a ∣ 2^b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add]
  exact Nat.dvd_mul_right _ _

theorem finish {f : Field} {n a : Nat} (h : Fits f n a) :
    0 < 2^a ∧ 2^f.m.al ∣ 2^a ∧ 2^a ∣ align n a ∧ 2^f.m.al ∣ align n a ∧
    2^f.m.al ∣ f.off ∧ f.off+f.m.bytes ≤ align n a ∧ f.stop ≤ 8*align n a := by
  obtain ⟨off,le,fit,bits⟩ := h
  obtain ⟨sz,pad,_⟩ := aligned n a
  exact ⟨Nat.two_pow_pos _,alignment_dvd le,pad,Nat.dvd_trans (alignment_dvd le) pad,
    off,by omega,by unfold Field.stop Field.first; omega⟩

theorem struct_bounds (ms : List Member) :
    let (fs,t) := layout {} ms
    (∀ f ∈ fs, Fits f t.size t.al) ∧ fs.Pairwise (fun f g => f.stop ≤ g.first) ∧
      fs.map Field.m = ms := by
  have h := structure_layout {} ms (by simp [Packing.Valid])
  cases e : layout {} ms
  rw [e] at h
  exact ⟨fun f hf => (h.2.2.2.1 f hf).1,h.2.2.2.2,h.2.2.1⟩

-- A fresh allocation begins after the entire previous storage unit.
theorem flush (s : Packing) (a : Nat) (hs : s.Valid) :
    let (f,t) := place s (.bits a 0 (Nat.zero_le _))
    t.unit = 0 ∧ f.off = align s.size a ∧ t.size = f.off ∧
      (s.unit ≠ 0 → s.start < t.size) := by
  have := (aligned s.size a).1
  simp only [place,Member.al,if_true]
  exact ⟨trivial,trivial,trivial,fun h => by have := hs h; omega⟩

theorem fresh_after_zero (s : Packing) (a b w : Nat) (fit : w ≤ 8*2^b)
    (hw : 0 < w) :
    let t := (place s (.bits a 0 (Nat.zero_le _))).2
    let f := (place t (.bits b w fit)).1
    f.bit = 0 ∧ s.size ≤ f.off := by
  have := (aligned s.size a).1
  have := (aligned (align s.size a) b).1
  simp [place,Member.al,Nat.ne_of_gt hw,Nat.ne_of_gt (Nat.two_pow_pos b),
    Nat.ne_of_gt (Nat.two_pow_pos b) |>.symm]
  omega

theorem object_barrier (s : Packing) (ms : List Member) (hs : s.Valid) :
    let (fs,_) := layout s ms
    (∀ f ∈ fs, s.start ≤ s.size → (if s.unit = 0 then s.size else s.start) ≤ f.off) ∧
    (∀ f ∈ fs, ∀ n a b, f.m = .object n a b → s.size ≤ f.off) ∧
    fs.Pairwise (fun f g =>
      (∀ n a b, f.m = .object n a b → f.off+n ≤ g.off) ∧
      (∀ n a b, g.m = .object n a b → f.off+f.m.bytes ≤ g.off)) := by
  induction ms generalizing s with
  | nil => simp [layout]
  | cons m ms ih =>
    have step := placement s m hs
    cases h : place s m with
    | mk f t =>
      rw [h] at step
      obtain ⟨ok,ty,fit,_,_,sz,_⟩ := step
      have rest := ih t ok
      have start : t.start ≤ t.size ∧ f.off ≤ (if t.unit = 0 then t.size else t.start) ∧
          (if s.unit = 0 then s.size else s.start) ≤ f.off ∧
          (∀ n a b, f.m = .object n a b → s.size ≤ f.off ∧ t.unit = 0) := by
        have prev : (if s.unit = 0 then s.size else s.start) ≤ s.size := by
          split
          · omega
          · have := hs ‹_›; omega
        have al := (aligned s.size m.al).1
        cases m with
        | object n a b =>
          simp only [place,Member.al,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          simp only [Member.al] at al
          simp [al]
          omega
        | bits b w fit =>
          simp only [place,Member.al] at h
          simp only [Member.al] at al
          have pos := Nat.two_pow_pos b
          split at h
          · cases h
            simp only [if_true,Member.bits.injEq,reduceCtorEq,false_implies,implies_true]
            simp <;> omega
          · split at h
            · rename_i re
              have su : s.unit ≠ 0 := by omega
              have := hs su
              cases h
              simp [su]; omega
            · cases h
              simp [Nat.ne_of_gt pos]; omega
      cases e : layout t ms with
      | mk fs u =>
        rw [e] at rest
        obtain ⟨all,obj,pairs⟩ := rest
        obtain ⟨ts,eq,pre,now⟩ := start
        simp only [layout,h,e,List.pairwise_cons]
        refine ⟨?_,?_,?_,pairs⟩
        · intro g hg _
          rcases List.mem_cons.mp hg with rfl|mem
          · exact pre
          · have := all g mem ts; omega
        · intro g hg n a b hm
          rcases List.mem_cons.mp hg with rfl|mem
          · exact (now n a b hm).1
          · exact Nat.le_trans sz (obj g mem n a b hm)
        · intro g hg
          refine ⟨fun n a b hm => ?_,fun n a b hm => Nat.le_trans fit.2.2.1 (obj g hg n a b hm)⟩
          have := all g hg ts
          rw [if_pos (now n a b hm).2] at this
          have bound := fit.2.2.1
          rw [hm] at bound
          exact Nat.le_trans bound this

def unionExtent : List Member → Nat × Nat
  | [] => (0,0)
  | m::ms => (max m.bytes (unionExtent ms).1,max m.al (unionExtent ms).2)

def unionField (m : Member) : Field := ⟨m,0,0⟩

theorem union_bounds (ms : List Member) (m : Member) (mem : m ∈ ms) :
    (unionField m).off = 0 ∧ Fits (unionField m) (unionExtent ms).1 (unionExtent ms).2 := by
  have h : m.bytes ≤ (unionExtent ms).1 ∧ m.al ≤ (unionExtent ms).2 := by
    induction ms with
    | nil => contradiction
    | cons x xs ih =>
      rw [unionExtent]
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨Nat.le_max_left ..,Nat.le_max_left ..⟩
      · exact ⟨Nat.le_trans (ih h).1 (Nat.le_max_right ..),Nat.le_trans (ih h).2 (Nat.le_max_right ..)⟩
  refine ⟨rfl,Nat.dvd_zero _,h.2,by simpa [unionField] using h.1,?_⟩
  cases m <;> simp [unionField,Member.bytes,Member.width]
  split <;> omega

def anonymous (outer inner : Field) := {inner with off := outer.off+inner.off}

theorem promoted_field {outer inner : Field} {n a b : Nat} (h : Fits outer n a)
    (g : Fits inner outer.m.bytes b) :
    (anonymous outer inner).off = outer.off+inner.off ∧
    (anonymous outer inner).off+inner.m.bytes ≤ n ∧
    (anonymous outer inner).stop ≤ 8*n := by
  unfold Fits at *
  simp [anonymous,Field.stop,Field.first]
  omega

-- Bit-field promotion also depends on the declared field width.
def fieldPromotion (t : Ty) (width : Nat) := if width < 32 then Ty.int else promote t

theorem narrow_field (t : Ty) (width : Nat) (short : width < 32) (z : Int)
    (represented : -(2^(width-1)) ≤ z ∧ z < 2^width) :
    fieldPromotion t width = .int ∧
    (range (fieldPromotion t width)).1 ≤ z ∧ z < (range (fieldPromotion t width)).2 := by
  have a := Nat.pow_le_pow_right (n := 2) (by decide) (show width-1 ≤ 31 by omega)
  have b := Nat.pow_le_pow_right (n := 2) (by decide) (show width ≤ 31 by omega)
  have lo : (2 : Int)^(width-1) ≤ 2^31 := by exact_mod_cast a
  have hi : (2 : Int)^width ≤ 2^31 := by exact_mod_cast b
  rw [fieldPromotion,if_pos short]
  change Ty.int = Ty.int ∧ -(2^31) ≤ z ∧ z < 2^31
  exact ⟨rfl,by omega,by omega⟩

theorem flexible_tail (s : Packing) (natural requested : Nat) :
    let (f,t) := place s (.object 0 natural requested)
    s.size ≤ f.off ∧ f.off = t.size ∧ f.stop = 8*t.size ∧
    2^natural ∣ f.off ∧ 2^requested ∣ f.off ∧ t.size ≤ align t.size t.al := by
  obtain ⟨le,dvd,_⟩ := aligned s.size (max natural requested)
  simp only [place,Member.al,Field.stop,Field.first,Member.width,Nat.mul_zero,Nat.add_zero]
  exact ⟨le,trivial,trivial,Nat.dvd_trans (alignment_dvd (Nat.le_max_left ..)) dvd,
    Nat.dvd_trans (alignment_dvd (Nat.le_max_right ..)) dvd,(aligned ..).1⟩

theorem promoted_alignment {outer inner : Field} {n a b : Nat} (h : Fits outer n a)
    (g : Fits inner outer.m.bytes b) (base : b ≤ outer.m.al) :
    Fits (anonymous outer inner) n a := by
  have le := Nat.le_trans g.2.1 base
  exact ⟨Nat.dvd_add (Nat.dvd_trans (alignment_dvd le) h.1) g.1, Nat.le_trans le h.2.1,
    (promoted_field h g).2.1,g.2.2.2⟩


-- A missing arithmetic type represents a pointer with an eight-byte stride.
def scalarObject (t : Option Ty) (count requested : Nat) :=
  let width := (t.map size).getD 8
  Member.object (count*width) width.log2 requested

theorem lp64 (t : Option Ty) (count requested : Nat) :
    let width := (t.map size).getD 8
    let m := scalarObject t count requested
    width ∈ [1,2,4,8] ∧ 2^width.log2 = width ∧ width ∣ 2^m.al ∧
      2^requested ∣ 2^m.al ∧ m.bytes = count*width := by
  let w := (t.map size).getD 8
  have h : w ∈ [1,2,4,8] := by
    unfold w
    cases t with
    | none => decide
    | some a => cases a <;> decide
  have e : 2^w.log2 = w := by
    have pow : w = 2^0 ∨ w = 2^1 ∨ w = 2^2 ∨ w = 2^3 := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
    rcases pow with e|e|e|e <;> rw [e,Nat.log2_two_pow]
  have d := alignment_dvd (Nat.le_max_left w.log2 requested)
  rw [e] at d
  exact ⟨h,e,d,alignment_dvd (Nat.le_max_right ..),rfl⟩

end Dual.C11
