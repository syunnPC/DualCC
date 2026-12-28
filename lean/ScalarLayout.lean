-- SPDX-License-Identifier: Apache-2.0
import CursorProof

namespace Dual.CursorAction

def footprint (l : StackMap) (m : Memory) : CursorAction → Nat × Nat
  | .copy d di off _ _ _ n => ((cell (ptr l m d di) off).toNat,n)
  | .lit d _ | .bin d .. | .unary d .. => ((l.atCell d).toNat,8)

-- Once the scalar slot has been zeroed, no lane may overlap its high bytes.
def LowWrites (l : StackMap) (p w : Nat) (m : Memory) : List CursorAction → Prop
  | [] => True
  | op::ops =>
    let (d,n) := footprint l m op
    (d+n ≤ p+w ∨ p+8 ≤ d) ∧ LowWrites l p w (eval (word l.level.fp) m op) ops

def ScalarPlan (l : StackMap) (f : Func) (i : Ins) (m : Memory) (ops : List CursorAction) :=
  i.ty.object = false → i.d < l.level.count ∧ ∃ pre post,
    ops = pre ++ [.lit (slot i.d) 0] ++ post ∧
    LowWrites l (l.atCell (slot i.d)).toNat (f.reg i.d).width
      ((pre ++ [.lit (slot i.d) 0]).foldl (eval (word l.level.fp)) m) post

variable {l : StackMap} {m : Memory} {i : Ins} {ops : List CursorAction}
  {p w j : Nat} {op : CursorAction}

theorem outside (off : j < (footprint l m op).1 ∨ (footprint l m op).1 + (footprint l m op).2 ≤ j) :
    eval (word l.level.fp) m op j = m j := by
  cases op with
  | copy => exact blit_outside off
  | unary _ k =>
    cases k <;> simp only [footprint,eval,put,StackMap.atCell,writeLE] at * <;> rw [if_neg (by omega)]
  | _ => simp only [footprint,eval,put,StackMap.atCell,writeLE] at *; rw [if_neg (by omega)]

theorem LowWrites.high (h : LowWrites l p w m ops) (lo : p+w ≤ j) (hi : j < p+8) :
    (ops.foldl (eval (word l.level.fp)) m) j = m j := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨dis,rest⟩ := h
    change (footprint l m op).1+(footprint l m op).2 ≤ p+w ∨ p+8 ≤ (footprint l m op).1 at dis
    rw [List.foldl_cons,ih rest]
    exact outside (l := l) (by omega)

theorem initialized (safe : Safe l i m op) (init : (m j).isSome = true) :
    (eval (word l.level.fp) m op j).isSome = true := by
  cases op with
  | copy =>
    obtain ⟨_,_,_,rd,_,_⟩ := safe
    simp only [eval,blit,ptr] at *
    split
    · exact rd.2 _ (by omega)
    · exact init
  | unary _ k =>
    cases k <;> simp only [eval,put,writeLE] <;> split <;> first | rfl | exact init
  | _ => simp only [eval,put,writeLE]; split <;> first | rfl | exact init

theorem SafeList.init (safe : SafeList l i m ops) (init : (m j).isSome = true) :
    ((ops.foldl (eval (word l.level.fp)) m) j).isSome = true := by
  induction ops generalizing m with
  | nil => exact init
  | cons op ops ih =>
    obtain ⟨hd,tl⟩ := safe
    exact ih tl (initialized hd init)

theorem SafeList.tail (pre : List CursorAction) (safe : SafeList l i m (pre ++ ops)) :
    SafeList l i (pre.foldl (eval (word l.level.fp)) m) ops := by
  induction pre generalizing m with
  | nil => exact safe
  | cons op pre ih =>
    rw [List.cons_append,SafeList] at safe
    exact ih safe.2

theorem padded_bound {n x : Nat} (rd : readLE m p n = some x)
    (pad : ∀ k, w ≤ k → k < n → m (p+k) = some 0) : x < 256^w := by
  induction n generalizing p w x with
  | zero => simp only [readLE,Option.some.injEq] at rd; rw [← rd]; exact Nat.pow_pos (by decide)
  | succ n ih =>
    simp only [readLE,bind,Option.bind_eq_some,pure,Option.some.injEq] at rd
    obtain ⟨b,hb,x,hi,rfl⟩ := rd
    cases w with
    | zero =>
      have h := ih (w := 0) hi (fun k _ hk => by rw [Nat.add_assoc]; exact pad _ (by omega) (by omega))
      have lo : b = 0 := Option.some.inj (hb.symm.trans (pad 0 (by omega) (by omega)))
      simp [lo,show x = 0 by simp at h; omega]
    | succ w =>
      have h := ih (w := w) hi (fun k _ hk => by rw [Nat.add_assoc]; exact pad _ (by omega) (by omega))
      have := b.toNat_lt
      rw [Nat.pow_succ]
      omega

theorem lit_zero (pre : List CursorAction) (d : Int) (k : Nat) (hk : k < 8) :
    ((pre ++ [CursorAction.lit d 0]).foldl (eval (word l.level.fp)) m) ((l.atCell d).toNat+k) = some 0 := by
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil,eval,put,show word (residue 0) = 0 by rfl]
  generalize pre.foldl _ m = u
  unfold StackMap.atCell
  generalize (cell (word l.level.fp) d).toNat = addr
  simp [writeLE,hk]

theorem fit_get {d : Int} (init : Defined m (l.atCell d) 8)
    (pad : ∀ k, w ≤ k → k < 8 → m ((l.atCell d).toNat+k) = some 0) :
    (get (word l.level.fp) m d).toNat < 2^(w*8) := by
  obtain ⟨x,rd⟩ := readLE_exists init
  have fit := padded_bound rd pad
  change (word ((readLE m (l.atCell d).toNat 8).getD 0)).toNat < _
  rw [rd,Option.getD_some,byte_power]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) fit

theorem ScalarPlan.layout {f : Func} (plan : ScalarPlan l f i m ops) (safe : SafeList l i m ops) :
    ScalarLayout l f i (ops.foldl (eval (word l.level.fp)) m) := by
  intro scalar
  obtain ⟨dest,pre,post,rfl,low⟩ := plan scalar
  have rest := SafeList.tail (pre ++ [.lit (slot i.d) 0]) safe
  let start := (pre ++ [CursorAction.lit (slot i.d) 0]).foldl (eval (word l.level.fp)) m
  let addr := l.atCell (slot i.d)
  have zero (k : Nat) (hk : k < 8) : start (addr.toNat+k) = some 0 :=
    lit_zero pre (slot i.d) k hk
  rw [List.foldl_append]
  let out := post.foldl (eval (word l.level.fp)) start
  have init : Defined out addr 8 := by
    intro j hj
    apply rest.init
    change (start _).isSome = _
    rw [zero j hj]; rfl
  refine ⟨dest,init,fit_get init ?_⟩
  intro k lo hi
  exact (low.high (Nat.add_le_add_left lo _) (Nat.add_lt_add_left hi _)).trans (zero k hi)

end Dual.CursorAction

namespace Dual
open CursorAction

variable {l : StackMap} {m image : Memory} {v : IR.Registers} {tr : List Event}
  {view : EventView} {mode flags : W} {s : State}

theorem vaarg_run (a : ISA) (b : Bool) (env : Kernel) (ha : s.pc%4 = 0)
    (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (mod : Module) (cur : Cursor) (f : Func) (i : Ins)
    (count : l.level.count = f.regs.size) (input : CursorInput l v m image)
    (safe : SafeList l i image (program mod cur i))
    (plan : ScalarPlan l f i image (program mod cur i)) :
    let out := IR.argImage mod cur i (word l.level.fp) image
    ∃ t, CodePath a b env s (cursorArg mod cur i) t ∧
      DataRel l (argValues l v i out) (IR.argMemory (word l.level.fp) f m out) tr
        t.storage view a mode flags := by
  obtain ⟨t,k,z,p⟩ := actions_run a b env ha fp (h.perms ok) (input.start i h) safe
  exact ⟨t,k,by rw [z]; exact p.data ok count h (plan.layout safe)⟩

end Dual
