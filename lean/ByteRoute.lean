-- SPDX-License-Identifier: Apache-2.0
import CallEntry
import PlanProof

namespace Dual

def Outside (p : Nat) (d : W) (n := 8) := p < d.toNat ∨ d.toNat+n ≤ p

theorem poke_out {p : Nat} {d : W} (h : Outside p d) (st : Storage) (x : W) :
    (st.poke d x).mem p = st.mem p :=
  if_neg (by unfold Outside at h; omega)

namespace RegCell

def misses (fp : W) (p : Nat) (j : RegCell) := Outside p (cell fp j.off) j.width

theorem unchanged {fp : W} {p : Nat} (s : State) (m : Memory) (cs : List RegCell)
    (h : ∀ j ∈ cs, misses fp p j) : (cs.foldl (store fp s) m) p = m p := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons,ih _ (fun j hj => h j (by simp [hj]))]
    have out := h c (by simp)
    unfold misses Outside at out
    exact if_neg (by omega)

-- The last store covering the byte determines its value even if earlier
-- copies used the same scratch cell.
def Writes (fp : W) (cs : List RegCell) (p : Nat) (c : RegCell) (i : Nat) :=
  p = (cell fp c.off).toNat+i ∧ i < c.width ∧ ∃ pre post, cs = pre ++ c::post ∧
    ∀ j ∈ post, misses fp p j

theorem Writes.byte {fp cs p c i} (h : Writes fp cs p c i) (s : State) (m : Memory) :
    (cs.foldl (store fp s) m) p = some (c.value s / 256^i).toUInt8 := by
  obtain ⟨rfl,lt,pre,post,rfl,out⟩ := h
  rw [List.foldl_append,List.foldl_cons,unchanged _ _ _ out,store,writeLE,
    if_pos (by omega),Nat.add_sub_cancel_left]

def original (a : ISA) (j : RegCell) :=
  if j.reg = keptArg a then (if a.arm then 8 else 1) else j.reg

theorem bank_value {a : ISA} {j c : RegCell} (s : State) (vec : j.vec = c.vec)
    (reg : (if j.vec then j.reg else j.original a) = c.reg) :
    j.value (bankImage a s) = c.value s := by
  simp only [value,← vec,bankImage,State.put]
  cases e : j.vec <;> simp only [e,Bool.false_eq_true,if_false,if_true] at reg ⊢
  · rw [← reg,original]
    split
    · rename_i h
      cases a <;> simp [keptArg,savedArg,ISA.arm] at h ⊢ <;> simp [h]
    · rename_i h
      simp at h; rw [if_neg h]
  · rw [reg]

end RegCell

theorem probes_out (st : Storage) (fp x : W) (depth n p : Nat)
    (h : ∀ j < n, Outside p (probeAt fp depth (j+1))) :
    (probeMem st fp x depth n).mem p = st.mem p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [probeMem,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      poke_out (h _ (Nat.lt_succ_self _))]
    exact ih (fun j hj => h _ (by omega))

def banks (a : ISA) (fr : Frame) := spillCells (activePlan a fr.x fr.a).cur

-- A stack byte may be in the overflow area, in a caller object reached
-- indirectly, or in unrelated storage outside the new frame.
structure Unspilled (a : ISA) (t : State) (fr : Frame) (p : Nat) : Prop where
  bank : ∀ j ∈ banks a fr, RegCell.misses (newFrame a t) p j
  probes : ∀ j < (fr.depth+4095)/4096, Outside p (probeAt (newFrame a t) fr.depth (j+1))
  fp : Outside p (newFrame a t)
  link : Outside p (if a.arm then t.reg 31-8 else t.reg 4)

theorem Passed.stack_byte {a s t depth c target link} (h : Passed a s t depth c target link)
    (fr : Frame) (p : Nat) (safe : Unspilled a t fr p) :
    (bankStorage a t fr).mem p = (callImage a s depth c target).mem p := by
  have mem : t.storage.mem = (nativeLink a (callImage a s depth c target) (s.reg a.sp) link).mem :=
    by have z := congrArg Storage.mem h.mem; exact z
  change ((banks a fr).foldl (RegCell.store (newFrame a t) (bankImage a t)) (openedImage a t fr.depth).mem) p = _
  rw [RegCell.unchanged _ _ _ safe.bank,openedImage,probes_out _ _ _ _ _ _ safe.probes]
  have bp := safe.fp
  have lr := safe.link
  cases a with
  | amd64 =>
    change Outside p (t.reg ISA.amd64.sp) at lr
    rw [h.sp] at lr
    change Outside p (t.reg 4-8) at bp
    rw [headerMem,poke_out bp,mem]
    exact poke_out lr _ _
  | arm64 =>
    change Outside p (t.reg 31-16) at bp
    change Outside p (t.reg 31-8) at lr
    rw [headerMem,poke_out lr,poke_out bp,mem]
    rfl

inductive Channel (a : ISA) (s t : State) (c : Call) (fr : Frame) : Nat → Nat → Prop where
  | stack {p} (safe : Unspilled a t fr p) : Channel a s t c fr p p
  | reg {p j i k} (written : RegCell.Writes (newFrame a t) (banks a fr) p j i)
      (arg : k ∈ registerCells (c.active a) c.i)
      (vec : j.vec = k.vec) (reg : (if j.vec then j.reg else j.original a) = k.reg) :
      Channel a s t c fr p ((cell (s.reg a.fp) k.off).toNat+i)

theorem Passed.channel {a s t depth c target link} (h : Passed a s t depth c target link)
    {fr p q} (route : Channel a s t c fr p q) :
    (bankStorage a t fr).mem p = (callImage a s depth c target).mem q := by
  cases route with
  | stack safe => exact h.stack_byte _ _ safe
  | @reg j i k written arg vec reg =>
    have lt : i < k.width := by rw [← show j.width = k.width by simp only [RegCell.width,vec]]; exact written.2.1
    have val := readLE_byte (h.args.1 _ arg) lt
    exact (written.byte (bankImage a t) (openedImage a t fr.depth).mem).trans
      (by rw [RegCell.bank_value t vec reg]; exact val.symm)

def unpackOrigin (a : ISA) (t : State) (m : Module) (fr : Frame) :=
  Move.traceByte (newFrame a t) (bankStorage a t fr) (incomingMoves m fr (activePlan a fr.x fr.a))

def packOrigin (a : ISA) (s : State) (depth : Nat) (c : Call) (target : W) :=
  Move.traceByte (s.reg a.fp) (staged a s target) (outgoingMoves depth (c.active a) c.i)

inductive ByteRoute (a : ISA) (s t : State) (depth : Nat) (c : Call) (target : W)
    (m : Module) (fr : Frame) (p : Nat) : Move.Origin → Prop where
  | zero (src : unpackOrigin a t m fr p = .literal 0) : ByteRoute a s t depth c target m fr p (.literal 0)
  | via {j k src} (input : unpackOrigin a t m fr p = .addr j)
      (chan : Channel a s t c fr j k) (output : packOrigin a s depth c target k = src)
      (safe : ∀ q, src = .addr q → Outside q (targetCell a s)) :
      ByteRoute a s t depth c target m fr p src

theorem Passed.byte {a s t depth c target link} (h : Passed a s t depth c target link)
    {m fr p src} (route : ByteRoute a s t depth c target m fr p src) :
    (enteredStorage a t m fr).mem p = Move.byte s.mem src := by
  rw [enteredStorage,Move.trace_exact]
  change Move.byte _ (unpackOrigin _ _ _ _ _) = _
  cases route with
  | zero e => rw [e]; rfl
  | via input chan output safe =>
    rw [input,Move.byte,h.channel chan,callImage,outgoingImage,Move.trace_exact]
    change Move.byte _ (packOrigin _ _ _ _ _ _) = _
    rw [output]
    cases src with
    | literal => rfl
    | addr q => exact poke_out (safe q rfl) _ _

theorem abi_preservation {a s t depth c target link} (h : Passed a s t depth c target link)
    {m fr p src n} (route : ∀ i < n, ByteRoute a s t depth c target m fr (p+i) (.addr (src+i))) :
    (∀ i < n, (enteredStorage a t m fr).mem (p+i) = s.mem (src+i)) ∧
    readLE (enteredStorage a t m fr).mem p n = readLE s.mem src n := by
  have bytes : ∀ i < n, (enteredStorage a t m fr).mem (p+i) = s.mem (src+i) :=
    fun i hi => h.byte (route i hi)
  refine ⟨bytes,?_⟩
  clear route
  induction n generalizing p src with
  | zero => rfl
  | succ n ih =>
    have first := bytes 0 (by omega)
    have tail := ih (p := p+1) (src := src+1) (by
      intro i hi
      rw [Nat.add_assoc,Nat.add_assoc src,Nat.add_comm 1]
      exact bytes _ (by omega))
    simp only [Nat.add_zero] at first
    rw [readLE,readLE,tail,first]

theorem abi_lane_match (m : Module) (sig : Sig) (arm : Bool) (depth j : Nat)
    {arg : Arg} (out : (plan m sig arm depth).args[j]? = some arg) :
    ∃ arg', (plan m sig arm 0).args[j]? = some arg' ∧ arg.ty = arg'.ty ∧
      arg.indirect = arg'.indirect ∧ arg.lanes.map Lane.location = arg'.lanes.map Lane.location := by
  have eq := congrArg (fun args : List Arg => args[j]?) (abi_correspondence m sig arm depth).2.2.2
  simp only [List.getElem?_map,out,Option.map_some] at eq
  obtain ⟨arg',get,h⟩ := Option.map_eq_some.mp eq.symm
  exact ⟨arg',get,(by have he := congrArg Arg.ty h.symm; exact he),(by have he := congrArg Arg.indirect h.symm; exact he),congrArg Arg.lanes h.symm⟩

end Dual
