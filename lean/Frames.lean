-- SPDX-License-Identifier: Apache-2.0
import Arithmetic

namespace Dual

theorem residue_word (x : Int) : word (residue x) = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [word,residue,BitVec.toNat_ofNat,BitVec.toNat_ofInt]
  apply Nat.mod_eq_of_lt
  have := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2^64)
  omega

theorem slot_offset {fp n r : Nat} (lo : 320+16*n ≤ fp) (hi : fp < 2^64) (reg : r < n) :
    (cell (word fp) (slot r)).toNat + 320 + 16*(r+1) = fp := by
  rw [cell,residue_word,show slot r = -((320+16*(r+1):Nat):Int) by simp [slot]; omega,
      BitVec.ofInt_neg,BitVec.add_neg_eq_sub]
  simp [word,BitVec.toNat_sub,BitVec.toNat_ofInt]
  omega

theorem readLE_bound {m : Memory} {p n v : Nat} (h : readLE m p n = some v) : v < 256^n := by
  induction n generalizing p v with
  | zero => simp [readLE] at h; simp [← h]
  | succ n ih =>
    simp only [readLE,bind,Option.bind_eq_some,pure,Option.some.injEq] at h
    obtain ⟨b,_,x,k,rfl⟩ := h
    have := b.toNat_lt
    have := ih k
    rw [Nat.pow_succ]
    omega

theorem width_bound {n : Nat} (hw : Width n) : 256^n ≤ 2^64 := by
  simp only [Width,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> decide

theorem byte_power (w : Nat) : 2^(w*8) = 256^w := by rw [Nat.mul_comm,Nat.pow_mul]

theorem zext_same {x : W} {n : Nat} (bound : x.toNat < 2^n) : zext n x = x := by
  apply BitVec.eq_of_toNat_eq
  simp [zext,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt x.isLt]

structure Level where
  fp : Nat
  depth : Nat
  count : Nat
  slotAddr : Nat → W

def Level.Valid (l : Level) :=
  320+16*l.count ≤ l.depth ∧ l.depth ≤ l.fp ∧ l.fp+16 ≤ 2^64 ∧
    l.fp%16 = 0 ∧ l.depth%16 = 0 ∧ ∀ r, l.slotAddr r = cell (word l.fp) (slot r)

def Level.privateAt (l : Level) (j : Nat) := l.fp ≤ j+320+16*l.count ∧ j < l.fp+16

def Level.make (fp depth count : Nat) : Level :=
  ⟨fp,depth,count,fun r => cell (word fp) (slot r)⟩

theorem Level.Valid.slot_eq {l : Level} (h : l.Valid) (r) :
    cell (word l.fp) (slot r) = l.slotAddr r := (h.2.2.2.2.2 r).symm

theorem Level.Valid.addr {l : Level} (h : l.Valid) {r : Nat} (hr : r < l.count) :
    (l.slotAddr r).toNat + 320 + 16*(r+1) = l.fp :=
  by rw [← h.slot_eq]; exact slot_offset (Nat.le_trans h.1 h.2.1) (by have := h.2.2.1; omega) hr

theorem Level.Valid.disjoint {l : Level} (h : l.Valid) {r k : Nat}
    (hr : r < l.count) (hk : k < l.count) (ne : r ≠ k) :
    (l.slotAddr r).toNat+8 ≤ (l.slotAddr k).toNat ∨
    (l.slotAddr k).toNat+8 ≤ (l.slotAddr r).toNat := by
  have := h.addr hr
  have := h.addr hk
  omega

theorem Level.Valid.inside {l : Level} (h : l.Valid) {r : Nat} (hr : r < l.count)
    {j : Nat} (lo : (l.slotAddr r).toNat ≤ j) (hi : j < (l.slotAddr r).toNat+8) :
    l.privateAt j ∧ j+320 ≤ l.fp := by
  have := h.addr hr
  unfold privateAt
  omega

structure Suspended where
  level : Level
  caller : IR.Activation
  resumePC : Nat

def stackLinks (mem : Memory) (base parent ret : Nat) : List Suspended → Prop
  | [] => readLE mem base 8 = some parent ∧ readLE mem (base+8) 8 = some ret
  | h::tail =>
    h.level.Valid ∧ base+16 = h.level.fp-h.level.depth ∧
    readLE mem base 8 = some h.level.fp ∧ readLE mem (base+8) 8 = some h.resumePC ∧
    (∀ r v, h.caller.values r = some v →
      r < h.level.count ∧ readLE mem (h.level.slotAddr r).toNat 8 = some v.toNat) ∧
    stackLinks mem h.level.fp parent ret tail

-- The saved-memory map fixes linkage, incoming banks and suspended private cells.
-- Caller-owned user objects remain writable through ordinary pointers.
structure StackMap where
  level : Level
  outer : List Suspended
  saved : Memory
  parent : Nat
  ret : Nat
  rd : Nat → Bool
  wr : Nat → Bool
  obs : Nat → Bool
  locals : Array W
  floor : Nat := 2^64

def StackMap.pinned (l : StackMap) (p : Nat) :=
  ((l.level.fp ≤ p ∧ p < l.level.fp+16) ∨ (l.level.fp ≤ p+320 ∧ p+128 < l.level.fp)) ∨
    ∃ c ∈ l.outer, c.level.privateAt p

-- Below the active SP, dead stack storage has no live allocation. The
-- lower limit keeps unrelated low-address data in the public domain.
def StackMap.public (l : StackMap) (p : Nat) :=
  ¬l.level.privateAt p ∧ ¬l.pinned p ∧ (p < l.floor ∨ l.level.fp-l.level.depth ≤ p)

structure StackMap.Valid (l : StackMap) : Prop where
  level : l.level.Valid
  links : stackLinks l.saved l.level.fp l.parent l.ret l.outer
  above : ∀ c ∈ l.outer, ∀ p, c.level.privateAt p → l.level.fp+16 ≤ p
  slots : ∀ r < l.level.count, ∀ j < 8,
    let p := (l.level.slotAddr r).toNat+j
    l.rd p = true ∧ l.wr p = true ∧ l.obs p = false
  scratch : ∀ p, l.level.fp ≤ p+128 → p < l.level.fp →
    l.rd p = true ∧ l.wr p = true ∧ l.obs p = false
  header : ∀ j < 16, l.rd (l.level.fp+j) = true ∧ l.obs (l.level.fp+j) = false

def Slots (l : StackMap) (v : IR.Registers) (m : Memory) :=
  ∀ r x, v r = some x → r < l.level.count ∧ readLE m (l.level.slotAddr r).toNat 8 = some x.toNat

def swapFlags (x : W) :=
  ((x &&& (0xfffffffffffc3fff : W)) ||| ((x &&& 0xc000) <<< 2)) ||| ((x &&& 0x30000) >>> 2)

def canonicalArg (nr id : W) (j : Nat) (x : W) :=
  if nr == 56 && id == 257 && j == 2 then swapFlags x else x

-- A Linux event carries six physical registers. Decode selects the logical
-- arguments and the common service number. Volatile events are never changed.
inductive EventView where
  | raw
  | linux (decode : W → Option (W × List Nat))

def EventView.event (v : EventView) (e : Event) :=
  match v,e with
  | .linux decode,.kernel nr args result =>
    match decode nr with
    | none => e
    | some (id,order) => .kernel id (order.map (fun j => canonicalArg nr id j (args[j]?.getD 0))) result
  | _,_ => e

def EventView.events (v : EventView) (tr : List Event) :=
  match v with
  | .raw => tr
  | .linux _ => tr.map v.event

theorem EventView.append (v : EventView) (tr : List Event) (e : Event) :
    v.events (tr ++ [e]) = v.events tr ++ [v.event e] := by
  cases v with
  | raw => rfl
  | linux d => simp only [events,List.map_append,List.map_cons,List.map_nil]

theorem EventView.read (v : EventView) (p : W) (w x : Nat) :
    v.event (.read p w x) = .read p w x := by cases v <;> rfl

theorem EventView.write (v : EventView) (p : W) (w x : Nat) :
    v.event (.write p w x) = .write p w x := by cases v <;> rfl

def nativeEnv (a : ISA) (flags : Bool) (st : Storage) :=
  if a.arm && flags then st.status else st.control

structure FPRel (a : ISA) (mode flags : W) (st : Storage) : Prop where
  mode_eq : mode = envRead a.arm false (nativeEnv a false st)
  flags_eq : flags = envRead a.arm true (nativeEnv a true st)
  reserved : a = .amd64 → st.control.toNat < 65536

def StackMap.work (l : StackMap) (p : Nat) := l.level.fp ≤ p+128 ∧ p < l.level.fp

-- The two signed offset loads read full words after replacing only the low halves.
def Warm (l : StackMap) (m : Memory) :=
  ∀ j, l.level.fp ≤ j+40 → j+24 < l.level.fp → (m j).isSome = true

theorem Warm.write {l : StackMap} {m : Memory} (h : Warm l m) (p n v : Nat) :
    Warm l (writeLE m p n v) := by
  intro j lo hi
  unfold writeLE
  split
  · rfl
  · exact h j lo hi

structure DataRel (l : StackMap) (v : IR.Registers) (m : Memory) (tr : List Event) (st : Storage) (view : EventView) (a : ISA) (mode flags : W) : Prop where
  slots : Slots l v st.mem
  user : ∀ p, l.public p → st.mem p = m p
  pinned : ∀ p, l.pinned p → st.mem p = l.saved p
  trace : view.events st.trace = tr
  rd : st.rd = l.rd
  wr : st.wr = l.wr
  obs : st.obs = l.obs
  fp : FPRel a mode flags st
  warm : Warm l st.mem

def putValue (v : IR.Registers) (r : Nat) (x : W) : IR.Registers :=
  fun j => if j == r then some x else v j

structure AccessOK (l : StackMap) (p : W) (w : Nat) (writing vol : Bool) : Prop where
  range : p.toNat+w ≤ 2^64
  visible : ∀ j < w, l.public (p.toNat+j)
  permitted : ∀ j < w, (if writing then l.wr else l.rd) (p.toNat+j) = true
  observable : l.obs p.toNat = vol

def observe (tr : List Event) (vol : Bool) (ev : Event) :=
  if vol then tr ++ [ev] else tr

namespace DataRel

variable {a : ISA} {mode flags : W} {view : EventView} {l : StackMap} {v : IR.Registers} {m : Memory} {tr : List Event}
  {st : Storage} {s : State} {p x : W} {r w : Nat} {vol : Bool}

theorem slot_read (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid) (hv : v r = some x) :
    QuietRead s (l.level.slotAddr r) x := by
  obtain ⟨hr,k⟩ := h.slots _ _ hv
  have := ok.level.addr hr
  have := ok.level.2.2.1
  refine ⟨⟨by omega,?_,fun _ => k⟩,?_⟩
  · intro j hj; rw [h.rd]; exact (ok.slots r hr j hj).1
  · change s.storage.obs _ = _
    rw [h.obs]; simpa only [Nat.add_zero] using (ok.slots r hr 0 (by decide)).2.2

theorem slot_writable (h : DataRel l v m tr st view a mode flags) (ok : l.Valid) (hr : r < l.level.count) (x : W) :
    st.valid (l.level.slotAddr r) 8 true x := by
  have := ok.level.addr hr
  have := ok.level.2.2.1
  refine ⟨by omega,?_,by simp⟩
  intro j hj; rw [h.wr]; exact (ok.slots r hr j hj).2.1

theorem write (h : DataRel l v m tr st view a mode flags) (ok : l.Valid) (hr : r < l.level.count) (x : W) :
    DataRel l (putValue v r x) m tr (st.after (l.level.slotAddr r) 8 true x) view a mode flags := by
  have silent : st.obs (l.level.slotAddr r).toNat = false := by
    rw [h.obs]; simpa only [Nat.add_zero] using (ok.slots r hr 0 (by decide)).2.2
  simp only [Storage.after,silent,Bool.false_eq_true,if_false,if_true]
  refine ⟨?_,?_,?_,h.trace,h.rd,h.wr,h.obs,⟨h.fp.mode_eq,h.fp.flags_eq,h.fp.reserved⟩,h.warm.write _ _ _⟩
  · intro j y val
    simp only [putValue,beq_iff_eq] at val
    split at val
    · rename_i e; subst j
      cases val
      exact ⟨hr,readLE_writeLE _ _ _ _ x.isLt⟩
    · rename_i ne
      obtain ⟨hj,old⟩ := h.slots j y val
      exact ⟨hj,(readLE_disjoint _ _ (ok.level.disjoint hr hj (Ne.symm ne))).trans old⟩
  · intro j pub
    apply Eq.trans _ (h.user j pub)
    apply if_neg
    exact fun a => pub.1 (ok.level.inside hr a.1 a.2).1
  · intro j pin
    apply Eq.trans _ (h.pinned j pin)
    apply if_neg
    intro a
    have := (ok.level.inside hr a.1 a.2).2
    have := ok.level.addr hr
    rcases pin with k|⟨c,mem,k⟩
    · omega
    · have := ok.above c mem j k
      omega

theorem load (h : DataRel l v m tr st view a mode flags) (ok : AccessOK l p w false vol)
    (rd : readLE m p.toNat w = some x.toNat) :
    st.valid p w false x ∧
    DataRel l v m (observe tr vol (.read p w x.toNat)) (st.after p w false x) view a mode flags := by
  refine ⟨⟨ok.range,?_,?_⟩,h.slots,h.user,h.pinned,?_,h.rd,h.wr,h.obs,⟨h.fp.mode_eq,h.fp.flags_eq,h.fp.reserved⟩,h.warm⟩
  · rw [h.rd]; exact ok.permitted
  · intro _
    apply Eq.trans _ rd
    apply readLE_ext
    intro j lo hi
    apply h.user
    simpa [Nat.add_sub_of_le lo] using ok.visible (j-p.toNat) (by omega)
  · cases vol <;> simp [Storage.after,h.obs,ok.observable,h.trace,observe,EventView.append,EventView.read,EventView.write]

theorem store (h : DataRel l v m tr st view a mode flags) (valid : l.Valid) (ok : AccessOK l p w true vol)
    (fit : x.toNat < 256^w) :
    st.valid p w true x ∧ DataRel l v (writeLE m p.toNat w x.toNat)
      (observe tr vol (.write p w x.toNat)) (st.after p w true x) view a mode flags := by
  have pub (j) (a : p.toNat ≤ j ∧ j < p.toNat+w) : l.public j := by
    simpa [Nat.add_sub_of_le a.1] using ok.visible (j-p.toNat) (by omega)
  refine ⟨⟨ok.range,by rw [h.wr]; exact ok.permitted,by simp⟩,?_,?_,?_,?_,
    h.rd,h.wr,h.obs,⟨h.fp.mode_eq,h.fp.flags_eq,h.fp.reserved⟩,h.warm.write _ _ _⟩
  · intro j y val
    obtain ⟨hj,old⟩ := h.slots j y val
    refine ⟨hj,Eq.trans ?_ old⟩
    apply readLE_ext
    intro k lo hi
    exact if_neg (fun a => (pub k a).1 (valid.level.inside hj lo hi).1)
  · intro j vis
    simp [Storage.after,writeLE,h.user j vis]
  · intro j pin
    exact (if_neg (fun a => (pub j a).2.1 pin)).trans (h.pinned j pin)
  · cases vol <;> simp [Storage.after,h.obs,ok.observable,h.trace,observe,EventView.append,EventView.read,EventView.write,Nat.mod_eq_of_lt fit]

end DataRel
end Dual

namespace Dual

def Scratch (d : Int) := -128 ≤ d ∧ d ≤ -8 ∧ d % 8 = 0
instance (d : Int) : Decidable (Scratch d) := by unfold Scratch; infer_instance

def StackMap.atCell (l : StackMap) (d : Int) := cell (word l.level.fp) d

variable {l : StackMap} {d e : Int} {j : Nat}

theorem StackMap.Valid.scratch_offset (h : l.Valid) (hd : Scratch d) :
    ((l.atCell d).toNat : Int) = (l.level.fp : Int) + d := by
  have := h.level.2.2.1
  have := h.level.1
  have := h.level.2.1
  unfold Scratch at hd
  rw [StackMap.atCell,cell,residue_word,word,← BitVec.ofInt_natCast,← BitVec.ofInt_add,
    BitVec.toNat_ofInt]
  have low : 0 ≤ (l.level.fp : Int)+d := by omega
  have high : (l.level.fp : Int)+d < ((2^64 : Nat) : Int) := by omega
  rw [Int.emod_eq_of_lt low high,Int.toNat_of_nonneg low]

theorem StackMap.Valid.scratch_inside (h : l.Valid) (hd : Scratch d)
    (lo : (l.atCell d).toNat ≤ j) (hi : j < (l.atCell d).toNat+8) : l.work j := by
  have := h.scratch_offset hd
  unfold Scratch at hd
  unfold work
  omega

theorem StackMap.Valid.scratch_disjoint (h : l.Valid) (hd : Scratch d) (he : Scratch e) (ne : d ≠ e) :
    (l.atCell d).toNat+8 ≤ (l.atCell e).toNat ∨ (l.atCell e).toNat+8 ≤ (l.atCell d).toNat := by
  have := h.scratch_offset hd
  have := h.scratch_offset he
  unfold Scratch at hd he
  omega

theorem StackMap.Valid.work_private (h : l.Valid) (p : l.work j) : ¬l.public j ∧ ¬l.pinned j := by
  unfold work at p
  refine ⟨fun pub => pub.1 (by unfold Level.privateAt; omega),?_⟩
  rintro (k|⟨c,mem,k⟩)
  · omega
  · have := h.above c mem j k
    omega

theorem StackMap.Valid.work_slot (h : l.Valid) (p : l.work j) {r : Nat} (hr : r < l.level.count)
    (lo : (l.level.slotAddr r).toNat ≤ j) (hi : j < (l.level.slotAddr r).toNat+8) : False := by
  have := h.level.addr hr
  unfold work at p
  omega

def Storage.putCell (st : Storage) (l : StackMap) (d : Int) (x : W) :=
  {st with mem := writeLE st.mem (l.atCell d).toNat 8 x.toNat}

structure Perms (l : StackMap) (st : Storage) : Prop where
  valid : l.Valid
  rd : st.rd = l.rd
  wr : st.wr = l.wr
  obs : st.obs = l.obs

theorem Perms.scratch_access {st : Storage} (h : Perms l st) (hd : Scratch d) :
    (l.atCell d).toNat+8 ≤ 2^64 ∧ ∀ j < 8,
      let p := (l.atCell d).toNat+j
      st.rd p = true ∧ st.wr p = true ∧ st.obs p = false := by
  have := h.valid.scratch_offset hd
  have := h.valid.level.2.2.1
  refine ⟨by unfold Scratch at hd; omega,?_⟩
  intro i hi
  rw [h.rd,h.wr,h.obs]
  have wi := h.valid.scratch_inside hd (j := (l.atCell d).toNat+i) (by omega) (by omega)
  exact h.valid.scratch _ wi.1 wi.2

theorem Perms.scratch_writable {st : Storage} (h : Perms l st) (hd : Scratch d) (x : W) :
    st.valid (l.atCell d) 8 true x ∧ st.obs (l.atCell d).toNat = false := by
  obtain ⟨sz,ok⟩ := h.scratch_access hd
  exact ⟨⟨sz,fun j hj => (ok j hj).2.1,by simp⟩,(ok 0 (by decide)).2.2⟩

structure PrivateEdit (l : StackMap) (st u : Storage) : Prop where
  outside : ∀ p, ¬l.work p → u.mem p = st.mem p
  same : u = {st with mem := u.mem}
  warm : Warm l st.mem → Warm l u.mem

theorem PrivateEdit.refl (l : StackMap) (st : Storage) : PrivateEdit l st st :=
  ⟨fun _ _ => rfl,rfl,id⟩

theorem PrivateEdit.trans {st u v : Storage} (h : PrivateEdit l st u) (k : PrivateEdit l u v) :
    PrivateEdit l st v := by
  refine ⟨fun p hp => (k.outside p hp).trans (h.outside p hp),?_,fun w => k.warm (h.warm w)⟩
  calc
    v = {u with mem := v.mem} := k.same
    _ = _ := by rw [h.same]

theorem PrivateEdit.write {st : Storage} (h : l.Valid) (hd : Scratch d) (x : W) :
    PrivateEdit l st (st.putCell l d x) :=
  ⟨fun _ hp => if_neg (fun q => hp (h.scratch_inside hd q.1 q.2)),rfl,fun w => w.write _ _ _⟩

theorem DataRel.perms {a v m tr st view mode flags} (h : DataRel l v m tr st view a mode flags)
    (ok : l.Valid) : Perms l st := ⟨ok,h.rd,h.wr,h.obs⟩

theorem DataRel.scratch {a v m tr st view mode flags u} (h : DataRel l v m tr st view a mode flags)
    (ok : l.Valid) (ed : PrivateEdit l st u) : DataRel l v m tr u view a mode flags := by
  rw [ed.same]
  refine ⟨?_,fun p hp => (ed.outside p (fun w => (ok.work_private w).1 hp)).trans (h.user p hp),
    fun p hp => (ed.outside p (fun w => (ok.work_private w).2 hp)).trans (h.pinned p hp),
    h.trace,h.rd,h.wr,h.obs,⟨h.fp.mode_eq,h.fp.flags_eq,h.fp.reserved⟩,ed.warm h.warm⟩
  intro r x hv
  obtain ⟨hr,rd⟩ := h.slots _ _ hv
  exact ⟨hr,(readLE_ext fun j lo hi => ed.outside j (fun w => ok.work_slot w hr lo hi)).trans rd⟩

end Dual
