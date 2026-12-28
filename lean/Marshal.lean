-- SPDX-License-Identifier: Apache-2.0
import CursorMem
import PlanProof
import Local

namespace Dual.Move

open CursorAction (base Defined read_word)

def eval (fp : W) (st : Storage) (op : Move) : Storage :=
  {st with mem := match op with
    | .address off a => writeLE st.mem (cell fp (-8)).toNat 8 (largeBase fp off a).toNat
    | .zero d => writeLE st.mem (cell fp d).toNat 8 0
    | .copy d di off e si delta n =>
      blit st.mem (cell (base fp st.mem d di) off).toNat (cell (base fp st.mem e si) delta).toNat n}

def Addr (fp : W) (st : Storage) (d : Int) (ind : Bool) :=
  ind = true → Span st (cell fp d) 8 false ∧ Defined st.mem (cell fp d) 8

def Safe (fp : W) (st : Storage) : Move → Prop
  | .address _ _ => Span st (cell fp (-8)) 8 true
  | .zero d => Span st (cell fp d) 8 true
  | .copy d di off e si delta n =>
    let dst := cell (base fp st.mem d di) off
    let src := cell (base fp st.mem e si) delta
    Addr fp st d di ∧ Addr fp st e si ∧ Span st dst n true ∧ Span st src n false ∧
    Defined st.mem src n ∧ DisjointBytes dst.toNat n src.toNat n ∧
    (di = true → DisjointBytes dst.toNat n (cell fp d).toNat 8) ∧
    (si = true → DisjointBytes dst.toNat n (cell fp e).toNat 8)

def SafeList (fp : W) (st : Storage) : List Move → Prop
  | [] => True
  | op::ops => Safe fp st op ∧ SafeList fp (eval fp st op) ops

theorem source {s : State} {fp d ind} (h : Addr fp s.storage d ind) :
    Source s fp d ind (base fp s.storage.mem d ind) := by
  cases ind with
  | false => rfl
  | true =>
    obtain ⟨r,defn⟩ := h rfl
    exact ⟨⟨r.size,r.perm,fun _ => read_word defn⟩,r.silent 0 (by decide)⟩

theorem run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (op : Move)
    (valid : Safe (s.reg a.fp) s.storage op) :
    ∃ t, CodePath a true env s op.code t ∧ t.storage = eval (s.reg a.fp) s.storage op := by
  cases op with
  | address off alignment =>
    obtain ⟨u,pre,val,mem⟩ := large_run a true env s ha off alignment 0
    change Span _ _ _ _ at valid
    obtain ⟨t,k,st⟩ := Projected.write a true env u (pre.align ha) (-8)
      (by rw [mem,pre.fp]; exact ⟨valid.size,valid.perm,by simp⟩)
    have quiet := valid.silent 0 (by decide)
    rw [Nat.add_zero] at quiet
    rw [mem,pre.fp,val,show word 0 = 0#64 from rfl,BitVec.add_zero] at st
    refine ⟨t,pre.append k,st.trans ?_⟩
    simp only [Storage.after,quiet,Bool.false_eq_true,if_false,if_true]; rfl
  | zero d =>
    obtain ⟨u,pre,val,mem⟩ := Projected.const a true env s ha 0
    change Span _ _ _ _ at valid
    obtain ⟨t,k,st⟩ := Projected.write a true env u (pre.align ha) d
      (by rw [mem,pre.fp]; exact ⟨valid.size,valid.perm,by simp⟩)
    have quiet : s.storage.obs (cell (s.reg a.fp) d).toNat = false := valid.silent 0 (by decide)
    rw [mem,pre.fp,val] at st
    refine ⟨t,pre.append k,st.trans ?_⟩
    simp only [Storage.after,quiet,Bool.false_eq_true,if_false,if_true]; rfl
  | copy d di off e si delta n =>
    obtain ⟨dst,src,wr,rd,init,dis,dd,ds⟩ := valid
    exact copyCells_run a true env s ha ⟨source dst,source src,rd,wr,init,dis,dd,ds⟩

theorem run_list (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (ops : List Move)
    (valid : SafeList (s.reg a.fp) s.storage ops) :
    ∃ t, CodePath a true env s (ops.flatMap code) t ∧
      t.storage = ops.foldl (eval (s.reg a.fp)) s.storage := by
  induction ops generalizing s with
  | nil => exact ⟨s,.nil _ _ _ _,rfl⟩
  | cons op ops ih =>
    obtain ⟨first,rest⟩ := valid
    obtain ⟨u,k,st⟩ := run a env s ha op first
    obtain ⟨t,g,m⟩ := ih u (k.align ha) (by rw [k.fp,st]; exact rest)
    rw [k.fp,st] at m
    rw [List.flatMap_cons]
    exact ⟨t,k.append g,m⟩

-- The scratch pointer introduces computed bytes as well as zero padding.
inductive Origin where
  | literal (b : UInt8)
  | addr (p : Nat)

def origin (fp : W) (st : Storage) (op : Move) (p : Nat) : Origin :=
  match op with
  | .address off a =>
    let dst := (cell fp (-8)).toNat
    if dst ≤ p ∧ p < dst+8 then .literal ((largeBase fp off a).toNat / 256^(p-dst)).toUInt8
    else .addr p
  | .zero d =>
    let dst := (cell fp d).toNat
    if dst ≤ p ∧ p < dst+8 then .literal 0 else .addr p
  | .copy d di off e si delta n =>
    let dst := (cell (base fp st.mem d di) off).toNat
    let src := (cell (base fp st.mem e si) delta).toNat
    if dst ≤ p ∧ p < dst+n then .addr (src+(p-dst)) else .addr p

def traceByte (fp : W) (st : Storage) : List Move → Nat → Origin
  | [],p => .addr p
  | op::ops,p =>
    match traceByte fp (eval fp st op) ops p with
    | .literal b => .literal b
    | .addr j => origin fp st op j

def byte (m : Memory) : Origin → Option UInt8
  | .literal b => some b
  | .addr p => m p

theorem origin_exact (fp : W) (st : Storage) (op : Move) (p : Nat) :
    (eval fp st op).mem p = byte st.mem (origin fp st op p) := by
  cases op <;> simp only [eval,origin,writeLE,blit] <;> split <;> simp [byte]

theorem trace_exact (fp : W) (st : Storage) (ops : List Move) (p : Nat) :
    (ops.foldl (eval fp) st).mem p = byte st.mem (traceByte fp st ops p) := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldl_cons,ih,traceByte]
    cases traceByte fp (eval fp st op) ops p with
    | literal => rfl
    | addr j => exact origin_exact fp st op j

private theorem read_back (mem : Memory) (p : Nat) (v : W) :
    word ((readLE (writeLE mem p 8 v.toNat) p 8).getD 0) = v := by
  rw [readLE_writeLE mem p 8 v.toNat v.isLt,Option.getD_some,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem base_written (fp : W) (mem : Memory) (d : Int) (v : W) :
    base fp (writeLE mem (cell fp d).toNat 8 v.toNat) d true = v := by
  unfold base
  rw [if_pos rfl,CursorAction.get,read_back]

theorem address_read (fp : W) (st : Storage) (off : Int) (a : Nat) :
    base fp (eval fp st (.address off a)).mem (-8) true = largeBase fp off a := by
  simp only [eval,base_written]

theorem aligned_copy (fp : W) (st : Storage) (off : Int) (a : Nat) (delta src : Int)
    (indirect : Bool) (n : Nat) :
    let staged := eval fp st (.address off a)
    (eval fp staged (.copy (-8) true delta src indirect 0 n)).mem =
      blit staged.mem (cell (largeBase fp off a) delta).toNat
        (cell (base fp staged.mem src indirect) 0).toNat n := by
  dsimp only
  rw [← address_read fp st off a]
  rfl

end Dual.Move

namespace Dual

def Moved (a : ISA) (env : Kernel) (s : State) (ps : Code) (ops : List Move) :=
  ∃ t, Chain a env s ps t ∧ t.storage = ops.foldl (Move.eval (s.reg a.fp)) s.storage ∧
    ∀ p, t.mem p = Move.byte s.mem (Move.traceByte (s.reg a.fp) s.storage ops p)

theorem moves_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (ops : List Move) (safe : Move.SafeList (s.reg a.fp) s.storage ops) :
    Moved a env s (project a.arm (ops.flatMap Move.code)) ops := by
  obtain ⟨t,k,m⟩ := Move.run_list a env s ha ops safe
  refine ⟨t,k.toChain,m,fun p => ?_⟩
  change t.storage.mem p = _
  rw [m]; exact Move.trace_exact _ _ _ _

theorem outgoing_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (depth : Nat) (p : Plan) (i : Ins) (profile : p.cur.arm = a.arm)
    (safe : Move.SafeList (s.reg a.fp) s.storage (outgoingMoves depth p i)) :
    Moved a env s (outgoing depth p i) (outgoingMoves depth p i) := by
  rw [outgoing,profile]; exact moves_run a env s ha _ safe

theorem incoming_aligned (m : Module) (fr : Frame) (s : Cursor) (arg : Arg) (j : Nat)
    (over : fr.f.localAlign j > 16) :
    incomingArg m fr s arg true j =
      .address (fr.offsets[j]?.getD 0) (fr.f.localAlign j) ::
      arg.lanes.map (fun l => .copy (-8) true l.off (s.slot l.bank l.idx) arg.indirect 0
        (if arg.indirect then (m.region arg.ty).size else l.size)) := by
  simp [incomingArg,over]

theorem incoming_aligned_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (m : Module) (fr : Frame) (cur : Cursor) (arg : Arg) (j : Nat)
    (over : fr.f.localAlign j > 16) (profile : cur.arm = a.arm)
    (safe : Move.SafeList (s.reg a.fp) s.storage (incomingArg m fr cur arg true j)) :
    Moved a env s (project cur.arm
      (large (fr.offsets[j]?.getD 0) (fr.f.localAlign j) 0 ++ writeSlot (-8) ++
       arg.lanes.flatMap (fun l => copyCells (-8) true l.off (cur.slot l.bank l.idx) arg.indirect 0
        (if arg.indirect then (m.region arg.ty).size else l.size)))) (incomingArg m fr cur arg true j) := by
  have run := moves_run a env s ha _ safe
  rw [← profile,incoming_aligned _ _ _ _ _ over,List.flatMap_cons,List.flatMap_map] at run
  rw [incoming_aligned _ _ _ _ _ over]
  exact run

theorem incoming_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (m : Module) (fr : Frame) (p : Plan) (profile : p.cur.arm = a.arm)
    (safe : Move.SafeList (s.reg a.fp) s.storage (incomingMoves m fr p)) :
    Moved a env s (incoming m fr p) (incomingMoves m fr p) := by
  rw [incoming,profile]; exact moves_run a env s ha _ safe

theorem stack_lane_address (fp : W) (depth off : Nat) :
    cell fp ((off : Int)-depth) = cell (fp-word depth-16) (16+(off : Int)) := by
  rw [cell,cell,residue_word,residue_word,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.ofInt_add,BitVec.ofInt_natCast,
    BitVec.ofInt_natCast]
  change fp + (word off + -word depth) = fp - word depth - 16 + (16 + word off)
  rw [← BitVec.add_assoc (_ - 16),BitVec.sub_add_cancel,← BitVec.add_neg_eq_sub,
    BitVec.add_assoc,BitVec.add_comm (word off)]

theorem win64_shadow (m : Module) (fr : Frame) (p : Plan) (arm : p.cur.arm = false)
    (win : p.cur.win = true) (var : p.cur.variadic = true) :
    ∃ rest, incomingMoves m fr p = .copy 16 false 0 (-320) false 0 32 :: rest := by
  simp [incomingMoves,arm,win,var]

end Dual
