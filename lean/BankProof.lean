-- SPDX-License-Identifier: Apache-2.0
import Push

namespace Dual

theorem bank_bounds (cur : Cursor) (j : RegCell) (mem : j ∈ spillCells cur) :
    -320 ≤ j.off ∧ j.off + (j.width : Int) ≤ -120 := by
  have all : (spillCells cur).all (fun j => decide (-320 ≤ j.off ∧ j.off + (j.width : Int) ≤ -120)) = true := by
    obtain ⟨win,arm,_⟩ := cur
    change (spillCells ⟨win,arm,false,0,0,0⟩).all _ = true
    cases win <;> cases arm <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp all j mem)

theorem bank_separate (cur : Cursor) :
    (spillCells cur).Pairwise (fun j k => j.off + (j.width : Int) ≤ k.off ∨ k.off + (k.width : Int) ≤ j.off) := by
  obtain ⟨win,arm,_⟩ := cur
  change (spillCells ⟨win,arm,false,0,0,0⟩).Pairwise _
  cases win <;> cases arm <;> decide

theorem bank_addr {fp : W} (lo : 320 ≤ fp.toNat) {cur : Cursor} {j : RegCell}
    (mem : j ∈ spillCells cur) : ((cell fp j.off).toNat : Int) = fp.toNat + j.off := by
  obtain ⟨min,max⟩ := bank_bounds cur j mem
  have hi := fp.isLt
  rw [cell,residue_word,show j.off = -((-j.off).toNat : Int) by omega,BitVec.ofInt_neg,
    BitVec.add_neg_eq_sub]
  simp only [BitVec.toNat_sub,BitVec.toNat_ofInt]
  omega

theorem bank_writes {fp : W} (lo : 320 ≤ fp.toNat) {cur : Cursor} {j : RegCell}
    (mem : j ∈ spillCells cur) {i : Nat} (bound : i < j.width) :
    RegCell.Writes fp (spillCells cur) ((cell fp j.off).toNat+i) j i := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem mem
  refine ⟨rfl,bound,pre,post,eq,?_⟩
  intro k hk
  have sep := bank_separate cur
  rw [eq,List.pairwise_append,List.pairwise_cons] at sep
  have distinct := sep.2.1.1 _ hk
  have a := bank_addr lo mem
  have b := bank_addr (cur := cur) (j := k) lo (by rw [eq]; simp [hk])
  unfold RegCell.misses Outside
  omega

theorem bank_byte (a : ISA) (t : State) (fr : Frame) (lo : 320 ≤ (newFrame a t).toNat)
    {j : RegCell} (mem : j ∈ banks a fr) {i} (bound : i < j.width) :
    (bankStorage a t fr).mem ((cell (newFrame a t) j.off).toNat+i) =
      some (j.value (bankImage a t) / 256^i).toUInt8 :=
  (bank_writes lo mem bound).byte _ _

def hiddenReg (cur : Cursor) := if cur.arm then 8 else if cur.win then 1 else 7

def hiddenSave (cur : Cursor) : RegCell :=
  ⟨false,if cur.arm then 8 else if cur.win then 11 else 7,hiddenCell cur⟩

theorem hidden_out (p : Plan) (i : Ins) (hid : p.hidden = true) :
    (⟨false,hiddenReg p.cur,slot i.d⟩ : RegCell) ∈ registerCells p i := by
  cases arm : p.cur.arm <;> cases win : p.cur.win <;>
    simp [registerCells,hid,hiddenReg,arm,win]

theorem hidden_in (cur : Cursor) : hiddenSave cur ∈ spillCells cur := by
  obtain ⟨win,arm,_⟩ := cur
  change hiddenSave ⟨win,arm,false,0,0,0⟩ ∈ spillCells ⟨win,arm,false,0,0,0⟩
  cases win <;> cases arm <;> exact List.mem_append_left _ (List.Mem.head _)

theorem hidden_channel {a : ISA} {s t depth c target link} (passed : Passed a s t depth c target link)
    {m sig offset fr} (out : c.active a = plan m sig a.arm offset)
    (input : activePlan a fr.x fr.a = plan m sig a.arm 0)
    (profile : (c.active a).cur.arm = a.arm) (hidden : (activePlan a fr.x fr.a).hidden = true)
    (lo : 320 ≤ (newFrame a t).toNat) :
    let fp := newFrame a t
    let p := c.active a
    readLE (callImage a s depth c target).mem (cell (s.reg a.fp) (slot c.i.d)).toNat 8 =
      some (t.reg (hiddenReg p.cur)).toNat ∧
    readLE (bankStorage a t fr).mem (cell fp (hiddenCell (activePlan a fr.x fr.a).cur)).toNat 8 =
      some (t.reg (hiddenReg p.cur)).toNat := by
  have same := abi_correspondence m sig a.arm offset
  have eq : (activePlan a fr.x fr.a).cur = (c.active a).cur := by rw [input,out]; exact same.1.symm
  have hid : (c.active a).hidden = true := by rw [out,same.2.2.1,← input]; exact hidden
  have v := passed.args.1 _ (hidden_out (c.active a) c.i hid)
  dsimp only [RegCell.read,RegCell.value,RegCell.width,Bool.false_eq_true,if_false] at v
  refine ⟨v,?_⟩
  apply slot_bytes
  intro j hj
  have value := bank_byte a t fr lo (hidden_in (activePlan a fr.x fr.a).cur) (i := j) hj
  rw [eq] at value ⊢
  refine value.trans ?_
  cases win : (c.active a).cur.win <;> cases a <;>
    simp [RegCell.value,hiddenSave,hiddenReg,profile,win,ISA.arm,slotByte,bankImage,State.put,keptArg,savedArg]

end Dual

namespace Dual

def Lane.nativeCell (l : Lane) (cur : Cursor) : RegCell :=
  ⟨l.bank == .vec,laneReg cur l false,l.cell⟩

theorem lane_register {p : Plan} (i : Ins) {arg : Arg} {l : Lane}
    (actual : arg ∈ p.args) (lane : l ∈ arg.lanes) (reg : l.bank ≠ .stack) :
    l.nativeCell p.cur ∈ registerCells p i := by
  let pass := if l.bank == .vec then 0 else if !p.cur.arm && laneReg p.cur l false == 1 then 2 else 1
  have belongs : pass ∈ [0,1,2] := by unfold pass; split <;> first | decide | (split <;> decide)
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨pass,belongs,List.mem_flatMap.mpr ⟨arg,actual,
    List.mem_flatMap.mpr ⟨l,lane,?_⟩⟩⟩
  have yes : (l.bank != Bank.stack) = true := by
    cases tag : l.bank <;> first | rfl | exact False.elim (reg tag)
  simp [yes,pass,Lane.nativeCell]

def gpSave (cur : Cursor) (idx : Nat) : RegCell :=
  ⟨false,if !cur.arm && cur.reg idx == 1 then 11 else cur.reg idx,cur.slot .gp idx⟩

theorem gp_original (a : ISA) (cur : Cursor) (idx : Nat) (arm : cur.arm = a.arm)
    (bound : idx < cur.count) : (gpSave cur idx).original a = cur.reg idx := by
  obtain ⟨win,ar,_⟩ := cur
  change ar = a.arm at arm
  subst ar
  have n : idx < 8 := by unfold Cursor.count at bound; split at bound <;> first | omega | (split at bound <;> omega)
  have all : ∀ j : Fin 8, (gpSave ⟨win,a.arm,false,0,0,0⟩ j.val).original a =
      (Cursor.mk win a.arm false 0 0 0).reg j.val := by
    cases a <;> cases win <;> decide
  exact all ⟨idx,n⟩

def Lane.inBank (l : Lane) (cur : Cursor) : Prop :=
  match l.bank with
  | .stack => False
  | .gp => l.idx < cur.count
  | .vec => l.idx < if cur.win && !cur.arm then 4 else 8

theorem lane_spill {a : ISA} {cur : Cursor} {l : Lane}
    (profile : cur.arm = a.arm) (bound : l.inBank cur) :
    ∃ j ∈ spillCells cur, j.off = cur.slot l.bank l.idx ∧ j.vec = (l.nativeCell cur).vec ∧
      (if j.vec then j.reg else j.original a) = (l.nativeCell cur).reg := by
  cases tag : l.bank with
  | stack => simp [Lane.inBank,tag] at bound
  | vec =>
    rw [Lane.inBank,tag] at bound
    refine ⟨⟨true,l.idx,cur.slot .vec l.idx⟩,List.mem_append_right _
      (List.mem_map.mpr ⟨l.idx,List.mem_range.mpr bound,rfl⟩),rfl,?_,?_⟩ <;>
      rw [Lane.nativeCell] <;> simp only [laneReg,tag] <;> rfl
  | gp =>
    rw [Lane.inBank,tag] at bound
    refine ⟨gpSave cur l.idx,List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨l.idx,List.mem_range.mpr bound,rfl⟩)),rfl,?_,?_⟩
    · rw [Lane.nativeCell,tag]; rfl
    · rw [Lane.nativeCell]; simp only [laneReg,tag]; exact gp_original _ _ _ profile bound

theorem bank_correspondence {a s t depth c target link} (passed : Passed a s t depth c target link)
    {m sig offset fr} {arg : Arg} {l : Lane} {k : Nat} (out : c.active a = plan m sig a.arm offset)
    (input : activePlan a fr.x fr.a = plan m sig a.arm 0)
    (profile : (c.active a).cur.arm = a.arm) (lo : 320 ≤ (newFrame a t).toNat)
    (actual : (c.active a).args[k]? = some arg) (lane : l ∈ arg.lanes)
    (bound : l.inBank (c.active a).cur) :
    ∃ param : Arg, (activePlan a fr.x fr.a).args[k]? = some param ∧
      l.location ∈ param.lanes.map Lane.location ∧
      ∀ j < (l.nativeCell (c.active a).cur).width,
        (bankStorage a t fr).mem ((cell (newFrame a t)
          ((activePlan a fr.x fr.a).cur.slot l.bank l.idx)).toNat+j) =
          (callImage a s depth c target).mem ((cell (s.reg a.fp) l.cell).toNat+j) := by
  have eq : (activePlan a fr.x fr.a).cur = (c.active a).cur := by
    rw [input,out]; exact (abi_correspondence m sig a.arm offset).1.symm
  obtain ⟨param,get,_,_,same⟩ := abi_lane_match m sig a.arm offset k (arg := arg) (by rw [← out]; exact actual)
  refine ⟨param,by rw [input]; exact get,by rw [← same]; exact List.mem_map_of_mem lane,?_⟩
  obtain ⟨j,mem,off,vec,reg⟩ := lane_spill profile bound
  have inBank : j ∈ banks a fr := by rw [banks,eq]; exact mem
  have nonstack : l.bank ≠ .stack := by intro e; simp [Lane.inBank,e] at bound
  intro i hi
  have w : i < j.width := by rw [RegCell.width,vec]; exact hi
  rw [eq,← off]
  have cellMem := lane_register c.i (List.mem_of_getElem? actual) lane nonstack
  have written := bank_writes (cur := (activePlan a fr.x fr.a).cur) lo inBank w
  have route := Channel.reg (a := a) (s := s) (t := t) (c := c) (fr := fr)
    (k := l.nativeCell (c.active a).cur) written cellMem vec reg
  exact passed.channel route

end Dual
