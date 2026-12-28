-- SPDX-License-Identifier: Apache-2.0
import Projection
import Templates

namespace Dual

def largeBase (fp : W) (off : Int) (alignment : Nat) :=
  cell fp (off + alignment - 1) &&& -word alignment

def localBase (fp : W) (off : Int) (alignment : Nat) :=
  if alignment > 16 then largeBase fp off alignment else cell fp off

theorem combine_run (a : ISA) (b : Bool) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (op : Scalar) (v : Int) :
    ∃ t, CodePath a b env s (combine op.name v) t ∧
      t.reg 0 = op.value (word (residue v)) (s.reg 0) ∧ t.storage = s.storage := by
  obtain ⟨u,k,r,m⟩ := Projected.save a b env s ha
  obtain ⟨v',l,z,n,q⟩ := Projected.const_keep a b env u (k.align ha) v
  obtain ⟨w,f,y,o,x⟩ := Projected.rhs a b env v' ((k.append l).align ha)
  have pre := (k.append l).append f
  obtain ⟨t,g,e,p⟩ := Projected.scalar a b env w (pre.align ha) op
  exact ⟨t,pre.append g,by rw [e,x,z,y,q,r],p.trans (o.trans (n.trans m))⟩

theorem large_run (a : ISA) (b : Bool) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (off : Int) (alignment u : Nat) :
    ∃ t, CodePath a b env s (large off alignment u) t ∧
      t.reg 0 = largeBase (s.reg a.fp) off alignment + word u ∧ t.storage = s.storage := by
  obtain ⟨x,k,addr,_,m⟩ := Projected.addr a b env s ha (off+alignment-1)
  obtain ⟨y,l,val,n,_⟩ := Projected.toValue a b env x (k.align ha)
  obtain ⟨z,f,h,o⟩ := combine_run a b env y ((k.append l).align ha) .band (-alignment : Int)
  have base : z.reg 0 = largeBase (s.reg a.fp) off alignment := by
    rw [h,Scalar.value,val,addr,residue_word,BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.and_comm]
    rfl
  have pre := (k.append l).append f
  have st := o.trans (n.trans m)
  unfold large
  split
  · rename_i zero
    rw [List.append_nil,beq_iff_eq.mp zero]
    exact ⟨z,pre,by simp [base,word],st⟩
  · obtain ⟨t,g,r,p⟩ := combine_run a b env z (pre.align ha) .add u
    exact ⟨t,pre.append g,by rw [r,Scalar.value,base,residue_word,BitVec.ofInt_natCast,BitVec.add_comm]; rfl,
      p.trans st⟩

theorem local_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (off : Int) (alignment u : Nat) :
    ∃ t, Chain a env s (localCode off alignment u) t ∧
      t.reg 0 = localBase (s.reg a.fp) off alignment + word u ∧ t.storage = s.storage := by
  unfold localCode localBase
  split
  · obtain ⟨t,k,h⟩ := large_run a false env s ha off alignment u
    exact ⟨t,k.toChain,h⟩
  · obtain ⟨v,k,p,_,m⟩ := Seq.addr a env s ha (off+u)
    obtain ⟨t,l,r,n,_⟩ := Seq.toValue a env v (k.align ha)
    refine ⟨t,k.append l,?_,n.trans m⟩
    rw [r,p,cell,cell,residue_word,residue_word,BitVec.ofInt_add,BitVec.ofInt_natCast,BitVec.add_assoc]
    rfl

theorem power_mask (v : W) (k : Nat) :
    v &&& -word (2^k) = (v >>> k) <<< k := by
  have mask : -word (2^k) = BitVec.allOnes 64 <<< k := by
    have two : word (2^k) = BitVec.twoPow 64 k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_twoPow]
      rfl
    rw [two,BitVec.neg_eq_neg_one_mul,BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  rw [mask]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes]
  by_cases h : k ≤ j
  · simp [Nat.not_lt.mpr h,hj,show j-k < 64 by omega,show k+(j-k) = j by omega]
  · simp [Nat.lt_of_not_ge h]

theorem large_formula (fp : W) (off : Int) (a : Nat) :
    largeBase fp off a = (cell fp off + word a - 1) &&& -word a := by
  rw [largeBase,cell,cell,residue_word,residue_word,Int.sub_eq_add_neg,BitVec.ofInt_add,
    BitVec.ofInt_add,BitVec.ofInt_natCast,BitVec.ofInt_neg,← BitVec.add_assoc,← BitVec.add_assoc,
    BitVec.add_neg_eq_sub]
  rfl

private theorem rounded (x a : Nat) (pos : 0 < a) :
    x ≤ roundUp x a ∧ a ∣ roundUp x a ∧ roundUp x a < x+a := by
  have sum := Nat.mod_add_div (x+a-1) a
  have rem := Nat.mod_lt (x+a-1) pos
  unfold roundUp
  rw [Nat.mul_comm _ a]
  exact ⟨by omega,Nat.dvd_mul_right _ _,by omega⟩

private theorem mask_round (v : W) (a : Nat) (pow : a = 2^a.log2)
    (fit : v.toNat+a-1 < 2^64) (small : a < 2^64) (pos : 0 < a) :
    v + word a - 1 &&& -word a = word (roundUp v.toNat a) := by
  have val : (v + word a - 1).toNat = v.toNat+a-1 := by
    rw [← BitVec.add_neg_eq_sub,BitVec.add_assoc,BitVec.add_neg_eq_sub,
      BitVec.toNat_add,BitVec.toNat_sub,show (word a).toNat = a from Nat.mod_eq_of_lt small]
    rw [show (1 : W).toNat = 1 from rfl]
    omega
  conv => lhs; rhs; rw [pow]
  rw [power_mask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,val,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
    ← pow]
  rfl

theorem large_reserved (fp d : Nat) (o : Region) (over : o.align > 16)
    (valid : aligned o.align = true) (room : localDepth d o ≤ fp)
    (high : fp+16 ≤ 2^64) (alignedFP : fp%16 = 0) :
    let depth := localDepth d o
    let base := (largeBase (word fp) (-(depth : Int)) o.align).toNat
    base % o.align = 0 ∧ fp-depth ≤ base ∧ base+o.size ≤ fp-d := by
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
  obtain ⟨⟨pos,bound⟩,pow⟩ := valid
  let depth := localDepth d o
  let low := cell (word fp) (-(depth : Int))
  have dep : d+o.size+(o.align-16) ≤ depth ∧ 16 ∣ depth := by
    unfold depth localDepth
    rw [if_pos over]
    have h := rounded (d+o.size+(o.align-16)) 16 (by decide)
    exact ⟨h.1,h.2.1⟩
  have fits : depth ≤ fp := room
  have lowval : low.toNat = fp-depth := by
    unfold low cell
    rw [residue_word,BitVec.ofInt_neg,BitVec.add_neg_eq_sub]
    simp [word,BitVec.toNat_sub,BitVec.toNat_ofInt]
    omega
  have div : 16 ∣ o.align := by
    have exp : 4 ≤ o.align.log2 := by
      apply Nat.le_of_not_gt
      intro small
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show o.align.log2 ≤ 4 by omega)
      omega
    rw [pow]
    exact Nat.pow_dvd_pow 2 exp
  obtain ⟨above,multiple,below⟩ := rounded low.toNat o.align pos
  have step : 16 ∣ roundUp low.toNat o.align := Nat.dvd_trans div multiple
  have limit : roundUp low.toNat o.align + o.size ≤ fp-d := by omega
  have mask : largeBase (word fp) (-(depth : Int)) o.align = word (roundUp low.toNat o.align) := by
    rw [large_formula]
    exact mask_round low o.align pow (by omega) (by omega) pos
  dsimp only
  rw [mask,show (word (roundUp low.toNat o.align)).toNat = roundUp low.toNat o.align from
    Nat.mod_eq_of_lt (by omega)]
  exact ⟨Nat.mod_eq_zero_of_dvd multiple,by omega,limit⟩

theorem large_local_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (fp d u : Nat) (o : Region) (over : o.align > 16) (valid : aligned o.align = true)
    (inside : u ≤ o.size) (room : localDepth d o ≤ fp)
    (high : fp+16 ≤ 2^64) (alignedFP : fp%16 = 0) (frameReg : s.reg a.fp = word fp) :
    let depth := localDepth d o
    let base := (largeBase (word fp) (-(depth : Int)) o.align).toNat
    ∃ t, Chain a env s (localCode (-(depth : Int)) o.align u) t ∧
      (t.reg 0).toNat = base+u ∧ base%o.align = 0 ∧ fp-depth ≤ base ∧
      base+o.size ≤ fp-d ∧ t.storage = s.storage := by
  let depth := localDepth d o
  obtain ⟨t,k,r,m⟩ := local_run a env s ha (-(depth : Int)) o.align u
  obtain ⟨div,lo,hi⟩ := large_reserved fp d o over valid room high alignedFP
  refine ⟨t,k,?_,div,lo,hi,m⟩
  rw [r,frameReg,localBase,if_pos over,BitVec.toNat_add,
    show (word u).toNat = u from Nat.mod_eq_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by unfold depth; omega)

theorem local_offset_step {f : Func} {r : Nat} {o : Region} (obj : f.objects[r]? = some o) :
    let d := (f.objects.toList.take r).foldl localDepth (320+16*f.regs.size)
    localOffset f r = -(localDepth d o : Int) ∧ f.localAlign r = o.align := by
  have item : f.objects.toList[r]? = some o := by simpa using obj
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp item
  simp only [localOffset,List.take_succ_eq_append_getElem bound,List.foldl_append,
    List.foldl_cons,List.foldl_nil,eq,Func.localAlign,obj,Option.getD_some,and_self]

theorem aligned_site_run {f : Func} {r : Nat} {o : Region} (obj : f.objects[r]? = some o)
    (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (fp u : Nat) (over : o.align > 16) (valid : aligned o.align = true)
    (inside : u ≤ o.size) (high : fp+16 ≤ 2^64) (alignedFP : fp%16 = 0)
    (frameReg : s.reg a.fp = word fp) :
    let d := (f.objects.toList.take r).foldl localDepth (320+16*f.regs.size)
    localDepth d o ≤ fp →
    let base := (localBase (word fp) (localOffset f r) (f.localAlign r)).toNat
    ∃ t, Chain a env s (localCode (localOffset f r) (f.localAlign r) u) t ∧
      (t.reg 0).toNat = base+u ∧ base%o.align = 0 ∧ fp-localDepth d o ≤ base ∧
      base+o.size ≤ fp-d ∧ t.storage = s.storage := by
  intro d room
  obtain ⟨offset,al⟩ := local_offset_step obj
  rw [offset,al,localBase,if_pos over]
  exact large_local_run a env s ha fp d u o over valid inside room high alignedFP frameReg

end Dual
