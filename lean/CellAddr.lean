-- SPDX-License-Identifier: Apache-2.0
import Environment

namespace Dual

def offsetCode (off : Int) := kx off ++ [x86 0x4901c3] ++ ka 15 off ++ [arm 0x8b0f0231]

theorem select_two (a : ISA) (xs ys : Code) (hx : ∀ p ∈ xs, p.family = "X")
    (hy : ∀ p ∈ ys, p.family = "A") :
    selectCode a true (xs ++ ys) = if a.arm then ys else xs := by
  rw [select_append]
  cases a
  · have k : selectCode .amd64 true xs = xs :=
      List.filter_eq_self.mpr fun p hp => beq_iff_eq.mpr (hx p hp)
    have h : selectCode .amd64 true ys = [] :=
      List.filter_eq_nil_iff.mpr fun p hp => by simp [hy p hp,ISA.arm]
    rw [k,h,List.append_nil]; rfl
  · have k : selectCode .arm64 true ys = ys :=
      List.filter_eq_self.mpr fun p hp => beq_iff_eq.mpr (hy p hp)
    have h : selectCode .arm64 true xs = [] :=
      List.filter_eq_nil_iff.mpr fun p hp => by simp [hx p hp,ISA.arm]
    rw [h,k]; rfl

theorem offset_run (a : ISA) (b : Bool) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (off : Int) :
    ∃ t, CodePath a b env s (offsetCode off) t ∧ t.reg a.tmp = cell (s.reg a.tmp) off ∧
      t.reg 2 = s.reg 2 ∧ t.storage = s.storage := by
  let xs := kx off ++ [x86 0x4901c3]
  let ys := ka 15 off ++ [arm 0x8b0f0231]
  have hx : ∀ p ∈ xs, p.family = "X" ∧ accepts [2,17,29,31] p = true := by
    intro p hp; simp [xs,kx] at hp
    rcases hp with rfl|rfl|rfl|⟨_,_,rfl|rfl⟩|rfl <;> exact ⟨rfl,rfl⟩
  have hy : ∀ p ∈ ys, p.family = "A" := by
    intro p hp; simp [ys,ka] at hp; rcases hp with ⟨_,_,rfl⟩|rfl <;> rfl
  have x : ∃ u, Chain .amd64 env s xs u ∧ u.reg 11 = cell (s.reg 11) off ∧ u.reg 2 = s.reg 2 ∧
      u.storage = s.storage := by
    obtain ⟨v,k,z,m,r⟩ := kx_value env s off
    have g := add_X env v 0x49 1 0xc3 11 0 (by intro; rfl)
    refine ⟨added v 11 0,⟨⟨46,by unfold xs; rw [raw_append]; exact k.append g⟩,
      r 5 (by decide) (by decide),r 4 (by decide) (by decide)⟩,?_,r 2 (by decide) (by decide),m⟩
    change v.reg 11 + v.reg 0 = _
    rw [z,r 11 (by decide) (by decide)]; rfl
  have y (v : State) (va : v.pc%4 = 0) : ∃ t, Chain .arm64 env v ys t ∧
      t.reg 17 = cell (v.reg 17) off ∧ t.reg 2 = v.reg 2 ∧ t.storage = v.storage := by
    obtain ⟨u,k,z,m,r⟩ := ka_value env v va off 15 (by decide) (by decide)
    have ua : u.pc%4 = 0 := by have : u.pc = v.pc+32 := k.1; omega
    have g := arm_add env u ua 17 (.inl rfl)
    refine ⟨((wrapper u).advance 4).put 17 (u.reg 17+u.reg 15),
      ⟨⟨10,by unfold ys; rw [raw_append]; exact k.append g⟩,
        r 29 (by decide) (by decide),r 31 (by decide) (by decide)⟩,?_,r 2 (by decide) (by decide),m⟩
    change u.reg 17 + u.reg 15 = _
    rw [z,r 17 (by decide) (by decide)]; rfl
  have eq : offsetCode off = xs ++ ys := by simp only [offsetCode,xs,ys,List.append_assoc]
  have cut : selectCode a true (offsetCode off) = if a.arm then ys else xs := by
    rw [eq]; exact select_two a xs ys (fun p hp => (hx p hp).1) hy
  cases b
  · rw [eq]
    cases a
    · obtain ⟨u,k,z,r,m⟩ := x
      obtain ⟨t,h,j,g⟩ := skip_arm_X env u ys hy
      have l : Chain .amd64 env u ys t := ⟨⟨_,h⟩,j 5 (by decide),j 4 (by decide)⟩
      exact ⟨t,⟨k.append l⟩,(j 11 (by decide)).trans z,(j 2 (by decide)).trans r,g.trans m⟩
    · obtain ⟨n,u,k,ua,m,r⟩ := skip_live_A env s ha xs _ hx
      obtain ⟨t,g,z,j,h⟩ := y u ua
      have l : Chain .arm64 env s xs u := ⟨⟨n,k⟩,r 29 (by decide),r 31 (by decide)⟩
      rw [r 17 (by decide)] at z
      exact ⟨t,⟨l.append g⟩,z,j.trans (r 2 (by decide)),h.trans m⟩
  · cases a
    · obtain ⟨t,k,h⟩ := x; exact ⟨t,⟨by rw [cut]; simp only [ISA.arm,if_true,if_false,Bool.false_eq_true]; exact k⟩,h⟩
    · obtain ⟨t,k,h⟩ := y s ha; exact ⟨t,⟨by rw [cut]; simp only [ISA.arm,if_true,if_false,Bool.false_eq_true]; exact k⟩,h⟩

def Source (s : State) (fp : W) (d : Int) (ind : Bool) (base : W) :=
  if ind then QuietRead s (cell fp d) base else base = cell fp d

theorem Source.transport {s t : State} {fp d ind base} (h : Source s fp d ind base)
    (m : t.storage = s.storage) : Source t fp d ind base := by
  cases ind
  · exact h
  · exact QuietRead.transport h m

theorem cellAddr_run (a : ISA) (b : Bool) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (d : Int) (ind : Bool) (off : Int) (base : W) (rd : Source s (s.reg a.fp) d ind base) :
    ∃ t, CodePath a b env s (cellAddr d ind off) t ∧ t.reg a.tmp = cell base off ∧
      t.reg 2 = s.reg 2 ∧ t.storage = s.storage := by
  cases ind
  · obtain ⟨t,k,z,h⟩ := Projected.addr a b env s ha (d+off)
    refine ⟨t,k,?_,h⟩
    rw [z,show base = cell (s.reg a.fp) d from rd,cell,cell,cell,residue_word,residue_word,
      residue_word,BitVec.ofInt_add,BitVec.add_assoc]
  · obtain ⟨u,k,z,r,m⟩ := Projected.read a b env s ha d base rd
    obtain ⟨v,g,q,n,j⟩ := Projected.fromValue a b env u (k.align ha)
    simp only [cellAddr,Bool.not_true,Bool.false_eq_true,if_false]
    split
    · rename_i eq
      rw [List.append_nil,beq_iff_eq.mp eq]
      exact ⟨v,k.append g,by rw [q,z,cell,residue_word]; simp,j.trans r,n.trans m⟩
    · obtain ⟨t,h,e,f,y⟩ := offset_run a b env v ((k.append g).align ha) off
      exact ⟨t,(k.append g).append h,by rw [e,q,z],f.trans (j.trans r),y.trans (n.trans m)⟩

theorem storeV_run (a : ISA) (b : Bool) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (d off : Int) (base : W) (rd : QuietRead s (cell (s.reg a.fp) d) base)
    (ok : s.storage.valid (cell base off) 8 true (s.reg 0)) :
    ∃ t, CodePath a b env s (storeV d off) t ∧
      t.storage = s.storage.after (cell base off) 8 true (s.reg 0) := by
  obtain ⟨u,k,r,m⟩ := Projected.save a b env s ha
  obtain ⟨v,g,p,j,n⟩ := cellAddr_run a b env u (k.align ha) d true off base
    (by rw [k.fp]; exact rd.transport m)
  obtain ⟨w,h,q,z,y⟩ := Projected.memPtr a b env v ((k.append g).align ha)
  obtain ⟨t,f,e,_⟩ := Projected.memory a b env w (((k.append g).append h).align ha) 8 true
    (s.reg 0) (by decide) (by rw [q,p,z,n,m]; exact ok) (fun _ => y.trans (j.trans r))
  exact ⟨t,((k.append g).append h).append f,by rw [e,q,p,z,n,m]⟩

end Dual
