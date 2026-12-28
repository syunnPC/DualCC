-- SPDX-License-Identifier: Apache-2.0
import Cells

namespace Dual

def getEnvCode (arm64 flags : Bool) (d : Int := -64) :=
  if arm64 then [arm (if flags then 0xd53b4420 else 0xd53b4400)] else
    frame d ++ memAddr ++ [x86 0x0fae18] ++ access 4 false

def setEnvCode (arm64 flags : Bool) (d : Int := -64) :=
  if arm64 then [arm (if flags then 0xd51b4420 else 0xd51b4400)] else
    writeSlot d ++ frame d ++ memAddr ++ [x86 0x0fae10]

def Storage.replaceEnv (st : Storage) (a : ISA) (flags : Bool) (x : W) :=
  if a.arm && flags then {st with status := x} else {st with control := x}

theorem read_short {m : Memory} {p n w x : Nat} (le : w ≤ n) (fit : x < 256^w) :
    readLE (writeLE m p n x) p w = some x := by
  rw [← readLE_writeLE m p w x fit]
  apply readLE_ext
  intro j lo hi
  simp only [writeLE,if_pos (And.intro lo hi),if_pos (And.intro lo (by omega : j < p+n))]

theorem getEnv_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (flags : Bool) (d : Int) (hd : Scratch d) {l : StackMap} (fp : s.reg a.fp = word l.level.fp)
    (p : Perms l s.storage) (bound : a = .amd64 → s.control.toNat < 65536) :
    ∃ t, CodePath a true env s (getEnvCode a.arm flags d) t ∧
      t.reg 0 = nativeEnv a flags s.storage ∧ PrivateEdit l s.storage t.storage := by
  cases a
  · obtain ⟨u,k,r,_,m⟩ := Projected.addr .amd64 true env s ha d
    obtain ⟨v,g,q,n,_⟩ := Projected.memPtr .amd64 true env u (k.align ha)
    have addr : v.reg 0 = l.atCell d := q.trans (r.trans (by rw [fp]; rfl))
    let w := {v.advance 3 with mem := writeLE v.mem (l.atCell d).toNat 4 v.control.toNat}
    have per := p.scratch_access (d := d) hd
    have size : (l.atCell d).toNat+4 ≤ 2^64 := Nat.le_trans (by omega : (l.atCell d).toNat+4 ≤ (l.atCell d).toNat+8) per.1
    have kept := n.trans m
    have obs : v.observable (l.atCell d).toNat = false := by
      change v.storage.obs _ = _
      rw [kept]; exact (per.2 0 (by decide)).2.2
    have wr : (List.range 4).all (fun j => v.writable ((l.atCell d).toNat+j)) = true := by
      apply List.all_eq_true.mpr
      intro j hj
      change v.storage.wr _ = _
      rw [kept]; exact (per.2 j (Nat.lt_trans (List.mem_range.mp hj) (by decide))).2.1
    have he : X64.eval env (.mxcsr false) (v.advance 3) = some w := by
      simp [X64.eval,State.advance,State.store,State.record,addr,
        guard,wr,obs,size,w]
    have step : CodePath .amd64 true env v [x86 0x0fae18] (w.advance 1) :=
      ⟨⟨⟨_,x3_straight env v 15 174 24 _ w (by intro; rfl) he rfl⟩,rfl,rfl⟩⟩
    let z := w.advance 1
    have ctrl : v.control = s.control := congrArg Storage.control kept
    have valid : z.storage.valid (z.reg 0) 4 false s.control := by
      change z.storage.valid (v.reg 0) _ _ _
      rw [addr]
      refine ⟨size,?_,fun _ => ?_⟩
      · intro j hj
        change v.storage.rd _ = _
        rw [kept]; exact (per.2 j (by omega)).1
      · change readLE (writeLE v.mem (l.atCell d).toNat 4 v.control.toNat) (l.atCell d).toNat 4 = _
        rw [ctrl]; exact readLE_writeLE _ _ _ _ (Nat.lt_trans (bound rfl) (by decide))
    obtain ⟨t,h,y,val⟩ := Projected.memory .amd64 true env z (((k.append g).append step).align ha)
      4 false s.control (by decide) valid (by simp)
    have quiet : z.storage.obs (z.reg ISA.amd64.addr).toNat = false := by
      change v.observable (v.reg 0).toNat = _
      rw [addr]; exact obs
    simp only [Storage.after,quiet,Bool.false_eq_true,if_false] at y
    refine ⟨t,((k.append g).append step).append h,val rfl,?_⟩
    rw [y,← kept]
    refine ⟨fun j hj => ?_,rfl,fun w => w.write _ _ _⟩
    exact if_neg (fun mem => hj (p.valid.scratch_inside (d := d) hd mem.1
      (Nat.lt_of_lt_of_le mem.2 (Nat.add_le_add_left (by decide : 4 ≤ 8) _))))
  · cases flags
    · have k := arm_straight env s ha 0 68 59 213 (.env true false)
        (((wrapper s).advance 4).put 0 s.control) rfl rfl rfl
      exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,.refl _ _⟩
    · have k := arm_straight env s ha 32 68 59 213 (.env true true)
        (((wrapper s).advance 4).put 0 s.status) rfl rfl rfl
      exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,.refl _ _⟩

theorem setEnv_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (flags : Bool) (d : Int) (hd : Scratch d) {l : StackMap} (fp : s.reg a.fp = word l.level.fp)
    (p : Perms l s.storage) (bound : a = .amd64 → (s.reg 0).toNat < 65536) :
    ∃ t, CodePath a true env s (setEnvCode a.arm flags d) t ∧
      PrivateEdit l (s.storage.replaceEnv a flags (s.reg 0)) t.storage := by
  cases a
  · obtain ⟨u,k,m⟩ := scratch_write .amd64 true env ha fp p (d := d) hd
    obtain ⟨v,g,r,_,n⟩ := Projected.addr .amd64 true env u (k.align ha) d
    obtain ⟨w,h,q,z,_⟩ := Projected.memPtr .amd64 true env v ((k.append g).align ha)
    have addr : w.reg 0 = l.atCell d := q.trans (r.trans (by rw [k.fp,fp]; rfl))
    have per := p.scratch_access (d := d) hd
    have kept := z.trans (n.trans m)
    have obs : w.observable (l.atCell d).toNat = false := by
      change w.storage.obs _ = _
      rw [kept]; exact (per.2 0 (by decide)).2.2
    have rd : (List.range 4).all (fun j => w.readable ((l.atCell d).toNat+j)) = true := by
      apply List.all_eq_true.mpr
      intro j hj
      change w.storage.rd _ = _
      rw [kept]; exact (per.2 j (Nat.lt_trans (List.mem_range.mp hj) (by decide))).1
    have size : (l.atCell d).toNat+4 ≤ 2^64 := Nat.le_trans (by omega : (l.atCell d).toNat+4 ≤ (l.atCell d).toNat+8) per.1
    have mem : readLE w.mem (l.atCell d).toNat 4 = some (s.reg 0).toNat := by
      change readLE w.storage.mem _ _ = _
      rw [kept]
      exact read_short (by decide : 4 ≤ 8) (Nat.lt_trans (bound rfl) (by decide))
    let t := {w.advance 3 with control := s.reg 0}
    have he : X64.eval env (.mxcsr true) (w.advance 3) = some t := by
      simp [X64.eval,State.advance,State.load,State.record,addr,
        guard,rd,obs,size,mem,bound rfl,word,t]
    have step : CodePath .amd64 true env w [x86 0x0fae10] (t.advance 1) :=
      ⟨⟨⟨_,x3_straight env w 15 174 16 _ t (by intro; rfl) he rfl⟩,rfl,rfl⟩⟩
    refine ⟨_,((k.append g).append h).append step,?_⟩
    change PrivateEdit l {s.storage with control := s.reg 0} {w.storage with control := s.reg 0}
    rw [kept]
    exact PrivateEdit.write p.valid hd (s.reg 0)
  · cases flags
    · have k := arm_straight env s ha 0 68 27 213 (.env false false)
        {(wrapper s).advance 4 with control := s.reg 0} rfl rfl rfl
      exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,.refl _ _⟩
    · have k := arm_straight env s ha 32 68 27 213 (.env false true)
        {(wrapper s).advance 4 with status := s.reg 0} rfl rfl rfl
      exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,.refl _ _⟩

end Dual
