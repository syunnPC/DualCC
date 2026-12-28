-- SPDX-License-Identifier: Apache-2.0
import Records
import Resume

namespace Dual

theorem single_copy {d f : Int} {di si : Bool} {off delta : Int}
    (hd : ((if di then 0 else d)+off) % 8 = 0)
    (hs : ((if si then 0 else f)+delta) % 8 = 0) :
    copyCells d di off f si delta 8 = chunk d di off f si delta 8 := by
  rw [copyCells,copyCells.copy.eq_2,if_neg (by decide)]
  simp only [copyWidth,Int.natCast_zero,Int.add_zero,Nat.sub_zero]
  have size : moveWidth ((if di then 0 else d)+off) ((if si then 0 else f)+delta) 8 = 8 := by
    simp [moveWidth,List.find?,hd,hs]
  rw [size,copyCells.copy.eq_2,if_pos (by decide),List.append_nil]

variable {a : ISA} {s : State} {l target : StackMap} {m : Memory} {tr : List Event}
  {v : IR.Registers} {view : EventView} {mode flags p x : W} {w : Words}

theorem DataRel.readField (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (env : Kernel) (ha : s.pc%4 = 0)
    {r : Nat} (ptr : v r = some p) (span : PublicSpan l p 24 false) (off : Nat) (sz : off+8 ≤ 24)
    (al : (off : Int) % 8 = 0) (rd : readLE m (p.toNat+off) 8 = some x.toNat)
    {d : Int} (hd : Scratch d) (known : Known l s.storage w) :
    ∃ t, Chain a env s (copyCells d false 0 (slot r) true off 8) t ∧
      PrivateEdit l s.storage t.storage ∧ Known l t.storage (setWord w d x) := by
  have mem := span.field off sz
  rw [← cell_field span.range (off := off) (by omega)] at rd
  obtain ⟨read,_⟩ := h.load mem rd
  have dest := (h.perms ok).scratch_writable hd x
  have source := h.slot_read ok ptr
  rw [← ok.level.slot_eq,← fp] at source
  obtain ⟨t,k,z⟩ := chunk_run a false env s ha (dst := d) (di := false)
    (src := slot r) (si := true) (dp := cell (s.reg a.fp) d) (sp := p) 0 off
    (w := 8) (by decide) rfl source x read
    (by rw [cell_zero,fp]; exact dest.1) (by rw [h.obs]; exact mem.observable)
    (by rw [cell_zero,fp]; exact dest.2)
  rw [cell_zero,fp] at z
  have eq : t.storage = s.storage.putCell l d x := z
  rw [single_copy (by simpa using hd.2.2) (by simpa using al)]
  exact ⟨t,k.toChain,by rw [eq]; exact .write ok hd _,by rw [eq]; exact known.write (h.perms ok) hd _⟩

def restoreReads (i : Ins) :=
  ([0,8,16].flatMap fun j : Int => copyCells (-8-j) false 0 (slot i.a) true j 8) ++
  imm (-32) "eq" (slot i.b) 0 ++ binary (-32) "or" (slot i.b) (-32)

def mapResult (x : W) := if x == 0 then (1 : W) else x

theorem restore_reads (a : ISA) (env : Kernel) (ha : s.pc%4 = 0)
    (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (i : Ins) (ptr : v i.a = some p) (arg : v i.b = some x)
    (span : PublicSpan l p 24 false) (pc sp bp : W)
    (rpc : readLE m p.toNat 8 = some pc.toNat) (rsp : readLE m (p.toNat+8) 8 = some sp.toNat)
    (rbp : readLE m (p.toNat+16) 8 = some bp.toNat) :
    ∃ t, Chain a env s (restoreReads i) t ∧ PrivateEdit l s.storage t.storage ∧
      QuietRead t (l.atCell (-8)) pc ∧ QuietRead t (l.atCell (-16)) sp ∧
      QuietRead t (l.atCell (-24)) bp ∧ QuietRead t (l.atCell (-32)) (mapResult x) := by
  have rd := h.slot_read ok arg
  rw [← ok.level.slot_eq] at rd
  have init := Known.single (h.slots _ _ arg).1 rd
  obtain ⟨u,k,e,c⟩ := h.readField ok fp env ha ptr span 0 (by decide) (by decide) rpc
    (d := -8) (by decide) init
  obtain ⟨v',g,f,q⟩ := (h.scratch ok e).readField ok (k.fp.trans fp) env (k.align ha) ptr span
    8 (by decide) (by decide) rsp (d := -16) (by decide) c
  have pre := k.append g
  obtain ⟨y,j,z,o⟩ := (h.scratch ok (e.trans f)).readField ok (pre.fp.trans fp) env (pre.align ha)
    ptr span 16 (by decide) (by decide) rbp (d := -24) (by decide) q
  have first := pre.append j
  have ed := (e.trans f).trans z
  have low : slot i.b ≤ -320 := by unfold slot; omega
  have neq : slot i.b ≠ -104 := by omega
  have val : setWord (setWord (setWord (oneWord (slot i.b) x) (-8) pc) (-16) sp) (-24) bp
      (slot i.b) = some x := by
    simp [setWord,oneWord,show slot i.b ≠ -8 by omega,show slot i.b ≠ -16 by omega,
      show slot i.b ≠ -24 by omega]
  have test := imm_run .eq (d := -32) (by decide) val neq 0
  have both := test.append (binary_run (.scalar .bor) (d := -32) (by decide) (e := slot i.b)
    (x := x) (by simp only [setWord,if_neg (show slot i.b ≠ -32 by omega),if_neg neq]; exact val)
    (f := -32) rfl)
  obtain ⟨t,l',e',known⟩ := both a false env l y (first.align ha) (first.fp.trans fp)
    (ed.perms (h.perms ok)) o
  refine ⟨t,?_,ed.trans e',(known (-8) pc rfl).2,(known (-16) sp rfl).2,
    (known (-24) bp rfl).2,(known (-32) (mapResult x) ?_).2⟩
  · have tail : Chain a env y (imm (-32) "eq" (slot i.b) 0 ++ binary (-32) "or" (slot i.b) (-32)) t :=
      l'.toChain
    simpa only [restoreReads,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
      using first.append tail
  · change some (x ||| (if x == 0 then (1 : W) else 0)) = _
    cases hx : (x == 0)
    · simp only [mapResult,hx,Bool.false_eq_true,if_false]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    · rw [beq_iff_eq.mp hx]; rfl

theorem move_to_saved (a : ISA) (env : Kernel) (ha : s.pc%4 = 0)
    (fp : s.reg a.fp = word l.level.fp) (p : Perms target s.storage)
    (base : QuietRead s (l.atCell (-24)) (word target.level.fp))
    {off src : Int} (hd : Scratch off) (hs : Scratch src) (rd : QuietRead s (l.atCell src) x) :
    ∃ t, Chain a env s (copyCells (-24) true off src false 0 8) t ∧
      t.storage = s.storage.putCell target off x := by
  obtain ⟨wr,silent⟩ := p.scratch_writable hd x
  obtain ⟨t,k,m⟩ := chunk_run a false env s ha (dst := -24) (di := true)
    (src := src) (si := false) (dp := word target.level.fp) (sp := l.atCell src) off 0 (w := 8)
    (by decide) (by rw [fp]; exact base) (by rw [fp]; rfl) x
    (by rw [cell_zero]; exact rd.1) wr (by rw [cell_zero]; exact rd.2) silent
  rw [single_copy (by simpa using hd.2.2) (by simpa using hs.2.2)]
  exact ⟨t,k.toChain,m⟩

theorem QuietRead.keep {t : State} {d : Int} {y : W}
    (rd : QuietRead s p x) (m : t.storage = s.storage.putCell target d y)
    (sep : DisjointBytes (target.atCell d).toNat 8 p.toNat 8) : QuietRead t p x := by
  change t.storage.valid p 8 false x ∧ t.storage.obs _ = false
  rw [m]
  exact ⟨⟨rd.1.1,rd.1.2.1,fun _ => (readLE_disjoint _ _ sep).trans (rd.1.2.2 rfl)⟩,rd.2⟩

theorem QuietRead.fresh {t : State} {d : Int}
    (p : Perms target s.storage) (hd : Scratch d)
    (m : t.storage = s.storage.putCell target d x) : QuietRead t (target.atCell d) x := by
  have nil : Known target s.storage (fun _ => none) := by intro _ _ h; contradiction
  have k := nil.write p hd x
  rw [← m] at k
  exact (k d x (by simp [setWord])).2

def StageSafe (l target : StackMap) :=
  ∀ d ∈ ([-40,-48] : List Int), ∀ e ∈ ([-8,-16,-24] : List Int),
    DisjointBytes (target.atCell d).toNat 8 (l.atCell e).toNat 8

theorem stage_self (ok : l.Valid) : StageSafe l l := by
  intro d hd e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd he
  rcases hd with rfl|rfl <;> rcases he with rfl|rfl|rfl <;>
    exact ok.scratch_disjoint (by decide) (by decide) (by decide)

theorem restore_full_run (a : ISA) (env : Kernel) (ha : s.pc%4 = 0)
    (h : DataRel l v m tr s.storage view a mode flags) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (i : Ins) (ptr : v i.a = some p) (arg : v i.b = some x)
    (span : PublicSpan l p 24 false) (pc sp : W) (permit : Perms target s.storage) (safe : StageSafe l target)
    (rpc : readLE m p.toNat 8 = some pc.toNat) (rsp : readLE m (p.toNat+8) 8 = some sp.toNat)
    (rbp : readLE m (p.toNat+16) 8 = some (word target.level.fp).toNat)
    {rom : ROM} (code : At rom s.pc (raw (restore i))) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧ t.pc = pc.toNat ∧
      t.reg a.fp = word target.level.fp ∧ t.reg a.sp = sp ∧ t.reg 0 = mapResult x ∧
      ∃ st, PrivateEdit l s.storage st ∧
      t.storage = (st.putCell target (-40) (mapResult x)).putCell target (-48) pc := by
  obtain ⟨u,k,m1,tgt,stack,base,value⟩ := restore_reads a env ha h ok fp i ptr arg span pc sp _ rpc rsp rbp
  have per : Perms target u.storage := by rw [m1.same]; exact ⟨permit.valid,permit.rd,permit.wr,permit.obs⟩
  obtain ⟨w,g,m2⟩ := move_to_saved a env (k.align ha) (k.fp.trans fp) per base (off := -40)
    (by decide) (by decide) value
  have first := k.append g
  have kept := safe (-40) (by decide)
  have bp := base.keep m2 (kept _ (by decide))
  have st := stack.keep m2 (kept _ (by decide))
  have per' : Perms target w.storage := by rw [m2]; exact ⟨per.valid,per.rd,per.wr,per.obs⟩
  obtain ⟨z,j,m3⟩ := move_to_saved a env (first.align ha) (first.fp.trans fp) per' bp (off := -48)
    (by decide) (by decide) (tgt.keep m2 (kept _ (by decide)))
  have head := first.append j
  have pre : Chain a env s (restoreSetup i) z := head
  rw [restore_split] at code
  obtain ⟨n,run,tail⟩ := pre.split code
  have val := (QuietRead.fresh per (by decide) m2).keep m3
    (permit.valid.scratch_disjoint (by decide) (by decide) (by decide))
  obtain ⟨j',t,pos,endRun,dest,f,r,y,eq⟩ := resume_run a env (pre.align ha) (word target.level.fp) sp pc x
    (by rw [pre.fp,fp]; exact bp.keep m3 (safe _ (by decide) _ (by decide)))
    (by rw [pre.fp,fp]; exact st.keep m3 (safe _ (by decide) _ (by decide)))
    (QuietRead.fresh per' (by decide) m3) val tail
  exact ⟨_,t,by omega,steps_append run endRun,dest,f,r,y,u.storage,m1,by rw [eq,m3,m2]⟩

end Dual
