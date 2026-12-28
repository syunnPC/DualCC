-- SPDX-License-Identifier: Apache-2.0
import JumpSim

namespace Dual

def Level.sp (l : Level) := l.fp-l.depth

theorem Level.Valid.private_bounds {l : Level} (ok : l.Valid) {p} (h : l.privateAt p) :
    l.sp ≤ p ∧ p < l.fp+16 := by
  have := ok.1
  unfold Level.privateAt at h
  unfold sp; omega

-- The split also bounds every discarded frame, including its linkage.
theorem stackLinks.split {m : Memory} {fp parent ret : Nat} (skip : List Suspended)
    {k : Suspended} {tail : List Suspended}
    (links : stackLinks m fp parent ret (skip ++ k::tail)) :
    fp+16 ≤ k.level.sp ∧ k.level.Valid ∧
    (∀ r v, k.caller.values r = some v →
      r < k.level.count ∧ readLE m (k.level.slotAddr r).toNat 8 = some v.toNat) ∧
    stackLinks m k.level.fp parent ret tail ∧
    ∀ c ∈ skip, ∀ p, c.level.privateAt p → fp+16 ≤ p ∧ p < k.level.sp := by
  induction skip generalizing fp with
  | nil =>
    rw [List.nil_append,stackLinks] at links
    exact ⟨Nat.le_of_eq links.2.1,links.1,links.2.2.2.2.1,links.2.2.2.2.2,by simp⟩
  | cons c cs ih =>
    rw [List.cons_append,stackLinks] at links
    obtain ⟨valid,pos,_,_,_,rest⟩ := links
    obtain ⟨le,hk,slots,below,inside⟩ := ih rest
    have lower : fp+16 ≤ c.level.fp := pos ▸ Nat.sub_le _ _
    refine ⟨by omega,hk,slots,below,?_⟩
    intro j hj p hp
    rcases List.mem_cons.mp hj with rfl|mem
    · have addr := valid.private_bounds hp
      unfold Level.sp at addr
      omega
    · have := inside j mem p hp
      omega

def StackMap.resumeAt (l : StackMap) (k : Suspended) (tail : List Suspended) : StackMap :=
  {l with level := k.level, outer := tail, locals := k.caller.locals}

structure Unwind (l : StackMap) (skip : List Suspended) (k : Suspended) (tail : List Suspended) : Prop where
  split : l.outer = skip ++ k::tail
  floor : l.floor ≤ l.level.sp
  warm : Warm (l.resumeAt k tail) l.saved

namespace Unwind

variable {l : StackMap} {skip : List Suspended} {k : Suspended} {tail : List Suspended}
  (u : Unwind l skip k tail)
include u

theorem geometry (ok : l.Valid) :
    l.level.fp+16 ≤ k.level.sp ∧ k.level.Valid ∧
    Slots (l.resumeAt k tail) k.caller.values l.saved ∧
    stackLinks l.saved k.level.fp l.parent l.ret tail ∧
    ∀ c ∈ skip, ∀ p, c.level.privateAt p → l.level.fp+16 ≤ p ∧ p < k.level.sp := by
  apply stackLinks.split skip
  rw [← u.split]
  exact ok.links

theorem pinned {p : Nat} (privateByte : k.level.privateAt p) : l.pinned p :=
  .inr ⟨k,by simp [u.split],privateByte⟩

theorem keep_pin {p : Nat} (pinnedByte : (l.resumeAt k tail).pinned p) : l.pinned p := by
  rcases pinnedByte with h|⟨c,mem,h⟩
  · apply u.pinned
    change ((k.level.fp ≤ p ∧ p < k.level.fp+16) ∨ (k.level.fp ≤ p+320 ∧ p+128 < k.level.fp)) at h
    unfold Level.privateAt; omega
  · exact .inr ⟨c,by rw [u.split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ mem),h⟩

theorem keep_user (ok : l.Valid) {p : Nat} (publicByte : (l.resumeAt k tail).public p) : l.public p := by
  obtain ⟨le,_,_,_,inner⟩ := u.geometry ok
  have floor := u.floor
  have sp : p < l.floor ∨ k.level.sp ≤ p := publicByte.2.2
  have low : l.level.sp ≤ l.level.fp := Nat.sub_le _ _
  have dead : ¬l.level.privateAt p := fun h => by have := ok.level.private_bounds h; omega
  refine ⟨dead,?_,by change p < l.floor ∨ l.level.sp ≤ p; omega⟩
  rintro (header|⟨c,mem,h⟩)
  · exact dead (by unfold Level.privateAt; omega)
  · rw [u.split,List.mem_append,List.mem_cons] at mem
    rcases mem with mem|rfl|mem
    · have := inner c mem p h; omega
    · exact publicByte.1 h
    · exact publicByte.2.1 (.inr ⟨c,mem,h⟩)

theorem stage (ok : l.Valid) (target : (l.resumeAt k tail).Valid) :
    StageSafe l (l.resumeAt k tail) := by
  intro d hd e he
  have ds : Scratch d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl <;> decide
  have es : Scratch e := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> decide
  have pos := (u.geometry ok).1
  have high := target.scratch_offset ds
  have low := ok.scratch_offset es
  have depth := target.level.1
  change l.level.fp+16 ≤ (l.resumeAt k tail).level.fp-(l.resumeAt k tail).level.depth at pos
  unfold Scratch at ds es
  exact .inr (by omega)

theorem data {v m tr st view a mode flags} (ok : l.Valid)
    (h : DataRel l v m tr st view a mode flags) :
    DataRel (l.resumeAt k tail) k.caller.values m tr st view a mode flags := by
  obtain ⟨_,valid,values,_,_⟩ := u.geometry ok
  refine ⟨?_,fun p hp => h.user p (u.keep_user ok hp),fun p hp => h.pinned p (u.keep_pin hp),
    h.trace,h.rd,h.wr,h.obs,h.fp,?_⟩
  · intro r x hv
    obtain ⟨hr,rd⟩ := values r x hv
    refine ⟨hr,Eq.trans ?_ rd⟩
    apply readLE_ext
    exact fun _ lo hi => h.pinned _ (u.pinned (valid.inside hr lo hi).1)
  · intro j lo hi
    change k.level.fp ≤ j+40 at lo
    change j+24 < k.level.fp at hi
    rw [h.pinned j (u.pinned (by unfold Level.privateAt; omega))]
    exact u.warm _ lo hi

end Unwind

end Dual

namespace Dual

structure ModuleModel where
  cert : Certificate
  base : Nat
  world : IR.World

def ModuleModel.focus (d : ModuleModel) (f : Func) (l : StackMap) : Model :=
  ⟨d.cert,d.base,d.world,f,l,d.cert.out.rva d.cert.out.index f.id⟩

def ModuleModel.machine (d : ModuleModel) (a : ISA) (env : Kernel) :=
  a.machine env (d.cert.rom d.base)

abbrev FrameSimRel (a : ISA) (d : ModuleModel) (f : Func) (l : StackMap)
    (q : IR.Config) (s : State) (view : EventView := .raw) :=
  SimRel a (d.focus f l) q s view

def CallStack (l : StackMap) (q : IR.Config) :=
  q.callers = l.outer.map Suspended.caller ∧ stackLinks l.saved l.level.fp l.parent l.ret l.outer

theorem frame_stack {a d f l q s view} (h : FrameSimRel a d f l q s view) : CallStack l q :=
  ⟨h.live.callers,h.valid.stack.links⟩

def resumed (q : IR.Config) (k : Suspended) (tail : List Suspended) :=
  {q with active := k.caller,callers := tail.map Suspended.caller}

structure SavedOuter (d : ModuleModel) (l : StackMap) (q : IR.Config) (p : W) (snap : IR.Snapshot)
    (skip : List Suspended) (k : Suspended) (tail : List Suspended) (f : Func) : Prop where
  unwind : Unwind l skip k tail
  distinct : q.active.generation ≠ snap.generation
  younger : ∀ j ∈ skip, j.caller.generation ≠ snap.generation
  valid : (d.focus f (l.resumeAt k tail)).Valid
  fn : k.caller.fn = f.id
  typed : IR.Typed d.cert.program (resumed q k tail)
  saved : SavedAt (d.focus f (l.resumeAt k tail)) (resumed q k tail) p snap

theorem find_generation {k : Suspended} {g : Nat} (hit : k.caller.generation = g)
    (skip tail : List Suspended) (miss : ∀ j ∈ skip, j.caller.generation ≠ g) :
    ((skip ++ k::tail).map Suspended.caller).dropWhile (·.generation != g) =
      k.caller :: tail.map Suspended.caller := by
  induction skip with
  | nil => simp [List.dropWhile,hit]
  | cons c cs ih =>
    have ne := miss c (by simp)
    simpa [List.dropWhile,ne] using ih (fun j hj => miss j (by simp [hj]))

theorem commit_resumed {d : Model} {q : IR.Config} (valid : d.Valid)
    (fn : q.active.fn = d.f.id) (typed : IR.Typed d.program q) (b r : Nat) (x : W) :
    (IR.commit d.program (IR.update (gotoIR q b) r x)).active.values =
      putValue q.active.values r (zext ((d.f.reg r).width*8) x) := by
  funext j
  change (putValue q.active.values r x j).map (zext (IR.width d.program q j)) = _
  unfold putValue
  split
  · rename_i e
    rw [beq_iff_eq.mp e,Option.map,IR.width,fn,valid.fn]; rfl
  · cases e : q.active.values j with
    | none => rfl
    | some v => rw [Option.map,zext_same (typed _ _ e)]

theorem unwind_restore {a : ISA} {d : ModuleModel} {f g : Func} {l : StackMap}
    {q : IR.Config} {s : State} {view i} (env : Kernel)
    (h : Ready a (d.focus f l) q s i view)
    {p x snap skip k tail} (ptr : q.active.values i.a = some p)
    (arg : q.active.values i.b = some x) (tag : i.tag = .restore)
    (outer : SavedOuter d l q p snap skip k tail g) :
    let z := IR.update (gotoIR (resumed q k tail) snap.block) snap.result (mapResult x)
    ∃ n t, 0 < n ∧ Run (d.machine a env) n s t ∧
      FrameSimRel a d g (l.resumeAt k tail) (IR.commit d.cert.program z) t view := by
  let target := l.resumeAt k tail
  have ok : l.Valid := h.valid.stack
  have valid : target.Valid := outer.valid.stack
  have u := outer.unwind
  have j := outer.saved
  have span : PublicSpan l p 24 false := ⟨j.span.range,
    fun i hi => u.keep_user ok (j.span.visible i hi),j.span.permitted,j.span.silent⟩
  have permit : Perms target s.storage := ⟨valid,h.data.rd,h.data.wr,h.data.obs⟩
  have code := h.code
  simp only [bodyCode,tag] at code
  obtain ⟨n,v,hn,run,pc,fp,sp,val,st,ed,mem⟩ :=
    restore_full_run a env h.align h.data ok h.fp i ptr arg span snap.resume _
      permit (u.stage ok valid) j.pc j.sp j.fp code
  have prev := u.data ok (h.data.scratch ok ed)
  have data := prev.scratch valid ((PrivateEdit.write valid (d := -40) (by decide)
    (mapResult x)).trans (PrivateEdit.write valid (d := -48) (by decide) snap.resume))
  rw [← mem] at data
  obtain ⟨site,member,orig,role,ins,dst,label,loc⟩ := j.site
  have stub := (stub_exact h.checked.templates member ins role).2
  rw [dst,label] at stub
  have loaded := site_loaded h.checked.layout member d.base
  rw [stub] at loaded
  have atStub : v.pc = d.base+site.pc := pc.trans loc
  rw [← atStub] at loaded
  have bias : d.base%4 = 0 := h.valid.bias
  have align : v.pc%4 = 0 := by rw [atStub,Nat.add_mod,bias,(layout_exact h.checked.layout member).1]
  obtain ⟨count,t,_,last,dest,bp,stack,post⟩ := stub_run a env align data valid fp g snap.result
    j.dest (outer.valid.width _) atStub (outer.valid.fits snap.block) loaded
  rw [val] at post
  intro z
  have eq := commit_resumed outer.valid (q := resumed q k tail) outer.fn outer.typed
    snap.block snap.result (mapResult x)
  change (IR.commit d.cert.program z).active.values = _ at eq
  refine ⟨_,t,by omega,steps_append run last,outer.valid,⟨outer.fn,rfl,rfl⟩,?_,?_,?_,
    fun _ => bp.trans fp,fun _ => stack.trans sp⟩
  · intro r y hv
    change (z.active.values r).map (zext (IR.width d.cert.program z r)) = some y at hv
    cases hr : z.active.values r with
    | none => simp [hr] at hv
    | some w =>
      simp [hr] at hv; subst y
      change (zext (IR.width d.cert.program z r) w).toNat < 2^(IR.width d.cert.program z r)
      simp only [zext,BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos _))
  · rw [eq]; exact post
  · have status : (IR.commit d.cert.program z).status = .running := h.running
    simp only [Position,status]
    exact dest

end Dual

namespace Dual

def RestoreOuterOK (d : ModuleModel) (l : StackMap) (q : IR.Config) (i : Ins) :=
  ∀ p snap, q.active.values i.a = some p → q.saved p = some snap →
    d.world.liveJump q p snap.generation = true →
    ∃ skip k tail g, SavedOuter d l q p snap skip k tail g

theorem restore_outer_step {a : ISA} {d : ModuleModel} {f : Func} {l : StackMap}
    {q u : IR.Config} {s : State} {view i} (env : Kernel)
    (h : Ready a (d.focus f l) q s i view)
    (tag : i.tag = .restore) (ok : RestoreOuterOK d l q i)
    (he : IR.evaluate d.cert.program d.world q f i = some u) :
    ∃ n t g target, 0 < n ∧ Run (d.machine a env) n s t ∧
      FrameSimRel a d g target (IR.commit d.cert.program u) t view ∧
      u.callers.length < q.callers.length := by
  have no : i.helper f = none := h.nohelper
  simp only [IR.evaluate,no,tag,IR.transfer,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
    exists_const] at he
  obtain ⟨_,_,p,ptr,x,arg,snap,saved,_,guard,eq⟩ := he
  obtain ⟨skip,k,tail,g,outer⟩ := ok p snap ptr saved (guard_true guard)
  have callers : q.callers = (skip ++ k::tail).map Suspended.caller := by
    rw [← outer.unwind.split]; exact h.live.callers
  have gen : k.caller.generation = snap.generation := outer.saved.generation
  rw [callers,List.dropWhile_cons,if_pos (bne_iff_ne.mpr outer.distinct),
    find_generation gen skip tail outer.younger] at eq
  change some (IR.update (gotoIR (resumed q k tail) snap.block) snap.result (mapResult x)) = some u at eq
  cases eq
  obtain ⟨_,t,pos,run,rel⟩ := unwind_restore env h ptr arg tag outer
  refine ⟨_,t,g,_,pos,run,rel,?_⟩
  change (tail.map Suspended.caller).length < q.callers.length
  rw [callers]; simp; omega

end Dual
