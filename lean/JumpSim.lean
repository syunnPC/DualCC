-- SPDX-License-Identifier: Apache-2.0
import Relation

namespace Dual

theorem jumpRecord_reads (m : Memory) (p pc sp fp : W) :
    let out := IR.jumpRecord m p pc sp fp
    readLE out p.toNat 8 = some pc.toNat ∧ readLE out (p.toNat+8) 8 = some sp.toNat ∧
    readLE out (p.toNat+16) 8 = some fp.toNat := by
  unfold IR.jumpRecord
  dsimp only
  rw [readLE_disjoint _ _ (Or.inr (by omega)),readLE_disjoint _ _ (Or.inr (by omega)),
    readLE_writeLE _ _ _ _ pc.isLt,readLE_disjoint _ _ (Or.inr (by omega)),
    readLE_writeLE _ _ _ _ sp.isLt,readLE_writeLE _ _ _ _ fp.isLt]
  exact ⟨rfl,rfl,rfl⟩

theorem SavedAt.keep {d q p snap} (h : SavedAt d q p snap) {u : IR.Config}
    (gen : u.active.generation = q.active.generation)
    (bytes : ∀ j, p.toNat ≤ j → j < p.toNat+24 → u.memory j = q.memory j) :
    SavedAt d u p snap := by
  refine ⟨gen.trans h.generation,h.span,Eq.trans ?_ h.pc,Eq.trans ?_ h.sp,Eq.trans ?_ h.fp,h.dest,h.site⟩
  all_goals apply readLE_ext; intros; apply bytes <;> omega

end Dual

namespace Dual.Ready

variable {a : ISA} {d : Model} {q u : IR.Config} {s : State} {i : Ins} {view : EventView}
  (h : Ready a d q s i view)
include h

theorem finishJump (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (b r : Nat) (x : W) (active : u.active = IR.assign (IR.gotoBlock q.active b) r x)
    (callers : u.callers = q.callers) (status : u.status = .running)
    {n t} (pos : 0 < n) (run : Run (d.machine a env) n s t) (pc : t.pc = d.base+d.link.label d.f.id b)
    (fp : t.reg a.fp = s.reg a.fp) (sp : t.reg a.sp = s.reg a.sp)
    (post : DataRel d.stack (putValue q.active.values r (zext ((d.f.reg r).width*8) x))
      u.memory u.trace t.storage view a u.mode u.flags) :
    Advances a env d q (IR.commit d.program u) s view := by
  refine ⟨n,t,run,⟨h.valid,?_,IR.ir_preservation step,?_,?_,fun _ => fp.trans h.fp,fun _ => sp.trans h.sp⟩,.inl pos⟩
  · exact ⟨by change u.active.fn = _; rw [active]; exact h.live.fn,
      by change u.active.locals = _; rw [active]; exact h.live.locals,callers.trans h.live.callers⟩
  · have eq : (IR.commit d.program u).active.values =
        (IR.commit d.program (IR.update (nextIR q) r x)).active.values := by
      simp only [IR.commit,IR.width,active]; rfl
    rw [eq,h.toSimRel.assignment]
    exact post
  · have st : (IR.commit d.program u).status = .running := status
    simp only [Position,st]
    change t.pc = d.base+d.rva u.active.block u.active.index
    rw [active]
    change t.pc = d.base+d.rva b 0
    rw [h.valid.entry,pc]

theorem save_step (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (tag : i.tag = .save) (ok : SaveOK d q i) (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
    exists_const] at he
  obtain ⟨_,_,p,ptr,_,_,rfl⟩ := he
  have code := h.code
  simp only [bodyCode,tag] at code
  have dest : i.d < d.stack.level.count := by
    rw [h.valid.count]; exact h.placed.dst (by simp [Ins.operands,tag])
  obtain ⟨n,t,pos,run,pc,f,r,post⟩ := save_run a env h.align h.data h.valid.stack h.fp d.f i ptr
    (ok.span p ptr) dest (h.valid.width _) h.pc (h.valid.fits i.b) code
  apply h.finishJump env step i.b i.d 0 rfl rfl h.running pos run pc f r
  rw [h.fp,h.sp,← ok.stack,← ok.frame,← ok.resume] at post
  rw [show zext ((d.f.reg i.d).width*8) 0 = 0 by simp [zext]]
  exact post

theorem save_snapshot (tag : i.tag = .save) (ok : SaveOK d q i)
    (he : IR.evaluate d.program d.world q d.f i = some u)
    {p : W} (ptr : q.active.values i.a = some p) (rd : PublicSpan d.stack p 24 false)
    {site : Site} (member : site ∈ d.cert.out.sites) (role : site.group.role = "resume")
    (ins : instructionAt d.program.funcs site.group = some (d.f,i))
    (loc : site.pc = stubPC d.f i (d.here q)) :
    ∃ snap, (IR.commit d.program u).saved p = some snap ∧ SavedAt d (IR.commit d.program u) p snap := by
  simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
    exists_const] at he
  obtain ⟨_,_,b,hb,_,_,rfl⟩ := he
  have same := Option.some.inj (hb.symm.trans ptr)
  subst b
  let snap := IR.Snapshot.mk (d.world.resume q) q.active.generation i.b i.d
  have reads := jumpRecord_reads q.memory p (d.world.resume q) (d.world.sp q) (d.world.fp q)
  refine ⟨snap,?_,rfl,rd,reads.1,?_,?_,?_,site,member,i,role,ins,rfl,rfl,?_⟩
  · change (if p == p then some snap else q.saved p) = some snap
    simp
  · rw [← ok.stack]; exact reads.2.1
  · rw [← ok.frame]; exact reads.2.2
  · rw [h.valid.count]; exact h.placed.dst (by simp [Ins.operands,tag])
  · have valid := Array.all_eq_true_iff_forall_mem.mp h.checked.layout site member
    simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
    have extent : d.base+d.cert.out.link.stop < 2^64 := h.valid.extent
    have lim := valid.1.1.2
    change (d.world.resume q).toNat = _
    rw [ok.resume,← loc]; exact Nat.mod_eq_of_lt (by omega)

theorem restore_step (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (tag : i.tag = .restore) (ok : RestoreOK d q i) (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,IR.transfer,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
    exists_const] at he
  obtain ⟨_,_,p,ptr,x,arg,snap,saved,_,guard,eq⟩ := he
  have j := ok p snap ptr saved (guard_true guard)
  simp only [List.dropWhile,j.generation,bne_self_eq_false,reduceCtorEq,if_false,pure,Option.some.injEq] at eq
  subst u
  have code := h.code
  simp only [bodyCode,tag] at code
  obtain ⟨n,v,_,run,pc,fp,sp,val,st,ed,m⟩ := restore_full_run a env h.align h.data h.valid.stack h.fp i
    ptr arg j.span snap.resume _ (h.data.perms h.valid.stack) (stage_self h.valid.stack) j.pc j.sp j.fp code
  have data := h.data.scratch h.valid.stack ((ed.trans (PrivateEdit.write h.valid.stack
    (d := -40) (by decide) (mapResult x))).trans (PrivateEdit.write h.valid.stack (d := -48) (by decide) snap.resume))
  rw [← m] at data
  obtain ⟨site,mem,orig,role,ins,dst,label,loc⟩ := j.site
  have stub := (stub_exact h.checked.templates mem ins role).2
  rw [dst,label] at stub
  have loaded := site_loaded h.checked.layout mem d.base
  rw [stub] at loaded
  have atStub := pc.trans loc
  rw [← atStub] at loaded
  have align : v.pc%4 = 0 := by
    rw [atStub,Nat.add_mod,h.valid.bias,(layout_exact h.checked.layout mem).1]
  obtain ⟨k,t,pos,r,target,f,b,post⟩ := stub_run a env align data h.valid.stack fp d.f snap.result
    j.dest (h.valid.width _) atStub (h.valid.fits snap.block) loaded
  rw [val] at post
  exact h.finishJump env step snap.block snap.result (mapResult x) rfl rfl h.running (by omega)
    (steps_append run r) target (f.trans (fp.trans h.fp.symm)) (b.trans (sp.trans h.sp.symm)) post

end Dual.Ready
