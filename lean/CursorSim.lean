-- SPDX-License-Identifier: Apache-2.0
import Relation

namespace Dual.Ready

variable {a : ISA} {d : Model} {q u : IR.Config} {s : State} {i : Ins} {view : EventView}
  (h : Ready a d q s i view)
include h

theorem cursor_memory (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (term : i.terminal = false) (m : Memory) (eq : {nextIR q with memory := m} = u)
    {t : State} (k : Chain a env s (bodyCode d.cert.m d.link d.f (d.here q) i) t)
    (data : DataRel d.stack q.active.values m q.trace t.storage view a q.mode q.flags) :
    Advances a env d q (IR.commit d.program u) s view := by
  subst u
  refine h.finish env step term ⟨h.live.fn,h.live.locals,h.live.callers⟩ h.running rfl rfl k ?_
  rw [h.toSimRel.commit (u := {nextIR q with memory := m}) rfl rfl]
  exact data

theorem vacopy_step (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (tag : i.tag = .vacopy) (ok : VaCopyOK d q i) (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at he
  obtain ⟨_,_,p,dst,src,rd,eq⟩ := he
  obtain ⟨w,r,init,sep⟩ := ok p src dst rd
  obtain ⟨t,k,post⟩ := vacopy_run a false env h.align h.data h.valid.stack h.fp dst rd w r init sep
  exact h.cursor_memory env step (by simp [Ins.terminal,tag]) _ eq (t := t)
    (by simp [bodyCode,tag,variadic]; exact k.toChain) post

theorem cursor_pair (env : Kernel) (body : Cursor → Code)
    (eq : bodyCode d.cert.m d.link d.f (d.here q) i =
      project false (body (IR.vaProfile d.cert.m d.f false)) ++ project true (body (IR.vaProfile d.cert.m d.f true)))
    (v : IR.Registers) (m : Memory)
    (active : ∀ r : State, r.pc%4 = 0 → r.reg a.fp = word d.stack.level.fp →
      DataRel d.stack q.active.values q.memory q.trace r.storage view a q.mode q.flags →
      ∃ t, CodePath a true env r (body (IR.vaProfile d.cert.m d.f a.arm)) t ∧
        DataRel d.stack v m q.trace t.storage view a q.mode q.flags) :
    ∃ t, Chain a env s (bodyCode d.cert.m d.link d.f (d.here q) i) t ∧
        DataRel d.stack v m q.trace t.storage view a q.mode q.flags := by
  rw [eq]
  apply projected_pair a env s h.align (fun arm => body (IR.vaProfile d.cert.m d.f arm))
    (by rw [← eq]; exact h.safe) (fun st => DataRel d.stack v m q.trace st view a q.mode q.flags)
  intro r ha fp mem
  exact active r ha (fp.trans h.fp) (by rw [mem]; exact h.data)

theorem vastart_step (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (tag : i.tag = .vastart) (ok : VaStartOK a d q i) (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at he
  obtain ⟨_,_,p,ptr,eq⟩ := he
  rw [IR.vaInit,ok.frame,ok.stack,ok.offsets] at eq
  obtain ⟨t,k,post⟩ := h.cursor_pair env (fun cur => cursorStart cur (slot i.a))
    (by simp [bodyCode,tag,variadic,IR.vaProfile,ok.x,ok.arm]; rfl) q.active.values
    (startMemory d.stack (IR.vaProfile d.cert.m d.f a.arm) q.memory p)
    (fun _ ha fp data => vastart_run a true env ha data h.valid.stack fp ptr (ok.span p ptr) _)
  exact h.cursor_memory env step (by simp [Ins.terminal,tag]) _ eq k post

theorem vaarg_step (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (tag : i.tag = .vaarg) (ok : VaArgOK a d q i) (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at he
  obtain ⟨_,_,eq⟩ := he
  let out := IR.argImage d.cert.m (IR.vaProfile d.cert.m d.f a.arm) i (word d.stack.level.fp) (d.world.vaImage q)
  let mem := IR.argMemory (word d.stack.level.fp) d.f q.memory out
  obtain ⟨t,k,post⟩ := h.cursor_pair env (fun cur => cursorArg d.cert.m cur i)
    (by simp [bodyCode,tag,variadic,IR.vaProfile,ok.x,ok.arm]; rfl) (argValues d.stack q.active.values i out) mem
    (fun _ ha fp data => vaarg_run a true env ha data h.valid.stack fp d.cert.m _ d.f i h.valid.count
      ok.input ok.safe ok.scalar)
  rw [IR.vaResult,ok.frame,IR.argImage,ok.plan] at eq
  change IR.argNext (nextIR q) i (IR.argResult (word d.stack.level.fp) d.f i q.memory out) = u at eq
  cases obj : i.ty.object with
  | true =>
    simp only [argValues,obj,if_true] at post
    apply h.cursor_memory env step (by simp [Ins.terminal,tag]) mem _ k post
    simpa only [IR.argResult,IR.argNext,obj,if_true] using eq
  | false =>
    let x := CursorAction.get (word d.stack.level.fp) out (slot i.d)
    have fit : x.toNat < 2^((d.f.reg i.d).width*8) := (ok.scalar.layout ok.safe obj).2.2
    have e : IR.update {nextIR q with memory := mem} i.d x = u := by
      simpa only [IR.argResult,IR.argNext,obj,Bool.false_eq_true,if_false] using eq
    clear eq
    subst u
    refine h.finish env step (by simp [Ins.terminal,tag]) ⟨h.live.fn,h.live.locals,h.live.callers⟩
      h.running rfl rfl k ?_
    change DataRel d.stack (IR.commit d.program (IR.update (nextIR q) i.d x)).active.values mem
      q.trace t.storage view a q.mode q.flags
    rw [h.toSimRel.assignment,zext_same fit]
    simp only [argValues,obj,Bool.false_eq_true,if_false] at post
    exact post

end Dual.Ready
