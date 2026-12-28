-- SPDX-License-Identifier: Apache-2.0
import SiteSim
import Syscall

namespace Dual

abbrev DecodeService := W → Option (W × List Nat)

theorem nr_open {i : Ins} {key : Sys} (service : syscall i.sub = some key) (a : ISA) :
    (sysNumber a key == 56 && word key.x == 257) =
      (a.arm && i.sub == "openat") := by
  generalize i.sub = name at *
  unfold syscall at service
  split at service <;> try contradiction
  all_goals cases service; cases a <;> rfl

theorem decoded_service {decode : DecodeService} {a : ISA} {i : Ins} {key : Sys} {args vs : List W}
    (service : syscall i.sub = some key)
    (name : decode (sysNumber a key) = some (word key.x,(List.range key.arity).map (argIndex a i)))
    (valid : key.arity ≤ vs.length) (payload : Marshaled key (nativeValue a i vs) args) (result : W) :
    (EventView.linux decode).event (.kernel (sysNumber a key) args result) =
      .kernel (word key.x) (vs.take key.arity) result := by
  simp only [EventView.event,name]
  congr 1
  apply List.ext_getElem (by simp [List.length_take_of_le valid])
  intro j hj _
  have bound : j < key.arity := by simpa using hj
  obtain ⟨lim,inv⟩ := arg_order a service bound
  rw [List.getElem_map,List.getElem_map,List.getElem_range,payload.2 _ lim,List.getElem_take]
  simp only [Option.getD_some,nativeValue,inv,List.getElem?_eq_getElem (Nat.lt_of_lt_of_le bound valid),
    canonicalArg,nr_open service]
  split <;> simp [*,swap_involution]

-- The kernel may change arbitrary user bytes. It cannot observe unspecified
-- registers as additional arguments, or modify private cells of any frame.
structure ServiceContract (a : ISA) (env : Kernel) (decode : DecodeService)
    (d : Model) (q : IR.Config) (i : Ins) (key : Sys) : Prop where
  tag : i.tag = .sys
  service : syscall i.sub = some key
  arity : key.arity ≤ 6
  enough : key.arity ≤ i.args.size
  width : (d.f.reg i.d).width = 8
  name : decode (sysNumber a key) = some (word key.x,(List.range key.arity).map (argIndex a i))
  response : ∀ vs r x, i.args.toList.mapM q.active.values = some vs →
    d.world.external q i vs = some r → r.value = some x →
    r.flags = q.flags ∧ r.events = [.kernel (word key.x) (vs.take key.arity) x] ∧
    ∀ m : Memory, (∀ p, d.stack.public p → m p = q.memory p) →
      ∃ out : Memory, (∀ args, Marshaled key (nativeValue a i vs) args →
        env (sysNumber a key) args m = some (x,out)) ∧
        (∀ p, d.stack.public p → out p = r.memory p) ∧ (∀ p, ¬d.stack.public p → out p = m p)

theorem DataRel.response {a mode flags} {l : StackMap} {v : IR.Registers} {m out visible : Memory}
    {tr : List Event} {st : Storage} {view : EventView}
    (h : DataRel l v m tr st view a mode flags) (ok : l.Valid)
    (user : ∀ p, l.public p → out p = visible p) (privateMem : ∀ p, ¬l.public p → out p = st.mem p)
    (e : Event) : DataRel l v visible (tr ++ [view.event e]) {st with mem := out,trace := st.trace ++ [e]} view a mode flags := by
  refine ⟨?_,user,?_,(view.append _ _).trans (by rw [h.trace]),h.rd,h.wr,h.obs,⟨h.fp.mode_eq,h.fp.flags_eq,h.fp.reserved⟩,?_⟩
  · intro j x val
    obtain ⟨hj,rd⟩ := h.slots _ _ val
    refine ⟨hj,Eq.trans ?_ rd⟩
    apply readLE_ext
    intro p lo hi
    exact privateMem p (fun pub => pub.1 (ok.level.inside hj lo hi).1)
  · intro p pin
    exact (privateMem p (fun pub => pub.2.1 pin)).trans (h.pinned p pin)
  · intro j lo hi
    change (out j).isSome = _
    rw [privateMem _ (ok.work_private (j := j) (by unfold StackMap.work; omega)).1]
    exact h.warm j lo hi

end Dual

namespace Dual

theorem Ready.service_step {a d q s i u decode env key} (h : Ready a d q s i (.linux decode))
    (contract : ServiceContract a env decode d q i key)
    (step : IR.Step d.program d.world q (IR.commit d.program u))
    (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s (.linux decode) := by
  have tag := contract.tag
  simp only [IR.evaluate,h.nohelper,tag,IR.effect,Ins.operands,bind,Option.bind_eq_some,
    pure,Option.some.injEq,true_and,exists_const] at he
  obtain ⟨vs,reads,r,resp,x,hx,eq⟩ := he
  obtain ⟨flags,events,kernel⟩ := contract.response vs r x reads resp hx
  obtain ⟨len,reg⟩ := argument_values reads
  change vs.length = i.args.size at len
  have enough : key.arity ≤ vs.length := by rw [len]; exact contract.enough
  have dest : i.d < d.stack.level.count := by
    rw [h.valid.count]; exact h.placed.dst (by simp [Ins.operands,tag])
  have body : bodyCode d.cert.m d.link d.f (d.here q) i = sysOp d.f i key := by
    simp only [bodyCode,tag,contract.service,Option.getD_some]
  obtain ⟨n,t,args,initial,out,pos,run,payload,pc,bp,sp,pre,⟨user,priv⟩,m⟩ :=
    syscall_run a env s h.align d.f i key contract.arity contract.width contract.service contract.enough
      h.valid.stack h.fp h.data vs reads dest (body ▸ h.code) (result := x)
      (fun m out => (∀ p, d.stack.public p → out p = r.memory p) ∧ (∀ p, ¬d.stack.public p → out p = m p)) kernel
  have post := pre.response h.valid.stack user priv (.kernel (sysNumber a key) args x)
  rw [decoded_service contract.service contract.name enough payload,← events] at post
  have next := h.next (by simp [Ins.terminal,tag])
  rw [body] at next
  have shape : IR.update {nextIR q with memory := r.memory,flags := r.flags,trace := q.trace ++ r.events} i.d x = u := eq
  clear eq
  subst u
  refine ⟨n,t,run,⟨h.valid,⟨h.live.fn,h.live.locals,h.live.callers⟩,
    IR.ir_preservation step,?_,?_,fun _ => bp.trans h.fp,fun _ => sp.trans h.sp⟩,.inl pos⟩
  · change DataRel d.stack (IR.commit d.program (IR.update (nextIR q) i.d x)).active.values
      r.memory (q.trace ++ r.events) t.storage (.linux decode) a q.mode r.flags
    rw [flags,m,h.toSimRel.assignment,contract.width,show zext (8*8) x = x from zext_same x.isLt]
    exact post.write h.valid.stack dest x
  · change (match q.status with
      | .running => t.pc = d.base+d.here (nextIR q)
      | .halted v => ExitAt a d.rom t v
      | .returned v => t.pc = d.stack.ret ∧ t.reg a.fp = word d.stack.parent ∧
        t.reg a.sp = word d.stack.level.fp+16 ∧ ∀ x, v = some x → t.reg 0 = x)
    rw [h.running]
    simp only [pc,h.pc,next,Nat.add_assoc]

def Supported (a : ISA) (env : Kernel) (decode : DecodeService) (d : Model) (q : IR.Config) :=
  ∀ f i, IR.lookup d.program q = some (f,i) → f = d.f ∧ Located d q i ∧
    (Operation a d q i ∨ ∃ key, ServiceContract a env decode d q i key)

theorem site_with_services {a env decode d q s q'} (check : Checked d.cert)
    (rel : SimRel a d q s (.linux decode)) (site : Supported a env decode d q)
    (step : IR.Step d.program d.world q q') : Advances a env d q q' s (.linux decode) := by
  cases step with
  | @perform u pending =>
    have step := IR.Step.perform pending
    simp only [IR.pending,bind,Option.bind_eq_some] at pending
    obtain ⟨_,g,⟨f,i⟩,look,eval⟩ := pending
    have run : q.status = .running := by
      have ok := guard_true g
      cases eq : q.status <;> rw [eq] at ok <;> first | rfl | contradiction
    obtain ⟨rfl,loc,kind⟩ := site f i look
    have h := rel.ready check run loc
    rcases kind with op|⟨key,contract⟩
    · exact h.simulate env op step eval
    · exact h.service_step contract step eval

def Admissible (a : ISA) (env : Kernel) (view : EventView) (d : Model) (q : IR.Config) :=
  match view with
  | .raw => Covered a d q
  | .linux decode => Supported a env decode d q

theorem site_view {a env view d q q' s} (check : Checked d.cert)
    (rel : SimRel a d q s view) (site : Admissible a env view d q)
    (step : IR.Step d.program d.world q q') : Advances a env d q q' s view := by
  cases view with
  | raw => exact site_sim a env check rel site step
  | linux decode => exact site_with_services check rel site step

theorem site_sim_X (env : Kernel) {d : Model} {q q' : IR.Config} {s : State} {view : EventView}
    (check : Checked d.cert) (rel : SimRelX d q s view) (site : Admissible .amd64 env view d q)
    (step : IR.Step d.program d.world q q') : Advances .amd64 env d q q' s view :=
  site_view check rel site step

theorem site_sim_A (env : Kernel) {d : Model} {q q' : IR.Config} {s : State} {view : EventView}
    (check : Checked d.cert) (rel : SimRelA d q s view) (site : Admissible .arm64 env view d q)
    (step : IR.Step d.program d.world q q') : Advances .arm64 env d q q' s view :=
  site_view check rel site step

end Dual
