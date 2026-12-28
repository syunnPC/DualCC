-- SPDX-License-Identifier: Apache-2.0
import ObjectReturn
import ProgramSim

namespace Dual

-- A discarded result has no capture suffix, so the return address is the
-- first instruction of the caller's continuation.
structure VoidCaller (d : ModuleModel) (l : StackMap) (q : IR.Config)
    (k : Suspended) (tail : List Suspended) (g : Func) : Prop where
  unwind : Unwind l [] k tail
  valid : (d.focus g (l.resumeAt k tail)).Valid
  fn : k.caller.fn = g.id
  typed : IR.Typed d.cert.program (resumed q k tail)
  discard : k.caller.result = none
  pc : k.resumePC = d.base + (d.focus g (l.resumeAt k tail)).here (resumed q k tail)
  fit : k.resumePC < 2^64

theorem nested_void_step {a : ISA} {d : ModuleModel} {f g : Func} {l : StackMap}
    {q u : IR.Config} {s : State} {view i k tail} (env : Kernel)
    (h : Ready a (d.focus f l) q s i view)
    (tag : i.tag = .ret) (ok : VoidCaller d l q k tail g)
    (he : IR.evaluate d.cert.program d.world q f i = some u) :
    ∃ n t, 0 < n ∧ Run (d.machine a env) n s t ∧
      FrameSimRel a d g (l.resumeAt k tail) (IR.commit d.cert.program u) t view := by
  have outer : l.outer = k::tail := ok.unwind.split
  have callers : q.callers = k.caller :: tail.map Suspended.caller := by
    rw [show q.callers = l.outer.map Suspended.caller from h.live.callers,outer]; rfl
  have no : i.helper f = none := h.nohelper
  simp only [IR.evaluate,no,tag,IR.leave,callers,ok.discard,if_true,bind,
    Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at he
  obtain ⟨_,_,rfl⟩ := he
  have links : stackLinks l.saved l.level.fp l.parent l.ret l.outer := h.valid.stack.links
  rw [outer,stackLinks] at links
  obtain ⟨vk,addr,bp,ret,_,_⟩ := links
  have fp := h.header 0 k.level.fp (by decide) (by have := vk.2.2.1; omega) bp
  have lr := h.header 8 _ (by decide) ok.fit ret
  rw [Nat.add_zero,← h.fp] at fp
  rw [word,BitVec.ofNat_add,← show s.reg a.fp = BitVec.ofNat 64 (d.focus f l).stack.level.fp from h.fp] at lr
  have code := h.code
  simp only [bodyCode,tag] at code
  obtain ⟨n,t,pos,run,out⟩ := epilog_run a env h.align fp lr code
  have eq : IR.commit d.cert.program (resumed q k tail) = resumed q k tail := by
    have same : (fun r => (k.caller.values r).map
        (zext (IR.width d.cert.program (resumed q k tail) r))) = k.caller.values := by
      funext r
      cases hv : k.caller.values r with
      | none => rfl
      | some x => rw [Option.map,zext_same (ok.typed _ _ hv)]
    simp only [IR.commit,show (resumed q k tail).active = k.caller by rfl,same]; rfl
  change ∃ n t, 0 < n ∧ Run _ n _ t ∧ FrameSimRel _ _ _ _
    (IR.commit d.cert.program (resumed q k tail)) _ _
  rw [eq]
  refine ⟨n,t,pos,run,ok.valid,⟨ok.fn,rfl,rfl⟩,ok.typed,?_,?_,fun _ => out.bp,?_⟩
  · rw [out.storage]; exact ok.unwind.data h.valid.stack h.data
  · have st : (resumed q k tail).status = .running := h.running
    simp only [Position,st]
    exact out.pc.trans ((Nat.mod_eq_of_lt ok.fit).trans ok.pc)
  · intro _
    rw [out.sp,h.fp]
    change word l.level.fp + 16 = word (k.level.fp-k.level.depth)
    rw [← addr,word,word,BitVec.ofNat_add]; rfl

end Dual

namespace Dual.Interproc

-- Each transition describes source operands and stack geometry. Site bytes
-- and instruction counts are recovered from the checked certificate.
inductive Transfer (a : ISA) (env : Kernel) (d : ModuleModel) (q : IR.Config)
    (c : FrameState) (i : Ins) : EventView → FrameState → Prop where
  | ordinary {view} (op : Operation a (c.model d) q i) : Transfer a env d q c i view c
  | service {key decode} (svc : ServiceContract a env decode (c.model d) q i key) :
      Transfer a env d q c i (.linux decode) c
  | ret {view k tail g} (tag : i.tag = .ret) (caller : VoidCaller d c.stack q k tail g) :
      Transfer a env d q c i view ⟨g,c.stack.resumeAt k tail,c.history⟩
  | restore {view p snap skip k tail g} (tag : i.tag = .restore)
      (ptr : q.active.values i.a = some p) (record : q.saved p = some snap)
      (saved : SavedOuter d c.stack q p snap skip k tail g) :
      Transfer a env d q c i view ⟨g,c.stack.resumeAt k tail,c.history⟩

inductive ResultStep (a : ISA) (view : EventView) (d : ModuleModel) (q : IR.Config)
    (c : FrameState) (i : Ins) : FrameState → Prop where
  | top {p arg x} (result : PrimaryResult a d c.fn c.stack q i p arg view x) :
      ResultStep a view d q c i c
  | object {g p arg k tail call dst src}
      (result : ObjectCaller a d c.fn g c.stack q i p arg view k tail call dst src) :
      ResultStep a view d q c i ⟨g,c.stack.resumeAt k tail,c.history⟩
  | nested {g p arg k tail call x}
      (result : ResultCaller a d c.fn g c.stack q i p arg view k tail call x) :
      ResultStep a view d q c i ⟨g,c.stack.resumeAt k tail,c.history⟩

def LocalStep (a : ISA) (env : Kernel) (view : EventView) (d : ModuleModel) (q : IR.Config)
    (c : FrameState) (i : Ins) (next : FrameState) :=
  ResultStep a view d q c i next ∨
    (bodyTemplate d.cert.m c.fn i = true ∧ Transfer a env d q c i view next)

def Supported (a : ISA) (env : Kernel) (view : EventView) (d : ModuleModel)
    (q : IR.Config) (c next : FrameState) :=
  next.stack.ret = c.stack.ret ∧ ∀ i, IR.lookup d.cert.program q = some (c.fn,i) →
    (∃ v, Push a view d q c next i v) ∨
    (next.history = c.history ∧
      ∀ mem, c.history mem → LocalStep a env view d q {c with stack := c.atMem mem} i
        {next with stack := next.atMem mem})

def Advances (a : ISA) (env : Kernel) (view : EventView) (d : ModuleModel)
    (q u : IR.Config) (s : State) (c next : FrameState) :=
  ∃ n t, Run (d.machine a env) n s t ∧ Related a d next u t view ∧
    (0 < n ∨ (next.model d).rank u < (c.model d).rank q)

theorem transfer_step {a env view d c next q i z s} (checked : Checked d.cert)
    (rel : FrameSimRel a d c.fn c.stack q s view) (running : q.status = .running)
    (look : IR.lookup d.cert.program q = some (c.fn,i))
    (op : LocalStep a env view d q c i next)
    (step : IR.Step d.cert.program d.world q (IR.commit d.cert.program z))
    (eval : IR.evaluate d.cert.program d.world q c.fn i = some z) :
    ∃ n t, Run (d.machine a env) n s t ∧
      FrameSimRel a d next.fn next.stack (IR.commit d.cert.program z) t view ∧
      (0 < n ∨ (next.model d).rank (IR.commit d.cert.program z) < (c.model d).rank q) := by
    rcases op with result|⟨body,transfer⟩
    · cases result with
      | top out =>
        obtain ⟨n,t,pos,r,h,_⟩ := top_result_step env checked rel running look out eval
        exact ⟨n,t,r,h,.inl pos⟩
      | object out =>
        obtain ⟨n,t,pos,r,h⟩ := nested_object_step env checked rel running look out eval
        exact ⟨n,t,r,h,.inl pos⟩
      | nested out =>
        obtain ⟨n,t,pos,r,h⟩ := nested_result_step env checked rel running look out step eval
        exact ⟨n,t,r,h,.inl pos⟩
    have ready := rel.ready checked running (lower_placed checked.lower rfl rel.live.fn look body)
    cases transfer with
    | ordinary op => exact ready.simulate env op step eval
    | service svc => exact ready.service_step svc step eval
    | ret tag ok =>
      obtain ⟨n,t,pos,run,res⟩ := nested_void_step env ready tag ok eval
      exact ⟨n,t,run,res,.inl pos⟩
    | @restore _ p snap skip k tail g tag ptr record outer =>
      have no : i.helper c.fn = none := ready.nohelper
      simp only [IR.evaluate,no,tag,IR.transfer,ptr,record,bind,Option.bind_eq_some,pure,
        Option.some.injEq,true_and,exists_const] at eval
      obtain ⟨_,_,_,rfl,x,arg,_,he,_,_,eq⟩ := eval
      cases Option.some.inj (record.symm.trans he)
      have callers : q.callers = (skip ++ k::tail).map Suspended.caller := by
        rw [← outer.unwind.split]; exact rel.live.callers
      have gen : k.caller.generation = snap.generation := outer.saved.generation
      rw [callers,List.dropWhile_cons,if_pos (bne_iff_ne.mpr outer.distinct),
        find_generation gen skip tail outer.younger] at eq
      change some (IR.update (gotoIR (resumed q k tail) snap.block) snap.result (mapResult x)) = some z at eq
      cases eq
      obtain ⟨n,t,pos,run,res⟩ := unwind_restore env ready ptr arg tag outer
      exact ⟨n,t,run,res,.inl pos⟩

theorem site_sim {a env view d c next q u s} (checked : Checked d.cert)
    (rel : Related a d c q s view) (site : Supported a env view d q c next)
    (step : IR.Step d.cert.program d.world q u) : Advances a env view d q u s c next := by
  cases step with
  | @perform z pending =>
    have step := IR.Step.perform pending
    simp only [IR.pending,bind,Option.bind_eq_some] at pending
    obtain ⟨_,guard,⟨f,i⟩,look,eval⟩ := pending
    have running : q.status = .running := by
      have ok := guard_true guard
      cases eq : q.status <;> rw [eq] at ok <;> first | rfl | contradiction
    obtain ⟨mem,hist,r⟩ := rel
    have fn : f = c.fn := by
      have eq : q.active.fn = c.fn.id := r.live.fn
      have find : d.cert.program.funcs.find? (·.id == c.fn.id) = some c.fn := r.valid.fn
      have ll := look
      simp only [IR.lookup,eq,find,bind,Option.bind_eq_some,pure,Option.some.injEq,Prod.mk.injEq] at ll
      obtain ⟨_,rfl,_,_,_,_,rfl,_⟩ := ll
      rfl
    subst f
    rcases site.2 i look with ⟨v,push⟩|⟨history,transfer⟩
    · obtain ⟨n,t,pos,run,out⟩ := push_step env checked ⟨mem,hist,r⟩ running look push step eval
      exact ⟨n,t,run,out,.inl pos⟩
    · obtain ⟨n,t,run,out,pos⟩ := transfer_step (c := {c with stack := c.atMem mem}) checked r running look (transfer mem hist) step eval
      exact ⟨n,t,run,⟨mem,history.symm ▸ hist,out⟩,pos⟩

end Dual.Interproc

namespace Dual.Interproc

theorem site_sim_X {env view d c next q u s} (checked : Checked d.cert)
    (rel : Related .amd64 d c q s view) (site : Supported .amd64 env view d q c next)
    (step : IR.Step d.cert.program d.world q u) : Advances .amd64 env view d q u s c next :=
  site_sim checked rel site step

theorem site_sim_A {env view d c next q u s} (checked : Checked d.cert)
    (rel : Related .arm64 d c q s view) (site : Supported .arm64 env view d q c next)
    (step : IR.Step d.cert.program d.world q u) : Advances .arm64 env view d q u s c next :=
  site_sim checked rel site step

inductive Path (a : ISA) (env : Kernel) (view : EventView) (d : ModuleModel) :
    Nat → FrameState → IR.Config → FrameState → IR.Config → Prop where
  | zero (c q) : Path a env view d 0 c q c q
  | next {n c q mid z last u} (site : Supported a env view d q c mid)
      (step : IR.Step d.cert.program d.world q z) (tail : Path a env view d n mid z last u) :
      Path a env view d (n+1) c q last u

theorem Path.root {a env view d n c q last u} (path : Path a env view d n c q last u) :
    last.stack.ret = c.stack.ret := by
  induction path with
  | zero => rfl
  | next site _ _ ih => exact ih.trans site.1

theorem Path.steps {a env view d n c q last u} (path : Path a env view d n c q last u) :
    Steps d.cert.program d.world n q u := by
  induction path with
  | zero => exact .zero _
  | next _ step _ ih => exact .next step ih

theorem interproc_run_sim {a env view d n c q last u s} (checked : Checked d.cert)
    (rel : Related a d c q s view) (path : Path a env view d n c q last u) :
    ∃ k t, Run (d.machine a env) k s t ∧ Related a d last u t view ∧
      (0 < k ∨ n+(last.model d).rank u ≤ (c.model d).rank q) := by
  induction path generalizing s with
  | zero => exact ⟨0,s,.refl _,rel,.inr (by omega)⟩
  | next site step _ ih =>
    obtain ⟨k,t,r,l,p⟩ := site_sim checked rel site step
    obtain ⟨j,v,g,h,z⟩ := ih l
    exact ⟨_,v,steps_append r g,h,by omega⟩

theorem run_sim_X {env view d n c q last u s} (checked : Checked d.cert)
    (rel : Related .amd64 d c q s view) (path : Path .amd64 env view d n c q last u) :
    ∃ k t, Run (d.machine .amd64 env) k s t ∧ Related .amd64 d last u t view ∧
      view.events t.trace = u.trace := by
  obtain ⟨k,t,r,l,_⟩ := interproc_run_sim checked rel path
  exact ⟨k,t,r,l,l.trace⟩

theorem run_sim_A {env view d n c q last u s} (checked : Checked d.cert)
    (rel : Related .arm64 d c q s view) (path : Path .arm64 env view d n c q last u) :
    ∃ k t, Run (d.machine .arm64 env) k s t ∧ Related .arm64 d last u t view ∧
      view.events t.trace = u.trace := by
  obtain ⟨k,t,r,l,_⟩ := interproc_run_sim checked rel path
  exact ⟨k,t,r,l,l.trace⟩

theorem termination {a env view d n c q last u s code} (checked : Checked d.cert)
    (rel : Related a d c q s view) (path : Path a env view d n c q last u)
    (exit : u.status = .halted code) (nr : NoExitReturn a env) :
    Terminates a env (c.model d) s u.trace code view := by
  obtain ⟨k,t,r,l,_⟩ := interproc_run_sim checked rel path
  have done : ExitAt a (last.model d).rom t code := by simpa only [Position,exit] using l.position
  exact ⟨k,t,r,done.stop nr,l.trace,done⟩

theorem trace_refinement {a env view d n c q last u s code} (checked : Checked d.cert)
    (rel : Related a d c q s view) (path : Path a env view d n c q last u)
    (exit : u.status = .halted code) (nr : NoExitReturn a env)
    {j t} (run : Run (d.machine a env) j s t) :
    view.events t.trace <+: u.trace ∧ (d.machine a env t = none →
      view.events t.trace = u.trace ∧ ExitAt a (d.cert.rom d.base) t code) :=
  (termination checked rel path exit nr).refine run

structure InfiniteSource (a : ISA) (env : Kernel) (view : EventView) (d : ModuleModel)
    (c : Nat → FrameState) (f : Nat → IR.Config) : Prop where
  step : ∀ j, IR.Step d.cert.program d.world (f j) (f (j+1))
  site : ∀ j, Supported a env view d (f j) (c j) (c (j+1))

theorem InfiniteSource.segment {a env view d c f} (h : InfiniteSource a env view d c f) (j n : Nat) :
    Path a env view d n (c j) (f j) (c (j+n)) (f (j+n)) := by
  induction n generalizing j with
  | zero => exact .zero _ _
  | succ n ih =>
    rw [show j+(n+1) = j+1+n by omega]
    exact .next (h.site j) (h.step j) (ih _)

theorem divergence {a env view d c f s} (checked : Checked d.cert)
    (rel : Related a d (c 0) (f 0) s view) (inf : InfiniteSource a env view d c f) :
    ∀ j n, ∃ k m t, j ≤ k ∧ n ≤ m ∧ Run (d.machine a env) m s t ∧ Related a d (c k) (f k) t view := by
  intro j n
  induction n with
  | zero =>
    have p := inf.segment 0 j
    rw [Nat.zero_add] at p
    obtain ⟨k,t,r,z,_⟩ := interproc_run_sim checked rel p
    exact ⟨j,k,t,Nat.le_refl _,Nat.zero_le _,r,z⟩
  | succ n ih =>
    obtain ⟨k,m,t,hk,hm,r,l⟩ := ih
    have p := inf.segment k (((c k).model d).rank (f k)+1)
    obtain ⟨i,u,g,z,pos⟩ := interproc_run_sim checked l p
    exact ⟨_,_,u,by omega,by omega,steps_append r g,z⟩

theorem paired_observations {d n cx ca q lx la u sx sa ex ea vx va code} (checked : Checked d.cert)
    (rx : Related .amd64 d cx q sx vx) (ra : Related .arm64 d ca q sa va)
    (px : Path .amd64 ex vx d n cx q lx u) (pa : Path .arm64 ea va d n ca q la u)
    (exit : u.status = .halted code) (nx : NoExitReturn .amd64 ex) (na : NoExitReturn .arm64 ea) :
    ∃ j k x y, Run (d.machine .amd64 ex) j sx x ∧ Run (d.machine .arm64 ea) k sa y ∧
      d.machine .amd64 ex x = none ∧ d.machine .arm64 ea y = none ∧
      vx.events x.trace = va.events y.trace ∧ va.events y.trace = u.trace ∧
      ExitAt .amd64 (d.cert.rom d.base) x code ∧ ExitAt .arm64 (d.cert.rom d.base) y code := by
  obtain ⟨j,x,g,dx,tx,hx⟩ := termination checked rx px exit nx
  obtain ⟨k,y,r,dy,ty,hy⟩ := termination checked ra pa exit na
  exact ⟨j,k,x,y,g,r,dx,dy,tx.trans ty.symm,ty,hx,hy⟩

theorem paired_result {d n cx ca q lx la u sx sa ex ea code} (checked : Checked d.cert)
    (rx : Related .amd64 d cx q sx .raw) (ra : Related .arm64 d ca q sa .raw)
    (px : Path .amd64 ex .raw d n cx q lx u) (pa : Path .arm64 ea .raw d n ca q la u)
    (exit : u.status = .halted code) (nx : NoExitReturn .amd64 ex) (na : NoExitReturn .arm64 ea) :
    ∃ j k x y, Run (d.machine .amd64 ex) j sx x ∧ Run (d.machine .arm64 ea) k sa y ∧
      d.machine .amd64 ex x = none ∧ d.machine .arm64 ea y = none ∧
      x.trace = y.trace ∧ y.trace = u.trace ∧
      ExitAt .amd64 (d.cert.rom d.base) x code ∧ ExitAt .arm64 (d.cert.rom d.base) y code :=
  paired_observations checked rx ra px pa exit nx na

end Dual.Interproc


namespace Dual.Interproc

-- Each prefix needs only its next local obligation. A terminal IR state
-- has no outgoing step and imposes no further machine precondition.
def Along (a : ISA) (env : Kernel) (view : EventView) (d : ModuleModel) :
    Nat → FrameState → IR.Config → Prop
  | 0,_,_ => True
  | n+1,c,q => ∀ z, IR.Step d.cert.program d.world q z →
    ∃ next, Supported a env view d q c next ∧ Along a env view d n next z

theorem Along.path {a env view d c q n u} (ok : Along a env view d n c q)
    (steps : Steps d.cert.program d.world n q u) :
    ∃ last, Path a env view d n c q last u := by
  induction steps generalizing c with
  | zero => exact ⟨_,.zero _ _⟩
  | next step _ ih =>
    obtain ⟨mid,site,tail⟩ := ok _ step
    obtain ⟨last,p⟩ := ih tail
    exact ⟨last,.next site step p⟩

theorem termination_X {env view d n c q last u s code} (checked : Checked d.cert)
    (rel : Related .amd64 d c q s view) (path : Path .amd64 env view d n c q last u)
    (exit : u.status = .halted code) (nr : NoExitReturn .amd64 env) :
    Terminates .amd64 env (c.model d) s u.trace code view :=
  termination checked rel path exit nr

theorem trace_refinement_X {env view d n c q last u s code} (checked : Checked d.cert)
    (rel : Related .amd64 d c q s view) (path : Path .amd64 env view d n c q last u)
    (exit : u.status = .halted code) (nr : NoExitReturn .amd64 env)
    {j t} (run : Run (d.machine .amd64 env) j s t) :
    view.events t.trace <+: u.trace ∧ (d.machine .amd64 env t = none →
      view.events t.trace = u.trace ∧ ExitAt .amd64 (d.cert.rom d.base) t code) :=
  trace_refinement checked rel path exit nr run

theorem divergence_X {env view d c f s} (checked : Checked d.cert)
    (rel : Related .amd64 d (c 0) (f 0) s view) (inf : InfiniteSource .amd64 env view d c f) :
    ∀ j n, ∃ k m t, j ≤ k ∧ n ≤ m ∧ Run (d.machine .amd64 env) m s t ∧ Related .amd64 d (c k) (f k) t view :=
  divergence checked rel inf

theorem termination_A {env view d n c q last u s code} (checked : Checked d.cert)
    (rel : Related .arm64 d c q s view) (path : Path .arm64 env view d n c q last u)
    (exit : u.status = .halted code) (nr : NoExitReturn .arm64 env) :
    Terminates .arm64 env (c.model d) s u.trace code view :=
  termination checked rel path exit nr

theorem trace_refinement_A {env view d n c q last u s code} (checked : Checked d.cert)
    (rel : Related .arm64 d c q s view) (path : Path .arm64 env view d n c q last u)
    (exit : u.status = .halted code) (nr : NoExitReturn .arm64 env)
    {j t} (run : Run (d.machine .arm64 env) j s t) :
    view.events t.trace <+: u.trace ∧ (d.machine .arm64 env t = none →
      view.events t.trace = u.trace ∧ ExitAt .arm64 (d.cert.rom d.base) t code) :=
  trace_refinement checked rel path exit nr run

theorem divergence_A {env view d c f s} (checked : Checked d.cert)
    (rel : Related .arm64 d (c 0) (f 0) s view) (inf : InfiniteSource .arm64 env view d c f) :
    ∀ j n, ∃ k m t, j ≤ k ∧ n ≤ m ∧ Run (d.machine .arm64 env) m s t ∧ Related .arm64 d (c k) (f k) t view :=
  divergence checked rel inf

end Dual.Interproc
