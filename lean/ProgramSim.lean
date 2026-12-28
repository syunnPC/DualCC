-- SPDX-License-Identifier: Apache-2.0
import CursorMath
import ProjectSame
import Resume
import Lanes
import EffectsMath
import Prolog
import ServiceSim
import Traces

namespace Dual
def Artifact (ir dump : String) (x a : ByteArray) (c : Certificate) : Prop :=
  parseIR ir = .ok c.m ∧ WellFormed c.m ∧ lower c.m c.cfg = .ok c.out ∧
  (printLower c.m c.out = dump ∧ readLower dump = .ok c.out.text) ∧ textMatches x c ∧ textMatches a c ∧
  controlCheck c.m c.out = true ∧ siteCheck c.out = true ∧ rangeCheck c.m c.out.link = true ∧
  strictPair c.m.win x a = true ∧ dataChecks c.m c.cfg c.out.link x = .ok () ∧ leafAudit c = true ∧ templateCheck c = true ∧
  liveCheck c.out = true

theorem paired_boundaries {ir dump x a c} (h : Artifact ir dump x a c) :
    (mappedText c.m x c.cfg).data = (mappedText c.m a c.cfg).data ∧
    ∀ s ∈ c.out.sites, ∀ e ∈ s.edges, c.out.boundaries.contains e = true := by
  obtain ⟨_,_,hl,_,hx,ha,_⟩ := h
  exact ⟨hx.2.trans ha.2.symm,fun _ hs _ he => edges_closed hl hs he⟩
end Dual

namespace Dual

theorem Artifact.checked {ir dump x a c} (h : Artifact ir dump x a c) : Checked c := by
  obtain ⟨_,wf,lower,_,_,_,_,layout,_,_,_,_,templates,scratch⟩ := h
  exact ⟨wf,lower,layout,templates,scratch⟩

def IR.Star (m : Module) (w : World) (q : Config) (events : List Event) (u : Config) :=
  (∃ n, Steps m w n q u) ∧ u.trace = q.trace ++ events

def StarI (step : Stepper) (s : State) (events : List Event) (t : State) (view : EventView := .raw) :=
  (∃ n, Run step n s t) ∧ view.events t.trace = view.events s.trace ++ events

-- Coverage is a predicate on source states and layout alone. Only source
-- positions actually stepped over in the prefix need to be supported.
def Within (d : Model) (q : IR.Config) (n : Nat) :=
  ∀ a : ISA,
  ∀ j < n, ∀ u, Steps d.program d.world j q u → Covered a d u

def RegionOK (a : ISA) (d : Model) (q : IR.Config) :=
  ∀ n u, Steps d.program d.world n q u → Covered a d u

def Along (a : ISA) (env : Kernel) (view : EventView) (d : Model) (q : IR.Config) (n : Nat) :=
  ∀ j < n, ∀ u, Steps d.program d.world j q u → Admissible a env view d u

theorem Along.tail {a env view d q n u} (h : Along a env view d q (n+1))
    (step : IR.Step d.program d.world q u) :
    Along a env view d u n := fun j hj _ k => h (j+1) (by omega) _ (.next step k)

theorem run_view {a env view d q s u n} (check : Checked d.cert)
    (rel : SimRel a d q s view) (ok : Along a env view d q n) (steps : Steps d.program d.world n q u) :
    ∃ k t, Run (d.machine a env) k s t ∧ SimRel a d u t view ∧ (k > 0 ∨ n+d.rank u ≤ d.rank q) := by
  induction steps generalizing s with
  | zero => exact ⟨0,s,.refl _,rel,.inr (by omega)⟩
  | next step _ ih =>
    obtain ⟨k,t,r,l,p⟩ := site_view check rel (ok 0 (by omega) _ (.zero _)) step
    obtain ⟨j,v,g,h,z⟩ := ih l (ok.tail step)
    exact ⟨_,v,steps_append r g,h,by omega⟩

theorem run_sim (a : ISA) (env : Kernel) {d q s u n} (check : Checked d.cert)
    (rel : SimRel a d q s) (ok : ∀ j < n, ∀ u, Steps d.program d.world j q u → Covered a d u)
    (steps : Steps d.program d.world n q u) :
    ∃ k t, Run (d.machine a env) k s t ∧ SimRel a d u t ∧ (k > 0 ∨ n+d.rank u ≤ d.rank q) :=
  run_view check rel ok steps

def SupportedRegion (a : ISA) (env : Kernel) (view : EventView) (d : Model) (q : IR.Config) :=
  ∀ n u, Steps d.program d.world n q u → Admissible a env view d u

theorem run_star (a : ISA) (env : Kernel) {view d q s u events} (check : Checked d.cert)
    (rel : SimRel a d q s view) (ok : SupportedRegion a env view d q)
    (steps : IR.Star d.program d.world q events u) :
    ∃ t, StarI (d.machine a env) s events t view ∧ SimRel a d u t view := by
  obtain ⟨⟨n,g⟩,tr⟩ := steps
  obtain ⟨k,t,r,l,_⟩ := run_view (env := env) check rel (fun j _ => ok j) g
  have h : view.events t.trace = u.trace := l.data.trace
  have z : view.events s.trace = q.trace := rel.data.trace
  exact ⟨t,⟨⟨k,r⟩,by rw [h,z,tr]⟩,l⟩

theorem run_sim_X (env : Kernel) {view d q s u events} (check : Checked d.cert)
    (rel : SimRelX d q s view) (ok : SupportedRegion .amd64 env view d q)
    (steps : IR.Star d.program d.world q events u) :
    ∃ t, StarI (d.machine .amd64 env) s events t view ∧ SimRelX d u t view :=
  run_star .amd64 env check rel ok steps

theorem run_sim_A (env : Kernel) {view d q s u events} (check : Checked d.cert)
    (rel : SimRelA d q s view) (ok : SupportedRegion .arm64 env view d q)
    (steps : IR.Star d.program d.world q events u) :
    ∃ t, StarI (d.machine .arm64 env) s events t view ∧ SimRelA d u t view :=
  run_star .arm64 env check rel ok steps

def Terminates (a : ISA) (env : Kernel) (d : Model) (s : State) (tr : List Event) (code : W) (view : EventView := .raw) :=
  ∃ k t, Run (d.machine a env) k s t ∧ d.machine a env t = none ∧ view.events t.trace = tr ∧ ExitAt a d.rom t code

theorem termination (a : ISA) (env : Kernel) {view d q u s n code} (check : Checked d.cert)
    (rel : SimRel a d q s view) (ok : Along a env view d q n) (steps : Steps d.program d.world n q u)
    (exit : u.status = .halted code) (nr : NoExitReturn a env) :
    Terminates a env d s u.trace code view := by
  obtain ⟨k,t,r,l,_⟩ := run_view check rel ok steps
  have done : ExitAt a d.rom t code := by simpa only [Position,exit] using l.position
  exact ⟨k,t,r,done.stop nr,l.data.trace,done⟩

theorem termination_X (env : Kernel) {view d q u s n code} (check : Checked d.cert)
    (rel : SimRelX d q s view) (ok : Along .amd64 env view d q n) (steps : Steps d.program d.world n q u)
    (exit : u.status = .halted code) (nr : NoExitReturn .amd64 env) :
    Terminates .amd64 env d s u.trace code view :=
  termination .amd64 env check rel ok steps exit nr

theorem termination_A (env : Kernel) {view d q u s n code} (check : Checked d.cert)
    (rel : SimRelA d q s view) (ok : Along .arm64 env view d q n) (steps : Steps d.program d.world n q u)
    (exit : u.status = .halted code) (nr : NoExitReturn .arm64 env) :
    Terminates .arm64 env d s u.trace code view :=
  termination .arm64 env check rel ok steps exit nr

theorem EventView.prefix (view : EventView) {xs ys : List Event} (h : xs <+: ys) :
    view.events xs <+: view.events ys := by
  cases view with
  | raw => exact h
  | linux d => exact h.map (EventView.linux d).event

theorem Terminates.refine {a env d s tr code view} (h : Terminates a env d s tr code view)
    {n t} (run : Run (d.machine a env) n s t) :
    view.events t.trace <+: tr ∧ (d.machine a env t = none → view.events t.trace = tr ∧ ExitAt a d.rom t code) := by
  obtain ⟨k,u,r,stop,htr,hcode⟩ := h
  have le := r.limit run stop
  have seg := run.prefix r le
  refine ⟨htr ▸ view.prefix (Run.trace seg),fun done => ?_⟩
  obtain ⟨_,rfl⟩ := seg.stop done
  exact ⟨htr,hcode⟩

theorem trace_refinement_X (env : Kernel) {view d q u s n code} (check : Checked d.cert)
    (rel : SimRelX d q s view) (ok : Along .amd64 env view d q n) (steps : Steps d.program d.world n q u)
    (exit : u.status = .halted code) (nr : NoExitReturn .amd64 env)
    {j t} (run : Run (d.machine .amd64 env) j s t) :
    view.events t.trace <+: u.trace ∧ (d.machine .amd64 env t = none →
      view.events t.trace = u.trace ∧ ExitAt .amd64 d.rom t code) :=
  (termination_X env check rel ok steps exit nr).refine run

theorem trace_refinement_A (env : Kernel) {view d q u s n code} (check : Checked d.cert)
    (rel : SimRelA d q s view) (ok : Along .arm64 env view d q n) (steps : Steps d.program d.world n q u)
    (exit : u.status = .halted code) (nr : NoExitReturn .arm64 env)
    {j t} (run : Run (d.machine .arm64 env) j s t) :
    view.events t.trace <+: u.trace ∧ (d.machine .arm64 env t = none →
      view.events t.trace = u.trace ∧ ExitAt .arm64 d.rom t code) :=
  (termination_A env check rel ok steps exit nr).refine run

structure InfiniteSource (a : ISA) (env : Kernel) (view : EventView) (d : Model) (f : Nat → IR.Config) : Prop where
  step : ∀ n, IR.Step d.program d.world (f n) (f (n+1))
  covered : ∀ n, Admissible a env view d (f n)

theorem InfiniteSource.segment {a env view d f} (h : InfiniteSource a env view d f) (j n : Nat) :
    Steps d.program d.world n (f j) (f (j+n)) ∧ Along a env view d (f j) n := by
  induction n generalizing j with
  | zero => exact ⟨.zero _,fun _ e => by omega⟩
  | succ n ih =>
    obtain ⟨steps,ok⟩ := ih (j+1)
    rw [show j+(n+1) = j+1+n by omega]
    refine ⟨.next (h.step j) steps,?_⟩
    intro k le u path
    cases path with
    | zero => exact h.covered j
    | next step rest =>
      cases IR.step_unique step (h.step j)
      exact ok _ (by omega) _ rest

-- Both indices are cofinal. This covers silent infinite loops as well as
-- executions with infinitely many externally visible events.
def Diverges (a : ISA) (env : Kernel) (d : Model) (s : State) (f : Nat → IR.Config) (view : EventView := .raw) :=
  ∀ j n, ∃ k m t, j ≤ k ∧ n ≤ m ∧ Run (d.machine a env) m s t ∧ SimRel a d (f k) t view

theorem divergence (a : ISA) (env : Kernel) {view d f s} (check : Checked d.cert)
    (rel : SimRel a d (f 0) s view) (inf : InfiniteSource a env view d f) : Diverges a env d s f view := by
  intro j n
  induction n with
  | zero =>
    obtain ⟨p,h⟩ := inf.segment 0 j
    rw [Nat.zero_add] at p
    obtain ⟨k,t,r,z,_⟩ := run_view check rel h p
    exact ⟨j,k,t,Nat.le_refl _,Nat.zero_le _,r,z⟩
  | succ n ih =>
    obtain ⟨k,m,t,hk,hm,r,l⟩ := ih
    obtain ⟨p,h⟩ := inf.segment k (d.rank (f k)+1)
    obtain ⟨i,u,g,z,pos⟩ := run_view check l h p
    exact ⟨_,_,u,by omega,by omega,steps_append r g,z⟩

theorem divergence_X (env : Kernel) {view d f s} (check : Checked d.cert)
    (rel : SimRelX d (f 0) s view) (inf : InfiniteSource .amd64 env view d f) : Diverges .amd64 env d s f view :=
  divergence .amd64 env check rel inf

theorem divergence_A (env : Kernel) {view d f s} (check : Checked d.cert)
    (rel : SimRelA d (f 0) s view) (inf : InfiniteSource .arm64 env view d f) : Diverges .arm64 env d s f view :=
  divergence .arm64 env check rel inf

theorem Diverges.prefix {a env view d s f} (h : Diverges a env d s f view) (n : Nat) :
    ∃ t, Run (d.machine a env) n s t ∧ ∃ k, view.events t.trace <+: (f k).trace := by
  obtain ⟨k,m,u,_,le,r,z⟩ := h 0 n
  rw [← Nat.add_sub_of_le le] at r
  obtain ⟨t,g,p⟩ := steps_split r
  have tr : view.events u.trace = (f k).trace := z.data.trace
  exact ⟨t,g,k,tr ▸ view.prefix (Run.trace p)⟩

theorem paired_observations {d q u sx sa n code ex ea vx va} (check : Checked d.cert)
    (rx : SimRelX d q sx vx) (ra : SimRelA d q sa va)
    (ox : Along .amd64 ex vx d q n) (oa : Along .arm64 ea va d q n)
    (steps : Steps d.program d.world n q u) (exit : u.status = .halted code)
    (nx : NoExitReturn .amd64 ex) (na : NoExitReturn .arm64 ea) :
    ∃ j k x y, Run (d.machine .amd64 ex) j sx x ∧ Run (d.machine .arm64 ea) k sa y ∧
      d.machine .amd64 ex x = none ∧ d.machine .arm64 ea y = none ∧
      vx.events x.trace = va.events y.trace ∧ va.events y.trace = u.trace ∧
      ExitAt .amd64 d.rom x code ∧ ExitAt .arm64 d.rom y code := by
  obtain ⟨j,x,g,dx,tx,hx⟩ := termination_X ex check rx ox steps exit nx
  obtain ⟨k,y,r,dy,ty,hy⟩ := termination_A ea check ra oa steps exit na
  exact ⟨j,k,x,y,g,r,dx,dy,tx.trans ty.symm,ty,hx,hy⟩

theorem paired_result {d q u sx sa n code} (check : Checked d.cert)
    (rx : SimRelX d q sx) (ra : SimRelA d q sa) (ok : Within d q n)
    (steps : Steps d.program d.world n q u) (exit : u.status = .halted code)
    {ex ea} (nx : NoExitReturn .amd64 ex) (na : NoExitReturn .arm64 ea) :
    ∃ j k x y, Run (d.machine .amd64 ex) j sx x ∧ Run (d.machine .arm64 ea) k sa y ∧
      d.machine .amd64 ex x = none ∧ d.machine .arm64 ea y = none ∧
      x.trace = y.trace ∧ y.trace = u.trace ∧ ExitAt .amd64 d.rom x code ∧ ExitAt .arm64 d.rom y code :=
  paired_observations check rx ra (ok _) (ok _) steps exit nx na

end Dual
