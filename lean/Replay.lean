-- SPDX-License-Identifier: Apache-2.0
import Image
import Control
import Sequences

namespace Dual

structure Certificate where
  m : Module
  cfg : Config
  out : Output

def textMatches (b : ByteArray) (c : Certificate) :=
  readText c.m b = .ok c.cfg ∧ (mappedText c.m b c.cfg).data = c.out.text.data

def rangeCheck (m : Module) (l : Link) : Bool :=
  m.globals.all fun g =>
    let p := (l.sym g.id).pc
    p ≥ l.stop && p % g.align == 0 && p+g.size ≤ l.bssEnd &&
      m.globals.all fun other =>
        let q := (l.sym other.id).pc
        g.id == other.id || p+g.size ≤ q || q+other.size ≤ p

def siteCheck (o : Output) : Bool :=
  let text := o.text
  o.sites.all fun s =>
    let off := s.pc-o.link.start
    let bs := raw s.code
    s.code.all Packet.validEncoding && o.link.start ≤ s.pc && s.pc%4 == 0 && s.pc+bs.length ≤ o.link.stop &&
      bs.length == s.group.size && (text.extract off (off+bs.length)).data == bs.toArray

theorem layout_disjoint {m : Module} {l : Link} (h : rangeCheck m l = true)
    {g f : Global} (hg : g ∈ m.globals) (hf : f ∈ m.globals) (ne : g.id ≠ f.id) :
    let p := (l.sym g.id).pc
    let q := (l.sym f.id).pc
    p % g.align = 0 ∧ (p+g.size ≤ q ∨ q+f.size ≤ p) := by
  simp only [rangeCheck,Array.all_eq_true_iff_forall_mem,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq] at h
  exact ⟨(h g hg).1.1.2,by simpa [ne] using (h g hg).2 f hf⟩

theorem layout_exact {o : Output} (h : siteCheck o = true) {s : Site} (hs : s ∈ o.sites) :
    let off := s.pc-o.link.start
    s.pc%4 = 0 ∧ (raw s.code).length = s.group.size ∧
      (o.text.extract off (off+s.group.size)).data = (raw s.code).toArray := by
  have v := Array.all_eq_true_iff_forall_mem.mp h s hs
  simp only [Bool.and_eq_true,beq_iff_eq] at v
  exact ⟨v.1.1.1.2,v.1.2,by rw [← v.1.2]; exact v.2⟩

theorem packet_valid {o : Output} (h : siteCheck o = true) {s : Site} (hs : s ∈ o.sites)
    {p : Packet} (hp : p ∈ s.code) : p.validEncoding = true := by
  have v := Array.all_eq_true_iff_forall_mem.mp h s hs
  simp only [Bool.and_eq_true] at v
  exact List.all_eq_true.mp v.1.1.1.1.1 p hp

end Dual

namespace Dual

def ISA.goSteps : ISA → Nat | .amd64 => 63 | .arm64 => 34

theorem goto_sim (isa : ISA) (env : Kernel) {rom : ROM} {s : State}
    (base pc target : Nat) (hp : s.pc = base+pc) (ha : s.pc%4 = 0)
    (fit : base+target < 2^64) (h : At rom s.pc (raw (address pc target ++ jump))) :
    ∃ t, Run (isa.machine env rom) isa.goSteps s t ∧ t.pc = base+target := by
  rw [raw,List.flatMap_append] at h
  obtain ⟨h1,h2⟩ := h.split
  change At rom (s.pc+(raw (address pc target)).length) (raw jump) at h2
  cases isa with
  | amd64 =>
    obtain ⟨u,k,r,_⟩ := symbol_addr_X env s base pc target hp
    rw [← k.1] at h2
    refine ⟨_,steps_append (k.2 rom h1) (jump_X env h2),?_⟩
    change (u.reg 11).toNat = _
    rw [r]; exact Nat.mod_eq_of_lt fit
  | arm64 =>
    obtain ⟨u,k,r,_⟩ := symbol_addr_A env s ha base pc target hp
    rw [← k.1] at h2
    have ua : u.pc%4 = 0 := by
      have e : u.pc = s.pc+128 := k.1
      omega
    refine ⟨_,steps_append (k.2 rom h1) (jump_A env ua h2),?_⟩
    change (u.reg 17).toNat = _
    rw [r]; exact Nat.mod_eq_of_lt fit

inductive Path (rom : ROM) (base : Nat) : Nat → Nat → Nat → Prop where
  | stop (pc) : Path rom base 0 pc pc
  | edge {n p q z} : (base+p)%4 = 0 → base+q < 2^64 →
      At rom (base+p) (raw (address p q ++ jump)) → Path rom base n q z → Path rom base (n+1) p z

theorem goto_path (isa : ISA) (env : Kernel) {rom : ROM} {n base p z : Nat} {s : State}
    (h : Path rom base n p z) (hp : s.pc = base+p) :
    ∃ t, Run (isa.machine env rom) (isa.goSteps*n) s t ∧ t.pc = base+z := by
  induction h generalizing s with
  | stop => exact ⟨_,.refl _,hp⟩
  | @edge n p q z ha fit code _ ih =>
    rw [← hp] at ha code
    obtain ⟨u,k,r⟩ := goto_sim isa env base p q hp ha fit code
    obtain ⟨v,g,e⟩ := ih r
    rw [Nat.mul_succ,Nat.add_comm]
    exact ⟨v,steps_append k g,e⟩

theorem goto_loop (isa : ISA) (env : Kernel) {rom : ROM} {base p : Nat} {s : State}
    (hp : s.pc = base+p) (ha : s.pc%4 = 0) (fit : base+p < 2^64)
    (code : At rom s.pc (raw (address p p ++ jump))) :
    ∀ k, ∃ t, Run (isa.machine env rom) k s t := by
  rw [hp] at ha code
  have cycle (n) : Path rom base n p p := by
    induction n with
    | zero => exact .stop _
    | succ n ih => exact .edge ha fit code ih
  intro k
  obtain ⟨v,g,_⟩ := goto_path isa env (cycle k) hp
  have h : isa.goSteps*k ≥ k := by cases isa <;> simp [ISA.goSteps] <;> omega
  rw [← Nat.add_sub_of_le h] at g
  obtain ⟨t,r,_⟩ := steps_split g
  exact ⟨t,r⟩
end Dual

namespace Dual

deriving instance DecidableEq for Event

structure Execution where
  cert : Certificate
  isa : ISA
  base : Nat
  retPC : Nat
  kernel : Kernel
  world : IR.World
  visible : List Nat

def Execution.program (e : Execution) : Module :=
  {e.cert.m with funcs := normalizedFunctions e.cert.m}

def Execution.machine (e : Execution) : Stepper :=
  e.isa.machine e.kernel (loadROM (e.base+e.cert.out.link.start) e.cert.out.text.toList)

def Execution.current (e : Execution) (q : IR.Config) : Option Site :=
  e.cert.out.sites.find? fun s => s.group.fn == q.active.fn &&
    s.group.block == some q.active.block && s.group.idx == some q.active.index &&
    s.group.role != "resume"

def liveSlots (e : Execution) (s : State) (a : IR.Activation) (fp : W) : Bool :=
  match e.program.funcs.find? (·.id == a.fn) with
  | none => false
  | some f =>
    let leaf := e.cert.m.win && frameless f
    (List.range f.regs.size).all fun r =>
      match a.values r with
      | none => true
      | some v => if leaf then v == s.reg 0 else
        readLE s.mem (fp + word (residue (slot r))).toNat 8 == some v.toNat

def savedSlots (e : Execution) (s : State) (fp : W) : List IR.Activation → Bool
  | [] => true
  | caller :: cs =>
    match readLE s.mem fp.toNat 8 with
    | none => false
    | some p => liveSlots e s caller (word p) && savedSlots e s (word p) cs

def atBoundary (e : Execution) (q : IR.Config) (s : State) : Bool :=
  match q.status with
  | .running =>
    let fp := s.reg (if e.isa == .amd64 then 5 else 29)
    (e.current q).any (fun i => s.pc == e.base+i.pc) &&
      liveSlots e s q.active fp && savedSlots e s fp q.callers
  | .returned value => s.pc == e.retPC && value.all (· == s.reg 0)
  | .halted code =>
    match s.trace.getLast? with
    | some (.kernel nr args _) =>
      !e.cert.m.win && nr == (if e.isa == .amd64 then 231 else 94) && args.head? == some code
    | _ => false

def agrees (e : Execution) (q : IR.Config) (s : State) :=
  decide (q.trace = s.trace) && e.visible.all (fun p => q.memory p == s.mem p) && atBoundary e q s

def R (e : Execution) (q : IR.Config) (s : State) : Prop :=
  q.trace = s.trace ∧ (∀ p ∈ e.visible, q.memory p = s.mem p) ∧ atBoundary e q s = true

theorem boundary_sound {e : Execution} {q : IR.Config} {s : State} (h : agrees e q s = true) :
    R e q s := by
  simp [agrees,List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

def execute (step : Stepper) : Nat → State → Option State
  | 0,s => some s
  | n+1,s => (step s).bind (execute step n)

theorem execute_sound {step : Stepper} {n : Nat} {s t : State}
    (h : execute step n s = some t) : Run step n s t := by
  induction n generalizing s with
  | zero => simp [execute] at h; subst t; exact .refl _
  | succ n ih =>
    cases hs : step s with
    | none => simp [execute,hs] at h
    | some u => exact .next hs (ih (s := u) (by simpa [execute,hs] using h))

structure Point where
  ir : IR.Config
  cpu : State

def tick (e : Execution) (p : Point) (n : Nat) : Option Point := do
  let q ← IR.pending e.program e.world p.ir
  let t ← execute e.machine n p.cpu
  let next := IR.commit e.program q
  guard (agrees e next t)
  guard (n > 0 || (e.current p.ir).any (fun s => s.group.size == 0))
  return ⟨next,t⟩

theorem site_replay {e : Execution} {p t : Point} {n : Nat} (h : tick e p n = some t) :
    IR.Step e.program e.world p.ir t.ir ∧ Run e.machine n p.cpu t.cpu ∧ R e t.ir t.cpu := by
  cases hq : IR.pending e.program e.world p.ir with
  | none => simp [tick,hq] at h
  | some q =>
    cases hu : execute e.machine n p.cpu with
    | none => simp [tick,hq,hu] at h
    | some u =>
      cases ha : agrees e (IR.commit e.program q) u with
      | false => simp [tick,hq,hu,guard,ha] at h; contradiction
      | true =>
        simp [tick,hq,hu,guard,ha] at h
        split at h
        · simp at h
          subst t
          exact ⟨.perform hq,execute_sound hu,boundary_sound ha⟩
        · contradiction

inductive Steps (m : Module) (w : IR.World) : Nat → IR.Config → IR.Config → Prop where
  | zero (q) : Steps m w 0 q q
  | next {n p q r} : IR.Step m w p q → Steps m w n q r → Steps m w (n+1) p r

def replay (e : Execution) : List Nat → Point → Option Point
  | [],p => if agrees e p.ir p.cpu then some p else none
  | n::ns,p => (tick e p n).bind (replay e ns)

theorem run_sim_I {e : Execution} {p t : Point} {ns : List Nat}
    (h : replay e ns p = some t) :
    Steps e.program e.world ns.length p.ir t.ir ∧ Run e.machine ns.sum p.cpu t.cpu ∧ R e t.ir t.cpu := by
  induction ns generalizing p with
  | nil =>
    simp only [replay] at h
    split at h
    · cases h; exact ⟨.zero _,.refl _,boundary_sound (by assumption)⟩
    · contradiction
  | cons n ns ih =>
    cases hs : tick e p n with
    | none => simp [replay,hs] at h
    | some u =>
      obtain ⟨a,b,_⟩ := site_replay hs
      obtain ⟨c,d,r⟩ := ih (p := u) (by simpa [replay,hs] using h)
      exact ⟨.next a c,steps_append b d,r⟩

theorem trace_refinement_I {e : Execution} {p t : Point} {ns : List Nat}
    (h : replay e ns p = some t) :
    t.ir.trace = t.cpu.trace ∧ ∀ addr ∈ e.visible, t.ir.memory addr = t.cpu.mem addr :=
  ⟨(run_sim_I h).2.2.1,(run_sim_I h).2.2.2.1⟩

theorem termination_I {e : Execution} {p t : Point} {ns : List Nat} {v : W}
    (h : replay e ns p = some t) (ret : t.ir.status = .returned (some v)) :
    Run e.machine ns.sum p.cpu t.cpu ∧ t.cpu.pc = e.retPC ∧ t.cpu.reg 0 = v := by
  obtain ⟨_,steps,_,_,hb⟩ := run_sim_I h
  simp [atBoundary,ret] at hb
  exact ⟨steps,hb.1,hb.2.symm⟩

theorem divergence_I {e : Execution} {p : Point}
    (h : ∀ n, ∃ ns : List Nat, n ≤ ns.sum ∧ (replay e ns p).isSome) :
    ∀ n, ∃ t, Run e.machine n p.cpu t := by
  intro n
  obtain ⟨ns,hn,hp⟩ := h n
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp hp
  have k := (run_sim_I hu).2.1
  rw [← Nat.add_sub_of_le hn] at k
  obtain ⟨t,r,_⟩ := steps_split k
  exact ⟨t,r⟩

theorem paired_replay {ex ea : Execution} {x a tx ta : Point} {nx na : List Nat} {v : W}
    (hx : replay ex nx x = some tx) (ha : replay ea na a = some ta)
    (coupled : tx.ir.trace = ta.ir.trace) (rx : tx.ir.status = .returned (some v))
    (ra : ta.ir.status = .returned (some v)) :
    tx.cpu.reg 0 = ta.cpu.reg 0 ∧ tx.cpu.trace = ta.cpu.trace := by
  exact ⟨(termination_I hx rx).2.2.trans (termination_I ha ra).2.2.symm,
    (trace_refinement_I hx).1.symm.trans (coupled.trans (trace_refinement_I ha).1)⟩
end Dual

namespace Dual

def leafExecution (c : Certificate) (isa : ISA) : Execution where
  cert := c
  isa := isa
  base := 0x140000000
  retPC := 0x140000800
  kernel := fun _ _ _ => none
  visible := []
  world := {
    symbol := fun id => word (0x140000000 + (c.out.link.sym id).pc)
    label := fun id b => word (0x140000000 + ((c.out.link.sym id).labels[b]?.getD 0))
    accessible := fun _ _ _ _ => false
    allocate := fun _ _ _ => none
    external := fun _ _ _ => none
    vaArm := isa.arm
    vaImage := fun q => q.memory
    liveJump := fun _ _ _ => false
    resume := fun _ => 0
    sp := fun _ => 0x7fff0008
    fp := fun _ => 0
  }

def leafInitial (e : Execution) (f : Func) : Point :=
  let sp := 0x7fff0008
  let memory := writeLE (fun _ => none) sp 8 e.retPC
  let q : IR.Config := {
    active := {fn := f.id,generation := 0,values := fun _ => none,locals := #[]}
    callers := [], memory,mode := 0,flags := 0,saved := fun _ => none,fresh := 1,trace := []
  }
  let cpu : State := {
    pc := e.base+(e.cert.out.link.sym f.id).pc
    reg := fun j => if e.isa == .amd64 then (if j == 4 then word sp else 0)
      else if j == 30 then word e.retPC else if j == 31 then word (sp+8) else 0
    vec := fun _ => 0
    flags := {},mem := memory,control := 0,status := 0
    writable := fun _ => false
    readable := fun p => sp ≤ p && p < sp+8
    observable := fun _ => false
  }
  ⟨q,cpu⟩

def leafSchedule (isa : ISA) (f : Func) : List Nat :=
  let ret := if isa == .amd64 then 5 else 2
  match (f.blocks[0]?.getD #[]).toList with
  | [i,_] =>
    let w := (f.reg i.d).width
    let n := match isa with
      | .amd64 => if w == 8 then 52 else if w == 4 then 57 else 56
      | .arm64 => if w == 8 then 25 else 28
    [n,ret]
  | _ => [ret]

def directStartup (m : Module) (f : Func) : Bool :=
  m.win && !m.shared && f.id == m.lookup "main" &&
    m.funcs.all frameless && !m.funcs.any (·.id == m.lookup "__dualcc_crt_start")

def initialCPU (e : Execution) (f : Func) :=
  let cpu := (leafInitial e f).cpu
  if directStartup e.cert.m f then {cpu with pc := e.base + e.cert.out.link.start} else cpu

def entrySteps (e : Execution) (f : Func) :=
  if directStartup e.cert.m f then e.isa.goSteps else 0

def leafCheck (c : Certificate) (f : Func) (isa : ISA) : Bool :=
  let e := leafExecution c isa
  let q := (leafInitial e f).ir
  (execute e.machine (entrySteps e f) (initialCPU e f)).any fun s =>
    agrees e q s &&
      (replay e (leafSchedule isa f) ⟨q,s⟩).any (fun t =>
        match t.ir.status with
        | .returned _ => true
        | _ => false)

def leafAudit (c : Certificate) : Bool :=
  !c.m.win || c.m.funcs.all fun f =>
    !frameless f || (leafCheck c f .amd64 && leafCheck c f .arm64)

theorem entry_I {c : Certificate} {f : Func} (h : leafAudit c = true) (win : c.m.win = true)
    (member : f ∈ c.m.funcs) (leaf : frameless f = true) (isa : ISA) :
    let e := leafExecution c isa
    let q := (leafInitial e f).ir
    let ns := leafSchedule isa f
    ∃ s t, Run e.machine (entrySteps e f) (initialCPU e f) s ∧ R e q s ∧
      replay e ns ⟨q,s⟩ = some t ∧ ∃ value, t.ir.status = .returned value := by
  simp only [leafAudit,win,Bool.not_true,Bool.false_or,Array.all_eq_true_iff_forall_mem] at h
  have both := h f member
  simp [leaf] at both
  have checked : leafCheck c f isa = true := by cases isa; exact both.1; exact both.2
  intro e q ns
  let returned := fun t : Point => match t.ir.status with | .returned _ => true | _ => false
  change ((execute e.machine (entrySteps e f) (initialCPU e f)).any fun s =>
    agrees e q s && (replay e ns ⟨q,s⟩).any returned) = true at checked
  cases he : execute e.machine (entrySteps e f) (initialCPU e f) with
  | none => simp [he] at checked
  | some s =>
    simp only [he,Option.any,Bool.and_eq_true] at checked
    cases hr : replay e ns ⟨q,s⟩ with
    | none => simp [hr] at checked
    | some t =>
      refine ⟨s,t,execute_sound he,boundary_sound checked.1,hr,?_⟩
      cases hv : t.ir.status with
      | running | halted => simp [hr,returned,hv] at checked
      | returned v => exact ⟨v,rfl⟩

theorem leaf_run {c : Certificate} {f : Func} (h : leafAudit c = true) (win : c.m.win = true)
    (member : f ∈ c.m.funcs) (leaf : frameless f = true) (isa : ISA) :
    let e := leafExecution c isa
    let q := (leafInitial e f).ir
    let ns := leafSchedule isa f
    ∃ (t : Point) (value : Option W),
      Steps e.program e.world ns.length q t.ir ∧
      Run e.machine (entrySteps e f + ns.sum) (initialCPU e f) t.cpu ∧
      t.ir.status = .returned value ∧ t.cpu.pc = e.retPC ∧
      (∀ v, value = some v → t.cpu.reg 0 = v) ∧ t.ir.trace = t.cpu.trace := by
  obtain ⟨s,t,k,_,hr,v,hv⟩ := entry_I h win member leaf isa
  obtain ⟨ir,mach,tr,_,hb⟩ := run_sim_I hr
  simp [atBoundary,hv] at hb
  exact ⟨t,v,ir,steps_append k mach,hv,hb.1,
    fun x hx => (termination_I hr (hv.trans (congrArg IR.Status.returned hx))).2.2,tr⟩
end Dual
