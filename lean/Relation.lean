-- SPDX-License-Identifier: Apache-2.0
import ScalarLayout
import Local
import Restore
import Capture
import Placement
import Linkage
import Liveness

namespace Dual

structure Model where
  cert : Certificate
  base : Nat
  world : IR.World
  f : Func
  stack : StackMap
  rva : Nat → Nat → Nat

namespace Model

def program (d : Model) := d.cert.program
def link (d : Model) := d.cert.out.link
def rom (d : Model) := d.cert.rom d.base
def machine (d : Model) (a : ISA) (env : Kernel) := a.machine env d.rom
def here (d : Model) (q : IR.Config) := d.rva q.active.block q.active.index
def rank (d : Model) (q : IR.Config) :=
  (d.f.blocks[q.active.block]?.getD #[]).size - q.active.index

structure Valid (d : Model) : Prop where
  fn : d.program.funcs.find? (·.id == d.f.id) = some d.f
  width : ∀ r, Width (d.f.reg r).width
  stack : d.stack.Valid
  count : d.stack.level.count = d.f.regs.size
  localAddr : ∀ j x, d.stack.locals[j]? = some x →
    x = localBase (word d.stack.level.fp) (localOffset d.f j) (d.f.localAlign j)
  label : ∀ b, d.world.label d.f.id b = word (d.base+d.link.label d.f.id b)
  symbol : ∀ j, d.cert.m.imported j = false → d.world.symbol j = word (d.base+(d.link.sym j).pc)
  entry : ∀ b, d.rva b 0 = d.link.label d.f.id b
  fits : ∀ b, d.base+d.link.label d.f.id b < 2^64
  bias : d.base%4 = 0
  extent : d.base+d.link.stop < 2^64

end Model

structure Checked (c : Certificate) : Prop where
  wf : WellFormed c.m
  lower : Dual.lower c.m c.cfg = .ok c.out
  layout : siteCheck c.out = true
  templates : templateCheck c = true
  scratch : liveCheck c.out = true

def nextIR (q : IR.Config) := {q with active := {q.active with index := q.active.index+1}}
def gotoIR (q : IR.Config) (b : Nat) := {q with active := IR.gotoBlock q.active b}

structure SaveOK (d : Model) (q : IR.Config) (i : Ins) : Prop where
  resume : d.world.resume q = word (d.base + stubPC d.f i (d.here q))
  stack : d.world.sp q = word (d.stack.level.fp-d.stack.level.depth)
  frame : d.world.fp q = word d.stack.level.fp
  span : ∀ p, q.active.values i.a = some p → PublicSpan d.stack p 24 true

-- A live jump buffer names the saved activation and an actual resume site.
structure SavedAt (d : Model) (q : IR.Config) (p : W) (snap : IR.Snapshot) : Prop where
  generation : q.active.generation = snap.generation
  span : PublicSpan d.stack p 24 false
  pc : readLE q.memory p.toNat 8 = some snap.resume.toNat
  sp : readLE q.memory (p.toNat+8) 8 = some (word (d.stack.level.fp-d.stack.level.depth)).toNat
  fp : readLE q.memory (p.toNat+16) 8 = some (word d.stack.level.fp).toNat
  dest : snap.result < d.stack.level.count
  site : ∃ site ∈ d.cert.out.sites, ∃ orig, site.group.role = "resume" ∧
    instructionAt d.program.funcs site.group = some (d.f,orig) ∧ orig.d = snap.result ∧
    orig.b = snap.block ∧ snap.resume.toNat = d.base+site.pc

def RestoreOK (d : Model) (q : IR.Config) (i : Ins) :=
  ∀ p snap, q.active.values i.a = some p → q.saved p = some snap →
    d.world.liveJump q p snap.generation = true → SavedAt d q p snap

def VaCopyOK (d : Model) (q : IR.Config) (i : Ins) :=
  ∀ p src, q.active.values i.a = some p → q.active.values i.b = some src →
    PublicSpan d.stack p 32 true ∧ PublicSpan d.stack src 32 false ∧
      CursorAction.Defined q.memory src 32 ∧ DisjointBytes p.toNat 32 src.toNat 32

structure Profiles (d : Model) (q : IR.Config) : Prop where
  frame : d.world.fp q = word d.stack.level.fp
  x : (cursorFrame d.cert.m d.f).x.cur.arm = false
  arm : (cursorFrame d.cert.m d.f).a.cur.arm = true

structure VaStartOK (a : ISA) (d : Model) (q : IR.Config) (i : Ins) : Prop extends Profiles d q where
  stack : firstStack (IR.vaProfile d.program d.f d.world.vaArm) =
    firstStack (IR.vaProfile d.cert.m d.f a.arm)
  offsets : packedOffsets (IR.vaProfile d.program d.f d.world.vaArm) =
    packedOffsets (IR.vaProfile d.cert.m d.f a.arm)
  span : ∀ p, q.active.values i.a = some p → PublicSpan d.stack p 32 true

structure VaArgOK (a : ISA) (d : Model) (q : IR.Config) (i : Ins) : Prop extends Profiles d q where
  plan : CursorAction.program d.program (IR.vaProfile d.program d.f d.world.vaArm) i =
    CursorAction.program d.cert.m (IR.vaProfile d.cert.m d.f a.arm) i
  input : CursorInput d.stack q.active.values q.memory (d.world.vaImage q)
  safe : CursorAction.SafeList d.stack i (d.world.vaImage q)
    (CursorAction.program d.cert.m (IR.vaProfile d.cert.m d.f a.arm) i)
  scalar : CursorAction.ScalarPlan d.stack d.f i (d.world.vaImage q)
    (CursorAction.program d.cert.m (IR.vaProfile d.cert.m d.f a.arm) i)

inductive Operation (a : ISA) (d : Model) (q : IR.Config) (i : Ins) : Prop where
  | const : i.tag = .const → Operation a d q i
  | mov : i.tag = .mov → Operation a d q i
  | localAddr : i.tag = .localAddr → Operation a d q i
  | symbol : i.tag = .symbol → d.cert.m.imported i.a = false → Operation a d q i
  | cast : i.tag = .cast → Operation a d q i
  | unary : i.tag = .un → (i.sub = "neg" ∨ i.sub = "not") → Operation a d q i
  | bin : i.tag = .bin → Operation a d q i
  | compare : i.tag = .icmp → Operation a d q i
  | offset : i.tag = .offset → Operation a d q i
  | load : i.tag = .load → (∀ p, q.active.values i.a = some p →
      d.world.accessible q p (d.f.reg i.d).width false = true →
      AccessOK d.stack p (d.f.reg i.d).width false i.vol) → Operation a d q i
  | store : i.tag = .store → (∀ p, q.active.values i.a = some p →
      d.world.accessible q p (d.f.reg i.b).width true = true →
      AccessOK d.stack p (d.f.reg i.b).width true i.vol) → Operation a d q i
  | goto : i.tag = .goto → Operation a d q i
  | branch : i.tag = .branch → Operation a d q i
  | ijump : i.tag = .ijump → Operation a d q i
  | halt : i.tag = .halt → Operation a d q i
  | leave : i.tag = .ret → i.discard = true → d.stack.outer = [] →
      d.stack.parent < 2^64 → d.stack.ret < 2^64 → Operation a d q i
  | unreachable : i.tag = .unreachable → Operation a d q i
  | save : i.tag = .save → SaveOK d q i → Operation a d q i
  | restore : i.tag = .restore → RestoreOK d q i → Operation a d q i
  | vacopy : i.tag = .vacopy → VaCopyOK d q i → Operation a d q i
  | vastart : i.tag = .vastart → VaStartOK a d q i → Operation a d q i
  | vaarg : i.tag = .vaarg → VaArgOK a d q i → Operation a d q i
  | vaend : i.tag = .vaend → Operation a d q i
  | env : i.tag = .env → Operation a d q i

-- Placement refers only to the source position and the two-pass layout.
-- The byte equality is derived separately from the checked certificate.
structure Located (d : Model) (q : IR.Config) (i : Ins) : Prop where
  site : ∃ s ∈ d.cert.out.sites, s.pc = d.here q ∧
    s.group.fn = q.active.fn ∧ s.group.block = some q.active.block ∧
    s.group.idx = some q.active.index ∧ s.group.role ≠ "resume" ∧
    instructionAt d.program.funcs s.group = some (d.f,i) ∧
    (i.terminal = false → d.here (nextIR q) = s.pc+s.group.size)
  index : q.active.index < (d.f.blocks[q.active.block]?.getD #[]).size
  body : bodyTemplate d.cert.m d.f i = true
  dst : (i.operands d.program).2 = some i.d → i.d < d.f.regs.size

structure Placed (a : ISA) (d : Model) (q : IR.Config) (i : Ins) : Prop extends Located d q i where
  op : Operation a d q i

def Covered (a : ISA) (d : Model) (q : IR.Config) :=
  ∀ f i, IR.lookup d.program q = some (f,i) → f = d.f ∧ Placed a d q i

structure Live (d : Model) (q : IR.Config) : Prop where
  fn : q.active.fn = d.f.id
  locals : q.active.locals = d.stack.locals
  callers : q.callers = d.stack.outer.map Suspended.caller

def Position (a : ISA) (d : Model) (q : IR.Config) (s : State) :=
  match q.status with
  | .running => s.pc = d.base+d.here q
  | .halted v => ExitAt a d.rom s v
  | .returned v => s.pc = d.stack.ret ∧ s.reg a.fp = word d.stack.parent ∧
      s.reg a.sp = word d.stack.level.fp+16 ∧ ∀ x, v = some x → s.reg 0 = x

structure SimRel (a : ISA) (d : Model) (q : IR.Config) (s : State) (view : EventView := .raw) : Prop where
  valid : d.Valid
  live : Live d q
  typed : IR.Typed d.program q
  data : DataRel d.stack q.active.values q.memory q.trace s.storage view a q.mode q.flags
  position : Position a d q s
  frame : q.status = .running → s.reg a.fp = word d.stack.level.fp
  stack : q.status = .running → s.reg a.sp = word (d.stack.level.fp-d.stack.level.depth)

abbrev SimRelX (d : Model) (q : IR.Config) (s : State) (view : EventView := .raw) := SimRel .amd64 d q s view
abbrev SimRelA (d : Model) (q : IR.Config) (s : State) (view : EventView := .raw) := SimRel .arm64 d q s view

def Advances (a : ISA) (env : Kernel) (d : Model) (q q' : IR.Config) (s : State) (view : EventView := .raw) :=
  ∃ n t, Run (d.machine a env) n s t ∧ SimRel a d q' t view ∧ (n > 0 ∨ d.rank q' < d.rank q)

theorem SimRel.read {a d q s view} (h : SimRel a d q s view) (run : q.status = .running) {r x} (v : q.active.values r = some x) :
    QuietRead s (cell (s.reg a.fp) (slot r)) x := by
  rw [h.frame run,h.valid.stack.level.slot_eq]
  exact h.data.slot_read h.valid.stack v

theorem SimRel.bound {a d q s view} (h : SimRel a d q s view) {r x} (v : q.active.values r = some x) :
    x.toNat < 256^(d.f.reg r).width := by
  have b := h.typed r x v
  rw [IR.width,h.live.fn,h.valid.fn,Option.getD_some,byte_power] at b
  exact b

theorem SimRel.commit {a d q s view} (h : SimRel a d q s view) {u : IR.Config}
    (fn : u.active.fn = q.active.fn) (values : u.active.values = q.active.values) :
    IR.commit d.program u = u := by
  have eq : (fun r => (u.active.values r).map (zext (IR.width d.program u r))) = u.active.values := by
    funext r
    rw [values]
    cases e : q.active.values r with
    | none => rfl
    | some x =>
      have w : IR.width d.program u r = IR.width d.program q r := by simp only [IR.width,fn]
      rw [w,Option.map,zext_same (h.typed r x e)]
  unfold IR.commit
  simp only [eq]

theorem SimRel.assignment {a d q s view} (h : SimRel a d q s view) (r : Nat) (x : W) :
    (IR.commit d.program (IR.update (nextIR q) r x)).active.values =
      putValue q.active.values r (zext ((d.f.reg r).width*8) x) := by
  funext j
  change (putValue q.active.values r x j).map (zext (IR.width d.program q j)) = _
  simp only [putValue]
  split
  · rename_i eq
    rw [beq_iff_eq.mp eq,Option.map,IR.width,h.live.fn,h.valid.fn]
    rfl
  · cases e : q.active.values j with
    | none => rfl
    | some y => rw [Option.map,zext_same (h.typed j y e)]

structure Ready (a : ISA) (d : Model) (q : IR.Config) (s : State) (i : Ins) (view : EventView) extends SimRel a d q s view where
  running : q.status = .running
  checked : Checked d.cert
  fp : s.reg a.fp = word d.stack.level.fp
  sp : s.reg a.sp = word (d.stack.level.fp-d.stack.level.depth)
  placed : Located d q i
  pc : s.pc = d.base+d.here q
  align : s.pc%4 = 0
  code : At d.rom s.pc (raw (bodyCode d.cert.m d.link d.f (d.here q) i))
  next : i.terminal = false →
    d.here (nextIR q) = d.here q + (raw (bodyCode d.cert.m d.link d.f (d.here q) i)).length
  safe : SafeX (bodyCode d.cert.m d.link d.f (d.here q) i)
  fit : s.pc + (raw (bodyCode d.cert.m d.link d.f (d.here q) i)).length < 2^64

theorem SimRel.ready {a d q s i view} (h : SimRel a d q s view) (check : Checked d.cert)
    (running : q.status = .running) (placed : Located d q i) : Ready a d q s i view := by
  have pc : s.pc = d.base+d.here q := by simpa [Position,running] using h.position
  obtain ⟨site,mem,loc,_,_,_,role,op,fall⟩ := placed.site
  obtain ⟨c,safe⟩ := template_exact check.templates mem op role placed.body
  have loaded := site_loaded check.layout mem d.base
  have valid := Array.all_eq_true_iff_forall_mem.mp check.layout site mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  have lim := valid.1.1.2
  obtain ⟨al,len,_⟩ := layout_exact check.layout mem
  change raw site.code = raw (bodyCode d.cert.m d.link d.f site.pc i) at c
  rw [loc] at c safe
  refine ⟨h,running,check,h.frame running,h.stack running,placed,pc,?_,?_,?_,safe,?_⟩
  · rw [pc,← loc,Nat.add_mod,h.valid.bias,al]
  · rw [pc,← c,← loc]; exact loaded
  · intro term; rw [← c,len,fall term,loc]
  · rw [← c]
    have size : d.base+d.cert.out.link.stop < 2^64 := h.valid.extent
    omega

theorem Ready.nohelper {a d q s i view} (h : Ready a d q s i view) : i.helper d.f = none := by
  have b := h.placed.body
  unfold bodyTemplate at b
  exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).2

theorem guard_true {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_cases hp : p
  · exact hp
  · simp [guard,hp] at h

namespace Ready
variable {a : ISA} {d : Model} {q u : IR.Config} {s : State} {i : Ins} {view : EventView} (h : Ready a d q s i view)
include h

theorem finish (env : Kernel) {t : State} (step : IR.Step d.program d.world q (IR.commit d.program u))
    (term : i.terminal = false) (live : Live d u) (status : u.status = .running)
    (block : u.active.block = q.active.block) (idx : u.active.index = q.active.index+1)
    (k : Chain a env s (bodyCode d.cert.m d.link d.f (d.here q) i) t)
    (data : DataRel d.stack (IR.commit d.program u).active.values u.memory u.trace t.storage view a u.mode u.flags) :
    Advances a env d q (IR.commit d.program u) s view := by
  obtain ⟨n,run,_⟩ := k.run h.code
  refine ⟨n,t,run,⟨h.valid,?_,IR.ir_preservation step,data,?_,fun _ => k.fp.trans h.fp,fun _ => k.sp.trans h.sp⟩,.inr ?_⟩
  · exact ⟨live.fn,live.locals,live.callers⟩
  · have next : d.here (IR.commit d.program u) = d.here (nextIR q) := by
      change d.rva u.active.block u.active.index = _
      rw [block,idx]; rfl
    have st : (IR.commit d.program u).status = .running := status
    simp only [Position,st,next,h.next term,k.pc,h.pc,Nat.add_assoc]
  · have := h.placed.index
    change d.rank u < d.rank q
    unfold Model.rank
    rw [block,idx]
    omega

end Ready
end Dual

namespace Dual

def Model.indexed (d : Model) :=
  d.rva = d.cert.out.rva d.cert.out.index d.f.id

theorem lower_placed {d : Model} {q : IR.Config} {i : Ins}
    (lowered : lower d.cert.m d.cert.cfg = .ok d.cert.out)
    (ix : d.indexed) (fn : q.active.fn = d.f.id)
    (look : IR.lookup d.program q = some (d.f,i))
    (body : bodyTemplate d.cert.m d.f i = true) : Located d q i := by
  simp only [IR.lookup,fn,bind,Option.bind_eq_some,pure,Option.some.injEq,Prod.mk.injEq] at look
  obtain ⟨_,find,block,hb,_,hk,rfl,rfl⟩ := look
  obtain ⟨s,src⟩ := lower_coverage lowered (Array.mem_of_find?_eq_some find) hb hk
  refine ⟨⟨s,src.member,?_,src.fn.trans fn.symm,src.blockId,src.index,src.role,?_,?_⟩,?_,body,src.dest⟩
  · rw [Model.here,ix]; exact src.pc
  · simp only [instructionAt,src.fn,src.blockId,src.index,find,bind,Option.bind,hb,hk]; rfl
  · intro term; rw [Model.here,ix]; exact (src.next term).2
  · rw [hb]; exact (Array.getElem?_eq_some_iff.mp hk).choose

end Dual
