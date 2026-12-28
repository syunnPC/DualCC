-- SPDX-License-Identifier: Apache-2.0
import ByteRoute
import Unwind
import Expansion

namespace Dual

theorem entered_nonmem (a : ISA) (s : State) (m : Module) (fr : Frame) :
    enteredStorage a s m fr = {s.storage with mem := (enteredStorage a s m fr).mem} := by
  have fold (fp : W) (ops : List Move) (st : Storage) :
      ops.foldl (Move.eval fp) st = {st with mem := (ops.foldl (Move.eval fp) st).mem} := by
    induction ops generalizing st with
    | nil => rfl
    | cons op ops ih => exact ih (Move.eval fp st op)
  unfold enteredStorage
  apply Eq.trans (fold _ _ _)
  unfold bankStorage
  rw [opened_nonmem]

theorem Passed.nonmem {a s t depth c target link} (h : Passed a s t depth c target link)
    (m : Module) (fr : Frame) :
    (enteredStorage a t m fr).plain = {s.storage.plain with mem := (enteredStorage a t m fr).mem} := by
  have st : t.storage.plain = {s.storage.plain with mem := t.mem} := by
    rw [show t.mem = t.storage.plain.mem from rfl,h.mem]
    unfold callImage
    rw [outgoing_nonmem]
    cases a <;> rfl
  conv => lhs; rw [entered_nonmem]
  exact congrArg (fun x : Storage => {x with mem := (enteredStorage a t m fr).mem}) st

theorem Passed.frame {a s t depth c target link} (h : Passed a s t depth c target link) :
    newFrame a t = s.reg a.sp-16 := by
  cases a with
  | arm64 => exact congrArg (fun v : W => v-16) h.sp
  | amd64 =>
    change t.reg ISA.amd64.sp-8 = _
    rw [h.sp]
    change s.reg ISA.amd64.sp-8-8 = _
    rw [← BitVec.add_neg_eq_sub,← BitVec.add_neg_eq_sub,BitVec.add_assoc,← BitVec.add_neg_eq_sub]; rfl

-- Slot padding is observable to the next full-width slot load. Attribute
-- every byte either to a defined caller byte or to explicit zero filling.
inductive SourceByte (l : StackMap) (q : IR.Config) : Move.Origin → Option UInt8 → Prop where
  | zero : SourceByte l q (.literal 0) (some 0)
  | user {p} (visible : l.public p) : SourceByte l q (.addr p) (q.memory p)
  | slot {r x i} (v : q.active.values r = some x) (bound : i < 8) :
      SourceByte l q (.addr ((l.level.slotAddr r).toNat+i)) (some (x.toNat / 256^i).toUInt8)

theorem SourceByte.value {l q src b} (h : SourceByte l q src b)
    {st view a mem} (data : DataRel {l with saved := mem} q.active.values q.memory q.trace st view a q.mode q.flags) :
    Move.byte st.mem src = b := by
  cases h with
  | zero => rfl
  | user visible => exact data.user _ visible
  | slot v bound => exact readLE_byte (data.slots _ _ v).2 bound

def slotByte (x : W) (i : Nat) := some (x.toNat / 256^i).toUInt8

theorem slot_bytes {m : Memory} {p : Nat} {x : W}
    (h : ∀ i < 8, m (p+i) = slotByte x i) : readLE m p 8 = some x.toNat := by
  rw [← readLE_writeLE m p 8 x.toNat x.isLt]
  apply readLE_ext
  intro j lo hi
  have := h (j-p) (by omega)
  rw [Nat.add_sub_of_le lo] at this
  rw [writeLE,if_pos ⟨lo,hi⟩]
  exact this

namespace Interproc

structure Invocation where
  parent : Prepared
  callee : Prepared
  call : Call
  args : List W
  memory : Memory

def Invocation.entry (v : Invocation) (d : ModuleModel) (q : IR.Config) (g : Func) (l : StackMap) :=
  IR.commit d.cert.program (IR.activate q (nextIR q) v.call.i g v.args l.locals v.memory)

def Invocation.link (v : Invocation) (d : ModuleModel) (f : Func) (q : IR.Config) :=
  returnPC d.cert.out.link d.base
    (d.cert.out.rva d.cert.out.index f.id q.active.block q.active.index) v.parent.fr.depth v.call

def target (d : ModuleModel) (g : Func) := word (d.base+(d.cert.out.link.sym g.id).pc)

inductive Dispatch (d : ModuleModel) (f : Func) (i : Ins) : Ins → Prop where
  | actual : Dispatch d f i i
  | helper {name c} (h : i.helper f = some name) (exp : expandCall d.cert.program f i = .ok c)
      (names : ∀ g, d.cert.program.funcs.find? (fun g => g.id == d.cert.program.lookup name) = some g →
        d.cert.program.funcs.find? (fun g => d.cert.program.name g.id == name) = some g)
      (symbols : ∀ g, d.cert.program.funcs.find? (fun g => g.id == d.cert.program.lookup name) = some g →
        d.cert.program.funcs.find?
          (fun g => d.world.symbol g.id == d.world.symbol (d.cert.program.lookup name)) = some g)
      (scalar : (d.cert.program.sigs[c.sig]?.getD default).result.any Ty.object = false)
      (signature : matchesSig d.cert.program (d.cert.program.sigs[c.sig]?.getD default)
        (d.cert.program.sigs[c.sig]?.getD default) = true) : Dispatch d f i c

theorem Dispatch.evaluate {d f i j} (h : Dispatch d f i j) (q : IR.Config) :
    IR.evaluate d.cert.program d.world q f i = IR.evaluate d.cert.program d.world q f j := by
  cases h with
  | actual => rfl
  | helper h exp names symbols scalar signature =>
    exact helper_call_step _ _ h exp names symbols scalar signature

theorem Dispatch.expanded {d f i j} (h : Dispatch d f i j) (op : j.tag = .call ∨ j.tag = .icall) :
    bodyTemplate d.cert.m f i = false := by
  cases h with
  | actual => rcases op with e|e <;> simp [bodyTemplate,e]
  | helper h => simp [bodyTemplate,h]

structure Internal (d : ModuleModel) (f : Func) (q : IR.Config) (i : Ins)
    (g : Func) (l : StackMap) (v : Invocation) : Prop where
  operation : v.call.i.tag = .call ∨ v.call.i.tag = .icall
  parent : preparedFor d.cert.m f.id = some v.parent
  plan : (v.parent.calls[q.active.block]?.getD #[])[q.active.index]?.join = some v.call
  dispatch : Dispatch d f i v.call.i
  prep : preparedFor d.cert.m g.id = some v.callee
  framed : v.callee.fr.leaf = false
  fn : g ∈ d.cert.program.funcs
  localFn : d.cert.m.imported g.id = false
  size : (d.cert.out.link.sym g.id).len ≠ 0
  fits : d.base+(d.cert.out.link.sym g.id).pc < 2^64
  direct : v.call.i.tag ≠ .icall → v.call.i.a = g.id
  pointer : v.call.i.tag = .icall → q.active.values v.call.i.a = some (target d g)
  resolve : d.cert.program.funcs.find? (fun u => d.world.symbol u.id == target d g) = some g
  actual : v.call.i.args.toList.mapM q.active.values = some v.args
  alloc : d.world.allocate q g v.args = some (l.locals,v.memory)

theorem Internal.evaluate {d f q i g l v z} (h : Internal d f q i g l v)
    (sym : d.world.symbol g.id = target d g)
    (step : IR.evaluate d.cert.program d.world q f i = some z) :
    IR.commit d.cert.program z = v.entry d q g l := by
  have no : v.call.i.helper f = none := by rcases h.operation with e|e <;> rw [Ins.helper,e] <;> rfl
  have eq : (if v.call.i.tag == .icall then q.active.values v.call.i.a else some (d.world.symbol v.call.i.a)) =
      some (target d g) := by
    rcases h.operation with e|e
    · rw [h.direct (by rw [e]; nofun),sym,e]; rfl
    · rw [h.pointer e,e]; rfl
  have alloc := h.alloc
  have args := h.actual
  rw [h.dispatch.evaluate] at step
  unfold Invocation.entry
  rcases h.operation with e|e <;> rw [e] at eq <;>
    simp only [IR.evaluate,no,e,args,bind,Option.bind_eq_some,pure,Option.some.injEq,
      eq,IR.enter,alloc] at step
  all_goals
    simp only [show (Tag.call == Tag.icall) = false by rfl,
      show (Tag.icall == Tag.icall) = true by rfl,Bool.false_eq_true,if_false,if_true] at eq step
    obtain ⟨_,_,_,_,_,rfl,rest⟩ := step
    try rw [Option.some.injEq] at eq
    simp only [eq,h.resolve,alloc,bind,Option.bind_eq_some,pure,Option.some.injEq] at rest
    obtain ⟨_,rfl,rest⟩ := rest
    simp only [h.resolve,alloc,bind,Option.bind_eq_some,pure,Option.some.injEq] at rest
    obtain ⟨_,_,_,⟨_,rfl,_,_,rfl⟩,rfl⟩ := rest
    rfl

end Interproc
end Dual

namespace Dual.Interproc

-- The suspended stack has a concrete byte snapshot. The values of unused
-- argument registers are existential and are not predicted by the source.
structure FrameState where
  fn : Func
  stack : StackMap
  history : Memory → Prop := fun _ => True

def FrameState.atMem (c : FrameState) (mem : Memory) :=
  {c.stack with saved := mem}

def FrameState.model (c : FrameState) (d : ModuleModel) := d.focus c.fn c.stack

def Related (a : ISA) (d : ModuleModel) (c : FrameState) (q : IR.Config) (s : State)
    (view : EventView) :=
  ∃ mem, c.history mem ∧ FrameSimRel a d c.fn (c.atMem mem) q s view

theorem Related.trace {a d c q s view} (h : Related a d c q s view) :
    view.events s.trace = q.trace := by
  obtain ⟨_,_,rel⟩ := h; exact rel.data.trace

theorem Related.position {a d c q s view} (h : Related a d c q s view) :
    Position a (c.model d) q s := by
  obtain ⟨_,_,rel⟩ := h; exact rel.position

def Via (a : ISA) (d : ModuleModel) (c next : FrameState) (q : IR.Config)
    (v : Invocation) (s t : State) (p : Nat) (b : Option UInt8) :=
  ∃ src, ByteRoute a s t v.parent.fr.depth v.call (target d next.fn) d.cert.m v.callee.fr p src ∧
    SourceByte c.stack q src b

structure PushOK (a : ISA) (d : ModuleModel) (c next : FrameState) (q : IR.Config)
    (v : Invocation) (s t : State) : Prop where
  enter : EnterOK a t d.cert.m v.callee.fr
  history : next.history (enteredStorage a t d.cert.m v.callee.fr).mem
  valid : (d.focus next.fn (next.atMem (enteredStorage a t d.cert.m v.callee.fr).mem)).Valid
  slots : ∀ r x, (v.entry d q next.fn next.stack).active.values r = some x →
    r < next.stack.level.count ∧ ∀ j < 8,
      Via a d c next q v s t ((next.stack.level.slotAddr r).toNat+j) (slotByte x j)
  objects : ∀ p, next.stack.public p → Via a d c next q v s t p (v.memory p)
  scratch : ∀ j, next.stack.level.fp ≤ j+40 → j+24 < next.stack.level.fp →
    ∃ src, ByteRoute a s t v.parent.fr.depth v.call (target d next.fn) d.cert.m v.callee.fr j src ∧
      (Move.byte s.mem src).isSome = true

structure Push (a : ISA) (view : EventView) (d : ModuleModel) (q : IR.Config)
    (c next : FrameState) (i : Ins) (v : Invocation) : Prop extends
    Internal d c.fn q i next.fn next.stack v where
  stack : next.stack.outer =
    ⟨c.stack.level,IR.suspend (nextIR q) v.call.i,v.link d c.fn q⟩ :: c.stack.outer
  fp : word next.stack.level.fp = word c.stack.level.sp - 16
  sp : word next.stack.level.sp = word next.stack.level.fp - word v.callee.fr.depth
  perm : c.stack.rd = next.stack.rd ∧ c.stack.wr = next.stack.wr ∧ c.stack.obs = next.stack.obs
  call : ∀ s, Related a d c q s view → CallOK a s v.parent.fr.depth v.call (target d next.fn)
  safe : ∀ s, Related a d c q s view → ∀ t,
    Passed a s t v.parent.fr.depth v.call (target d next.fn) (word (v.link d c.fn q)) →
    PushOK a d c next q v s t

theorem push_step {a view d q c next i v s z} (env : Kernel) (checked : Checked d.cert)
    (rel : Related a d c q s view) (running : q.status = .running)
    (look : IR.lookup d.cert.program q = some (c.fn,i)) (push : Push a view d q c next i v)
    (step : IR.Step d.cert.program d.world q (IR.commit d.cert.program z))
    (eval : IR.evaluate d.cert.program d.world q c.fn i = some z) :
    ∃ n u, 0 < n ∧ Run (d.machine a env) n s u ∧ Related a d next (IR.commit d.cert.program z) u view := by
  have call := push.call s rel
  have safe := push.safe s rel
  obtain ⟨old,_,r⟩ := rel
  have id : q.active.fn = c.fn.id := r.live.fn
  simp only [IR.lookup,id,bind,Option.bind_eq_some,pure,Option.some.injEq,Prod.mk.injEq] at look
  obtain ⟨_,find,b,hb,ins,hk,rfl,eq⟩ := look
  subst ins
  have body := push.dispatch.expanded push.operation
  have direct := push.direct
  have internal : v.call.i.tag ≠ .icall → d.cert.m.imported v.call.i.a = false ∧
      (d.cert.out.link.sym v.call.i.a).len ≠ 0 := by
    intro ne; rw [direct ne]; exact ⟨push.localFn,push.size⟩
  obtain ⟨site,_⟩ := lower_call checked.lower checked.layout (Array.mem_of_find?_eq_some find)
    hb hk push.parent push.plan body internal d.base r.valid.bias
  have start := r.position
  simp only [Position,running] at start
  obtain ⟨n,t,u,pos,run,pass,pc,fp,sp,st⟩ := call_entry_run checked.lower checked.layout push.fn
    push.prep push.framed site r.valid.bias push.fits a env s start direct
    (fun ind => r.read running (push.pointer ind)) call
    (fun t h => (safe t h).enter)
  have ok := safe t pass
  have entry := push.evaluate (r.valid.symbol _ push.localFn) eval
  have typed := IR.ir_preservation step
  rw [entry] at typed ⊢
  have frame := pass.frame.trans (congrArg (fun w : W => w-16) (r.stack running))
  have fr : newFrame a t = word next.stack.level.fp := frame.trans push.fp.symm
  refine ⟨n,u,pos,run,_,ok.history,ok.valid,⟨rfl,rfl,?_⟩,typed,?_,?_,fun _ => fp.trans fr,?_⟩
  · change IR.suspend (nextIR q) v.call.i :: q.callers = next.stack.outer.map Suspended.caller
    rw [push.stack,List.map_cons]; exact congrArg (List.cons _) r.live.callers
  · rw [st]
    have plain := pass.nonmem d.cert.m v.callee.fr
    have via : ∀ p b, Via a d c next q v s t p b → (enteredStorage a t d.cert.m v.callee.fr).mem p = b := by
      rintro p b ⟨src,path,val⟩
      exact (pass.byte path).trans (val.value (mem := old) r.data)
    refine ⟨?_,fun p hp => via p _ (ok.objects p hp),fun _ _ => rfl,
      (congrArg view.events (congrArg Storage.trace plain)).trans r.data.trace,
      (congrArg Storage.rd plain).trans (r.data.rd.trans push.perm.1),
      (congrArg Storage.wr plain).trans (r.data.wr.trans push.perm.2.1),
      (congrArg Storage.obs plain).trans (r.data.obs.trans push.perm.2.2),?_,?_⟩
    · intro reg x hx
      obtain ⟨lt,bytes⟩ := ok.slots reg x hx
      exact ⟨lt,slot_bytes fun j hj => via _ _ (bytes j hj)⟩
    · have p : FPRel a q.mode q.flags (enteredStorage a t d.cert.m v.callee.fr).plain := by
        rw [plain]
        exact ⟨r.data.fp.mode_eq,r.data.fp.flags_eq,r.data.fp.reserved⟩
      exact ⟨p.mode_eq,p.flags_eq,p.reserved⟩
    · intro j lo hi
      obtain ⟨src,path,defined⟩ := ok.scratch j lo hi
      rw [pass.byte path]; exact defined
  · have run' : (v.entry d q next.fn next.stack).status = .running := running
    simp only [Position,run']; exact pc
  · intro _
    rw [sp,fr]; exact push.sp.symm

end Dual.Interproc
