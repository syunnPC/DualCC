-- SPDX-License-Identifier: Apache-2.0
import Normalize

namespace Dual.Normalization

def original (m : Module) (q : IR.Config) :=
  (m.funcs.find? (·.id == q.active.fn)).getD default

def count (m : Module) (q : IR.Config) := (original m q).regs.size

def span (i : Ins) := if i.tag == .un && i.sub == "fneg" then 4 else 1

def index (m : Module) (q : IR.Config) :=
  let b := (original m q).blocks[q.active.block]?.getD #[]
  ((b.toList.take q.active.index).map span).foldl (· + ·) 0

theorem index_next {m q f i} (look : IR.lookup m q = some (f,i)) :
    index m (nextIR q) = index m q + span i := by
  simp only [IR.lookup,bind,Option.bind_eq_some,pure,Option.some.injEq,Prod.mk.injEq] at look
  obtain ⟨_,fn,b,hb,_,hi,rfl,rfl⟩ := look
  simp [index,original,nextIR,fn,hb,List.take_succ,hi,List.foldl_append]

theorem index_jump (m : Module) (q : IR.Config) (b : Nat) : index m (gotoIR q b) = 0 := by
  simp [index,gotoIR,IR.gotoBlock]

structure Caller (m : Module) (q t : IR.Activation) : Prop where
  fn : t.fn = q.fn
  block : t.block = q.block
  offset : ∀ s : IR.Config, t.index = index m {s with active := q}
  values : ∀ s : IR.Config, ∀ j < count m {s with active := q}, t.values j = q.values j
  locals : t.locals = q.locals
  generation : t.generation = q.generation
  result : t.result = q.result

inductive Stack (m : Module) : List IR.Activation → List IR.Activation → Prop where
  | nil : Stack m [] []
  | cons {q t qs ts} (head : Caller m q t) (tail : Stack m qs ts) : Stack m (q::qs) (t::ts)

structure Aligned (m : Module) (q t : IR.Config) : Prop where
  fn : t.active.fn = q.active.fn
  block : t.active.block = q.active.block
  offset : t.active.index = index m q
  values : ∀ j < count m q, t.active.values j = q.active.values j
  locals : t.active.locals = q.active.locals
  generation : t.active.generation = q.active.generation
  result : t.active.result = q.active.result
  stack : Stack m q.callers t.callers
  saved : t.saved = q.saved
  memory : t.memory = q.memory
  trace : t.trace = q.trace
  status : t.status = q.status
  fresh : t.fresh = q.fresh
  mode : t.mode = q.mode
  flags : t.flags = q.flags

theorem normalized_width {c : Certificate} {q t : IR.Config} (id : t.active.fn = q.active.fn)
    {r : Nat} (old : r < count c.m q) : IR.width c.program t r = IR.width c.m q r := by
  have eq : c.program.funcs.find? (·.id == t.active.fn) =
      (c.m.funcs.find? (·.id == q.active.fn)).map normalize := by
    rw [id,Certificate.program,normalizedFunctions,Array.find?_map]
    rfl
  rw [IR.width,IR.width,eq]
  unfold count original at old
  cases find : c.m.funcs.find? (·.id == q.active.fn) with
  | none => rw [find] at old; exact False.elim (Nat.not_lt_zero _ old)
  | some f =>
    rw [find] at old
    change ((normalize f).reg r).width*8 = (f.reg r).width*8
    rw [(normalize_fresh f).2.2 r old]

theorem Aligned.commit {c : Certificate} {q t : IR.Config} (h : Aligned c.m q t) :
    Aligned c.m (IR.commit c.m q) (IR.commit c.program t) := by
  refine ⟨h.fn,h.block,h.offset,?_,h.locals,h.generation,h.result,h.stack,h.saved,h.memory,h.trace,h.status,
    h.fresh,h.mode,h.flags⟩
  intro j hj
  change (t.active.values j).map (zext (IR.width c.program t j)) =
    (q.active.values j).map (zext (IR.width c.m q j))
  rw [h.values j hj,normalized_width (c := c) h.fn hj]

theorem Aligned.after {m q t} (h : Aligned m q t) {q' t' : IR.Config}
    (source : agree q q' (count m q)) (target : agree t t' (count m q))
    (block : t'.active.block = q'.active.block) (offset : t'.active.index = index m q') :
    Aligned m q' t' := by
  obtain ⟨v,f,mem,tr,cs,l,st,sv,fresh,mode,flags,gen,res⟩ := source
  obtain ⟨v',f',mem',tr',cs',l',st',sv',fresh',mode',flags',gen',res'⟩ := target
  have n : count m q' = count m q := by simp only [count,original,f]
  refine ⟨f'.trans (h.fn.trans f.symm),block,offset,?_,l'.trans (h.locals.trans l.symm),
    gen'.trans (h.generation.trans gen.symm),res'.trans (h.result.trans res.symm),
    by rw [cs',cs]; exact h.stack,sv'.trans (h.saved.trans sv.symm),mem'.trans (h.memory.trans mem.symm),tr'.trans (h.trace.trans tr.symm),
    st'.trans (h.status.trans st.symm),fresh'.trans (h.fresh.trans fresh.symm),
    mode'.trans (h.mode.trans mode.symm),flags'.trans (h.flags.trans flags.symm)⟩
  intro j hj
  rw [n] at hj
  exact (v' j hj).trans ((h.values j hj).trans (v j hj).symm)

theorem Aligned.update {m q t} (h : Aligned m q t) (r : Nat) (x : W) :
    Aligned m (IR.update q r x) (IR.update t r x) := by
  refine ⟨h.fn,h.block,h.offset,?_,h.locals,h.generation,h.result,h.stack,h.saved,h.memory,h.trace,h.status,
    h.fresh,h.mode,h.flags⟩
  intro j hj
  simp only [IR.update,IR.assign,h.values j hj]

-- For operations preserved by normalization the environment must commute
-- with the changed instruction indices and additional registers. Its hooks
-- can inspect the complete configuration, including the suspended stack.
structure Unchanged (c : Certificate) (w w' : IR.World) (q t : IR.Config) (f : Func) (i : Ins) : Prop where
  ordinary : i.tag ≠ .switch ∧ (i.tag = .un → i.sub ≠ "fneg")
  loc : IR.lookup c.program t = some (normalize f,i)
  dispatch : ∀ u, IR.evaluate c.m w q f i = some u →
    ∃ v, IR.evaluate c.program w' t (normalize f) i = some v ∧ Aligned c.m u v

theorem Aligned.advance {m q t f i} (h : Aligned m q t) (look : IR.lookup m q = some (f,i))
    (short : span i = 1) : Aligned m (nextIR q) (nextIR t) := by
  refine ⟨h.fn,h.block,?_,h.values,h.locals,h.generation,h.result,h.stack,h.saved,h.memory,h.trace,
    h.status,h.fresh,h.mode,h.flags⟩
  rw [index_next look,short]; exact congrArg (·+1) h.offset

theorem Aligned.enter {m q t} (h : Aligned m q t) (next : Aligned m (nextIR q) (nextIR t))
    (i : Ins) (g : Func) (args : List W) (locals : Array W) (mem : Memory) :
    Aligned m (IR.activate q (nextIR q) i g args locals mem)
      (IR.activate t (nextIR t) i (normalize g) args locals mem) := by
  refine ⟨rfl,rfl,?_,fun _ _ => rfl,rfl,h.fresh,rfl,?_,h.saved,rfl,h.trace,h.status,
    congrArg (·+1) h.fresh,h.mode,h.flags⟩
  · simp [index,IR.activate]
  · exact .cons ⟨next.fn,next.block,fun _ => next.offset,fun _ => next.values,next.locals,
      next.generation,rfl⟩ h.stack

theorem Aligned.args {m q t} (h : Aligned m q t) (rs : List Nat)
    (bounds : ∀ r ∈ rs, r < count m q) : rs.mapM t.active.values = rs.mapM q.active.values := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.mapM_cons,List.mapM_cons,h.values r (bounds r (by simp)),ih (fun _ hx => bounds _ (by simp [hx]))]

theorem helper_normalized {f : Func} {i : Ins} {name} (op : i.helper f = some name)
    (a : i.a < f.regs.size) (dst : i.tag = .cast → i.d < f.regs.size) :
    i.helper (normalize f) = some name := by
  rw [← op]
  cases e : i.tag <;> simp only [Ins.helper,e,(normalize_fresh f).2.2 _ a]
  rw [(normalize_fresh f).2.2 _ (dst e)]

theorem helper_unchanged {c : Certificate} {w w' q t f i name}
    (h : Aligned c.m q t) (look : IR.lookup c.m q = some (f,i))
    (loc : IR.lookup c.program t = some (normalize f,i))
    (op : i.helper f = some name) (a : i.a < f.regs.size)
    (dst : i.tag = .cast → i.d < f.regs.size)
    (bounds : ∀ r ∈ (helperArgs i).toList, r < count c.m q)
    (alloc : ∀ g args, w'.allocate t (normalize g) args = w.allocate q g args) :
    Unchanged c w w' q t f i := by
  have ordinary : i.tag ≠ .switch ∧ (i.tag = .un → i.sub ≠ "fneg") := by
    constructor
    · intro sw; rw [Ins.helper,sw] at op; contradiction
    · intro un; rw [Ins.helper,un] at op; contradiction
  have short : span i = 1 := by
    by_cases u : i.tag = .un
    · simp [span,u,ordinary.2 u]
    · have ne : (i.tag == .un) = false := by cases tag : i.tag <;> first | rfl | exact False.elim (u tag)
      simp [span,ne]
  have next := h.advance look short
  have op' := helper_normalized op a dst
  have find : c.program.funcs.find? (fun g => c.program.name g.id == name) =
      (c.m.funcs.find? (fun g => c.m.name g.id == name)).map normalize := by
    rw [Certificate.program,normalizedFunctions,Array.find?_map]; rfl
  refine ⟨ordinary,loc,?_⟩
  intro u eval
  obtain ⟨args,discard⟩ := helper_operands op c.m
  obtain ⟨args',discard'⟩ := helper_operands op' c.program
  simp only [IR.evaluate,op,args,discard,IR.enter,bind,Option.bind_eq_some,pure,
    Option.some.injEq] at eval
  obtain ⟨xs,hx,g,hg,_,⟨⟨ls,mem⟩,al,_,guard,rfl⟩,rfl⟩ := eval
  refine ⟨_,?_,h.enter next {i with discard := i.tag == .copy || i.tag == .fill} g xs ls mem⟩
  simp only [IR.evaluate,op',args',discard',find,hg,Option.map,h.args _ bounds,hx,IR.enter,
    alloc,al,bind,Option.bind,show (normalize g).objects = g.objects by rfl,
    show (normalize g).bindings = g.bindings by rfl,guard]
  rfl

theorem Aligned.resume {m q t qs ts a b} (h : Aligned m q t)
    (frame : Caller m a b) (stack : Stack m qs ts) :
    Aligned m {q with active := a, callers := qs} {t with active := b, callers := ts} :=
  ⟨frame.fn,frame.block,frame.offset q,frame.values q,frame.locals,frame.generation,frame.result,
    stack,h.saved,h.memory,h.trace,h.status,h.fresh,h.mode,h.flags⟩

theorem Aligned.leave {m q t} (h : Aligned m q t) (value : Option W) (bytes : Option Nat)
    (dst : ∀ a as r, q.callers = a::as → a.result = some r → r < count m {q with active := a})
    {u} (ev : IR.leave q value bytes = some u) :
    ∃ v, IR.leave t value bytes = some v ∧ Aligned m u v := by
  have stack := h.stack
  generalize qs : q.callers = cs at stack
  generalize ts : t.callers = ds at stack
  cases stack with
  | nil =>
    simp only [IR.leave,qs,pure,Option.some.injEq] at ev
    subst u
    refine ⟨{t with status := .returned value},by rw [IR.leave,ts]; rfl,?_⟩
    exact ⟨h.fn,h.block,h.offset,h.values,h.locals,h.generation,h.result,by simp only [ts]; exact .nil,h.saved,h.memory,h.trace,
      rfl,h.fresh,h.mode,h.flags⟩
  | @cons a b as bs frame tail =>
    have resumed := h.resume frame tail
    cases dest : a.result with
    | none =>
      simp only [IR.leave,qs,dest,bind,Option.bind,pure,Option.some.injEq] at ev
      subst u
      exact ⟨_,by simp only [IR.leave,ts,frame.result,dest]; rfl,resumed⟩
    | some r =>
      have ptr := frame.values q r (dst _ _ _ qs dest)
      cases value with
      | none => simp [IR.leave,qs,dest] at ev
      | some x =>
        cases bytes with
        | none =>
          simp only [IR.leave,qs,dest,bind,Option.bind,pure,Option.some.injEq] at ev
          subst u
          exact ⟨_,by simp only [IR.leave,ts,frame.result,dest,bind,Option.bind]; rfl,resumed.update r x⟩
        | some n =>
          simp only [IR.leave,qs,dest,bind,Option.bind_eq_some,pure,Option.some.injEq] at ev
          obtain ⟨_,rfl,p,hp,rfl⟩ := ev
          refine ⟨{{t with active := b, callers := bs} with memory := blit t.memory p.toNat x.toNat n},
            by simp only [IR.leave,ts,frame.result,dest,ptr,hp,bind,Option.bind]; rfl,?_⟩
          exact ⟨resumed.fn,resumed.block,resumed.offset,resumed.values,resumed.locals,resumed.generation,
            resumed.result,resumed.stack,resumed.saved,by simp only [h.memory],resumed.trace,
            resumed.status,resumed.fresh,resumed.mode,resumed.flags⟩

theorem return_unchanged {c : Certificate} {w w' q t f i}
    (h : Aligned c.m q t) (loc : IR.lookup c.program t = some (normalize f,i))
    (op : i.tag = .ret) (src : i.discard = false → i.a < count c.m q)
    (dst : ∀ a as r, q.callers = a::as → a.result = some r → r < count c.m {q with active := a}) :
    Unchanged c w w' q t f i := by
  refine ⟨⟨by rw [op]; nofun,by rw [op]; nofun⟩,loc,?_⟩
  intro u eval
  have size : IR.resultBytes c.program (normalize f) = IR.resultBytes c.m f := rfl
  cases discard : i.discard with
  | true =>
    simp only [IR.evaluate,Ins.helper,Ins.operands,op,discard,if_true,List.mapM_nil,bind,Option.bind,
      size] at eval ⊢
    exact h.leave _ _ dst eval
  | false =>
    have eq := h.values i.a (src discard)
    simp only [IR.evaluate,Ins.helper,Ins.operands,op,discard,Bool.false_eq_true,if_false,size,
      List.mapM_cons,List.mapM_nil,eq] at eval ⊢
    cases val : q.active.values i.a with
    | none => simp [val] at eval
    | some x =>
      rw [val] at eval
      exact h.leave (some x) _ dst eval

theorem compatible_normalized (c : Certificate) (n : Nat) :
    compatible c.program n = compatible c.m n := by
  induction n with
  | zero => funext a b; rw [compatible,compatible]
  | succ n ih =>
    funext a b
    cases a <;> cases b <;> simp only [compatible,ih] <;> rfl

theorem call_unchanged {c : Certificate} {w w' : IR.World} {q t f i g addr}
    (h : Aligned c.m q t) (look : IR.lookup c.m q = some (f,i))
    (loc : IR.lookup c.program t = some (normalize f,i))
    (op : i.tag = .call ∨ i.tag = .icall)
    (bounds : ∀ r ∈ (i.operands c.m).1, r < count c.m q)
    (args : ∀ r ∈ i.args.toList, r < count c.m q)
    (indirect : i.tag = .icall → i.a < count c.m q)
    (symbol : w'.symbol = w.symbol)
    (target : (if i.tag == .icall then q.active.values i.a else some (w.symbol i.a)) = some addr)
    (resolve : c.m.funcs.find? (fun u => w.symbol u.id == addr) = some g)
    (alloc : ∀ xs, w'.allocate t (normalize g) xs = w.allocate q g xs) :
    Unchanged c w w' q t f i := by
  have next := h.advance look (by rcases op with e|e <;> rw [span,e] <;> rfl)
  have find : c.program.funcs.find? (fun u => w'.symbol u.id == addr) = some (normalize g) := by
    rw [symbol,Certificate.program,normalizedFunctions,Array.find?_map]
    exact congrArg (Option.map normalize) resolve
  have target' : (if i.tag == .icall then t.active.values i.a else some (w'.symbol i.a)) = some addr := by
    rcases op with e|e
    · rw [symbol,e]; rw [e] at target; exact target
    · rw [e,h.values i.a (indirect e)]
      rw [e] at target; exact target
  have sig : matchesSig c.program (c.program.sigs[(normalize g).sig]?.getD default)
      (c.program.sigs[i.sig]?.getD default) = matchesSig c.m (c.m.sigs[g.sig]?.getD default)
        (c.m.sigs[i.sig]?.getD default) := by
    rw [matchesSig,matchesSig,compatible_normalized]; rfl
  have operands : i.operands c.program = i.operands c.m := by
    rcases op with e|e <;> rw [Ins.operands,Ins.operands,e] <;> rfl
  refine ⟨by rcases op with e|e <;> rw [e] <;> exact ⟨by nofun,by nofun⟩,loc,?_⟩
  intro u eval
  obtain ⟨no,no'⟩ : i.helper f = none ∧ i.helper (normalize f) = none := by
    rcases op with e|e <;> rw [Ins.helper,Ins.helper,e] <;> exact ⟨rfl,rfl⟩
  rw [IR.evaluate,no] at eval
  rw [IR.evaluate,no',operands]
  rcases op with e|e <;>
    simp only [e,show (Tag.call == Tag.icall) = false by rfl,
      show (Tag.icall == Tag.icall) = true by rfl,Bool.false_eq_true,if_false,if_true] at target target' eval ⊢
  all_goals
    simp only [bind,Option.bind_eq_some,pure,Option.some.injEq] at eval
    obtain ⟨vs,hv,_,_,xs,hx,rest⟩ := eval
    try rw [Option.some.injEq] at target target'
    simp only [target,bind,Option.bind_eq_some,pure,Option.some.injEq] at rest
    obtain ⟨_,rfl,rest⟩ := rest
    simp only [resolve,IR.enter,bind,Option.bind_eq_some,pure,Option.some.injEq] at rest
    obtain ⟨_,hg,_,⟨⟨ls,mem⟩,al,_,guard,rfl⟩,rfl⟩ := rest
    refine ⟨_,?_,h.enter next i g xs ls mem⟩
    simp only [h.args _ bounds,hv,h.args _ args,hx,target',find,sig,hg,IR.enter,alloc,al,
      show (normalize g).objects = g.objects by rfl,show (normalize g).bindings = g.bindings by rfl,
      guard,bind,Option.bind,pure]
    rfl

inductive Expansion (c : Certificate) (w w' : IR.World) (q t : IR.Config) (f : Func) (i : Ins) : Prop where
  | simple (ok : Unchanged c w w' q t f i) : Expansion c w w' q t f i
  | switch {r next}
      (tag : i.tag = .switch) (old : i.a < count c.m q)
      (width : (f.reg i.a).width*8 ≤ 64)
      (distinct : (i.cases.map Prod.fst).Nodup)
      (fit : ∀ p ∈ i.cases, p.1 < 2^((f.reg i.a).width*8))
      (shape : SwitchAt c.program t.active.fn (count c.m q) f.blocks.size i.a i.b
        ((f.reg i.a).width*8) t.active.block t.active.index r next
        (i.cases.mergeSort fun a b => a.1 ≤ b.1)) : Expansion c w w' q t f i
  | fneg {r} (tag : i.tag = .un) (op : i.sub = "fneg") (old : i.a < count c.m q)
      (fp : (f.reg i.a).width*8 = 32 ∨ (f.reg i.a).width*8 = 64)
      (dst : (f.reg i.d).width = (f.reg i.a).width)
      (shape : FnegAt c.program t i.a i.d r ((f.reg i.a).width*8) (count c.m q)) :
      Expansion c w w' q t f i

theorem normalize_step {c w w' q t f i u}
    (h : Aligned c.m q t) (running : q.status = .running)
    (typed : IR.Typed c.m q) (typed' : IR.Typed c.program t)
    (look : IR.lookup c.m q = some (f,i)) (eval : IR.evaluate c.m w q f i = some u)
    (ok : Expansion c w w' q t f i) :
    ∃ n v, 0 < n ∧ Steps c.program w' n t v ∧ Aligned c.m (IR.commit c.m u) v := by
  have run := h.status.trans running
  cases ok with
  | simple same =>
    obtain ⟨v,ev,al⟩ := same.dispatch _ eval
    have step : IR.Step c.program w' t (IR.commit c.program v) := by
      apply IR.Step.perform
      simp only [IR.pending,run,same.loc,bind,Option.bind]; exact ev
    exact ⟨1,_,by decide,.next step (.zero _),al.commit⟩
  | switch tag old width distinct fit shape =>
    have no : i.helper f = none := by rw [Ins.helper,tag]
    simp only [IR.evaluate,no,tag,bind,Option.bind_eq_some,pure,Option.some.injEq] at eval
    obtain ⟨_,_,_,_,x,arg,rfl⟩ := eval
    obtain ⟨n,v,pos,steps,b,idx,keep⟩ := switch_sim w' run typed' ((h.values i.a old).trans arg)
      old i.cases width distinct fit shape
    let dest := IR.chooseCase i.cases x.toNat i.b
    change ∃ n v, 0 < n ∧ Steps _ _ n t v ∧ Aligned _ (IR.commit c.m (gotoIR q dest)) v
    rw [jump_commit typed]
    exact ⟨n,v,pos,steps,h.after ⟨fun _ _ => rfl,(agree_refl q (count c.m q)).2⟩ keep b
      (idx.trans (index_jump _ _ _).symm)⟩
  | fneg tag op old width dst shape =>
    have no : i.helper f = none := by rw [Ins.helper,tag]
    simp only [IR.evaluate,no,tag,op,bind,Option.bind_eq_some,pure,Option.some.injEq] at eval
    obtain ⟨_,_,_,_,x,arg,rfl⟩ := eval
    have fn : c.m.funcs.find? (·.id == q.active.fn) = some f := by
      simp only [IR.lookup,bind,Option.bind_eq_some,pure,Option.some.injEq,Prod.mk.injEq] at look
      obtain ⟨_,find,_,_,_,_,rfl,_⟩ := look
      exact find
    have bound := typed _ _ arg
    rw [IR.width,fn,Option.getD_some] at bound
    obtain ⟨v,steps,b,idx,keep⟩ := fneg_sim w' run typed' ((h.values i.a old).trans arg)
      bound width shape
    let y := x ^^^ (1 <<< ((f.reg i.a).width*8-1))
    have small : y.toNat < 2^(IR.width c.m q i.d) := by
      rw [IR.width,fn,Option.getD_some,dst]
      unfold y; rw [BitVec.toNat_xor]
      apply Nat.xor_lt_two_pow bound
      rcases width with e|e <;> rw [e] <;> decide
    change ∃ n v, 0 < n ∧ Steps _ _ n t v ∧ Aligned _ (write c.m q i.d y) v
    have src : agree (IR.update q i.d y) (write c.m q i.d y) (count c.m q) := by
      refine ⟨?_,(agree_refl q (count c.m q)).2⟩
      intro j _
      change _ = if j == i.d then some y else q.active.values j
      split
      · rename_i eq; rw [beq_iff_eq.mp eq,written,zext_same small]
      · rename_i ne; exact other typed _ _ (by simpa using ne)
    refine ⟨4,v,by decide,steps,(h.update i.d y).after src keep (b.trans h.block) ?_⟩
    change v.active.index = index c.m (nextIR q)
    rw [idx,h.offset,index_next look,span,tag,op]; rfl

end Dual.Normalization

namespace Dual

theorem Steps.append {m w i j q t u} (p : Steps m w i q t) (r : Steps m w j t u) :
    Steps m w (i+j) q u := by
  induction p with
  | zero => simpa using r
  | next step _ ih => rw [Nat.succ_add]; exact .next step (ih r)

theorem Steps.typed {m w n q t} (p : Steps m w n q t) (h : IR.Typed m q) : IR.Typed m t := by
  induction p with
  | zero => exact h
  | next step _ ih => exact ih (IR.ir_preservation step)

namespace Normalization

def Supports (c : Certificate) (w w' : IR.World) (q : IR.Config) (n : Nat) :=
  ∀ j < n, ∀ u, Steps c.m w j q u → ∀ t, Aligned c.m u t → IR.Typed c.program t →
    ∀ f i, IR.lookup c.m u = some (f,i) → Expansion c w w' u t f i

theorem Supports.tail {c w w' q n u} (h : Supports c w w' q (n+1)) (step : IR.Step c.m w q u) :
    Supports c w w' u n := by
  intro j hj z p
  exact h (j+1) (by omega) z (.next step p)

end Normalization

open Normalization in
theorem normalize_sim {c w w' q t n u}
    (support : Supports c w w' q n) (start : Aligned c.m q t)
    (source : IR.Typed c.m q) (target : IR.Typed c.program t)
    (steps : Steps c.m w n q u) :
    ∃ j v, n ≤ j ∧ Steps c.program w' j t v ∧ Aligned c.m u v ∧
      v.status = u.status ∧ v.trace = u.trace ∧ v.memory = u.memory := by
  induction steps generalizing t with
  | zero => exact ⟨0,t,Nat.le_refl _,.zero _,start,start.status,start.trace,start.memory⟩
  | @next n q z u step _ ih =>
    cases step with
    | @perform raw h =>
      have step := IR.Step.perform h
      simp only [IR.pending,bind,Option.bind_eq_some] at h
      obtain ⟨_,guard,⟨f,i⟩,look,eval⟩ := h
      have running : q.status = .running := by
        have yes := guard_true guard
        cases eq : q.status <;> rw [eq] at yes <;> first | rfl | contradiction
      obtain ⟨k,mid,pos,p,h⟩ := normalize_step start running source target look eval
        (support 0 (by omega) q (.zero _) t start target f i look)
      obtain ⟨j,v,lt,r,rel⟩ := ih (support.tail step) h (IR.ir_preservation step) (p.typed target)
      exact ⟨k+j,v,by omega,p.append r,rel⟩

end Dual
