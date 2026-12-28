-- SPDX-License-Identifier: Apache-2.0
import RuntimeMemIR
import FloatOps
import NormalizeSim
import Push

namespace Dual

inductive Helper where
  | move | fill
  | fp (op : Runtime.FP)
  deriving DecidableEq

def Helper.lookup : String → Option Helper
  | "D.memmove" => some .move
  | "D.memset" => some .fill
  | "D.fp.add.f32" => some (.fp (.add .f32))
  | "D.fp.sub.f32" => some (.fp (.sub .f32))
  | "D.fp.mul.f32" => some (.fp (.mul .f32))
  | "D.fp.div.f32" => some (.fp (.div .f32))
  | "D.cmp.eq.f32" => some (.fp (.cmp .f32 .eq))
  | "D.cmp.ne.f32" => some (.fp (.cmp .f32 .ne))
  | "D.cmp.lt.f32" => some (.fp (.cmp .f32 .lt))
  | "D.cmp.le.f32" => some (.fp (.cmp .f32 .le))
  | "D.cmp.gt.f32" => some (.fp (.cmp .f32 .gt))
  | "D.cmp.ge.f32" => some (.fp (.cmp .f32 .ge))
  | "D.cmp.unordered.f32" => some (.fp (.cmp .f32 .unordered))
  | "D.fp.fwidth.f32.f64" => some (.fp (.width .f32 .f64))
  | "D.fp.sitof.i32.f32" => some (.fp (.fromInt .f32 .i32 true))
  | "D.fp.ftosi.f32.i32" => some (.fp (.toInt .f32 .i32 true))
  | "D.fp.uitof.i32.f32" => some (.fp (.fromInt .f32 .i32 false))
  | "D.fp.ftoui.f32.i32" => some (.fp (.toInt .f32 .i32 false))
  | "D.fp.sitof.i64.f32" => some (.fp (.fromInt .f32 .i64 true))
  | "D.fp.ftosi.f32.i64" => some (.fp (.toInt .f32 .i64 true))
  | "D.fp.uitof.i64.f32" => some (.fp (.fromInt .f32 .i64 false))
  | "D.fp.ftoui.f32.i64" => some (.fp (.toInt .f32 .i64 false))
  | "D.fp.add.f64" => some (.fp (.add .f64))
  | "D.fp.sub.f64" => some (.fp (.sub .f64))
  | "D.fp.mul.f64" => some (.fp (.mul .f64))
  | "D.fp.div.f64" => some (.fp (.div .f64))
  | "D.cmp.eq.f64" => some (.fp (.cmp .f64 .eq))
  | "D.cmp.ne.f64" => some (.fp (.cmp .f64 .ne))
  | "D.cmp.lt.f64" => some (.fp (.cmp .f64 .lt))
  | "D.cmp.le.f64" => some (.fp (.cmp .f64 .le))
  | "D.cmp.gt.f64" => some (.fp (.cmp .f64 .gt))
  | "D.cmp.ge.f64" => some (.fp (.cmp .f64 .ge))
  | "D.cmp.unordered.f64" => some (.fp (.cmp .f64 .unordered))
  | "D.fp.fwidth.f64.f32" => some (.fp (.width .f64 .f32))
  | "D.fp.sitof.i32.f64" => some (.fp (.fromInt .f64 .i32 true))
  | "D.fp.ftosi.f64.i32" => some (.fp (.toInt .f64 .i32 true))
  | "D.fp.uitof.i32.f64" => some (.fp (.fromInt .f64 .i32 false))
  | "D.fp.ftoui.f64.i32" => some (.fp (.toInt .f64 .i32 false))
  | "D.fp.sitof.i64.f64" => some (.fp (.fromInt .f64 .i64 true))
  | "D.fp.ftosi.f64.i64" => some (.fp (.toInt .f64 .i64 true))
  | "D.fp.uitof.i64.f64" => some (.fp (.fromInt .f64 .i64 false))
  | "D.fp.ftoui.f64.i64" => some (.fp (.toInt .f64 .i64 false))
  | _ => none

def Helper.response (q : IR.Config) (r : IEEE.Result) : IR.Response :=
  ⟨some (word r.bits),q.memory,[],q.flags ||| word r.flags⟩

def Helper.bytes (q : IR.Config) (mem : Memory) : IR.Response := ⟨none,mem,[],q.flags⟩

def Helper.fpResponse (model : Bool) (op : Runtime.FP) (q : IR.Config) (x y : W) :=
  let mode := IEEE.modeOf q.mode.toNat
  let a := x.toNat % 2^op.inputBits
  let b := y.toNat % 2^op.inputBits
  response q (if model then op.run mode a b else op.math mode a b)

def Helper.eval (model : Bool) (q : IR.Config) : Helper → List W → Option IR.Response
  | .move,[d,s,n] => some (bytes q (if model then Runtime.memmove q.memory d.toNat s.toNat n.toNat
      else blit q.memory d.toNat s.toNat n.toNat))
  | .fill,[d,v,n] => some (bytes q (if model then Runtime.memset q.memory d.toNat v.toNat.toUInt8 n.toNat
      else Runtime.fill q.memory d.toNat v.toNat.toUInt8 n.toNat))
  | .fp op,[x] => if op.binary then none else some (fpResponse model op q x 0)
  | .fp op,[x,y] => if op.binary then some (fpResponse model op q x y) else none
  | _,_ => none

theorem Helper.fp_response (op : Runtime.FP) (q : IR.Config) (x y : W) :
    fpResponse true op q x y = fpResponse false op q x y := by
  simp only [fpResponse,if_true,Bool.false_eq_true,if_false,
    Runtime.FP.run_correct _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem Helper.eval_correct (q : IR.Config) (h : Helper) (args : List W) :
    eval true q h args = eval false q h args := by
  cases h <;> rcases args with _|⟨x,_|⟨y,_|⟨z,_|⟨a,l⟩⟩⟩⟩ <;>
    simp only [eval,if_true,Bool.false_eq_true,if_false,fp_response,
      Runtime.memmove_blit,Runtime.memset_fill]

theorem Helper.sticky (q : IR.Config) (r : IEEE.Result) (i : Nat) :
    (response q r).flags.getLsbD i =
      (q.flags.getLsbD i || (decide (i < 64) && r.flags.testBit i)) ∧
    (response q r).memory = q.memory ∧ (response q r).events = [] := by
  simp only [response,word,BitVec.getLsbD_or,BitVec.getLsbD_ofNat,and_self]

def Helper.hook (model : Bool) (q : IR.Config) (f : Func) (i : Ins) : Option IR.Response := do
  let name ← i.helper f
  let helper ← lookup name
  let args ← (helperArgs i).toList.mapM q.active.values
  eval model q helper args

structure HelperSemantics where
  effect : IR.Config → Func → Ins → Option IR.Response
  correct : ∀ q f i, effect q f i = Helper.hook false q f i

def IEEEHelperWorld : HelperSemantics where
  effect := Helper.hook true
  correct := by
    intro q f i
    simp only [Helper.hook,Helper.eval_correct]

theorem Helper.normalized {m q t f i name}
    (h : Normalization.Aligned m q t) (op : i.helper f = some name) (a : i.a < f.regs.size)
    (dst : i.tag = .cast → i.d < f.regs.size)
    (bounds : ∀ r ∈ (helperArgs i).toList, r < Normalization.count m q) :
    IEEEHelperWorld.effect t (normalize f) i = Helper.hook false q f i := by
  rw [IEEEHelperWorld.correct]
  have args := h.args (helperArgs i).toList bounds
  have result (helper : Helper) (xs : List W) : eval false t helper xs = eval false q helper xs := by
    cases helper <;> rcases xs with _|⟨x,_|⟨y,_|⟨z,_|⟨b,l⟩⟩⟩⟩ <;>
      simp only [eval,fpResponse,bytes,response,h.mode,h.flags,h.memory,Bool.false_eq_true,if_false]
  simp only [hook,Normalization.helper_normalized op a dst,op,args,result]

theorem Helper.enter {m : Module} {w : IR.World} {q : IR.Config} {f g : Func} {i : Ins}
    {name args ls mem} (running : q.status = .running) (loc : IR.lookup m q = some (f,i))
    (op : i.helper f = some name)
    (find : m.funcs.find? (fun g => m.name g.id == name) = some g)
    (values : (helperArgs i).toList.mapM q.active.values = some args)
    (alloc : w.allocate q g args = some (ls,mem))
    (size : ls.size = g.objects.size) (arity : g.bindings.size ≤ args.length) :
    IR.Step m w q (IR.commit m (IR.activate q (nextIR q)
      {i with discard := i.tag == .copy || i.tag == .fill} g args ls mem)) := by
  apply IR.Step.perform
  obtain ⟨arg,dst⟩ := helper_operands op m
  simp only [IR.pending,running,loc,IR.evaluate,op,arg,dst,values,find,IR.enter,alloc,
    bind,Option.bind,size,beq_self_eq_true,arity,decide_true]
  rfl

-- The compiled body must reach its return instruction with the modeled
-- public effects. Its private registers, blocks and step count are unrestricted.
structure Helper.BodyReturn (m : Module) (w : IR.World) (entry : IR.Config)
    (r : IR.Response) (last : IR.Config) (public : Nat → Prop) : Prop where
  path : ∃ n, Steps m w n entry last
  running : last.status = .running
  ret : ∃ f i, IR.lookup m last = some (f,i) ∧ i.tag = .ret ∧ IR.resultBytes m f = none ∧
    (if i.discard then none else last.active.values i.a) = r.value ∧
    (i.discard = false → (last.active.values i.a).isSome)
  callers : last.callers = entry.callers
  memory : ∀ p, public p → last.memory p = r.memory p
  flags : last.flags = r.flags
  mode : last.mode = entry.mode
  silent : last.trace = entry.trace

theorem Helper.BodyReturn.leave {m w entry r last public} (body : BodyReturn m w entry r last public)
    {out} (leave : IR.leave last r.value none = some out) :
    IR.Step m w last (IR.commit m out) := by
  obtain ⟨f,i,look,tag,scalar,val,defined⟩ := body.ret
  apply IR.Step.perform
  simp only [IR.pending,body.running,look,bind,Option.bind]
  change IR.evaluate m w last f i = some out
  cases e : i.discard with
  | true =>
    simp only [e,if_true] at val
    simp only [IR.evaluate,Ins.helper,Ins.operands,tag,e,if_true,List.mapM_nil,bind,
      Option.bind,scalar,← val]
    rw [← val] at leave
    exact leave
  | false =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (defined e)
    simp only [e,Bool.false_eq_true,if_false,hx] at val
    simp only [IR.evaluate,Ins.helper,Ins.operands,tag,e,Bool.false_eq_true,if_false,
      List.mapM_cons,List.mapM_nil,hx,bind,Option.bind,scalar]
    rw [← val] at leave
    exact leave

theorem Helper.expanded_enter {d : ModuleModel} {q : IR.Config} {f g : Func} {i c : Ins}
    {name args ls mem} (dispatch : Interproc.Dispatch d f i c)
    (op : i.helper f = some name)
    (find : d.cert.program.funcs.find? (fun g => d.cert.program.name g.id == name) = some g)
    (values : (helperArgs i).toList.mapM q.active.values = some args)
    (alloc : d.world.allocate q g args = some (ls,mem))
    (size : ls.size = g.objects.size) (arity : g.bindings.size ≤ args.length) :
    IR.evaluate d.cert.program d.world q f c =
      some (IR.activate q (nextIR q)
        {i with discard := i.tag == .copy || i.tag == .fill} g args ls mem) := by
  rw [← dispatch.evaluate]
  obtain ⟨arg,dst⟩ := helper_operands op d.cert.program
  simp only [IR.evaluate,op,arg,dst,values,find,IR.enter,alloc,bind,Option.bind,size,
    beq_self_eq_true,arity,decide_true]
  rfl

theorem Helper.copy_effect {q : IR.Config} {i : Ins} (f : Func) (tag : i.tag = .copy)
    {d s n : W} (dst : q.active.values i.d = some d) (src : q.active.values i.a = some s)
    (size : q.active.values i.b = some n) :
    IEEEHelperWorld.effect q f i =
      some (bytes q (blit q.memory d.toNat s.toNat n.toNat)) := by
  rw [IEEEHelperWorld.correct]
  have args : (helperArgs i).toList = [i.d,i.a,i.b] := by rw [helperArgs,tag]; rfl
  simp only [hook,Ins.helper,tag,args,List.mapM_cons,List.mapM_nil,dst,src,size,bind,Option.bind]
  rfl

theorem Helper.fill_effect {q : IR.Config} {i : Ins} (f : Func) (tag : i.tag = .fill)
    {d v n : W} (dst : q.active.values i.d = some d) (val : q.active.values i.a = some v)
    (size : q.active.values i.b = some n) :
    IEEEHelperWorld.effect q f i =
      some (bytes q (Runtime.fill q.memory d.toNat v.toNat.toUInt8 n.toNat)) := by
  rw [IEEEHelperWorld.correct]
  have args : (helperArgs i).toList = [i.d,i.a,i.b] := by rw [helperArgs,tag]; rfl
  simp only [hook,Ins.helper,tag,args,List.mapM_cons,List.mapM_nil,dst,val,size,bind,Option.bind]
  rfl

def Helper.formatTy : IEEE.Format → Ty | .f32 => .f32 | .f64 => .f64
def Helper.intTy : IEEE.Width → Ty | .i32 => .i32 | .i64 => .i64

def Helper.predicateName : IEEE.Pred → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le"
  | .gt => "gt" | .ge => "ge" | .unordered => "unordered"

def Helper.signature : Runtime.FP → Tag × String × Ty × Ty
  | .add t => (.fbin,"add",formatTy t,formatTy t)
  | .sub t => (.fbin,"sub",formatTy t,formatTy t)
  | .mul t => (.fbin,"mul",formatTy t,formatTy t)
  | .div t => (.fbin,"div",formatTy t,formatTy t)
  | .cmp t p => (.fcmp,predicateName p,formatTy t,.i32)
  | .width t dst => (.cast,"fwidth",formatTy t,formatTy dst)
  | .fromInt t w sg => (.cast,if sg then "sitof" else "uitof",intTy w,formatTy t)
  | .toInt t w sg => (.cast,if sg then "ftosi" else "ftoui",formatTy t,intTy w)

def Helper.exported : Runtime.FP → Prop
  | .width t dst => t ≠ dst
  | .add _ | .sub _ | .mul _ | .div _ | .cmp .. | .fromInt .. | .toInt .. => True

def Helper.symbol (op : Runtime.FP) :=
  let (tag,sub,src,dst) := signature op
  if tag == Tag.cast then "D.fp." ++ sub ++ "." ++ src.code ++ "." ++ dst.code
  else "D." ++ (if tag == Tag.fbin then "fp." else "cmp.") ++ sub ++ "." ++ src.code

theorem Helper.lookup_symbol (op : Runtime.FP) (ok : exported op) :
    lookup (symbol op) = some (.fp op) := by
  cases op with
  | add t | sub t | mul t | div t => cases t <;> rfl
  | cmp t p => cases t <;> cases p <;> rfl
  | width t dst => cases t <;> cases dst <;> first | rfl | exact (ok rfl).elim
  | fromInt t w sg | toInt t w sg => cases t <;> cases w <;> cases sg <;> rfl

theorem Helper.site_symbol (f : Func) (i : Ins) (op : Runtime.FP)
    (site : (i.tag,i.sub,f.reg i.a,f.reg i.d) = signature op) :
    i.helper f = some (symbol op) ∧
    (helperArgs i).toList = (if op.binary then [i.a,i.b] else [i.a]) := by
  cases op <;>
    simp only [signature,Prod.mk.injEq] at site <;>
    obtain ⟨tag,sub,src,dst⟩ := site <;>
    simp only [Ins.helper,helperArgs,tag,sub,src,dst] <;>
    first | exact ⟨rfl,rfl⟩ |
      (rename_i t v; cases t <;> cases v <;> exact ⟨rfl,rfl⟩) |
      (rename_i t w sg; cases t <;> cases w <;> cases sg <;> exact ⟨rfl,rfl⟩)

theorem Helper.fp_effect (q : IR.Config) (f : Func) (i : Ins) (op : Runtime.FP)
    (ok : exported op) (site : (i.tag,i.sub,f.reg i.a,f.reg i.d) = signature op)
    {x y : W} (a : q.active.values i.a = some x)
    (b : op.binary = true → q.active.values i.b = some y) :
    IEEEHelperWorld.effect q f i =
      some (fpResponse false op q x (if op.binary then y else 0)) := by
  obtain ⟨sym,args⟩ := site_symbol f i op site
  rw [IEEEHelperWorld.correct,hook,sym,args]
  cases bin : op.binary with
  | false =>
    simp only [Bool.false_eq_true,if_false,List.mapM_cons,List.mapM_nil,a,
      bind,Option.bind,lookup_symbol op ok,eval,bin]
  | true =>
    simp only [if_true,List.mapM_cons,List.mapM_nil,a,b bin,bind,Option.bind,lookup_symbol op ok,
      eval,bin]

def Helper.continuation (q : IR.Config) (i : Ins) :=
  IR.suspend (nextIR q) {i with discard := i.tag == .copy || i.tag == .fill}

def Helper.resume (q last : IR.Config) (i : Ins) (r : IR.Response) :=
  let caller := continuation q i
  let t := {last with active := caller,callers := q.callers}
  match caller.result with
  | none => t
  | some d => IR.update t d (r.value.getD 0)

theorem Helper.call_execution {m : Module} {w : IR.World} {q last : IR.Config}
    {f g : Func} {i : Ins} {r : IR.Response} {public name args ls mem}
    (running : q.status = .running) (loc : IR.lookup m q = some (f,i))
    (op : i.helper f = some name)
    (find : m.funcs.find? (fun g => m.name g.id == name) = some g)
    (values : (helperArgs i).toList.mapM q.active.values = some args)
    (alloc : w.allocate q g args = some (ls,mem))
    (size : ls.size = g.objects.size) (arity : g.bindings.size ≤ args.length)
    (effect : IEEEHelperWorld.effect q f i = some r)
    (scalar : (continuation q i).result.isSome → r.value.isSome)
    (body : BodyReturn m w (IR.commit m (IR.activate q (nextIR q)
      {i with discard := i.tag == .copy || i.tag == .fill} g args ls mem)) r last public) :
    let out := IR.commit m (resume q last i r)
    Helper.hook false q f i = some r ∧ (∃ n, 2 ≤ n ∧ Steps m w n q out) ∧
      (∀ p, public p → out.memory p = r.memory p) ∧ out.flags = r.flags ∧
      out.trace = q.trace ∧ out.mode = q.mode ∧ out.callers = q.callers := by
  rw [IEEEHelperWorld.correct] at effect
  have start := enter running loc op find values alloc size arity
  have cs : last.callers = continuation q i :: q.callers := body.callers
  have leave : IR.leave last r.value none = some (resume q last i r) := by
    simp only [IR.leave,cs,resume]
    cases e : (continuation q i).result with
    | none => rfl
    | some d =>
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (scalar (by simp [e]))
      rw [hx]; rfl
  obtain ⟨n,path⟩ := body.path
  refine ⟨effect,⟨n+1+1,by omega,.next start (path.append (.next (body.leave leave) (.zero _)))⟩,?_⟩
  simp only [resume]
  cases (continuation q i).result <;> exact ⟨body.memory,body.flags,body.silent,body.mode,rfl⟩

end Dual
