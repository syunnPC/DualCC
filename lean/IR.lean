-- SPDX-License-Identifier: Apache-2.0
import Cursor

namespace Dual.IR

abbrev Registers := Nat → Option W

structure Activation where
  fn : Nat
  block : Nat := 0
  index : Nat := 0
  generation : Nat
  values : Registers
  locals : Array W
  result : Option Nat := none

structure Snapshot where
  resume : W
  generation : Nat
  block : Nat
  result : Nat

inductive Status where
  | running | returned (v : Option W) | halted (code : W)
  deriving BEq

structure Config where
  active : Activation
  callers : List Activation
  memory : Memory
  mode : W
  flags : W
  saved : W → Option Snapshot
  fresh : Nat
  trace : List Event
  status : Status := .running

structure Response where
  value : Option W
  memory : Memory
  events : List Event
  flags : W

-- The environment supplies allocation identities, live object ranges and effect
-- responses. Register assignment and the program counter remain internal to DCC1.
structure World where
  symbol : Nat → W
  label : Nat → Nat → W
  accessible : Config → W → Nat → Bool → Bool
  allocate : Config → Func → List W → Option (Array W × Memory)
  external : Config → Ins → List W → Option Response
  liveJump : Config → W → Nat → Bool
  resume : Config → W
  sp : Config → W
  fp : Config → W
  vaArm : Bool
  vaImage : Config → Memory

def lookup (m : Module) (s : Config) : Option (Func × Ins) := do
  let f ← m.funcs.find? (·.id == s.active.fn)
  let b ← f.blocks[s.active.block]?
  let i ← b[s.active.index]?
  return (f,i)

def assign (a : Activation) (r : Nat) (x : W) :=
  {a with values := fun j => if j == r then some x else a.values j}

def gotoBlock (a : Activation) (b : Nat) := {a with block := b,index := 0}

def intOp (op : String) (bits : Nat) (x y : W) : Option W := do
  let a := sext bits x
  let b := sext bits y
  match op with
  | "add" => return x+y
  | "sub" => return x-y
  | "mul" => return x*y
  | "and" => return x &&& y
  | "or" => return x ||| y
  | "xor" => return x ^^^ y
  | "shl" => guard (y.toNat < bits); return x <<< y.toNat
  | "lshr" => guard (y.toNat < bits); return x >>> y.toNat
  | "ashr" => guard (y.toNat < bits); return a.sshiftRight y.toNat
  | "udiv" => guard (y != 0); return x/y
  | "urem" => guard (y != 0); return x%y
  | "sdiv" | "srem" =>
    guard (b != 0 && !(a.toInt == -(2^(bits-1) : Int) && b == -1))
    return if op == "sdiv" then a.sdiv b else a.srem b
  | _ => none

def compare (op : String) (bits : Nat) (x y : W) : Option W := do
  let a := (sext bits x).toInt
  let b := (sext bits y).toInt
  let cond ← match op with
    | "eq" => some (x == y) | "ne" => some (x != y)
    | "slt" => some (decide (a < b)) | "sle" => some (decide (a ≤ b))
    | "sgt" => some (decide (a > b)) | "sge" => some (decide (a ≥ b))
    | "ult" => some (decide (x < y)) | "ule" => some (decide (x ≤ y))
    | "ugt" => some (decide (x > y)) | "uge" => some (decide (x ≥ y))
    | _ => none
  return if cond then 1 else 0

def update (s : Config) (r : Nat) (x : W) := {s with active := assign s.active r x}

def effect (world : World) (s next : Config) (i : Ins) (args : List W) (dst : Option Nat) : Option Config := do
  let response ← world.external s i args
  let t := {next with memory := response.memory,flags := response.flags,trace := s.trace ++ response.events}
  if let some r := dst then return update t r (← response.value)
  return t

def bindArgs (bindings : List (Bool × Nat)) (args : List W) : Registers :=
  (bindings.zip args).foldl (fun v ((obj,r),x) =>
    if obj then v else fun j => if j == r then some x else v j) (fun _ => none)

def suspend (next : Config) (i : Ins) :=
  {next.active with result := if i.discard then none else some i.d}

def activate (s next : Config) (i : Ins) (callee : Func) (args : List W)
    (locals : Array W) (memory : Memory) :=
  let a : Activation := {fn := callee.id,generation := s.fresh,values := bindArgs callee.bindings.toList args,locals}
  {s with active := a,callers := suspend next i :: s.callers,memory,fresh := s.fresh+1}

def enter (world : World) (s next : Config) (i : Ins) (callee : Func) (args : List W) : Option Config := do
  let (locals,memory) ← world.allocate s callee args
  guard (locals.size == callee.objects.size && args.length ≥ callee.bindings.size)
  return activate s next i callee args locals memory

def resultBytes (m : Module) (f : Func) : Option Nat := do
  let ty ← (m.sigs[f.sig]?.getD default).result
  guard ty.object
  return (m.region ty).size

-- A by-value object result uses the caller's existing destination pointer.
-- A scalar result defines a new value in the destination register.
def leave (s : Config) (value : Option W) (bytes : Option Nat) : Option Config := do
  let caller::stack := s.callers | return {s with status := .returned value}
  let t := {s with active := caller,callers := stack}
  if let some r := caller.result then
    let x ← value
    if let some n := bytes then
      let dst ← caller.values r
      return {t with memory := blit s.memory dst.toNat x.toNat n}
    return update t r x
  return t

def transfer (w : World) (s : Config) (p x : W) : Option Config := do
  let snap ← s.saved p
  guard (w.liveJump s p snap.generation)
  let stack := (s.active :: s.callers).dropWhile (·.generation != snap.generation)
  let a :: callers := stack | none
  let v := if x == 0 then 1 else x
  return {s with active := assign (gotoBlock a snap.block) snap.result v,callers}

def chooseCase (cases : List (Nat × Nat)) (key fallback : Nat) :=
  ((cases.find? (·.1 == key)).map Prod.snd).getD fallback

def jumpRecord (m : Memory) (p pc sp fp : W) :=
  writeLE (writeLE (writeLE m p.toNat 8 pc.toNat) (p.toNat+8) 8 sp.toNat) (p.toNat+16) 8 fp.toNat

def vaProfile (m : Module) (f : Func) (arm : Bool) : Cursor :=
  let fr := cursorFrame m f
  if arm then fr.a.cur else fr.x.cur

def vaInit (fp : W) (cur : Cursor) (m : Memory) (p : W) :=
  writeLE (jumpRecord m p (cell fp (16+(firstStack cur : Int))) (cell fp (-256)) (cell fp (-128)))
    (p.toNat+24) 8 (word (residue (packedOffsets cur))).toNat

def argImage (m : Module) (cur : Cursor) (i : Ins) (fp : W) (image : Memory) :=
  (CursorAction.program m cur i).foldl (CursorAction.eval fp) image

-- Only the user bytes and, for scalar arguments, one value escape the cursor
-- calculation. The incoming image supplies the bank saves and private words.
def argMemory (fp : W) (f : Func) (old image : Memory) : Memory :=
  fun j => if fp.toNat ≤ j+320+16*f.regs.size ∧ j < fp.toNat+16 then old j else image j

def argResult (fp : W) (f : Func) (i : Ins) (old image : Memory) :=
  (argMemory fp f old image, if i.ty.object then none else some (CursorAction.get fp image (slot i.d)))

def argNext (next : Config) (i : Ins) (result : Memory × Option W) :=
  let t := {next with memory := result.1}
  match result.2 with
  | none => t
  | some x => update t i.d x

def vaResult (m : Module) (w : World) (s : Config) (f : Func) (i : Ins) :=
  argResult (w.fp s) f i s.memory (argImage m (vaProfile m f w.vaArm) i (w.fp s) (w.vaImage s))

def evaluate (m : Module) (w : World) (s : Config) (f : Func) (i : Ins) : Option Config := do
  let next := {s with active := {s.active with index := s.active.index+1}}
  let val := s.active.values
  let bits := (f.reg i.a).width*8
  let write := update next i.d
  let go := fun label => {s with active := gotoBlock s.active label}
  let (args,dst) := i.operands m
  let values ← args.mapM val
  if let some name := i.helper f then
    let callee ← m.funcs.find? (fun g => m.name g.id == name)
    return ← enter w s next {i with discard := dst.isNone} callee values
  match i.tag with
  | .const => return write (word i.imm)
  | .mov => return write (← val i.a)
  | .localAddr => return write ((← s.active.locals[i.a]?) + word i.imm)
  | .symbol => return write (w.symbol i.a + word i.imm)
  | .cast =>
    let x ← val i.a
    return write (if i.sub == "sext" then sext bits x else x)
  | .un =>
    let x ← val i.a
    match i.sub with
    | "neg" => return write (-x)
    | "not" => return write (~~~x)
    | "fneg" => return write (x ^^^ (1 <<< (bits-1)))
    | _ => none
  | .bin => return write (← intOp i.sub bits (← val i.a) (← val i.b))
  | .icmp => return write (← compare i.sub bits (← val i.a) (← val i.b))
  | .offset => return write ((← val i.a)+(← val i.b))
  | .load =>
    let p ← val i.a
    let n := (f.reg i.d).width
    guard (p.toNat%i.b == 0 && p.toNat+n ≤ 2^64 && w.accessible s p n false)
    let x ← readLE s.memory p.toNat n
    let t := write (word x)
    return if i.vol then {t with trace := s.trace ++ [Event.read p n x]} else t
  | .store =>
    let p ← val i.a
    let n := (f.reg i.b).width
    guard (p.toNat%i.imm == 0 && p.toNat+n ≤ 2^64 && w.accessible s p n true)
    let x := (← val i.b).toNat
    let t := {next with memory := writeLE s.memory p.toNat n x}
    return if i.vol then {t with trace := s.trace ++ [Event.write p n x]} else t
  | .call | .icall =>
    let actual ← i.args.toList.mapM val
    let target ← if i.tag == .icall then val i.a else some (w.symbol i.a)
    if let some g := m.funcs.find? (fun g => w.symbol g.id == target) then
      guard (matchesSig m (m.sigs[g.sig]?.getD default) (m.sigs[i.sig]?.getD default))
      return ← enter w s next i g actual
    guard (m.externs.any (fun e => w.symbol e.id == target))
    effect w s next i values dst
  | .sys => effect w s next i values dst
  | .vacopy =>
    let p ← val i.a
    let q ← val i.b
    return {next with memory := blit s.memory p.toNat q.toNat 32}
  | .vastart =>
    let p ← val i.a
    return {next with memory := vaInit (w.fp s) (vaProfile m f w.vaArm) s.memory p}
  | .vaarg => return argNext next i (vaResult m w s f i)
  | .vaend => return next
  | .env =>
    let v ← val i.a
    match i.sub with
    | "readControl" => return write s.mode
    | "readFlags" => return write s.flags
    | "writeControl" => guard (v.toNat < 4); return {(write 0) with mode := v}
    | "writeFlags" => guard (v.toNat < 32); return {(write 0) with flags := v}
    | _ => none
  | .save =>
    let p ← val i.a
    guard (p.toNat%16 == 0 && w.accessible s p 24 true)
    let snap := Snapshot.mk (w.resume s) s.active.generation i.b i.d
    return {(update (go i.b) i.d 0) with
      memory := jumpRecord s.memory p (w.resume s) (w.sp s) (w.fp s)
      saved := fun q => if q == p then some snap else s.saved q}
  | .restore => transfer w s (← val i.a) (← val i.b)
  | .goto => return go i.a
  | .branch => return go (if (← val i.a) == 0 then i.d else i.b)
  | .switch => return go (chooseCase i.cases (← val i.a).toNat i.b)
  | .ijump =>
    let ptr ← val i.a
    let target ← i.args.find? (fun j => w.label f.id j == ptr)
    return go target
  | .ret => leave s (if i.discard then none else val i.a) (resultBytes m f)
  | .halt => return {s with status := .halted (← val i.a)}
  | .unreachable | .copy | .fill | .fbin | .fcmp => none

def width (m : Module) (s : Config) (r : Nat) : Nat :=
  let f := (m.funcs.find? (·.id == s.active.fn)).getD default
  (f.reg r).width*8

def commit (m : Module) (s : Config) : Config :=
  let values := fun r => (s.active.values r).map (zext (width m s r))
  {s with active := {s.active with values}}

def Typed (m : Module) (s : Config) :=
  ∀ r x, s.active.values r = some x → x.toNat < 2^(width m s r)

def pending (m : Module) (w : World) (s : Config) : Option Config := do
  guard (s.status == .running)
  let (f,i) ← lookup m s
  evaluate m w s f i

def DefinedNext (m : Module) (w : World) (s : Config) :=
  s.status ≠ .running ∨ (pending m w s).isSome = true

inductive Step (m : Module) (w : World) : Config → Config → Prop where
  | perform {s t} (h : pending m w s = some t) : Step m w s (commit m t)

theorem ir_progress {m : Module} {w : World} {s : Config} (h : DefinedNext m w s) :
    s.status ≠ .running ∨ ∃ t, Step m w s t := by
  rcases h with h|h
  · exact .inl h
  · obtain ⟨t,k⟩ := Option.isSome_iff_exists.mp h
    exact .inr ⟨_,.perform k⟩

theorem ir_preservation {m : Module} {w : World} {s t : Config} (h : Step m w s t) :
    Typed m t := by
  cases h with
  | @perform u _ =>
    intro r x he
    change (u.active.values r).map (zext (width m u r)) = some x at he
    cases hv : u.active.values r with
    | none => simp [hv] at he
    | some v =>
      simp [hv] at he
      subst x
      change (zext (width m u r) v).toNat < 2^(width m u r)
      simp only [zext,BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by exact Nat.two_pow_pos _))

theorem step_unique {m : Module} {w : World} {s t u : Config}
    (a : Step m w s t) (b : Step m w s u) : t = u := by
  cases a with
  | perform h =>
    cases b with
    | perform k => rw [Option.some.inj (h.symm.trans k)]
end Dual.IR
