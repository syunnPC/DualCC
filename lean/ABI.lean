-- SPDX-License-Identifier: Apache-2.0
import Encoding
import Wire

namespace Dual

inductive Bank where | gp | vec | stack
  deriving Inhabited, BEq

structure Lane where
  bank : Bank
  idx : Nat
  off : Nat
  size : Nat
  cell : Int := 0
  deriving Inhabited

structure Arg where
  ty : Ty
  indirect : Bool := false
  lanes : List Lane := []
  deriving Inhabited

structure Cursor where
  win : Bool
  arm : Bool
  variadic : Bool
  gp : Nat := 0
  fp : Nat := 0
  stack : Nat := 0
  deriving Inhabited

structure Plan where
  cur : Cursor
  result : Option Arg
  args : List Arg
  depth : Nat
  deriving Inhabited

def Plan.hidden (p : Plan) := p.result.any (·.indirect)

def Cursor.reg (s : Cursor) (i : Nat) (ret := false) : Nat :=
  if s.arm then i else if ret then (if i == 0 then 0 else 2) else
    (if s.win then #[1,2,8,9] else #[7,6,2,1,8,9])[i]?.getD 0

def Cursor.slot (s : Cursor) (bank : Bank) (j : Nat) : Int :=
  match bank with
  | .gp => (if s.win || s.arm then -320 else -304) + 8*(j : Int)
  | .vec => -256 + 16*(j : Int)
  | .stack => 16+j

def Cursor.count (s : Cursor) := if s.arm then 8 else if s.win then 4 else 6

def stackArg (m : Module) (s : Cursor) (t : Ty) (ind := false) : Cursor × Arg :=
  let r := if ind then Region.mk 8 8 else m.region t
  let base := roundUp s.stack (max 8 r.align)
  ({s with stack := base + roundUp r.size 8},⟨t,ind,[⟨.stack,base,0,r.size,0⟩]⟩)

def chunks (m : Module) : Nat → Ty → Nat → Option (List (Nat × Bank))
  | 0,_,_ => none
  | fuel+1,t,off => do
    guard (off % (m.region t).align == 0)
    if let .obj j := t then
      let l ← m.layouts[j]?
      return (← l.fields.mapM fun f => chunks m fuel f.ty (off+f.off)).flatten
    return [(off/8,if t.fp then .vec else .gp)]

def eightbytes (s : Cursor) (ret : Bool) (n : Nat) (classes : List (Nat × Bank)) :
    Cursor × List Lane := Id.run do
  let mut c := if ret then {s with gp := 0,fp := 0} else s
  let mut ls := []
  for j in [0,1] do
    let cls := (classes.filter (·.1 == j)).map Prod.snd
    if cls.isEmpty then continue
    let gp := cls.contains .gp
    let idx := if gp then c.gp else c.fp
    ls := Lane.mk (if gp then .gp else .vec) idx (8*j) (min 8 (n-8*j)) 0 :: ls
    c := if gp then {c with gp := c.gp+1} else {c with fp := c.fp+1}
  return (c,ls)

def sysv (m : Module) (s : Cursor) (t : Ty) (ret : Bool) : Cursor × Arg := Id.run do
  let n := (m.region t).size
  let some classes := (if n > 16 then none else chunks m (m.layouts.size+1) t 0)
    | return if ret then ({s with gp := 1},⟨t,true,[]⟩) else stackArg m s t
  let (c,ls) := eightbytes s ret n classes
  if !ret && (c.gp > 6 || c.fp > 8) then return stackArg m s t
  return (if ret then s else c,⟨t,false,ls.reverse⟩)

def homogeneous (m : Module) : Nat → Ty → Option (Ty × Nat)
  | 0,_ => none
  | fuel+1,t => do
    if t.fp then return (t,1)
    let .obj j := t | none
    let l ← m.layouts[j]?
    guard (l.size ≤ 32)
    let xs ← l.fields.mapM (fun f => homogeneous m fuel f.ty)
    let base := (← xs.head?).1
    guard (xs.all (·.1 == base))
    let n := xs.foldl (fun acc p => if l.union then max acc p.2 else acc+p.2) 0
    guard (n ≤ 4 && n*base.width == l.size)
    return (base,n)

def armWords (first base size n : Nat) : Nat × Nat × List Lane := Id.run do
  let mut gp := first
  let mut stack := base
  let mut ls := []
  for j in [:n] do
    let bytes := min 8 (size-8*j)
    if gp < 8 then
      ls := Lane.mk .gp gp (8*j) bytes 0 :: ls
      gp := gp+1
    else
      ls := Lane.mk .stack stack (8*j) bytes 0 :: ls
      stack := stack+8
  return (gp,stack,ls)

def aapcs (m : Module) (s : Cursor) (t : Ty) (ret : Bool) : Cursor × Arg := Id.run do
  let split := s.win && s.variadic && !ret
  if let some (base,n) := (if split then none else homogeneous m (m.layouts.size+1) t) then
    let fp := if ret then 0 else s.fp
    if fp+n > 8 then return stackArg m {s with fp := 8} t
    let ls := (List.range n).map fun j => Lane.mk .vec (fp+j) (j*base.width) base.width 0
    return (if ret then s else {s with fp := fp+n},⟨t,false,ls⟩)
  let r := m.region t
  let ind := decide (r.size > 16)
  if ind && ret then return (s,⟨t,true,[]⟩)
  let size := if ind then 8 else r.size
  let n := (size+7)/8
  let gp := if ret then 0 else if !ind && r.align == 16 then roundUp s.gp 2 else s.gp
  if gp+n > 8 && !split then return stackArg m {s with gp := 8} t ind
  let stack := if split && !ind && r.align == 16 && gp ≥ 8 then
    roundUp s.stack 16 else s.stack
  let (gp,stack,ls) := armWords gp stack size n
  return (if ret then s else {s with gp,stack},⟨t,ind,ls.reverse⟩)

def win64 (m : Module) (s : Cursor) (t : Ty) (ret : Bool) : Cursor × Arg :=
  let n := (m.region t).size
  let ind := ![1,2,4,8].contains n
  if ind && ret then ({s with gp := 1},⟨t,true,[]⟩)
  else if !ret && s.gp ≥ 4 then stackArg m s t ind
  else
    let pos := if ret then 0 else s.gp
    let ls := [Lane.mk (if t.fp then .vec else .gp) pos 0 (if ind then 8 else n) 0]
    let dup := if t.fp && s.variadic && !ret then [Lane.mk .gp pos 0 n 0] else []
    (if ret then s else {s with gp := s.gp+1},⟨t,ind,ls ++ dup⟩)

def classify (m : Module) (s : Cursor) (t : Ty) (ret := false) :=
  if s.arm then aapcs m s t ret else if s.win then win64 m s t ret else sysv m s t ret

def classifyArgs (m : Module) (start : Cursor) (ts : List Ty) : Cursor × List Arg :=
  ts.foldl (fun (cur,args) t =>
    let (next,arg) := classify m cur t
    (next,arg::args)) (start,[])

def classifySignature (m : Module) (sig : Sig) (a : Bool) : Cursor × Option Arg × List Arg :=
  let initial : Cursor := {win := m.win,arm := a,variadic := sig.variadic,stack := if m.win && !a then 32 else 0}
  let (start,res) := match sig.result with
    | none => (initial,none)
    | some t =>
      let (next,r) := classify m initial t true
      (next,some r)
  let (cur,args) := classifyArgs m start sig.params.toList
  (cur,res,args.reverse)

def placeLane (outgoing : Bool) (st : Nat × List Lane) (l : Lane) : Nat × List Lane :=
  if outgoing && l.bank != .stack then
    let d := st.1+16
    (d,{l with cell := -(d : Int)} :: st.2)
  else (st.1,l :: st.2)

def placeArgument (outgoing : Bool) (st : Nat × List Arg) (arg : Arg) : Nat × List Arg :=
  let (d,ls) := arg.lanes.foldl (placeLane outgoing) (st.1,[])
  (d,{arg with lanes := ls.reverse} :: st.2)

def plan (m : Module) (sig : Sig) (a : Bool) (depth : Nat := 0) : Plan :=
  let (cur,res,args) := classifySignature m sig a
  let (d,placed) := args.foldl (placeArgument (depth != 0)) (depth,[])
  ⟨cur,res,placed.reverse,d⟩

def nativeLane (a vec : Bool) (id : Nat) (cell : Int) (store : Bool) : Code :=
  if a then
    let base := if vec then 0x3d800220 else 0xf9000220
    ka 15 cell ++ [arm 0x8b0f03b1,arm (base + (if store then 0 else 0x400000) + id)]
  else
    let base := if vec then (if store then 0x0f1100 else 0x0f1000)
                else (if store then 0x488900 else 0x488b00)
    kx cell ++ [x86 0x4801e8,x86 (base + (if id ≥ 8 then 0x40000 else 0) + id%8*8)]

structure RegCell where
  vec : Bool
  reg : Nat
  off : Int

def regCode (arm store : Bool) (cells : List RegCell) :=
  cells.flatMap fun c => nativeLane arm c.vec c.reg c.off store

def spillCells (s : Cursor) : List RegCell :=
  (if s.arm then [⟨false,8,-128⟩] else []) ++
  ((List.range s.count).map fun j =>
    let id := s.reg j
    ⟨false,if !s.arm && id == 1 then 11 else id,s.slot .gp j⟩) ++
  ((List.range (if s.win && !s.arm then 4 else 8)).map fun j => ⟨true,j,s.slot .vec j⟩)

def spill (s : Cursor) := regCode s.arm true (spillCells s)

structure Frame where
  f : Func
  offsets : Array Int
  depth : Nat
  x : Plan
  a : Plan
  leaf : Bool
  deriving Inhabited

def zeroSlot (d : Int) := constant 0 ++ writeSlot d

def Func.localAlign (f : Func) (j : Nat) := (f.objects[j]?.getD default).align

inductive Move where
  | address (off : Int) (alignment : Nat)
  | zero (d : Int)
  | copy (d : Int) (di : Bool) (off src : Int) (si : Bool) (delta : Int) (n : Nat)

def Move.code : Move → Code
  | .address off a => large off a 0 ++ writeSlot (-8)
  | .zero d => zeroSlot d
  | .copy d di off src si delta n => copyCells d di off src si delta n

def incomingArg (m : Module) (fr : Frame) (s : Cursor) (arg : Arg) (obj : Bool) (j : Nat) : List Move :=
  let d := if obj then fr.offsets[j]?.getD 0 else slot j
  let a := fr.f.localAlign j
  let indirect := obj && a > 16
  let head := if indirect then [Move.address d a] else if arg.ty.object then [] else [.zero d]
  head ++ arg.lanes.map fun l =>
    .copy (if indirect then -8 else d) indirect l.off (s.slot l.bank l.idx) arg.indirect 0
      (if arg.indirect then (m.region arg.ty).size else l.size)

def incomingMoves (m : Module) (fr : Frame) (p : Plan) : List Move :=
  let s := p.cur
  (if !s.arm && s.win && s.variadic then [.copy 16 false 0 (-320) false 0 32] else []) ++
    (p.args.zip fr.f.bindings.toList).flatMap fun (arg,obj,j) => incomingArg m fr s arg obj j

def incoming (m : Module) (fr : Frame) (p : Plan) :=
  project p.cur.arm ((incomingMoves m fr p).flatMap Move.code)

def resultCell (j : Nat) : Int := -80 + 16*(j : Int)
def laneReg (s : Cursor) (l : Lane) (ret : Bool) := if l.bank == .vec then l.idx else s.reg l.idx ret

def resultRegs (s : Cursor) (arg : Arg) (ret : Bool) : List RegCell :=
  let lanes := arg.lanes.zipIdx
  if !ret then
    lanes.map fun (l,j) =>
      let id := laneReg s l true
      ⟨l.bank == .vec,if !s.arm && l.bank == .gp && id == 0 then 11 else id,resultCell j⟩
  else [false,true].flatMap fun last =>
    lanes.flatMap fun (l,j) =>
      let id := laneReg s l true
      if (l.bank == .gp && id == 0) == last then [⟨l.bank == .vec,id,resultCell j⟩] else []

def resultMoves (arg : Arg) (r : Nat) (ret : Bool) : List Move :=
  let obj := arg.ty.object
  (if ret || obj then [] else [.zero (slot r)]) ++
  arg.lanes.zipIdx.flatMap fun (l,j) =>
    let d := resultCell j
    if ret then [.zero d,.copy d false 0 (slot r) obj l.off l.size]
    else [.copy (slot r) obj l.off d false 0 l.size]

def hiddenCell (s : Cursor) := if s.arm then -128 else s.slot .gp 0

def resultTransfer (m : Module) (p : Plan) (r : Nat) (discard ret : Bool) : Code :=
  let s := p.cur
  match p.result with
  | none => []
  | some arg =>
    if discard then [] else
    if arg.indirect then
      if !ret then [] else
        let h := hiddenCell s
        project s.arm (copyCells h true 0 (slot r) true 0 (m.region arg.ty).size ++
          if s.arm then [] else readSlot h)
    else
      let cells := regCode s.arm (!ret) (resultRegs s arg ret)
      let move := (resultMoves arg r ret).flatMap Move.code
      if ret then project s.arm (move ++ cells)
      else project s.arm ((if s.arm then [] else [x86 0x4989c3]) ++ cells ++ move)

def outgoingMoves (depth : Nat) (p : Plan) (i : Ins) : List Move :=
  (p.args.zip i.args.toList).flatMap fun (arg,r) =>
    arg.lanes.flatMap fun l =>
      let d := if l.bank == .stack then (l.idx : Int) - depth else l.cell
      (if l.size < 8 then [.zero d] else []) ++
        [.copy d false 0 (slot r) (arg.ty.object && !arg.indirect) l.off l.size]

def outgoing (depth : Nat) (p : Plan) (i : Ins) :=
  project p.cur.arm ((outgoingMoves depth p i).flatMap Move.code)

def registerCells (p : Plan) (i : Ins) : List RegCell :=
  let s := p.cur
  (if p.hidden && !s.arm && !s.win then [⟨false,7,slot i.d⟩] else []) ++
  ([0,1,2].flatMap fun pass => p.args.flatMap fun arg => arg.lanes.flatMap fun l =>
    let id := laneReg s l false
    let order := if l.bank == .vec then 0 else if !s.arm && id == 1 then 2 else 1
    if l.bank != .stack && pass == order then [⟨l.bank == .vec,id,l.cell⟩] else []) ++
  (if p.hidden && (s.arm || s.win) then [⟨false,if s.arm then 8 else 1,slot i.d⟩] else [])

def registers (p : Plan) (i : Ins) : Code :=
  let s := p.cur
  regCode s.arm false (registerCells p i) ++
  (if !s.arm && !s.win && s.variadic then [x86 0x31c0,x86 (0xb000+s.fp)] else [])

structure Loc where
  kind : String
  id : Nat
  off : Int := 0

def row (u v : Loc) (n := 8) : String :=
  let pos := fun l : Loc => quoted l.kind ++ "," ++ toString l.id ++ "," ++ hex64 l.off
  "[" ++ pos u ++ "," ++ pos v ++ "," ++ toString n ++ ",\"none\"]"

def planRows (f : Func) (p : Plan) (ins : Option Ins) : List String := Id.run do
  let s := p.cur
  let i := ins.getD default
  let ret := i.tag == .ret
  let mut rows := #[]
  if p.hidden then
    let gp := Loc.mk "gp" (if s.arm then 8 else s.reg 0) 0
    let cell := Loc.mk "fp" 0 (if s.arm then -128 else s.slot .gp 0)
    if ins.isNone then rows := rows.push (row gp cell)
    else if !ret then rows := rows.push (row ⟨"reg",i.d,0⟩ gp)
    else if !s.arm then rows := rows.push (row cell ⟨"gp",0,0⟩)
  for (arg,j) in (if ret then p.result.toList else p.args).zipIdx do
    let (obj,id) := if ins.isNone then f.bindings[j]?.getD default
      else (false,if ret then i.a else i.args[j]?.getD 0)
    for l in arg.lanes do
      let loc := Loc.mk (if obj then "obj" else "reg") id l.off
      let phys := match l.bank with
        | .stack => Loc.mk "sp" 0 l.idx
        | .gp => Loc.mk "gp" (s.reg l.idx ret) 0
        | .vec => Loc.mk "vec" l.idx 0
      rows := rows.push (if ins.isNone then row phys loc l.size else row loc phys l.size)
  if ins.isSome && !ret then
    if !s.arm && !s.win && s.variadic then rows := rows.push (row ⟨"imm",s.fp,0⟩ ⟨"gp",0,0⟩ 1)
    if !i.discard then
      for l in p.result.toList.flatMap (·.lanes) do
        rows := rows.push (row ⟨if l.bank == .vec then "vec" else "gp",laneReg s l true,0⟩ ⟨"reg",i.d,l.off⟩ l.size)
  return rows.toList
end Dual
