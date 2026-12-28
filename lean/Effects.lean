-- SPDX-License-Identifier: Apache-2.0
import Cursor

namespace Dual

def literal (d v : Int) := constant v ++ writeSlot d
def binary (d : Int) (op : String) (a b : Int) :=
  two a b ++ (if op == "eq" || op == "sle" then cmp op else alu op) ++ writeSlot d
def imm (d : Int) (op : String) (a v : Int) := literal (-104) v ++ binary d op a (-104)

def openFlags (src : Int) := project true <|
  imm (-8) "and" src (-0x3c001) ++ imm (-16) "and" src 0xc000 ++
  imm (-16) "shl" (-16) 2 ++ imm (-24) "and" src 0x30000 ++
  imm (-24) "lshr" (-24) 2 ++ binary (-8) "or" (-8) (-16) ++ binary (-8) "or" (-8) (-24)

def sysIndex (i : Ins) (j : Nat) := if i.sub == "clone" && j ≥ 3 then 7-j else j
def sysRows (i : Ins) (key : Sys) (a : Bool) :=
  ((List.range key.arity).map fun j =>
    let dest := if a then sysIndex i j else #[7,6,2,11,8,9][j]?.getD 0
    row ⟨"reg",i.args[j]?.getD 0,0⟩ ⟨"gp",dest,0⟩) ++
  [row ⟨"imm",if a then key.a else key.x,0⟩ ⟨"gp",if a then 8 else 0,0⟩] ++
  (if !a && key.arity ≥ 4 then [row ⟨"gp",11,0⟩ ⟨"gp",10,0⟩] else []) ++
  [row ⟨"gp",0,0⟩ ⟨"reg",i.d,0⟩]

def sysOp (f : Func) (i : Ins) (key : Sys) :=
  let arg := fun j : Nat => slot (i.args[j]?.getD 0)
  let loads := #[0x488b38,0x488b30,0x488b10,0x4c8b18,0x4c8b00,0x4c8b08]
  (if i.sub == "openat" then openFlags (arg 2) else []) ++
  ((List.range key.arity).flatMap fun j => kx (arg j) ++ [x86 0x4801e8,x86 (loads[j]?.getD 0)]) ++
  ((List.range key.arity).flatMap fun j =>
    ka 15 (if i.sub == "openat" && j == 2 then -8 else arg (sysIndex i j)) ++
    [arm 0x8b0f03b1,arm (0xf9400220+j)]) ++
  doSys key.x key.a (decide (key.arity ≥ 4)) ++ writeReg f i.d

def storeV (p : Int) (off : Int) := keep ++ cellAddr p true off ++ memAddr ++ access 8 true
def capture (f : Func) (i : Ins) :=
  let p := slot i.a
  toV ++ storeV p 0 ++ [x86 0x4889e0,arm 0x910003e0] ++ storeV p 8 ++
  [x86 0x4889e8,arm 0xaa1d03e0] ++ storeV p 16 ++ constant 0 ++ writeReg f i.d

def restore (i : Ins) :=
  ([0,8,16].flatMap fun j : Int => copyCells (-8-j) false 0 (slot i.a) true j 8) ++
  imm (-32) "eq" (slot i.b) 0 ++ binary (-32) "or" (slot i.b) (-32) ++
  copyCells (-24) true (-40) (-32) false 0 8 ++ copyCells (-24) true (-48) (-8) false 0 8 ++
  transfer (-16) ++ frame (-24) ++ [x86 0x498b2b,arm 0xf940023d,x86 0x4889d4,arm 0x9100005f] ++
  transfer (-40) ++ frame (-48) ++ [x86 0x4d8b1b,arm 0xf9400231] ++ back ++ jump

def envMap (a flags : Bool) : List Nat :=
  if flags then (if a then [0,1,2,3,4] else [0,2,3,4,5])
  else if a then [23,22] else [13,14]

def envOrder (a flags write : Bool) :=
  let bits := envMap a flags
  if a && write && !flags then bits.zipIdx.reverse else bits.zipIdx

def envMask (a flags : Bool) := (envMap a flags).foldl (fun n b => n + 2^b) 0

def envBit (x : W) (src dst : Nat) : W := ((x >>> src) &&& 1) <<< dst

def envRead (a flags : Bool) (x : W) :=
  (envOrder a flags false).foldl (fun y p => y ||| envBit x p.1 p.2) (0 : W)

def envKeep (a flags : Bool) := word (residue (-1-((envMask a flags) : Int)))

def envWrite (a flags : Bool) (old x : W) :=
  (envOrder a flags true).foldl (fun y p => y ||| envBit x p.2 p.1) (old &&& envKeep a flags)

def envWriting (op : String) := op == "writeControl" || op == "writeFlags"
def envSticky (op : String) := op == "readFlags" || op == "writeFlags"

def environment (f : Func) (i : Ins) :=
  let write := envWriting i.sub
  let flags := envSticky i.sub
  [false,true].flatMap fun a =>
    let mask := envMask a flags
    let order := envOrder a flags write
    project a <|
      (if a then [arm (if flags then 0xd53b4420 else 0xd53b4400)] else
        frame (-64) ++ memAddr ++ [x86 0x0fae18] ++ access 4 false) ++ writeSlot (-8) ++
      (if write then imm (-16) "and" (-8) (-1-(mask : Int)) else literal (-16) 0) ++
      (order.flatMap fun (bit,j) =>
        imm (-24) "lshr" (if write then slot i.a else -8) (if write then j else bit) ++
        imm (-24) "and" (-24) 1 ++ imm (-24) "shl" (-24) (if write then bit else j) ++
        binary (-16) "or" (-16) (-24)) ++ readSlot (-16) ++
      (if !write then [] else (if a then [arm (if flags then 0xd51b4420 else 0xd51b4400)] else
        writeSlot (-64) ++ frame (-64) ++ memAddr ++ [x86 0x0fae10]) ++ constant 0) ++ writeReg f i.d

def cursorStart (s : Cursor) (p : Int) :=
  let stack := if s.win && !s.arm && s.gp < 4 then 8*s.gp else s.stack
  let lo := (8*((s.gp : Int)-s.count)) % 2^32
  let hi := (16*((s.fp : Int)-8)) % 2^32
  frame (16+(stack : Int)) ++ toV ++ storeV p 0 ++ frame (-256) ++ toV ++ storeV p 8 ++
  frame (-128) ++ toV ++ storeV p 16 ++ constant (lo + hi*2^32) ++ storeV p 24

def CursorAction.code : CursorAction → Code
  | .lit d n => literal d n
  | .bin d op e f => binary d op.name e f
  | .unary d .move e => readSlot e ++ writeSlot d
  | .unary d .neg e => readSlot e ++ alu "neg" ++ writeSlot d
  | .unary d .signed32 e => readSlot e ++ norm 4 true ++ writeSlot d
  | .copy d di off e si delta n => copyCells d di off e si delta n

def cursorArg (m : Module) (s : Cursor) (i : Ins) : Code :=
  (CursorAction.program m s i).flatMap CursorAction.code

def variadic (m : Module) (fr : Frame) (i : Ins) :=
  if i.tag == .vaend then [] else if i.tag == .vacopy then
    copyCells (slot i.a) true 0 (slot i.b) true 0 32
  else [fr.x.cur,fr.a.cur].flatMap fun s =>
    project s.arm (if i.tag == .vastart then cursorStart s (slot i.a) else cursorArg m s i)
end Dual
