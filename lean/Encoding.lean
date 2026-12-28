-- SPDX-License-Identifier: Apache-2.0
import DCC

namespace Dual

abbrev Bytes := List UInt8

inductive Packet where
  | x1 (op : UInt8)
  | x2 (op arg : UInt8)
  | x3 (a b c : UInt8)
  | f2 (op modrm : UInt8)
  | arm (a b c d : UInt8)
  | anchor
  | call
  deriving Repr, Inhabited, BEq

def Packet.bytes : Packet → Bytes
  | .x1 op => [0x90,0x90,op,0x90]
  | .x2 op x => [0x90,op,x,0x90]
  | .x3 x y z => [x,y,z,0x90]
  | .f2 op mr => [0x90,0x90,0x90,0xf2,0x0f,op,mr,0x90]
  | .arm a b c d => [0x90,0x44,0x8d,0x90,a,b,c,d]
  | .anchor => [0x4c,0x8d,0x1d,0x90,0x90,0x90,0x90,0x90]
  | .call => [0x90,0xff,0x55,0x90]

def Packet.family : Packet → String
  | .x1 _ | .x2 .. | .x3 .. | .f2 .. => "X"
  | .arm .. => "A"
  | .anchor => "P"
  | .call => "C"

def Packet.size : Packet → Nat
  | .arm .. | .f2 .. | .anchor => 8
  | _ => 4

theorem packet_size (k : Packet) : k.bytes.length = k.size ∧ k.size ∈ [4,8] := by
  cases k <;> simp [Packet.bytes,Packet.size]

theorem packet_aligned (k : Packet) : k.bytes.length % 4 = 0 := by
  cases k <;> simp [Packet.bytes]

abbrev Code := List Packet

def byteAt (n j : Nat) := (n >>> (8*j)).toUInt8

def x86 (op : Nat) : Packet :=
  if op < 256 then .x1 op.toUInt8
  else if op < 65536 then .x2 (byteAt op 1) op.toUInt8
  else if op < 16777216 then .x3 (byteAt op 2) (byteAt op 1) op.toUInt8
  else .f2 (byteAt op 1) op.toUInt8

def arm (w : Nat) : Packet := .arm w.toUInt8 (byteAt w 1) (byteAt w 2) (byteAt w 3)

def codeLen (ps : Code) : Nat := ps.foldl (fun n p => n + p.size) 0
def project (a : Bool) (ps : Code) : Code :=
  ps.filter (fun p => p.family == (if a then "A" else "X"))

def kx (v : Int) : Code :=
  let n := residue v
  [x86 0x31c0, x86 0xb108, .x2 0xb0 (byteAt n 7)] ++
    (List.range 7).flatMap fun j => [x86 0x48d3e0, .x2 0xb0 (byteAt n (6-j))]

def ka (r : Nat) (v : Int) : Code :=
  (List.range 4).map fun j =>
    arm ((if j == 0 then 0xd2800000 else 0xf2800000) +
      j*0x200000 + ((residue v >>> (16*j)) % 65536)*32 + r)

def constant (v : Int) := kx v ++ ka 0 v

def address (pc target : Nat) :=
  kx ((target : Int) - pc - 75 + 0x6f6f6f70) ++
  [.anchor,x86 0x4901c3,arm 0x10000011] ++
  ka 15 ((target : Int) - pc - 84) ++ [arm 0x8b0f0231]

theorem address_len (pc target : Nat) : codeLen (address pc target) = 128 := by rfl

def slot (r : Nat) : Int := -320 - 16*(r+1 : Nat)
def frame (d : Int) := kx d ++ [x86 0x4989c3,x86 0x4901eb] ++ ka 15 d ++ [arm 0x8b0f03b1]
def readSlot (d : Int) := frame d ++ [x86 0x498b03,arm 0xf9400220]
def transfer (d : Int) := frame d ++ [x86 0x498b13,arm 0xf9400222]
def keep := [x86 0x4889c2,arm 0xaa0003e2]
def back := [x86 0x4889d0,arm 0xaa0203e0]
def fromV := [x86 0x4989c3,arm 0xaa0003f1]
def toV := [x86 0x4c89d8,arm 0xaa1103e0]
def memAddr := [x86 0x4c89d8,arm 0xaa1103e3]
def writeSlot (d : Int) := keep ++ frame d ++ [x86 0x498913,arm 0xf9000222]
def readReg (r : Nat) := readSlot (slot r)
def ptrReg (r : Nat) := readReg r ++ fromV

def access (w : Nat) (store : Bool) : Code :=
  let j := match w with | 8 => 3 | 4 => 2 | 2 => 1 | _ => 0
  let x := if store then #[0x8810,0x668910,0x8910,0x488910] else #[0x0fb600,0x0fb700,0x8b00,0x488b00]
  [x86 (x[j]?.getD 0),arm ((if store then 0x39000062 else 0x39400060) + j*0x40000000)]

def norm (w : Nat) (sign : Bool) : Code :=
  if w == 8 then [] else
  if sign then
    (if w == 4 then [] else [x86 (if w == 1 then 0x0fbec0 else 0x0fbfc0)]) ++
    [x86 0x4898,arm (0x93400000 + (w*8-1)*1024)]
  else [x86 (if w == 1 then 0x0fb6c0 else if w == 2 then 0x0fb7c0 else 0x89c0),
        arm (if w == 1 then 0x53001c00 else if w == 2 then 0x53003c00 else 0x2a0003e0)]

def writeReg (f : Func) (r : Nat) := norm (f.reg r).width false ++ writeSlot (slot r)

def two (a b : Int) (w : Nat := 8) (sign shift : Bool := false) :=
  (if sign && !shift then readSlot b ++ norm w true ++ keep else transfer b) ++
  readSlot a ++ (if sign then norm w true else []) ++ [x86 0x4889d1,arm 0xaa0203e1]

def alu : String → Code
  | "add" => [x86 0x4801c8,arm 0x8b010000]
  | "sub" => [x86 0x4829c8,arm 0xcb010000]
  | "mul" => [x86 0x48f7e1,arm 0x9b017c00]
  | "and" => [x86 0x4821c8,arm 0x8a010000]
  | "or" => [x86 0x4809c8,arm 0xaa010000]
  | "xor" => [x86 0x4831c8,arm 0xca010000]
  | "shl" => [x86 0x48d3e0,arm 0x9ac12000]
  | "lshr" => [x86 0x48d3e8,arm 0x9ac12400]
  | "ashr" => [x86 0x48d3f8,arm 0x9ac12800]
  | "neg" => [x86 0x48f7d8,arm 0xcb0003e0]
  | "not" => [x86 0x48f7d0,arm 0xaa2003e0]
  | "udiv" => [x86 0x31d2,x86 0x48f7f1,arm 0x9ac10800]
  | "sdiv" => [x86 0x4899,x86 0x48f7f9,arm 0x9ac10c00]
  | "urem" => [x86 0x31d2,x86 0x48f7f1,x86 0x4889d0,arm 0x9ac10802,arm 0x9b018040]
  | "srem" => [x86 0x4899,x86 0x48f7f9,x86 0x4889d0,arm 0x9ac10c02,arm 0x9b018040]
  | _ => []

def combine (op : String) (v : Int) :=
  keep ++ constant v ++ [x86 0x4889d1,arm 0xaa0203e1] ++ alu op

def large (off : Int) (alignment u : Nat) :=
  frame (off + alignment - 1) ++ toV ++ combine "and" (-alignment : Int) ++
    (if u == 0 then [] else combine "add" u)

def localCode (off : Int) (alignment u : Nat) :=
  if alignment > 16 then large off alignment u else frame (off + u) ++ toV

def cmp (k : String) : Code :=
  let (cc,cond) := match k with
    | "eq" => (4,0) | "ne" => (5,1) | "slt" => (12,11) | "sle" => (14,13)
    | "sgt" => (15,12) | "sge" => (13,10) | "ult" => (2,3) | "ule" => (6,9)
    | "ugt" => (7,8) | "uge" => (3,2) | _ => (16,16)
  [x86 0x4839c8,x86 (0x0f90c0+cc*256),x86 0x0fb6c0,arm 0xeb01001f,
   arm (0x9a9f07e0+(cond ^^^ 1)*4096)]

def jump := [arm 0xd61f0220,x86 0x41ffe3]
def nz := [x86 0x4885c0,arm 0xb40000a0,x86 0x740d] ++ jump
def trap := [arm 0xd4200000,x86 0x0f0b]
def bareReturn := [arm 0xd65f03c0,x86 0xc3]
def stageCall := [x86 0x4889e8,x86 0x4889c2,x86 0x31c0,x86 0xb070,x86 0x4829c2,
  x86 0x4c891a,arm 0xaa1103e2] ++ ka 15 (-120) ++ [arm 0x8b0f03b1,arm 0xf9000222]
def callTail := [arm 0x1000009e,arm 0xd61f0220,Packet.call]
def invoke := ka 15 (-120) ++ [arm 0x8b0f03b1,arm 0xf9400231] ++ callTail
def sysTail (repair : Bool) := [arm 0xd4000001] ++
  (if repair then [x86 0x4d89da] else []) ++ [x86 0x0f05]
def doSys (x a : Nat) (repair : Bool) := kx x ++ ka 8 a ++ sysTail repair

def prolog (depth : Nat) : Code :=
  [arm 0xa9bf7bfd,arm 0x910003fd,arm 0xaa0803f1,x86 0x55,x86 0x4889e5,x86 0x4989cb] ++
  ((List.range ((depth+4095)/4096)).flatMap fun j =>
    let z := min 4096 (depth-4096*j)
    kx z ++ [x86 0x4829c4,x86 0x4889e0,x86 0x488910] ++ ka 15 z ++
    [arm 0xcb2f63ff,arm 0xf90003ff]) ++ [arm 0xaa1103e8]
def epilog := [x86 0x4889ec,x86 0x5d,arm 0x910003bf,arm 0xa8c17bfd] ++ bareReturn

def cellAddr (d : Int) (ind : Bool) (off : Int) :=
  if !ind then frame (d+off) else
  readSlot d ++ fromV ++ (if off == 0 then [] else
    kx off ++ [x86 0x4901c3] ++ ka 15 off ++ [arm 0x8b0f0231])

def chunk (dst : Int) (di : Bool) (doff src : Int) (si : Bool) (soff : Int) (w : Nat) :=
  cellAddr src si soff ++ memAddr ++ access w false ++ keep ++ cellAddr dst di doff ++
    memAddr ++ access w true

def moveWidth (a b : Int) (n : Nat) :=
  ([8,4,2].find? fun w : Nat => w ≤ n && a % w == 0 && b % w == 0).getD 1

def copyWidth (dst : Int) (di : Bool) (doff src : Int) (si : Bool) (soff : Int) (size pos : Nat) :=
  moveWidth ((if di then 0 else dst)+doff+pos) ((if si then 0 else src)+soff+pos) (size-pos)

def copyCells (dst : Int) (di : Bool) (doff src : Int) (si : Bool) (soff : Int) (size : Nat) : Code :=
  let rec copy (fuel pos : Nat) : Code :=
    match fuel with
    | 0 => []
    | k+1 =>
      if pos ≥ size then [] else
      let w := copyWidth dst di doff src si soff size pos
      chunk dst di (doff+pos) src si (soff+pos) w ++ copy k (pos+w)
  copy size 0

def copyCellsTR (dst : Int) (di : Bool) (doff src : Int) (si : Bool) (soff : Int) (size : Nat) : Code :=
  let rec go (fuel pos : Nat) (acc : List Code) : Code :=
    match fuel with
    | 0 => acc.reverse.flatten
    | k+1 =>
      if pos ≥ size then acc.reverse.flatten else
      let w := copyWidth dst di doff src si soff size pos
      go k (pos+w) (chunk dst di (doff+pos) src si (soff+pos) w :: acc)
  go size 0 []

@[csimp] theorem copyCells_eq_tr : @copyCells = @copyCellsTR := by
  funext dst di doff src si soff size
  have loop (fuel pos : Nat) (acc : List Code) :
      copyCellsTR.go dst di doff src si soff size fuel pos acc =
        acc.reverse.flatten ++ copyCells.copy dst di doff src si soff size fuel pos := by
    induction fuel generalizing pos acc with
    | zero => simp [copyCellsTR.go,copyCells.copy]
    | succ k ih =>
      rw [copyCellsTR.go,copyCells.copy]
      split <;> simp only [ih,List.reverse_cons,List.flatten_append,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.append_assoc]
  exact (loop size 0 []).symm

end Dual
