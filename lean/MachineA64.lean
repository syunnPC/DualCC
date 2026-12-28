-- SPDX-License-Identifier: Apache-2.0
import Machine

namespace Dual.A64

inductive Instr where
  | adrp (rd : Nat) (delta : W)
  | adr (rd : Nat) (delta : W)
  | wide (keep : Bool) (rd imm shift : Nat)
  | mov (rd rn : Nat)
  | alu (op rd rn rm : Nat)
  | neg | inv | msub
  | div (signed : Bool) (rd : Nat)
  | ext (bits : Nat) (signed : Bool)
  | cmp | cset (cond : Nat)
  | mem (load vector : Bool) (size rd rn : Nat)
  | stp | ldp | probe
  | cbz (delta : W) | br (rn : Nat) | ret
  | env (load flags : Bool)
  | svc | brk
  deriving Inhabited, BEq, Repr

def pcImm (w : Nat) : W :=
  sext 21 (word (((w >>> 5)%524288)*4 + (w >>> 29)%4))

def pageImm (w : Nat) : W := pcImm w <<< 12

def fields (w : Nat) : Option Instr := Id.run do
  let d := w%32
  let n := (w/32)%32
  let r := (w/65536)%32
  if w &&& 0x9f000000 == 0x90000000 then return some (.adrp d (pageImm w))
  if w &&& 0x9f000000 == 0x10000000 then return some (.adr d (pcImm w))
  if w &&& 0xfffffc00 == 0x91000000 then return some (.mov d n)
  if w &&& 0xffe0ffe0 == 0xaa0003e0 then return some (.mov d r)
  if w &&& 0xffe0fc00 == 0x9ac00800 || w &&& 0xffe0fc00 == 0x9ac00c00 then
    if n != 0 || r != 1 then return none
    return some (.div (w.testBit 10) d)
  if w &&& 0xfffffc1f == 0xd61f0000 then return some (.br n)
  if w &&& 0xff00001f == 0xb4000000 then return some (.cbz (sext 19 (word ((w/32)%524288)) <<< 2))
  if w &&& 0xfffffc00 == 0x3d800000 || w &&& 0xfffffc00 == 0x3dc00000 then
    return some (.mem (w.testBit 22) true 16 d n)
  if w &&& 0xbfbffc00 == 0xbd000000 then
    return some (.mem (w.testBit 22) true (if w.testBit 30 then 8 else 4) d n)
  if w &&& 0x3fbffc00 == 0x39000000 && d < 31 then
    return some (.mem (w.testBit 22) false (2^(w/2^30)) d n)
  if w &&& 0xffff0fff == 0x9a9f07e0 then return some (.cset (((w/4096)%16) ^^^ 1))
  let op := w &&& 0xffe0fc00
  if [0x8b000000,0xcb000000,0x8a000000,0xaa000000,0xca000000,0x9b007c00,
      0x9ac02000,0x9ac02400,0x9ac02800].contains op && n < 31 && r < 31 && d < 31 then
    return some (.alu op d n r)
  return match w with
    | 0xcb2f63ff => some (.alu 0xcb000000 31 31 15)
    | 0xcb0003e0 => some .neg
    | 0xaa2003e0 => some .inv
    | 0x9b018040 => some .msub
    | 0xeb01001f => some .cmp
    | 0x53001c00 => some (.ext 8 false)
    | 0x53003c00 => some (.ext 16 false)
    | 0x2a0003e0 => some (.ext 32 false)
    | 0x93401c00 => some (.ext 8 true)
    | 0x93403c00 => some (.ext 16 true)
    | 0x93407c00 => some (.ext 32 true)
    | 0xa9bf7bfd => some .stp
    | 0xa8c17bfd => some .ldp
    | 0xf90003ff => some .probe
    | 0xd65f03c0 => some .ret
    | 0xd4000001 => some .svc
    | 0xd4200000 => some .brk
    | 0xd53b4400 => some (.env true false)
    | 0xd53b4420 => some (.env true true)
    | 0xd51b4400 => some (.env false false)
    | 0xd51b4420 => some (.env false true)
    | _ => none

def decodeWord (a b c d : UInt8) : Option Instr :=
  let w := join32 a b c d
  if d == 0x90 then some (.adrp (a.toNat%32) (pageImm w))
  else if w / 0x800000 == 0x1a5 || w / 0x800000 == 0x1e5 then
    some (.wide (w / 0x800000 == 0x1e5) (w%32) ((w/32)%65536) ((w/2097152)%4*16))
  else fields w

def decode : StreamBytes → Option Instr
  | a::b::c::d::_ => decodeWord a b c d
  | _ => none

def condition (f : Flags) (cc : Nat) : Bool :=
  let res := match cc/2 with
    | 0 => f.zero | 1 => f.carry | 2 => f.neg | 3 => f.overflow
    | 4 => f.carry && !f.zero | 5 => f.neg == f.overflow
    | 6 => !f.zero && f.neg == f.overflow | _ => true
  if cc%2 == 0 then res else !res

def movWide (keep : Bool) (old : W) (imm shift : Nat) : W :=
  let unit := 2^shift
  let high := old.toNat / (unit*65536) * (unit*65536)
  word ((if keep then high + old.toNat%unit else 0) + imm*unit)

def setRd (s : State) (r : Nat) (v : W) :=
  if r == 31 then s else s.put r v

def adrp (s : State) (d : Nat) (imm : W) :=
  setRd (s.advance 4) d (word (s.pc / 4096 * 4096) + imm)

def binary (op : Nat) (x y : W) : W :=
  match op with
  | 0x8b000000 => x+y | 0xcb000000 => x-y | 0x8a000000 => x &&& y
  | 0xaa000000 => x ||| y | 0xca000000 => x ^^^ y | 0x9b007c00 => x*y
  | 0x9ac02000 => x <<< (y.toNat%64) | 0x9ac02400 => x >>> (y.toNat%64)
  | _ => x.sshiftRight (y.toNat%64)

def eval (env : Kernel) (i : Instr) (s : State) : Option State := do
  let t := s.advance 4
  let x := s.reg 0
  let y := s.reg 1
  let sp := s.reg 31
  match i with
  | .adrp d imm => return adrp s d imm
  | .adr d imm => return setRd t d (word s.pc + imm)
  | .wide keep d imm shift => return setRd t d (movWide keep (s.reg d) imm shift)
  | .mov rd rn => return t.put rd (s.reg rn)
  | .alu op rd rn rm => return t.put rd (binary op (s.reg rn) (s.reg rm))
  | .neg => return t.put 0 (-x)
  | .inv => return t.put 0 (~~~x)
  | .msub => return t.put 0 (x - s.reg 2*y)
  | .div sign rd => return t.put rd (if y == 0 then 0 else if sign then x.sdiv y else x/y)
  | .ext n sign => return t.put 0 (if sign then sext n x else zext n x)
  | .cmp => return {t with flags := {subFlags x y with carry := decide (x ≥ y)}}
  | .cset cc => return t.put 0 (if condition s.flags cc then 1 else 0)
  | .mem load vec size rd rn => t.memOp load vec rd (s.reg rn) size
  | .probe => t.store sp 8 0
  | .stp =>
    let u ← t.store (sp-16) 8 (s.reg 29).toNat
    let v ← u.store (sp-8) 8 (s.reg 30).toNat
    return v.put 31 (sp-16)
  | .ldp =>
    let (fp,u) ← t.load sp 8
    let (lr,v) ← u.load (sp+8) 8
    return ((v.put 31 (sp+16)).put 29 (word fp)).put 30 (word lr)
  | .cbz d => return if x == 0 then s.branch (word s.pc+d) else t
  | .br rn => return s.branch (s.reg rn)
  | .ret => return s.branch (s.reg 30)
  | .env load flags =>
    if load then return t.put 0 (if flags then s.status else s.control)
    return if flags then {t with status := x} else {t with control := x}
  | .svc => sysEvent env t 8 [0,1,2,3,4,5]
  | .brk => none

def step (env : Kernel) (rom : ROM) (s : State) : Option State := do
  guard (s.pc % 4 == 0)
  let i ← decode (rom s.pc)
  eval env i s

theorem fetch_exact_A {rom : ROM} {s : State} {a b c d : UInt8}
    (h : At rom s.pc [a,b,c,d]) : decode (rom s.pc) = decodeWord a b c d := by
  obtain ⟨tail,h⟩ := h
  rw [show rom s.pc = [a,b,c,d] ++ tail from h 0 (by omega)]
  rfl

theorem eval_opcode_A (env : Kernel) {rom : ROM} {s : State} {a b c d : UInt8} {op : Instr}
    (aligned : s.pc % 4 = 0) (h : At rom s.pc [a,b,c,d]) (e : decodeWord a b c d = some op) :
    step env rom s = eval env op s := by
  simp [step,guard,aligned,fetch_exact_A h,e]

theorem fault_opcode_A (env : Kernel) {rom : ROM} {s : State} (aligned : s.pc % 4 = 0)
    (h : At rom s.pc [0,0,0x20,0xd4]) : step env rom s = none := by
  rw [eval_opcode_A env aligned h (op := .brk) (by rfl)]
  rfl

end Dual.A64
