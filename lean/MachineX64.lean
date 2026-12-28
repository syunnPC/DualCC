-- SPDX-License-Identifier: Apache-2.0
import Machine

namespace Dual.X64

inductive Instr where
  | nop | pushBP | popBP | ret | callBP (disp : UInt8)
  | lea (isRip : Bool) (disp : Nat)
  | jump | jz (disp : UInt8)
  | mov (dst src : Nat) (narrow : Bool)
  | mov8 (r : Nat) (b : UInt8)
  | ext (bits : Nat) (signed : Bool)
  | mem (load vector : Bool) (size r base : Nat)
  | mxcsr (load : Bool)
  | bin (op dst src : Nat)
  | unary (op : Nat)
  | shift (op : Nat)
  | cqo | mul | divide (signed : Bool)
  | cmp | test | set (cc : Nat)
  | syscall | ud2
  deriving Inhabited, BEq, Repr

def decode0f (bs : StreamBytes) : Option (Instr × Nat) := do
  let op::tail := bs | none
  if op == 0x05 then return (.syscall,2)
  if op == 0x0b then return (.ud2,2)
  let m::_ := tail | none
  let n := op.toNat
  if n == 0xae && (m == 0x18 || m == 0x10) then return (.mxcsr (m == 0x10),3)
  if 0x90 ≤ n && n < 0xa0 && m == 0xc0 then return (.set (n%16),3)
  if [0xb6,0xb7,0xbe,0xbf].contains n then
    let w := if n%2 == 0 then 1 else 2
    if m == 0xc0 then return (.ext (w*8) (decide (n ≥ 0xbe)),3)
    if m == 0 && n < 0xbe then return (.mem true false w 0 0,3)
  if (n == 16 || n == 17) && m.toNat &&& 0xc7 == 0 then
    return (.mem (n == 16) true 16 (m.toNat/8) 0,3)
  none

def decodeRex (rex : Nat) (bs : StreamBytes) : Option (Instr × Nat) := do
  let op::tail := bs | none
  if rex == 0x48 && op == 0x98 then return (.ext 32 true,2)
  if rex == 0x48 && op == 0x99 then return (.cqo,2)
  let modrm::rest := tail | none
  let m := modrm.toNat
  if op == 0x8d then
    let a::b::c::d::_ := rest | none
    if rex == 0x44 && m == 0x90 then return (.lea false (join32 a b c d),7)
    if rex == 0x4c && m == 0x1d then return (.lea true (join32 a b c d),7)
    none
  else
    if rex == 0x41 && op == 0xff && m == 0xe3 then return (.jump,3)
    guard (rex ≥ 0x48)
    let r := (m/8)%8 + (rex/4)%2*8
    let rm := m%8 + (rex%2)*8
    if m/64 == 0 && (rm == 0 || rm == 2 || rm == 11) && (op == 0x89 || op == 0x8b) then
      return (.mem (op == 0x8b) false 8 r rm,3)
    guard (m/64 == 3)
    if op == 0x89 then return (.mov rm r false,3)
    if [1,9,0x21,0x29,0x31].contains op.toNat then return (.bin op.toNat rm r,3)
    guard (rex == 0x48)
    if op == 0x39 && m == 0xc8 then return (.cmp,3)
    if op == 0x85 && m == 0xc0 then return (.test,3)
    if op == 0xd3 && [0xe0,0xe8,0xf8].contains m then return (.shift r,3)
    guard (op == 0xf7)
    match m with
    | 0xd0 | 0xd8 => return (.unary r,3)
    | 0xe1 => return (.mul,3)
    | 0xf1 | 0xf9 => return (.divide (m == 0xf9),3)
    | _ => none

def decode : StreamBytes → Option (Instr × Nat)
  | [] => none
  | b::bs => Id.run do
    if b == 0x90 then return some (.nop,1)
    if b == 0x55 then return some (.pushBP,1)
    if b == 0x5d then return some (.popBP,1)
    if b == 0xc3 then return some (.ret,1)
    if b == 0x0f then return decode0f bs
    if b ≥ 0x40 && b < 0x50 then return decodeRex b.toNat bs
    let m::tail := bs | return none
    if b == 0xb0 || b == 0xb1 then return some (.mov8 (b.toNat%2) m,2)
    if b == 0x74 then return some (.jz m,2)
    if b == 0x31 && (m == 0xc0 || m == 0xd2) then return some (.bin 0x31 (m.toNat%8) (m.toNat%8),2)
    if b == 0x89 && m == 0xc0 then return some (.mov 0 0 true,2)
    if b == 0x89 && m == 0x10 then return some (.mem false false 4 2 0,2)
    if b == 0x88 && m == 0x10 then return some (.mem false false 1 2 0,2)
    if b == 0x8b && m == 0 then return some (.mem true false 4 0 0,2)
    let c::rest := tail | return none
    if b == 0x66 && m == 0x89 && c == 0x10 then return some (.mem false false 2 2 0,3)
    if b == 0xff && m == 0x55 then return some (.callBP c,3)
    let d::_ := rest | return none
    if b == 0xf2 && m == 0x0f && (c == 0x10 || c == 0x11) && d.toNat &&& 0xc7 == 0 then
      return some (.mem (c == 0x10) true 8 (d.toNat/8) 0,4)
    return none

def condition (f : Flags) (cc : Nat) : Bool :=
  let res := match cc/2 with
    | 0 => f.overflow | 1 => f.carry | 2 => f.zero | 3 => f.carry || f.zero
    | 4 => f.neg | 6 => f.neg != f.overflow | 7 => f.zero || f.neg != f.overflow | _ => false
  if cc%2 == 0 then res else !res

def putByte (s : State) (r : Nat) (b : UInt8) :=
  s.put r (word ((s.reg r).toNat / 256 * 256 + b.toNat))

def leaValue (rax : W) (disp : Nat) := zext 32 (rax+sext 32 (word disp))
def push (s : State) (v : W) : Option State := do
  let sp := s.reg 4 - 8
  let t ← s.store sp 8 v.toNat
  return t.put 4 sp

def pop (s : State) (ret : Bool) : Option State := do
  let (v,t) ← s.load (s.reg 4) 8
  let u := t.put 4 (s.reg 4 + 8)
  return if ret then u.branch (word v) else u.put 5 (word v)

def divide (s : State) (sign : Bool) : Option State := do
  let lo := s.reg 0
  let hi := s.reg 2
  let divisor := s.reg 1
  guard (divisor != 0)
  let dividend := hi ++ lo
  if sign then
    let q := dividend.toInt.tdiv divisor.toInt
    guard (-2^63 ≤ q ∧ q < 2^63)
    return (s.put 0 (BitVec.ofInt 64 q)).put 2 (BitVec.ofInt 64 (dividend.toInt.tmod divisor.toInt))
  let q := dividend.toNat / divisor.toNat
  guard (q < 2^64)
  return (s.put 0 (word q)).put 2 (word (dividend.toNat % divisor.toNat))

-- RIP already denotes the end of the decoded instruction, including a short branch.
def eval (env : Kernel) (i : Instr) (s : State) : Option State := do
  let a := s.reg 0
  let b := s.reg 1
  match i with
  | .nop => return s
  | .pushBP => push s (s.reg 5)
  | .popBP => pop s false
  | .ret => pop s true
  | .callBP d =>
    let (v,t) ← s.load (s.reg 5+sext 8 (word d.toNat)) 8
    let u ← push t (word s.pc)
    return u.branch (word v)
  | .lea rip d =>
    return if rip then s.put 11 (word s.pc+sext 32 (word d)) else s.put 10 (leaValue a d)
  | .jump => return s.branch (s.reg 11)
  | .jz d => return if s.flags.zero then s.branch (word s.pc+sext 8 (word d.toNat)) else s
  | .mov dst src narrow => return s.put dst (if narrow then zext 32 (s.reg src) else s.reg src)
  | .mov8 r c => return putByte s r c
  | .ext n signed =>
    return s.put 0 (if signed then (if n == 32 then sext 32 a else zext 32 (sext n a)) else zext n a)
  | .mem load vector size r base => s.memOp load vector r (s.reg base) size
  | .mxcsr load =>
    if load then
      let (v,t) ← s.load a 4
      guard (v < 65536)
      return {t with control := word v}
    s.store a 4 s.control.toNat
  | .bin op dst src =>
    let x := s.reg dst
    let y := s.reg src
    let r := match op with
      | 1 => x+y | 9 => x ||| y | 0x21 => x &&& y | 0x29 => x-y | _ => x ^^^ y
    let flags := if op == 0x29 then subFlags x y else if op == 1 then
        {resultFlags r with carry := decide (r < x),overflow := x.msb == y.msb && x.msb != r.msb}
      else resultFlags r
    return {(s.put dst r) with flags}
  | .unary op => return if op == 2 then s.put 0 (~~~a) else {(s.put 0 (-a)) with flags := subFlags 0 a}
  | .shift op =>
    let n := b.toNat%64
    if n == 0 then return s
    let v := if op == 4 then a <<< n else if op == 5 then a >>> n else a.sshiftRight n
    let carry := a.getLsbD (if op == 4 then 64-n else n-1)
    let overflow := if op == 4 then v.msb != carry else op == 5 && a.msb
    return {(s.put 0 v) with flags := {resultFlags v with carry,overflow}}
  | .cqo => return s.put 2 (if a.msb then -1 else 0)
  | .mul =>
    let high := word (a.toNat*b.toNat/2^64)
    return {((s.put 0 (a*b)).put 2 high) with flags := {s.flags with carry := high != 0,overflow := high != 0}}
  | .divide sign => divide s sign
  | .cmp => return {s with flags := subFlags a b}
  | .test => return {s with flags := resultFlags a}
  | .set cc => return putByte s 0 (if condition s.flags cc then 1 else 0)
  | .syscall =>
    let t ← sysEvent env s 0 [7,6,2,10,8,9]
    return (t.put 1 (word s.pc)).put 11 0
  | .ud2 => none

def step (env : Kernel) (rom : ROM) (s : State) : Option State := do
  let (op,n) ← decode (rom s.pc)
  eval env op (s.advance n)

def Decodes (bs : StreamBytes) (i : Instr) : Prop :=
  ∀ tail, decode (bs++tail) = some (i,bs.length)

theorem fetch_exact_X {rom : ROM} {s : State} {bs : StreamBytes} {i : Instr}
    (h : At rom s.pc bs) (d : Decodes bs i) :
    decode (rom s.pc) = some (i,bs.length) := by
  obtain ⟨tail,h⟩ := h
  simpa using (h 0 (by omega)) ▸ d tail

theorem decode_unique_X {bs cs : StreamBytes} {i j : Instr}
    (h : Decodes bs i) (k : Decodes cs j) (e : ∃ u v, bs++u = cs++v) : bs = cs ∧ i = j := by
  obtain ⟨u,v,e⟩ := e
  have r := h u
  rw [e,k] at r
  obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj r)
  exact ⟨List.append_inj_left e b.symm,a.symm⟩

theorem eval_opcode_X (env : Kernel) {rom : ROM} {s : State} {bs : StreamBytes} {i : Instr}
    (h : At rom s.pc bs) (d : Decodes bs i) :
    step env rom s = eval env i (s.advance bs.length) := by
  simp [step,fetch_exact_X h d]

theorem fault_opcode_X (env : Kernel) {rom : ROM} {s : State}
    (h : At rom s.pc [0x0f,0x0b]) : step env rom s = none := by
  rw [eval_opcode_X env h (i := .ud2) (by intro; rfl)]
  rfl
end Dual.X64
