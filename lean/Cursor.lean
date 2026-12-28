-- SPDX-License-Identifier: Apache-2.0
import ABI

namespace Dual

inductive Scalar where
  | add | sub | mul | band | bor | bxor | shl | lshr | ashr | neg | inv

def Scalar.name : Scalar → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .band => "and"
  | .bor => "or" | .bxor => "xor" | .shl => "shl" | .lshr => "lshr"
  | .ashr => "ashr" | .neg => "neg" | .inv => "not"

def Scalar.value (op : Scalar) (x y : W) : W :=
  match op with
  | .add => x+y | .sub => x-y | .mul => x*y | .band => x &&& y
  | .bor => x ||| y | .bxor => x ^^^ y | .shl => x <<< (y.toNat%64)
  | .lshr => x >>> (y.toNat%64) | .ashr => x.sshiftRight (y.toNat%64)
  | .neg => -x | .inv => ~~~x

def Scalar.unary : Scalar → Bool | .neg | .inv => true | _ => false

inductive CellOp where
  | scalar (op : Scalar)
  | eq | sle

def CellOp.name : CellOp → String
  | .scalar op => op.name
  | .eq => "eq"
  | .sle => "sle"

def CellOp.eval (op : CellOp) (x y : W) : W :=
  match op with
  | .scalar k => k.value x y
  | .eq => if x == y then 1 else 0
  | .sle => if x.toInt ≤ y.toInt then 1 else 0

def blit (m : Memory) (dst src n : Nat) : Memory := fun j =>
  if dst ≤ j ∧ j < dst+n then m (src+(j-dst)) else m j

def firstStack (cur : Cursor) :=
  if cur.win && !cur.arm && cur.gp < 4 then 8*cur.gp else cur.stack

def packedOffsets (cur : Cursor) :=
  let lo := (8*((cur.gp : Int)-cur.count)) % 2^32
  let hi := (16*((cur.fp : Int)-8)) % 2^32
  lo + hi*2^32

def cursorFrame (m : Module) (f : Func) : Frame :=
  let sig := m.sigs[f.sig]?.getD default
  ⟨f,#[],0,plan m sig false,plan m sig true,false⟩

def cell (fp : W) (d : Int) := fp + word (residue d)

inductive UnaryCell where
  | move | neg | signed32

def UnaryCell.apply (op : UnaryCell) (x : W) : W :=
  match op with
  | .move => x
  | .neg => -x
  | .signed32 => sext 32 x

-- Integer expressions act on 64-bit temporaries. A copy transfers a whole
-- byte range in one operation, even when the encoding needs many packets.
inductive CursorAction where
  | lit (d n : Int)
  | bin (d : Int) (op : CellOp) (e f : Int)
  | unary (d : Int) (op : UnaryCell) (e : Int)
  | copy (d : Int) (di : Bool) (off e : Int) (si : Bool) (delta : Int) (n : Nat)

namespace CursorAction

def get (fp : W) (m : Memory) (d : Int) :=
  word ((readLE m (cell fp d).toNat 8).getD 0)

def get32 (fp : W) (m : Memory) (d : Int) :=
  word ((readLE m (cell fp d).toNat 4).getD 0)

def base (fp : W) (m : Memory) (d : Int) (ind : Bool) :=
  if ind then get fp m d else cell fp d

def put (fp : W) (m : Memory) (d : Int) (x : W) :=
  writeLE m (cell fp d).toNat 8 x.toNat

def eval (fp : W) (m : Memory) : CursorAction → Memory
  | .lit d n => put fp m d (word (residue n))
  | .bin d op e f => put fp m d (op.eval (get fp m e) (get fp m f))
  | .unary d .signed32 e => put fp m d (sext 32 (get32 fp m e))
  | .unary d op e => put fp m d (op.apply (get fp m e))
  | .copy d di off e si delta n =>
    blit m (cell (base fp m d di) off).toNat (cell (base fp m e si) delta).toNat n

def immCell (d : Int) (op : CellOp) (e n : Int) : List CursorAction :=
  [.lit (-104) n,.bin d op e (-104)]

def binList (d : Int) (op : CellOp) (e f : Int) := [bin d op e f]
def litList (d n : Int) := [lit d n]
def copyList (d : Int) (di : Bool) (off e : Int) (si : Bool) (delta : Int) (n : Nat) :=
  [copy d di off e si delta n]

def selectAddress : List CursorAction :=
  binList (-72) (.scalar .band) (-72) (-48) ++ immCell (-80) (.scalar .bxor) (-48) (-1) ++
  binList (-80) (.scalar .band) (-80) (-64) ++ binList (-72) (.scalar .bor) (-72) (-80)

def negateMask : List CursorAction := [.unary (-48) .neg (-48)]

def program (m : Module) (s : Cursor) (i : Ins) : List CursorAction :=
  let p := slot i.a
  let t := i.ty
  let (init,arg) := classify m {win := s.win,arm := s.arm,variadic := true} t
  let home := s.win && !s.arm
  let stack := home || arg.lanes.head?.any (·.bank == .stack)
  let size := (m.region t).size
  let n := if arg.indirect then 8 else size
  let align : Int := if !arg.indirect && (m.region t).align > 8 && !home then 16 else 8
  let delta : List (Int × Int × Int) := [(-32,init.gp*8,24),(-40,init.fp*16,28)]
  let split := s.win && s.arm && arg.lanes.length == 2
  let lanes := if stack then [arg.lanes.headD default] else arg.lanes
  let load := ([0,8,16,24,28].flatMap fun j : Int =>
    let d := if j == 28 then -40 else -8-j
    copyList d false 0 p true j (if j < 24 then 8 else 4) ++
      if j < 24 then [] else [.unary d .signed32 d])
  let choose := immCell (-56) (.scalar .add) (-8) (align-1) ++ immCell (-56) (.scalar .band) (-56) (-align) ++
    (if align == 16 && init.gp != 0 then immCell (-32) (.scalar .add) (-32) 15 ++ immCell (-32) (.scalar .band) (-32) (-16) else []) ++
    litList (-48) (if stack then 0 else 1) ++
    (delta.flatMap fun (d,step,_) => if step == 0 then [] else
      immCell (-88) .sle d (-step) ++ binList (-48) (.scalar .band) (-48) (-88)) ++ negateMask ++
    (if split then immCell (-48) .sle (-32) (-8) ++ negateMask else []) ++
    (if t.object then [] else litList (slot i.d) 0)
  let copy := lanes.zipIdx.flatMap fun (q,j) =>
    let off := if stack then 0 else q.off
    let fp := q.bank == .vec
    (if split && j != 0 then immCell (-48) .sle (-32) (-16) ++ negateMask else []) ++
    immCell (-64) (.scalar .add) (-56) (if split then 0 else off) ++
    (if stack then [.unary (-72) .move (-64)] else
      binList (-72) (.scalar .add) (if fp then -24 else -16) (if fp then -40 else -32) ++
      immCell (-72) (.scalar .add) (-72) (q.idx * (if fp then 16 else 8)) ++ selectAddress) ++
    (if arg.indirect then copyList (-72) false 0 (-72) true 0 8 else []) ++
    copyList (slot i.d) t.object off (-72) true 0 (if stack || arg.indirect then size else q.size) ++
    (if split then immCell (-80) (.scalar .bxor) (-48) (-1) ++ immCell (-80) (.scalar .band) (-80) 8 ++
      binList (-56) (.scalar .add) (-56) (-80) else [])
  let update := (if split then [.unary (-72) .move (-56)] else
      immCell (-64) (.scalar .add) (-56) (roundUp n 8) ++ [.unary (-72) .move (-8)] ++ selectAddress) ++
    copyList p true 0 (-72) false 0 8 ++
    (delta.flatMap fun (d,step,off) => if step == 0 || home then [] else
      immCell (-72) (.scalar .add) d step ++ (if s.arm then litList (-64) 0 else [.unary (-64) .move d]) ++
      selectAddress ++ copyList p true off (-72) false 0 4)
  load ++ choose ++ copy ++ update

end CursorAction
end Dual
