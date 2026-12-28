-- SPDX-License-Identifier: Apache-2.0
import DCC

namespace Dual

def hex (n v : Nat) : String := Id.run do
  let mut s := ""
  for i in [:n] do
    s := s.push (Nat.digitChar ((v >>> (4*(n-1-i))) % 16))
  return s

def quoted (s : String) := "\"" ++ s ++ "\""
def hex64 (v : Int) := quoted (hex 16 (residue v))

def nibble (c : Char) : Result Nat :=
  if '0' ≤ c && c ≤ '9' then .ok (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then .ok (c.toNat - 87)
  else .error "noncanonical hex digit"

def number (s : String) (n := 16) : Result Nat := do
  ensure (s.length == n) "wrong hex width"
  s.toList.foldlM (fun acc c => do return acc * 16 + (← nibble c)) 0

def byteDigits (b : UInt8) :=
  [Nat.digitChar (b.toNat/16),Nat.digitChar (b.toNat%16)]

def hexBytes (bs : List UInt8) := String.mk (bs.flatMap byteDigits)

def readPairs : List Char → ByteArray → Result ByteArray
  | [],bs => .ok bs
  | [_],_ => .error "odd byte string"
  | hi::lo::rest,bs => do
    let h ← nibble hi
    let l ← nibble lo
    readPairs rest (bs.push (h*16+l).toUInt8)

def unhex (s : String) : Result ByteArray := readPairs s.toList ByteArray.empty

inductive J where
  | str (s : String)
  | num (n : Nat)
  | null
  | bool (v : Bool)
  | arr (xs : List J)
  deriving Inhabited

namespace J

def render : J → String
  | .str s => quoted s
  | .num n => toString n
  | .null => "null"
  | .bool b => toString b
  | .arr xs => "[" ++ String.intercalate "," (xs.map render) ++ "]"

theorem intercalate_more (s t : String) (xs : List String) :
    String.intercalate "," (s::t::xs) = s ++ "," ++ String.intercalate "," (t::xs) := by
  have aux (xs : List String) (a b : String) :
      String.intercalate.go (a++b) "," xs = a ++ String.intercalate.go b "," xs := by
    induction xs generalizing b with
    | nil => rfl
    | cons y ys ih =>
      rw [String.intercalate.go,String.intercalate.go,String.append_assoc a,
        String.append_assoc a,ih]
  exact aux xs (s++",") t

private def sep (xs : List J) := if xs.isEmpty then "" else ","

-- A suspended row records the siblings following the current nested array.
private def renderWork (buf : String) (xs : List J) (rows : List (List J)) : String :=
  match xs, rows with
  | [], [] => buf
  | [], ys::rs => renderWork (buf ++ "]" ++ sep ys) ys rs
  | .arr ys::zs, rs => renderWork (buf ++ "[") ys (zs::rs)
  | .str s::zs, rs => renderWork (buf ++ quoted s ++ sep zs) zs rs
  | .num n::zs, rs => renderWork (buf ++ toString n ++ sep zs) zs rs
  | .null::zs, rs => renderWork (buf ++ "null" ++ sep zs) zs rs
  | .bool v::zs, rs => renderWork (buf ++ toString v ++ sep zs) zs rs
termination_by sizeOf xs + sizeOf rows
decreasing_by all_goals simp <;> omega

def renderTR (j : J) := renderWork "" [j] []

private def body (xs : List J) := String.intercalate "," (xs.map render)
private def suffix : List (List J) → String
  | [] => ""
  | xs::rs => "]" ++ sep xs ++ body xs ++ suffix rs

private theorem body_cons (j : J) (xs : List J) :
    body (j::xs) = render j ++ sep xs ++ body xs := by
  cases xs with
  | nil => simp [body,sep,String.intercalate,String.intercalate.go]
  | cons y ys => simp [body,sep,intercalate_more]

private theorem renderWork_eq (buf : String) (xs : List J) (rows : List (List J)) :
    renderWork buf xs rows = buf ++ body xs ++ suffix rows := by
  have emp : body [] = "" := rfl
  have arr (ys : List J) : render (.arr ys) = "[" ++ body ys ++ "]" := by rw [render]; rfl
  fun_induction renderWork buf xs rows <;>
    rw [renderWork] <;> simp only [*] <;> simp only [body_cons,emp,arr,suffix,String.append_assoc,
      String.append_empty,String.empty_append] <;> try rw [render]

@[csimp] theorem render_eq_tr : @render = @renderTR := by
  funext j
  simp [renderTR,renderWork_eq,body_cons,sep,suffix,show body [] = "" from rfl]

def atom (s : String) : Result J := do
  match s with
  | "true" => return .bool true
  | "false" => return .bool false
  | "null" => return .null
  | _ =>
    if s.startsWith "\"" && s.endsWith "\"" then
      let b := (s.drop 1).dropRight 1
      ensure (b.toList.all fun c => c.isAlphanum || c == '_' || c == '-') "invalid string token"
      return .str b
    let some v := s.toNat? | throw "invalid integer"
    ensure (v < 2^64) "integer overflow"
    return .num v

-- All strings in DCC1 are identifiers or hex, so separators never occur in a string.
structure Scanner where
  stack : List (List J) := []
  row : List J := []
  tok : String := ""

def feed (s : Scanner) (c : Char) : Result Scanner := do
  if c == '[' then return ⟨s.row :: s.stack,[],s.tok⟩
  if c == ']' || c == ',' then
    let row ← if s.tok.isEmpty then pure s.row else do pure ((← atom s.tok) :: s.row)
    if c == ']' then
      let parent :: rest := s.stack | throw "unmatched bracket"
      return ⟨rest,.arr row.reverse :: parent,""⟩
    return ⟨s.stack,row,""⟩
  return {s with tok := s.tok.push c}

def scan (line : String) : Result J := do
  let s ← line.toList.foldlM feed {}
  let [j] := s.row | throw "expected one record"
  ensure (s.stack.isEmpty && s.tok.isEmpty) "unfinished record"
  return j

def parseCanonical (line : String) : Result J :=
  match scan line with
  | .ok j => if render j = line then .ok j else .error "noncanonical JSONL"
  | .error e => .error e

theorem parse_canonical {s : String} {v : J} (h : parseCanonical s = .ok v) : render v = s := by
  unfold parseCanonical at h
  split at h
  · split at h
    · cases h
      assumption
    · contradiction
  · contradiction

def nat : J → Result Nat | .num n => .ok n | _ => .error "expected ID"
def opt : J → Result (Option Nat)
  | .null => .ok none | .num n => .ok (some n) | _ => .error "invalid optional ID"
def ty (count : Nat) : J → Result Ty
  | .str "i8" => .ok .i8 | .str "i16" => .ok .i16 | .str "i32" => .ok .i32
  | .str "i64" => .ok .i64 | .str "ptr" => .ok .ptr
  | .str "f32" => .ok .f32 | .str "f64" => .ok .f64
  | .arr [.str "obj",.num id] => if id < count then .ok (.obj id) else .error "invalid layout ID"
  | _ => .error "unknown type"

def instruction (m : Module) (f : Func) : List J → Result Ins
  | [.str "const",.num d,.str s] => do
    return {tag := .const, d, imm := ← number s (2*(f.reg d).width)}
  | [.str "mov",.num d,.num a] => .ok {tag := .mov,d,a}
  | [.str "local",.num d,.num a,.str k] => do return {tag := .localAddr,d,a,imm := ← number k}
  | [.str "symbol",.num d,.num a,.str k] => do return {tag := .symbol,d,a,imm := ← number k}
  | [.str "cast",.str sub,.num d,.num a] => .ok {tag := .cast,sub,d,a}
  | [.str "un",.str sub,.num d,.num a] => .ok {tag := .un,sub,d,a}
  | [.str "bin",.str sub,.num d,.num a,.num b] => .ok {tag := .bin,sub,d,a,b}
  | [.str "icmp",.str sub,.num d,.num a,.num b] => .ok {tag := .icmp,sub,d,a,b}
  | [.str "fbin",.str sub,.num d,.num a,.num b] => .ok {tag := .fbin,sub,d,a,b}
  | [.str "fcmp",.str sub,.num d,.num a,.num b] => .ok {tag := .fcmp,sub,d,a,b}
  | [.str "offset",.num d,.num a,.num b] => .ok {tag := .offset,d,a,b}
  | [.str "load",.num d,.num a,.num b,.bool vol] => .ok {tag := .load,d,a,b,vol}
  | [.str "store",.num a,.num b,.num imm,.bool vol] => .ok {tag := .store,a,b,imm,vol}
  | [.str "copy",.num d,.num a,.num b] => .ok {tag := .copy,d,a,b}
  | [.str "fill",.num d,.num a,.num b] => .ok {tag := .fill,d,a,b}
  | [.str op,r,.num sig,.num a,.arr xs] => do
    ensure (op == "call" || op == "icall") "bad call"
    let dst ← r.opt
    return {tag := if op == "call" then .call else .icall, sig,a,d := dst.getD 0, discard := dst.isNone, args := (← xs.mapM nat).toArray}
  | [.str "sys",.num d,.str sub,.arr xs] => do
    return {tag := .sys,d,sub,args := (← xs.mapM nat).toArray}
  | [.str "vastart",.num a] => .ok {tag := .vastart,a}
  | [.str "vaarg",.num d,.num a,t] => do return {tag := .vaarg,d,a,ty := ← ty m.layouts.size t}
  | [.str "vacopy",.num a,.num b] => .ok {tag := .vacopy,a,b}
  | [.str "vaend",.num a] => .ok {tag := .vaend,a}
  | [.str "env",.str sub,.num d,.num a] => .ok {tag := .env,sub,d,a}
  | [.str "save",.num d,.num a,.num b] => .ok {tag := .save,d,a,b}
  | [.str "restore",.num a,.num b] => .ok {tag := .restore,a,b}
  | [.str "goto",.num a] => .ok {tag := .goto,a}
  | [.str "if",.num a,.num b,.num d] => .ok {tag := .branch,a,b,d}
  | [.str "switch",.num a,.num b,.arr xs] => do
    let cases ← xs.mapM fun
      | .arr [.str s,.num j] => do pure (← number s (2*(f.reg a).width),j)
      | _ => throw "bad switch edge"
    return {tag := .switch,a,b,cases}
  | [.str "ijump",.num a,.arr xs] => do return {tag := .ijump,a,args := (← xs.mapM nat).toArray}
  | [.str "ret",r] => do
    let v ← r.opt
    return {tag := .ret,a := v.getD 0,discard := v.isNone}
  | [.str "halt",.num a] => .ok {tag := .halt,a}
  | [.str "unreachable"] => .ok {tag := .unreachable}
  | _ => .error "invalid operand schema"

def layout (m : Module) (kind : String) (size align : Nat) (fields : List J) : Result Layout := do
  ensure (["struct","union"].contains kind && aligned align && size > 0 && size % align == 0)
    "invalid aggregate"
  let mut fs := #[]
  let mut last := 0
  let mut unit := 0
  let mut used := 0
  for field in fields do
    let .arr [t,.num off,.num bit,.num width] := field | throw "invalid field"
    let typ ← ty m.layouts.size t
    let len := (m.region typ).size
    ensure (off + len ≤ size && (if kind == "union" then off == 0 else
      off ≥ last || (width > 0 && used > 0 && off == unit && bit ≥ used)) &&
      (if width == 0 then bit == 0 else typ.int && bit + width ≤ len*8)) "field range"
    last := off + len
    used := bit + width
    unit := off
    fs := fs.push (Field.mk typ off bit width)
  return {size,align,union := kind == "union",fields := fs.toList}

def region : J → Result Region
  | .arr [.num size,.num a] => .ok ⟨size,a⟩
  | _ => .error "invalid local"

def binding : J → Result (Bool × Nat)
  | .arr [.str "reg",.num r] => .ok (false,r)
  | .arr [.str "obj",.num o] => .ok (true,o)
  | _ => .error "invalid binding"

def fixup : J → Result Fix
  | .arr [.num off,.num sym,.str a] => do return ⟨off,sym,← number a⟩
  | _ => .error "invalid fixup"

end J

def decodeIR (rows : List J) : Result Module := do
  let header :: rest := rows | throw "empty IR"
  let .arr [.str "dcc-ir",.num 1,.str os,.str kind,.str "lp64",entry] := header
    | throw "invalid DCC1 header"
  ensure (["linux","windows"].contains os && ["exe","shared"].contains kind) "invalid target"
  let mut m : Module := {win := os == "windows", shared := kind == "shared", entry := ← entry.opt}
  let mut stage := 0
  let mut fn : Option Func := none
  let mut names : Std.HashSet String := {}
  let mut lineNo := 1
  for line in rest do
    ensure (stage != 7) "input after footer"
    let .arr row := line | throw "invalid IR record"
    let n := m.layouts.size
    if let some f := fn then
      match row with
      | [.str "block",.num id] =>
        ensure (id == f.blocks.size) "block ordering"
        fn := some {f with blocks := f.blocks.push #[]}
      | .str "i" :: .num id :: args =>
        let some block := f.blocks.back? | throw "missing block"
        ensure (id == block.size) "instruction ordering"
        let i ← J.instruction m f args
        fn := some {f with blocks := f.blocks.pop.push (block.push i)}
      | [.str "endfn"] =>
        m := {m with funcs := m.funcs.push f}
        fn := none
      | _ => throw "unexpected function record"
    else
      match row with
      | [.str "name",.num id,.str s] =>
        ensure (stage == 0 && id == m.names.size) "name ordering"
        let some name := String.fromUTF8? (← unhex s) | throw "invalid name encoding"
        ensure (!name.isEmpty && !name.contains '\x00' && !names.contains name) "duplicate or malformed name"
        names := names.insert name
        m := {m with names := m.names.push name}
      | [.str "layout",.num id,.str k,.num z,.num a,.arr fs] =>
        ensure (stage ≤ 1 && id == n) "layout ordering"
        stage := 1
        m := {m with layouts := m.layouts.push (← J.layout m k z a fs)}
      | [.str "sig",.num id,r,.arr ps,.num fixed,.bool variadic] =>
        ensure (stage ≤ 2 && id == m.sigs.size) "signature ordering"
        stage := 2
        let result ← match r with | .null => pure none | t => some <$> t.ty n
        m := {m with sigs := m.sigs.push ⟨result,(← ps.mapM (J.ty n)).toArray,fixed,variadic⟩}
      | [.str "global",.num id,.str sec,.num size,.num a,.str init,.arr rs] =>
        ensure (stage ≤ 3 && m.globals.back?.all (·.id < id)) "global ordering"
        stage := 3
        m := {m with globals := m.globals.push ⟨⟨size,a⟩,id,sec,← unhex init,(← rs.mapM J.fixup).toArray⟩}
      | [.str "extern",.num id,.num sig,.num contract] =>
        ensure (stage ≤ 4 && m.externs.back?.all (·.id < id)) "external ordering"
        stage := 4
        m := {m with externs := m.externs.push ⟨id,sig,contract⟩}
      | [.str "fn",.num id,.num sig,.arr regs,.arr objs,.arr params] =>
        ensure (stage ≤ 5 && m.funcs.back?.all (·.id < id)) "function ordering"
        stage := 5
        fn := some {id,sig,regs := (← regs.mapM (J.ty n)).toArray, objects := (← objs.mapM J.region).toArray,bindings := (← params.mapM J.binding).toArray}
      | [.str "end",.num count] =>
        ensure (lineNo == count) "record count"
        stage := 7
      | _ => throw s!"unexpected IR row {lineNo+1}"
    lineNo := lineNo+1
  ensure (stage == 7) "missing footer"
  return m

def readLines : List Char → String → List String → Result (List String)
  | [],buf,acc => if buf.isEmpty then .ok acc.reverse else .error "missing final LF"
  | c::cs,buf,acc =>
    if c == '\n' then readLines cs "" (buf::acc) else readLines cs (buf.push c) acc

def printIR (rows : List J) := String.join (rows.map fun j => j.render ++ "\n")

def parseIR (input : String) : Result Module := do
  let lines ← readLines input.toList "" []
  decodeIR (← lines.mapM J.parseCanonical)
end Dual

namespace Dual

def checkPlanRow : J → Result Unit
  | .arr [.str a,.num _,.str off,.str b,.num _,.str pos,.num n,.str "none"] => do
    let kinds := ["reg","obj","gp","vec","fp","sp","imm"]
    ensure (kinds.contains a && kinds.contains b && n > 0) "invalid plan location"
    let _ ← number off
    let _ ← number pos
  | _ => .error "invalid plan row"

-- The fixed packet grammar permits one pass over the common record without
-- constructing a JSON tree for every four or eight bytes of machine code.
def readPacket (line : String) (pc stop : Nat) : Result ByteArray := do
  let ["[","packet",",",rva,",",fam,",",data,"]"] := line.splitOn "\""
    | throw "invalid packet row"
  ensure ((← number rva) == pc) "invalid packet RVA"
  let bs ← unhex data
  let size := bs.size
  let shape := match fam with
    | "X" => (size == 4 && bs[3]? == some 0x90) ||
        (size == 8 && (bs.extract 0 5).data == #[0x90,0x90,0x90,0xf2,0x0f] && bs[7]? == some 0x90)
    | "A" => size == 8 && (bs.extract 0 4).data == #[0x90,0x44,0x8d,0x90]
    | "P" => data == "4c8d1d9090909090"
    | "C" => data == "90ff5590"
    | _ => false
  ensure (shape && pc+size ≤ stop) "invalid packet shape or extent"
  return bs

def lowerHeader (head : String) : Result Nat := do
  let .arr [.str "dcc-lower",.num 1,.str os,.str kind,.str "lp64",.str base] ← J.parseCanonical head
    | throw "invalid lowering header"
  ensure (["linux","windows"].contains os && ["exe","shared"].contains kind) "invalid lowering target"
  number base

structure LowerCursor where
  pc : Nat
  stop : Nat
  stage : Nat := 0
  count : Nat := 1

def lowerControl (c : LowerCursor) (line : String) : Result LowerCursor := do
  let pc := c.pc
  let n := c.count
  let mut stage := c.stage
  let mut stop := c.stop
  let .arr row ← J.parseCanonical line | throw "invalid lowering record"
  match row with
  | [.str "sym",.num _,.str rva,.num size] =>
    ensure (stage == 0 && size > 0) "invalid symbol order or size"
    let _ ← number rva
  | [.str "label",.num _,.num _,.str rva] =>
    ensure (stage ≤ 1) "invalid label order"
    let _ ← number rva
    stage := 1
  | [.str "plan",.num _,b,i,.str isa,.arr rows] =>
    ensure ((stage ≤ 2 && isa == "amd64") || (stage == 3 && isa == "arm64")) "invalid ABI plan order"
    let _ ← b.opt
    let _ ← i.opt
    for r in rows do checkPlanRow r
    stage := if isa == "amd64" then 3 else 2
  | [.str "group",.num _,b,i,.str role,.str rva,.num size,.arr edges] =>
    ensure (stage ≤ 2 && ["entry","body","return","resume"].contains role) "invalid group"
    let _ ← b.opt
    let _ ← i.opt
    ensure ((← number rva) == pc && pc%4 == 0 && size%4 == 0 && pc+size < 2^64) "invalid group range"
    for edge in edges do
      let .str s := edge | throw "invalid edge"
      let _ ← number s
    stop := pc+size
    stage := 2
  | [.str "end",.num count] =>
    ensure (stage == 2 && n == count) "invalid lowering footer"
    stage := 4
  | _ => throw "unexpected lowering row"
  return ⟨pc,stop,stage,n+1⟩

def readTail : List String → LowerCursor → ByteArray → Result ByteArray
  | [],_,_ => .error "incomplete lowering"
  | line::lines,c,bs =>
    if c.stage == 4 then
      if line.isEmpty && lines.isEmpty then .ok bs else .error "lowering data after end"
    else if c.pc < c.stop then
      match readPacket line c.pc c.stop with
      | .error e => .error e
      | .ok packet =>
        readTail lines {c with pc := c.pc+packet.size, count := c.count+1} (bs ++ packet)
    else
      match lowerControl c line with
      | .error e => .error e
      | .ok next => readTail lines next bs

def readLower (input : String) : Result ByteArray := do
  let head :: rest := input.splitOn "\n" | throw "empty lowering"
  let start ← lowerHeader head
  readTail rest {pc := start, stop := start} ByteArray.empty

end Dual
