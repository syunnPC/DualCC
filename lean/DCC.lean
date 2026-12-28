-- SPDX-License-Identifier: Apache-2.0
import Machine

namespace Dual

abbrev Result := Except String
def ensure (ok : Bool) (why : String) : Result Unit :=
  if ok then .ok () else .error why

def aligned (n : Nat) := 0 < n && n ≤ 65536 && n == 2^n.log2

theorem aligned_iff (n : Nat) :
    aligned n = true ↔ n ≤ 65536 ∧ ∃ k : Nat, n = 2^k := by
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · exact fun h => ⟨h.1.2,_,h.2⟩
  · rintro ⟨bound,k,rfl⟩
    exact ⟨⟨Nat.two_pow_pos _,bound⟩,by rw [Nat.log2_two_pow]⟩

def roundUp (n k : Nat) := (n + k - 1) / k * k
def residue (n : Int) : Nat := (n % 2^64).toNat

structure Sys where
  x : Nat
  a : Nat
  arity : Nat
  deriving Inhabited

def syscall : String → Option Sys
  | "read" => some ⟨0, 63, 3⟩
  | "write" => some ⟨1, 64, 3⟩
  | "readv" => some ⟨19, 65, 3⟩
  | "writev" => some ⟨20, 66, 3⟩
  | "pread64" => some ⟨17, 67, 4⟩
  | "pwrite64" => some ⟨18, 68, 4⟩
  | "openat" => some ⟨257, 56, 4⟩
  | "close" => some ⟨3, 57, 1⟩
  | "lseek" => some ⟨8, 62, 3⟩
  | "newfstatat" => some ⟨262, 79, 4⟩
  | "fstat" => some ⟨5, 80, 2⟩
  | "statx" => some ⟨332, 291, 5⟩
  | "faccessat" => some ⟨269, 48, 3⟩
  | "faccessat2" => some ⟨439, 439, 4⟩
  | "readlinkat" => some ⟨267, 78, 4⟩
  | "getdents64" => some ⟨217, 61, 3⟩
  | "getcwd" => some ⟨79, 17, 2⟩
  | "chdir" => some ⟨80, 49, 1⟩
  | "mkdirat" => some ⟨258, 34, 3⟩
  | "unlinkat" => some ⟨263, 35, 3⟩
  | "renameat" => some ⟨264, 38, 4⟩
  | "renameat2" => some ⟨316, 276, 5⟩
  | "linkat" => some ⟨265, 37, 5⟩
  | "ftruncate" => some ⟨77, 46, 2⟩
  | "fchmod" => some ⟨91, 52, 2⟩
  | "fsync" => some ⟨74, 82, 1⟩
  | "fdatasync" => some ⟨75, 83, 1⟩
  | "fcntl" => some ⟨72, 25, 3⟩
  | "ioctl" => some ⟨16, 29, 3⟩
  | "dup" => some ⟨32, 23, 1⟩
  | "dup3" => some ⟨292, 24, 3⟩
  | "pipe2" => some ⟨293, 59, 2⟩
  | "ppoll" => some ⟨271, 73, 5⟩
  | "pselect6" => some ⟨270, 72, 6⟩
  | "brk" => some ⟨12, 214, 1⟩
  | "mmap" => some ⟨9, 222, 6⟩
  | "mprotect" => some ⟨10, 226, 3⟩
  | "munmap" => some ⟨11, 215, 2⟩
  | "mremap" => some ⟨25, 216, 5⟩
  | "madvise" => some ⟨28, 233, 3⟩
  | "getrandom" => some ⟨318, 278, 3⟩
  | "clock_gettime" => some ⟨228, 113, 2⟩
  | "clock_getres" => some ⟨229, 114, 2⟩
  | "clock_nanosleep" => some ⟨230, 115, 4⟩
  | "nanosleep" => some ⟨35, 101, 2⟩
  | "gettimeofday" => some ⟨96, 169, 2⟩
  | "getrusage" => some ⟨98, 165, 2⟩
  | "times" => some ⟨100, 153, 1⟩
  | "prlimit64" => some ⟨302, 261, 4⟩
  | "rt_sigaction" => some ⟨13, 134, 4⟩
  | "rt_sigprocmask" => some ⟨14, 135, 4⟩
  | "rt_sigpending" => some ⟨127, 136, 2⟩
  | "rt_sigsuspend" => some ⟨130, 133, 2⟩
  | "rt_sigreturn" => some ⟨15, 139, 0⟩
  | "sigaltstack" => some ⟨131, 132, 2⟩
  | "kill" => some ⟨62, 129, 2⟩
  | "tgkill" => some ⟨234, 131, 3⟩
  | "getpid" => some ⟨39, 172, 0⟩
  | "getppid" => some ⟨110, 173, 0⟩
  | "gettid" => some ⟨186, 178, 0⟩
  | "getuid" => some ⟨102, 174, 0⟩
  | "geteuid" => some ⟨107, 175, 0⟩
  | "getgid" => some ⟨104, 176, 0⟩
  | "getegid" => some ⟨108, 177, 0⟩
  | "clone" => some ⟨56, 220, 5⟩
  | "execve" => some ⟨59, 221, 3⟩
  | "wait4" => some ⟨61, 260, 4⟩
  | "exit" => some ⟨60, 93, 1⟩
  | "exit_group" => some ⟨231, 94, 1⟩
  | "uname" => some ⟨63, 160, 1⟩
  | "futex" => some ⟨202, 98, 6⟩
  | "sched_yield" => some ⟨24, 124, 0⟩
  | _ => none

inductive Ty where
  | i8 | i16 | i32 | i64 | f32 | f64 | ptr | obj (id : Nat)
  deriving BEq, DecidableEq, Inhabited, Repr

def Ty.fp : Ty → Bool | .f32 | .f64 => true | _ => false
def Ty.object : Ty → Bool | .obj _ => true | _ => false
def Ty.int (t : Ty) := !t.fp && !t.object && t != .ptr
def Ty.width : Ty → Nat
  | .i8 => 1 | .i16 => 2 | .i32 | .f32 => 4 | .i64 | .f64 | .ptr => 8 | .obj _ => 0
def Ty.code : Ty → String
  | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64"
  | .f32 => "f32" | .f64 => "f64" | .ptr => "ptr" | .obj _ => "obj"

structure Region where
  size : Nat
  align : Nat
  deriving Inhabited, BEq

structure Field where
  ty : Ty
  off : Nat
  bit : Nat
  width : Nat
  deriving Inhabited, BEq

structure Layout extends Region where
  union : Bool
  fields : List Field
  deriving Inhabited

structure Sig where
  result : Option Ty := none
  params : Array Ty := #[]
  fixed : Nat := 0
  variadic : Bool := false
  deriving Inhabited

structure Fix where
  off : Nat
  sym : Nat
  addend : Nat
  deriving Inhabited

structure Global extends Region where
  id : Nat
  sectionName : String
  init : ByteArray
  fixes : Array Fix
  deriving Inhabited

inductive Tag where
  | const | mov | localAddr | symbol | cast | un | bin | icmp | fbin | fcmp
  | offset | load | store | copy | fill | call | icall | sys
  | vastart | vaarg | vacopy | vaend | env | save | restore | goto | branch
  | switch | ijump | ret | halt | unreachable
  deriving Inhabited, BEq, Repr

structure Ins where
  tag : Tag
  d : Nat := 0
  a : Nat := 0
  b : Nat := 0
  discard : Bool := false
  sub : String := ""
  imm : Nat := 0
  vol : Bool := false
  sig : Nat := 0
  args : Array Nat := #[]
  cases : List (Nat × Nat) := []
  ty : Ty := .i64
  deriving Inhabited, Repr

abbrev Block := Array Ins

structure Func where
  id : Nat
  sig : Nat
  regs : Array Ty
  objects : Array Region
  bindings : Array (Bool × Nat)
  blocks : Array Block := #[]
  deriving Inhabited

structure External where
  id : Nat
  sig : Nat
  contract : Nat
  deriving Inhabited

structure Module where
  win : Bool
  shared : Bool
  entry : Option Nat
  names : Array String := #[]
  layouts : Array Layout := #[]
  sigs : Array Sig := #[]
  globals : Array Global := #[]
  externs : Array External := #[]
  funcs : Array Func := #[]
  deriving Inhabited

def Module.region (m : Module) (t : Ty) : Region :=
  match t with
  | .obj i => (m.layouts[i]?.getD default).toRegion
  | _ => ⟨t.width,t.width⟩

def Module.name (m : Module) (id : Nat) := m.names[id]?.getD ""
def Module.lookup (m : Module) (s : String) := m.names.idxOf s
def Module.external (m : Module) (id : Nat) := m.externs.find? (·.id == id)
def Module.contract (m : Module) (id : Nat) := (m.external id).map (fun e => m.name e.contract)
def Module.imported (m : Module) (id : Nat) :=
  (m.contract id).any fun s => s != "D.start" && s != "D.sigreturn"
def Module.fnSig (m : Module) (id : Nat) : Option Nat :=
  ((m.funcs.find? (·.id == id)).map (·.sig)).orElse fun _ => (m.external id).map (·.sig)
def Module.ref (m : Module) (id k : Nat) :=
  m.globals.any (·.id == id) || (k == 0 && (m.fnSig id).isSome)
def Func.reg (f : Func) (r : Nat) := f.regs[r]?.getD .i8

def Ins.edges (i : Ins) : List Nat :=
  match i.tag with
  | .goto => [i.a]
  | .branch => [i.b,i.d]
  | .save => [i.b]
  | .ijump => i.args.toList
  | .switch => i.b :: i.cases.map Prod.snd
  | _ => []

def Ins.terminal (i : Ins) : Bool :=
  match i.tag with
  | .save | .restore | .goto | .branch | .switch | .ijump | .ret | .halt | .unreachable => true
  | _ => false

def Ins.helper (i : Ins) (f : Func) : Option String :=
  match i.tag with
  | .copy => some "D.memmove"
  | .fill => some "D.memset"
  | .fbin | .fcmp => some ("D." ++ (if i.tag == .fbin then "fp." else "cmp.") ++
      i.sub ++ "." ++ (f.reg i.a).code)
  | .cast => if i.sub != "bits" && ((f.reg i.a).fp || (f.reg i.d).fp) then
      some ("D.fp." ++ i.sub ++ "." ++ (f.reg i.a).code ++ "." ++ (f.reg i.d).code)
    else none
  | _ => none

def legalCast (a d : Ty) (k : String) : Bool :=
  match k with
  | "bits" => a.width == d.width
  | "ptrtoint" => a == .ptr && d.int
  | "inttoptr" => a.int && d == .ptr
  | "fwidth" => a.fp && d.fp && a != d
  | "sitof" | "uitof" => (a == .i32 || a == .i64) && d.fp
  | "ftosi" | "ftoui" => (d == .i32 || d == .i64) && a.fp
  | "trunc" => a.int && d.int && a.width > d.width
  | "sext" | "zext" => a.int && d.int && a.width < d.width
  | _ => false

def compatible (m : Module) : Nat → Ty → Ty → Bool
  | 0, a,b => a == b
  | fuel+1, a,b => a == b || match a,b with
    | .obj j, .obj k =>
      let x := m.layouts[j]?.getD default
      let y := m.layouts[k]?.getD default
      x.toRegion == y.toRegion && x.union == y.union && x.fields.length == y.fields.length &&
        (x.fields.zip y.fields).all fun (l,r) => l.off == r.off && l.bit == r.bit &&
          l.width == r.width && compatible m fuel l.ty r.ty
    | _,_ => false

def matchesSig (m : Module) (s t : Sig) : Bool :=
  let eq := compatible m m.layouts.size
  let res := match s.result,t.result with
    | some a,some b => eq a b
    | none,none => true
    | _,_ => false
  res && ((s.fixed == 0 && s.variadic) || (t.variadic && t.params.isEmpty) ||
    (s.fixed ≤ t.params.size && (s.variadic || s.fixed == t.params.size) &&
    (s.params.toList.take s.fixed |>.zip t.params.toList).all fun (x,y) => eq x y))

def Ins.operands (i : Ins) (m : Module) : List Nat × Option Nat :=
  let dst := some i.d
  match i.tag with
  | .const | .localAddr | .symbol => ([],dst)
  | .mov | .cast | .un | .load | .env | .save => ([i.a],dst)
  | .bin | .icmp | .fbin | .fcmp | .offset => ([i.a,i.b],dst)
  | .copy | .fill => ([i.d,i.a,i.b],none)
  | .store | .vacopy | .restore => ([i.a,i.b],none)
  | .vastart | .vaend | .branch | .switch | .ijump | .halt => ([i.a],none)
  | .goto | .unreachable => ([],none)
  | .ret => (if i.discard then [] else [i.a],none)
  | .sys => (i.args.toList,dst)
  | .vaarg => if i.ty.object then ([i.d,i.a],none) else ([i.a],dst)
  | .call | .icall =>
    let uses := if i.tag == .icall then i.a :: i.args.toList else i.args.toList
    if (m.sigs[i.sig]?.getD default).result.any Ty.object then (i.d :: uses,none)
    else (uses,if i.discard then none else dst)

def Ins.typed (i : Ins) (m : Module) (f : Func) : Bool :=
  let a := f.reg i.a
  let b := f.reg i.b
  let d := f.reg i.d
  let s := m.sigs[f.sig]?.getD default
  let k := i.sub
  let reprTy := fun (t : Ty) => if t.object then Ty.ptr else t
  match i.tag with
  | .const => (d != .ptr || i.imm == 0) && i.imm < 2^(8*d.width)
  | .mov => d == a
  | .localAddr => d == .ptr && f.objects[i.a]?.any (i.imm ≤ ·.size)
  | .symbol => d == .ptr && m.ref i.a i.imm
  | .cast => legalCast a d k
  | .un => d == a && (if a.fp then k == "fneg" else a.int && ["neg","not"].contains k)
  | .bin => a.int && b.int && a == d && (["shl","lshr","ashr"].contains k ||
    (a == b && ["add","sub","mul","udiv","sdiv","urem","srem","and","or","xor"].contains k))
  | .icmp => a == b && !a.fp && d == .i32 && (a != .ptr || !k.startsWith "s") &&
    ["eq","ne","slt","sle","sgt","sge","ult","ule","ugt","uge"].contains k
  | .fbin => a.fp && a == b && a == d && ["add","sub","mul","div"].contains k
  | .fcmp => a.fp && a == b && d == .i32 && ["eq","ne","lt","le","gt","ge","unordered"].contains k
  | .offset => d == .ptr && a == .ptr && b == .i64
  | .load => a == .ptr && aligned i.b
  | .store => a == .ptr && aligned i.imm
  | .copy | .fill => d == .ptr && a == (if i.tag == .copy then Ty.ptr else .i8) && b == .i64
  | .call | .icall =>
    let t := m.sigs[i.sig]?.getD default
    i.sig < m.sigs.size && (if i.tag == .call then
      (m.fnSig i.a).any fun j => matchesSig m (m.sigs[j]?.getD default) t
      else a == .ptr) && t.params.map reprTy == i.args.map f.reg &&
      (if i.discard then !t.result.any Ty.object else t.result.map reprTy == some d)
  | .sys => !m.win && d == .i64 && i.args.all (fun j => f.reg j == .i64) &&
      (syscall k).any fun key => key.arity == i.args.size || i.args.size == 6
  | .vastart => a == .ptr && s.variadic
  | .vaarg => a == .ptr && d == reprTy i.ty && ![Ty.i8,.i16,.f32].contains i.ty
  | .vacopy => a == .ptr && b == .ptr
  | .vaend => a == .ptr
  | .env => a == .i32 && d == .i32 && ["readControl","readFlags","writeControl","writeFlags"].contains k
  | .save => a == .ptr && d == .i32
  | .restore => a == .ptr && b == .i32
  | .goto | .unreachable => true
  | .branch => !a.fp
  | .switch => a.int && (i.cases.map Prod.fst).eraseDups.length == i.cases.length
  | .ijump => a == .ptr && !i.args.isEmpty && i.args.toList.eraseDups.length == i.args.size
  | .ret => s.result.map reprTy == (if i.discard then none else some a)
  | .halt => a == .i32

structure Flow where
  need : Nat := 0
  gen : Nat := 0
  edges : List Nat := []
  deriving Inhabited

def Func.valid (f : Func) (m : Module) : Bool := Id.run do
  let some s := m.sigs[f.sig]? | return false
  if f.blocks.isEmpty || s.fixed != f.bindings.size || s.fixed != s.params.size ||
      f.regs.any Ty.object || !f.objects.all (fun o => o.size > 0 && aligned o.align) ||
      f.bindings.toList.eraseDups.length != s.fixed then return false
  let mut params := 0
  for (binding,t) in f.bindings.zip s.params do
    let (obj,r) := binding
    if obj != t.object then return false
    if obj then
      let some o := f.objects[r]? | return false
      if o.size != (m.region t).size || o.align < (m.region t).align then return false
    else
      if f.regs[r]? != some t then return false
      params := params ||| (1 <<< r)
  let mut flows : Array Flow := #[]
  for block in f.blocks do
    if block.isEmpty then return false
    let mut fl : Flow := {}
    for i in block, j in [:block.size] do
      let (uses,dst) := i.operands m
      if i.terminal != (j+1 == block.size) || !i.typed m f ||
        !i.edges.all (· < f.blocks.size) || !uses.all (· < f.regs.size) ||
        dst.any (· ≥ f.regs.size) then return false
      for r in uses do
        if !fl.gen.testBit r then fl := {fl with need := fl.need ||| (1 <<< r)}
      if let some r := dst then fl := {fl with gen := fl.gen ||| (1 <<< r)}
      if i.terminal then fl := {fl with edges := i.edges}
    flows := flows.push fl
  -- Each path that loses a definition has a simple path losing it as well.
  let mut incoming := (Array.replicate f.blocks.size (none : Option Nat)).setIfInBounds 0 (some params)
  for _ in [:f.blocks.size+1] do
    let mut changed := false
    for fl in flows, j in [:flows.size] do
      if let some v := incoming[j]?.join then
        let out := v ||| fl.gen
        if fl.need &&& v != fl.need then return false
        for k in fl.edges do
          let old := incoming[k]?.join
          let next := some (out &&& old.getD out)
          if old != next then
            incoming := incoming.setIfInBounds k next
            changed := true
    if !changed then return true
  return false

def validContract (win shared : Bool) (name contract : String) :=
  if contract == "D.start" then name == (if shared then "__dualcc_init" else "_start")
  else if contract == "D.sigreturn" then !win && name == "__dualcc_sigreturn"
  else win && contract != ""

theorem dll_contract (win shared : Bool) (name dll : String)
    (start : dll ≠ "D.start") (signal : dll ≠ "D.sigreturn") :
    validContract win shared name dll = true ↔ win = true ∧ dll ≠ "" := by
  simp [validContract,start,signal]

def Module.valid (m : Module) : Bool :=
  let ids := m.funcs.map (·.id) ++ m.externs.map (·.id) ++ m.globals.map (·.id)
  ids.all (· < m.names.size) && ids.toList.eraseDups.length == ids.size &&
  m.sigs.all (fun s => s.fixed ≤ s.params.size && (s.variadic || s.fixed == s.params.size)) &&
  m.globals.all (fun g => g.size > 0 && aligned g.align && (!m.win || g.align ≤ 4096) &&
    ["r","rw","bss"].contains g.sectionName && g.init.size == (if g.sectionName == "bss" then 0 else g.size) &&
    (g.fixes.map (·.off)).toList.eraseDups.length == g.fixes.size &&
    g.fixes.all fun r => g.sectionName == "rw" && g.align ≥ 8 && r.off % 8 == 0 && r.off+8 ≤ g.size &&
      m.ref r.sym r.addend && !m.imported r.sym) &&
  m.externs.all (fun e => e.sig < m.sigs.size && e.contract < m.names.size &&
    validContract m.win m.shared (m.name e.id) (m.name e.contract)) &&
  (if m.shared then m.entry.isNone else m.entry.any fun j => m.contract j == some "D.start") &&
  m.funcs.all (·.valid m)

def WellFormed (m : Module) : Prop := m.valid = true

theorem WellFormed.import_contract {m : Module} (wf : WellFormed m) {e : External} (mem : e ∈ m.externs)
    (start : m.name e.contract ≠ "D.start") (signal : m.name e.contract ≠ "D.sigreturn") :
    m.win = true ∧ m.name e.contract ≠ "" := by
  simp only [WellFormed,Module.valid,Bool.and_eq_true] at wf
  have h := Array.all_eq_true_iff_forall_mem.mp wf.1.1.2 _ mem
  exact (dll_contract m.win m.shared (m.name e.id) _ start signal).mp (Bool.and_eq_true_iff.mp h).2

def check (m : Module) := ensure m.valid "invalid DCC1 types, references or definite assignment"

theorem check_sound {m : Module} (h : check m = .ok ()) : WellFormed m := by
  simp [check,ensure] at h
  exact h

theorem check_complete {m : Module} (h : WellFormed m) : check m = .ok () := by
  simp [check,ensure,show m.valid = true from h]

end Dual
