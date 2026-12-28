-- SPDX-License-Identifier: Apache-2.0
import Effects
import IR

namespace Dual

-- A block can be replaced as it is split. Register types are append-only,
-- and both fresh indices remain above the entire source namespace.
structure Growing (f : Func) where
  regs : Array Ty
  blocks : Array Block
  counts : f.regs.size ≤ regs.size ∧ f.blocks.size ≤ blocks.size
  original : ∀ j < f.regs.size, regs[j]? = f.regs[j]?

def Growing.extend {f : Func} (s : Growing f) (ts : Array Ty) : Growing f :=
  ⟨s.regs ++ ts,s.blocks,⟨by rw [Array.size_append]; have := s.counts.1; omega,s.counts.2⟩,
    fun j hj => by rw [Array.getElem?_append_left (Nat.lt_of_lt_of_le hj s.counts.1),s.original _ hj]⟩

def Growing.finish {f : Func} (s : Growing f) (id : Nat) (b : Block) (split : Bool) : Growing f :=
  let bs := s.blocks.setIfInBounds id b
  ⟨s.regs,if split then bs.push #[] else bs,
    ⟨s.counts.1,by have := s.counts.2; cases split <;> simp [bs] <;> omega⟩,s.original⟩

theorem Growing.fresh {f : Func} (s : Growing f) (r b : Nat) (hr : r < f.regs.size)
    (hb : b < f.blocks.size) : r < s.regs.size ∧ b < s.blocks.size :=
  ⟨Nat.lt_of_lt_of_le hr s.counts.1,Nat.lt_of_lt_of_le hb s.counts.2⟩

def normalizeState (f : Func) : Growing f := Id.run do
  let mut st : Growing f := ⟨f.regs,f.blocks,⟨Nat.le_refl _,Nat.le_refl _⟩,fun _ _ => rfl⟩
  for input in f.blocks, j in [:f.blocks.size] do
    let mut id := j
    let mut b := #[]
    for i in input do
      if i.tag == .switch then
        for (v,label) in i.cases.mergeSort (fun x y => x.1 ≤ y.1) do
          let key := st.regs.size
          let next := st.blocks.size
          st := st.extend #[f.reg i.a,.i32]
          b := b.push {tag := .const,d := key,imm := v}
          b := b.push {tag := .icmp,sub := "eq",d := key+1,a := i.a,b := key}
          b := b.push {tag := .branch,d := next,a := key+1,b := label}
          st := st.finish id b true
          b := #[]
          id := next
        b := b.push {tag := .goto,a := i.b}
      else if i.tag == .un && i.sub == "fneg" then
        let t := if f.reg i.a == .f32 then Ty.i32 else .i64
        let r := st.regs.size
        st := st.extend #[t,t,t]
        b := b.push {tag := .cast,sub := "bits",d := r,a := i.a}
        b := b.push {tag := .const,d := r+1,imm := 2^(8*t.width-1)}
        b := b.push {tag := .bin,sub := "xor",d := r+2,a := r,b := r+1}
        b := b.push {tag := .cast,sub := "bits",d := i.d,a := r+2}
      else b := b.push i
    st := st.finish id b false
  return st

def normalize (f : Func) : Func :=
  let st := normalizeState f
  {f with regs := st.regs,blocks := st.blocks}

theorem normalize_fresh (f : Func) :
    f.regs.size ≤ (normalize f).regs.size ∧ f.blocks.size ≤ (normalize f).blocks.size ∧
      ∀ r < f.regs.size, (normalize f).reg r = f.reg r :=
  ⟨(normalizeState f).counts.1,(normalizeState f).counts.2,fun r hr =>
    congrArg (fun x => Option.getD x Ty.i8) ((normalizeState f).original r hr)⟩

def frameless (f : Func) :=
  f.bindings.isEmpty && f.objects.isEmpty && f.blocks.size == 1 &&
  match (f.blocks[0]?.getD #[]).toList with
  | [i] => i.tag == .ret && i.discard
  | [i,j] => i.tag == .const && j.tag == .ret && !j.discard && j.a == i.d && !(f.reg i.d).fp
  | _ => false

def expandCall (m : Module) (f : Func) (i : Ins) : Result Ins := do
  let some key := i.helper f | return i
  let id := m.lookup key
  let some target := m.funcs.find? (·.id == id) | throw s!"missing helper {key}"
  let mem := i.tag == .copy || i.tag == .fill
  let args := if mem then #[i.d,i.a,i.b] else if i.tag == .cast then #[i.a] else #[i.a,i.b]
  let some sig := m.sigs[target.sig]? | throw "missing helper signature"
  let scalar := fun t : Ty => if t == .f32 then Ty.i32 else if t == .f64 then .i64 else t
  ensure (sig.params == args.map (fun r => scalar (f.reg r)) &&
    sig.result == (if mem then none else some (scalar (f.reg i.d)))) "invalid helper signature"
  return {tag := .call,a := id,d := i.d,discard := mem,sig := target.sig,args}

structure Call where
  i : Ins
  x : Plan
  a : Plan
  deriving Inhabited

structure Prepared where
  fr : Frame
  calls : Array (Array (Option Call))
  deriving Inhabited

-- FP and the low end of a large reservation are both 16-byte aligned.
def localDepth (d : Nat) (o : Region) :=
  if o.align > 16 then roundUp (d + o.size + (o.align - 16)) 16
  else roundUp (d + o.size) o.align

def prepare (m : Module) (input : Func) : Result Prepared := do
  let f := normalize input
  let mut d := 320+16*f.regs.size
  let mut out := if m.win then 32 else 0
  let mut offsets := #[]
  for o in f.objects do
    d := localDepth d o
    offsets := offsets.push (-(d : Int))
  d := roundUp d 16
  let mut calls := #[]
  for b in f.blocks do
    let mut sites := #[]
    for i in b do
      let c ← expandCall m f i
      if c.tag == .call || c.tag == .icall then
        let some sig := m.sigs[c.sig]? | throw "invalid call signature"
        let x := plan m sig false d
        let a := plan m sig true x.depth
        d := a.depth
        out := max out (max x.cur.stack a.cur.stack)
        sites := sites.push (some (Call.mk c x a))
      else sites := sites.push none
    calls := calls.push sites
  let depth := roundUp (d+out) 16
  ensure (depth < 2^64) "frame overflow"
  let some sig := m.sigs[f.sig]? | throw "invalid function signature"
  return ⟨⟨f,offsets,depth,plan m sig false,plan m sig true,m.win && frameless f⟩,calls⟩

structure Config where
  biased : Bool
  nameLen : Nat
  extent : Nat
  deriving Inhabited, BEq, DecidableEq

def Module.start (m : Module) := m.externs.find? fun e => m.name e.contract == "D.start"
def Module.page (m : Module) := if m.win then 4096 else 65536
def Module.relocs (m : Module) := m.globals.foldl (fun n g => n+g.fixes.size) 0
def Module.exports (m : Module) :=
  if !m.shared then #[] else (Array.range m.names.size).filter fun id =>
    let name := m.name id
    !name.startsWith "." && !name.startsWith "D." &&
      (m.globals.any (·.id == id) || m.funcs.any (·.id == id))

inductive Target where
  | sym (id : Nat) (addend : Nat := 0)
  | label (block : Nat)
  | fixup (off : Nat)
  | base
  | resume
  deriving Inhabited, Repr

inductive Frag where
  | fixed (code : Code)
  | addr (target : Target)
  deriving Inhabited

def Frag.size : Frag → Nat | .fixed ps => codeLen ps | .addr _ => 128

structure Group where
  fn : Nat
  block : Option Nat := none
  idx : Option Nat := none
  role : String := "body"
  plans : Option (List String × List String) := none
  edges : List Target := []
  frags : List Frag := []
  delta : Option Nat := none
  deriving Inhabited

def Group.size (g : Group) := g.frags.foldl (fun n z => n+z.size) 0

def exitValue (m : Module) : List Frag :=
  if m.win then [.fixed (writeSlot (-8)),.addr (.sym (m.lookup "ExitProcess")),
    .fixed (memAddr ++ access 8 false ++ fromV ++ stageCall ++ readSlot (-8) ++
      [x86 0x4889c1] ++ invoke ++ trap)]
  else [.fixed ([x86 0x4889c7] ++ doSys 231 94 false ++ trap)]

def relocate (n : Nat) : List Frag :=
  [.addr .base,.fixed (toV ++ writeSlot (-8))] ++
  (List.range n).flatMap fun j =>
    ([0,1].flatMap fun z =>
      [Frag.addr (.fixup (16*j+8*z)), .fixed (memAddr ++ access 8 false ++ writeSlot (-16) ++
        two (-8) (-16) ++ alu "add" ++ writeSlot (if z == 0 then -24 else -32))]) ++
    [.fixed (transfer (-32) ++ readSlot (-24) ++ fromV ++ memAddr ++ access 8 true)]

def startup (m : Module) (config : Config) (leaf : Bool) : Result (List Frag) := do
  let crt := m.lookup "__dualcc_crt_start"
  let hasCRT := m.funcs.any (·.id == crt)
  let target := if hasCRT then crt else m.lookup "main"
  if !m.shared then ensure (m.funcs.any (·.id == target)) "no entry function"
  if leaf && !hasCRT && !m.shared then return [.addr (.sym target),.fixed jump]
  let head := [Frag.fixed ((if !m.win && !m.shared then [x86 0x55] else []) ++ prolog 352)] ++
    (if !m.win && config.biased then relocate m.relocs else [])
  if m.shared then return head ++ [.fixed epilog]
  let args := if m.win then constant 0 ++ [x86 0x4889c1,x86 0x4889c2,arm 0xaa0003e1]
    else if hasCRT then frame 16 ++ toV ++ [x86 0x4889c7]
    else frame 24 ++ toV ++ [x86 0x4889c6,arm 0xaa0003e1] ++ readSlot 16 ++ [x86 0x4889c7,x86 0x31c0]
  return head ++ [.addr (.sym target),.fixed (stageCall ++ args ++ invoke)] ++ exitValue m

def callCode (m : Module) (fr : Frame) (c : Call) : List Frag :=
  let i := c.i
  let target := if i.tag == .icall then [Frag.fixed (ptrReg i.a)] else
    [.addr (.sym i.a)] ++ (if m.imported i.a then [.fixed (memAddr ++ access 8 false ++ fromV)] else [])
  target ++ [.fixed (stageCall ++ outgoing fr.depth c.x i ++ outgoing fr.depth c.a i ++
    registers c.x i ++ registers c.a i ++ invoke ++
    resultTransfer m c.a i.d i.discard false ++ resultTransfer m c.x i.d i.discard false)]

def jumpTo (l : Nat) : List Frag := [.addr (.label l),.fixed jump]

def checkedDelta (f : Func) (b : Block) (i : Ins) : Result Nat := do
  let _ :: add :: delta :: base :: _ := b.toList.reverse | throw "ijump lacks provenance"
  ensure (base.tag == .symbol && base.a == f.id && base.imm == 0 && delta.tag == .const &&
    add.tag == .offset && add.a == base.d && add.b == delta.d && i.a == add.d) "invalid ijump origin"
  return delta.imm

def signedOperands (compare : Bool) (name : String) :=
  name == "ashr" || name == "sdiv" || name == "srem" || (compare && ["slt","sle","sgt","sge"].contains name)

def select (m : Module) (fr : Frame) (b : Block) (j k : Nat) (i : Ins) (call : Option Call) :
    Result (List Group) := do
  let f := fr.f
  let g : Group := {fn := f.id,block := some j,idx := some k,edges := i.edges.map Target.label}
  let fixed := fun ps => [{g with frags := [.fixed ps]}]
  let put := fun ps => fixed (ps ++ writeReg f i.d)
  let a := i.a
  let d := i.d
  let w := (f.reg a).width
  if let some c := call then
    let edges := if c.i.tag == .call && (m.external c.i.a).isNone then [Target.sym c.i.a] else []
    let rows := (planRows f c.x (some c.i),planRows f c.a (some c.i))
    return [{g with frags := callCode m fr c,plans := some rows,edges}]
  if fr.leaf && i.tag == .const then return fixed (constant i.imm ++ norm (f.reg d).width false)
  match i.tag with
  | .const => return put (constant i.imm)
  | .mov => return put (readReg a)
  | .localAddr => return put (localCode (fr.offsets[a]?.getD 0) (f.localAlign a) i.imm)
  | .symbol =>
    let load := if m.imported a then memAddr ++ access 8 false else toV
    return [{g with frags := [.addr (.sym a i.imm),.fixed (load ++ writeReg f d)]}]
  | .cast => return put (readReg a ++ if i.sub == "sext" then norm w true else [])
  | .un => return put (readReg a ++ alu i.sub)
  | .bin | .icmp | .offset =>
    let op := if i.tag == .offset then "add" else i.sub
    let sign := signedOperands (i.tag == .icmp) op
    return put (two (slot a) (slot i.b) w sign (op == "ashr") ++ if i.tag == .icmp then cmp op else alu op)
  | .load => return put (ptrReg a ++ memAddr ++ access (f.reg d).width false)
  | .store => return fixed (transfer (slot i.b) ++ ptrReg a ++ memAddr ++ access (f.reg i.b).width true)
  | .sys =>
    let some key := syscall i.sub | throw "invalid syscall"
    let plans := some (sysRows i key false,sysRows i key true)
    return [{g with plans,frags := [.fixed (sysOp f i key)]}]
  | .vaend | .vastart | .vaarg | .vacopy => return fixed (variadic m fr i)
  | .env => return fixed (environment f i)
  | .save =>
    let tail := jumpTo i.b
    return [{g with frags := [.addr .resume,.fixed (capture f i)] ++ tail},
      {g with role := "resume",frags := .fixed (writeReg f d) :: tail}]
  | .restore => return fixed (restore i)
  | .goto => return [{g with frags := jumpTo a}]
  | .branch =>
    let start := [Frag.fixed (transfer (slot a)),.addr (.label i.b),.fixed (back ++ nz)]
    return [{g with frags := start ++ jumpTo d}]
  | .ijump =>
    let delta ← checkedDelta f b i
    return [{g with frags := [.fixed (ptrReg a ++ jump)],delta := some delta}]
  | .ret =>
    let plans := some (planRows f fr.x (some i),planRows f fr.a (some i))
    let ps := if fr.leaf then bareReturn else
      resultTransfer m fr.x a i.discard true ++ resultTransfer m fr.a a i.discard true ++ epilog
    return [{g with role := "return",plans,frags := [.fixed ps]}]
  | .halt => return [{g with frags := .fixed (readReg a) :: exitValue m}]
  | .unreachable => return fixed trap
  | .switch | .copy | .fill | .fbin | .fcmp | .call | .icall => throw "unexpanded instruction"

def enterCode (m : Module) (fr : Frame) :=
  prolog fr.depth ++ (spill fr.a.cur ++ spill fr.x.cur) ++ (incoming m fr fr.x ++ incoming m fr fr.a)

def groups (m : Module) (cfg : Config) : Result (Array Group) := do
  let fs ← m.funcs.mapM (prepare m)
  let mut gs := #[]
  if let some start := m.start then
    let frags ← startup m cfg (m.win && fs.all (·.fr.leaf))
    gs := gs.push (Group.mk start.id none none "entry" none [] frags none)
  else ensure (m.shared && m.win) "missing startup"
  let rest := (m.externs.filter fun e => m.name e.contract == "D.sigreturn").map (·.id)
  let ids := (fs.map (·.fr.f.id) ++ rest).toList.mergeSort
  for id in ids do
    if rest.contains id then
      gs := gs.push {fn := id,role := "entry",frags := [.fixed (doSys 15 139 false ++ trap)]}
      continue
    let some p := fs.find? (·.fr.f.id == id) | throw "missing definition"
    let fr := p.fr
    let f := fr.f
    ensure (fr.depth/4096 ≤ cfg.extent) "frame cannot fit text"
    let ps := if fr.leaf then [] else enterCode m fr
    let plans := some (planRows f fr.x none,planRows f fr.a none)
    gs := gs.push {fn := id,role := "entry",plans,frags := [.fixed ps]}
    for b in f.blocks, j in [:f.blocks.size] do
      let sites := p.calls[j]?.getD #[]
      for i in b, k in [:b.size] do
        gs := gs ++ (← select m fr b j k i (sites[k]?.join)).toArray
  return gs
end Dual

namespace Dual

structure Symbol where
  pc : Nat := 0
  len : Nat := 0
  labels : Array Nat := #[]
  deriving Inhabited

structure Link where
  syms : Array Symbol
  start : Nat
  stop : Nat
  ro : Nat := 0
  roEnd : Nat := 0
  fixups : Nat := 0
  dataStart : Nat := 0
  dataEnd : Nat := 0
  bssEnd : Nat := 0
  edata : Nat := 0
  idata : Nat := 0
  importEnd : Nat := 0
  deriving Inhabited

def Link.sym (l : Link) (id : Nat) := l.syms[id]?.getD default

def Module.sectionAlign (m : Module) (name : String) (initial := 1) :=
  m.globals.foldl (fun k g => if g.sectionName == name then max k g.align else k) initial

def Module.rAlign (m : Module) (cfg : Config) :=
  m.sectionAlign "r" (if !m.win && cfg.biased && m.relocs != 0 then 8 else 1)
def Module.rwAlign (m : Module) := m.sectionAlign "rw"
def Module.bssAlign (m : Module) := m.sectionAlign "bss"
def Module.rwStart (m : Module) (start : Nat) :=
  if !m.win && m.shared then roundUp (start + 128) m.rwAlign else start

def dataLayout (m : Module) (cfg : Config) (l : Link) : Link := Id.run do
  let ro := roundUp l.stop m.page
  let mut r := ro
  let mut syms := l.syms
  for g in m.globals do
    if g.sectionName == "r" then
      r := roundUp r g.align
      syms := syms.setIfInBounds g.id ⟨r,g.size,#[]⟩
      r := r + g.size
  let fixups := roundUp r 8
  if !m.win && cfg.biased then r := fixups + 16*m.relocs
  let imports := m.externs.filter (fun e => m.imported e.id)
  let exports := m.exports
  let namesLen := exports.foldl (fun n id => n + (m.name id).utf8ByteSize + 1) 0
  let edata := roundUp r 8
  if !m.win && m.shared then
    let count := exports.size + 1
    r := roundUp (r + cfg.nameLen + 8 + namesLen) 8 + count*24 + 12 + count*4
  if m.win then
    r := edata
    if !exports.isEmpty then r := r + 40 + exports.size*10 + cfg.nameLen + 5 + namesLen
  let idata := roundUp r 8
  if m.win then
    r := idata
    if !imports.isEmpty then
      r := r + 20*(imports.size+1)
      for e in imports do
        r := roundUp (roundUp r 8 + 16 + (m.name e.contract).utf8ByteSize + 1) 2 +
          (m.name e.id).utf8ByteSize + 3
  let roEnd := max r (ro+1)
  let dataStart := roundUp roEnd m.page
  let mut d := m.rwStart dataStart
  for e in imports do
    syms := syms.setIfInBounds e.id ⟨d,8,#[]⟩
    d := d + 16
  let mut dataEnd := d
  for sec in ["rw","bss"] do
    for g in m.globals do
      if g.sectionName == sec then
        d := roundUp d g.align
        syms := syms.setIfInBounds g.id ⟨d,g.size,#[]⟩
        d := d+g.size
    if sec == "rw" then
      d := max d (dataStart+1)
      dataEnd := d
      if !m.win then d := roundUp d m.bssAlign
  return {l with syms,ro,roEnd,fixups,dataStart,dataEnd,bssEnd := d,edata,idata,importEnd := r}

def placeData (m : Module) (cfg : Config) (l : Link) : Result Link := do
  let linked := dataLayout m cfg l
  ensure (linked.bssEnd < 2^64 && (!m.win || roundUp linked.bssEnd 4096 < 2^31)) "address overflow"
  return linked

def labelGroup (g : Group) := g.idx == some 0 && g.role != "resume"

def recordGroup (syms : Array Symbol) (pc : Nat) (g : Group) : Array Symbol :=
  let s := syms[g.fn]?.getD default
  let s := if g.role == "entry" then {s with pc} else s
  let s := if labelGroup g then {s with labels := s.labels.push pc} else s
  syms.setIfInBounds g.fn {s with len := pc+g.size-s.pc}

def layGroups (m : Module) (cfg : Config) (syms : Array Symbol) (pc : Nat) :
    List Group → Result Link
  | [] => do
    ensure (pc == m.page+cfg.extent && pc > m.page) "unexpected mapped text length"
    placeData m cfg {syms,start := m.page,stop := pc}
  | g::gs =>
    let next := pc+g.size
    if labelGroup g && g.block != some (syms[g.fn]?.getD default).labels.size then
      .error "nonconsecutive block"
    else if next % 4 == 0 && next ≤ m.page+cfg.extent then
      layGroups m cfg (recordGroup syms pc g) next gs
    else .error "text size or alignment"

def layout (m : Module) (cfg : Config) (gs : Array Group) : Result Link :=
  layGroups m cfg (Array.replicate m.names.size {}) m.page gs.toList

def resolve (l : Link) (fn next : Nat) : Target → Result Nat
  | .base => .ok 0
  | .fixup off => .ok (l.fixups+off)
  | .resume => .ok next
  | .sym id k =>
    let s := l.sym id
    if s.len == 0 then .error "unresolved symbol" else .ok ((s.pc+k)%2^64)
  | .label j => match (l.sym fn).labels[j]? with
    | none => .error "unresolved label"
    | some pc => .ok pc

theorem resolve_exact {l : Link} {fn next id k t : Nat}
    (h : resolve l fn next (.sym id k) = .ok t) : t = ((l.sym id).pc+k)%2^64 := by
  unfold resolve at h
  simp only at h
  split at h
  · contradiction
  · cases h
    rfl

def encodeFrag (p t : Nat) : Frag → Code
  | .fixed ps => ps
  | .addr _ => address p t

theorem size_independent (f : Frag) (p t : Nat) : codeLen (encodeFrag p t f) = f.size := by
  cases f with
  | fixed => rfl
  | addr => exact address_len p t

structure Site where
  group : Group
  pc : Nat
  edges : List Nat
  code : Code
  deriving Inhabited

def emitParts (l : Link) (fn next pc : Nat) (parts : List Code) :
    List Frag → Result (Nat × Code)
  | [] => .ok (pc,parts.reverse.flatten)
  | .fixed ps::zs => emitParts l fn next (pc+codeLen ps) (ps::parts) zs
  | .addr target::zs =>
    match resolve l fn next target with
    | .error e => .error e
    | .ok t => emitParts l fn next (pc+128) (address pc t::parts) zs

def emitGroup (l : Link) (pc : Nat) (g : Group) : Result Site := do
  let next := pc+g.size
  let edges ← g.edges.mapM (resolve l g.fn next)
  if let some d := g.delta then
    ensure (edges.contains ((l.sym g.fn).pc+d)) "ijump outside declared labels"
  let (endPC,code) ← emitParts l g.fn next pc [] g.frags
  ensure (endPC == next) "pass length mismatch"
  return ⟨g,pc,edges,code⟩

def emitFrom (l : Link) (pc : Nat) (out : Array Site) : List Group → Result (Array Site)
  | [] => if pc == l.stop then .ok out else .error "incomplete emission"
  | g::gs =>
    match emitGroup l pc g with
    | .error e => .error e
    | .ok site => emitFrom l (pc+g.size) (out.push site) gs

def emit (l : Link) (gs : Array Group) := emitFrom l l.start #[] gs.toList

structure Output where
  link : Link
  sites : Array Site
  deriving Inhabited

def Output.boundaries (o : Output) : Std.HashSet Nat :=
  o.sites.foldl (fun s i => if i.group.role == "entry" || i.group.idx == some 0 ||
    i.group.role == "resume" then s.insert i.pc else s) {}

def Output.closed (o : Output) :=
  let bs := o.boundaries
  o.sites.all (fun s => s.edges.all (fun p => bs.contains p))

def lowerCore (m : Module) (cfg : Config) : Result Output := do
  let gs ← groups m cfg
  let l ← layout m cfg gs
  let sites ← emit l gs
  let out := Output.mk l sites
  if out.closed then return out else throw "edge enters a packet"

theorem core_edges_closed {m : Module} {cfg : Config} {o : Output}
    (h : lowerCore m cfg = .ok o) {s : Site} (hs : s ∈ o.sites) {p : Nat} (hp : p ∈ s.edges) :
    o.boundaries.contains p = true := by
  have hc : o.closed = true := by
    unfold lowerCore at h
    simp only [bind,Except.bind,pure,Except.pure,throw,MonadExcept.throw,throwThe] at h
    repeat' first | split at h | contradiction
    all_goals cases h
    assumption
  exact List.all_eq_true.mp (Array.all_eq_true_iff_forall_mem.mp hc s hs) p hp

def appendPacket (bytes : ByteArray) (p : Packet) := bytes ++ (⟨p.bytes.toArray⟩ : ByteArray)

def Output.text (o : Output) : ByteArray :=
  o.sites.foldl (fun bytes s => s.code.foldl appendPacket bytes)
    (ByteArray.emptyWithCapacity (o.link.stop-o.link.start))

def Group.location (g : Group) :=
  let id := fun x : Option Nat => (x.map toString).getD "null"
  toString g.fn ++ "," ++ id g.block ++ "," ++ id g.idx

def packetLine (p : Packet) (pc : Nat) :=
  let raw := hexBytes p.bytes
  "[\"packet\"," ++ hex64 pc ++ "," ++ quoted p.family ++ "," ++ quoted raw ++ "]\n"

def printLower (m : Module) (o : Output) : String := Id.run do
  let os := if m.win then "windows" else "linux"
  let kind := if m.shared then "shared" else "exe"
  let mut buf := "[\"dcc-lower\",1," ++ quoted os ++ "," ++ quoted kind ++ ",\"lp64\"," ++ hex64 o.link.start ++ "]\n"
  let mut n := 1
  for s in o.link.syms, id in [:o.link.syms.size] do
    if s.len != 0 then
      buf := buf ++ "[\"sym\"," ++ toString id ++ "," ++ hex64 s.pc ++ "," ++ toString s.len ++ "]\n"
      n := n+1
  for s in o.link.syms, id in [:o.link.syms.size] do
    for pc in s.labels, k in [:s.labels.size] do
      buf := buf ++ "[\"label\"," ++ toString id ++ "," ++ toString k ++ "," ++ hex64 pc ++ "]\n"
      n := n+1
  for s in o.sites do
    let g := s.group
    let loc := g.location
    if let some (x,a) := g.plans then
      for (name,rows) in [("amd64",x),("arm64",a)] do
        buf := buf ++ "[\"plan\"," ++ loc ++ "," ++ quoted name ++ ",[" ++ String.intercalate "," rows ++ "]]\n"
        n := n+1
    let edges := String.intercalate "," (s.edges.map (fun p : Nat => hex64 p))
    buf := buf ++ "[\"group\"," ++ loc ++ "," ++ quoted g.role ++ "," ++ hex64 s.pc ++ "," ++
      toString g.size ++ ",[" ++ edges ++ "]]\n"
    n := n+1
    let mut pc := s.pc
    for p in s.code do
      buf := buf ++ packetLine p pc
      pc := pc+p.size
      n := n+1
  return buf ++ "[\"end\"," ++ toString n ++ "]\n"
end Dual
