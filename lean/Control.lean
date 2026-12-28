-- SPDX-License-Identifier: Apache-2.0
import Packet
import Lower

namespace Dual

inductive Control where
  | jump (endPC : Nat)
  | skip (target : Nat)
  | call (returnPC : Nat)
  | ret | sys | trap
  deriving BEq, DecidableEq, Repr, Inhabited

def raw (ps : Code) := ps.flatMap Packet.bytes

-- The projections walk every instruction, including bytes after a possible transfer.
-- A jump records the end of its shared group. A call records the saved return PC.
def projectX (pc : Nat) (bs : Bytes) : Option (List Control) := do
  let mut p := pc
  let mut rest := bs
  let mut obs := []
  for _ in [:bs.length] do
    if rest.isEmpty then break
    let (op,n) ← X64.decode rest
    match op with
    | .jump => obs := .jump (p+n+1) :: obs
    | .jz d =>
      guard (d == 13)
      obs := .skip (p+n+d.toNat) :: obs
    | .callBP d =>
      guard (d == 0x90)
      obs := .call (p+n) :: obs
    | .ret => obs := .ret :: obs
    | .syscall => obs := .sys :: obs
    | .ud2 => obs := .trap :: obs
    | _ => pure ()
    rest := rest.drop n
    p := p+n
  guard (p == pc+bs.length)
  return obs.reverse

def projectA (pc : Nat) (bs : Bytes) : Option (List Control) := do
  let mut p := pc
  let mut rest := bs
  let mut obs := []
  let mut lr := none
  guard (pc%4 == 0 && bs.length%4 == 0)
  for _ in [:bs.length/4] do
    let op ← A64.decode rest
    match op with
    | .adr 30 d =>
      guard (lr.isNone && d == 16)
      lr := some (p+d.toNat)
    | .br r =>
      guard (r == 17)
      if let some ret := lr then
        guard (ret == p+8)
        obs := .call ret :: obs
        lr := none
      else obs := .jump (p+8) :: obs
    | .cbz d =>
      guard (d == 20)
      obs := .skip (p+d.toNat) :: obs
    | .ret => obs := .ret :: obs
    | .svc => obs := .sys :: obs
    | .brk => obs := .trap :: obs
    | _ => pure ()
    rest := rest.drop 4
    p := p+4
  guard lr.isNone
  return obs.reverse

def normalizedFunctions (m : Module) := m.funcs.map normalize

def instructionAt (fs : Array Func) (g : Group) : Option (Func × Ins) := do
  let f ← fs.find? (·.id == g.fn)
  let b ← g.block
  let i ← g.idx
  let block ← f.blocks[b]?
  let op ← block[i]?
  return (f,op)

def checkJump (l : Link) (s : Site) (target finish : Nat) : Bool :=
  let start := finish - 140
  let bs := raw s.code
  s.pc ≤ start && start+140 == finish && (l.sym s.group.fn).labels.contains target &&
    (bs.drop (start-s.pc)).take 140 == raw (address start target ++ jump)

def checkConditional (l : Link) (s : Site) (yes no : Nat) : Bool :=
  let stop := s.pc+s.group.size
  let start := stop-308
  let bs := raw s.code
  s.pc ≤ start && (l.sym s.group.fn).labels.contains yes &&
    (bs.drop (start-s.pc)).take 168 == raw (address start yes ++ back ++ nz) &&
    checkJump l s no stop

def callSite (s : Site) (ret : Nat) : Bool :=
  s.pc+20 ≤ ret && ret ≤ s.pc+s.group.size &&
    ((raw s.code).drop (ret-20-s.pc)).take 20 == raw callTail

def declared (m : Module) (fs : Array Func) (l : Link) (s : Site) (obs : List Control) : Bool := Id.run do
  let stop := s.pc+s.group.size
  let exits := fun o => if m.win then
      match o with | [Control.call ret,.trap] => callSite s ret | _ => false
    else o == [.sys,.trap]
  if s.group.role == "entry" then
    if m.contract s.group.fn == some "D.sigreturn" then return obs == [.sys,.trap]
    if m.contract s.group.fn == some "D.start" then
      if m.shared then return obs == [.ret]
      if m.win && fs.all frameless && !fs.any (fun f => m.name f.id == "__dualcc_crt_start") then
        return obs == [.jump stop] && raw s.code == raw (address s.pc (l.sym (m.lookup "main")).pc ++ jump)
      let .call ret :: rest := obs | return false
      return callSite s ret && exits rest
    return obs.isEmpty && fs.any (·.id == s.group.fn)
  let some (f,i) := instructionAt fs s.group | return false
  let label := fun j : Nat => (l.sym f.id).labels[j]?.getD 0
  if i.tag == .call || i.tag == .icall || (i.helper f).isSome then
    let [.call ret] := obs | return false
    if i.tag == .icall then return callSite s ret && s.edges.isEmpty
    let sym := ((i.helper f).map m.lookup).getD i.a
    return callSite s ret && ((raw s.code).take 128 == raw (address s.pc (l.sym sym).pc)) &&
      s.edges == (if (m.external sym).isSome then [] else [(l.sym sym).pc])
  if i.edges.map label != s.edges then return false
  match i.tag with
  | .goto => return obs == [.jump stop] && checkJump l s (label i.a) stop
  | .save => return obs == [.jump stop] && checkJump l s (label i.b) stop &&
      (s.group.role == "resume" || (raw s.code).take 128 == raw (address s.pc stop))
  | .branch =>
    return obs == [.skip (stop-140),.jump (stop-140),.jump stop] &&
      checkConditional l s (label i.b) (label i.d)
  | .restore | .ijump => return obs == [.jump stop]
  | .ret => return obs == [.ret]
  | .sys => return obs == [.sys]
  | .unreachable => return obs == [.trap]
  | .halt => return exits obs
  | .switch => return false
  | .const | .mov | .localAddr | .symbol | .cast | .un | .bin | .icmp | .offset
  | .load | .store | .vastart | .vaarg | .vacopy | .vaend | .env => return obs.isEmpty
  | .call | .icall | .copy | .fill | .fbin | .fcmp => return false

def projections (m : Module) (fs : Array Func) (l : Link) (s : Site) :=
  let bs := raw s.code
  match projectX s.pc bs, projectA s.pc bs with
  | some x,some a => decide (x = a) && declared m fs l s x
  | _,_ => false

def controlCheck (m : Module) (o : Output) :=
  let fs := normalizedFunctions m
  o.sites.all (projections m fs o.link)

theorem no_dispatch {m : Module} {o : Output} (h : controlCheck m o = true) {s : Site}
    (hs : s ∈ o.sites) :
    ∃ obs, projectX s.pc (raw s.code) = some obs ∧ projectA s.pc (raw s.code) = some obs ∧
      declared m (normalizedFunctions m) o.link s obs = true := by
  have k := Array.all_eq_true_iff_forall_mem.mp h s hs
  simp only [projections] at k
  split at k
  · simp at k
    obtain ⟨rfl,hdecl⟩ := k
    exact ⟨_,by assumption,by assumption,hdecl⟩
  · contradiction

def controlError (m : Module) (o : Output) : String := Id.run do
  let fs := normalizedFunctions m
  for s in o.sites do
    if !projections m fs o.link s then
      let bs := raw s.code
      return s!"invalid control at {s.group.location}, X {repr (projectX s.pc bs)}, A {repr (projectA s.pc bs)}"
  return "invalid control"
end Dual

namespace Dual

def Straight (step : ROM → Stepper) (n : Nat) (s : State) (bs : Bytes) (t : State) :=
  t.pc = s.pc+bs.length ∧ ∀ rom, At rom s.pc bs → Run (step rom) n s t

theorem Straight.append {step : ROM → Stepper} {n k : Nat} {s t u : State} {bs cs : Bytes}
    (h : Straight step n s bs t) (g : Straight step k t cs u) :
    Straight step (n+k) s (bs++cs) u := by
  constructor
  · simp [g.1,h.1,Nat.add_assoc]
  · intro rom atPC
    obtain ⟨l,r⟩ := atPC.split
    rw [← h.1] at r
    exact steps_append (h.2 rom l) (g.2 rom r)

theorem Straight.empty (step : ROM → Stepper) (s : State) :
    Straight step 0 s [] s := ⟨rfl,fun _ _ => .refl _⟩

end Dual
namespace Dual
theorem anchor_add_X (bias p target : Nat) :
    word (bias+p+75)-0x6f6f6f70 + word (residue ((target:Int)-p-75+0x6f6f6f70)) = word (bias+target) := by
  apply BitVec.eq_of_toNat_eq
  simp [word,BitVec.toNat_sub,BitVec.toNat_add,residue]
  omega
theorem anchor_add_A (bias p target : Nat) :
    word (bias+p+84) + word (residue ((target:Int)-p-84)) = word (bias+target) := by
  apply BitVec.eq_of_toNat_eq
  simp [word,BitVec.toNat_add,residue]
  omega
end Dual

namespace Dual

theorem scalar_ir (op : Scalar) (x y : W) (bin : op.unary = false)
    (shift : op.name ∈ ["shl","lshr","ashr"] → y.toNat < 64) :
    IR.intOp op.name 64 x y = some (op.value x y) := by
  cases op <;> simp [Scalar.unary,Scalar.name] at bin shift
  all_goals first | rfl | simp [Scalar.value,Scalar.name,IR.intOp,shift,Nat.mod_eq_of_lt shift,
    guard,sext]
end Dual

namespace Dual

-- The data and permission maps that straight-line register sequences must preserve.
structure Storage where
  mem : Memory
  rd : Nat → Bool
  wr : Nat → Bool
  obs : Nat → Bool
  trace : List Event
  control : W
  status : W
  vec : Nat → BitVec 128

def State.storage (s : State) : Storage := ⟨s.mem,s.readable,s.writable,s.observable,s.trace,s.control,s.status,s.vec⟩

def Storage.valid (m : Storage) (p : W) (w : Nat) (store : Bool) (v : W) :=
  p.toNat+w ≤ 2^64 ∧
  (∀ i < w, (if store then m.wr else m.rd) (p.toNat+i) = true) ∧
  (store = false → readLE m.mem p.toNat w = some v.toNat)

def Storage.after (m : Storage) (p : W) (w : Nat) (store : Bool) (v : W) : Storage :=
  let ev := if store then Event.write p w (v.toNat % 256^w) else Event.read p w v.toNat
  {m with
    mem := if store then writeLE m.mem p.toNat w v.toNat else m.mem
    trace := if m.obs p.toNat then m.trace ++ [ev] else m.trace}

theorem mem_effect (s : State) (p : W) (w : Nat) (store : Bool) (v : W) (r : Nat)
    (valid : s.storage.valid p w store v) (src : store = true → s.reg r = v) :
    ∃ t, s.memOp (!store) false r p w = some t ∧ t.pc = s.pc ∧
      t.storage = s.storage.after p w store v ∧ (store = false → t.reg r = v) ∧
      (∀ j ≠ r, t.reg j = s.reg j) := by
  obtain ⟨bound,perm,init⟩ := valid
  cases store with
  | false =>
    have ok : (List.range w).all (fun i => s.readable (p.toNat+i)) = true :=
      List.all_eq_true.mpr fun i hi => perm i (List.mem_range.mp hi)
    have read : readLE s.mem p.toNat w = some v.toNat := init rfl
    let t := (s.record p (.read p w v.toNat)).put r v
    refine ⟨t,?_,?_,?_,?_,?_⟩
    · simp [State.memOp,State.load,guard,bound,ok,read,word,t]
    all_goals cases h : s.observable p.toNat <;>
      simp [t,State.storage,Storage.after,State.record,State.put,h] <;> intros <;> simp_all
  | true =>
    have ok : (List.range w).all (fun i => s.writable (p.toNat+i)) = true :=
      List.all_eq_true.mpr fun i hi => perm i (List.mem_range.mp hi)
    let t := {s.record p (.write p w (v.toNat%256^w)) with mem := writeLE s.mem p.toNat w v.toNat}
    refine ⟨t,?_,?_,?_,?_,?_⟩
    · simp [State.memOp,State.store,guard,bound,ok,src,t]
    all_goals cases h : s.observable p.toNat <;>
      simp [t,State.storage,Storage.after,State.record,State.put,h]
end Dual

namespace Dual

-- R and W use the temporary frame pointer. User loads and stores use the
-- pointer operand in RAX or X3. The data register is RDX or X2 for stores.
inductive MemPair where
  | load (width : Nat)
  | store (width : Nat)
  | slotRead
  | slotWrite
  | slotTransfer

namespace MemPair
def width : MemPair → Nat | .load n | .store n => n | _ => 8
def writing : MemPair → Bool | .store _ | .slotWrite => true | _ => false
def data : MemPair → Nat | .load _ | .slotRead => 0 | _ => 2
def baseX : MemPair → Nat | .load _ | .store _ => 0 | _ => 11
def baseA : MemPair → Nat | .load _ | .store _ => 3 | _ => 17
def bytes : MemPair → Bytes
  | .load w => raw (access w false)
  | .store w => raw (access w true)
  | .slotRead => raw [x86 0x498b03,arm 0xf9400220]
  | .slotTransfer => raw [x86 0x498b13,arm 0xf9400222]
  | .slotWrite => raw [x86 0x498913,arm 0xf9000222]
end MemPair

def memResult (op : MemPair) (s t : State) (p v : W) (arg := 1) :=
  t.storage = s.storage.after p op.width op.writing v ∧
  (op.writing = false → t.reg op.data = v) ∧
  (∀ j, j ≠ op.data → j ≥ 17 ∨ j ≤ 5 ∨ j = arg → t.reg j = s.reg j)

end Dual

namespace Dual

inductive Predicate where
  | eq | ne | slt | sle | sgt | sge | ult | ule | ugt | uge

def Predicate.name : Predicate → String
  | .eq => "eq" | .ne => "ne" | .slt => "slt" | .sle => "sle" | .sgt => "sgt"
  | .sge => "sge" | .ult => "ult" | .ule => "ule" | .ugt => "ugt" | .uge => "uge"

def Predicate.xcc : Predicate → Nat
  | .eq => 4 | .ne => 5 | .slt => 12 | .sle => 14 | .sgt => 15
  | .sge => 13 | .ult => 2 | .ule => 6 | .ugt => 7 | .uge => 3

def Predicate.acc : Predicate → Nat
  | .eq => 0 | .ne => 1 | .slt => 11 | .sle => 13 | .sgt => 12
  | .sge => 10 | .ult => 3 | .ule => 9 | .ugt => 8 | .uge => 2

def cmpFlagsA (x y : W) := {subFlags x y with carry := decide (x ≥ y)}

theorem signed_lt_flags (x y : W) :
    ((subFlags x y).neg != (subFlags x y).overflow) = decide (x.toInt < y.toInt) := by
  have neg := BitVec.msb_eq_toNat (x := x-y)
  rw [BitVec.toNat_sub] at neg
  have a := BitVec.msb_eq_toNat (x := x)
  have b := BitVec.msb_eq_toNat (x := y)
  simp only [subFlags,BitVec.toInt_eq_msb_cond]
  cases hx : x.msb <;> cases hy : y.msb <;> cases hz : (x-y).msb <;>
    simp [hx,hy,hz] at a b neg ⊢ <;> omega

theorem compare_flags_X (op : Predicate) (x y : W) :
    IR.compare op.name 64 x y = some (if X64.condition (subFlags x y) op.xcc then 1 else 0) := by
  have signed := signed_lt_flags x y
  cases op <;> simp [Predicate.name,Predicate.xcc,IR.compare,sext,X64.condition,signed]
  all_goals
    have same : x = y ↔ x.toNat = y.toNat := ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
    have inj : x.toInt = y.toInt ↔ x.toNat = y.toNat := BitVec.toInt_inj.trans same
    have sign : (subFlags x y).neg = (subFlags x y).overflow ↔ y.toInt ≤ x.toInt := by
      have h : (subFlags x y).neg ≠ (subFlags x y).overflow ↔ x.toInt < y.toInt := by
        rw [← bne_iff_ne,signed,decide_eq_true_eq]
      exact by simpa using not_congr h
    simp only [subFlags] at sign
    simp [subFlags,sign,BitVec.lt_def,BitVec.le_def,same]
  all_goals split <;> split <;> first | rfl | omega

theorem compare_flags_A (op : Predicate) (x y : W) :
    IR.compare op.name 64 x y = some (if A64.condition (cmpFlagsA x y) op.acc then 1 else 0) := by
  have signed := signed_lt_flags x y
  cases op <;> simp [Predicate.name,Predicate.acc,IR.compare,sext,A64.condition,cmpFlagsA,signed]
  all_goals
    have same : x = y ↔ x.toNat = y.toNat := ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
    have inj : x.toInt = y.toInt ↔ x.toNat = y.toNat := BitVec.toInt_inj.trans same
    have sign : (subFlags x y).neg = (subFlags x y).overflow ↔ y.toInt ≤ x.toInt := by
      have h : (subFlags x y).neg ≠ (subFlags x y).overflow ↔ x.toInt < y.toInt := by
        rw [← bne_iff_ne,signed,decide_eq_true_eq]
      exact by simpa using not_congr h
    simp only [subFlags] at sign
    simp [subFlags,sign,BitVec.lt_def,BitVec.le_def,same]
  all_goals split <;> split <;> first | rfl | omega
end Dual

namespace Dual

def divName (sign rem : Bool) :=
  if sign then (if rem then "srem" else "sdiv") else (if rem then "urem" else "udiv")

def quotient (sign : Bool) (x y : W) := if sign then x.sdiv y else x/y
def remainder (sign : Bool) (x y : W) := if sign then x.srem y else x%y

def divValid (sign : Bool) (x y : W) :=
  y ≠ 0 ∧ (sign = true → x ≠ BitVec.intMin 64 ∨ y ≠ -1)

theorem ir_div (sign rem : Bool) (x y : W) (valid : divValid sign x y) :
    IR.intOp (divName sign rem) 64 x y =
      some (if rem then remainder sign x y else quotient sign x y) := by
  obtain ⟨nz,h⟩ := valid
  change y ≠ 0#64 at nz
  cases sign with
  | false => cases rem <;> simp [IR.intOp,divName,nz,guard,quotient,remainder]
  | true =>
    have min : (BitVec.intMin 64).toInt = -(2^63 : Int) := by decide
    have over : x.toInt ≠ -9223372036854775808 ∨ y ≠ 18446744073709551615#64 := by
      rcases h rfl with a|b
      · left
        intro eq
        exact a (BitVec.toInt_inj.mp (eq.trans min.symm))
      · exact .inr b
    cases rem <;> simp [IR.intOp,divName,sext,nz,guard,quotient,remainder,over]

theorem remainder_msub (sign : Bool) (x y : W) (valid : divValid sign x y) :
    x - quotient sign x y * y = remainder sign x y := by
  have e : remainder sign x y + quotient sign x y * y = x := by
    cases sign with
    | false =>
      have k := congrArg (BitVec.ofNat 64) (Nat.mod_add_div x.toNat y.toNat)
      rw [Nat.mul_comm y.toNat,← BitVec.toNat_udiv,← BitVec.toNat_umod,
        BitVec.ofNat_add] at k
      have prod : BitVec.ofNat 64 ((x/y).toNat*y.toNat) = x/y*y :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_mul]; rfl)
      rw [prod,BitVec.ofNat_toNat,BitVec.ofNat_toNat] at k
      exact k
    | true =>
      have k := congrArg (BitVec.ofInt 64) (Int.tmod_add_tdiv' x.toInt y.toInt)
      rw [← BitVec.toInt_srem,← BitVec.toInt_sdiv_of_ne_or_ne x y (valid.2 rfl),
        BitVec.ofInt_add,BitVec.ofInt_mul] at k
      simpa only [BitVec.ofInt_toInt] using k
  exact (congrArg (· - quotient sign x y * y) e.symm).trans (BitVec.add_sub_cancel _ _)
end Dual

namespace Dual

def extendValue (w : Nat) (sign : Bool) (v : W) :=
  if sign then sext (8*w) v else zext (8*w) v

theorem sext_twice (n : Nat) (h : n < 32) (x : W) :
    sext 32 (zext 32 (sext n x)) = sext n x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [sext,zext,BitVec.msb_eq_getLsbD_last,BitVec.getLsbD_signExtend,BitVec.getLsbD_setWidth]
  by_cases k : i < 32
  · simp [k,hi]
  · simp [k,hi,show ¬i < n by omega,show ¬31 < n by omega]
end Dual
