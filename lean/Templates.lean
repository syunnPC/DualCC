-- SPDX-License-Identifier: Apache-2.0
import Replay
import Frames
import Projection

namespace Dual

def Certificate.program (c : Certificate) := {c.m with funcs := normalizedFunctions c.m}

def Certificate.rom (c : Certificate) (base : Nat) :=
  loadROM (base+c.out.link.start) c.out.text.data.toList

def localOffset (f : Func) (r : Nat) : Int :=
  -(((f.objects.toList.take (r+1)).foldl
    localDepth (320+16*f.regs.size) : Nat) : Int)

def Link.label (l : Link) (f b : Nat) := (l.sym f).labels[b]?.getD 0

def Symbol.address (sym : Symbol) (k : Nat) := (sym.pc+k)%2^64

def stubPC (f : Func) (i : Ins) (pc : Nat) := pc + 128 + (raw (capture f i)).length + 140

def saveCode (f : Func) (i : Ins) (pc target : Nat) :=
  (address pc (stubPC f i pc) ++ capture f i) ++ gotoCode (pc + 128 + (raw (capture f i)).length) target

def stubCode (f : Func) (dst pc target : Nat) :=
  writeReg f dst ++ gotoCode (pc + (raw (writeReg f dst)).length) target

-- Concrete templates are checked against the resolved sites. Neither the
-- checker nor these templates take the initial data or a step count as input.
def bodyCode (m : Module) (l : Link) (f : Func) (pc : Nat) (i : Ins) : Code :=
  let w := (f.reg i.a).width
  let put := fun ps => ps ++ writeReg f i.d
  match i.tag with
  | .const => put (constant i.imm)
  | .mov => put (readReg i.a)
  | .localAddr => put (localCode (localOffset f i.a) (f.localAlign i.a) i.imm)
  | .symbol => put (address pc ((l.sym i.a).address i.imm) ++ toV)
  | .cast => put (readReg i.a ++ if i.sub == "sext" then norm w true else [])
  | .un => put (readReg i.a ++ alu i.sub)
  | .bin => put (binaryCode (slot i.a) (slot i.b) w false i.sub)
  | .icmp => put (binaryCode (slot i.a) (slot i.b) w true i.sub)
  | .offset => put (binaryCode (slot i.a) (slot i.b) w false "add")
  | .load => put (ptrReg i.a ++ memAddr ++ access (f.reg i.d).width false)
  | .store => transfer (slot i.b) ++ ptrReg i.a ++ memAddr ++ access (f.reg i.b).width true
  | .goto => gotoCode pc (l.label f.id i.a)
  | .branch => branchCode pc i.a (l.label f.id i.b) (l.label f.id i.d)
  | .ijump => ptrReg i.a ++ jump
  | .halt => readReg i.a ++ haltTail
  | .unreachable => trap
  | .vaend => []
  | .ret => epilog
  | .sys => sysOp f i ((syscall i.sub).getD default)
  | .env => environment f i
  | .restore => restore i
  | .vastart | .vacopy | .vaarg => variadic m (cursorFrame m f) i
  | .save => saveCode f i pc (l.label f.id i.b)
  | .call | .icall | .switch | .copy | .fill | .fbin | .fcmp => []

def bodyTemplate (m : Module) (f : Func) (i : Ins) : Bool :=
  !(m.win && frameless f) && (i.helper f).isNone &&
  match i.tag with
  | .symbol => !(m.imported i.a)
  | .halt => !m.win
  | .ret => i.discard
  | .const | .mov | .localAddr | .cast | .un | .bin | .icmp | .offset | .load | .store
  | .goto | .branch | .ijump | .vaend | .env | .restore | .sys | .unreachable => true
  | .vastart | .vacopy | .vaarg | .save => true
  | .call | .icall | .switch | .copy | .fill | .fbin | .fcmp => false

def siteTemplate (m : Module) (fs : Array Func) (l : Link) (s : Site) : Bool :=
  match instructionAt fs s.group with
  | none => s.group.role == "entry"
  | some (f,i) =>
    if s.group.role == "resume" then
      i.tag == .save && raw s.code == raw (stubCode f i.d s.pc (l.label f.id i.b))
    else
      let ps := bodyCode m l f s.pc i
      !bodyTemplate m f i || (raw s.code == raw ps && ps.all (fun p => p.family != "X" || accepts [29,31] p))

def templateCheck (c : Certificate) : Bool :=
  c.out.sites.all (siteTemplate c.m (normalizedFunctions c.m) c.out.link)

theorem template_exact {c : Certificate} (check : templateCheck c = true) {s : Site}
    (member : s ∈ c.out.sites) {f i} (atSite : instructionAt c.program.funcs s.group = some (f,i))
    (role : s.group.role ≠ "resume") (body : bodyTemplate c.m f i = true) :
    raw s.code = raw (bodyCode c.m c.out.link f s.pc i) ∧ SafeX (bodyCode c.m c.out.link f s.pc i) := by
  have h := Array.all_eq_true_iff_forall_mem.mp check s member
  change siteTemplate c.m c.program.funcs c.out.link s = true at h
  simp [siteTemplate,atSite,body,role] at h
  exact ⟨h.1,fun p hp eq => by simpa [eq] using h.2 p hp⟩

theorem stub_exact {c : Certificate} (check : templateCheck c = true) {s : Site}
    (member : s ∈ c.out.sites) {f i} (atSite : instructionAt c.program.funcs s.group = some (f,i))
    (role : s.group.role = "resume") :
    i.tag = .save ∧ raw s.code = raw (stubCode f i.d s.pc (c.out.link.label f.id i.b)) := by
  have h := Array.all_eq_true_iff_forall_mem.mp check s member
  change siteTemplate c.m c.program.funcs c.out.link s = true at h
  simp [siteTemplate,atSite,role] at h
  exact ⟨by have eq := h.1; cases e : i.tag <;> rw [e] at eq <;> first | rfl | contradiction,h.2⟩

theorem extract_bytes (x : ByteArray) (p n : Nat) :
    (x.extract p (p+n)).data.toList = (x.data.toList.drop p).take n := by
  simp [ByteArray.extract,ByteArray.copySlice,ByteArray.empty,ByteArray.emptyWithCapacity,
    Nat.add_sub_cancel_left,Array.toList_extract,List.extract]

theorem site_loaded {c : Certificate} (checked : siteCheck c.out = true) {s : Site}
    (member : s ∈ c.out.sites) (base : Nat) :
    At (c.rom base) (base+s.pc) (raw s.code) := by
  have v := Array.all_eq_true_iff_forall_mem.mp checked s member
  simp only [Bool.and_eq_true,decide_eq_true_eq] at v
  have low := v.1.1.1.1.2
  obtain ⟨_,len,bytes⟩ := layout_exact checked member
  let off := s.pc-c.out.link.start
  have eq : (c.out.text.data.toList.drop off).take s.group.size = raw s.code := by
    rw [← extract_bytes,bytes,List.toList_toArray]
  have split := List.take_append_drop s.group.size (c.out.text.data.toList.drop off)
  rw [eq] at split
  refine ⟨(c.out.text.data.toList.drop off).drop s.group.size,fun j hj => ?_⟩
  rw [Certificate.rom,loadROM,if_neg (by omega),show base+s.pc+j-(base+c.out.link.start) = off+j by
    unfold off; omega,← List.drop_drop]
  exact (congrArg (List.drop j) split.symm).trans (List.drop_append_of_le_length hj)

end Dual
