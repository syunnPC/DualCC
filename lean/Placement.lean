-- SPDX-License-Identifier: Apache-2.0
import Templates

namespace Dual

abbrev SiteIndex := Std.HashMap (Nat × Nat × Nat) Nat

-- Zero-byte groups share addresses, so index by source position, never by PC.
def Output.index (o : Output) : SiteIndex := Id.run do
  let mut table := {}
  for s in o.sites, j in [:o.sites.size] do
    if s.group.role != "resume" then
      if let some b := s.group.block then
        if let some k := s.group.idx then
          table := table.insert (s.group.fn,b,k) j
  return table

def Output.atIndex (o : Output) (ix : SiteIndex) (fn b k : Nat) : Option Site :=
  ix[(fn,b,k)]?.bind fun j => o.sites[j]?

def Output.rva (o : Output) (ix : SiteIndex) (fn b k : Nat) :=
  if k = 0 then o.link.label fn b else ((o.atIndex ix fn b k).map Site.pc).getD 0

def resolveCode (l : Link) (fn next pc : Nat) : List Frag → Option Code
  | [] => some []
  | z::zs => do
    let t ← match z with
      | .fixed _ => some 0
      | .addr target => (resolve l fn next target).toOption
    return encodeFrag pc t z ++ (← resolveCode l fn next (pc+z.size) zs)

def resolveCodeTR (l : Link) (fn next pc : Nat) (fs : List Frag) : Option Code :=
  (emitParts l fn next pc [] fs).toOption.map Prod.snd

@[csimp] theorem resolveCode_eq_tr : @resolveCode = @resolveCodeTR := by
  funext l fn next pc fs
  have loop (parts : List Code) :
      (emitParts l fn next pc parts fs).toOption.map Prod.snd =
        (resolveCode l fn next pc fs).map (parts.reverse.flatten ++ ·) := by
    induction fs generalizing pc parts with
    | nil => simp [emitParts,resolveCode,Except.toOption]
    | cons z zs ih =>
      cases z with
      | fixed ps =>
        simp only [emitParts,ih,resolveCode,bind,Option.bind,Frag.size,encodeFrag,
          List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
        cases resolveCode l fn next (pc+codeLen ps) zs <;> simp [List.append_assoc]
      | addr target =>
        cases h : resolve l fn next target with
        | error => simp [emitParts,resolveCode,h,Except.toOption]
        | ok t =>
          simp only [emitParts,h,ih]
          simp only [resolveCode,h,bind,Option.bind,Except.toOption,Frag.size,encodeFrag,
            List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
          cases resolveCode l fn next (pc+128) zs <;> simp [List.append_assoc]
  simpa [resolveCodeTR] using (loop []).symm

-- The framed templates have direct sequence proofs. The remaining groups
-- include both ABI plans, imported symbols, and the frameless return form.
def resolvedBody (m : Module) (l : Link) (f : Func) (p : Prepared)
    (block : Block) (b k pc : Nat) (i : Ins) : Option Code := do
  if bodyTemplate m f i then return bodyCode m l f pc i
  let call := (p.calls[b]?.getD #[])[k]?.join
  let g::_ ← (select m {p.fr with f} block b k i call).toOption | none
  resolveCode l f.id (pc+g.size) pc g.frags

def checkPosition (m : Module) (o : Output) (ix : SiteIndex) (f : Func) (p : Prepared)
    (block : Block) (b k : Nat) (i : Ins) : Bool :=
  match o.atIndex ix f.id b k with
  | none => false
  | some s =>
    s.group.fn == f.id && s.group.block == some b && s.group.idx == some k &&
    s.group.role != "resume" && s.pc == o.rva ix f.id b k &&
    (i.terminal || (k+1 < block.size && o.rva ix f.id b (k+1) == s.pc+s.group.size)) &&
    ((i.operands m).2 != some i.d || i.d < f.regs.size) &&
    (resolvedBody m o.link f p block b k s.pc i).any (fun ps => raw s.code == raw ps)

def preparedFor (m : Module) (fn : Nat) : Option Prepared := do
  let input ← m.funcs.find? (·.id == fn)
  (prepare m input).toOption

def entryCheck (m : Module) (o : Output) (fn : Nat) (p : Prepared) : Bool :=
  o.sites.any fun s =>
    s.group.fn == fn && s.group.role == "entry" && s.pc == (o.link.sym fn).pc &&
    s.pc+s.group.size == o.link.label fn 0 &&
    raw s.code == raw (if p.fr.leaf then [] else enterCode m p.fr)

def placementCheck (m : Module) (o : Output) : Bool :=
  let ix := o.index
  (normalizedFunctions m).all fun f =>
    (preparedFor m f.id).any fun p =>
      entryCheck m o f.id p && (Array.range f.blocks.size).all fun b =>
        let block := f.blocks[b]?.getD #[]
        (Array.range block.size).all fun k =>
          checkPosition m o ix f p block b k (block[k]?.getD default)

def startupCheck (m : Module) (cfg : Config) (o : Output) : Bool :=
  m.win || (o.sites[0]?).any fun s =>
    s.pc == m.page && s.group.role == "entry" &&
      ((startup m cfg false).toOption.bind fun fs =>
        resolveCode o.link s.group.fn (s.pc+s.group.size) s.pc fs).any fun ps => raw s.code == raw ps

def lower (m : Module) (cfg : Config) : Result Output :=
  match lowerCore m cfg with
  | .error e => .error e
  | .ok o => if placementCheck m o && startupCheck m cfg o then .ok o else .error "incomplete source placement"

theorem lower_checked {m cfg o} (h : lower m cfg = .ok o) :
    lowerCore m cfg = .ok o ∧ placementCheck m o = true ∧ startupCheck m cfg o = true := by
  unfold lower at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨by assumption,Bool.and_eq_true_iff.mp (by assumption)⟩

theorem edges_closed {m cfg o} (h : lower m cfg = .ok o) {s : Site} (hs : s ∈ o.sites)
    {p : Nat} (hp : p ∈ s.edges) : o.boundaries.contains p = true :=
  core_edges_closed (lower_checked h).1 hs hp

structure SourceSite (m : Module) (o : Output) (f : Func) (block : Block)
    (b k : Nat) (i : Ins) (s : Site) : Prop where
  member : s ∈ o.sites
  fn : s.group.fn = f.id
  blockId : s.group.block = some b
  index : s.group.idx = some k
  role : s.group.role ≠ "resume"
  pc : s.pc = o.rva o.index f.id b k
  next : i.terminal = false → k+1 < block.size ∧ o.rva o.index f.id b (k+1) = s.pc+s.group.size
  dest : (i.operands {m with funcs := normalizedFunctions m}).2 = some i.d → i.d < f.regs.size
  code : ∃ p ps, preparedFor m f.id = some p ∧ resolvedBody m o.link f p block b k s.pc i = some ps ∧
    raw s.code = raw ps

theorem lower_coverage {m cfg o} (h : lower m cfg = .ok o)
    {f : Func} (fn : f ∈ normalizedFunctions m) {block b k i}
    (hb : f.blocks[b]? = some block) (hk : block[k]? = some i) :
    ∃ s, SourceSite m o f block b k i s := by
  have all := (lower_checked h).2.1
  unfold placementCheck at all
  have atFn := Array.all_eq_true_iff_forall_mem.mp all f fn
  cases ep : preparedFor m f.id with
  | none => simp [ep] at atFn
  | some p =>
    simp only [ep,Option.any_some] at atFn
    have atBlock := Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp atFn).2 b
      (Array.mem_range.mpr (Array.getElem?_eq_some_iff.mp hb).choose)
    simp only [hb,Option.getD_some] at atBlock
    have pos := Array.all_eq_true_iff_forall_mem.mp atBlock k
      (Array.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).choose)
    simp only [hk,Option.getD_some,checkPosition] at pos
    cases hs : o.atIndex o.index f.id b k with
    | none => simp [hs] at pos
    | some s =>
      have mem : s ∈ o.sites := by
        simp only [Output.atIndex,Option.bind_eq_some] at hs
        exact Array.mem_of_getElem? hs.choose_spec.2
      simp only [hs,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at pos
      obtain ⟨⟨⟨⟨⟨⟨⟨hf,hb'⟩,hk'⟩,role⟩,pc⟩,next⟩,dst⟩,code⟩ := pos
      refine ⟨s,mem,hf,hb',hk',role,pc,fun no => next.resolve_left (by simp [no]),
        fun e => dst.resolve_left (fun ne => ne (by
          have same : i.operands m = i.operands {m with funcs := normalizedFunctions m} := by
            cases t : i.tag <;> simp only [Ins.operands,t] <;> rfl
          rw [same]; exact e)),?_⟩
      cases eq : resolvedBody m o.link f p block b k s.pc i with
      | none => simp [eq] at code
      | some ps => exact ⟨p,ps,ep,eq,by simpa [eq] using code⟩

theorem lower_entry {c : Certificate} (h : lower c.m c.cfg = .ok c.out)
    (layout : siteCheck c.out = true) {f : Func} (fn : f ∈ c.program.funcs) {p : Prepared}
    (prep : preparedFor c.m f.id = some p) (framed : p.fr.leaf = false) (base : Nat) :
    let pc := (c.out.link.sym f.id).pc
    pc%4 = 0 ∧ At (c.rom base) (base+pc) (raw (enterCode c.m p.fr)) ∧
      pc+(raw (enterCode c.m p.fr)).length = c.out.link.label f.id 0 := by
  have all := (lower_checked h).2.1
  unfold placementCheck at all
  have atFn := Array.all_eq_true_iff_forall_mem.mp all f fn
  simp only [prep,Option.any_some,Bool.and_eq_true] at atFn
  have ent := atFn.1
  simp only [entryCheck,Array.any_eq_true,Bool.and_eq_true,beq_iff_eq,framed,Bool.false_eq_true,
    if_false] at ent
  obtain ⟨s,mem,⟨⟨⟨_,_⟩,pc⟩,next⟩,eq⟩ := ent
  have member : c.out.sites[s] ∈ c.out.sites := Array.mem_of_getElem rfl
  have loaded := site_loaded layout member base
  obtain ⟨al,len,_⟩ := layout_exact layout member
  rw [pc,eq] at loaded
  exact ⟨pc ▸ al,loaded,by rw [← eq,len,← pc,next]⟩

theorem lower_layout_exact {m cfg o} (h : lower m cfg = .ok o) (layout : siteCheck o = true)
    {f : Func} (fn : f ∈ normalizedFunctions m) {block b k i}
    (hb : f.blocks[b]? = some block) (hk : block[k]? = some i)
    (body : bodyTemplate m f i = true) :
    ∃ s, SourceSite m o f block b k i s ∧ s.pc%4 = 0 ∧
      (o.text.extract (s.pc-o.link.start) (s.pc-o.link.start+s.group.size)).data =
        (raw (bodyCode m o.link f s.pc i)).toArray := by
  obtain ⟨s,src⟩ := lower_coverage h fn hb hk
  obtain ⟨_,_,_,eq,rawEq⟩ := src.code
  simp [resolvedBody,body] at eq
  obtain ⟨al,_,bytes⟩ := layout_exact layout src.member
  exact ⟨s,src,al,by rw [bytes,rawEq,← eq]⟩

end Dual
