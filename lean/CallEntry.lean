-- SPDX-License-Identifier: Apache-2.0
import Call
import Placement

namespace Dual

def targetSetup (l : Link) (pc : Nat) (i : Ins) :=
  if i.tag == .icall then ptrReg i.a else address pc ((l.sym i.a).address 0)

def throughCall (l : Link) (pc depth : Nat) (c : Call) :=
  targetSetup l pc c.i ++ stageCall ++ callArgs depth c ++ invoke

def afterCall (m : Module) (c : Call) :=
  resultTransfer m c.a c.i.d c.i.discard false ++ resultTransfer m c.x c.i.d c.i.discard false

theorem call_body_exact {m : Module} {l : Link} {f : Func} {p : Prepared} {block b k pc i c}
    (call : (p.calls[b]?.getD #[])[k]?.join = some c)
    (expand : bodyTemplate m f i = false)
    (internal : c.i.tag ≠ .icall → m.imported c.i.a = false ∧ (l.sym c.i.a).len ≠ 0) :
    resolvedBody m l f p block b k pc i =
      some (throughCall l pc p.fr.depth c ++ afterCall m c) := by
  have sel : ∃ g, (select m {p.fr with f} block b k i (some c)).toOption = some [g] ∧
      g.frags = callCode m p.fr c := ⟨_,rfl,rfl⟩
  obtain ⟨g,sg,frags⟩ := sel
  simp only [resolvedBody,expand,Bool.false_eq_true,if_false,call,sg,bind,Option.bind,frags]
  by_cases ind : c.i.tag = .icall
  · have yes : (c.i.tag == Tag.icall) = true := by rw [ind]; rfl
    simp only [callCode,yes,throughCall,targetSetup,callArgs,afterCall,resolveCode,encodeFrag,
      beq_self_eq_true,if_true,bind,Option.bind,pure,List.cons_append,List.nil_append,List.append_nil,List.append_assoc]
  · obtain ⟨localFn,len⟩ := internal ind
    have no : (c.i.tag == Tag.icall) = false := by cases e : c.i.tag <;> first | rfl | contradiction
    simp only [callCode,no,localFn,throughCall,targetSetup,callArgs,afterCall,
      resolveCode,resolve,encodeFrag,beq_eq_false_iff_ne.mpr len,Bool.false_eq_true,if_false,bind,
      Option.bind,pure,Except.toOption,Symbol.address,List.cons_append,List.nil_append,List.append_nil,List.append_assoc]

structure CallAt (cert : Certificate) (base pc depth : Nat) (c : Call) : Prop where
  align : (base+pc)%4 = 0
  loaded : At (cert.rom base) (base+pc) (raw (throughCall cert.out.link pc depth c))
  suffix : At (cert.rom base) (base+pc+(raw (throughCall cert.out.link pc depth c)).length)
    (raw (afterCall cert.m c))

theorem lower_call {cert : Certificate} (lowered : lower cert.m cert.cfg = .ok cert.out)
    (layout : siteCheck cert.out = true) {f : Func} (fn : f ∈ cert.program.funcs)
    {block b k i} (hb : f.blocks[b]? = some block) (hk : block[k]? = some i)
    {p c} (prepared : preparedFor cert.m f.id = some p) (call : (p.calls[b]?.getD #[])[k]?.join = some c)
    (expand : bodyTemplate cert.m f i = false)
    (internal : c.i.tag ≠ .icall → cert.m.imported c.i.a = false ∧ (cert.out.link.sym c.i.a).len ≠ 0)
    (base : Nat) (bias : base%4 = 0) :
    let pc := cert.out.rva cert.out.index f.id b k
    CallAt cert base pc p.fr.depth c ∧
    (i.terminal = false → cert.out.rva cert.out.index f.id b (k+1) =
      pc + (raw (throughCall cert.out.link pc p.fr.depth c)).length + (raw (afterCall cert.m c)).length) := by
  obtain ⟨s,src⟩ := lower_coverage lowered fn hb hk
  obtain ⟨p',ps,prep,body,eq⟩ := src.code
  cases Option.some.inj (prepared.symm.trans prep)
  rw [call_body_exact call expand internal] at body
  cases body
  rw [raw_append] at eq
  have bytes := site_loaded layout src.member base
  rw [eq] at bytes
  obtain ⟨al,len,_⟩ := layout_exact layout src.member
  rw [eq,List.length_append] at len
  dsimp only
  rw [← src.pc]
  exact ⟨⟨by rw [Nat.add_mod,bias,al],bytes.split.1,bytes.split.2⟩,
    fun term => by rw [(src.next term).2,← len,Nat.add_assoc]⟩

end Dual

namespace Dual

def returnPC (l : Link) (base pc depth : Nat) (c : Call) :=
  base+pc+(raw (throughCall l pc depth c)).length

theorem call_entry_run {cert : Certificate} (lowered : lower cert.m cert.cfg = .ok cert.out)
    (layout : siteCheck cert.out = true) {g : Func} (fn : g ∈ cert.program.funcs)
    {p : Prepared} (prep : preparedFor cert.m g.id = some p) (framed : p.fr.leaf = false)
    {base pc depth c} (site : CallAt cert base pc depth c) (bias : base%4 = 0)
    (fit : base + (cert.out.link.sym g.id).pc < 2^64)
    (a : ISA) (env : Kernel) (s : State) (start : s.pc = base+pc)
    (direct : c.i.tag ≠ .icall → c.i.a = g.id)
    (indirect : c.i.tag = .icall → QuietRead s (cell (s.reg a.fp) (slot c.i.a))
      (word (base+(cert.out.link.sym g.id).pc)))
    (ok : CallOK a s depth c (word (base+(cert.out.link.sym g.id).pc)))
    (access : ∀ t, Passed a s t depth c (word (base+(cert.out.link.sym g.id).pc))
      (word (returnPC cert.out.link base pc depth c)) → EnterOK a t cert.m p.fr) :
    ∃ n t u, 0 < n ∧ Run (a.machine env (cert.rom base)) n s u ∧
      Passed a s t depth c (word (base+(cert.out.link.sym g.id).pc))
        (word (returnPC cert.out.link base pc depth c)) ∧
      u.pc = base + cert.out.link.label g.id 0 ∧
      u.reg a.fp = newFrame a t ∧ u.reg a.sp = newFrame a t - word p.fr.depth ∧
      u.storage = enteredStorage a t cert.m p.fr := by
  let target := word (base+(cert.out.link.sym g.id).pc)
  have ha : s.pc%4 = 0 := start.symm ▸ site.align
  have setup : ∃ t, Chain a env s (targetSetup cert.out.link pc c.i) t ∧
      t.reg a.tmp = target ∧ t.storage = s.storage := by
    unfold targetSetup
    split
    · rename_i h
      have ind : c.i.tag = .icall := by cases e : c.i.tag <;> rw [e] at h <;> first | rfl | contradiction
      obtain ⟨t,r,v,m,_⟩ := Seq.pointer a env s ha _ _ (indirect ind)
      exact ⟨t,r,v,m⟩
    · rename_i h
      have ne : c.i.tag ≠ .icall := fun e => h (by rw [e]; rfl)
      rw [direct ne,Symbol.address,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      obtain ⟨t,r,v,m,_⟩ := Seq.symbol a env s ha _ _ (cert.out.link.sym g.id).pc start
      exact ⟨t,r,v,m⟩
  obtain ⟨n,t,pos,run,pass⟩ := call_run a env ha depth c target ok _ setup
    (by rw [start]; exact site.loaded)
  have link : returnPC cert.out.link base pc depth c =
      s.pc+(raw (targetSetup cert.out.link pc c.i ++ stageCall ++ callArgs depth c)).length+68 := by
    rw [returnPC,throughCall,raw_append,List.length_append,start,Nat.add_assoc (base+pc)]
    rfl
  rw [← link] at pass
  have next : t.pc = base+(cert.out.link.sym g.id).pc := pass.pc.trans (Nat.mod_eq_of_lt fit)
  obtain ⟨align,code,last⟩ := lower_entry lowered layout fn prep framed base
  obtain ⟨j,u,_,steps,values⟩ := enter_run a env t (by rw [next,Nat.add_mod,bias,align]) _ _ (access t pass)
  rw [← next] at code
  exact ⟨_,t,u,by omega,steps_append run (steps.2 _ code),pass,
    by rw [steps.1,next,Nat.add_assoc,last],values⟩

end Dual
