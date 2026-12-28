-- SPDX-License-Identifier: Apache-2.0
import MultiFrameSim
import NormalizeSim
import Startup

namespace Dual.Interproc

theorem source_execution {a env view d c w q u t s n} (checked : Checked d.cert)
    (support : Normalization.Supports d.cert w d.world q n)
    (start : Normalization.Aligned d.cert.m q t) (source : IR.Typed d.cert.m q)
    (rel : Related a d c t s view) (sites : ∀ j, Along a env view d j c t)
    (steps : Steps d.cert.m w n q u) :
    ∃ j v last k z, n ≤ j ∧ Steps d.cert.program d.world j t v ∧
      Normalization.Aligned d.cert.m u v ∧ last.stack.ret = c.stack.ret ∧
      Run (d.machine a env) k s z ∧ Related a d last v z view ∧ view.events z.trace = u.trace := by
  have typed : IR.Typed d.cert.program t := by
    obtain ⟨_,_,r⟩ := rel
    exact r.typed
  obtain ⟨j,v,le,p,aligned,_,tr,_⟩ := normalize_sim support start source typed steps
  obtain ⟨last,path⟩ := (sites j).path p
  obtain ⟨k,z,run,out,_⟩ := interproc_run_sim checked rel path
  exact ⟨j,v,last,k,z,le,p,aligned,path.root,run,out,out.trace.trans tr⟩

-- Entry preconditions refer to the computed memory image, before choosing
-- any execution of the decoded callee code.
structure Root (a : ISA) (view : EventView) (d : ModuleModel) (c : FrameState)
    (q : IR.Config) (s : State) (link : Nat) (p : Prepared) : Prop where
  target : c.fn.id = Startup.target d.cert.m
  member : c.fn ∈ d.cert.program.funcs
  prep : preparedFor d.cert.m c.fn.id = some p
  framed : p.fr.leaf = false
  enter : EnterOK a s d.cert.m p.fr
  history : c.history (enteredStorage a s d.cert.m p.fr).mem
  valid : (d.focus c.fn (c.atMem (enteredStorage a s d.cert.m p.fr).mem)).Valid
  live : Live (c.model d) q
  root : c.stack.outer = []
  ret : c.stack.ret = link
  running : q.status = .running
  block : q.active.block = 0
  index : q.active.index = 0
  typed : IR.Typed d.cert.program q
  data : DataRel (c.atMem (enteredStorage a s d.cert.m p.fr).mem) q.active.values
    q.memory q.trace (enteredStorage a s d.cert.m p.fr) view a q.mode q.flags
  fp : newFrame a s = word c.stack.level.fp
  sp : newFrame a s - word p.fr.depth = word c.stack.level.sp

theorem root_entry {a view d c q s link p} (env : Kernel) (checked : Checked d.cert)
    (ok : Root a view d c q s link p)
    (pc : s.pc = d.base+(d.cert.out.link.sym (Startup.target d.cert.m)).pc) :
    ∃ k z, 0 < k ∧ Run (d.machine a env) k s z ∧ Related a d c q z view := by
  obtain ⟨aligned,bytes,after⟩ := lower_entry checked.lower checked.layout ok.member ok.prep ok.framed d.base
  rw [← ok.target] at pc
  have ha : s.pc%4 = 0 := by rw [pc,Nat.add_mod,show d.base%4 = 0 from ok.valid.bias,aligned]
  rw [← pc] at bytes
  obtain ⟨k,z,pos,run,fp,sp,st⟩ := enter_run a env s ha _ _ ok.enter
  refine ⟨k,z,pos,run.2 _ bytes,_,ok.history,ok.valid,⟨ok.live.fn,ok.live.locals,ok.live.callers⟩,ok.typed,?_,?_,
    fun _ => fp.trans ok.fp,fun _ => sp.trans ok.sp⟩
  · rw [st]; exact ok.data
  · simp only [Position,ok.running,Model.here,ok.block,ok.index]
    rw [ok.valid.entry,run.1,pc,Nat.add_assoc,after]
    rfl

def ReadyRoot (a : ISA) (env : Kernel) (view : EventView) (d : ModuleModel)
    (s : State) (argc : W) (pairs : Nat → W × W) (q : IR.Config) :=
  ∀ u t : State, ∀ link, u.reg a.fp = s.reg a.sp-16 → u.reg a.sp = u.reg a.fp-word 352 →
    u.storage = Startup.initial a s false d.cert.cfg.biased d.base d.cert.m.relocs pairs →
    Startup.Jumped a (d.cert.rom d.base) u t
      (word (d.base+(d.cert.out.link.sym (Startup.target d.cert.m)).pc))
      (Startup.crt d.cert.m) (s.reg a.sp) argc link →
    ∃ c p, Root a view d c q t link p ∧ ∀ j, Along a env view d j c q

theorem linux_run {a env view d w q u t s n argc pairs result} (checked : Checked d.cert)
    (linux : d.cert.m.win = false) (exe : d.cert.m.shared = false)
    (pc : s.pc = d.base + d.cert.m.page)
    (ok : Startup.EntryOK a s d.base d.cert.out.link (Startup.target d.cert.m) d.cert.m.relocs
      (Startup.crt d.cert.m) d.cert.cfg.biased argc pairs)
    (root : ReadyRoot a env view d s argc pairs t)
    (support : Normalization.Supports d.cert w d.world q n)
    (start : Normalization.Aligned d.cert.m q t) (source : IR.Typed d.cert.m q)
    (steps : Steps d.cert.m w n q u) (ret : u.status = .returned (some result))
    (nr : NoExitReturn a env) :
    ∃ k z, 0 < k ∧ Run (d.machine a env) k s z ∧ d.machine a env z = none ∧
      view.events z.trace = u.trace ∧ ExitAt a (d.cert.rom d.base) z result := by
  obtain ⟨fn,next,code⟩ := Startup.lower_startup checked.lower checked.layout linux d.base
  simp only [exe,Bool.false_eq_true,if_false] at code
  obtain ⟨i,x,y,link,pi,r,fp,sp,st,jump⟩ := Startup.entry env pc ok code
  obtain ⟨c,p,init,sites⟩ := root x y link fp sp st jump
  obtain ⟨j,b,pj,g,rel⟩ := root_entry env checked init (jump.pc.trans (Nat.mod_eq_of_lt ok.fit))
  obtain ⟨_,v,last,k,z,_,_,aligned,back,m,h,tr⟩ :=
    source_execution checked support start source rel sites steps
  have pos := h.position
  simp only [Position,aligned.status,ret] at pos
  have linkPC : z.pc = link := pos.1.trans (back.trans init.ret)
  obtain ⟨l,f,pl,e,exit,stop,same⟩ := Startup.exit_group env jump linkPC nr
  rw [pos.2.2.2 result rfl] at exit
  exact ⟨_,f,by omega,steps_append (steps_append (steps_append r g) m) e,stop,
    (congrArg view.events (congrArg Storage.trace same)).trans tr,exit⟩

end Dual.Interproc
