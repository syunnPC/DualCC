-- SPDX-License-Identifier: Apache-2.0
import JumpSim
import Relocation
import CursorSim
import Relation
import Environment

namespace Dual

def assignedIR (q : IR.Config) (r : Nat) (x : W) (tr : List Event) :=
  {IR.update (nextIR q) r x with trace := tr}

namespace Ready
variable {a : ISA} {d : Model} {q u : IR.Config} {s : State} {i : Ins} {view : EventView} (h : Ready a d q s i view)
include h

theorem assign (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (term : i.terminal = false) (dst : (i.operands d.program).2 = some i.d)
    (ps : Code) (x : W) (tr : List Event) (eq : u = assignedIR q i.d x tr)
    (code : bodyCode d.cert.m d.link d.f (d.here q) i = ps ++ writeReg d.f i.d)
    (pre : ∃ v, Chain a env s ps v ∧ v.reg 0 = x ∧ DataRel d.stack q.active.values q.memory tr v.storage view a q.mode q.flags) :
    Advances a env d q (IR.commit d.program u) s view := by
  obtain ⟨v,k,z,m⟩ := pre
  have dest : i.d < d.stack.level.count := by rw [h.valid.count]; exact h.placed.dst dst
  have fp : cell (v.reg a.fp) (slot i.d) = d.stack.level.slotAddr i.d := by
    rw [k.fp,h.fp,h.valid.stack.level.slot_eq]
  obtain ⟨t,l,n⟩ := Seq.writeReg_value a env v (k.align h.align) d.f i.d (h.valid.width _)
    (by rw [fp]; exact m.slot_writable h.valid.stack dest)
  rw [fp,z] at n
  subst u
  refine h.finish env step term ⟨h.live.fn,h.live.locals,h.live.callers⟩
    h.running rfl rfl (t := t) (by rw [code]; exact k.append l) ?_
  change DataRel d.stack (IR.commit d.program (IR.update (nextIR q) i.d x)).active.values q.memory tr t.storage view a q.mode q.flags
  rw [h.toSimRel.assignment,n]
  exact m.write h.valid.stack dest _

theorem put (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (term : i.terminal = false) (dst : (i.operands d.program).2 = some i.d)
    (ps : Code) (x : W) (eq : IR.update (nextIR q) i.d x = u)
    (code : bodyCode d.cert.m d.link d.f (d.here q) i = ps ++ writeReg d.f i.d)
    (pre : ∃ v, Chain a env s ps v ∧ v.reg 0 = x ∧ v.storage = s.storage) :
    Advances a env d q (IR.commit d.program u) s view := by
  obtain ⟨v,k,z,m⟩ := pre
  exact h.assign env step term dst ps x q.trace eq.symm code ⟨v,k,z,by rw [m]; exact h.data⟩

theorem jump (env : Kernel) (b : Nat) (eq : gotoIR q b = u)
    (pre : ∃ n t, n > 0 ∧ Run (d.machine a env) n s t ∧
      t.pc = d.base+d.link.label d.f.id b ∧ Unchanged a s t) :
    Advances a env d q (IR.commit d.program u) s view := by
  obtain ⟨n,t,pos,run,pc,z⟩ := pre
  subst u
  rw [h.toSimRel.commit (u := gotoIR q b) rfl rfl]
  refine ⟨n,t,run,⟨h.valid,⟨h.live.fn,h.live.locals,h.live.callers⟩,
    h.typed,?_,?_,fun _ => z.fp.trans h.fp,fun _ => z.sp.trans h.sp⟩,.inl pos⟩
  · rw [z.storage]; exact h.data
  · have st : (gotoIR q b).status = .running := h.running
    simp only [Position,st]
    change t.pc = d.base+d.rva b 0
    rw [h.valid.entry,pc]

theorem bin (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (term : i.terminal = false) (dst : (i.operands d.program).2 = some i.d)
    (test : Bool) (name : String) {x y z : W} (left : q.active.values i.a = some x)
    (right : q.active.values i.b = some y)
    (value : (if test then IR.compare else IR.intOp) name ((d.f.reg i.a).width*8) x y = some z)
    (eq : IR.update (nextIR q) i.d z = u)
    (code : bodyCode d.cert.m d.link d.f (d.here q) i =
      binaryCode (slot i.a) (slot i.b) (d.f.reg i.a).width test name ++ writeReg d.f i.d) :
    Advances a env d q (IR.commit d.program u) s view :=
  h.put env step term dst _ z eq code (Seq.binary a env s h.align _ _ x y z _ (h.valid.width _)
    test name (h.toSimRel.read h.running left) (h.toSimRel.read h.running right) value)

theorem load (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (tag : i.tag = .load) (allowed : ∀ p, q.active.values i.a = some p →
      d.world.accessible q p (d.f.reg i.d).width false = true →
      AccessOK d.stack p (d.f.reg i.d).width false i.vol)
    (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
    exists_const] at he
  obtain ⟨_,_,p,ptr,_,guarded,x,read,eq⟩ := he
  have ok := allowed p ptr (Bool.and_eq_true_iff.mp (guard_true guarded)).2
  have bound := Nat.lt_of_lt_of_le (readLE_bound read) (width_bound (h.valid.width _))
  have vx : (word x).toNat = x := Nat.mod_eq_of_lt bound
  have rd : readLE q.memory p.toNat (d.f.reg i.d).width = some (word x).toNat := by rw [vx,read]
  obtain ⟨valid,post⟩ := h.data.load ok rd
  obtain ⟨v,k,z,m⟩ := Seq.load a env s h.align i.a _ (h.valid.width _) p (word x) (h.toSimRel.read h.running ptr) valid
  refine h.assign env step (by simp [Ins.terminal,tag]) (by simp [Ins.operands,tag]) _
    (word x) (observe q.trace i.vol (.read p (d.f.reg i.d).width (word x).toNat)) ?_
    (by simp only [bodyCode,tag]) ⟨v,k,z,by rw [m]; exact post⟩
  rw [← eq,vx]
  cases i.vol <;> rfl

theorem store (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (tag : i.tag = .store) (allowed : ∀ p, q.active.values i.a = some p →
      d.world.accessible q p (d.f.reg i.b).width true = true →
      AccessOK d.stack p (d.f.reg i.b).width true i.vol)
    (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
    exists_const] at he
  obtain ⟨_,_,p,ptr,_,guarded,x,src,eq⟩ := he
  have ok := allowed p ptr (Bool.and_eq_true_iff.mp (guard_true guarded)).2
  obtain ⟨valid,post⟩ := h.data.store h.valid.stack ok (h.toSimRel.bound src)
  obtain ⟨t,k,m⟩ := Seq.store a env s h.align i.a i.b _ (h.valid.width _) p x
    (h.toSimRel.read h.running ptr) (h.toSimRel.read h.running src) valid
  have shape : u = {nextIR q with
      memory := writeLE q.memory p.toNat (d.f.reg i.b).width x.toNat,
      trace := observe q.trace i.vol (.write p (d.f.reg i.b).width x.toNat)} := by
    rw [← eq]
    cases i.vol <;> rfl
  clear eq
  have unchanged : IR.commit d.program u = u := h.toSimRel.commit (by rw [shape]; rfl) (by rw [shape]; rfl)
  subst u
  refine h.finish env step (by simp [Ins.terminal,tag])
    ⟨h.live.fn,h.live.locals,h.live.callers⟩ h.running rfl rfl
    (t := t) (by simp only [bodyCode,tag]; exact k) ?_
  rw [unchanged,m]
  exact post

end Ready
end Dual

namespace Dual

theorem offset_exact (p : W) (d : Int) (k : Nat) : cell p (d+k) = cell p d + word k := by
  rw [cell,cell,residue_word,residue_word,BitVec.ofInt_add,BitVec.ofInt_natCast,BitVec.add_assoc]
  rfl

theorem symbol_exact (base : Nat) (sym : Symbol) (k : Nat) :
    word (base+sym.address k) = word (base+sym.pc) + word k := by
  apply BitVec.eq_of_toNat_eq
  simp [word,Symbol.address,BitVec.toNat_add]
  omega

theorem branch_length (p r y n : Nat) : (raw (branchCode p r y n)).length = 436 := by
  have addr (pc dst) : (raw (address pc dst)).length = 128 := by
    rw [raw_size,address_len]
  have arg : (raw (transfer (slot r))).length = 128 := by rw [raw_size]; rfl
  simp only [branchCode,gotoCode,raw_append,List.length_append,addr,arg]
  rfl

namespace Ready

variable {a : ISA} {d : Model} {q u : IR.Config} {s : State} {i : Ins} {view : EventView} (h : Ready a d q s i view)
include h

theorem header (off val : Nat) (limit : off+8 ≤ 16) (fit : val < 2^64)
    (rd : readLE d.stack.saved (d.stack.level.fp+off) 8 = some val) :
    QuietRead s (word (d.stack.level.fp+off)) (word val) := by
  have hi := h.valid.stack.level.2.2.1
  have addr : (word (d.stack.level.fp+off)).toNat = d.stack.level.fp+off :=
    Nat.mod_eq_of_lt (by omega)
  unfold QuietRead Storage.valid
  rw [addr]
  refine ⟨⟨by omega,?_,?_⟩,?_⟩
  · intro j hj
    rw [h.data.rd,Nat.add_assoc]
    exact (h.valid.stack.header _ (by omega)).1
  · intro _
    rw [show (word val).toNat = val from Nat.mod_eq_of_lt fit,← rd]
    apply readLE_ext
    intro j lo high
    exact h.data.pinned _ (.inl (.inl ⟨by omega,by omega⟩))
  · change s.storage.obs _ = _
    rw [h.data.obs]
    exact (h.valid.stack.header _ (by omega)).2

theorem leave (env : Kernel) (tag : i.tag = .ret) (discard : i.discard = true)
    (empty : d.stack.outer = []) (parent : d.stack.parent < 2^64) (ret : d.stack.ret < 2^64)
    (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  have callers : q.callers = [] := by rw [h.live.callers,empty]; rfl
  simp only [IR.evaluate,h.nohelper,tag,discard,IR.leave,callers,if_true,bind,
    Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at he
  obtain ⟨_,_,rfl⟩ := he
  have link := h.valid.stack.links
  rw [empty,stackLinks] at link
  have bp := h.header 0 _ (by decide) parent link.1
  have lr := h.header 8 _ (by decide) ret link.2
  rw [Nat.add_zero,← h.fp] at bp
  rw [word,BitVec.ofNat_add,← show s.reg a.fp = BitVec.ofNat 64 d.stack.level.fp from h.fp] at lr
  have code := h.code
  simp only [bodyCode,tag] at code
  obtain ⟨n,t,pos,k,r⟩ := epilog_run a env h.align bp lr code
  rw [← callers,h.toSimRel.commit (u := {q with status := .returned none}) rfl rfl]
  refine ⟨n,t,k,⟨h.valid,⟨h.live.fn,h.live.locals,h.live.callers⟩,
    h.typed,by rw [r.storage]; exact h.data,?_,by nofun,by nofun⟩,.inl pos⟩
  exact ⟨r.pc.trans (Nat.mod_eq_of_lt ret),r.bp,by rw [r.sp,h.fp],by nofun⟩

theorem halt (env : Kernel) (tag : i.tag = .halt)
    (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
    exists_const] at he
  obtain ⟨_,_,x,hx,rfl⟩ := he
  have code := h.code
  simp only [bodyCode,tag] at code
  obtain ⟨v,k,y,_,m⟩ := Seq.read a env s h.align _ x (h.toSimRel.read h.running hx)
  obtain ⟨n,run,tail⟩ := k.split (qs := haltTail) code
  have ex : ∃ j t, j > 0 ∧ Run (d.machine a env) j v t ∧ ExitAt a d.rom t (v.reg 0) ∧
      Unchanged a v t := by
    cases a with
    | amd64 => exact halt_X env tail
    | arm64 => exact halt_A env (k.align h.align) tail
  obtain ⟨j,t,pos,g,e,z⟩ := ex
  rw [y] at e
  rw [h.toSimRel.commit (u := {q with status := .halted x}) rfl rfl]
  exact ⟨_,t,steps_append run g,⟨h.valid,⟨h.live.fn,h.live.locals,h.live.callers⟩,
    h.typed,by rw [z.storage,m]; exact h.data,e,fun _ => z.fp.trans (k.fp.trans h.fp),
    fun _ => z.sp.trans (k.sp.trans h.sp)⟩,.inl (by omega)⟩

theorem env_step (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (tag : i.tag = .env)
    (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
    exists_const] at he
  obtain ⟨_,_,x,input,hx⟩ := he
  have dest : i.d < d.stack.level.count := by
    rw [h.valid.count]; exact h.placed.dst (by simp [Ins.operands,tag])
  have safe : SafeX (environment d.f i) := by simpa only [bodyCode,tag] using h.safe
  have doEnv (flags write : Bool) (hf : envSticky i.sub = flags)
      (hw : envWriting i.sub = write)
      (fit : write = true → x.toNat < 2^(envMap a.arm flags).length)
      (value : u = {IR.update (nextIR q) i.d (envOut write flags q.mode q.flags) with
        mode := envMode write flags q.mode x,flags := envFlags write flags q.flags x}) :
      Advances a env d q (IR.commit d.program u) s view := by
    obtain ⟨t,k,m,_⟩ := environment_run a env s h.align h.data h.valid.stack h.fp d.f i flags write
      hf hw input fit dest (h.valid.width i.d) safe
    clear hx
    subst u
    refine h.finish env step (by simp [Ins.terminal,tag]) ⟨h.live.fn,h.live.locals,h.live.callers⟩
      h.running rfl rfl (t := t) (by simp only [bodyCode,tag]; exact k) ?_
    change DataRel d.stack
      (IR.commit d.program (IR.update (nextIR q) i.d (envOut write flags q.mode q.flags))).active.values
      q.memory q.trace t.storage view a (envMode write flags q.mode x) (envFlags write flags q.flags x)
    rw [h.toSimRel.assignment]; exact m
  split at hx
  · rename_i op; exact doEnv false false (by rw [op]; rfl) (by rw [op]; rfl) (by nofun) (Option.some.inj hx).symm
  · rename_i op; exact doEnv true false (by rw [op]; rfl) (by rw [op]; rfl) (by nofun) (Option.some.inj hx).symm
  · rename_i op
    simp only [bind,Option.bind_eq_some,pure,Option.some.injEq] at hx
    obtain ⟨_,g,eq⟩ := hx
    exact doEnv false true (by rw [op]; rfl) (by rw [op]; rfl)
      (fun _ => by cases a <;> exact guard_true g) eq.symm
  · rename_i op
    simp only [bind,Option.bind_eq_some,pure,Option.some.injEq] at hx
    obtain ⟨_,g,eq⟩ := hx
    exact doEnv true true (by rw [op]; rfl) (by rw [op]; rfl)
      (fun _ => by cases a <;> exact guard_true g) eq.symm
  · contradiction

theorem end_cursor (env : Kernel) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (tag : i.tag = .vaend)
    (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,IR.effect,Ins.operands,bind,Option.bind_eq_some,
    pure,Option.some.injEq,true_and,exists_const] at he
  obtain ⟨_,_,eq⟩ := he
  have hu : nextIR q = u := eq
  clear eq
  subst u
  refine h.finish env step (by simp [Ins.terminal,tag])
    ⟨h.live.fn,h.live.locals,h.live.callers⟩ h.running rfl rfl
    (t := s) (by simp only [bodyCode,tag]; exact Chain.nil _ _ _) ?_
  rw [h.toSimRel.commit (u := nextIR q) rfl rfl]
  exact h.data

theorem transfer (env : Kernel) (tag : i.tag = .branch)
    (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
    exists_const] at he
  obtain ⟨_,_,x,reg,eq⟩ := he
  have code := h.code
  have fit := h.fit
  simp only [bodyCode,tag,branch_length] at code fit
  have pc := h.pc
  apply h.jump env (if x == 0 then i.d else i.b) eq
  have k := Seq.branch a env h.align d.base (d.here q) i.a _ _ x pc (h.valid.fits i.b)
    (h.valid.fits i.d) (by omega) (h.toSimRel.read h.running reg) code
  split <;> rename_i e <;> simpa only [e,if_true,if_false] using k

theorem indirect (env : Kernel) (tag : i.tag = .ijump)
    (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
    exists_const] at he
  obtain ⟨_,_,x,reg,b,found,eq⟩ := he
  have foundEq := Array.find?_some found
  have target : d.world.label d.f.id b = x := beq_iff_eq.mp foundEq
  have code := h.code
  simp only [bodyCode,tag] at code
  apply h.jump env b eq
  obtain ⟨n,t,pos,k,p,m⟩ := Seq.indirect a env h.align i.a x (h.toSimRel.read h.running reg) code
  rw [← target,h.valid.label] at p
  exact ⟨n,t,pos,k,p.trans (Nat.mod_eq_of_lt (h.valid.fits b)),m⟩

theorem simulate (env : Kernel) (op : Operation a d q i) (step : IR.Step d.program d.world q (IR.commit d.program u))
    (he : IR.evaluate d.program d.world q d.f i = some u) :
    Advances a env d q (IR.commit d.program u) s view := by
  cases op with
  | load tag ok => exact h.load env step tag ok he
  | store tag ok => exact h.store env step tag ok he
  | leave tag discard empty parent ret => exact h.leave env tag discard empty parent ret he
  | halt tag => exact h.halt env tag he
  | save tag ok => exact h.save_step env step tag ok he
  | restore tag ok => exact h.restore_step env step tag ok he
  | vacopy tag ok => exact h.vacopy_step env step tag ok he
  | vastart tag ok => exact h.vastart_step env step tag ok he
  | vaarg tag ok => exact h.vaarg_step env step tag ok he
  | vaend tag => exact h.end_cursor env step tag he
  | env tag => exact h.env_step env step tag he
  | branch tag => exact h.transfer env tag he
  | ijump tag => exact h.indirect env tag he
  | goto tag =>
    simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
      exists_const] at he
    obtain ⟨_,_,eq⟩ := he
    apply h.jump env i.a eq
    exact Seq.go a env h.align d.base _ _ h.pc (h.valid.fits i.a) (by
      simpa only [bodyCode,tag] using h.code)
  | unreachable tag =>
    simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
      exists_const] at he
    obtain ⟨_,_,eq⟩ := he
    contradiction
  | const tag =>
    simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
      exists_const] at he
    obtain ⟨_,_,eq⟩ := he
    apply h.put env step (by simp [Ins.terminal,tag]) (by simp [Ins.operands,tag])
      (constant i.imm) (word i.imm) eq (by simp only [bodyCode,tag])
    obtain ⟨t,k,v,m,_⟩ := Seq.literal a env s h.align i.imm
    rw [residue_word,BitVec.ofInt_natCast] at v
    exact ⟨t,k,v,m⟩
  | mov tag =>
    simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
      exists_const] at he
    obtain ⟨_,_,x,reg,eq⟩ := he
    apply h.put env step (by simp [Ins.terminal,tag]) (by simp [Ins.operands,tag])
      (readReg i.a) x eq (by simp only [bodyCode,tag])
    obtain ⟨t,k,v,_,m⟩ := Seq.read a env s h.align _ x (h.toSimRel.read h.running reg)
    exact ⟨t,k,v,m⟩
  | localAddr tag =>
    simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
      exists_const] at he
    obtain ⟨_,_,x,localEq,eq⟩ := he
    rw [h.live.locals] at localEq
    apply h.put env step (by simp [Ins.terminal,tag]) (by simp [Ins.operands,tag])
      (localCode (localOffset d.f i.a) (d.f.localAlign i.a) i.imm)
      (x+word i.imm) eq (by simp only [bodyCode,tag])
    obtain ⟨t,k,r,m⟩ := local_run a env s h.align (localOffset d.f i.a) (d.f.localAlign i.a) i.imm
    exact ⟨t,k,by rw [r,h.fp,h.valid.localAddr _ _ localEq],m⟩
  | symbol tag imp =>
    simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
      exists_const] at he
    obtain ⟨_,_,eq⟩ := he
    let target := (d.link.sym i.a).address i.imm
    apply h.put env step (by simp [Ins.terminal,tag]) (by simp [Ins.operands,tag])
      (address (d.here q) target ++ toV) (d.world.symbol i.a + word i.imm) eq (by simp only [bodyCode,tag,target])
    obtain ⟨v,k,p,m,_⟩ := Seq.symbol a env s h.align d.base _ target h.pc
    obtain ⟨t,l,r,n,_⟩ := Seq.toValue a env v (k.align h.align)
    exact ⟨t,k.append l,by rw [r,p,h.valid.symbol i.a imp]; exact symbol_exact _ _ _,n.trans m⟩
  | cast tag =>
    simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
      exists_const] at he
    obtain ⟨_,_,x,reg,eq⟩ := he
    obtain ⟨t,k,v,m,_⟩ := Seq.cast a env s h.align _ x _ (i.sub == "sext") (h.valid.width i.a)
      (h.toSimRel.read h.running reg)
    exact h.put env step (by simp [Ins.terminal,tag]) (by simp [Ins.operands,tag]) _ _
      eq (by simp only [bodyCode,tag,readReg]) ⟨t,k,v,m⟩
  | unary tag ops =>
    obtain ⟨t,k,v,_,m⟩ : ∃ t, Chain a env s (readReg i.a) t ∧
        q.active.values i.a = some (t.reg 0) ∧ t.reg 2 = s.reg 2 ∧ t.storage = s.storage := by
      have e := he
      simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
        exists_const] at e
      obtain ⟨_,_,x,reg,_⟩ := e
      obtain ⟨t,k,v,r,m⟩ := Seq.read a env s h.align _ x (h.toSimRel.read h.running reg)
      exact ⟨t,k,by rw [v]; exact reg,r,m⟩
    rcases ops with op|op
    · simp only [IR.evaluate,h.nohelper,tag,v,op,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
        exists_const,exists_eq_right] at he
      obtain ⟨_,_,_,rfl,eq⟩ := he
      obtain ⟨z,l,y,n⟩ := Seq.scalar a env t (k.align h.align) .neg
      exact h.put env step (by simp [Ins.terminal,tag]) (by simp [Ins.operands,tag])
        (readReg i.a ++ alu "neg") _ eq (by simp only [bodyCode,tag,op]) ⟨z,k.append l,y,n.trans m⟩
    · simp only [IR.evaluate,h.nohelper,tag,v,op,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
        exists_const,exists_eq_right] at he
      obtain ⟨_,_,_,rfl,eq⟩ := he
      obtain ⟨z,l,y,n⟩ := Seq.scalar a env t (k.align h.align) .inv
      exact h.put env step (by simp [Ins.terminal,tag]) (by simp [Ins.operands,tag])
        (readReg i.a ++ alu "not") _ eq (by simp only [bodyCode,tag,op]) ⟨z,k.append l,y,n.trans m⟩
  | bin tag =>
    simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
      exists_const] at he
    obtain ⟨_,_,_,x,_,y,_,val,eq⟩ := he
    exact h.bin env step (by simp [Ins.terminal,tag]) (by simp [Ins.operands,tag])
      false i.sub x y val eq (by simp only [bodyCode,tag])
  | compare tag =>
    simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
      exists_const] at he
    obtain ⟨_,_,_,x,_,y,_,val,eq⟩ := he
    exact h.bin env step (by simp [Ins.terminal,tag]) (by simp [Ins.operands,tag])
      true i.sub x y val eq (by simp only [bodyCode,tag])
  | offset tag =>
    simp only [IR.evaluate,h.nohelper,tag,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,
      exists_const] at he
    obtain ⟨_,_,_,x,_,y,eq⟩ := he
    exact h.bin env step (by simp [Ins.terminal,tag]) (by simp [Ins.operands,tag])
      false "add" x y rfl eq (by simp only [bodyCode,tag])

end Ready

theorem site_sim (a : ISA) (env : Kernel) {view : EventView} {d : Model} {q q' : IR.Config} {s : State}
    (check : Checked d.cert) (rel : SimRel a d q s view) (site : Covered a d q)
    (step : IR.Step d.program d.world q q') : Advances a env d q q' s view := by
  cases step with
  | @perform u pending =>
    have step := IR.Step.perform pending
    simp only [IR.pending,bind,Option.bind_eq_some] at pending
    obtain ⟨_,g,⟨f,i⟩,look,eval⟩ := pending
    have run : q.status = .running := by
      have ok := guard_true g
      cases eq : q.status <;> rw [eq] at ok <;> first | rfl | contradiction
    obtain ⟨rfl,placed⟩ := site f i look
    exact (rel.ready check run placed.toLocated).simulate env placed.op step eval

end Dual
