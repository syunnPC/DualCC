-- SPDX-License-Identifier: Apache-2.0
import EnvCalc

namespace Dual

theorem projected_pair (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (body : Bool → Code)
    (safe : SafeX (project false (body false) ++ project true (body true))) (post : Storage → Prop)
    (active : ∀ u : State, u.pc%4 = 0 → u.reg a.fp = s.reg a.fp → u.storage = s.storage →
      ∃ t, CodePath a true env u (body a.arm) t ∧ post t.storage) :
    ∃ t, Chain a env s (project false (body false) ++ project true (body true)) t ∧ post t.storage := by
  cases a
  · obtain ⟨u,k,z⟩ := active s ha rfl rfl
    obtain ⟨t,g,m,_⟩ := project_other .amd64 env u (k.align ha) (body true) (by nofun)
    exact ⟨t,k.toChain.append g,m.symm ▸ z⟩
  · obtain ⟨u,k,m,_⟩ := project_other .arm64 env s ha (body false) (by
      intro _ p hp hx
      exact safe p (List.mem_append_left _ (List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr hx⟩)) hx)
    obtain ⟨t,g,z⟩ := active u (k.align ha) k.fp m
    exact ⟨t,k.append g.toChain,z⟩

theorem Projected.norm32 (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (sign : Bool) :
    ∃ t, CodePath a true env s (norm 4 sign) t ∧
      t.reg 0 = (if sign then sext 32 (s.reg 0) else zext 32 (s.reg 0)) ∧ t.storage = s.storage := by
  cases a <;> cases sign
  · let u := (s.advance 3).put 0 (zext 32 (s.reg 0))
    have k := x2_fall env (s := s) (t := u) (a := 137) (b := 192)
      (op := .mov 0 0 true) (by intro; rfl) rfl rfl
    exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl⟩
  · let u := (s.advance 3).put 0 (sext 32 (s.reg 0))
    have k := x2_fall env (s := s) (t := u) (a := 72) (b := 152)
      (op := .ext 32 true) (by intro; rfl) rfl rfl
    exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl⟩
  · have k := arm_straight env s ha 224 3 0 42 (.ext 32 false)
      (((wrapper s).advance 4).put 0 (zext 32 (s.reg 0))) rfl rfl rfl
    exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl⟩
  · have k := arm_straight env s ha 0 124 64 147 (.ext 32 true)
      (((wrapper s).advance 4).put 0 (sext 32 (s.reg 0))) rfl rfl rfl
    exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl⟩

theorem Projected.unsigned (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    {w : Nat} (hw : Width w) :
    ∃ t, CodePath a true env s (norm w false) t ∧
      t.reg 0 = zext (w*8) (s.reg 0) ∧ t.storage = s.storage := by
  simp only [Width,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · cases a
    · have k := x3_straight env s 15 182 192 (.ext 8 false) ((s.advance 3).put 0 (zext 8 (s.reg 0)))
        (by intro; rfl) rfl rfl
      exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl⟩
    · have k := arm_straight env s ha 0 28 0 83 (.ext 8 false)
        (((wrapper s).advance 4).put 0 (zext 8 (s.reg 0))) rfl rfl rfl
      exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl⟩
  · cases a
    · have k := x3_straight env s 15 183 192 (.ext 16 false) ((s.advance 3).put 0 (zext 16 (s.reg 0)))
        (by intro; rfl) rfl rfl
      exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl⟩
    · have k := arm_straight env s ha 0 60 0 83 (.ext 16 false)
        (((wrapper s).advance 4).put 0 (zext 16 (s.reg 0))) rfl rfl rfl
      exact ⟨_,⟨⟨⟨_,k⟩,rfl,rfl⟩⟩,rfl,rfl⟩
  · exact Projected.norm32 a env s ha false
  · exact ⟨s,.nil _ _ _ _,(zext_same (s.reg 0).isLt).symm,rfl⟩

theorem Projected.writeReg (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (f : Func) (d : Nat) (width : Width (f.reg d).width)
    (dest : ∀ v, s.storage.valid (cell (s.reg a.fp) (slot d)) 8 true v) :
    ∃ t, CodePath a true env s (writeReg f d) t ∧
      t.storage = s.storage.after (cell (s.reg a.fp) (slot d)) 8 true (zext ((f.reg d).width*8) (s.reg 0)) := by
  obtain ⟨u,k,r,m⟩ := Projected.unsigned a env s ha width
  obtain ⟨t,g,z⟩ := Projected.write a true env u (k.align ha) (slot d) (by rw [k.fp,m]; exact dest _)
  exact ⟨t,k.append g,by rw [z,k.fp,r,m]⟩

def envEnd (arm64 flags write : Bool) :=
  if !write then [] else setEnvCode arm64 flags ++ constant 0

def envBody (f : Func) (i : Ins) (flags write arm64 : Bool) :=
  ((getEnvCode arm64 flags ++ writeSlot (-8)) ++ envCalc arm64 flags write i.a ++
    readSlot (-16)) ++ envEnd arm64 flags write ++ writeReg f i.d

theorem environment_shape (f : Func) (i : Ins) (flags write : Bool)
    (hf : envSticky i.sub = flags) (hw : envWriting i.sub = write) :
    environment f i = project false (envBody f i flags write false) ++
      project true (envBody f i flags write true) := by
  cases write <;> simp only [environment,hf,hw,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    envBody,envCalc,envLoop,envPart,envEnd,getEnvCode,setEnvCode,List.append_assoc,if_true,if_false,Bool.false_eq_true]

def envOut (write flags : Bool) (mode fl : W) :=
  if write then (0 : W) else if flags then fl else mode

def envMode (write flags : Bool) (mode x : W) := if write then if flags then mode else x else mode
def envFlags (write flags : Bool) (fl x : W) := if write then if flags then x else fl else fl

theorem DataRel.setEnv {l v m tr st view a mode fl} (h : DataRel l v m tr st view a mode fl)
    (flags : Bool) (x : W) (fit : x.toNat < 2^(envMap a.arm flags).length) :
    DataRel l v m tr (st.replaceEnv a flags (envWrite a.arm flags (nativeEnv a flags st) x))
      view a (if flags then mode else x) (if flags then x else fl) := by
  have k := h.fp.update flags x fit
  unfold Storage.replaceEnv at *
  cases a <;> cases flags <;> exact ⟨h.slots,h.user,h.pinned,h.trace,h.rd,h.wr,h.obs,k,h.warm⟩

def envUpdate (a : ISA) (flags write : Bool) (x : W) (st : Storage) :=
  if write then st.replaceEnv a flags (envWrite a.arm flags (nativeEnv a flags st) x) else st

structure EnvExact (a : ISA) (flags write : Bool) (x : W) (st u : Storage) : Prop where
  control : u.control = (envUpdate a flags write x st).control
  status : u.status = (envUpdate a flags write x st).status
  vec : u.vec = st.vec

theorem EnvExact.untouched {a flags write x st u} (h : EnvExact a flags write x st u)
    (j : Nat) (off : j ∉ envMap a.arm flags) :
    (nativeEnv a flags u).getLsbD j = (nativeEnv a flags st).getLsbD j := by
  have eq : nativeEnv a flags u = nativeEnv a flags (envUpdate a flags write x st) := by
    unfold nativeEnv; rw [h.control,h.status]
  rw [eq]
  cases write
  · rfl
  · have set : nativeEnv a flags (envUpdate a flags true x st) =
        envWrite a.arm flags (nativeEnv a flags st) x := by cases a <;> cases flags <;> rfl
    rw [set]; exact env_untouched _ _ _ _ _ off

theorem env_end_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    {l v m tr view mode fl} (h : DataRel l v m tr s.storage view a mode fl) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (flags write : Bool) (x : W)
    (fit : write = true → x.toNat < 2^(envMap a.arm flags).length)
    (val : s.reg 0 = envResult a.arm flags write (nativeEnv a flags s.storage) x) :
    ∃ t, CodePath a true env s (envEnd a.arm flags write) t ∧ t.reg 0 = envOut write flags mode fl ∧
      DataRel l v m tr t.storage view a (envMode write flags mode x) (envFlags write flags fl x) ∧
      EnvExact a flags write x s.storage t.storage := by
  cases write
  · refine ⟨s,.nil _ _ _ _,?_,h,rfl,rfl,rfl⟩
    cases flags
    · exact val.trans h.fp.mode_eq.symm
    · exact val.trans h.fp.flags_eq.symm
  · have state := h.setEnv flags x (fit rfl)
    have value : s.reg 0 = envWrite a.arm flags (nativeEnv a flags s.storage) x := val
    rw [← value] at state
    obtain ⟨u,k,ed⟩ := setEnv_run a env s ha flags (-64) (by decide) fp (h.perms ok)
      (by intro eq; subst a; rw [value]; exact mxcsr_bound flags _ x (h.fp.reserved rfl))
    obtain ⟨t,g,r,m⟩ := Projected.const a true env u (k.align ha) 0
    refine ⟨t,k.append g,r,by rw [m]; exact state.scratch ok ed,?_⟩
    rw [m,ed.same,value]
    cases a <;> cases flags <;> exact ⟨rfl,rfl,rfl⟩

theorem env_compute (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    {l v m tr view mode fl} (h : DataRel l v m tr s.storage view a mode fl) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (flags write : Bool) {r : Nat} {x : W} (input : v r = some x) :
    ∃ t, CodePath a true env s ((getEnvCode a.arm flags ++ writeSlot (-8)) ++
      envCalc a.arm flags write r ++ readSlot (-16)) t ∧
      t.reg 0 = envResult a.arm flags write (nativeEnv a flags t.storage) x ∧
      DataRel l v m tr t.storage view a mode fl ∧ PrivateEdit l s.storage t.storage := by
  obtain ⟨u,k,z,ed⟩ := getEnv_run a env s ha flags (-64) (by decide) fp (h.perms ok) h.fp.reserved
  have hu := h.scratch ok ed
  have rd := hu.slot_read ok input
  rw [← ok.level.slot_eq] at rd
  have init := Known.single (hu.slots _ _ input).1 rd
  obtain ⟨w,g,y⟩ := scratch_write a true env (k.align ha) (k.fp.trans fp) (hu.perms ok)
    (d := -8) (by decide)
  have about := init.write (hu.perms ok) (d := -8) (by decide) (u.reg 0)
  have edit : PrivateEdit l u.storage w.storage := by rw [y]; exact .write ok (by decide) _
  rw [← y] at about
  have low : slot r ≠ -8 := by unfold slot; omega
  obtain ⟨out,c,eq⟩ := env_calc_run a.arm flags write
    (v := setWord (oneWord (slot r) x) (-8) (u.reg 0)) (old := u.reg 0) (r := r) (x := x)
    rfl (by simp [setWord,oneWord,low])
  have kg := k.append g
  obtain ⟨v',j,ef,facts⟩ := c a true env l w (kg.align ha) (kg.fp.trans fp) (edit.perms (hu.perms ok)) about
  have kgj := kg.append j
  obtain ⟨t,n,r0,_,st⟩ := Projected.read a true env v' (kgj.align ha) _ _ (facts.read (kgj.fp.trans fp) eq)
  have total := (ed.trans edit).trans ef
  refine ⟨t,kgj.append n,?_,by rw [st]; exact h.scratch ok total,by rw [st]; exact total⟩
  rw [r0,z,st,total.same]; rfl

theorem environment_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    {l v m tr view mode fl} (h : DataRel l v m tr s.storage view a mode fl) (ok : l.Valid)
    (fp : s.reg a.fp = word l.level.fp) (f : Func) (i : Ins) (flags write : Bool)
    (hf : envSticky i.sub = flags) (hw : envWriting i.sub = write)
    {x : W} (input : v i.a = some x) (fit : write = true → x.toNat < 2^(envMap a.arm flags).length)
    (dest : i.d < l.level.count) (width : Width (f.reg i.d).width) (safe : SafeX (environment f i)) :
    ∃ t, Chain a env s (environment f i) t ∧
      DataRel l (putValue v i.d (zext ((f.reg i.d).width*8) (envOut write flags mode fl))) m tr t.storage view a
        (envMode write flags mode x) (envFlags write flags fl x) ∧
      EnvExact a flags write x s.storage t.storage := by
  rw [environment_shape f i flags write hf hw] at safe ⊢
  apply projected_pair a env s ha (envBody f i flags write) safe
    (fun st => DataRel l (putValue v i.d (zext ((f.reg i.d).width*8) (envOut write flags mode fl))) m tr st view a
      (envMode write flags mode x) (envFlags write flags fl x) ∧ EnvExact a flags write x s.storage st)
  intro u ua bp st
  obtain ⟨v',k,z,state,ed⟩ := env_compute a env u ua (by rw [st]; exact h) ok (bp.trans fp) flags write input
  obtain ⟨w,g,r,hw,native⟩ := env_end_run a env v' (k.align ua) state ok (k.fp.trans (bp.trans fp)) flags write x fit z
  have addr : cell (w.reg a.fp) (slot i.d) = l.level.slotAddr i.d := by rw [g.fp,k.fp,bp,fp,ok.level.slot_eq]
  obtain ⟨t,j,n⟩ := Projected.writeReg a env w ((k.append g).align ua) f i.d width
    (by rw [addr]; exact hw.slot_writable ok dest)
  rw [addr,r] at n
  refine ⟨t,(k.append g).append j,by rw [n]; exact hw.write ok dest _,?_⟩
  rw [ed.same,st] at native
  rw [n]
  cases a <;> cases flags <;> cases write <;> exact ⟨native.control,native.status,native.vec⟩

end Dual
