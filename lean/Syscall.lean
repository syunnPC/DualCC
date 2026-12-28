-- SPDX-License-Identifier: Apache-2.0
import Linkage
import Exit
import OpenFlags

namespace Dual

def sysReg (a : ISA) (j : Nat) : Nat :=
  match a with
  | .amd64 => #[7,6,2,11,8,9][j]?.getD 0
  | .arm64 => j

def sysLoad (a : ISA) (d : Int) (j : Nat) :=
  match a with
  | .amd64 =>
    let loads := #[0x488b38,0x488b30,0x488b10,0x4c8b18,0x4c8b00,0x4c8b08]
    kx d ++ [x86 0x4801e8,x86 (loads[j]?.getD 0)]
  | .arm64 => ka 15 d ++ [arm 0x8b0f03b1,arm (0xf9400220+j)]

theorem sys_load_X (env : Kernel) (s : State) (j : Nat) (hj : j < 6) (d : Int) (x : W)
    (read : QuietRead s (cell (s.reg 5) d) x) :
    ∃ t, Chain .amd64 env s (sysLoad .amd64 d j) t ∧ t.storage = s.storage ∧
      t.reg (sysReg .amd64 j) = x ∧
      ∀ i < j, t.reg (sysReg .amd64 i) = s.reg (sysReg .amd64 i) := by
  obtain ⟨u,k,z,m,r⟩ := kx_value env s d
  let v := added u 0 5
  have l := add_X env u 0x48 1 0xe8 0 5 (by intro; rfl)
  have p : v.reg 0 = cell (s.reg 5) d := by
    change u.reg 0 + u.reg 5 = _
    rw [z,r 5 (by decide) (by decide),BitVec.add_comm]; rfl
  let dest := sysReg .amd64 j
  have shape : ∃ a b c, raw (sysLoad .amd64 d j) =
      raw (kx d) ++ ([0x48,1,0xe8,0x90] ++ [a,b,c,0x90]) ∧
      X64.Decodes [a,b,c] (.mem true false 8 dest 0) ∧ dest ≠ 4 ∧ dest ≠ 5 := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [sysLoad,raw_append]
    · exact ⟨72,139,56,rfl,by intro; rfl,by decide,by decide⟩
    · exact ⟨72,139,48,rfl,by intro; rfl,by decide,by decide⟩
    · exact ⟨72,139,16,rfl,by intro; rfl,by decide,by decide⟩
    · exact ⟨76,139,24,rfl,by intro; rfl,by decide,by decide⟩
    · exact ⟨76,139,0,rfl,by intro; rfl,by decide,by decide⟩
    · exact ⟨76,139,8,rfl,by intro; rfl,by decide,by decide⟩
  obtain ⟨a,b,c,eq,dec,f,g⟩ := shape
  let w := v.advance 3
  have ld : w.load (w.reg 0) 8 = some (x.toNat,w) := by
    change w.load (v.reg 0) 8 = _
    rw [p]
    exact (read.transport (t := w) m).load
  have he : X64.eval env (.mem true false 8 dest 0) w = some (w.put dest x) := by
    simp [X64.eval,State.memOp,ld,word]
  have y := x3_straight env v a b c _ _ dec he rfl
  let t := (w.put dest x).advance 1
  have kept (i) (h0 : i ≠ 0) (h1 : i ≠ 1) (hd : i ≠ dest) : t.reg i = s.reg i := by
    simp [t,w,v,added,State.advance,h0,h1,hd,r i h0 h1]
  refine ⟨t,⟨⟨44+(2+2),by rw [eq]; exact k.append (l.append y)⟩,
    kept 5 (by decide) (by decide) g.symm,kept 4 (by decide) (by decide) f.symm⟩,
    m,by simp [t,State.advance,dest],?_⟩
  intro i hi
  have distinct : sysReg .amd64 i ≠ 0 ∧ sysReg .amd64 i ≠ 1 ∧ sysReg .amd64 i ≠ dest := by
    have all : ∀ k z : Fin 6, k.val < z.val →
        sysReg .amd64 k.val ≠ 0 ∧ sysReg .amd64 k.val ≠ 1 ∧
        sysReg .amd64 k.val ≠ sysReg .amd64 z.val := by decide
    exact all ⟨i,by omega⟩ ⟨j,hj⟩ hi
  exact kept _ distinct.1 distinct.2.1 distinct.2.2

theorem sys_load_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (j : Nat) (hj : j < 6)
    (d : Int) (x : W) (read : QuietRead s (cell (s.reg 29) d) x) :
    ∃ t, Chain .arm64 env s (sysLoad .arm64 d j) t ∧ t.storage = s.storage ∧
      t.reg j = x ∧ ∀ i < j, t.reg i = s.reg i := by
  obtain ⟨u,k,z,m,r⟩ := ka_value env s ha d 15 (by decide) (by decide)
  have ua : u.pc%4 = 0 := by have : u.pc = s.pc+32 := k.1; omega
  have l := arm_add env u ua 29 (.inr rfl)
  let v := ((wrapper u).advance 4).put 17 (u.reg 29 + u.reg 15)
  have va : v.pc%4 = 0 := by change (u.pc+8)%4 = 0; omega
  let w := (wrapper v).advance 4
  have p : (wrapper v).reg 17 = cell (s.reg 29) d := by
    change u.reg 29 + u.reg 15 = _
    rw [z,r 29 (by decide) (by decide)]; rfl
  let n := 0xf9400220+j
  have dec : A64.decodeWord n.toUInt8 (byteAt n 1) (byteAt n 2) (byteAt n 3) =
      some (.mem true false 8 j 17) := by
    unfold n
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have ld : w.load ((wrapper v).reg 17) 8 = some (x.toNat,w) := by
    rw [p]; exact (read.transport (t := w) m).load
  have he : A64.eval env (.mem true false 8 j 17) (wrapper v) = some (w.put j x) := by
    change w.memOp true false j ((wrapper v).reg 17) 8 = _
    simp [State.memOp,ld,word]
  have h := arm_straight env v va _ _ _ _ _ _ dec he rfl
  have kept (i) (h1 : i ≠ 15) (h2 : i ≠ 16) (h3 : i ≠ 17) (h4 : i ≠ j) :
      (w.put j x).reg i = s.reg i := by
    simp [w,v,wrapper,page,A64.adrp,A64.setRd,State.advance,h2,h3,h4,r i h1 h2]
  exact ⟨w.put j x,⟨⟨12,by rw [sysLoad,raw_append]; exact k.append (l.append h)⟩,kept 29 (by decide) (by decide) (by decide) (by omega),
    kept 31 (by decide) (by decide) (by decide) (by omega)⟩,m,by simp,
    fun i hi => kept i (by omega) (by omega) (by omega) (by omega)⟩

def sysLoads (a : ISA) (arg : Nat → Int) (n : Nat) :=
  (List.range n).flatMap fun j => sysLoad a (arg j) j

theorem sys_loads (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (arg : Nat → Int) (val : Nat → W) (n : Nat) (hn : n ≤ 6)
    (read : ∀ j < n, QuietRead s (cell (s.reg a.fp) (arg j)) (val j)) :
    ∃ t, Chain a env s (sysLoads a arg n) t ∧ t.storage = s.storage ∧
      ∀ j < n, t.reg (sysReg a j) = val j := by
  induction n with
  | zero => exact ⟨s,Chain.nil _ _ _,rfl,by intros; omega⟩
  | succ n ih =>
    obtain ⟨u,k,m,r⟩ := ih (by omega) (fun j h => read j (by omega))
    have ld := (read n (by omega)).transport m
    rw [← k.fp] at ld
    have next : ∃ t, Chain a env u (sysLoad a (arg n) n) t ∧ t.storage = u.storage ∧
        t.reg (sysReg a n) = val n ∧ ∀ j < n, t.reg (sysReg a j) = u.reg (sysReg a j) := by
      cases a with
      | amd64 => exact sys_load_X env u n hn _ _ ld
      | arm64 => exact sys_load_A env u (k.align ha) n hn _ _ ld
    obtain ⟨t,l,v,y,z⟩ := next
    rw [sysLoads,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    refine ⟨t,k.append l,v.trans m,?_⟩
    intro j hj
    by_cases h : j = n
    · subst j; exact y
    · exact (z _ (by omega)).trans (r _ (by omega))
end Dual

namespace Dual

def argCell (i : Ins) (a : ISA) (j : Nat) :=
  match a with
  | .amd64 => slot (i.args[j]?.getD 0)
  | .arm64 => if i.sub == "openat" && j == 2 then -8 else slot (i.args[sysIndex i j]?.getD 0)

def setupSys (i : Ins) (key : Sys) :=
  sysLoads .amd64 (argCell i .amd64) key.arity ++ sysLoads .arm64 (argCell i .arm64) key.arity ++
    (kx key.x ++ ka 8 key.a)

theorem sysOp_shape (f : Func) (i : Ins) (key : Sys) :
    sysOp f i key =
    (if i.sub == "openat" then openFlags (slot (i.args[2]?.getD 0)) else []) ++
      (setupSys i key ++ (sysTail (decide (key.arity ≥ 4)) ++ writeReg f i.d)) := by
  simp only [sysOp,setupSys,sysLoads,sysLoad,argCell,doSys,List.append_assoc]

def sysNumber (a : ISA) (key : Sys) := word (match a with | .amd64 => key.x | .arm64 => key.a)
def nrReg : ISA → Nat | .amd64 => 0 | .arm64 => 8

def nativeArgs (a : ISA) (s : State) (key : Sys) :=
  match a with
  | .amd64 => xSysArgs s (decide (key.arity ≥ 4))
  | .arm64 => [0,1,2,3,4,5].map s.reg

theorem setup_sys_X (env : Kernel) (s : State) (ha : s.pc%4 = 0) (i : Ins) (key : Sys)
    (val : Nat → W) (hn : key.arity ≤ 6)
    (read : ∀ j < key.arity, QuietRead s (cell (s.reg 5) (argCell i .amd64 j)) (val j)) :
    ∃ t, Chain .amd64 env s (setupSys i key) t ∧ t.storage = s.storage ∧
      t.reg 0 = word key.x ∧ ∀ j < key.arity, t.reg (sysReg .amd64 j) = val j := by
  obtain ⟨u,k,m,r⟩ := sys_loads .amd64 env s ha (argCell i .amd64) val key.arity hn read
  obtain ⟨v,l,z,n⟩ := skip_arm_X env u (sysLoads .arm64 (argCell i .arm64) key.arity)
    (by intro p hp; simp [sysLoads,sysLoad,ka] at hp
        rcases hp with ⟨j,_,⟨k,_,rfl⟩|rfl|rfl⟩ <;> rfl)
  obtain ⟨w,g,y,st,b⟩ := kx_value env v key.x
  obtain ⟨t,h,c,o⟩ := skip_arm_X env w (ka 8 key.a) (by simp [ka,arm,Packet.family])
  have kept (j) (h0 : j ≠ 0) (h1 : j ≠ 1) (h10 : j ≠ 10) : t.reg j = u.reg j :=
    (c j h10).trans ((b j h0 h1).trans (z j h10))
  obtain ⟨count,pre⟩ := k.steps
  rw [residue_word,BitVec.ofInt_natCast] at y
  refine ⟨t,⟨⟨count + 2*(sysLoads .arm64 (argCell i .arm64) key.arity).length + (44+8),?_⟩,(kept 5 (by decide) (by decide) (by decide)).trans k.fp,
    (kept 4 (by decide) (by decide) (by decide)).trans k.sp⟩,
    o.trans (st.trans (n.trans m)),(c 0 (by decide)).trans y,?_⟩
  · simp only [setupSys,raw_append]
    exact (pre.append l).append (g.append h)
  · intro j hj
    have safe : ∀ z : Fin 6, sysReg .amd64 z.val ≠ 0 ∧ sysReg .amd64 z.val ≠ 1 ∧
        sysReg .amd64 z.val ≠ 10 := by decide
    obtain ⟨a,b,c⟩ := safe ⟨j,by omega⟩
    exact (kept _ a b c).trans (r _ hj)

theorem setup_sys_A (env : Kernel) (s : State) (ha : s.pc%4 = 0) (i : Ins) (key : Sys)
    (val : Nat → W) (hn : key.arity ≤ 6)
    (read : ∀ j < key.arity, QuietRead s (cell (s.reg 29) (argCell i .arm64 j)) (val j)) :
    ∃ t, Chain .arm64 env s (setupSys i key) t ∧ t.storage = s.storage ∧
      t.reg 8 = word key.a ∧ ∀ j < key.arity, t.reg j = val j := by
  have xs : ∀ p ∈ sysLoads .amd64 (argCell i .amd64) key.arity, p.family = "X" ∧
      accepts [29,31] p = true := by
    intro p hp
    simp [sysLoads,sysLoad,kx] at hp
    rcases hp with ⟨j,hj,rfl|rfl|rfl|⟨b,_,rfl|rfl⟩|rfl|rfl⟩
    all_goals first | exact ⟨rfl,rfl⟩ |
      (have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
       rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩)
  obtain ⟨n,u,k,ua,m,r⟩ := skip_live_A env s ha _ _ xs
  obtain ⟨v,l,z,y⟩ := sys_loads .arm64 env u ua (argCell i .arm64) val key.arity hn (by
    intro j hj
    change QuietRead u (cell (u.reg 29) _) _
    rw [r 29 (by decide)]; exact (read j hj).transport m)
  obtain ⟨j,w,g,wa,st,b⟩ := skip_live_A env v (l.align ua) (kx key.x) [0,1,2,3,4,5,29,31] (by
    intro p hp
    simp [kx] at hp
    rcases hp with rfl|rfl|rfl|⟨_,_,rfl|rfl⟩ <;> exact ⟨rfl,rfl⟩)
  obtain ⟨t,h,c,o,e⟩ := ka_value env w wa key.a 8 (by decide) (by decide)
  have kept (j) (mem : j ∈ [0,1,2,3,4,5,29,31]) : t.reg j = v.reg j := by
    have ha := mem
    simp at ha
    exact (e j (by omega) (by omega)).trans (b j mem)
  obtain ⟨count,pre⟩ := l.steps
  rw [residue_word,BitVec.ofInt_natCast] at c
  refine ⟨t,⟨⟨n+count+(j+8),?_⟩,(kept 29 (by decide)).trans (l.fp.trans (r 29 (by decide))),
    (kept 31 (by decide)).trans (l.sp.trans (r 31 (by decide)))⟩,
    o.trans (st.trans (z.trans m)),c,?_⟩
  · simp only [setupSys,raw_append]
    exact (k.append pre).append (g.append h)
  · intro i hi
    exact (kept i (by simp; omega)).trans (y i hi)

end Dual

namespace Dual

-- Only the first arity arguments are used by the service. The hardware
-- event still contains all six registers, including unspecified high lanes.
def Marshaled (key : Sys) (val : Nat → W) (args : List W) :=
  args.length = 6 ∧ ∀ j < key.arity, args[j]? = some (val j)

theorem marshaled (a : ISA) (key : Sys) (s : State) (val : Nat → W) (bound : key.arity ≤ 6)
    (h : ∀ j < key.arity, s.reg (sysReg a j) = val j) : Marshaled key val (nativeArgs a s key) := by
  constructor
  · cases a <;> rfl
  intro j hj
  rw [← h j hj]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  cases a <;> rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl |
    (simp only [nativeArgs,xSysArgs,show decide (key.arity ≥ 4) = true from decide_eq_true (by omega)]
     rfl)

theorem service (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (key : Sys)
    {rom : ROM} (code : At rom s.pc (raw (sysTail (decide (key.arity ≥ 4)))))
    (nr : s.reg (nrReg a) = sysNumber a key) {result : W} {mem : Memory}
    (response : env (sysNumber a key) (nativeArgs a s key) s.mem = some (result,mem)) :
    ∃ n t, n > 0 ∧ Run (a.machine env rom) n s t ∧ t.reg 0 = result ∧
      t.trace = s.trace ++ [.kernel (sysNumber a key) (nativeArgs a s key) result] ∧
      t.pc = s.pc+(raw (sysTail (decide (key.arity ≥ 4)))).length ∧
      t.storage = {s.storage with mem,trace := t.trace} ∧
      t.reg a.fp = s.reg a.fp ∧ t.reg a.sp = s.reg a.sp := by
  rw [← nr] at response ⊢
  cases a with
  | amd64 =>
    obtain ⟨n,t,p,h,v,_,tr,pc,st,f,b⟩ := kernel_X env _ code response
    exact ⟨n,t,p,h,v,tr,pc,st,f,b⟩
  | arm64 =>
    obtain ⟨n,t,p,h,v,_,tr,pc,st,f,b⟩ := kernel_A env ha _ code response
    exact ⟨n,t,p,h,v,tr,pc,st,f,b⟩

def systemCode (f : Func) (i : Ins) (key : Sys) :=
  setupSys i key ++ (sysTail (decide (key.arity ≥ 4)) ++ writeReg f i.d)

theorem system_run (a : ISA) (env : Kernel) {rom : ROM} (s : State) (ha : s.pc%4 = 0)
    (f : Func) (i : Ins) (key : Sys) (hn : key.arity ≤ 6) (width : (f.reg i.d).width = 8)
    (val : Nat → W) (read : ∀ j < key.arity, QuietRead s (cell (s.reg a.fp) (argCell i a j)) (val j))
    (dest : ∀ v, s.storage.valid (cell (s.reg a.fp) (slot i.d)) 8 true v)
    (code : At rom s.pc (raw (systemCode f i key))) {result : W} {mem : Memory}
    (response : ∀ args, Marshaled key val args → env (sysNumber a key) args s.mem = some (result,mem)) :
    ∃ n t args, n > 0 ∧ Run (a.machine env rom) n s t ∧ Marshaled key val args ∧
      t.pc = s.pc+(raw (systemCode f i key)).length ∧
      t.reg a.fp = s.reg a.fp ∧ t.reg a.sp = s.reg a.sp ∧
      t.storage = Storage.after {s.storage with
        mem := mem
        trace := s.trace ++ [.kernel (sysNumber a key) args result]}
        (cell (s.reg a.fp) (slot i.d)) 8 true result := by
  have pre : ∃ u, Chain a env s (setupSys i key) u ∧ u.storage = s.storage ∧
      u.reg (nrReg a) = sysNumber a key ∧ ∀ j < key.arity, u.reg (sysReg a j) = val j := by
    cases a with
    | amd64 => exact setup_sys_X env s ha i key val hn read
    | arm64 => exact setup_sys_A env s ha i key val hn read
  obtain ⟨u,k,m,r,h⟩ := pre
  have ua := k.align ha
  obtain ⟨n,first,tail⟩ := k.split (qs := sysTail (decide (key.arity ≥ 4)) ++ writeReg f i.d) code
  rw [raw_append] at tail
  obtain ⟨invoke,write⟩ := tail.split
  have args := marshaled a key u val hn h
  have memEq : u.mem = s.mem := congrArg Storage.mem m
  have trEq : u.trace = s.trace := congrArg Storage.trace m
  obtain ⟨j,v,pos,g,y,tr,pc,st,bp,sp⟩ := service a env u ua key invoke r
    (by rw [memEq]; exact response _ args)
  rw [trEq] at tr
  rw [m,tr] at st
  rw [← pc] at write
  have va : v.pc%4 = 0 := by rw [pc,Nat.add_mod,ua,raw_aligned]
  have valid : ∀ x, v.storage.valid (cell (v.reg a.fp) (slot i.d)) 8 true x := by
    intro x
    rw [bp,k.fp,st]
    exact ⟨(dest x).1,(dest x).2.1,by simp⟩
  obtain ⟨t,l,z⟩ := Seq.writeReg_value a env v va f i.d (by rw [width]; decide) valid
  obtain ⟨count,last,_⟩ := l.run write
  refine ⟨_,t,_,by omega,steps_append (steps_append first g) last,args,?_,
    l.fp.trans (bp.trans k.fp),l.sp.trans (sp.trans k.sp),?_⟩
  · simp only [l.pc,pc,k.pc,systemCode,raw_append,List.length_append,Nat.add_assoc]
  · rw [z,st,y,bp,k.fp,width]; simp [zext]

def argIndex (a : ISA) (i : Ins) (j : Nat) :=
  match a with | .amd64 => j | .arm64 => sysIndex i j

def nativeValue (a : ISA) (i : Ins) (vs : List W) (j : Nat) :=
  let x := vs[argIndex a i j]?.getD 0
  if a.arm && i.sub == "openat" && j == 2 then swapFlags x else x

theorem argument_values {rs : List Nat} {vs : List W} {f : IR.Registers}
    (h : rs.mapM f = some vs) :
    vs.length = rs.length ∧ ∀ j < rs.length, f (rs[j]?.getD 0) = some (vs[j]?.getD 0) := by
  induction rs generalizing vs with
  | nil =>
    simp only [List.mapM_nil,pure,Option.some.injEq] at h
    subst vs; simp
  | cons r rs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some,pure,Option.some.injEq] at h
    obtain ⟨v,hv,ys,hy,rfl⟩ := h
    obtain ⟨n,g⟩ := ih hy
    refine ⟨by simp [n],?_⟩
    rintro (_|j) hj
    · exact hv
    · exact g j (Nat.lt_of_succ_lt_succ hj)

theorem arg_order (a : ISA) {i : Ins} {key : Sys} (service : syscall i.sub = some key)
    {j} (hj : j < key.arity) :
    argIndex a i j < key.arity ∧ argIndex a i (argIndex a i j) = j := by
  cases a with
  | amd64 => exact ⟨hj,rfl⟩
  | arm64 =>
    by_cases clone : i.sub = "clone"
    · rw [clone] at service
      have k : key = ⟨56,220,5⟩ := (Option.some.inj service).symm
      subst key
      change j < 5 at hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [argIndex,sysIndex,clone]
    · simp [argIndex,sysIndex,clone,hj]

theorem syscall_run (a : ISA) (env : Kernel) {rom : ROM} (s : State) (ha : s.pc%4 = 0)
    (f : Func) (i : Ins) (key : Sys) (hn : key.arity ≤ 6) (width : (f.reg i.d).width = 8)
    (service : syscall i.sub = some key) (enough : key.arity ≤ i.args.size)
    {l : StackMap} (ok : l.Valid) (fp : s.reg a.fp = word l.level.fp)
    {v m tr view mode flags} (data : DataRel l v m tr s.storage view a mode flags)
    (vs : List W) (reads : i.args.toList.mapM v = some vs) (dest : i.d < l.level.count)
    (code : At rom s.pc (raw (sysOp f i key))) {result : W} (post : Memory → Memory → Prop)
    (response : ∀ input : Memory, (∀ p, l.public p → input p = m p) →
      ∃ out, (∀ args, Marshaled key (nativeValue a i vs) args →
        env (sysNumber a key) args input = some (result,out)) ∧ post input out) :
    ∃ n t args u out, n > 0 ∧ Run (a.machine env rom) n s t ∧ Marshaled key (nativeValue a i vs) args ∧
      t.pc = s.pc+(raw (sysOp f i key)).length ∧ t.reg a.fp = s.reg a.fp ∧ t.reg a.sp = s.reg a.sp ∧
      DataRel l v m tr u view a mode flags ∧ post u.mem out ∧
      t.storage = Storage.after {u with mem := out, trace := u.trace ++ [.kernel (sysNumber a key) args result]}
        (l.level.slotAddr i.d) 8 true result := by
  have reg := (argument_values reads).2
  let pre := if i.sub == "openat" then openFlags (slot (i.args[2]?.getD 0)) else []
  have start : ∃ u, Chain a env s pre u ∧ PrivateEdit l s.storage u.storage ∧
      (a = .arm64 → i.sub = "openat" →
        QuietRead u (l.atCell (-8)) (swapFlags (vs[2]?.getD 0))) := by
    unfold pre
    split
    · rename_i op
      have eq := beq_iff_eq.mp op
      have h := service
      rw [eq] at h
      have ar : key.arity = 4 := by rw [← Option.some.inj (show some (Sys.mk 257 56 4) = some key from h)]
      have arg := reg 2 (by simp; omega)
      rw [Array.getElem?_toList] at arg
      have rd := data.slot_read ok arg
      rw [← ok.level.slot_eq] at rd
      obtain ⟨u,k,ed,b,_⟩ := openFlags_run a env s ha fp (data.perms ok) _ (data.slots _ _ arg).1 _ rd
      exact ⟨u,k,ed,fun arm _ => b arm⟩
    · rename_i op
      exact ⟨s,Chain.nil _ _ _,PrivateEdit.refl _ _,fun _ e => False.elim (op (beq_iff_eq.mpr e))⟩
  obtain ⟨u,k,ed,flag⟩ := start
  have state := data.scratch ok ed
  have bp := k.fp.trans fp
  have inputs : ∀ j < key.arity,
      QuietRead u (cell (u.reg a.fp) (argCell i a j)) (nativeValue a i vs j) := by
    intro j hj
    have lim := Nat.lt_of_lt_of_le (arg_order a service hj).1 enough
    have val := reg (argIndex a i j) (by simpa using lim)
    rw [Array.getElem?_toList] at val
    have rd := state.slot_read ok val
    rw [← ok.level.slot_eq] at rd
    rw [bp]
    cases a
    · exact rd
    · by_cases e : i.sub = "openat" ∧ j = 2
      · obtain ⟨op,rfl⟩ := e
        simpa [argCell,nativeValue,ISA.arm,argIndex,sysIndex,op,StackMap.atCell] using flag rfl op
      · simpa [argCell,nativeValue,ISA.arm,argIndex,e] using rd
  obtain ⟨out,kernel,effect⟩ := response u.mem state.user
  have eq : sysOp f i key = pre ++ systemCode f i key := sysOp_shape f i key
  rw [eq] at code ⊢
  obtain ⟨n,run,tail⟩ := k.split code
  have d : cell (u.reg a.fp) (slot i.d) = l.level.slotAddr i.d := by rw [bp,ok.level.slot_eq]
  obtain ⟨j,t,args,pos,g,payload,pc,fr,sp,st⟩ := system_run a env u (k.align ha) f i key hn width _
    inputs (by rw [d]; exact state.slot_writable ok dest) tail kernel
  rw [d] at st
  exact ⟨_,t,args,u.storage,out,by omega,steps_append run g,payload,by
    rw [pc,k.pc,raw_append,List.length_append,Nat.add_assoc],fr.trans k.fp,sp.trans k.sp,state,effect,st⟩

end Dual
