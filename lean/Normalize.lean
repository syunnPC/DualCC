-- SPDX-License-Identifier: Apache-2.0
import Expansion
import Relation

namespace Dual.Normalization

def OpAt (m : Module) (fn b k : Nat) (i : Ins) :=
  ∃ f block, m.funcs.find? (·.id == fn) = some f ∧ f.blocks[b]? = some block ∧ block[k]? = some i

def write (m : Module) (q : IR.Config) (r : Nat) (x : W) :=
  IR.commit m (IR.update (nextIR q) r x)

theorem written (m : Module) (q : IR.Config) (r : Nat) (x : W) :
    (write m q r x).active.values r = some (zext (IR.width m q r) x) := by
  change (if r == r then some x else q.active.values r).map (zext (IR.width m q r)) = _
  simp

theorem other {m : Module} {q : IR.Config} (typed : IR.Typed m q) (r : Nat) (x : W)
    {j : Nat} (ne : j ≠ r) : (write m q r x).active.values j = q.active.values j := by
  change (if j == r then some x else q.active.values j).map (zext (IR.width m q j)) = _
  rw [if_neg (by simpa using ne)]
  cases h : q.active.values j with
  | none => rfl
  | some y => rw [Option.map,zext_same (typed _ _ h)]

theorem fire {m : Module} {q : IR.Config} (w : IR.World) (run : q.status = .running)
    {i : Ins} (loc : OpAt m q.active.fn q.active.block q.active.index i)
    {u : IR.Config} (eval : ∀ f, IR.evaluate m w q f i = some u) :
    IR.Step m w q (IR.commit m u) := by
  obtain ⟨f,b,fn,block,ins⟩ := loc
  have look : IR.lookup m q = some (f,i) := by
    simp only [IR.lookup,fn,bind,Option.bind,block,ins]; rfl
  apply IR.Step.perform
  simp only [IR.pending,run,look,bind,Option.bind]
  exact eval f

def literal (r n : Nat) : Ins := {tag := .const,d := r,imm := n}
def bits (r s : Nat) : Ins := {tag := .cast,sub := "bits",d := r,a := s}
def xorOp (r s t : Nat) : Ins := {tag := .bin,sub := "xor",d := r,a := s,b := t}
def equal (r s t : Nat) : Ins := {tag := .icmp,sub := "eq",d := r,a := s,b := t}
def test (r yes no : Nat) : Ins := {tag := .branch,d := no,a := r,b := yes}
def jump (b : Nat) : Ins := {tag := .goto,a := b}

variable {m : Module} {q : IR.Config} {r n s t : Nat} {x y : W}

theorem literal_step (w : IR.World) (run : q.status = .running)
    (loc : OpAt m q.active.fn q.active.block q.active.index (literal r n)) :
    IR.Step m w q (write m q r (word n)) :=
  fire w run loc (u := IR.update (nextIR q) r (word n)) (fun _ => rfl)

theorem bits_step (w : IR.World) (run : q.status = .running)
    (loc : OpAt m q.active.fn q.active.block q.active.index (bits r s)) (arg : q.active.values s = some x) :
    IR.Step m w q (write m q r x) := by
  refine fire w run loc (u := IR.update (nextIR q) r x) ?_
  intro f
  change (do
    let _ ← [s].mapM q.active.values
    let v ← q.active.values s
    some (IR.update (nextIR q) r v)) = _
  simp [arg,List.mapM,List.mapM.loop]

theorem xor_step (w : IR.World) (run : q.status = .running)
    (loc : OpAt m q.active.fn q.active.block q.active.index (xorOp r s t))
    (u : q.active.values s = some x) (v : q.active.values t = some y) :
    IR.Step m w q (write m q r (x ^^^ y)) := by
  refine fire w run loc (u := IR.update (nextIR q) r (x ^^^ y)) ?_
  intro f
  change (do
    let _ ← [s,t].mapM q.active.values
    let a ← q.active.values s
    let b ← q.active.values t
    some (IR.update (nextIR q) r (a ^^^ b))) = _
  simp [u,v,List.mapM,List.mapM.loop]

theorem eq_step (w : IR.World) (run : q.status = .running)
    (loc : OpAt m q.active.fn q.active.block q.active.index (equal r s t))
    (u : q.active.values s = some x) (v : q.active.values t = some y) :
    IR.Step m w q (write m q r (if x == y then 1 else 0)) := by
  refine fire w run loc (u := IR.update (nextIR q) r (if x == y then 1 else 0)) ?_
  intro f
  change (do
    let _ ← [s,t].mapM q.active.values
    let a ← q.active.values s
    let b ← q.active.values t
    some (IR.update (nextIR q) r (if a == b then 1 else 0))) = _
  simp [u,v,List.mapM,List.mapM.loop]

theorem jump_commit (typed : IR.Typed m q) (b : Nat) : IR.commit m (gotoIR q b) = gotoIR q b := by
  have eq : (fun r => (q.active.values r).map (zext (IR.width m q r))) = q.active.values := by
    funext r
    cases h : q.active.values r with
    | none => rfl
    | some x => rw [Option.map,zext_same (typed _ _ h)]
  change {gotoIR q b with active := {(gotoIR q b).active with
    values := fun r => (q.active.values r).map (zext (IR.width m q r))}} = _
  rw [eq]; rfl

theorem jump_step (w : IR.World) (run : q.status = .running) (typed : IR.Typed m q)
    (loc : OpAt m q.active.fn q.active.block q.active.index (jump n)) :
    IR.Step m w q (gotoIR q n) := by
  rw [← jump_commit typed]
  exact fire w run loc (fun _ => rfl)

theorem test_step (w : IR.World) (run : q.status = .running) (typed : IR.Typed m q)
    (loc : OpAt m q.active.fn q.active.block q.active.index (test r s t)) (arg : q.active.values r = some x) :
    IR.Step m w q (gotoIR q (if x == 0 then t else s)) := by
  rw [← jump_commit typed]
  refine fire w run loc ?_
  intro f
  change (do
    let _ ← [r].mapM q.active.values
    let a ← q.active.values r
    some (gotoIR q (if a == 0 then t else s))) = _
  simp [arg,List.mapM,List.mapM.loop]

end Dual.Normalization

namespace Dual.Normalization

-- Every temporary has a higher index than all original registers. The
-- comparison uses the following i32, and each miss starts a new block.
def SwitchAt (m : Module) (fn count blocks src fallback width : Nat) :
    Nat → Nat → Nat → Nat → List (Nat × Nat) → Prop
  | b,k,_,_,[] => OpAt m fn b k (jump fallback)
  | b,k,r,next,(v,yes)::rest =>
    count ≤ r ∧ blocks ≤ next ∧
    OpAt m fn b k (literal r v) ∧ OpAt m fn b (k+1) (equal (r+1) src r) ∧
    OpAt m fn b (k+2) (test (r+1) yes next) ∧
    (∀ q : IR.Config, q.active.fn = fn → IR.width m q r = width ∧ IR.width m q (r+1) = 32) ∧
    SwitchAt m fn count blocks src fallback width next 0 (r+2) (next+1) rest

def agree (q t : IR.Config) (count : Nat) :=
  (∀ j < count, t.active.values j = q.active.values j) ∧
  t.active.fn = q.active.fn ∧ t.memory = q.memory ∧ t.trace = q.trace ∧
  t.callers = q.callers ∧ t.active.locals = q.active.locals ∧ t.status = q.status ∧
  t.saved = q.saved ∧ t.fresh = q.fresh ∧ t.mode = q.mode ∧ t.flags = q.flags ∧
  t.active.generation = q.active.generation ∧ t.active.result = q.active.result

theorem agree_refl (q : IR.Config) (n : Nat) : agree q q n :=
  ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem switch_steps {m : Module} (w : IR.World) {count blocks src fb width r next : Nat}
    {q : IR.Config} {x : W} (run : q.status = .running) (typed : IR.Typed m q)
    (arg : q.active.values src = some x) (old : src < count) (cases : List (Nat × Nat))
    (shape : SwitchAt m q.active.fn count blocks src fb width q.active.block q.active.index r next cases) :
    ∃ n t, 0 < n ∧ Steps m w n q t ∧ t.active.block = switchChain width x fb cases ∧
      t.active.index = 0 ∧ agree q t count := by
  induction cases generalizing r next q with
  | nil =>
    exact ⟨1,gotoIR q fb,by decide,.next (jump_step w run typed shape) (.zero _),rfl,rfl,agree_refl q count⟩
  | cons pair rest ih =>
    obtain ⟨v,yes⟩ := pair
    obtain ⟨fresh,_,lit,cmp,br,types,tail⟩ := shape
    obtain ⟨wr,wc⟩ := types q rfl
    let u := write m q r (word v)
    let y := zext width (word v)
    let flag : W := if x == y then 1 else 0
    let z := write m u (r+1) flag
    have first : IR.Step m w q u := literal_step w run lit
    have key : u.active.values r = some y := by unfold u; rw [written,wr]
    have same (j) (hj : j < count) : u.active.values j = q.active.values j :=
      other typed _ _ (by omega)
    have second : IR.Step m w u z := eq_step w run cmp ((same src old).trans arg) key
    have flagVal : z.active.values (r+1) = some (zext 32 flag) := by
      unfold z; rw [written,(types u rfl).2]
    have same' (j) (hj : j < count) : z.active.values j = q.active.values j :=
      (other (IR.ir_preservation first) (r+1) flag (by omega)).trans (same j hj)
    have third := test_step w (q := z) run (IR.ir_preservation second) br flagVal
    have eq : switchChain width x fb ((v,yes)::rest) =
        if zext 32 flag == 0 then switchChain width x fb rest else yes := rfl
    rw [eq]
    split
    · rename_i miss
      rw [if_pos miss] at third
      obtain ⟨n,t,_,steps,hit,idx,keep⟩ := ih (q := gotoIR z next) run (IR.ir_preservation third)
        ((same' _ old).trans arg) tail
      exact ⟨_,t,by omega,.next first (.next second (.next third steps)),hit,idx,
        fun j hj => (keep.1 j hj).trans (same' j hj),keep.2⟩
    · rename_i hit
      rw [if_neg hit] at third
      exact ⟨3,gotoIR z yes,by decide,.next first (.next second (.next third (.zero _))),
        rfl,rfl,same',(agree_refl q count).2⟩

theorem switch_sim {m : Module} (w : IR.World) {count blocks src fb width r next : Nat}
    {q : IR.Config} {x : W} (run : q.status = .running) (typed : IR.Typed m q)
    (arg : q.active.values src = some x) (old : src < count) (cases : List (Nat × Nat))
    (maxWidth : width ≤ 64) (distinct : (cases.map Prod.fst).Nodup)
    (fit : ∀ p ∈ cases, p.1 < 2^width)
    (shape : SwitchAt m q.active.fn count blocks src fb width q.active.block q.active.index r next
      (cases.mergeSort fun a b => a.1 ≤ b.1)) :
    ∃ n t, 0 < n ∧ Steps m w n q t ∧ t.active.block = IR.chooseCase cases x.toNat fb ∧
      t.active.index = 0 ∧ agree q t count := by
  rw [← switch_expansion width maxWidth x fb cases distinct fit]
  exact switch_steps w run typed arg old _ shape

structure FnegAt (m : Module) (q : IR.Config) (src dst r width count : Nat) : Prop where
  fresh : count ≤ r
  dstWidth : IR.width m q dst = width
  copyWidth : IR.width m q r = width
  maskWidth : IR.width m q (r+1) = width
  xorWidth : IR.width m q (r+2) = width
  copy : OpAt m q.active.fn q.active.block q.active.index (bits r src)
  mask : OpAt m q.active.fn q.active.block (q.active.index+1) (literal (r+1) (2^(width-1)))
  xor : OpAt m q.active.fn q.active.block (q.active.index+2) (xorOp (r+2) r (r+1))
  put : OpAt m q.active.fn q.active.block (q.active.index+3) (bits dst (r+2))

theorem write_fn (m : Module) (q : IR.Config) (r : Nat) (x : W) :
    (write m q r x).active.fn = q.active.fn := rfl

theorem write_block (m : Module) (q : IR.Config) (r : Nat) (x : W) :
    (write m q r x).active.block = q.active.block := rfl

theorem write_index (m : Module) (q : IR.Config) (r : Nat) (x : W) :
    (write m q r x).active.index = q.active.index+1 := rfl

theorem fneg_tail {m : Module} (w : IR.World) {count src dst r width : Nat}
    {q z : IR.Config} {x : W} (run : z.status = .running) (typed : IR.Typed m z)
    (bound : x.toNat < 2^width) (fp : width = 32 ∨ width = 64)
    (shape : FnegAt m q src dst r width count)
    (prev : agree q z count) (block : z.active.block = q.active.block)
    (index : z.active.index = q.active.index+2)
    (left : z.active.values r = some (zext width x))
    (right : z.active.values (r+1) = some (zext width (word (2^(width-1))))) :
    ∃ t, Steps m w 2 z t ∧ t.active.block = q.active.block ∧ t.active.index = q.active.index+4 ∧
      agree (IR.update q dst (x ^^^ (1 <<< (width-1)))) t count := by
  let op := zext width x ^^^ zext width (word (2^(width-1)))
  let v := write m z (r+2) op
  let t := write m v dst (zext width op)
  have same (j : Nat) : IR.width m z j = IR.width m q j := by simp only [IR.width,prev.2.1]
  have loc : OpAt m z.active.fn z.active.block z.active.index (xorOp (r+2) r (r+1)) := by
    rw [prev.2.1,block,index]; exact shape.xor
  have third : IR.Step m w z v := xor_step w run loc left right
  have value : v.active.values (r+2) = some (zext width op) := by
    unfold v; rw [written,same,shape.xorWidth]
  have loc' : OpAt m v.active.fn v.active.block v.active.index (bits dst (r+2)) := by
    unfold v
    rw [write_fn,write_block,write_index,prev.2.1,block,index]
    exact shape.put
  have last : IR.Step m w v t := bits_step (q := v) w run loc' value
  have idx : t.active.index = q.active.index+4 := by
    unfold t v; rw [write_index,write_index,index]
  refine ⟨t,.next third (.next last (.zero _)),block,idx,?_,prev.2⟩
  intro j hj
  change t.active.values j = if j == dst then some (x ^^^ (1 <<< (width-1))) else q.active.values j
  split
  · rename_i e
    rw [beq_iff_eq.mp e]
    unfold t
    rw [written,show IR.width m v dst = width from (same dst).trans shape.dstWidth]
    exact congrArg some (fneg_expansion width fp x bound)
  · rename_i ne
    have fresh := shape.fresh
    have h := other (IR.ir_preservation third) dst (zext width op) (j := j) (by simpa using ne)
    exact h.trans ((other typed (r+2) op (j := j) (by omega)).trans (prev.1 _ hj))

theorem fneg_sim {m : Module} (w : IR.World) {count src dst r width : Nat}
    {q : IR.Config} {x : W} (run : q.status = .running) (typed : IR.Typed m q)
    (arg : q.active.values src = some x) (bound : x.toNat < 2^width)
    (fp : width = 32 ∨ width = 64) (shape : FnegAt m q src dst r width count) :
    ∃ t, Steps m w 4 q t ∧ t.active.block = q.active.block ∧ t.active.index = q.active.index+4 ∧
      agree (IR.update q dst (x ^^^ (1 <<< (width-1)))) t count := by
  let u := write m q r x
  let mask := word (2^(width-1))
  let z := write m u (r+1) mask
  have first : IR.Step m w q u := bits_step w run shape.copy arg
  have second : IR.Step m w u z := literal_step (q := u) w run shape.mask
  have left : z.active.values r = some (zext width x) := by
    rw [show z.active.values r = u.active.values r from other (IR.ir_preservation first) (r+1) mask (by omega)]
    unfold u; rw [written,shape.copyWidth]
  have right : z.active.values (r+1) = some (zext width mask) := by
    unfold z; rw [written,show IR.width m u (r+1) = width from shape.maskWidth]
  have keep : agree q z count := by
    refine ⟨?_,(agree_refl q count).2⟩
    intro j hj
    have fresh := shape.fresh
    exact (other (IR.ir_preservation first) (r+1) mask (j := j) (by omega)).trans
      (other typed r x (by omega))
  obtain ⟨t,tail,rest⟩ := fneg_tail w (z := z) run (IR.ir_preservation second) bound fp shape keep
    rfl rfl left right
  exact ⟨t,.next first (.next second tail),rest⟩

end Dual.Normalization
