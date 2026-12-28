-- SPDX-License-Identifier: Apache-2.0
import PlanProof

namespace Dual.ABISpec


def collect {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none::_ => none
  | some a::xs => (collect xs).map (a :: ·)

theorem collect_map {α β : Type} (f : α → Option β) (xs : List α) :
    xs.mapM f = collect (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.map_cons,ih]
    cases f a <;> simp [collect,bind,Option.bind]
    cases collect (xs.map f) <;> rfl

-- SysV AMD64 §3.2.3. The recursion limit is the maximum acyclic layout depth.
def leaves (m : Module) : Nat → Ty → Nat → Option (List (Nat × Bank))
  | 0,_,_ => none
  | k+1,t,p =>
    if p % (m.region t).align ≠ 0 then none else
    match t with
    | .obj i => m.layouts[i]?.bind fun l =>
      (collect (l.fields.map fun f => leaves m k f.ty (p+f.off))).bind (fun xs => some xs.flatten)
    | .f32 | .f64 => some [(p/8,.vec)]
    | _ => some [(p/8,.gp)]

theorem recursive_classes (m : Module) (k : Nat) (t : Ty) (p : Nat) :
    chunks m k t p = leaves m k t p := by
  induction k generalizing t p with
  | zero => rfl
  | succ k ih =>
    by_cases ok : p % (m.region t).align = 0
    · cases t <;> simp [chunks,leaves,ok,Ty.fp,guard,ih,collect_map]
    · simp [chunks,leaves,ok,guard]

-- AAPCS64 §§5.10.5 and 6.8. A union contributes its largest alternative.
def hfa (m : Module) : Nat → Ty → Option (Ty × Nat)
  | 0,_ => none
  | k+1,t =>
    match t with
    | .f32 | .f64 => some (t,1)
    | .obj i => m.layouts[i]?.bind fun l =>
      if 32 < l.size then none else
      (collect (l.fields.map fun f => hfa m k f.ty)).bind fun xs =>
        xs.head?.bind fun first =>
          let n := xs.foldl (fun a x => if l.union then max a x.2 else a+x.2) 0
          if xs.all (·.1 == first.1) ∧ n ≤ 4 ∧ n*first.1.width = l.size then some (first.1,n)
          else none
    | _ => none

theorem recursive_hfa (m : Module) (k : Nat) (t : Ty) :
    homogeneous m k t = hfa m k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    cases t <;> try rfl
    rename_i i
    simp only [homogeneous,hfa,Ty.fp,Bool.false_eq_true,↓reduceIte,ih,collect_map,
      bind,Option.bind,pure,guard]
    cases m.layouts[i]? with
    | none => rfl
    | some l =>
      by_cases small : l.size ≤ 32
      · simp only [small,show ¬32 < l.size by omega,↓reduceIte]
        cases collect (l.fields.map fun f => hfa m k f.ty) with
        | none => rfl
        | some xs =>
          cases xs with
          | nil => rfl
          | cons a xs =>
            simp only [List.head?_cons]
            simp only [failure,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
            generalize List.foldl _ 0 (a :: xs) = n
            cases hh : (a::xs).all (·.1 == a.1) <;> simp [Option.bind] <;>
              (try split <;> simp_all) <;> (try split <;> simp_all)
      · simp [small,show 32 < l.size by omega]

inductive Class where | empty | integer | sse
  deriving DecidableEq

def merge (xs : List Bank) : Class :=
  if xs.isEmpty then .empty else if xs.contains .gp then .integer else .sse

def classes (xs : List (Nat × Bank)) (i : Nat) :=
  merge ((xs.filter (·.1 == i)).map Prod.snd)

def gpNeed (c : Class) : Nat := if c = .integer then 1 else 0
def fpNeed (c : Class) : Nat := if c = .sse then 1 else 0

def piece (c : Class) (gp fp off n : Nat) : List Lane :=
  match c with
  | .empty => []
  | .integer => [⟨.gp,gp,off,min 8 (n-off),0⟩]
  | .sse => [⟨.vec,fp,off,min 8 (n-off),0⟩]

def demand (s : Cursor) (ret : Bool) (n : Nat) (a b : Class) : Cursor × List Lane :=
  let g := if ret then 0 else s.gp
  let v := if ret then 0 else s.fp
  ({s with gp := g+gpNeed a+gpNeed b,fp := v+fpNeed a+fpNeed b},
   piece a g v 0 n ++ piece b (g+gpNeed a) (v+fpNeed a) 8 n)

theorem bank_assignment (s : Cursor) (ret : Bool) (n : Nat) (xs : List (Nat × Bank)) :
    let (c,ls) := eightbytes s ret n xs
    (c,ls.reverse) = demand s ret n (classes xs 0) (classes xs 1) := by
  simp only [eightbytes,List.forIn_cons,List.forIn_nil,Id.run,classes]
  generalize (xs.filter (·.1 == 0)).map Prod.snd = a
  generalize (xs.filter (·.1 == 1)).map Prod.snd = b
  cases ret <;> cases h₁ : a.isEmpty <;> cases h₂ : b.isEmpty <;>
    cases h₃ : a.contains .gp <;> cases h₄ : b.contains .gp <;>
    simp [h₁,h₂,h₃,h₄,demand,merge,gpNeed,fpNeed,piece]

def wordLocation (g base size j : Nat) : Lane :=
  let n := min 8 (size-8*j)
  if g+j < 8 then ⟨.gp,g+j,8*j,n,0⟩
  else ⟨.stack,base+8*(j-(8-g)),8*j,n,0⟩

def stream (g base size n : Nat) : Nat × Nat × List Lane :=
  let used := min n (8-g)
  (g+used,base+8*(n-used),(List.range n).map (wordLocation g base size))

theorem arm_stream (g base size n : Nat) (small : n ≤ 2) :
    let (gp,sp,ls) := armWords g base size n
    (gp,sp,ls.reverse) = stream g base size n := by
  have casesN : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases casesN with rfl|rfl|rfl <;>
    simp [armWords,Std.Range.forIn_eq_forIn_range',Std.Range.size,
      List.forIn_nil,List.forIn_cons,Id.run,stream,List.range_succ,List.range',wordLocation] <;>
    by_cases a : g < 8 <;> by_cases b : g+1 < 8 <;> simp [a,b] <;>
    (try simp [show 1-(8-g) = 1 by omega]) <;> (try omega)

def memory (m : Module) (s : Cursor) (t : Ty) (ind := false) : Cursor × Arg :=
  let bytes := if ind then 8 else (m.region t).size
  let start := roundUp s.stack (if ind then 8 else max 8 (m.region t).align)
  ({s with stack := start + roundUp bytes 8},⟨t,ind,[⟨.stack,start,0,bytes,0⟩]⟩)

theorem memory_spec (m : Module) (s : Cursor) (t : Ty) (ind : Bool) :
    stackArg m s t ind = memory m s t ind := by cases ind <;> rfl

def amd64 (m : Module) (s : Cursor) (t : Ty) (ret : Bool) : Cursor × Arg :=
  let n := (m.region t).size
  match if n > 16 then none else leaves m (m.layouts.size+1) t 0 with
  | none => if ret then ({s with gp := 1},⟨t,true,[]⟩) else memory m s t
  | some xs =>
    let (c,ls) := demand s ret n (classes xs 0) (classes xs 1)
    if !ret && (c.gp > 6 || c.fp > 8) then memory m s t
    else (if ret then s else c,⟨t,false,ls⟩)

theorem sysv_conforms (m : Module) (s : Cursor) (t : Ty) (ret : Bool) :
    sysv m s t ret = amd64 m s t ret := by
  simp only [sysv,amd64,recursive_classes,memory_spec]
  cases e : if (m.region t).size > 16 then none else leaves m (m.layouts.size+1) t 0 with
  | none => rfl
  | some xs =>
    have h := bank_assignment s ret (m.region t).size xs
    simp only at h
    simp only [← h]
    split <;> rfl

def armInteger (s : Cursor) (t : Ty) (ret split ind : Bool) (size alignment : Nat) :
    Cursor × Arg :=
  let start := if ret then 0 else if !ind && alignment == 16 then roundUp s.gp 2 else s.gp
  let base := if split && !ind && alignment == 16 && start ≥ 8 then roundUp s.stack 16 else s.stack
  let (gp,sp,ls) := stream start base size ((size+7)/8)
  (if ret then s else {s with gp, stack := sp}, ⟨t,ind,ls⟩)

def arm64 (m : Module) (s : Cursor) (t : Ty) (ret : Bool) : Cursor × Arg :=
  let split := s.win && s.variadic && !ret
  match if split then none else hfa m (m.layouts.size+1) t with
  | some (b,n) =>
    let start := if ret then 0 else s.fp
    if start+n > 8 then memory m {s with fp := 8} t
    else (if ret then s else {s with fp := start+n},
      ⟨t,false,(List.range n).map (fun j => ⟨.vec,start+j,j*b.width,b.width,0⟩)⟩)
  | none =>
    let r := m.region t
    let ind := decide (16 < r.size)
    let size := if ind then 8 else r.size
    let first := if ret then 0 else if !ind && r.align == 16 then roundUp s.gp 2 else s.gp
    if ind && ret then (s,⟨t,true,[]⟩)
    else if (first+(size+7)/8 > 8 && !split) then memory m {s with gp := 8} t ind
    else armInteger s t ret split ind size r.align

theorem arm_conforms (m : Module) (s : Cursor) (t : Ty) (ret : Bool) :
    aapcs m s t ret = arm64 m s t ret := by
  have size : ((if decide ((m.region t).size > 16) then 8 else (m.region t).size)+7)/8 ≤ 2 := by
    split <;> simp_all <;> omega
  simp only [aapcs,arm64,recursive_hfa,memory_spec,armInteger,gt_iff_lt]
  cases e : if s.win && s.variadic && !ret then none else hfa m (m.layouts.size+1) t with
  | some x => cases x; simp only; split <;> rfl
  | none =>
    simp only
    rw [← arm_stream _ _ _ _ size]
    split
    · rfl
    · split <;> rfl

def ms64 (m : Module) (s : Cursor) (t : Ty) (ret : Bool) : Cursor × Arg :=
  let n := (m.region t).size
  let byRef := decide (n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 8)
  let i := if ret then 0 else s.gp
  let core := Lane.mk .gp i 0 (if byRef then 8 else n) 0
  let fp := Lane.mk .vec i 0 (if byRef then 8 else n) 0
  if byRef && ret then ({s with gp := 1},⟨t,true,[]⟩)
  else if i ≥ 4 then memory m s t byRef
  else (if ret then s else {s with gp := i+1},
    ⟨t,byRef,if t.fp then (if s.variadic && !ret then [fp,⟨.gp,i,0,n,0⟩] else [fp])
      else [core]⟩)

theorem ms_conforms (m : Module) (s : Cursor) (t : Ty) (ret : Bool) :
    win64 m s t ret = ms64 m s t ret := by
  have e (n : Nat) : (![1,2,4,8].contains n) = decide (n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 8) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [win64,ms64,e,memory_spec]
  cases ret <;> cases t.fp <;> cases s.variadic <;> simp

def spec (m : Module) (s : Cursor) (t : Ty) (ret : Bool) :=
  if s.arm then arm64 m s t ret else if s.win then ms64 m s t ret else amd64 m s t ret

theorem classify_conforms (m : Module) (s : Cursor) (t : Ty) (ret : Bool) :
    classify m s t ret = spec m s t ret := by
  simp only [classify,spec,sysv_conforms,arm_conforms,ms_conforms]

inductive Arguments (m : Module) : Cursor → List Ty → Cursor → List Arg → Prop where
  | nil (s) : Arguments m s [] s []
  | next {s t a ts u v as} : spec m s t false = (u,a) →
      Arguments m u ts v as → Arguments m s (t::ts) v (a::as)

theorem arguments_conform (m : Module) (s : Cursor) (ts : List Ty) (acc : List Arg) :
    let (v,as) := ts.foldl (fun (c,args) t =>
      let (u,a) := classify m c t
      (u,a::args)) (s,acc)
    ∃ args, as.reverse = acc.reverse ++ args ∧ Arguments m s ts v args := by
  induction ts generalizing s acc with
  | nil => exact ⟨[],(List.append_nil _).symm,.nil s⟩
  | cons t ts ih =>
    cases e : classify m s t with
    | mk u a =>
      obtain ⟨args,eq,h⟩ := ih u (a::acc)
      simp only [List.foldl_cons,e]
      exact ⟨a::args,by simpa [List.reverse_cons,List.append_assoc] using eq,
        .next ((classify_conforms ..).symm.trans e) h⟩

def start (m : Module) (sig : Sig) (arm : Bool) : Cursor :=
  {win := m.win, arm, variadic := sig.variadic, stack := if m.win && !arm then 32 else 0}

def result (m : Module) (sig : Sig) (arm : Bool) : Cursor × Option Arg :=
  let c := start m sig arm
  match sig.result with
  | none => (c,none)
  | some t => let (u,a) := spec m c t true; (u,some a)

def Signature (m : Module) (sig : Sig) (arm : Bool) (p : Plan) :=
  let (u,res) := result m sig arm
  p.result = res ∧ ∃ args, Arguments m u sig.params.toList p.cur args ∧
    p.args.map Arg.locations = args.map Arg.locations

theorem signature_conforms (m : Module) (sig : Sig) (arm : Bool) (depth : Nat) :
    Signature m sig arm (plan m sig arm depth) := by
  have e : classifySignature m sig arm =
      let (s,r) := result m sig arm
      let (c,as) := classifyArgs m s sig.params.toList
      (c,r,as.reverse) := by
    simp only [classifySignature,result,start,classify_conforms]
    cases sig.result <;> rfl
  have a := arguments_conform m (result m sig arm).1 sig.params.toList []
  obtain ⟨as,eq,h⟩ := a
  simp only [List.reverse_nil,List.nil_append] at eq
  simp only [Signature]
  rw [plan_locations]
  simp only [plan,e]
  exact ⟨trivial,as,h,congrArg (List.map Arg.locations) eq⟩

theorem hidden_register (s : Cursor) :
    (if s.arm then 8 else s.reg 0) = (if s.arm then 8 else if s.win then 1 else 7) := by
  cases s with
  | mk w a v g f b => cases w <;> cases a <;> rfl

theorem positional_registers (s : Cursor) (x : s.arm = false) (w : s.win = true) :
    [s.reg 0,s.reg 1,s.reg 2,s.reg 3] = [1,2,8,9] := by
  simp [Cursor.reg,x,w]


theorem count_ge (union : Bool) (xs : List (Ty × Nat)) (n : Nat) :
    n ≤ xs.foldl (fun a x => if union then max a x.2 else a+x.2) n := by
  induction xs generalizing n with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (by split <;> omega) (ih _)

theorem hfa_valid (m : Module) (k : Nat) (t b : Ty) (n : Nat) (h : hfa m k t = some (b,n)) :
    (b = .f32 ∨ b = .f64) ∧ 1 ≤ n ∧ n ≤ 4 ∧ n*b.width = (m.region t).size := by
  induction k generalizing t b n with
  | zero => simp [hfa] at h
  | succ k ih =>
    cases t <;> simp only [hfa] at h <;> try contradiction
    all_goals try cases h; exact ⟨by simp,by decide,by decide,rfl⟩
    rename_i i
    cases hl : m.layouts[i]? with
    | none => simp [hl] at h
    | some l =>
      simp only [hl,Option.bind] at h
      split at h
      · contradiction
      cases hf : l.fields with
      | nil => simp [hf,collect] at h
      | cons f fs =>
        cases he : hfa m k f.ty with
        | none => simp [hf,he,collect] at h
        | some e =>
          obtain ⟨ty,num⟩ := e
          obtain ⟨typ,pos,_⟩ := ih _ _ _ he
          cases hr : collect (fs.map fun a => hfa m k a.ty) with
          | none => simp [hf,he,collect,hr] at h
          | some xs =>
            simp only [hf,List.map_cons,he,collect,hr,Option.map,Option.bind,
              List.head?_cons,List.foldl_cons] at h
            generalize e : List.foldl _ _ xs = total at h
            split at h
            · rename_i ok
              cases h
              refine ⟨typ,?_,ok.2.1,?_⟩
              · rw [← e]
                apply Nat.le_trans _ (count_ge l.union xs _)
                split <;> omega
              · simpa [Module.region,hl] using ok.2.2
            · contradiction

-- The Windows variadic stream consists of eight register homes followed by
-- successive stack bytes. Every word has one position in that stream.
def home (l : Lane) := if l.bank == .gp then 8*l.idx else 64+l.idx

theorem variadic_image (s : Cursor) (bounded : s.gp ≤ 8) (prefixOK : s.gp < 8 → s.stack = 0)
    (t : Ty) (ind : Bool) (size alignment : Nat) :
    let (c,arg) := armInteger s t false true ind size alignment
    let first := if !ind && alignment == 16 then roundUp (8*s.gp+s.stack) 16 else 8*s.gp+s.stack
    c.gp ≤ 8 ∧ (c.gp < 8 → c.stack = 0) ∧
    8*c.gp+c.stack = first+8*((size+7)/8) ∧
    (∀ l ∈ arg.lanes, home l = first+l.off) := by
  let g := if !ind && alignment == 16 then roundUp s.gp 2 else s.gp
  let base := if !ind && alignment == 16 && g ≥ 8 then roundUp s.stack 16 else s.stack
  let first := if !ind && alignment == 16 then roundUp (8*s.gp+s.stack) 16 else 8*s.gp+s.stack
  have pos : g ≤ 8 ∧ (g < 8 → base = 0) ∧ 8*g+base = first := by
    unfold base g first roundUp
    by_cases h : !ind && alignment == 16
    · simp only [h,if_true,Bool.true_and,decide_eq_true_eq]
      split <;> omega
    · simp only [h,↓reduceIte,Bool.false_and,Bool.false_eq_true]
      exact ⟨bounded,prefixOK,trivial⟩
  let n := (size+7)/8
  let k := min n (8-g)
  change g+k ≤ 8 ∧ (g+k < 8 → base+8*(n-k) = 0) ∧
    8*(g+k)+(base+8*(n-k)) = first+8*n ∧
    (∀ l ∈ (List.range n).map (wordLocation g base size), home l = first+l.off)
  have used : k = min n (8-g) := rfl
  refine ⟨by omega,by omega,by omega,?_⟩
  intro l hl
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  rw [wordLocation]
  split
  · change 8*(g+j) = first+8*j; omega
  · change 64+(base+8*(j-(8-g))) = first+8*j; omega

end Dual.ABISpec
