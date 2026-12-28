-- SPDX-License-Identifier: Apache-2.0
import Placement
import Linkage

namespace Dual

theorem raw_size (ps : Code) : (raw ps).length = codeLen ps := by
  have aux (n : Nat) : ps.foldl (fun n p => n + p.size) n = n + (raw ps).length := by
    induction ps generalizing n with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldl_cons,ih,Nat.add_assoc]
      change n + (p.size + (raw ps).length) = n + (p.bytes ++ raw ps).length
      rw [List.length_append]
      cases p <;> rfl
  rw [codeLen,aux,Nat.zero_add]

theorem resolve_append {l fn next pc xs ys ps qs}
    (left : resolveCode l fn next pc xs = some ps)
    (right : resolveCode l fn next (pc+(raw ps).length) ys = some qs) :
    resolveCode l fn next pc (xs++ys) = some (ps++qs) := by
  induction xs generalizing pc ps with
  | nil =>
    simp only [resolveCode,Option.some.injEq] at left
    subst ps
    exact right
  | cons x xs ih =>
    cases x with
    | fixed code =>
      simp only [resolveCode,bind,Option.bind_eq_some,pure,Option.some.injEq,encodeFrag] at left
      obtain ⟨_,_,tail,ht,rfl⟩ := left
      rw [raw_append,List.length_append,raw_size,← Nat.add_assoc] at right
      have tail' := ih ht right
      simp only [List.cons_append,resolveCode,encodeFrag,bind,Option.bind,tail',pure,List.append_assoc]
    | addr dst =>
      simp only [resolveCode,bind,Option.bind_eq_some,pure,Option.some.injEq,encodeFrag] at left
      obtain ⟨v,hv,tail,ht,rfl⟩ := left
      rw [raw_append,List.length_append,raw_size,address_len,← Nat.add_assoc] at right
      have tail' := ih ht right
      simp only [List.cons_append,resolveCode,hv,encodeFrag,bind,Option.bind,tail',pure,List.append_assoc]

namespace Reloc

def Read (st : Storage) (p v : W) := st.valid p 8 false v ∧ st.obs p.toNat = false
def Write (st : Storage) (p : W) := st.valid p 8 true 0 ∧ st.obs p.toNat = false

theorem silent {st : Storage} {p : W} (h : Write st p) (v : W) :
    st.after p 8 true v = st.poke p v := by
  simp [Storage.after,Storage.poke,h.2]

theorem storeSlot (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0) (off : Int) (v : W)
    (val : s.reg 0 = v) (ok : Write s.storage (cell (s.reg a.fp) off)) :
    ∃ t, Chain a env s (writeSlot off) t ∧ t.storage = s.storage.poke (cell (s.reg a.fp) off) v := by
  obtain ⟨t,k,m⟩ := Seq.write a env s ha off ⟨ok.1.1,ok.1.2.1,by simp⟩
  rw [silent ok,val] at m
  exact ⟨t,k,m⟩

def component (d : Int) :=
  memAddr ++ access 8 false ++ writeSlot (-16) ++ two (-8) (-16) ++ alu "add" ++ writeSlot d

def valueAt (base : Nat) (fp : W) (st : Storage) (v : W) (d : Int) :=
  (st.poke (cell fp (-16)) v).poke (cell fp d) (word base+v)

structure ComponentOK (base table : Nat) (fp : W) (st : Storage) (v : W) (d : Int) : Prop where
  tableRead : Read st (word (base+table)) v
  temp : Write st (cell fp (-16))
  left : Read (st.poke (cell fp (-16)) v) (cell fp (-8)) (word base)
  right : Read (st.poke (cell fp (-16)) v) (cell fp (-16)) v
  dest : Write (st.poke (cell fp (-16)) v) (cell fp d)

theorem component_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (base pc table : Nat) (hp : s.pc = base+pc) (v : W) (d : Int)
    (ok : ComponentOK base table (s.reg a.fp) s.storage v d) :
    ∃ t, Chain a env s (address pc table ++ component d) t ∧
      t.storage = valueAt base (s.reg a.fp) s.storage v d := by
  obtain ⟨u,k,addr,m,_⟩ := Seq.symbol a env s ha base pc table hp
  obtain ⟨z,g,ptr,n,_⟩ := Seq.memPtr a env u (k.align ha)
  have read : QuietRead z (z.reg a.addr) v := by
    change Read z.storage _ _
    rw [ptr,addr,n,m]; exact ok.tableRead
  have head := k.append g
  obtain ⟨r,j,st,loaded⟩ := Seq.memory a env z (head.align ha) 8 false v (by decide) read.1 (by nofun)
  rw [read.after,n,m] at st
  have first := head.append j
  obtain ⟨b,l,wb⟩ := storeSlot a env r (first.align ha) (-16) v (loaded rfl)
    (by rw [first.fp,st]; exact ok.temp)
  rw [first.fp,st] at wb
  have save := first.append l
  obtain ⟨c,e,x,y,sc⟩ := Seq.pair_load a env b (save.align ha) (-8) (-16) (word base) v
    8 false false (by decide)
    (by change Read b.storage _ _; rw [save.fp,wb]; exact ok.left)
    (by change Read b.storage _ _; rw [save.fp,wb]; exact ok.right)
  have pair := save.append e
  obtain ⟨f,i,sum,sf⟩ := Seq.scalar a env c (pair.align ha) .add
  rw [x,y] at sum
  have add := pair.append i
  obtain ⟨t,last,out⟩ := storeSlot a env f (add.align ha) d (word base+v) sum
    (by rw [add.fp,sf,sc,wb]; exact ok.dest)
  rw [add.fp,sf,sc,wb] at out
  refine ⟨t,?_,out⟩
  simpa only [component,List.append_assoc,Scalar.name] using add.append last

def patch := transfer (-32) ++ readSlot (-24) ++ fromV ++ memAddr ++ access 8 true

structure PatchOK (fp : W) (st : Storage) (dst value : W) : Prop where
  data : Read st (cell fp (-32)) value
  addr : Read st (cell fp (-24)) dst
  writable : Write st dst

theorem patch_run (a : ISA) (env : Kernel) (s : State) (ha : s.pc%4 = 0)
    (dst value : W) (ok : PatchOK (s.reg a.fp) s.storage dst value) :
    ∃ t, Chain a env s patch t ∧ t.storage = s.storage.poke dst value := by
  obtain ⟨u,k,x,m⟩ := Seq.transferSlot a env s ha _ _ ok.data
  obtain ⟨v,g,p,y,n⟩ := Seq.read a env u (k.align ha) (-24) dst
    (by change Read u.storage _ _; rw [m,k.fp]; exact ok.addr)
  have h := k.append g
  obtain ⟨z,j,r,o,x'⟩ := Seq.fromValue a env v (h.align ha)
  have l := h.append j
  obtain ⟨w,i,addr,sw,keep⟩ := Seq.memPtr a env z (l.align ha)
  have ptr := addr.trans (r.trans p)
  have mem := sw.trans (o.trans (n.trans m))
  have wr : Write w.storage (w.reg a.addr) := by rw [mem,ptr]; exact ok.writable
  obtain ⟨t,step,out,_⟩ := Seq.memory a env w ((l.append i).align ha) 8 true value (by decide)
    ⟨wr.1.1,wr.1.2.1,by simp⟩ (fun _ => keep.trans (x'.trans (y.trans x)))
  rw [silent wr,ptr,mem] at out
  exact ⟨t,(l.append i).append step,out⟩

end Reloc
end Dual

namespace Dual.Reloc

structure Part (a : ISA) (env : Kernel) (base : Nat) (l : Link) (fn next : Nat)
    (s : State) (frags : List Frag) (t : State) : Prop where
  start : base ≤ s.pc
  body : ∃ code, resolveCode l fn next (s.pc-base) frags = some code ∧ Chain a env s code t

namespace Part
variable {a env base l fn next s t u fs gs} (h : Part a env base l fn next s fs t)
include h

theorem append (g : Part a env base l fn next t gs u) : Part a env base l fn next s (fs++gs) u := by
  obtain ⟨ps,eq,k⟩ := h.body
  obtain ⟨qs,eq',j⟩ := g.body
  have addr : t.pc-base = s.pc-base+(raw ps).length := by have := h.start; rw [k.pc]; omega
  refine ⟨h.start,_,resolve_append eq ?_,k.append j⟩
  rw [← addr]; exact eq'

theorem bias : base ≤ t.pc := by
  obtain ⟨_,_,k⟩ := h.body
  rw [k.pc]; exact Nat.le_trans h.start (Nat.le_add_right _ _)

theorem align (ha : s.pc%4 = 0) : t.pc%4 = 0 := by
  obtain ⟨_,_,k⟩ := h.body; exact k.align ha

theorem fp : t.reg a.fp = s.reg a.fp := by
  obtain ⟨_,_,k⟩ := h.body; exact k.fp

theorem sp : t.reg a.sp = s.reg a.sp := by
  obtain ⟨_,_,k⟩ := h.body; exact k.sp

end Part

def field (off : Nat) (d : Int) : List Frag := [.addr (.fixup off),.fixed (component d)]

theorem field_run (a : ISA) (env : Kernel) (base : Nat) (l : Link) (fn next : Nat)
    (s : State) (ha : s.pc%4 = 0) (hb : base ≤ s.pc) (off : Nat) (d : Int) (v : W)
    (ok : ComponentOK base (l.fixups+off) (s.reg a.fp) s.storage v d) :
    ∃ t, Part a env base l fn next s (field off d) t ∧
      t.storage = valueAt base (s.reg a.fp) s.storage v d := by
  obtain ⟨t,k,m⟩ := component_run a env s ha base (s.pc-base) (l.fixups+off)
    (by omega) v d ok
  exact ⟨t,⟨hb,_,by simp only [field,resolveCode,resolve,encodeFrag,bind,Option.bind,pure,
    Except.toOption,List.append_nil],k⟩,m⟩

def patched (base : Nat) (fp : W) (st : Storage) (dst value : W) :=
  (valueAt base fp (valueAt base fp st dst (-24)) value (-32)).poke (word base+dst) (word base+value)

def image (base : Nat) (fp : W) (st : Storage) (pairs : Nat → W × W) : Nat → Storage
  | 0 => st.poke (cell fp (-8)) (word base)
  | j+1 => patched base fp (image base fp st pairs j) (pairs j).1 (pairs j).2

structure RecordOK (base table j : Nat) (fp : W) (st : Storage) (dst value : W) : Prop where
  first : ComponentOK base (table+(16*j+8*0)) fp st dst (-24)
  second : ComponentOK base (table+(16*j+8*1)) fp (valueAt base fp st dst (-24)) value (-32)
  patch : PatchOK fp (valueAt base fp (valueAt base fp st dst (-24)) value (-32))
    (word base+dst) (word base+value)

structure Safe (base table : Nat) (fp : W) (st : Storage) (pairs : Nat → W × W) (n : Nat) : Prop where
  init : Write st (cell fp (-8))
  records : ∀ j < n, RecordOK base table j fp (image base fp st pairs j) (pairs j).1 (pairs j).2

theorem first_run (a : ISA) (env : Kernel) (base : Nat) (l : Link) (fn next : Nat)
    (s : State) (ha : s.pc%4 = 0) (hb : base ≤ s.pc)
    (ok : Write s.storage (cell (s.reg a.fp) (-8))) :
    ∃ t, Part a env base l fn next s (relocate 0) t ∧
      t.storage = s.storage.poke (cell (s.reg a.fp) (-8)) (word base) := by
  obtain ⟨u,k,e,m,_⟩ := Seq.symbol a env s ha base (s.pc-base) 0 (by omega)
  obtain ⟨v,g,val,st,_⟩ := Seq.toValue a env u (k.align ha)
  have h := k.append g
  obtain ⟨t,j,out⟩ := storeSlot a env v (h.align ha) (-8) (word base) (val.trans e)
    (by rw [h.fp,st,m]; exact ok)
  rw [h.fp,st,m] at out
  refine ⟨t,⟨hb,_,?_,h.append j⟩,out⟩
  change resolveCode _ _ _ _ [.addr .base,.fixed (toV ++ writeSlot (-8))] = _
  simp only [resolveCode,resolve,encodeFrag,bind,Option.bind,pure,Except.toOption,List.append_nil,List.append_assoc]

theorem advance (j : Nat) :
    relocate (j+1) = ((relocate j ++ field (16*j+8*0) (-24)) ++ field (16*j+8*1) (-32)) ++
      [.fixed patch] := by
  rw [relocate,relocate,List.range_succ,List.flatMap_append]
  simp only [List.append_assoc,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

end Dual.Reloc

namespace Dual

theorem pie_reloc_run (a : ISA) (env : Kernel) (base : Nat) (l : Link) (fn next : Nat)
    (s : State) (ha : s.pc%4 = 0) (hb : base ≤ s.pc) (pairs : Nat → W × W) (n : Nat)
    (ok : Reloc.Safe base l.fixups (s.reg a.fp) s.storage pairs n) :
    ∃ t, Reloc.Part a env base l fn next s (relocate n) t ∧
      t.storage = Reloc.image base (s.reg a.fp) s.storage pairs n := by
  induction n with
  | zero => exact Reloc.first_run a env base l fn next s ha hb ok.init
  | succ n ih =>
    obtain ⟨u,k,st⟩ := ih ⟨ok.init,fun j hj => ok.records _ (by omega)⟩
    have row := ok.records n (by omega)
    obtain ⟨v,g,m⟩ := Reloc.field_run a env base l fn next u (k.align ha) k.bias
      (16*n+8*0) (-24) (pairs n).1 (by rw [k.fp,st]; exact row.first)
    rw [k.fp,st] at m
    have first := k.append g
    obtain ⟨z,j,p⟩ := Reloc.field_run a env base l fn next v (first.align ha) first.bias
      (16*n+8*1) (-32) (pairs n).2 (by rw [first.fp,m]; exact row.second)
    rw [first.fp,m] at p
    have both := first.append j
    obtain ⟨t,last,out⟩ := Reloc.patch_run a env z (both.align ha) (word base+(pairs n).1)
      (word base+(pairs n).2) (by rw [both.fp,p]; exact row.patch)
    rw [p] at out
    rw [Reloc.advance]
    exact ⟨t,both.append ⟨both.bias,_,by simp only [resolveCode,encodeFrag,bind,Option.bind,pure,
      List.append_nil],last⟩,out⟩

end Dual

namespace Dual.Reloc

-- Disjointness is needed only for subsequent records. Repeated targets
-- have last-writer semantics in the unrolled relocation sequence.
def Misses (base : Nat) (fp dst : W) (p : Nat) :=
  (∀ d ∈ [(-16 : Int),-24,-32], p < (cell fp d).toNat ∨ (cell fp d).toNat+8 ≤ p) ∧
  (p < (word base+dst).toNat ∨ (word base+dst).toNat+8 ≤ p)

theorem patched_other {base fp dst p} (h : Misses base fp dst p) (st : Storage) (value : W) :
    (patched base fp st dst value).mem p = st.mem p := by
  have off (d : Int) (hd : d ∈ [(-16 : Int),-24,-32]) :
      ¬((cell fp d).toNat ≤ p ∧ p < (cell fp d).toNat+8) := by have := h.1 _ hd; omega
  have endp := h.2
  simp only [patched,valueAt,Storage.poke,writeLE,if_neg (off (-16) (by simp)),
    if_neg (off (-24) (by simp)),if_neg (off (-32) (by simp))]
  exact if_neg (by omega)

theorem image_fixup (base : Nat) (fp : W) (st : Storage) (pairs : Nat → W × W)
    {j n} (mem : j < n) (safe : ∀ k, j < k → k < n →
      ∀ p, (word base+(pairs j).1).toNat ≤ p → p < (word base+(pairs j).1).toNat+8 →
        Misses base fp (pairs k).1 p) :
    readLE (image base fp st pairs n).mem (word base+(pairs j).1).toNat 8 =
      some (word base+(pairs j).2).toNat := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [image]
    by_cases last : j = n
    · subst j
      exact readLE_writeLE _ _ _ _ (word base+(pairs n).2).isLt
    · refine Eq.trans ?_ (ih (by omega) (fun k a b => safe k a (by omega)))
      apply readLE_ext
      intro p lo hi
      exact patched_other (safe n (by omega) (by omega) p lo hi) _ _

end Dual.Reloc
