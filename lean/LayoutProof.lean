-- SPDX-License-Identifier: Apache-2.0
import Placement

namespace Dual

inductive LayoutFits (m : Module) (cfg : Config) : Array Symbol → Nat → List Group → Link → Prop where
  | done {syms pc} (length : pc = m.page+cfg.extent) (nonempty : m.page < pc)
      (range : let l := dataLayout m cfg {syms,start := m.page,stop := pc}
               l.bssEnd < 2^64 ∧ (m.win = true → roundUp l.bssEnd 4096 < 2^31)) :
      LayoutFits m cfg syms pc [] (dataLayout m cfg {syms,start := m.page,stop := pc})
  | more {syms pc g rest l}
      (label : labelGroup g = true → g.block = some (syms[g.fn]?.getD default).labels.size)
      (align : (pc+g.size)%4 = 0) (fits : pc+g.size ≤ m.page+cfg.extent)
      (tail : LayoutFits m cfg (recordGroup syms pc g) (pc+g.size) rest l) :
      LayoutFits m cfg syms pc (g::rest) l

theorem layout_total {m cfg syms pc gs l} (fit : LayoutFits m cfg syms pc gs l) :
    layGroups m cfg syms pc gs = .ok l := by
  induction fit with
  | @done syms pc length nonempty range =>
    have eq : (pc == m.page+cfg.extent && decide (pc > m.page)) = true := by
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]; exact ⟨length,nonempty⟩
    let link := dataLayout m cfg {syms,start := m.page,stop := pc}
    have address : (decide (link.bssEnd < 2^64) &&
        (!m.win || decide (roundUp link.bssEnd 4096 < 2^31))) = true := by
      cases w : m.win
      · simp only [Bool.not_false,Bool.true_or,Bool.and_true,decide_eq_true_eq]; exact range.1
      · simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨range.1,range.2 w⟩
    unfold link at address
    simp only [layGroups,eq,ensure,if_true,bind,Except.bind,pure,Except.pure,placeData,address]
  | @more syms pc g rest l label align fits tail ih =>
    rw [layGroups]
    cases h : labelGroup g
    · simp [h,ensure,align,fits,bind,Except.bind,pure,Except.pure,ih]
    · simp [h,label h,ensure,align,fits,bind,Except.bind,pure,Except.pure,ih]

def Target.Bound (l : Link) (fn : Nat) : Target → Prop
  | .sym id _ => (l.sym id).len ≠ 0
  | .label j => j < (l.sym fn).labels.size
  | _ => True

def targetRVA (l : Link) (fn next : Nat) : Target → Nat
  | .sym id k => ((l.sym id).pc+k)%2^64
  | .label j => ((l.sym fn).labels[j]?).getD 0
  | .base => 0
  | .fixup off => l.fixups+off
  | .resume => next

theorem resolve_total {l fn z} (bound : Target.Bound l fn z) (next : Nat) :
    resolve l fn next z = .ok (targetRVA l fn next z) := by
  cases z with
  | sym id k =>
    have ne : (l.sym id).len ≠ 0 := bound
    simp [resolve,targetRVA,ne]
  | label j =>
    have lt : j < (l.sym fn).labels.size := bound
    simp [resolve,targetRVA,lt]
  | base | fixup | resume => rfl

def plannedCode (l : Link) (fn next pc : Nat) : List Frag → Code
  | [] => []
  | z::zs =>
    let t := match z with | .fixed _ => 0 | .addr v => targetRVA l fn next v
    encodeFrag pc t z ++ plannedCode l fn next (pc+z.size) zs

theorem emit_parts_total {l fn} (next : Nat) (frags : List Frag) (pc : Nat) (acc : List Code)
    (refs : ∀ z, Frag.addr z ∈ frags → Target.Bound l fn z) :
    emitParts l fn next pc acc frags =
      .ok (frags.foldl (fun p z => p+z.size) pc,acc.reverse.flatten ++ plannedCode l fn next pc frags) := by
  induction frags generalizing pc acc with
  | nil => simp [emitParts,plannedCode]
  | cons z zs ih =>
    have tail := fun v h => refs v (List.mem_cons_of_mem z h)
    cases z with
    | fixed code =>
      simp only [emitParts,bind,Except.bind,pure,Except.pure,plannedCode,ih _ _ tail,List.foldl_cons,
        List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
        List.append_assoc,encodeFrag,Frag.size]
    | addr v =>
      simp only [emitParts,resolve_total (refs v (by simp)),bind,Except.bind,pure,Except.pure,plannedCode,
        ih _ _ tail,List.foldl_cons,List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,
        List.append_nil,List.append_assoc,encodeFrag,Frag.size,address_len]

theorem planned_size (pc : Nat) (frags : List Frag) :
    frags.foldl (fun p z => p+z.size) pc = pc+frags.foldl (fun p z => p+z.size) 0 := by
  have aux (p q : Nat) : frags.foldl (fun n z => n+z.size) (p+q) =
      p+frags.foldl (fun n z => n+z.size) q := by
    induction frags generalizing q with
    | nil => rfl
    | cons z zs ih => rw [List.foldl_cons,List.foldl_cons,Nat.add_assoc,ih]
  exact aux pc 0

theorem edges_total {l fn} (next : Nat) (es : List Target) (refs : ∀ z ∈ es, Target.Bound l fn z) :
    es.mapM (resolve l fn next) = .ok (es.map (targetRVA l fn next)) := by
  induction es with
  | nil => rfl
  | cons z zs ih =>
    rw [List.mapM_cons,resolve_total (refs z (by simp)),ih (fun v hv => refs v (by simp [hv]))]
    rfl

def plannedSite (l : Link) (pc : Nat) (g : Group) :=
  Site.mk g pc (g.edges.map (targetRVA l g.fn (pc+g.size)))
    (plannedCode l g.fn (pc+g.size) pc g.frags)

inductive Relocatable (l : Link) : Nat → Array Site → List Group → Array Site → Prop where
  | done (out) : Relocatable l l.stop out [] out
  | more {pc acc g rest out}
      (targets : ∀ z ∈ g.edges, Target.Bound l g.fn z)
      (refs : ∀ z, Frag.addr z ∈ g.frags → Target.Bound l g.fn z)
      (ijump : ∀ d, g.delta = some d → (l.sym g.fn).pc+d ∈ (plannedSite l pc g).edges)
      (tail : Relocatable l (pc+g.size) (acc.push (plannedSite l pc g)) rest out) :
      Relocatable l pc acc (g::rest) out

theorem emit_total {l pc acc gs out} (fit : Relocatable l pc acc gs out) :
    emitFrom l pc acc gs = .ok out := by
  induction fit with
  | done => simp [emitFrom,ensure,bind,Except.bind,pure,Except.pure]
  | @more pc acc g rest out targets refs ijump tail ih =>
    have parts := emit_parts_total (pc+g.size) g.frags pc [] refs
    rw [planned_size,List.reverse_nil,List.flatten_nil,List.nil_append] at parts
    have edge := edges_total (pc+g.size) g.edges targets
    cases hd : g.delta with
    | none =>
      simp only [emitFrom,emitGroup,edge,hd,parts,bind,Except.bind,pure,Except.pure,ensure,Group.size,
        beq_self_eq_true,if_true] at *
      exact ih
    | some d =>
      have ok := List.contains_iff_mem.mpr (ijump d hd)
      simp only [plannedSite] at ok
      simp only [emitFrom,emitGroup,edge,hd,parts,ok,bind,Except.bind,pure,Except.pure,ensure,Group.size,
        beq_self_eq_true,if_true] at *
      exact ih

theorem lower_total {m cfg gs l sites} (supported : groups m cfg = .ok gs)
    (fit : LayoutFits m cfg (Array.replicate m.names.size {}) m.page gs.toList l)
    (refs : Relocatable l l.start #[] gs.toList sites)
    (closed : (Output.mk l sites).closed = true)
    (placement : placementCheck m ⟨l,sites⟩ = true)
    (startup : startupCheck m cfg ⟨l,sites⟩ = true) : lower m cfg = .ok ⟨l,sites⟩ := by
  have pass1 : layout m cfg gs = .ok l := layout_total fit
  have pass2 : emit l gs = .ok sites := emit_total refs
  simp only [lower,lowerCore,supported,bind,Except.bind,pass1,pass2,closed,if_true,
    pure,Except.pure,placement,startup,Bool.and_true]

end Dual
