-- SPDX-License-Identifier: Apache-2.0
import Sequences

namespace Dual

theorem Run.unique {step n s t u} (h : Run step n s t) (k : Run step n s u) : t = u := by
  induction h with
  | refl => cases k; rfl
  | next e _ ih =>
    cases k with
    | next f g =>
      cases step_deterministic e f
      exact ih g

theorem Run.prefix {step n m s t u} (h : Run step n s t) (k : Run step m s u) (le : n ≤ m) :
    Run step (m-n) t u := by
  obtain ⟨v,b,c⟩ := steps_split (n := n) (m := m-n) (by rw [Nat.add_sub_of_le le]; exact k)
  exact h.unique b ▸ c

theorem Run.stop {step n s t} (h : Run step n s t) (stop : step s = none) : n = 0 ∧ t = s := by
  cases h with
  | refl => exact ⟨rfl,rfl⟩
  | next h _ => rw [stop] at h; contradiction

theorem Run.limit {step n m s t u} (h : Run step n s t) (k : Run step m s u)
    (stop : step t = none) : m ≤ n := by
  by_cases hn : n ≤ m
  · have eq := ((h.prefix k hn).stop stop).1
    omega
  · omega

def Later (s t : State) := s.trace <+: t.trace

theorem Later.refl (s : State) : Later s s := List.prefix_refl _
theorem Later.trans {s t u} (h : Later s t) (k : Later t u) : Later s u := List.IsPrefix.trans h k

theorem recorded (s : State) (p : W) (e : Event) : Later s (s.record p e) := by
  unfold State.record; split
  · exact ⟨[e],rfl⟩
  · exact .refl _

theorem load_trace {s t : State} {p w v} (h : s.load p w = some (v,t)) : Later s t := by
  simp only [State.load,bind,Option.bind_eq_some,pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  exact recorded _ _ _

theorem store_trace {s t : State} {p w v} (h : s.store p w v = some t) : Later s t := by
  simp only [State.store,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at h
  obtain ⟨_,_,rfl⟩ := h
  exact recorded _ _ _

theorem mem_trace {s t : State} {load vec r p w} (h : s.memOp load vec r p w = some t) : Later s t := by
  cases load with
  | false => (have z := store_trace h; exact z)
  | true =>
    cases vec <;> simp only [State.memOp,if_true,Bool.false_eq_true,if_false,bind,
      Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at h
    all_goals
      obtain ⟨⟨v,u⟩,k,rfl⟩ := h
      (have z := load_trace k; exact z)

theorem sys_trace {env s nr regs t} (h : sysEvent env s nr regs = some t) : Later s t := by
  simp only [sysEvent,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at h
  obtain ⟨⟨r,_⟩,_,rfl⟩ := h
  exact ⟨[.kernel (s.reg nr) (regs.map s.reg) r],rfl⟩

theorem X64.push_trace {s t v} (h : X64.push s v = some t) : Later s t := by
  simp only [X64.push,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at h
  obtain ⟨_,k,rfl⟩ := h
  (have z := store_trace k; exact z)

theorem X64.pop_trace {s t ret} (h : X64.pop s ret = some t) : Later s t := by
  simp only [X64.pop,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at h
  obtain ⟨⟨_,_⟩,k,rfl⟩ := h
  split <;> (have z := load_trace k; exact z)

theorem X64.trace {env s t i} (h : X64.eval env i s = some t) : Later s t := by
  cases i with
  | pushBP => exact push_trace h
  | popBP | ret => exact pop_trace h
  | mem => (have z := mem_trace h; exact z)
  | mxcsr load =>
    cases load with
    | false => (have z := store_trace h; exact z)
    | true =>
      simp only [eval,if_true,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at h
      obtain ⟨⟨_,_⟩,e,_,_,rfl⟩ := h
      (have z := load_trace e; exact z)
  | callBP d =>
    simp only [eval,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at h
    obtain ⟨⟨_,_⟩,e,_,f,rfl⟩ := h
    (have z := (load_trace e).trans (push_trace f); exact z)
  | syscall =>
    simp only [eval,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at h
    obtain ⟨_,e,rfl⟩ := h
    (have z := sys_trace e; exact z)
  | divide sign =>
    cases sign <;> simp only [eval,divide,bind,Option.bind_eq_some,pure,Option.some.injEq,if_true,
      Bool.false_eq_true,if_false,true_and,exists_const] at h
    all_goals obtain ⟨_,_,_,_,rfl⟩ := h; exact .refl _
  | ud2 => contradiction
  | _ =>
    simp only [eval,pure,Option.some.injEq,true_and,exists_const] at h
    repeat' first | subst t; exact .refl _ | split at h | simp only [bind,Option.bind_eq_some,Option.some.injEq,true_and,exists_const] at h

theorem A64.trace {env s t i} (h : A64.eval env i s = some t) : Later s t := by
  cases i with
  | mem => (have z := mem_trace h; exact z)
  | probe => (have z := store_trace h; exact z)
  | svc => (have z := sys_trace h; exact z)
  | stp =>
    simp only [eval,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at h
    obtain ⟨_,e,_,f,rfl⟩ := h
    (have z := (store_trace e).trans (store_trace f); exact z)
  | ldp =>
    simp only [eval,bind,Option.bind_eq_some,pure,Option.some.injEq,true_and,exists_const] at h
    obtain ⟨⟨_,_⟩,e,⟨_,_⟩,f,rfl⟩ := h
    (have z := (load_trace e).trans (load_trace f); exact z)
  | brk => contradiction
  | adrp =>
    simp only [eval,adrp,setRd,pure,Option.some.injEq,true_and,exists_const] at h
    split at h <;> subst t <;> exact .refl _
  | adr | wide =>
    simp only [eval,setRd,pure,Option.some.injEq,true_and,exists_const] at h
    split at h <;> subst t <;> exact .refl _
  | _ =>
    simp only [eval,pure,Option.some.injEq,true_and,exists_const] at h
    repeat' first | subst t; exact .refl _ | split at h | simp only [bind,Option.bind_eq_some,Option.some.injEq,true_and,exists_const] at h

theorem machine_trace {a : ISA} {env rom s t} (h : a.machine env rom s = some t) : Later s t := by
  cases a with
  | amd64 =>
    simp only [ISA.machine,X64.step,bind,Option.bind_eq_some] at h
    obtain ⟨⟨i,n⟩,_,e⟩ := h
    (have z := X64.trace e; exact z)
  | arm64 =>
    simp only [ISA.machine,A64.step,bind,Option.bind_eq_some] at h
    obtain ⟨_,_,_,_,e⟩ := h
    exact A64.trace e

theorem Run.trace {a : ISA} {env rom n s t} (h : Run (a.machine env rom) n s t) :
    s.trace <+: t.trace := by
  induction h with
  | refl => exact List.prefix_refl _
  | next e _ ih => exact (machine_trace e).trans ih

end Dual
