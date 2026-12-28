-- SPDX-License-Identifier: Apache-2.0
import ABI

namespace Dual

def Lane.location (l : Lane) : Lane := {l with cell := 0}
def Arg.locations (r : Arg) : Arg := {r with lanes := r.lanes.map Lane.location}

theorem lane_locations (out : Bool) (ls : List Lane) (st : Nat × List Lane) :
    (ls.foldl (placeLane out) st).2.map Lane.location =
      (ls.map Lane.location).reverse ++ st.2.map Lane.location := by
  induction ls generalizing st with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    unfold placeLane
    split <;> rfl

theorem placed_locations (out : Bool) (arg : Arg) (st : Nat × List Arg) :
    (placeArgument out st arg).2.map Arg.locations = arg.locations :: st.2.map Arg.locations := by
  simp only [placeArgument,List.map_cons,Arg.locations,List.map_reverse,lane_locations,
    List.map_nil,List.append_nil,List.reverse_reverse]

theorem argument_locations (out : Bool) (args : List Arg) (st : Nat × List Arg) :
    (args.foldl (placeArgument out) st).2.map Arg.locations =
      (args.map Arg.locations).reverse ++ st.2.map Arg.locations := by
  induction args generalizing st with
  | nil => rfl
  | cons arg args ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      placed_locations]

theorem plan_locations (m : Module) (sig : Sig) (arm : Bool) (depth : Nat) :
    (plan m sig arm depth).args.map Arg.locations =
      (classifySignature m sig arm).2.2.map Arg.locations := by
  simp only [plan,List.map_reverse,argument_locations,List.map_nil,List.append_nil,List.reverse_reverse]

-- Staging cells depend on the caller's frame. Neither the ABI bank,
-- lane index, byte interval nor indirect/hidden classification depends on it.
theorem abi_correspondence (m : Module) (sig : Sig) (arm : Bool) (depth : Nat) :
    let caller := plan m sig arm depth
    let callee := plan m sig arm 0
    caller.cur = callee.cur ∧ caller.result = callee.result ∧ caller.hidden = callee.hidden ∧
    caller.args.map Arg.locations = callee.args.map Arg.locations := by
  exact ⟨rfl,rfl,rfl,(plan_locations m sig arm depth).trans (plan_locations m sig arm 0).symm⟩

theorem lane_depth (out : Bool) (ls : List Lane) (st : Nat × List Lane) :
    (ls.foldl (placeLane out) st).1 =
      st.1+16*(ls.filter (fun l => out && l.bank != .stack)).length := by
  induction ls generalizing st with
  | nil => simp
  | cons l ls ih =>
    rw [List.foldl_cons,ih,List.filter_cons]
    unfold placeLane
    split <;> simp <;> omega

def scalarResult (t : Ty) : Arg :=
  ⟨t,false,[⟨if t.fp then .vec else .gp,0,0,t.width,0⟩]⟩

theorem abi_scalar_result (m : Module) (s : Cursor) (t : Ty) (scalar : t.object = false) :
    classify m s t true = (s,scalarResult t) := by
  obtain ⟨win,arm,var,gp,fp,stack⟩ := s
  cases t <;> try contradiction
  all_goals cases arm <;> cases win <;> cases var <;> try rfl
  all_goals simp [classify,aapcs,armWords,homogeneous,Ty.fp,Module.region,Ty.width,scalarResult] <;> rfl

end Dual
