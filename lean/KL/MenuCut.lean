-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuCut.lean: the kinds that a frame doesn't lay, layer by layer, and their tensors. -/
import KL.MenuLineTotal
namespace KL.Menu
open Spec
def kindNames : List String := "all/identity" :: (["block", "plain", "experts", "near", "far"].map ("ints/" ++ ·) ++
  ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"].map ("super/" ++ ·) ++ ["block", "plain", "experts", "q", "k", "o", "down"].map ("wide/" ++ ·))
/-- The weights that only a kind reads. A family's whole has all those of its layer. From 256 on lie super's matrices. -/
def under (kind : String) (high : Bool) (key : String) : Bool := let words (l : List String) := l.any fun k => key = "wide/words/" ++ k ∨ key ∈ ["", "/low", "/high"].map ("wide/ints/" ++ k ++ ·)
  let routed := ["half_silu", "gates", "times", "grain", "farthest"].map ("routed_" ++ ·); let ends (k : String) := [k, k ++ "_least", k ++ "_keep"]
  if high then match kind with
    | "super/layer" => true | "super/narrow" => key ∈ ends "out" | "super/wide" => key ∈ ends "wide_out" | "super/attention" => key ∈ ["q", "k", "v"] ++ ends "o"
    | "super/state_space" => key ∈ ["x", "x_taps", "x_bias", "bc", "bc_taps", "bc_bias", "z", "z_scale", "step", "step_bias", "step_scale", "rate", "skip", "floor"]
    | "super/experts" => key ∈ ["router", "router_scale", "bonus", "expert_scale", "latent", "grade", "up", "down", "routed_out", "shared_up", "shared_down_scale"] ++ ends "shared_down" | _ => false
  else key = "mask/" ++ kind || match kind with
    | "ints/block" => ¬(key.startsWith "wide/" ∨ key.startsWith "mask/") ∨ key.startsWith "mask/dense" | "super/layer" => key.startsWith "mask/bytes" | "wide/block" => key.startsWith "wide/" ∨ key.startsWith "mask/wide"
    | "ints/experts" => key ∈ ["router", "routed_gate", "routed_up", "routed_down"] ++ routed.map ("words/" ++ ·)
    | "wide/experts" => key ∈ ["router", "routed_gate", "routed_up", "routed_down"].map ("wide/" ++ ·) ∨ words (routed.erase "routed_times" ++ ["routed_curve", "routed_peaks", "largest", "flat", "loudest", "routed_down_line"])
    | "wide/q" => words ["q_eps", "q_root"] | "wide/k" => words ["k_eps", "k_root"] | "wide/o" => key = "wide/second_o" ∨ words ["o_eps", "o_root", "o_target", "aside", "second_o_line"] | "wide/down" => key = "wide/second_down" ∨ words ["down_eps", "down_root", "down_target"] | _ => false
variable [Depth]
/-- The kinds that layer i lacks, counted from 1. -/
def lacking (i : ℕ) : List String := if i = 0 then [] else Depth.kinds[i - 1]?.elim [] fun m => (kindNames.zipIdx.filter fun q => ¬m.testBit q.2).map (·.1)
/-- **This weight isn't laid.** Past a chunk, a cut takes all of wide's rows. -/
def gone (n : Nm) : Bool := n.kind = .weight ∧ ((lacking (n.layer % 256)).any (under · (256 ≤ n.layer) n.key) ∨ (Depth.far ∧ Depth.kinds ≠ []) ∧ n.layer = 0 ∧ under "wide/block" false n.key)
omit [Depth] in
/-- Untrusted: a number in limbs, behind masks. -/
def limbed : Ex → Option (Nm × List ℤ)
  | .mul (.leaf ⟨.weight, _, _⟩ _) b | .mul (.num 1) b => limbed b
  | a => let c := match a with | .add (.num c) _ => c | _ => 0
    match a.names with | n :: l => if n.kind = .cell ∧ l.all (· = n) then some (n, if c = 0 then [] else (List.range (l.length + 1)).map fun k => c / 128 ^ k % 128) else none | _ => none
omit [Depth] in
/-- Untrusted: the cells that the rules make 0 or constant, or no longer read; and all cells. -/
@[noinline] def cellsGone (K : Cut) (R : Rules) : Table (List ℤ) × Std.HashSet (ℕ × String) := let (l, rest) := R.zero.partition K.touched; let cellsOf (l : List Ex) := (l.foldr (leaves .cell) []).map (tag ·.1)
  let limbs := Std.HashSet.ofList ((R.within.filter (·.2.2 = (0, 127))).map (tag ·.1))
  let step (s : Table (List ℤ) × List Ex × List Ex) := let found : Table (List ℤ) := .ofList (s.2.1.filterMap fun | .leaf n _ | .mul (.num _) (.leaf n _) => if n.kind = .cell then some (tag n, []) else none | a => ((limbed a).map fun q => (tag q.1, q.2)).filter (limbs.contains ·.1))
    let K : Cut := { cells n := found[tag n]? }; let (more, rest) := s.2.2.partition K.touched
    (found.fold (·.insert · ·) s.1, ((s.2.1 ++ more).map (·.put K.value)).filter (· ≠ .num 0), rest)
  let s := step (step (step (step ({}, (l.map (·.put K.bare)).filter (· ≠ .num 0), rest)))); let read := Std.HashSet.ofList (cellsOf (s.2.1 ++ s.2.2)); let all := cellsOf R.zero
  (all.foldl (fun h k => if read.contains k then h else h.insertIfNew k []) s.1, .ofList (all ++ (R.within.filter (·.1.kind = .cell)).map (tag ·.1)))
/-- The weights with their shapes in the one-time rules, and the cells. Those of batches are looked for when they are asked. -/
def cutOf (once batch : Unit → Rules) : Cut := if Depth.kinds = [] then {} else let R := once (); let known : Std.HashMap (ℕ × String) Bool := {}
  let uses := (R.zero ++ R.within.map fun q => Ex.leaf q.1 q.2.1).foldr (leaves .weight) []; let known := uses.foldl (fun h q => if h.contains (tag q.1) then h else h.insert (tag q.1) (gone q.1)) known
  let shapes := (uses.foldl (fun (h : Table (List ℕ)) q => if known.getD (tag q.1) false then let t := q.2.map Ix.top; h.alter (tag q.1) fun x => some (x.elim t (·.zipWith max t)) else h) {}).toList.mergeSort fun a b => a.1.1 < b.1.1 ∨ a.1.1 = b.1.1 ∧ a.1.2 ≤ b.1.2
  let weights : Array (Nm × List ℕ) := ((shapes.map fun q => (⟨.weight, q.1.1, q.1.2⟩, q.2)).filter (gone ·.1)).toArray; let at' : Table ℕ := .ofList (weights.toList.zipIdx.map fun q => (tag q.1.1, q.2))
  let K : Cut := { weights, place n := at'.getD (tag n) 0 }; let first := Thunk.mk fun _ => cellsGone K R; let later := Thunk.mk fun _ => (cellsGone K (batch ())).1
  { K with cells n := if first.get.2.contains (tag n) then first.get.1[tag n]? else later.get[tag n]? }
omit [Depth] in
/-- Untrusted: the rules that keep a cut from being taken. -/
def uncut (K : Cut) (R : Rules) : List String := let say (a : Ex) := s!"{a.names.eraseDups.map fun n => s!"{n.layer}:{n.key}{if K.lacks n then "!" else ""}"}"
  ((R.zero.filter (K.ex · |>.has K.lacks)).map (s!"reads {say <| K.ex ·}") ++ (R.within.filter (¬K.sound { within := [·] })).map (s!"range {·.1.key}") ++ (R.bits.filter (¬K.sound { bits := [·] })).map (s!"bits {·.1.table.key}") ++
    if K.whole R then [] else let l := R.zero.filter K.touched; let z := (l.map (·.put K.bare)).filter (· matches .leaf ..)
      (l.filter fun a => ¬K.whole { zero := a :: z }).map (s!"whole {say <| ·.put K.bare}")).take 12
theorem cutOf_gone {once batch} : ∀ q ∈ (cutOf once batch).weights.toList, gone q.1 := by
  unfold cutOf; split; · nofun
  exact fun q m => (List.mem_filter.1 m).2
/-- Weights that are 0 where nothing is laid keep the cut's rules. -/
theorem cutOf_holds {once batch} {W : World} (h : ∀ n, gone n → ∀ l, W n l = 0) : ({ zero := (cutOf once batch).zeros } : Rules).Hold W := fun _ _ =>
  ⟨List.forall_mem_map.2 fun q m => by simp [h _ (cutOf_gone q m)], nofun, nofun⟩
end KL.Menu
