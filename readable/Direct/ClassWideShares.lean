-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Switches and shares of the family wide. -/
import Direct.ClassKeys
import Direct.ClassWideRules
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
namespace Readable.Menu.Said.Wide
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
open KL.Nemotron (each)
open KL.Ints (is)
local notation "𝔽" => Direct.F
attribute [local instance] Frame.outline
def all (j : ℕ) := @asks ⟨true⟩ j
variable [Setting] [Depth] [Fact Sane] [Frame] [Stating] [Menu.Reach] {i} {N : Knows} (F : Filing) (lt : i < KL.Menu.layers)
  (h : ∀ θ W, N θ W → Based (blockData true) W ∧ Told W.weights) (near : Depth.far = false) (weight)
def stage : Scene := Said.block (b := true) (x := axis "share" 8) (more := []) F lt (by evident) h
local notation "𝕔" => stage F lt h
local notation "𝕞" => wideScope weight i
local notation "𝔸" => all (i + 1)
/-- All words but the table of distances. -/
def nearWords : Worded := { wideLayer with arrays := wideLayer.arrays.eraseIdx 11 }
theorem site {j k} (e : (blockKinds true).idxOf? k = some j) : Sited 𝕔 (kind.V 𝕞 k).switch (j + 1) (𝕞).bounds (blockLabels true) :=
  block_sited F lt _ h weight (by obtain ⟨_, rfl, -⟩ := List.idxOf?_eq_some_iff.1 e; simp) rfl
theorem sites : Sited 𝕔 (𝕞).switch 1 (𝕞).bounds (blockLabels true) ∧ Sited 𝕔 (routed.V 𝕞).switch 2 (𝕞).bounds (blockLabels true) := block_sites F lt _ h weight
include near
theorem placed : Placed 𝕔 nearWords s!"layer{i}" (i + 1) (blockIxs true 0) := have p := block_placed F lt _ h fun _ => near
  ⟨fun θ W n q m => p.1 θ W n q (List.Sublist.subset (((List.eraseIdx_sublist ..).flatMap _).append_right _ |>.append_right _) m), p.2⟩
def switchKeys := ["in/q", "in/k", "in/o", "in/down", "plain/q", "plain/k", "plain/o", "plain/down", "angles", "wide/ranks"]
theorem says_switches : Says (𝕔).N (generalSwitches.V 𝕞) (Keys 𝔸 switchKeys) := by
  have p := placed F lt h near; have s {j k} := site (j := j) (k := k) F lt h weight; obtain ⟨t, u⟩ := sites F lt h weight
  refine .begin ?_
  simp only [generalSwitches.V, normed, switchKeys, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  iterate 4
    refine .isOn (s (by value)) fun _ x => .isOn t fun _ y => ?_
    apply Adds.byKey; value
    refine (Adds.nought _ [] (x.mul (.sub .ofNat y)) (fun _ _ _ _ _ _ _ => .inl nofun) rfl (.of (by evident) (by evident) ?_)).1; focus (agree; done)
  iterate 4 word x; keyed (s (by value))
  word x; word y; keyed t
  refine .isOn u fun _ x => .made (by counting 𝕔) fun _ y => ?_
  apply Adds.byKey; value
  refine .notNegative _ [] (x.mul (.sub y .ofNat)) (fun _ _ _ _ _ _ _ => .inl nofun) (by evident) (.of (by evident) (by evident) ?_); focus (agree; done)
  exact .done trivial
theorem Adds.dealt {β} {k : Tensor.V → GV β} {R C key} (m : key ∈ ["bias", "bonus"]) (g : ∀ a, (Sees 𝕔 a [(173, 0)] [(173, 0)]
    fun W => (KL.Spec.Ex.leaf ⟨.weight, i + 1, "wide/words/" ++ key⟩ [.on [⟨255, 173⟩]]).val W) → Adds (𝕔).N (k a) R C) : Adds (𝕔).N (Scope.word.V (routed.V 𝕞) key >>= k) R C := by
  have := fun θ W n => ((h θ W n).2.layer lt (key := "wide/words/" ++ key) (r := .dealt s!"{s!"layer{i}"}/{"wide"}/{key}" 32 8) (by
    simp only [layerReadings, near]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem m)))).1
  obtain rfl | rfl : key = _ ∨ key = _ := by simpa using m
  all_goals
   exact .array (c := 𝕔) _ [] _ this rfl (((congrArg bitsOf (bits_named (by evident)).1).trans (bits_named (by evident)).2).trans_le (by decide +kernel))
    (by evident) (by evident) (by evident) fun a _ => g a
def shareKeys := ["wide/bias", "wide/lift", "wide/grade", "flat", "wide/mark", "wide/total", "wide/some", "wide/share0/0", "wide/share0/8388608", "wide/share2048/0",
  "wide/share2048/8388608", "wide/logit"]
theorem says_shares : Says (𝕔).N (shares.V (routed.V 𝕞) ((𝕞).axesOf "bonus")) (Keys 𝔸 shareKeys) := by
  have d := @Adds.dealt _ _ _ _ _ _ _ _ F lt h near weight
  have p := placed F lt h near; have u := (sites F lt h weight).2; have w := sees_model (c := 𝕔) (key := "wide") (fun θ W n => (h θ W n).2) (by simp)
  refine .begin ?_
  simp only [shares.V, bind_assoc]
  word rule; rename_i e; rw [show _ = [axis "eight" 8, axis "wide_rank" 8] from e]
  simp only [shareKeys, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  refine d (by simp) fun _ x => ?_; word x; word x
  refine d (by simp) fun _ x => ?_; keyed u; word x; keyed u; keyed u; keyed u; keyed u
  refine .made (by counting 𝕔) fun _ y => ?_; keyed u; keyed u
  iterate 4 table y; as y (fun x => if decide (x < 2) then 1 else 0) (is ⟨7, 176⟩ 0 + is ⟨7, 176⟩ 1); word x; keyed u
  refine .made w fun _ x => .made w fun _ x => ?_; keyed u
  exact .done trivial
end Readable.Menu.Said.Wide
