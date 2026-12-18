-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The format of the family wide is that of its rules. -/
import Direct.ClassWideLayer
import Direct.ClassWideTold
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
open Wide
attribute [local instance] Frame.outline
local notation "𝔻" => blockData true
theorem long_of_far (d : Depth) (far : d.far) : d.reach = ⟨true⟩ := by obtain ⟨_ | _ | _ | _⟩ := d <;> first | rfl | cases far
variable [Setting] [Depth] (c : KL.Ints.Cells) (i : ℕ)
def WideStart : Tensors → Prop := Somewhere 𝔻 fun W => ∀ q ∈ @startAsks Depth.reach, q.Met W
def WideLayer : Tensors → Prop := Somewhere 𝔻 fun W =>
  (Keys (all (i + 1)) layerKeys W ∧ Keys (@asks Depth.reach (i + 1)) ("wide/far" :: outputKeys Depth.reach.long) W) ∧ Weights (i + 1) W
def WideSwitches : Tensors → Prop := Somewhere 𝔻 (Keys (all (i + 1)) switchKeys)
/-- One of the common rules. -/
def Windowed : Tensors → Prop := (@KL.Menu.windowed Depth.reach (@KL.Menu.shortest Depth.reach _) (i + 1)).Passes []
def UnservedStart : Tensors → Prop := Off 0 ["family"]
def UnservedLayer : Tensors → Prop := Somewhere 𝔻 fun W => ∀ q ∈ (kinKeys true).map (rangeItem true (i + 1)), q.Holds W
def UnservedSwitches : Tensors → Prop := Off (i + 1) offKinds
theorem steady_keys {D A ks} (h : (ks.map (pick A)).all fun q => (q.a :: q.gates).all (·.reads [] D)) : Steady D (Keys A ks) :=
  fun U V a t k => (keys_iff rfl).1 (steady_asks h U V a t ((keys_iff rfl).2 k))
theorem Wide.items_iff [R : KL.Spec.Reach] {W} : (∀ q ∈ weightItems (i + 1), q.Holds W) ↔ ∀ q ∈ (kinKeys true).map (rangeItem true (i + 1)), q.Holds W := by
  rw [items_keys ((kinKeys true).map ("wide/" ++ ·)) (by evident) (by evident), ← List.forall_mem_map (P := (Item.Holds · W)), show List.map (itemOf _) _ = (kinKeys true).map (rangeItem true (i + 1)) by evident]
theorem Wide.weights_iff {W} : Weights (i + 1) W ↔ Keys (all (i + 1)) (lined.map ("wide/" ++ · ++ "/line")) W ∧
    (∀ q ∈ (kinKeys true).map (rangeItem true (i + 1)), q.Holds W) ∧ ∀ g ∈ gauged (i + 1), g.Some 𝔻 W := by
  have s {l} {P : String → Prop} (h : l ⊆ kinKeys true) : (∀ k ∈ kinKeys true, k ∈ l → P k) ↔ ∀ k ∈ l, P k := forall_congr' fun _ => ⟨fun g m => g (h m) m, fun g _ => g⟩
  rw [show gauged (i + 1) = gaugedKeys.map (gaugeOf true (i + 1)) by evident]
  simp only [Weights, Keys, imp_and, forall_and, List.forall_mem_map, List.forall_mem_singleton, s (l := lined) (by decide), s (l := gaugedKeys) (by decide)]; tauto
variable [Fact Sane] [M : Outline] [Stating] [R : Menu.Reach] [B : Hybrid.Bounds] {c i H weight} (r : Ready H weight c) {θ W} (k : knows H [] θ W)
  (lt : i < KL.Menu.layers) {a : Tensor.V}
include r
theorem Ready.framed : ∃ Z : Frame, M = Z.outline ∧ Depth.reach = R.toReach ∧ (KL.Spec.Reach.long = false → Z.spans = 32) :=
  let ⟨a, b, d, e, u⟩ := r.sizes; ⟨⟨a, b, d⟩, e, r.reach ▸ rfl, r.reach ▸ u.spans⟩
include k in
theorem wide_world : ∃ U, knows H 𝔻 θ U ∧ W.weights = U.weights ∧ ∀ i < KL.Menu.layers, Dead (i + 1) U := by
  obtain ⟨U, t⟩ := (coherent_block true).world k.1; have n := k.twin t
  refine ⟨U, n, t.2.symm, fun i lt => ?_⟩
  have (key) (m : key ∈ ["first_k", "first_v"]) e he (o : ¬Ajar _ U e) := let m' : key ∈ kinKeys true := (by decide : _ ⊆ kinKeys true) m
    let ⟨_, w, _⟩ := r.weighs lt m' fun _ _ => id; let ⟨⟨u, v⟩, _⟩ := r.seated lt (fun _ _ => id) key m'
    Weighs.dead (c := r.at lt _ key) _ _ _ w u v n he fun l => o ((ajar_iff (l := Wide.P.gates (Wide.block (i + 1) (KL.Broad.awake (i + 1))) (@KL.Broad.Q KL.Broad.rooms))
      (ls := [(999, 1), (170, 0)]) (by evident) (by evident) n he).2 (opens (by fin_cases m <;> evident) l))
  exact List.forall_mem_cons.2 ⟨this _ (.head _), List.forall_mem_singleton.2 (this _ (.tail _ (.head _)))⟩
omit r in
theorem states_off {m : Scope.V} {j kinds} (h : ∀ W, Told W.weights → ∀ k ∈ kinds, Reads W ⟨.weight, j, "mask/wide/" ++ k⟩ (.flat ("mask/" ++ s!"{m.place}/{m.family}/{k}") [1])) :
    States H (off.V m kinds) (Off j kinds) := .forM fun k i => .made makes_isOn fun _ x => (says_nought x.2).congr fun _ W n => by rw [← (h W n.2.1 k i).row 0 one_pos]; rfl
section
variable (near : Depth.far = false)
include near
theorem states_wideStart (h : Lone a (numberOf "model/wide")) : States H (wideEnds.V a) WideStart := by
  obtain ⟨Z, rfl, e, s⟩ := r.framed; rw [WideStart, e]; exact .of (coherent_block _) (says_start r.filing near e s h)
include lt in
theorem states_general : States H (Scope.general.V (wideScope weight i) (wideDense s!"layer{i}" ++ inGroup)) fun w => WideLayer i w ∧ Windowed i w := by
  obtain ⟨_, _, _, -, u⟩ := r.sizes; obtain ⟨Z, rfl, e, s⟩ := r.framed
  refine (States.of (coherent_block _) (says_general r lt near e s)).congr fun _ W _ => ?_
  have w U (b : Based 𝔻 U) := windowed_iff (j := i + 1) u.made.1 (b.mono nofun)
  rw [WideLayer, Windowed, ← e]
  exact ⟨fun ⟨U, a, b, c, d, x, y, z, _⟩ => ⟨⟨U, a, b, ⟨c, List.forall_mem_cons.2 ⟨x _ (.head _), z⟩⟩, d⟩, b ▸ (w U a).2 y⟩,
    fun ⟨⟨U, a, b, ⟨c, x⟩, d⟩, y⟩ => ⟨U, a, b, c, d, List.forall_mem_singleton.2 (x _ (.head _)), (w U a).1 (b ▸ y), fun k m => x k (.tail _ m), trivial⟩⟩
include lt in
theorem states_generalSwitches : States H (generalSwitches.V (wideScope weight i)) (WideSwitches i) := by
  obtain ⟨Z, rfl, -⟩ := r.framed; exact .of (coherent_block _) (says_switches r.filing lt (fun _ _ n => ⟨n.1, n.2.1⟩) near weight)
include k in
theorem wide_passes : let F := KL.Menu.broad; let w := W.weights
    F.once.Passes F.onceData w ↔ WideStart w ∧ ∀ i < KL.Menu.layers, WideLayer i w ∧ WideSwitches i w := by
  obtain ⟨U, n, e, d⟩ := wide_world r k
  simp only [e, rules_iff rfl n.2.1 near n.1 d, WideStart, WideLayer, WideSwitches, Wide.Layer, weights_iff, items_iff]
  generalize Depth.reach = R; obtain ⟨_ | _⟩ := R
  all_goals
    refine and_congr ((steady_asks (by evident)).iff n.1).symm (forall₂_congr fun i _ => ?_)
    rw [(steady_keys (by evident)).iff n.1, (((steady_keys (by evident)).and (steady_keys (by evident))).and ((steady_keys (by evident)).and ((steady_items (by evident)).and steady_groups))).iff n.1]
    simp only [← keys_iff rfl]
    refine Iff.trans (and_congr_left' ((met_perm (by evident) (by evident)).trans (List.forall_mem_append.trans (and_congr List.forall_mem_append List.forall_mem_append))))
      ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨⟨a, b, d⟩, c⟩, fun ⟨⟨a, b, d⟩, c⟩ => ⟨⟨a, b, c⟩, d⟩⟩
end
variable (far : Depth.far)
include far
theorem states_unservedStart : States H (off.V (start.V "wide") ["family"]) UnservedStart :=
  states_off fun _ t => List.forall_mem_singleton.2 (t.owner (family := "wide") (by simp))
include lt in
theorem states_unservedLayer : States H ((wideScope weight i).weights.forM (inRange.V ·.2)) (UnservedLayer i) := by
  rw [show (wideScope weight i).weights = (kinKeys true).map fun key => (key, weight s!"{s!"layer{i}"}/{kin true}/{key}") from rfl]
  exact .of (coherent_block _) ((Adds.forM (C := fun x => (rangeItem true (i + 1) x.1).Holds) (List.forall_mem_map.2 fun _ m => says_range r lt (fun _ _ => id) m)).congr
    fun _ _ _ => by simp only [List.forall_mem_map])
include lt in
theorem states_unservedSwitches : States H (off.V (wideScope weight i) ("block" :: "plain" :: "experts" :: normed)) (UnservedSwitches i) :=
  states_off fun _ t _ m => t.switch lt (family := "wide") (by repeat constructor) m
include k in
theorem unserved_passes : let w := W.weights
    KL.Reach.unserved.once.Passes [] w ↔ UnservedStart w ∧ ∀ i < KL.Menu.layers, UnservedLayer i w ∧ UnservedSwitches i w := by
  obtain ⟨U, n, e, d⟩ := wide_world r k
  have l : Depth.reach = ⟨true⟩ := (long_of_far _ far)
  simp only [e, unserved_iff n.2.1 l (n.1.mono nofun) d, UnservedLayer, items_iff]
  exact and_congr_right' (forall₂_congr fun i _ => and_congr_left' ((steady_items (by evident)).iff n.1).symm)
end Readable.Menu.Said
