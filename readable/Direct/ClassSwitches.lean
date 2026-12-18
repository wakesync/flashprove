-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The switches of a class are held to the common rules. -/
import Direct.ClassPieces
import Direct.ClassUsual
import Direct.ClassInts
import Direct.ClassWide
import Direct.ClassSuper
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
local notation "up" m => StateT.lift (StateT.lift m)
variable [Setting] [Depth] (c : KL.Ints.Cells) (i : ℕ)
abbrev served := usual Depth.far Depth.grain
open KL.Menu in
def firstRules : List KL.Spec.Ex := [KL.Menu.byFamily served (fun _ => 1) - 1, bytes.on - KL.Menu.byFamily served fun F => .upTo F.head.length fun j => .tie (KL.var KL.Menu.byte) (KL.num j),
  1 - KL.Menu.wide.raw (.num 0), KL.Menu.word 1 skips]
def CommonSwitches (_ : KL.Ints.Cells) (w : Tensors) : Prop :=
  (∀ a ∈ firstRules, Nought a (ofWeights w)) ∧ ∀ i < KL.Menu.layers, ∀ a ∈ KL.Menu.layerOnce served i, Nought a (ofWeights w)
abbrev lit (name : String) := wordOf ("mask/" ++ name) 0
def Fitting (layer family : String) (parts : List (String × List String)) (needed : List (String × Axes)) : Prop := let up' (kind : String) := lit s!"{layer}/{family}/{kind}"
  up' parts.head!.1 * (1 - lit (start family).switch) = 0 ∧ (∀ q ∈ parts, up' q.1 - (q.2.map up').sum = 0) ∧
    ∀ q ∈ needed, ∀ a ∈ q.2.filter (·.masks ≠ []), up' q.1 * (1 - liveAt a 0) = 0
theorem all_ok {p : Prop} : (∀ e, Ok e → p) ↔ p := ⟨(· 0 fun _ => Nat.zero_le _), fun h _ _ => h⟩
theorem Masking.first {W i key mask n g} (h : Masking W i key mask n g) (name) (p : 0 < n) : liveAt (boundedOf name n mask) 0 = W ⟨.weight, i, "mask/" ++ key⟩ [0] :=
  (h.bound.live p).trans (h.raw 0 p).symm
theorem knows.plain {H θ W} (k : knows H [] θ W) : knows H [] θ (ofWeights W.weights) := k.twin ⟨⟨fun _ => k.1.small _, nofun⟩, rfl⟩
theorem first_iff {U : KL.Spec.World} (f : Filing) (t : Told U.weights) : (∀ a ∈ firstRules, Nought a U) ↔ ((parts.map (·.1)).map fun x => lit (start x).switch).sum - 1 = 0 ∧
    (∀ η, InRange η → let j := η (axis "head_byte" 3); liveAt (boundedOf "head_byte" 3) j -
      ((parts.map (·.1)).map fun x => lit (start x).switch * if decide (j = 0 ∨ x = "super") then 1 else 0).sum = 0) ∧
    1 - liveAt (boundedOf "d0" 16) 0 = 0 ∧ lit s!"layer{0}/all/identity" = 0 := by
  have a := (masking_model f t (.head _)).first "d0" (by decide); have b := masking_model f t (.tail _ (.head _))
  have x q m := (switching_start f t q m).1; have z := (switching_layer f t KL.Menu.layers_le.1 _ (.head _) _ (.head _)).1
  have V : Dict.Valid [(KL.Menu.byte, [axis "head_byte" 3])] := ⟨by simp, by simp [Dict.axes], by unfold Bare; decide, by decide⟩
  simp only [firstRules, List.forall_mem_cons, toString, String.append_assoc, String.reduceAppend] at x z ⊢
  refine and_congr ?_ (and_congr (V.forall_iff fun η e m => ?_).symm ?_)
  on_goal 2 =>
    have y : e KL.Menu.byte = η (axis "head_byte" 3) := (m.get (.head _)).trans index_one; have lt : e KL.Menu.byte < 3 := Nat.lt_succ_of_le (m.ok _)
    have := b.star _ lt; rw [Nat.div_one] at this; rw [← y, b.bound.live lt, ← this]
    refine (congrArg (· = 0) ?_).to_iff; rw [Ex.val_sub, Int.cast_sub]; refine congrArg₂ _ (by simp [KL.Menu.bytes, KL.Menu.Mask.on, KL.Menu.Mask.name]) ?_
    simp [served, usual, lean, parts, lit, start, toString, KL.Menu.word, KL.Menu.Family.switch, KL.Menu.Family.key, KL.Menu.byFamily, x, lt, -mul_ite]
  all_goals simp [served, usual, lean, parts, lit, start, toString, Nought, KL.Menu.word, KL.Menu.Family.switch, KL.Menu.Family.key, KL.Menu.Mask.raw, KL.Menu.skips,
    all_ok, KL.Menu.byFamily, KL.Menu.wide, a, x, z]
section
variable [Fact Sane] [Outline] [Stating] {U β : Type} {N : Tabs Direct.F → U → Prop} {C : U → Prop} {Q : β → Prop}
theorem Adds.is {α} {m : V α} {v} {k : α → GV β} (h : Makes m (· = v)) (g : Adds N (k v) Q C) : Adds N ((up m) >>= k) Q C := .made h fun _ e => e ▸ g
theorem Adds.each {α γ : Type} {l : List α} {m : α → GV γ} {S : α → γ → Prop} {k} (h : ∀ x, Adds N (m x) (S x) fun _ => True)
    (g : ∀ ys, List.Forall₂ S l ys → Adds N (k ys) Q C) : Adds N (l.mapM m >>= k) Q C :=
  .quiet (.congr (.mapM (C := fun _ _ => True) fun x _ => h x) (by simp)) g
theorem Adds.sums {α : Type} {l : List α} {m} {φ : α → Place → Direct.F} {k : List Tensor.V → GV β} (h : ∀ x, Adds N (m x) (∀ θ, Has · θ (φ x)) fun _ => True)
    (g : ∀ ys, (∀ θ, Has (added.V ys) θ fun η => (l.map (φ · η)).sum) → Adds N (k ys) Q C) : Adds N (l.mapM m >>= k) Q C :=
  Adds.each (S := fun x y => ∀ θ, Has y θ (φ x)) h fun _ e => g _ fun θ => has_added (List.Forall₂.imp (fun _ _ k => k θ) e)
theorem Adds.total {α : Type} {l : List α} {name : α → String} {k : List Tensor.V → GV β} (g : ∀ ys, Lone (added.V ys) (l.map fun x => lit (name x)).sum → Adds N (k ys) Q C) :
    Adds N ((l.mapM fun x => up isOn.V (name x)) >>= k) Q C :=
  Adds.each (S := fun x y => Lone y (lit (name x))) (fun x => .lift makes_isOn) fun ys e => g _ <| by
    have (s p) (k : Lone s p) : Lone (ys.foldl (· + ·) s) (p + (l.map fun x => lit (name x)).sum) := by
      clear g; induction e generalizing s p with
      | nil => exact (add_zero p).symm ▸ k
      | cons z _ ih => simpa only [add_assoc, List.foldl, List.map, List.sum_cons] using ih _ _ (k.add z)
    simpa only [zero_add, added.V] using this 0 0 ⟨rfl, fun _ => Has.ofNat.congr (by simp)⟩
theorem says_fit {layer family parts needed} (s : ∀ q ∈ needed, ∀ a ∈ q.2.filter (·.masks ≠ []), Sized [a] ∧ 0 < a.size) :
    Says N (fitTogether.V layer family parts needed) fun _ => Fitting layer family parts needed :=
  .congr (.made makes_isOn fun _ a => .made makes_isOn fun _ b => .next (says_nought (a.mul (Lone.one.sub b)).2) <|
    .next (.forIn fun q _ => .made makes_isOn fun _ a => .total fun _ b => .next (says_nought (a.sub b).2) (.pure rfl)) <|
    .next (.forIn fun q m => .next (.forIn fun v i => have s := s q m v i
      .made makes_isOn fun _ a => .made (makes_begun s.1 s.2) fun _ b => .next (says_nought (a.mul (Lone.one.sub b)).2) (.pure rfl)) (.pure rfl)) (.pure trivial))
    fun _ _ _ => by simp only [and_true]; rfl
end
variable [Fact Sane] [M : Outline] [Stating] [R : Menu.Reach] [B : Hybrid.Bounds] {c i H weight} (r : Ready H weight c) {θ W} (k : knows H [] θ W)
  (lt : i < KL.Menu.layers) {a : Tensor.V}
include r
set_option maxHeartbeats 1000000 in
theorem states_switches : States H (switches.V weight) fun w => CommonSwitches c w ∧ (Depth.far → UnservedStart w ∧ FarLayers w) ∧
    ∀ i < KL.Menu.layers, SuperSwitches i w ∧ if Depth.far then UnservedSwitches i w else WideSwitches i w := by
  obtain ⟨terms, slots, spans, e, u⟩ := r.sizes; have f := r.filing
  have eight : M.cards = 8 := e ▸ rfl; have deep : layers = KL.Menu.layers := e ▸ rfl; have wide : channels = boundedOf "d0" 16 :: channelTail := e ▸ rfl
  have model := f.model; simp only [modelMasks, List.forall_mem_cons] at model
  let skips (i : ℕ) := if i < KL.Menu.layers then lit s!"layer{i}/all/identity" else 1
  have skip i : Makes (if i < KL.Menu.layers then isOn.V s!"layer{i}/all/identity" else pure 1) (Lone · (skips i)) := by
    unfold skips; split; exacts [makes_isOn, .pure .one]
  have live : Makes (liveOn.V (boundedOf "head_byte" 3)) (∀ θ, Has · θ fun η => liveAt (boundedOf "head_byte" 3) (η (axis "head_byte" 3))) :=
    (makes_liveOn model.2.1.sized).mono fun _ ⟨_, h, a⟩ => h ▸ a.2
  rw [switches.V, deep, wide]
  refine .congr (.is makes_headInputs <| .total fun _ a => .next (says_nought (a.sub .one).2) <| .when (states_unservedStart r) <|
    .made (makes_begun model.1.sized (show 0 < 16 by decide)) fun _ a => .next (says_nought (Lone.one.sub a).2) <| .made live fun _ a =>
    .sums (fun _ => .made makes_isOn fun _ x => .made (makes_marks (List.forall_mem_singleton.2 ⟨rfl, rfl⟩)) fun _ y => .pure fun θ => (x.2 θ).mul (y.2 θ))
      fun _ b => .next (says_zero fun θ => (a θ).sub (b θ)) <| .made (skip 0) fun _ a => .next (says_nought a.2) <|
    .is (makes_intsAxles eight) <| .is (makes_wideAxles eight) <| .next (.forIn (C := fun i (W : KL.Spec.World) => (∀ a ∈ KL.Menu.layerOnce served i, Nought a (ofWeights W.weights)) ∧
      SuperSwitches i W.weights ∧ if Depth.far then UnservedSwitches i W.weights else WideSwitches i W.weights) fun i m => ?_) (.when (k := pure) (states_farLayers r) (.pure trivial))) fun _ W k => ?_
  · have lt := List.mem_range.1 m; have own := f.layer i lt; simp only [layerMasks, List.forall_mem_cons, String.reduceAppend] at own
    have g : 0 < 8192 / Depth.grain := by rcases u.grain with h | h <;> rw [h] <;> decide
    have last : Adds (knows H []) (if Depth.far then off.V (wideScope weight i) ("block" :: "plain" :: "experts" :: normed) >>= fun _ => pure (ForInStep.yield PUnit.unit)
        else generalSwitches.V (wideScope weight i) >>= fun _ => pure (.yield ⟨⟩)) (· = .yield ⟨⟩) fun W => if Depth.far then UnservedSwitches i W.weights else WideSwitches i W.weights := by
      split
      · exact .congr (.next (states_unservedSwitches r lt ‹_›) (.pure rfl)) (by simp)
      · exact .congr (.next (states_generalSwitches r lt (by simp_all)) (.pure rfl)) (by simp)
    refine .congr (.made (skip i) fun _ a => .total fun _ b => .next (says_nought ((a.add b).sub .one).2) <| .made (skip i) fun _ a => .made (skip (i + 1)) fun _ b =>
      .next (says_nought (a.mul (Lone.one.sub b)).2) <| .is makes_intsDense <| .is makes_intsRouted <| .is makes_wideDense <|
      .is makes_wideRouted <| .is makes_wideChosen <| .is (makes_general weight i eight) <| .next (.forIn (C := fun (x : (String × _) × _) (W : KL.Spec.World) =>
        Fitting s!"layer{i}" x.1.1 x.1.2 x.2 ∧ (x.1.1 = "super" → SuperSwitches i W.weights) ∧ (x.1.1 = "wide" → if Depth.far then UnservedSwitches i W.weights else WideSwitches i W.weights)) fun x m => .next (says_fit ?_) <| .when (fun _ => states_superSwitches r lt) ?_) (.pure rfl))
      fun _ W k => ?_
    on_goal 2 => split; exacts [last.congr fun _ _ _ => (imp_iff_right ‹_›).symm, .congr (.pure rfl) (by simp [*])]
    revert x
    all_goals
      rw [r.bounds]
      simp only [Fitting, parts, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons, intsAxles, wideAxles, Axles.queries, Axles.keys, intsHeads, intsExperts, intsDense,
        intsRouted, wideDense, wideChosen, inGroup, Hybrid.mixerHeads, Hybrid.queries, pair, show coordinate = [axis "c0" 2, axis "c1" 32] by decide +kernel, List.head!_cons,
        List.cons_append, List.nil_append, Hybrid.Bounds.group, Hybrid.Bounds.member, Hybrid.Bounds.query, Hybrid.Bounds.keyHead, Hybrid.Bounds.pick, Hybrid.Bounds.expert,
        Hybrid.Bounds.neuron, Hybrid.Bounds.shared, show ∀ a n l, List.filter (·.masks ≠ []) (axis a n :: l) = l.filter (·.masks ≠ []) from fun _ _ _ => rfl, List.filter_nil,
        show ∀ a n b l, List.filter (·.masks ≠ []) (boundedOf a n b :: l) = boundedOf a n b :: l.filter (·.masks ≠ []) from fun _ _ _ _ => rfl]
    · simp only [Bound.sized, model, own, show ∀ a n b, (boundedOf a n b).size = n from fun _ _ _ => rfl, g]; simp [u.picks]
    have t := k.plain.2.1; generalize ofWeights W.weights = U at t ⊢
    have a q (m : q ∈ modelMasks) name := (masking_model f t (key := q.1) m).first name (by revert q; simp [modelMasks, u.picks, g, -Nat.div_pos_iff])
    have b q (m : q ∈ layerMasks) name := (masking_layer f t lt (key := q.1) m).first name (by revert q; decide)
    have x q m := (switching_start f t q m).1; have y q m z o := (switching_layer f t lt q m z o).1
    have z (lt : i + 1 < KL.Menu.layers) := (switching_layer f t lt _ (.head _) _ (.head _)).1
    simp only [modelMasks, layerMasks, List.forall_mem_cons, String.reduceAppend] at a b; simp only [a, b]; clear a b
    cases far : Depth.far <;> by_cases more : i + 1 < KL.Menu.layers <;>
      simp only [kinds, far, List.forall_mem_cons, toString, String.append_assoc, String.reduceAppend, List.cons_append, List.nil_append, if_true, more, true_imp_iff] at x y z <;>
      simp [served, usual, lean, far, more, lt, skips, lit, start, toString, String.append_assoc, x, y, z, KL.Menu.layerOnce, Nought, KL.Menu.word, KL.Menu.Family.switch, KL.Menu.Family.key,
        KL.Menu.Mask.raw, mask, KL.Menu.skips, all_ok, -mul_eq_zero, -Prod.forall, and_assoc, add_assoc i, and_left_comm (a := SuperSwitches i W.weights), -and_congr_right_iff]
  simp only [CommonSwitches, first_iff f k.plain.2.1, List.mem_range, imp_and, forall_and, skips, if_pos KL.Menu.layers_le.1, index_one]; tauto
end Readable.Menu.Said
