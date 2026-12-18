-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Masks, weights and sums of a block of the family ints. -/
import Direct.MenuChoose
import Direct.MenuNeurons
import Direct.MenuIntsHeads
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
open Ints (held codeFine codeFinest)
open Nemotron (tok each)
open KL.Sized (awake gA hA queryMask headMask denseMask stores)
open KL.Menu (Depth channel)
open Llama (pA cA member)
attribute [local instance] IntsCut.cut
variable [Setting] [Booked] [Depth] [O : Orderly] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B]
abbrev intsZone (layer kind : String) : Zone := zoneAt layer (Up layer "ints" kind)
def wholeBy (stored : Nm → Bool) (i : ℕ) : Masks := { Sized.under (Sized.whole i) (awake i) with stored }
abbrev plainMasks (i : ℕ) : Masks := Sized.under [KL.Menu.wide] (Sized.switch i "plain")
abbrev expertMasks (i : ℕ) : Masks := Sized.under IntsCut.part (Sized.switch i "experts")
/-- For the sum over an expert's groups in the block's rule. -/
def groupMasks (i : ℕ) : Masks := ⟨[(IntsCut.groups, ⟨.weight, 0, "mask/routed0*"⟩)], Sized.switch i "experts", fun _ => false⟩
theorem usual_whole {σ} (h : ∀ i, ∀ k ∈ stores, σ ⟨.cell, i, k⟩ = true) (i) : Usual (wholeBy σ i) :=
  ⟨by cases i <;> simp [Masks.Lacks, wholeBy, Sized.under, Sized.whole, KL.Menu.wide, queryMask, headMask, denseMask], by cases i <;> rfl, h⟩
instance {i} : Usual (plainMasks i) := ⟨by simp [Masks.Lacks, Sized.under, KL.Menu.wide], rfl, fun _ _ m => decide_eq_true ⟨rfl, m⟩⟩
instance {i} : Usual (expertMasks i) := ⟨by simp [Masks.Lacks, Sized.under, KL.Menu.wide, IntsCut.part, IntsCut.groupMask], rfl, fun _ _ m => decide_eq_true ⟨rfl, m⟩⟩
abbrev bytesOn : Dict := [(Ints.two, [Menu.byte codeFine]), (KL.Menu.channel, Readable.bare channels)]
abbrev denseOn (layer : String) : Dict := [(Sized.dense, Readable.bare (intsDense layer)), (member, inGroup)]
abbrev routedOn (v : Var) : Dict := [(v, Readable.bare intsRouted), (member, inGroup)]
variable {B} {layer kind : String} {j : ℕ} {x : Both} {σ : Nm → Bool}
theorem Wording.intsOwner (h : IntsWording x) (e) : (awake 0).val x.W e = if Up "start" "ints" "family" then 1 else 0 := by
  simpa [awake, Sized.switch, KL.Menu.word, Ints.weight] using h.owner (family := "ints") (by simp) e
theorem fit_start (h : IntsWording x) : Fit' (wholeBy σ 0) (intsZone "start" "family") x (onChannels B) :=
  (Fit'.tokens (fun e _ => h.intsOwner e) (by simp [wholeBy, Sized.under, Sized.whole, KL.Menu.wide])).cons h.gate_wide.masked
variable [Y : LayerNo layer j]
theorem Wording.intsSwitch (h : IntsWording x) (m : kind ∈ ["block", "plain", "experts"]) (e) :
    (Sized.switch (j + 1) kind).val x.W e = if Up layer "ints" kind then 1 else 0 := by
  simpa [Sized.switch, KL.Menu.word, Ints.weight, String.append_assoc] using h.switch (layer := layer) (family := "ints") (kind := kind) e ⟨_, .tail _ (.head _), rfl, List.mem_append_left _ m⟩
theorem Wording.before (h : IntsWording x) (up : Up layer "ints" "block") (e) : (awake j).val x.W e = 1 := by
  have o := O.lead j Y.lt _ (.head _) (Y.name ▸ up)
  obtain _ | k := j; · rw [h.intsOwner, if_pos o.1]
  have : LayerNo s!"layer{k}" k := ⟨rfl, Nat.lt_of_succ_lt Y.lt⟩
  exact (h.intsSwitch (.head _) e).trans (if_pos (o.2 k k.lt_succ_self))
instance : Switch layer "ints" "block" := O.switches
instance : Switch layer "ints" "plain" := O.switches
instance : Switch layer "ints" "experts" := O.switches
theorem fit_intsWhole (h : IntsWording x) : Fit' (wholeBy σ (j + 1)) (intsZone layer "block") x (bytesOn ++ (denseOn layer ++ entriesOn B intsQueries)) :=
  ((((((((Fit'.tokens (fun e _ => h.intsSwitch (.head _) e) (by simp [wholeBy, Sized.under, Sized.whole, KL.Menu.wide, queryMask, headMask, denseMask])).plain cA coordinate).plain
    pA [pair]).cons h.gate_heads.masked).cons h.gate_query.masked).plain member inGroup).cons h.gate_dense.masked).cons h.gate_wide.masked).plain _ _
theorem fit_plain (h : IntsWording x) : Fit' (plainMasks (j + 1)) (intsZone layer "plain") x (onChannels B) :=
  (Fit'.usual fun e _ => h.intsSwitch (by simp) e).cons h.gate_wide.masked
theorem fit_intsExperts (h : IntsWording x) : Fit' (expertMasks (j + 1)) (intsZone layer "experts") x (bytesOn ++ (routedOn Sized.group ++ Seats.dict B)) :=
  ((((Fit'.usual fun e _ => h.intsSwitch (by simp) e).plain member inGroup).cons h.gate_routed.masked).cons h.gate_wide.masked).plain _ _
theorem fit_groups (h : IntsWording x) : Fit' (groupMasks (j + 1)) (intsZone layer "experts") x (routedOn IntsCut.groups) :=
  (Fit'.plain ⟨fun e _ => h.intsSwitch (by simp) e, fun _ m => absurd m List.not_mem_nil⟩ member inGroup).cons h.gate_routed.masked
def middleOf' (B : Batch) (i : ℕ) : Spec.Ex := awake (i - 1) * held (i - 1) "carry" (tok B []) * held (i - 1) "stream/x" (tok B [channel]) + Ints.wordOf i "words/weight" *
  ((held i "o/value" (tok B [gA, hA, pA, cA]) + 128) * Ints.weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA]
theorem Zoned.intsMiddle {c a w o u : Tensor.V} (h : IntsWording x) : let Z := intsZone layer "block"; let F := intsQueries ++ inOneHead
    Zoned Z x (Seats.dict B) c ((held j "carry" (tok B [])).val x.W) → Zoned Z x (onChannels B) a ((held j "stream/x" (tok B [channel])).val x.W) →
    Is x [] w ((Ints.wordOf (j + 1) "words/weight").val x.W) → Zoned Z x (entriesOn B intsQueries) o ((held (j + 1) "o/value" (tok B [gA, hA, pA, cA]) + 128).val x.W) →
    Zoned Z x (F ++ onChannels B) u ((Ints.weight (j + 1) "o" (each [channel, gA, hA, pA, cA])).val x.W) ∧ Dark Z x u F.axes →
    Zoned Z x (onChannels B) (c * a + w * Tensor.summed.V (o * u) intsAxles.queries) (((wholeBy σ (j + 1)).sums (middleOf' B (j + 1))).val x.W) := by
  intro Z F hc ha hw ho hu
  have ho := ho.mono (E := F ++ onChannels B) (List.append_subset.2 ⟨List.subset_append_left .., fun _ m => List.mem_append_right _ (.tail _ m)⟩)
  have := Zoned.sumsK (K := wholeBy σ (j + 1)) (A := intsAxles.queries) F (z := (held (j + 1) "o/value" (tok B [gA, hA, pA, cA]) + 128) * Ints.weight (j + 1) "o" (each [channel, gA, hA, pA, cA]))
    (ho.mul hu.1) (Dict.valid _) (.of_eq (by simp [F, Dict.axes, Axles.queries, Axles.keys, intsAxles, bare_append, bare_eq (Names.bare : Bare (pair :: coordinate))]; rfl)) (.right ho.fair hu.2) ((fit_intsWhole (B := B) h).mono (by simp [F]))
  refine (((hc.mono (List.subset_cons_self ..)).mul ha).add ((hw.mono (List.nil_subset _)).on.mul this)).congr fun _ e _ i => ?_
  change _ = (awake j).val x.W e * _ * _ + _
  rw [h.before i.1, one_mul]; rfl
omit M S O Y in
theorem Dict.Valid.proper_axes {D : Dict} (V : D.Valid) : Proper D.axes :=
  ⟨V.nodup, V.bare, fun a m => let ⟨q, k, u⟩ := List.mem_flatMap.1 m; pos_of_volume (V.size q k ▸ Nat.succ_pos _) a u⟩
def endOf (B : Batch) (i : ℕ) : Spec.Ex := Ints.wordOf i "words/keep" * held i "middle" (tok B [channel]) + .sum Sized.dense (Sized.down B i "" [] Sized.dense) +
  Sized.switch i "experts" * Sized.picked B i (IntsCut.overGroups (Sized.down B i "routed_" [Sized.expert] IntsCut.groups))
theorem Chosen.chooses {K : Masks} {p c D i} (h : Chosen B i (zoneAt layer p) c x) (w : IntsWording x) (s : Seats.dict B ⊆ D) (no : K.find Sized.expert = none) :
    Chooses K (zoneAt layer p) D Sized.expert (Readable.bare (owner :: intsExperts)) c (Sized.live * (Sized.choice B i).plane 50) x :=
  .gated no (w.gate_live (.inr rfl)) (h.1.mono (List.cons_subset_cons _ s))
theorem Eqs.ending {k c : Tensor.V} {V n n' a a' u u' : Atom.V} (h : IntsWording x) :
    let Z := intsZone layer "block"; let Z' := intsZone layer "experts"; let N := intsDense layer; let F := denseOn layer
    let F' : Dict := (Sized.expert, Readable.bare (owner :: intsExperts)) :: routedOn IntsCut.groups
    let name (key : String) := s!"{layer}/{"ints"}/{key}"; let groups (N : Axes) := Seats.groups B ++ [Readable.bare N, inGroup]
    Is x [] k ((Ints.wordOf (j + 1) "words/keep").val x.W) → NamedOn x (cellKey (j + 1) "middle") (byChannel B) ((kindView layer "ints" "block").tokens ++ channels) V →
    ShowsOn n N (fun η => wordOf (name "counts") (index (Readable.bare N) η)) →
    ShowsOn n' intsRouted (fun η => wordOf (name "routed_counts") (index (Readable.bare intsRouted) η)) →
    NamedOn x (cellKey (j + 1) "h") (groups N) ((kindView layer "ints" "block").tokens ++ (N ++ inGroup)) a →
    NamedOn x (cellKey (j + 1) "routed_h") (groups intsRouted) ((kindView layer "ints" "experts").tokens ++ (intsRouted ++ inGroup)) a' →
    Zoned Z x (F ++ onChannels B) u ((Ints.weight (j + 1) "down" (each [channel, Sized.dense, member])).val x.W) ∧ Dark Z x u F.axes →
    Zoned Z' x (F' ++ onChannels B) u' ((Ints.weight (j + 1) "routed_down" (each [Sized.expert, channel, IntsCut.groups, member])).val x.W) ∧ Dark Z' x u' F'.axes →
    Chosen B (j + 1) Z' c x →
    Eqs Z x (onChannels B) (k * V + Tensor.summed.V (n * a * u) (N ++ inGroup) + Tensor.summed.V (c * (n' * a') * u') (owner :: intsExperts ++ (intsRouted ++ inGroup)))
      (((wholeBy σ (j + 1)).sums (endOf B (j + 1))).val x.W) := by
  intro Z Z' N F F' name groups hk hV hn hn' ha ha' hu hu' hc
  have w := h.intsLayer (layer := layer)
  have seats {E : Dict} : Seats.dict B ⊆ E ++ onChannels B := fun _ m => List.mem_append_right _ (.tail _ m)
  have hV' := hV.on (Z := Z) (spells_with (D := onChannels B) [(channel, _)] rfl fun _ => id) (lights_tokens fun _ m => .inl (List.mem_append_left _ m))
  have one := (Zoned.told (D := F ++ onChannels B) (Z := Z) hn (w.arrays ([256], _) (by repeat constructor) "counts" (by simp)) (spells_each [(Sized.dense, Readable.bare N)] rfl (by simp [F, N]))
      ⟨rfl, fun _ _ => by simp [N]⟩ (Zone.lights fun _ m => .inl (List.mem_append_left _ m))).mul
    (ha.on (spells_with F rfl (List.append_subset.2 ⟨List.subset_append_left .., seats⟩)) (lights_tokens fun _ m => .inl (by
      rw [bare_append, bare_eq (Names.bare : Bare inGroup)] at m; simp [F, N, Dict.axes] at m ⊢; tauto)))
  have two := (Zoned.told (D := F' ++ onChannels B) (Z := Z') hn' (w.arrays ([64], _) (by repeat constructor) "routed_counts" (by simp))
      (spells_each [(IntsCut.groups, Readable.bare intsRouted)] rfl (by simp [F'])) ⟨rfl, fun _ _ => by simp⟩ (Zone.lights fun _ m => .inl (List.mem_append_right _ (List.mem_append_left _ m)))).mul
    (ha'.on (spells_with (routedOn IntsCut.groups) rfl (List.append_subset.2 ⟨fun _ m => .tail _ (List.mem_append_left _ m), seats⟩)) (lights_tokens fun _ m => .inl (by
      rw [bare_append, bare_eq (Names.bare : Bare inGroup)] at m; simp [F', Dict.axes] at m ⊢; tauto)))
  let y (half : String) (g : Var) := Ints.weight (j + 1) ("words/" ++ (half ++ "counts")) (each [g]) * held (j + 1) (half ++ "h") (tok B [g, member])
  have dense := Zoned.sumsK (K := wholeBy σ (j + 1)) (A := N ++ inGroup) F (z := y "" Sized.dense * Ints.weight (j + 1) "down" (each [channel, Sized.dense, member]))
    (one.mul hu.1) (Dict.valid _) (.of_eq (by simp [F, N, Dict.axes, bare_append, bare_eq (Names.bare : Bare inGroup)])) (.right one.fair hu.2)
    ((fit_intsWhole (B := B) h).mono (by simp [F]))
  have p : (Readable.bare (owner :: intsExperts ++ (intsRouted ++ inGroup))).Perm F'.axes :=
    .of_eq (by rw [bare_append, bare_append, bare_eq (Names.bare : Bare inGroup)]; simp [F', Dict.axes])
  have U : Dict.Valid (F' ++ onChannels B) := Dict.valid _
  have routed := Zoned.picked (z := y "routed_" IntsCut.groups) (hc.chooses (K := groupMasks (j + 1)) h (List.subset_cons_self ..) rfl) two hu' U p (fit_groups h)
    (by free_simp [Sized.live, Sized.choice, Dict.vars, List.map, Free.token]; simp [Batch.card, Batch.slot, Batch.span, Spec.pos, Sized.expert, IntsCut.groups, member])
  have off : Off x (Tensor.summed.V (c * (n' * a') * u') (owner :: intsExperts ++ (intsRouted ++ inGroup))) fun _ => ¬Z'.up :=
    .summed' (.left (.left (hc.2.mono fun _ _ n i => n i.1) two.fair) hu'.1.fair) ((U.sub (List.sublist_append_left ..)).proper_axes.of_sub (p.nodup_iff.2 (U.sub (List.sublist_append_left ..)).nodup) p.subset)
  refine ((((hk.mono (List.nil_subset _)).on.mul hV').add dense).1.add (.switched (routed.1.inside (zoneAt_inside And.right)) off
    fun e _ => h.intsSwitch (by simp) e) ⟨?_, ?_⟩).congr fun _ e _ _ => ?_
  · exact List.ne_nil_of_mem (mem_add.2 (.inl (mem_mul.2 (.inr (show card ∈ V.axes by rw [hV.bounded.1.1]; exact .head _)))))
  · have n : (F'.axes ++ (onChannels B).axes).Nodup := by simpa only [Dict.axes, List.flatMap_append] using U.nodup
    rw [summed_bare]
    refine List.ne_nil_of_mem ((mem_summed fun v m => (U.sub (List.sublist_append_left ..)).bare v (p.subset m)).2
      ⟨mem_mul.2 (.inl (mem_mul.2 (.inr (mem_mul.2 (.inr (show card ∈ a'.axes by rw [ha'.bounded.1.1]; exact .head _)))))), fun m => ?_⟩)
    exact (List.nodup_append.1 n).2.2 _ (p.subset m) _ (List.mem_append_right _ (tok_axes.symm.subset (.head _))) rfl
  have mask (a) : (groupMasks (j + 1)).masked IntsCut.groups a = Ints.weight 0 "mask/routed0*" (each [IntsCut.groups]) * a := rfl
  have none (v a) (m : v ∈ [Sized.expert, member]) : (groupMasks (j + 1)).masked v a = a := by simp at m; rcases m with rfl | rfl <;> rfl
  have none' (v a) (m : v ∈ [Sized.expert, member, IntsCut.groups]) : (wholeBy σ (j + 1)).masked v a = a := by simp at m; rcases m with rfl | rfl | rfl <;> rfl
  simp only [endOf, Sized.down, Sized.picked, IntsCut.overGroups, y, String.reduceAppend, Ex.val_add, Ex.val_mul, Masks.sums_add, Masks.sums_mul, Masks.sums_sum, Dict.vars, F,
    List.map, Ex.sums_cons, Ex.sums_nil, mask, none, none', List.mem_cons, true_or, or_true, Ex.val_sum, mul_assoc]
  rfl
end Readable.Direct
