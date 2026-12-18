-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A second half with several experts a token (KL.Bf16.Mix.Experts.rules). -/
import Mixed.ExpertsRank
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Readable.Model Readable.Bfloat Bfloat Readable.Mixed Function
open KL.Bf16.Mix (Experts)
open Nemotron (tok each)
variable [M : Mixed] {i : ℕ} {z : Spec.Dy} [Setting] [Booked] [S : Short] [Manifold] {name : String} {n : Normed.V}
local notation "Z" => M.frame
local notation "E" => several
attribute [local irreducible] Spec.Dy.val Tensor.summed.V
theorem spells_fellows {D ixs g} (s : fellowDict ⊆ D) (h : Spells D ixs g) :
    Spells D (Experts.fellows E ++ ixs) (sharedNeurons :: g) := .run _ s rfl (by simp [Dict.axes]) h
theorem through {x : Both} {gain key a w D ixs} (h : n.Is i "norm2" "gain2" z x) (k : Equals x [(Frame.d Z, channels)] a ((weights i gain (each [Frame.d Z])).val x.W))
    (u : Equals x ((Frame.d Z, channels) :: D) w ((weights i key (ixs ++ each [Frame.d Z])).val x.W)) (V : Dict.Valid ((Frame.d Z, channels) :: D))
    (s : tokDict ⊆ D) : Equals x D (Tensor.summed.V (Normed.tensor.V { n with gain := a } * w) channels)
      ((times Z i (Experts.given Z batch i z gain) key ixs).val x.W) :=
  .sums [(_, channels)] ((((Normed.V.Is.tensor (n := { n with gain := a }) ⟨h.stream, h.factor, k⟩).mono (List.cons_subset_cons _ s)).mul u).congr fun _ _ _ => (Dy.val_mul ..).symm) V (by simp [Dict.axes])
set_option maxHeartbeats 400000 in
/-- **What the half adds to the stream.** -/
theorem Yields.experts (point : z.point = 133) (b : ∀ q ∈ manyGroups, Booked.float s!"{name}/{q.1}" ⟨.long, i, q.1⟩ q.2) :
    Yields (fun x => Pooled i x.W ∧ n.Is i "norm2" "gain2" z x) (Mixed.experts.V name n) (fun _ => True) (manyNames i) (Gathers i z)
      fun y x => Equals x streamDict y ((Experts.updateEx E Z batch i).val x.W) ∧
        AllHomed name [Experts.commons E batch i, Experts.squares E batch i] x := by
  have sL : Spells latentDict (tok batch [Experts.entry E]) (tokGroups ++ [latent]) := spells_on
  have sN : Spells pickedDict (tok batch [Experts.pick E, Experts.neuron E]) (tokGroups ++ [[pick], pickedNeurons]) :=
    spells_tok (by amid) (.one (by simp) (.one (.head _) .nil))
  have P : z.point + 0 + 133 + 148 + 133 ≤ 547 := by omega
  unfold Mixed.experts.V
  simp only [List.flatMapM_cons, List.flatMapM_nil, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine .mono (.site (Experts.rows E batch i) (D := latentDict) (Dict.valid _) sL fun row sr _ =>
    .site (Experts.totals E batch i) (D := latentDict) (Dict.valid _) sL fun total st _ =>
    .closeAfter <| .closeAfter <| .bind (.rank point b) (fun _ h => h.1.1) fun y _ =>
    .weigh "latent_gain" [(Frame.d Z, channels)] b (.one (.head _) .nil) fun g1 _ =>
    .weigh "latent_in" ((Frame.d Z, channels) :: latentDict) b (.one (.tail _ (.head _)) (.one (.head _) .nil)) fun w1 _ =>
    .bind (.nearest sr rfl (latentSum i z) P fun x h => ⟨h.1.1.1.1.2, through h.1.1.1.1.1.2 h.1.2 h.2 (Dict.valid _) (by amid)⟩) (fun _ => id) fun a _ =>
    .weigh "shared_gain" [(Frame.d Z, channels)] b (.one (.head _) .nil) fun g2 _ =>
    .weigh "shared_up" ((Frame.d Z, channels) :: fellowDict ++ tokDict) b (spells_fellows (by amid) (.one (.head _) .nil)) fun w2 _ =>
    .bind (.squared (Experts.commons E batch i) (D := fellowDict ++ tokDict) (Dict.valid _) (spells_tok (by amid) (spells_fellows (by amid) .nil)) (sharedSum i z) P
      fun x h => through h.1.1.1.1.1.1.1.1.2 h.1.2 h.2 (Dict.valid _) (by amid)) (fun _ => id) fun shared _ =>
    .weigh "picked_up" (heldBy :: (Experts.entry E, latent) :: pickedDict) b (.one (.head _) (.one (.tail _ (.head _)) (.one (.tail _ (.tail _ (.head _))) .nil))) fun w3 _ =>
    .bind (.squared (Experts.squares E batch i) (D := pickedDict) (Dict.valid _) sN (Experts.riseSum E batch i) (Nat.le_refl 266) fun x h => ?_) (fun _ => id) fun picked _ =>
    .weigh "picked_down" ((Experts.pick E, [pick]) :: heldBy :: (Experts.neuron E, pickedNeurons) :: latentDict) b
      (.one (.tail _ (.head _)) (.one (.tail _ (.tail _ (.head _))) (.one (.tail _ (.tail _ (.tail _ (.head _)))) .nil))) fun w4 _ =>
    .bind (.nearest st rfl (Experts.totalSum E batch i) (Nat.le_refl 308) fun x h => ?_) (fun _ => id) fun c _ =>
    .weigh "latent_out" ((Experts.entry E, latent) :: streamDict) b (.one (.tail _ (.head _)) (.one (.head _) .nil)) fun w5 _ =>
    .weigh "lift" [(Experts.inch, sharedNeurons.drop 3)] b (.one (.head _) .nil) fun lift e =>
    .title (n := ⟨.long, i, "lift/short"⟩) (k := 70) (D := [(Experts.inch, sharedNeurons.drop 3)]) (Dict.valid _) (.one (.head _) .nil) (covers_of (by simp))
      (Dict.valid [(Experts.inch, sharedNeurons.drop 3)]).proper (by simp [e]) _ (fun _ h => h.2) (fun x h e o => ?_) <|
    .weigh "shared_down" (fellowDict ++ streamDict) b
      (.one (.tail _ (.tail _ (.head _))) (spells_fellows (ixs := []) (by amid) .nil)) fun w6 _ =>
    .pure trivial fun x h => ?_) ?_ fun x _ => ?_
  · with_reducible casesm* _ ∧ _
    have := Titled.equals ‹Titled _ _ _ _ a› sL
    unfold Experts.riseSum; refine .over [heldBy, (Experts.entry E, latent)] ?_
    equals_at η e m
    valued
  · with_reducible casesm* _ ∧ _
    unfold Experts.totalSum; refine ⟨‹_›, .over [(Experts.pick E, [pick]), heldBy, (Experts.neuron E, pickedNeurons)] ?_⟩
    equals_at η e m
    valued
  · with_reducible casesm* _ ∧ _
    obtain ⟨-, -, l⟩ : Pooled i x.W := ‹_›; exact (l e o).2
  · with_reducible casesm* _ ∧ _
    have := Titled.equals ‹Titled _ _ _ _ c› sL
    have := Titled.equals (D := [(Experts.inch, sharedNeurons.drop 3)]) ‹Titled _ _ _ _ lift› (.one (.head _) .nil)
    unfold Experts.updateEx; refine ⟨(Equals.add (.along ?_) (.over fellowDict ?_)).congr (fun _ _ _ => (Dy.val_add ..).symm),
      List.forall_mem_cons.2 ⟨‹_›, List.forall_mem_singleton.2 ‹_›⟩⟩ <;> equals_at η e m <;> valued
  · exact .of_eq (by simp [manyNames, siteNames]; exact ⟨rfl, rfl⟩)
  · have := summed_iff (l := neuronSites i z) (x := x)
    have l : (exactly [Experts.lift i - weights i "lift" (each [Experts.inch])]).Hold x.W ↔ x.Nil (Experts.lift i - weights i "lift" (each [Experts.inch])) :=
      exactly_iff.trans List.forall_mem_singleton
    have f : Firms (manySites i z) x.W ↔ Firms (rankSites i z) x.W ∧ Firms (neuronSites i z) x.W := List.forall_mem_append
    simp only [neuronSites, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at this
    simp only [Gathers, Ranks, Experts.rules, List.take, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true, f, neuronSites, latentSum, sharedSum, Experts.lift, Bf16.long, each, List.map] at this l ⊢
    rw [l]
    exact ⟨fun ⟨a, d, ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, r⟩, a', b, c, d', e⟩ => let ⟨⟨u1, u2, u3, u4⟩, u⟩ := this.1 ⟨⟨a, a'⟩, b, c, d, d'⟩
        ⟨⟨r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, r7, e⟩, fun o => ⟨r o, u o⟩⟩,
      fun ⟨⟨r1, r2, r3, r4, r5, r6, u1, u2, u3, u4, r7, e⟩, u⟩ => let ⟨⟨a, a'⟩, b, c, d, d'⟩ := this.2 ⟨⟨u1, u2, u3, u4⟩, (u · |>.2)⟩
        ⟨a, d, ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, (u · |>.1)⟩, a', b, c, d', e⟩⟩
theorem Gathers.of {x : Both} (h : ∀ R ∈ Experts.rules E Z batch i z, R.Hold x.W) (m : ∀ R ∈ Experts.more E batch i, R.Hold x.W) : Gathers i z x := by
  refine ⟨h, fun _ => ?_⟩
  simp only [Experts.rules, Experts.more, Experts.hashed, List.map, List.flatMap_cons, List.cons_append, List.nil_append, List.forall_mem_cons] at h m
  obtain ⟨-, -, -, a, b, c, d, e, f, g, -⟩ := h; obtain ⟨a', b', c', d', g', e', e'', f', f'', -⟩ := m
  simp only [Firms, manySites, rankSites, neuronSites, List.cons_append, List.nil_append, List.forall_mem_cons]
  exact ⟨firmly_hashed (a'.of_all (.head _)) (by listed) le_rfl _ a, firmly_hashed (b'.of_all (.head _)) (by listed) le_rfl _ b,
    firmly_hashed (c'.of_all (.head _)) (by listed) le_rfl _ c, firmly_hashed (d'.of_all (.head _)) (by listed) le_rfl _ d,
    firmly e'' e' (by listed) ⟨le_rfl, (Nat.zero_add _).le⟩ _ e, firmly f'' f' (by listed) ⟨le_rfl, (Nat.zero_add _).le⟩ _ f,
    firmly_hashed (g'.of_all (.head _)) (by listed) le_rfl _ g, nofun⟩
end Readable.Direct.Dy
