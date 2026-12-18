-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Fixing
import Proofs.Core.Indexer
import Proofs.Core.Many
import Proofs.Core.Stable
import Proofs.Core.Told
import Proofs.Pair.Fooled

open scoped Proofs.Conditions

/-! Binding and soundness for public parameters that are picked after queries. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Core
open Statements Proofs.Picked Proofs.Iop Proofs.Steps
open KL.Final.Once (tie)
open KL.Picked (broughtError)
open FlashProve.Compiler (endRule)

section
variable {files V} (c : Chosen files V) (y : DomainSeparators)

theorem commit_at (w : V.iop.Weights) (r) : let x := c.picked y 0; ∃ (w' : (loose x).Weights) (r' : _), w'.1 = arrayOf w.1 ∧ ∀ h, ((V.iopWith y).commit w r).evaluate h =
    (((weightsPart x).commit x.files.kernel.index.pieces w' r').underRule endRule).evaluate h := by
  intro x
  let S := x.files.kernel
  let w' : (loose x).Weights := ⟨arrayOf w.1, (V.arraysEquiv w).2.1, trivial⟩
  have yes : (loose x).accepts := (KL.Guarded.sides (KL.Final.Proof.renamed x).1.1.passes).1
  let format := reformed (V.parameters 0).weights y.label y.proofLabel (y.commitIndexLabels.map (·.1))
  have e : format = Before.formatOf (loose x) 0 V.IsWeights (fun _ => (loose x).onceData) (x.files.onceFrame false) := (weights_in _ 0 x rfl).trans (by unfolds)
  have same : (V.iopWith y).commit w r = commitOf format false S.index.pieces w r :=
    Eq.trans (b := commitOf format false (V.parameters 0).randomString w r) (by unfolds) (congrArg (commitOf format false · w r) (V.randomString_eq 0))
  refine ⟨w', (fun string => tailsOf (r.1 string), r.2), rfl, fun h => (congrArg (·.evaluate h) same).trans ?_⟩
  refine (commitOf_eq (system_shaped e) (system_encodes yes rfl e _ _ (w := w) (w' := w') (padding := r.1)
    (τ := tailsOf (r.1 (stringAt S.index.pieces h))) rfl (fun _ _ _ _ => rfl) r.2)).trans ?_
  exact (ruled_later (loose x).scheme _ _ _ (fun string => tailsOf (r.1 string)) _ h).symm

theorem commitSafeguard_at (g : V.iop.Safeguard) (r) : let x := c.picked y 0; ∃ (g' : x.files.Safeguard) (r' : _), g'.1 = arrayOf g.1 ∧ ∀ h, ((V.iopWith y).commitSafeguard g r).evaluate h =
    (((safeguardPart x).commit x.files.kernel.index.pieces g' r').underRule endRule).evaluate h := by
  intro x
  let S := x.files.kernel
  let g' := safeguardIn x (V.safeguardEquiv g)
  have yes := (KL.Final.Proof.renamed x).1.1.passes
  let format := reformed (V.parameters 0).safeguard y.label' y.proofLabel' (y.commitIndexLabels.map (·.2))
  have e : format = _ := safeguard_in _ 0 x rfl
  have same : (V.iopWith y).commitSafeguard g r = commitOf format true S.index.pieces g r :=
    Eq.trans (b := commitOf format true (V.parameters 0).randomString g r) (by unfolds) (congrArg (commitOf format true · g r) (V.randomString_eq 0))
  let tape (string : List Bytes) : S.indexScheme.Randomness := (tailsOf (r.1 string), fun s => spareOf S.guard.tail (r.1 s))
  refine ⟨g', (tape, r.2), rfl, fun h => (congrArg (·.evaluate h) same).trans ?_⟩
  refine (commitOf_eq (safeguard_shaped yes e) (safeguard_encodes yes rfl e _ _ (g := g) (g' := g') (padding := r.1)
    (τ := tailsOf (r.1 (stringAt S.index.pieces h))) (rest := fun s => spareOf S.guard.tail (r.1 s)) rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) r.2)).trans ?_
  exact (ruled_later S.indexScheme _ _ _ tape _ h).symm

theorem keys_at {h a b} (u : Check.at h ((V.iopWith y).weights.checkKey a) = some ()) (v : Check.at h ((V.iopWith y).safeguard.checkKey b) = some ()) : let s := (c.picked y 0).files
    FlashProve.Compiler.Check.at h (KL.Paths.takeBoth (s.kernel.takeOnce s.onceFrame) (sealsOf a b)) = some () ∧
      (V.iopWith y).weights.Keyed false s.protocols.model s.protocols.modelLink a (s.outer.keys (sealsOf a b)).1 ∧
      (V.iopWith y).safeguard.Keyed true s.safeguardPart s.protocols.safeguardLink b (s.outer.keys (sealsOf a b)).2 := by
  have k := sides_in V 0 (c.picked y 0) rfl
  have w : _ = (V.iopWith y).weights := reformed_encoding (V.parameters 0).weights y.label y.proofLabel (y.commitIndexLabels.map (·.1))
  have s : _ = (V.iopWith y).safeguard := reformed_encoding (V.parameters 0).safeguard y.label' y.proofLabel' (y.commitIndexLabels.map (·.2))
  rw [← w] at u ⊢; rw [← s] at v ⊢
  obtain ⟨a1, -, a2, -⟩ := k.1.of_passes u
  obtain ⟨b1, -, b2, -⟩ := k.2.of_passes v
  have p := k.1.keyed a2; have q := k.2.keyed b2
  rw [a1] at p; rw [b1] at q
  exact ⟨(FlashProve.Compiler.Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, a2, b2⟩), p, q⟩
end

variable (pp : SeparatedParameters flashProveChecker flashProveTranslator)

/-- All labels pass. -/
def Labelled (h : Hash) : Prop := ∀ i < pp.shapes.variants, (checkSeparators pp.description pp.separators i).evaluate h = true

/-- Commit strings alone. -/
theorem sends_alone (a b : IndexKey) (C C' : Commitment) (u v : Option (Bytes × Bytes)) : ∃ x : Option KL.Picked.Message, ∀ h Q, Labelled pp h →
    (pp.iop.weights.keyPasses a).evaluate h = true → (pp.iop.safeguard.keyPasses b).evaluate h = true →
    (∀ f ∈ u, (pp.iop.weights.verify false false pp.iop.drawString a (C, f.1) f.2).evaluate h = true) →
    (∀ f ∈ v, (pp.iop.safeguard.verify true false pp.iop.drawString b (C', f.1) f.2).evaluate h = true) →
    ¬ ((u.isSome → ∃ w, pp.translated.weights w ∈ modelExtractor C Q ∧ pp.onTensors.IsModel (pp.translated.weights w)) ∧
      (v.isSome → ∃ g, pp.translated.safeguard g ∈ safeguardExtractor C' Q ∧ pp.onTensors.AreConstraints (pp.translated.safeguard g))) →
    ∃ y ∈ x, WinsTold h [C, C'] Q y := by
  obtain ⟨V, c, fits⟩ := reads pp
  unfold SeparatedParameters.iop
  rw [show pp.translated = _ from c.interpret _]
  refine ⟨if apart : _ then some ⟨⟨_, c.formed pp.separators 0 apart⟩, (C, C'), .inl (sealsOf a b, u.map fun f : Bytes × Bytes => f.1 ++ f.2, v.map fun f : Bytes × Bytes => f.1 ++ f.2)⟩ else none,
    fun h Q labelled ta tb yes yes' no => ?_⟩
  obtain ⟨apart, tied⟩ := c.passes (i := 0) (labelled 0 (fits.variants ▸ Nat.succ_pos _))
  obtain ⟨taken, p, q⟩ := keys_at c pp.separators (takes_iff.1 ta) (takes_iff.1 tb)
  have string : (interp pp.description V pp.separators).iop.randomString = (c.picked pp.separators 0).files.tagged.randomString := V.randomString_eq 0
  refine ⟨_, dif_pos apart, ⟨⟨.head _, .tail _ (.head _)⟩, tied⟩, ⟨taken, ?_, ?_⟩, fun k => no ⟨fun s => ?_, fun s => ?_⟩⟩
  · obtain _ | f := u; · rfl
    have := perhaps_of p (yes f rfl); rw [string] at this; exact this
  · obtain _ | f := v; · rfl
    have := perhaps_of q (yes' f rfl); rw [string] at this; exact this
  · obtain ⟨_, m⟩ := Option.isSome_iff_exists.1 (k.1 (Option.isSome_map.trans s))
    obtain ⟨w, -, found⟩ := model_of fits rfl m
    exact ⟨_, found, fits.model w⟩
  · obtain ⟨_, m⟩ := Option.isSome_iff_exists.1 (k.2 (Option.isSome_map.trans s))
    obtain ⟨g, -, found⟩ := safeguard_of fits rfl m
    exact ⟨_, found, fits.constraints g⟩

/-- All strings of a request. -/
theorem sends_all (C C' : Commitment) (r : ProofRequest) (opening : Bytes) : ∀ π : pp.iop.Proof, ∃ x : Option KL.Picked.Message, ∀ h Q, Labelled pp h →
    (decides (pp.iop.checkAll C C' r π opening)).evaluate h = true →
    (¬ ∃ W ∈ modelExtractor C Q, ∃ G ∈ safeguardExtractor C' Q, SpecOnTensors.Holds pp.onTensors W G r) → ∃ y ∈ x, WinsTold h [C, C'] Q y := by
  obtain ⟨V, c, fits⟩ := reads pp
  rw [show pp.iop = V.iopWith pp.separators from congrArg (·.iop) (c.interpret _)]
  rintro ⟨p, key, f⟩
  refine ⟨if apart : _ then some ⟨⟨_, c.formed pp.separators p.1 apart⟩, (C, C'), .inr (r.score :: r.prompt, r.output,
    (V.iopWith pp.separators).outerProof (placesIn _ (V.placeEquiv p.1 p.2)) (p, key, f), [opening])⟩ else none, fun h Q labelled yes no => ?_⟩
  obtain ⟨apart, tied⟩ := c.passes (i := p.1) (labelled _ (p.1.2.trans_eq fits.variants.symm))
  obtain ⟨allowed, same, took, read⟩ := checkAll_reads.1 yes
  obtain rfl : f.safeguardCommitment = C' := same
  obtain ⟨found, a, b⟩ := (c.outers pp.separators p).all_of h [opening] took
  exact ⟨_, dif_pos apart, ⟨⟨.head _, .tail _ (.head _)⟩, tied⟩, rfl, found, a, fun ⟨w, u, g, v, valid, right⟩ =>
    no ((holds_of fits rfl u v ((fits.lists p r).1 allowed) valid (right _ (Proofs.Compiler.number_eq ▸ b _ _ read))).imp fun _ => .imp_right fun ⟨_, k⟩ => ⟨_, k⟩)⟩

theorem Labelled.first {h} (k : Labelled pp h) : (checkSeparators pp.description pp.separators 0).evaluate h = true :=
  let ⟨_, _, fits⟩ := reads pp; k 0 (fits.variants ▸ Nat.succ_pos _)

theorem opened {Secret} {S : Encoding Secret} {g draw} {t : Secret → Tensors} {k cm W w r h} (yes : (((S.scheme g draw).onTensors t).opens k cm W (w, r)).evaluate h = true) :
    t w = W ∧ (DeterministicAlgorithm.underOverride workFallback do S.commit g (← draw) w r).evaluate h = cm.1 := by
  simp only [CommitmentScheme.onTensors, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq,
    Encoding.scheme, decides_iff, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard] at yes
  exact ⟨yes.1, by simpa using yes.2⟩

theorem sends_model : ∀ w r, ∃ z : Σ x : KL.Final.Picked, (loose x).Weights × (weightsPart x).Randomness, (∀ h, (checkSeparators pp.description pp.separators 0).evaluate h = true → (tie z.1).evaluate h = true ∧
    (((weightsPart z.1).commit z.1.files.kernel.index.pieces z.2.1 z.2.2).underRule endRule).evaluate h = (pp.translated.iop.commit w r).evaluate h) ∧
    ∀ C Q, looseWeights z.1 C Q = some z.2.1 → modelExtractor C Q = some (pp.translated.weights w) := by
  obtain ⟨V, c, fits⟩ := reads pp
  rw [show pp.translated = _ from c.interpret _]
  intro w r
  obtain ⟨w', r', same, e⟩ := commit_at c pp.separators w r
  exact ⟨⟨_, w', r'⟩, fun h labelled => ⟨(c.passes (i := 0) labelled).2, (e h).symm⟩,
    fun C Q m => mem_model.2 ⟨V, _, w, ⟨0, rfl⟩, Option.map_eq_some_iff.2 ⟨_, m, same⟩, rfl⟩⟩

theorem sends_safeguard : ∀ g r, ∃ z : Σ x : KL.Final.Picked, x.files.Safeguard × (safeguardPart x).Randomness, (∀ h, (checkSeparators pp.description pp.separators 0).evaluate h = true → (tie z.1).evaluate h = true ∧
    (((safeguardPart z.1).commit z.1.files.kernel.index.pieces z.2.1 z.2.2).underRule endRule).evaluate h = (pp.translated.iop.commitSafeguard g r).evaluate h) ∧
    ∀ C Q, z.1.safeguard C Q = some z.2.1 → safeguardExtractor C Q = some (pp.translated.safeguard g) := by
  obtain ⟨V, c, fits⟩ := reads pp
  rw [show pp.translated = _ from c.interpret _]
  intro g r
  obtain ⟨g', r', same, e⟩ := commitSafeguard_at c pp.separators g r
  exact ⟨⟨_, g', r'⟩, fun h labelled => ⟨(c.passes (i := 0) labelled).2, (e h).symm⟩,
    fun C Q m => mem_safeguard.2 ⟨V, _, g, ⟨0, rfl⟩, ⟨_, m, same⟩, rfl⟩⟩

omit pp
theorem within (n) : broughtError 0 (n + 4484) (n + 2 ^ 55) ≤ adaptiveSoundnessError n := by
  have : n + 2 ^ 55 + 2 ^ 49 ≤ n + 2 ^ 56 := by omega
  rw [broughtError, adaptiveSoundnessError, KL.setupError]
  revert this; generalize n + 2 ^ 55 + 2 ^ 49 = a, n + 2 ^ 56 = b; intro _
  have k : (4484 : ℝ≥0∞) / 2 ^ 128 + 1 / 2 ^ 119 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125 ≤ 1 / 2 ^ 115 :=
    le_of_eq_of_le (by simp [KL.up]) ((KL.up_mono (show (4484 / 2 ^ 128 + 1 / 2 ^ 119 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125 : ℚ≥0) ≤ 1 / 2 ^ 115 by
      rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [KL.up]))
  have l : FlashProve.Compiler.collisionErrorAt (53 + 0) a ≤ 32 * (b + 1) * (b + 2) / 2 ^ 256 := by
    rw [FlashProve.Compiler.collisionErrorAt, pow_succ' _ 256, show ((max 5 (53 + 0) + 11 : ℕ) : ℝ≥0∞) = 2 * 32 by norm_num, mul_assoc 2, ENNReal.mul_div_mul_left _ _ (by simp) (by simp), mul_assoc]
    push_cast; gcongr
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add le_rfl k) l)
  rw [Nat.cast_add, ENNReal.add_div]; push_cast; ring

theorem both {h} {a b : DeterministicAlgorithm Bool} (yes : (a >>= fun x => b >>= fun y => pure (x && y)).evaluate h = true) : a.evaluate h = true ∧ b.evaluate h = true := by
  simpa only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true] using yes

theorem bindsDigests : BindsDigests flashProveTranslator modelExtractor safeguardExtractor adaptiveSoundnessError := by
  have asks pp : KL.Picked.Asks (SeparatedParameters.checkedKeys pp).toSrc.asExperimentStep 4484 (2 ^ 55) := checked_eq pp ▸ index_asks pp
  refine ⟨Pair.fooled broughtTold asks within (fun C => [C, C]) (fun _ => by simp) fun pp keys C x => ?_, Pair.fooled broughtTold asks within (fun C => [C, C]) (fun _ => by simp) fun pp keys C x => ?_⟩
  · refine (sends_alone pp x.1 keys.1.2 C C (some ((pp.iop.weights.split C x.2).1.2, (pp.iop.weights.split C x.2).2)) none).imp fun x k h Q made yes no => ?_
    obtain ⟨l, -, b, -⟩ := index_gives (checked_eq pp ▸ made)
    exact k h Q (labels_pass l) (both yes).1 b (fun _ e => Option.some.inj e ▸ (both yes).2) (fun _ e => nomatch e) fun s => no ((s.1 rfl).imp fun _ => And.left)
  · refine (sends_alone pp keys.1.1 x.1 C C none (some ((pp.iop.safeguard.split C x.2).1.2, (pp.iop.safeguard.split C x.2).2))).imp fun x k h Q made yes no => ?_
    obtain ⟨l, a, -, -⟩ := index_gives (checked_eq pp ▸ made)
    exact k h Q (labels_pass l) a (both yes).1 (fun _ e => nomatch e) (fun _ e => Option.some.inj e ▸ (both yes).2) fun s => no ((s.2 rfl).imp fun _ => And.left)

theorem bindsOpenings_of {E : TensorExtractor} {Secret : SeparatedParameters flashProveChecker flashProveTranslator → Type} {S : ∀ pp, Encoding (Secret pp)} {g} {t : ∀ pp, Secret pp → Tensors}
    {Files : Type} {Secret' Randomness' : Files → Type} {tie} {commit' : ∀ F, Secret' F → Randomness' F → _} {extractor' ε} (source : KL.Final.BindsAtTied tie commit' extractor' ε)
    (sends : ∀ pp w r, ∃ z : Σ F, Secret' F × Randomness' F, (∀ h, (checkSeparators pp.description pp.separators 0).evaluate h = true → (tie z.1).evaluate h = true ∧
      (commit' z.1 z.2.1 z.2.2).evaluate h = (DeterministicAlgorithm.underOverride workFallback do (S pp).commit g (← pp.iop.drawString) w r).evaluate h) ∧
      ∀ C Q, extractor' z.1 C Q = some z.2.1 → E C Q = some (t pp w)) :
    BindsOpenings flashProveTranslator E S g t ε := by
  intro n n' committer
  have all := binds_of (Files := Σ pp, Secret pp) (Secret := fun _ => Unit) (test := fun F => checkSeparators F.1.description F.1.separators 0)
    (commit := fun F _ r => DeterministicAlgorithm.underOverride workFallback do (S F.1).commit g (← F.1.iop.drawString) F.2 r)
    (extractor := fun F C Q => if E C Q = some (t F.1 F.2) then some () else none) source fun F _ r _ =>
      let ⟨z, a, b⟩ := sends F.1 F.2 r; ⟨z.1, z.2.1, z.2.2, fun h yes => ⟨(a h yes).1, (a h yes).2.symm⟩, fun C Q m => if_pos (b C Q m)⟩
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (all n n' _ committer.1 (fun o => (fun x => ⟨⟨x.1, x.2.1⟩, (), x.2.2⟩) <$> o.1) committer.2 fun o => (Games.queryBound_map ..).2 o.2)
  simp only [RandomizedAlgorithm.run_bind]
  refine bind_le _ fun ⟨⟨C, o⟩, Q⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_map, PMF.bind_map]
  refine bind_le _ fun ⟨pp, w, r⟩ => ?_
  simp only [Function.comp, withWorkFallback, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  rename_i won
  exact (if_pos ⟨won.1, won.2.1, fun k => won.2.2 (Option.ite_none_right_eq_some.1 k).1⟩).ge

theorem modelOpens : BindsOpenings flashProveTranslator modelExtractor (·.iop.weights) false (·.translated.weights) bindingErrorForAnyProtocol :=
  bindingError_eq ▸ bindsOpenings_of later_bind.1 sends_model

theorem safeguardOpens : BindsOpenings flashProveTranslator safeguardExtractor (·.iop.safeguard) true (·.translated.safeguard) bindingErrorForAnyProtocol :=
  bindingError_eq ▸ bindsOpenings_of later_bind.2 sends_safeguard

theorem flashProveBindsAndIsSound : BindsAndIsSound flashProveTranslator modelExtractor safeguardExtractor :=
  ⟨bindsDigests, modelOpens, safeguardOpens, soundForAnyProofs, stable⟩

end Proofs.Core
