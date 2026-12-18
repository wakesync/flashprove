-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Attacks.Theorems
import Proofs.Extra.SharpGames
import Proofs.Extra.SharpHides
import Proofs.Iop.Extras
import Proofs.Iop.GivenStrings
import Proofs.Iop.Requests
import Proofs.Pair.Core
import Proofs.Pair.Given

/-! Binding and soundness at fixed parameters. -/

noncomputable section
open scoped ENNReal Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Extra.Sharp
open Statements Proofs.Games Proofs.Steps Proofs.Core Proofs.Front Proofs.Iop
open FlashProve.Compiler (preimage collisionError)

/-- Under the stored labels the protocol is the description's own. -/
theorem stored_own [KL.Final.Intake] (pp : SeparatedParameters flashProveChecker flashProveTranslator) : ∃ V, Chosen pp.description V ∧ Says pp.onTensors pp.shapes V ∧
    ∃ a b c d, pp.published.translated = ⟨V.iop, a, b, c, weightsOf V, safeguardOf V, d⟩ := by
  obtain ⟨V, c, fits⟩ := reads pp
  refine ⟨V, c, fits, ?_⟩
  obtain ⟨⟨spec, par, ⟨version, last, raw, data'⟩, passes⟩, labels⟩ := pp
  obtain rfl : V.last = last := c.is.1
  unfold SeparatedParameters.published SeparatedParameters.translated
  dsimp only
  rw [Honest.stored_eq (Is.read c.is), c.interpret]
  have same : (⟨V.iopWith (Honest.ownLabels V), weightsOf V, safeguardOf V⟩ : Σ P : HolographicProtocol, (P.Weights → Tensors) × (P.Safeguard → Tensors)) = ⟨V.iop, weightsOf V, safeguardOf V⟩ :=
    Sigma.ext (Honest.own_iop V) HEq.rfl
  have k (I : KeyedIOP ProverDescription) (e : (⟨I.iop, I.weights, I.safeguard⟩ : Σ P : HolographicProtocol, (P.Weights → Tensors) × (P.Safeguard → Tensors)) = ⟨V.iop, weightsOf V, safeguardOf V⟩) :
      ∃ a b c d, I = ⟨V.iop, a, b, c, weightsOf V, safeguardOf V, d⟩ := by
    obtain ⟨P, a, b, c, w, g, d⟩ := I; cases e; exact ⟨a, b, c, d, rfl⟩
  exact k _ same

theorem holds_spec {s par V} (k : Says s par V) (p w g r) (y : V.iop.Holds p w g r) :
    SpecOnTensors.Holds s (weightsOf V w) (safeguardOf V g) r ∧ ∃ i < par.variants, s.WellFormed r (par.longest i) :=
  ⟨⟨k.model w, k.constraints g, ((k.valid p w g r).2 y).1⟩, (k.formed r).1 ((k.valid p w g r).2 y).2⟩

open Honest in
theorem complete_fixed [KL.Final.Intake] (pp : SeparatedParameters flashProveChecker flashProveTranslator) (test) :
    ∀ data secrets, ∀ x ∈ pp.translated.provers data secrets, (pp.translated.providerFor pp.onTensors test x.1 x.2 secrets).Complete := by
  obtain ⟨V, chosen, tells⟩ := reads pp
  rw [show pp.translated = _ from chosen.interpret pp.separators]
  rintro data secrets _ ⟨s, -, rfl⟩
  exact complete_of_older (older_complete s _ · · · 1) fun p w g r => (tells.valid p w g r).1

theorem blind (V : ParsedVerifierDescription) {Q Q'} (e : preimage Q = preimage Q') (C) : V.extractor C Q = V.extractor C Q' ∧ V.safeguardExtractor C Q = V.safeguardExtractor C Q' := by
  rw [(extractors_eq V).1, (extractors_eq V).2]
  simp only [extractor, found, e, and_self]

def wide (n : ℕ) : ℝ≥0∞ := n / 2 ^ 128 + 47 / 2 ^ 125 + (24 * (((n + 2 ^ 55 : ℕ) : ℝ≥0∞) + 1) * ((n + 2 ^ 55 : ℕ) + 2) / 2 ^ 256 + 1 / 2 ^ 250) + setupError

theorem wide_eq (n) : wide n = finalSoundnessError n + collisionError (n + 2 ^ 55) := by
  simp only [wide, finalSoundnessError, setupError, collisionError, div_eq_mul_inv]; ring
theorem final_le (n) : finalSoundnessError n + collisionError (n + 2 ^ 54) ≤ wide n := wide_eq n ▸ add_le_add le_rfl (collision_mono (by omega))
theorem binding_le (n) : fixedBindingError (2 ^ 54 + n) + collisionError (n + 2 ^ 54) ≤ wide n := by
  refine le_trans (add_le_add ?_ le_rfl) (final_le n)
  have : 2 ^ 54 + n + 2 ^ 49 ≤ n + 2 ^ 55 := by omega
  simp only [fixedBindingError, finalSoundnessError]
  revert this; generalize 2 ^ 54 + n + 2 ^ 49 = a, n + 2 ^ 55 = b; intro _
  refine le_add_right (add_le_add (le_add_left ?_) le_rfl)
  gcongr; norm_num

theorem counted_of [KL.Final.Intake] {files V} (c : Chosen files V) (i : Fin (V.last + 1)) {e} (m : e ∈ countErrors files i) : ∃ round total credited links,
    KL.Klv.counts (V.contents i).schedules = some ((round, total), credited, links) ∧ e = ⟨credited + 65 / 2 ^ 132, max round (1 / 2 ^ 128), total + links + 65 / 2 ^ 132⟩ := by
  obtain ⟨version, last, raw, data'⟩ := files
  obtain rfl : V.last = last := c.is.1
  rw [countErrors, parsed_eq c.is, Option.bind_some] at m
  simp only [Fin.ofNat_val_eq_self] at m
  obtain ⟨⟨⟨a, b⟩, u, v⟩, k, rfl⟩ := Option.map_eq_some_iff.1 m
  exact ⟨a, b, u, v, k, rfl⟩

theorem up_eq (q : ℚ≥0) : ENNReal.ofReal q = KL.up q := ENNReal.ofReal_coe_nnreal (p := q)

attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Klv.counts in
theorem sound_counted (V : ParsedVerifierDescription) {τ : ℚ≥0} (k : ∀ i, ∃ x all, KL.Klv.counts (V.contents i).schedules = some (x, all) ∧ all.1 ≤ τ) :
    SoundOnRequests V.iop V.extractor V.safeguardExtractor fun q n => KL.Final.Keyed.Proof.errorAt τ q n + KL.setupError + 1 / 2 ^ 250 :=
  V.soundOnRequests_of V.full_outputsAgree V.full_verdictsAgree (KL.Final.OnRequests.Proof.withinRooms anyPrompts_length _ V.roomsFormedOnce fun j =>
    let ⟨⟨_, _⟩, _, e, le⟩ := k j
    KL.Final.Rooms.Proof.bounded_mono ((KL.Klv.counts_ok e).2.1 (KL.Final.Proof.checked (V.rooms.accepted j)).1.count.1) le)

/-- The tensors under a commitment, whatever the conditions on them. -/
def tensorsUnder (V : ParsedVerifierDescription) (g : Bool) : TensorExtractor := fun C Q => (extractor (V.format g).loose C Q).map fun M =>
  (bif g then safeguardTensorsOf else tensorsOf) ((V.contents 0).layout.laid.headD []) (arrayOf M.1)

theorem under_of {V : ParsedVerifierDescription} {g C Q w} (m : w ∈ extractor (V.format g) C Q) : (bif g then safeguardTensorsOf else tensorsOf) ((V.contents 0).layout.laid.headD []) (arrayOf w.1) ∈ tensorsUnder V g C Q :=
  Option.mem_map_of_mem _ (mem_secretIn.1 ((secretIn_loose ..).trans m))

def fixedAt [KL.Final.Intake] (pp : SeparatedParameters flashProveChecker flashProveTranslator) : PreprocessingArgument tensorRelation := pp.published.translated.oldCompiled pp.onTensors (pure true)

open MeasureTheory in
attribute [local irreducible] HolographicProtocol.makeKeys decides Encoding.verify Encoding.keyPasses Encoding.passes RarelyFooledAfter PreprocessingArgument.RarelyFooled CheatingProvider.chance SpecOnTensors.IsModel SpecOnTensors.AreConstraints SpecOnTensors.IsValid SpecOnTensors.WellFormed tensorReaders in
set_option maxHeartbeats 2000000 in
theorem oldFixed [KL.Final.Intake] :
    let c (j : ℝ≥0∞) (m : ℕ) := j * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250
    ∃ Good : Set Hash, Measure.infinitePi (fun _ : BitString =>
      (PMF.uniformOfFintype Digest).toMeasure) Goodᶜ ≤ setupError ∧
    ∀ pp : SeparatedParameters flashProveChecker flashProveTranslator,
      let I := pp.published.translated
      let P := I.iop
      ((fixedAt pp).index.toRandomized.QueryBound (2 ^ 54) ∧
        ∀ data secrets, ∀ x ∈ I.provers data secrets,
          (I.oldProvider _ _ x.1 x.2 secrets : (fixedAt pp).Provider).Complete) ∧
      let Right W G r := tensorRelation.Holds pp.onTensors W G r ∧
        ∃ i < pp.shapes.variants,
          pp.onTensors.WellFormed r (pp.shapes.longest i)
      ∃ (E : Commitment → Trace → Option P.Weights)
        (E' : Commitment → Trace → Option P.Safeguard),
      (∃ V, Chosen pp.description V ∧ ∀ C Q, (∀ w ∈ E C Q, I.weights w ∈ tensorsUnder V false C Q) ∧ ∀ g ∈ E' C Q, I.safeguard g ∈ tensorsUnder V true C Q) ∧
      (let X (_ : Unit) : (fixedAt pp).Extractor :=
        ⟨fun (C, _) Q => (E C Q).map I.weights,
          fun (C', _) Q => (E' C' Q).map I.safeguard⟩
      let δ (n : ℕ) : ℝ≥0∞ :=
        n / 2 ^ 128 + 47 / 2 ^ 125 + c 24 (n + 2 ^ 55) + setupError
      PreprocessingArgument.Binding X δ ∧ PreprocessingArgument.Sound X δ ∧
      PreprocessingArgument.RarelyFooled X δ
        (fun _ _ (C, _) _ => P.weights.passes false P.drawString C)
        (fun _ model _ _ => model = none) ∧
      PreprocessingArgument.RarelyFooled X δ
        (fun _ _ _ (C', _) => P.safeguard.passes true P.drawString C')
        (fun _ _ constraints _ => constraints = none) ∧
      PreprocessingArgument.RarelyFooled X δ
        (fun _ _ (C, _) (C', _) (r, proof, opening) =>
          decides (P.checkAll C C' r proof opening))
        fun _ model constraints (r, _) =>
          ¬ ∃ W ∈ model, ∃ G ∈ constraints, Right W G r) ∧
      (let δ := fixedBindingError
      BindsWith P.commit E δ ∧ BindsWith P.commitSafeguard E' δ ∧
        IsStable (fun C Q => (E C Q, E' C Q)) δ) ∧
      let ε (y : ℝ≥0∞) (n k : ℕ) :=
        n / 2 ^ 128 + k * y + c 16 (n + 2 ^ 49 * k)
      let Message := ProofRequest × P.Proof × Bytes
      let check := fun (C, C') ((r, proof, opening) : Message) =>
        decides (P.checkAll C C' r proof opening)
      let Wrong := fun (C, C') Q ((r, _) : Message) (passes : Bool) =>
        passes ∧ ¬ ∃ w ∈ E C Q, ∃ g ∈ E' C' Q,
          Right (I.weights w) (I.safeguard g) r
      RarelyFooledRepeatedly check Wrong (ε (47 / 2 ^ 125) · · + setupError) ∧
      (∀ s ∈ Good, RarelyFooledRepeatedly
        (check · · |>.underOverride (givenStrings s)) Wrong
            (ε (47 / 2 ^ 125))) ∧
      ∀ τ ρ τ' : ℚ≥0, (∀ i < pp.shapes.variants,
          ∃ e ∈ countErrors pp.description i, e.withWork ≤ τ ∧
            e.roundWithoutWork ≤ ρ ∧ e.withoutWork ≤ τ') →
        RarelyFooledRepeatedly check Wrong (ε (.ofReal τ) · · + setupError) ∧
        ∀ (n n' k a b : ℕ) (committer : Bounded n ((Commitment × Commitment) ×
            {A : AdaptiveAdversary Message Bool //
              A.Bound n' k ∧ A.ExtensionBound b})),
          committer.1.ExtensionBound a →
          Prob (do
              let ((C, adversary), Q) ← committer.1.withTrace
              let run ← adversary.1.run (check C)
              pure (∃ x ∈ run, Wrong C Q x.1 x.2))
            {won | won} ≤ (a + b) * .ofReal ρ + k * .ofReal τ' +
              c 16 (n + n' + 2 ^ 49 * k) + 1 / 2 ^ 124 := by
  refine ⟨{s | KL.Listed.Good s}, KL.Listed.rare, fun pp => ⟨⟨(Hand.either_few pp.published false).bound, complete_fixed pp.published _⟩, ?_⟩⟩
  obtain ⟨V, chose, fits, a, b, c, d, e⟩ := stored_own pp
  unfold fixedAt
  dsimp only
  generalize pp.published.translated = J at e ⊢
  subst e
  let I : KeyedIOP ProverDescription := ⟨V.iop, a, b, c, weightsOf V, safeguardOf V, d⟩
  let P := V.iop
  have named := Steps.named V
  dsimp only at named
  rw [(secrets_eq V).1, (secrets_eq V).2] at named
  obtain ⟨⟨one, two, three⟩, -, -, opens, many, opens'⟩ := named
  let Right W G r := SpecOnTensors.Holds pp.onTensors W G r ∧ ∃ i < pp.shapes.variants, pp.onTensors.WellFormed r (pp.shapes.longest i)
  have holds : ∀ p w g r, P.Holds p w g r → Right (I.weights w) (I.safeguard g) r := holds_spec fits
  have plain h (c : Commitment × Commitment) (m : ProofRequest × P.Proof × Bytes) : (decides (P.checkAll c.1 c.2 m.1 m.2.1 m.2.2)).evaluate h =
    ((decides (P.checkAll c.1 c.2 m.1 m.2.1 m.2.2)).underOverride (.query · .done)).evaluate h := by rw [DeterministicAlgorithm.evaluate_underRule]; rfl
  refine ⟨V.extractor, V.safeguardExtractor, ⟨V, chose, fun C Q => ⟨fun w m => under_of (g := false) ((extractors_eq V).1 ▸ m), fun w m => under_of (g := true) ((extractors_eq V).2 ▸ m)⟩⟩, ?_, ⟨opens, opens', ?_⟩, fun n n' k A => (le_chance (I := I) (s := Right) A (·.2) _ plain).trans ?_,
    fun s good n n' k A => (le_chance (I := I) (s := Right) A (·.2) (givenStrings s) fun _ _ _ => rfl).trans ?_, fun τ ρ τ' counted => ?_⟩
  · let A : PreprocessingArgument tensorRelation := I.oldCompiled pp.onTensors (pure true)
    let f (x : (IndexKey × IndexKey) × (P.BatchLayout → CommittedIndex)) : A.Keys := (x.1, fun p => ((p, x.2 p), p, (x.2 p).key))
    have index : A.index.toRandomized = (fun x => some (f x)) <$> P.makeKeys.toRandomized := Shared.toRandomized_bind (fun x => pure (some (f x))) P.makeKeys
    obtain ⟨few, pass⟩ := Proved.indexerKeysPass V
    have passes {Secret} {S : Encoding Secret} {g key cm π h} (u : (S.keyPasses key).evaluate h = true) (v : (S.verify g false P.drawString key cm π).evaluate h = true) :
        (S.passes g P.drawString cm.1 (key, cm.2 ++ π)).evaluate h = true := by
      unfold Encoding.passes
      simp only [split_of_verify v, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, u, v, Bool.and_self]
    have b1 (c : Commitment × Commitment) Q Q' (y : IndexKey × Bytes) (e : preimage Q = preimage Q') (k : V.extractor c.1 Q = none) : V.extractor c.1 Q' = none := (blind V e _).1 ▸ k
    have b2 (c : Commitment × Commitment) Q Q' (y : IndexKey × Bytes) (e : preimage Q = preimage Q') (k : V.safeguardExtractor c.2 Q = none) : V.safeguardExtractor c.2 Q' = none := (blind V e _).2 ▸ k
    have b3 (c : Commitment × Commitment) Q Q' (y : ProofRequest × P.Proof × Bytes) (e : preimage Q = preimage Q')
        (k : ¬ ∃ w ∈ V.extractor c.1 Q, ∃ g ∈ V.safeguardExtractor c.2 Q, P.Holds y.2.1.1 w g y.1) : ¬ ∃ w ∈ V.extractor c.1 Q', ∃ g ∈ V.safeguardExtractor c.2 Q', P.Holds y.2.1.1 w g y.1 := by
      rwa [← (blind V e _).1, ← (blind V e _).2]
    have wrong {p r} {u : Option P.Weights} {v : Option P.Safeguard} (no : ¬ ∃ W ∈ u.map (weightsOf V), ∃ G ∈ v.map (safeguardOf V), Right W G r) :
        ¬ ∃ w ∈ u, ∃ g ∈ v, P.Holds p w g r := fun ⟨w, x, g, y, k⟩ => no ⟨_, Option.mem_map_of_mem _ x, _, Option.mem_map_of_mem _ y, holds _ _ _ _ k⟩
    refine ⟨⟨fooled_fixed (A := A) index few one final_le b1 (·.1) (fun keys C _ π => (keys.1.1, C.2 ++ π)) fun h C C' Q π yes no => ⟨passes (pass h).1 yes, ?_⟩,
      fooled_fixed (A := A) index few two final_le b2 (·.1) (fun keys _ C π => (keys.1.2, C.2 ++ π)) fun h C C' Q π yes no => ⟨passes (pass h).2.1 yes, ?_⟩,
      fooled_fixed (A := A) index few (after_of_binds few opens (·.1)) binding_le (fun c Q Q' y e k => (blind V e _).1 ▸ k) (·.1) (fun _ _ _ x => x.2) fun h C C' Q ⟨W, w, r⟩ yes no => ?_,
      fooled_fixed (A := A) index few (after_of_binds few opens' (·.2)) binding_le (fun c Q Q' y e k => (blind V e _).2 ▸ k) (·.1) (fun _ _ _ x => x.2) fun h C C' Q ⟨W, w, r⟩ yes no => ?_⟩,
      fooled_fixed (A := A) index few three final_le b3 (·.1) (fun keys C C' x => (x.2.2.1, (x.2.1, (keys.2 x.2.1).2.2, filesOf keys.1 C C' x.1.1 x.1.2 (olderProof x.2.2.2)), x.2.2.2.opening))
        fun h C C' Q ⟨⟨π, π'⟩, p, r, proof⟩ yes no => ⟨?_, wrong (r := r) (u := V.extractor C.1 Q) (v := V.safeguardExtractor C'.1 Q) fun k => no (k.imp fun _ => .imp_right (.imp fun _ => .imp_right And.left))⟩,
      fooled_fixed (A := A) index few one final_le b1 (·.1) (fun _ _ _ x => x) fun h C C' Q π yes no => ⟨yes, Option.map_eq_none_iff.1 no⟩,
      fooled_fixed (A := A) index few two final_le b2 (·.1) (fun _ _ _ x => x) fun h C C' Q π yes no => ⟨yes, Option.map_eq_none_iff.1 no⟩,
      fooled_fixed (A := A) index few three final_le b3 (·.1) (fun _ _ _ x => x) fun h C C' Q π yes no => ⟨yes, wrong no⟩⟩
    · exact Option.eq_none_iff_forall_not_mem.2 fun w m => no ⟨_, Option.mem_map_of_mem _ m, fits.model w⟩
    · exact Option.eq_none_iff_forall_not_mem.2 fun w m => no ⟨_, Option.mem_map_of_mem _ m, fits.constraints w⟩
    · obtain ⟨rfl, e⟩ := opened yes
      exact ⟨(DeterministicAlgorithm.evaluate_bind ..).trans (decide_eq_true e), fun m => no (Option.mem_map_of_mem _ m)⟩
    · obtain ⟨rfl, e⟩ := opened yes
      exact ⟨(DeterministicAlgorithm.evaluate_bind ..).trans (decide_eq_true e), fun m => no (Option.mem_map_of_mem _ m)⟩
    · simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true] at yes
      obtain ⟨⟨a, b⟩, last⟩ := yes
      refine checkAll_steps.2 ?_
      simp only [filesOf, Option.getD_none, split_of_verify a, split_of_verify b]
      exact ⟨((pass h).2.2 p).2, ⟨(pass h).1, a, fun _ e => nomatch e⟩, ⟨(pass h).2.1, b, fun _ e => nomatch e⟩, last⟩
  · rw [(extractors_eq V).1, (extractors_eq V).2]; exact Steps.stable _ _
  · refine (chance_of_sound (I := I) _ holds many).trans_eq ?_
    simp only [soundnessErrorForMany, setupError, div_eq_mul_inv]; push_cast; ring
  · refine le_trans (le_trans ?_ (given_hard V V.full_outputsAgree V.full_verdictsAgree good n n' k _ A.1 (·.1) A.2 (·.2))) (tsub_le_iff_right.2 (le_of_eq ?_))
    · unfold CheatingProvider.chance
      refine MeasureTheory.lintegral_mono fun h => ?_
      simp only [RandomizedAlgorithm.run_bind]
      refine outer_bind_le _ fun ⟨⟨⟨C, C'⟩, x⟩, Q⟩ => outer_bind_le _ fun l => ?_
      simp only [RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply]
      split; swap; · exact bot_le
      rename_i won
      obtain ⟨r, π, o, m, no⟩ := won
      rw [if_pos]
      refine ⟨r, π, o, m, fun k => no ?_⟩
      obtain ⟨w, u, g, v, k⟩ := k
      exact ⟨w, u, g, v, holds _ _ _ _ k⟩
    · simp only [soundnessErrorForMany, setupError, div_eq_mul_inv]; push_cast; ring
  have each (i : Fin (V.last + 1)) : ∃ round total credited links : ℚ≥0, KL.Klv.counts (V.contents i).schedules = some ((round, total), credited, links) ∧
      credited + 65 / 2 ^ 132 ≤ τ ∧ max round (1 / 2 ^ 128) ≤ ρ ∧ total + links + 65 / 2 ^ 132 ≤ τ' := by
    obtain ⟨_, m, k⟩ := counted i (i.2.trans_eq fits.variants.symm)
    obtain ⟨_, _, _, _, u, rfl⟩ := counted_of chose i m
    exact ⟨_, _, _, _, u, k⟩
  obtain ⟨_, _, _, _, -, x, y, w⟩ := each 0
  obtain ⟨τ, rfl⟩ := exists_add_of_le (le_add_self.trans x)
  obtain ⟨τ', rfl⟩ := exists_add_of_le (le_add_self.trans w)
  simp only [add_comm (65 / 2 ^ 132 : ℚ≥0), add_le_add_iff_right] at each
  rw [add_comm _ τ, add_comm _ τ']
  refine ⟨fun n n' k A => ((le_chance (I := I) (s := Right) A (·.2) _ plain).trans (chance_of_sound (I := I) _ holds (sound_counted V fun i => let ⟨_, _, _, _, u, k, _⟩ := each i; ⟨_, _, u, k⟩))).trans_eq ?_,
    fun n n' k a b A u => (le_chance (I := I) (s := Right) A (·.2.1) _ plain).trans ?_⟩
  · simp only [KL.Final.Keyed.Proof.errorAt, up_eq, KL.setupError, setupError, collisionError, div_eq_mul_inv]; push_cast; ring
  refine ((chance_le (I := I) _ holds).trans (Attacks.withoutWork V V.full_outputsAgree V.full_verdictsAgree ρ τ' (fun i => let ⟨_, _, _, _, u, _, p, q⟩ := each i; ⟨_, _, _, _, u, (le_max_left ..).trans p, q⟩)
    (attack (I := I) ⟨_, A, (·.1), (·.2.1)⟩) true n n' (a + b) k ⟨A.2, fun x => bound_translate _ _ x.2.1⟩ ⟨a, b, rfl, u, fun x => extension_translate _ _ x.2.2⟩)).trans_eq ?_
  rw [max_eq_left ((le_max_right ..).trans y), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  push_cast; ring

theorem _root_.Proved.acceptedRequestsAreWellFormedAndBound [KL.Final.Intake] : delta% Statements.Goal.acceptedRequestsAreWellFormedAndBound := by
  refine fun pp => ⟨?_, ?_⟩
  · obtain ⟨V, chose, fits⟩ := reads pp
    rw [show pp.iop = V.iopWith pp.separators from congrArg (·.iop) (chose.interpret _), fits.parameters]
    intro h C C' r π o yes
    obtain ⟨-, -, yes, -⟩ := checkAll_iff.1 yes
    obtain ⟨_, _, _, _, _, -, -, words, own, m, -⟩ := of_verify yes
    refine (fits.formedAt ..).2 ⟨fun n m => words n (.tail _ (.tail _ (List.mem_append_left _ m))), ?_⟩
    show (request _ _).Fits V.model.tokens _ V.model.firstToken
    rw [V.full_tokensAgree.tokens π.1.1, V.full_tokensAgree.firstToken π.1.1]
    have takes := (Option.ite_none_right_eq_some.1 m).1
    have e : (parOf V).shape π.1.1 = batchShapeOf (V.contents π.1.1).schedules (V.sharedSlots π.1.1) := by simp only [parOf, parFrom, Fin.ofNat_val_eq_self]
    exact e ▸ takes
  · obtain ⟨V, -, -, a, b, c, d, e⟩ := stored_own pp
    dsimp only
    rw [show pp.published.iop = V.iop from congrArg (·.iop) e]
    exact fun n A => Proved.slotBinds V n A.1 A.2

theorem _root_.Proved.fixedParametersBindAndAreSound [KL.Final.Intake] : delta% Statements.Goal.fixedParametersBindAndAreSound := by
  obtain ⟨Good, rare, all⟩ := oldFixed
  refine ⟨Good, rare, fun pp => ?_⟩
  obtain ⟨⟨few, done⟩, E, E', -, ⟨a, b, c, d, e⟩, rest⟩ := all pp
  have given : (pure (some pp.published.separators) : DeterministicAlgorithm _) = pure true >>= fun b => pure (if b then some pp.published.separators else none) := rfl
  refine ⟨⟨?_, ?_⟩, E, E', ⟨Pair.binding_at given a, Pair.sound_at given b, Pair.rarely_at given (fun _ _ _ _ _ => id) c, Pair.rarely_at given (fun _ _ _ _ _ => id) d, Pair.rarely_at given (fun _ _ _ _ _ => id) e⟩, rest⟩
  · exact (Pair.index_few (sep := pure (some pp.published.separators)) pp.published trivial).bound
  · rintro data secrets _ ⟨y, m, rfl⟩
    exact Pair.complete_at given (done data secrets _ (Pair.under_mem m _))

end Proofs.Extra.Sharp
