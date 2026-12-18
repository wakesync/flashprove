-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.EqualBinds
import Proofs.Further.ReferenceBonds
import Proofs.Further.ReferenceSlots

/-! Requests and same-weights proofs under several commitments to weights, and all of them under one reference. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Further.Reference
open Statements Proofs.Core Proofs.Picked Proofs.Extra.Equal
open KL.Final.Once.Bonds (sited sitedBonds sitedError)
variable {l m : ℕ}

abbrev SentAt (m l : ℕ) : Type := List Token × List Token × (siteBitCheck m (Fin l → Commitment)).ClientFiles × List Bytes
abbrev SeenAt (m l : ℕ) : Type := List (List Token × Bool) × (ℕ → Option (siteBitCheck m (Fin l → Commitment)).Reading)
def lift (i : Fin m) (z : Core.Sent l) : SentAt m l := (z.1, z.2.1, .inl (i, only z.2.2.1), z.2.2.2)
def drop (s : SeenAt m l) : Core.Seen l := (s.1, fun slot => (s.2 slot).map (·.2))

theorem back {α β} (i : α) (o : Option β) : (o.map (i, ·)).map (·.2) = o := by cases o <;> rfl

theorem lift_answer (h c C named i) (z : Core.Sent l) : let s := ((ownBitCheck (Fin l → Commitment)).answer ([·]) (C i, named) z).evaluate h
    ((siteBitCheck m (Fin l → Commitment)).answer ([·]) (c, C, named) (lift i z)).evaluate h = (s.1, fun slot => (s.2 slot).map (i, ·)) := by
  obtain ⟨p, o, π | x, e⟩ := z; swap; · exact x.elim
  simp only [VerifiableInference.BitCheck.answer, lift, Src.evaluate_bind, Src.evaluate_pure, evaluate_checkEach]
  exact Prod.ext rfl (Src.evaluate_bind ..)

theorem soundAtSites : RarelyFooledRepeatedly (fun ((C, _) : (Fin m → Commitment) × (Fin l → Commitment)) ((i, π) : Fin m × AnyProof flashProveTranslator) => π.accepted (C i))
    (fun (C, named) Q (i, π) accepted => accepted ∧ ¬ π.RequestHolds SpecOnTensors.Holds modelExtractor safeguardExtractor (C i) (.range named) Q) (errorForManyCommitments (l + m)) := by
  intro n n' k committer
  choose encode decode good using Core.encoded (l := l)
  let enc (x : Fin m × Message) := (encode x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).map (lift x.1)
  let dec (x : Fin m × Message) (s : SeenAt m l) := (decode x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (drop s)).1
  rw [show errorForManyCommitments (l + m) = _ from errorWithSafeguards_eq _]
  refine le_trans (prob_le_src fun h => ?_) (siteSlots (m := m) (A := Fin l → Commitment) .ofFn (fun _ => List.length_ofFn.le) ([·]) (fun _ => by simp) n n' k _
    ((fun x => ((default, x.1), x.2)) <$> committer.1).toSrc ((RandomizedAlgorithm.queryBound_toSrc ..).2 ((Games.queryBound_map ..).2 committer.2))
    (fun a => party enc dec false a.1) fun a => party_bound _ _ _ _ a.2 le_rfl)
  rw [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_withTrace_toSrc, Steps.logged_map, PMF.bind_map]
  refine bind_le _ fun ⟨⟨⟨C, C'⟩, a⟩, Q⟩ => ?_
  simp only [Function.comp, RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_pure, Src.run_pure, bind_pure_measure]
  refine (party_le enc dec false h (fun x => AnyProof.accepted (C x.1) x.2) ((siteBitCheck m (Fin l → Commitment)).answer ([·]) (default, C, C'))
    (fun x => x.2 = true ∧ ¬ AnyProof.RequestHolds SpecOnTensors.Holds modelExtractor safeguardExtractor (C x.1.1) (.range C') Q x.1.2)
    (fun x => ¬ ∀ variant, (variant, true) ∈ x.2.1 → ∀ r ∈ x.2.2 ((siteBitCheck m (Fin l → Commitment)).slot x.1.2.2.1), TrueUnder (A := Fin l → Commitment) (·.weights (C r.1) Q) (.ofFn C', (·.safeguard · Q)) variant x.1.2.1 r.2)
    ?_ ?_ a.1).trans (MeasureTheory.measure_mono ?_)
  · rintro ⟨i, pp, r, π, opening⟩ e
    rw [accepted_eq]
    simp only [replyTo, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
    exact ⟨congrArg Prod.fst ((good pp r π opening h (C i) C').1 (Option.map_eq_none_iff.1 e)), nofun⟩
  · rintro ⟨i, pp, r, π, opening⟩ _ e
    obtain ⟨s, e', rfl⟩ := Option.map_eq_some_iff.1 e
    rw [accepted_eq, lift_answer]
    simp only [replyTo, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
    have k := (good pp r π opening h (C i) C').2 s e'
    refine ⟨(congrArg Prod.fst k.1).trans ?_, fun ⟨yes, no⟩ all => no (right_of (m := ⟨pp, r, π, opening⟩) (k.2 Q yes fun v mv u mu => ?_))⟩
    · exact congrArg (fun z => (decode pp r π opening z).1) (Prod.ext rfl (funext fun _ => (back ..).symm))
    · obtain ⟨p, o, f | x, y⟩ := s; swap; · exact x.elim
      exact all v mv (i, u) (Option.mem_map_of_mem _ mu)
  · rintro run ⟨⟨⟨prompt, output, files, evidence⟩, each, readings⟩, mem, bad⟩
    push Not at bad
    obtain ⟨variant, yes, r, read, bad⟩ := bad
    exact ⟨prompt, output, files, evidence, each, readings, variant, mem, yes, r, read, by rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩; exact bad k⟩

theorem sited_le (n k : ℕ) : sitedError m n k ≤ errorForManyCommitments m n (2 * k) := by
  have a : (73 : ℝ≥0∞) / 2 ^ 125 ≤ 2 / 2 ^ 119 := le_of_eq_of_le (by simp [KL.up]) ((KL.up_mono (show (73 / 2 ^ 125 : ℚ≥0) ≤ 2 / 2 ^ 119 by
    rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [KL.up]))
  have b := KL.Final.OnRequests.Proof.collisions (a := 52 + (m - 7)) (b := 4 + (m - 1) / 7) (q := n + k * 2 ^ 49) (n := n + 2 ^ 49 * (2 * k)) (by omega) (by omega)
  have c : (k : ℝ≥0∞) * (73 / 2 ^ 125) ≤ (2 * k : ℕ) / 2 ^ 119 := by
    rw [Nat.cast_mul, mul_comm _ (k : ℝ≥0∞), mul_div_assoc]; exact mul_le_mul' le_rfl (by exact_mod_cast a)
  refine (add_le_add (add_le_add (add_le_add (add_le_add le_rfl c) le_rfl) b) le_rfl).trans_eq ?_
  simp only [errorForManyCommitments, errorForAnyProtocol, KL.setupError, FlashProve.Compiler.collisionError]
  generalize n + 2 ^ 49 * (2 * k) = q
  simp only [div_eq_mul_inv]; push_cast; ring

abbrev Tie := AnySameWeightsProof flashProveTranslator flashProveSameWeightsTranslator

attribute [local irreducible] VerifiableInference.BitCheck.answer AnySameWeightsProof.accepted in
theorem tiesAtSites : RarelyFooledRepeatedly (fun ((C, M) : (Fin m → Commitment) × Commitment) ((i, π) : Fin m × Tie) => π.accepted (C i) M)
    (fun (C, M) Q (i, π) accepted => accepted ∧ ¬ ∃ W ∈ extractor none (C i) Q, ∃ W' ∈ extractor π.1.compared M Q, sameWeightsRelation.IsValid π.1.compared W W' π.2.2.1)
    fun n k => errorForManyCommitments m n (2 * k) := by
  intro n n' k committer
  choose encode decode good using Extra.Equal.encoded
  let B := sited false m
  let up (i : Fin m) (z : Extra.Equal.Sent) : List Token × List Token × B.ClientFiles × B.Evidence := (z.1, z.2.1, (i, z.2.2.1), z.2.2.2)
  let enc (x : Fin m × Tie) := (encode x.2).map (up x.1)
  let dec (x : Fin m × Tie) (s : List (List Token × Bool) × (ℕ → Option B.Reading)) := decode x.2 (s.1, fun slot => (s.2 slot).map (·.2))
  refine le_trans (prob_le_src fun h => ?_) ((sitedBonds (g := false) (m := m) n n' k _ ((fun x => ((x.1.2, x.1.1), x.2)) <$> committer.1).toSrc
    ((RandomizedAlgorithm.queryBound_toSrc ..).2 ((Games.queryBound_map ..).2 committer.2)) (fun a => party enc dec false a.1) fun a => party_bound _ _ _ _ a.2 le_rfl).trans (sited_le ..))
  rw [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_withTrace_toSrc, Steps.logged_map, PMF.bind_map]
  refine bind_le _ fun ⟨⟨⟨C, M⟩, a⟩, Q⟩ => ?_
  simp only [Function.comp, RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_pure, Src.run_pure, bind_pure_measure]
  refine (party_le enc dec false h (fun x => AnySameWeightsProof.accepted (C x.1) M x.2) (B.answer ([·]) (M, C))
    (fun x => x.2 = true ∧ ¬ ∃ W ∈ extractor none (C x.1.1) Q, ∃ W' ∈ extractor x.1.2.1.compared M Q, sameWeightsRelation.IsValid x.1.2.1.compared W W' x.1.2.2.2.1)
    (fun z => ∃ variant, (variant, true) ∈ z.2.1 ∧ ∃ u ∈ z.2.2 (B.slot z.1.2.2.1), ¬ ∀ v ∈ u.2.2, v.isSome → KL.Final.Proof.Shown u.2.1 (C u.1) M Q)
    (fun x e => ⟨(good x.2 h (C x.1) M).1 (Option.map_eq_none_iff.1 e), nofun⟩) (fun x _ e => ?_) a.1).trans (MeasureTheory.measure_mono ?_)
  · obtain ⟨s, e', rfl⟩ := Option.map_eq_some_iff.1 e
    have k := (good x.2 h (C x.1) M).2 s e'
    rw [show (B.answer ([·]) (M, C) (up x.1 s)).evaluate h = _ from KL.Final.Once.Bonds.indexed_answer bonds _ h C M x.1 s]
    revert k; generalize (bonds.answer ([·]) (C x.1, M) s).evaluate h = seen; intro k
    refine ⟨k.1.trans ?_, fun ⟨yes, no⟩ => ?_⟩
    · exact congrArg (decode x.2) (Prod.ext rfl (funext fun _ => (back ..).symm))
    · obtain ⟨v, mv, u, mu, bad⟩ := k.2 Q yes no
      exact ⟨v, mv, (x.1, u), Option.mem_map_of_mem _ mu, bad⟩
  · rintro run ⟨⟨⟨prompt, output, files, evidence⟩, each, readings⟩, mem, variant, yes, r, read, bad⟩
    exact ⟨prompt, output, files, evidence, each, readings, variant, mem, yes, r, read, by rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩; exact bad k⟩

end Proofs.Further.Reference
