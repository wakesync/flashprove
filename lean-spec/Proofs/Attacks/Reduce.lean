-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Attacks.Picked
import Proofs.Earlier.Attacks
import Proofs.Games.Soundness

/-! An attack of the page gives one of the implementation with the same bounds, which does at least as well at each hash function. -/

noncomputable section
open scoped ENNReal Classical
open Statements Proofs.Games
namespace Proofs.Attacks
variable {α β M M' R R' G : Type}

theorem extendsState_iff (i) : ExtendsState i ↔ FlashProve.Compiler.EndsInUse [2] i :=
  exists_congr fun b => and_congr (by simp only [digestOf, DeterministicAlgorithm.query.injEq, and_true, eq_comm]) (by rw [List.mem_singleton])

theorem count_map (f : α → β) {a : RandomizedAlgorithm α} {s} (b : a.ExtensionBound s) :
    (a.toSrc.bind fun x => .done (f x)).CountBound (FlashProve.Compiler.EndsInUse [2]) s := by
  induction a generalizing s with
  | done => trivial
  | query i _ ih => obtain ⟨t, le, lt, b⟩ := b; exact ⟨t, le, lt ∘ (extendsState_iff i).2, fun x => ih x (b x)⟩
  | sample _ _ ih => exact fun x => ih x (b x)

theorem count_toSrc {a : RandomizedAlgorithm α} {s} (b : a.ExtensionBound s) : a.toSrc.CountBound (FlashProve.Compiler.EndsInUse [2]) s := by
  induction a generalizing s with
  | done => trivial
  | query i _ ih => obtain ⟨t, le, lt, b⟩ := b; exact ⟨t, le, lt ∘ (extendsState_iff i).2, fun x => ih x (b x)⟩
  | sample _ _ ih => exact fun x => ih x (b x)

theorem count_each (f : M → List Token × List Token × M') (g) {a : AdaptiveAdversary M R} {s} (b : a.ExtensionBound s) :
    (toEach (Games.translate f g a)).CountBound (FlashProve.Compiler.EndsInUse [2]) s := by
  induction a generalizing s with
  | stop => trivial
  | query i _ ih => obtain ⟨t, le, lt, b⟩ := b; exact ⟨t, le, lt ∘ (extendsState_iff i).2, fun x => ih x (b x)⟩
  | sample _ _ ih => exact fun x => ih x (b x)
  | send _ _ ih => exact fun x => ih _ (b _)

theorem count_party (f : M → M') (g : M → R' → R) {a : AdaptiveAdversary M R} {s} (b : a.ExtensionBound s) :
    (toParty (Games.translate f g a)).CountBound (FlashProve.Compiler.EndsInUse [2]) s := by
  induction a generalizing s with
  | stop => trivial
  | query i _ ih => obtain ⟨t, le, lt, b⟩ := b; exact ⟨t, le, lt ∘ (extendsState_iff i).2, fun x => ih x (b x)⟩
  | sample _ _ ih => exact fun x => ih x (b x)
  | send _ _ ih => exact fun x => ih _ (b _)

theorem outer_pure_le {a : α} {b : β} {s t} (le : a ∈ s → b ∈ t) : (PMF.pure a).toOuterMeasure s ≤ (PMF.pure b).toOuterMeasure t := by
  simp only [PMF.toOuterMeasure_pure_apply]
  split
  · next c => rw [if_pos (le c)]
  · exact bot_le

/-- The implementation's system and bit check are those of `P`. -/
structure Link (P : HolographicProtocol) (S : VerifiableInference.ArgumentSystem) (claim : S.Weights → List Token → List Token → Prop) (bitCheck : VerifiableInference.BitCheck)
    (IsRight : S.Weights → G → List Token → List Token → bitCheck.Reading → Prop) (e : S.Weights → P.Weights) (e' : P.Safeguard ≃ G) where
  proof : P.Proof → S.Proof
  files : P.Proof → bitCheck.ClientFiles
  evidence : List Bytes → bitCheck.Evidence
  tag : P.BatchLayout → ℕ → bitCheck.Reading
  verify : ∀ h c x y π, (P.verify c x y π).evaluate h = (S.verify c x y (proof π)).evaluate h
  valid : ∀ w x y, claim w x y → P.ValidOutput (e w) x y
  agrees : BitCheckAgrees P bitCheck files evidence tag false
  right : ∀ p x y, Acceptable P p x y → ∀ w g v, IsRight w (e' g) x y (tag p v) → P.ValidOutput (e w) x y ∧ v = P.bits p (e w) g x y

namespace Link
variable {P S claim bitCheck} {IsRight : _ → G → _} {e e'} (L : Link P S claim bitCheck IsRight e e') (A : Attack P)

def prover (s : A.State) : VerifiableInference.AdaptiveProverEach S.Proof :=
  toEach <| Games.translate (fun m => (promptCode m.1, m.1.output, L.proof m.2.1)) (fun m l => (marked (m.1.prompts.zip l), false)) (A.adversary s)

def provider (s : A.State) :
    VerifiableInference.AdaptiveParty (List Token × List Token × bitCheck.ClientFiles × bitCheck.Evidence) (List (List Token × Bool) × (ℕ → Option bitCheck.Reading)) :=
  toParty <| Games.translate (fun m => (promptCode m.1, m.1.output, L.files m.2.1, L.evidence [m.2.2.opening]))
    (fun m r => (marked r.1, decide (r.2 m.2.2.slot = some (L.tag m.2.1.1 m.2.2.bits)))) (A.adversary s)

theorem onOutputs (h E E') {F} (lifts : Lifts F e E) : ((A.succeeds false F E').run h).toOuterMeasure {won | won} ≤
    VerifiableInference.eventProbability (VerifiableInference.RandomizedOracleAlgorithm.run h do
        let x ← (A.committer.toSrc.bind fun x => .done (x.1.1, x.2)).withQueryLog
        let checked ← S.interactEach anyPrompts x.1.1 (L.prover A x.1.2)
        pure (E x.1.1 x.2, checked))
      {z | ∃ x y, (x, y, true) ∈ z.2 ∧ ¬ ∃ w, z.1 = some w ∧ claim w x y} := by
  simp only [Attack.succeeds, VerifiableInference.eventProbability, RandomizedAlgorithm.run_bind, Src.run_bind, VerifiableInference.run_withQueryLog_map, PMF.bind_bind, PMF.pure_bind,
    RandomizedAlgorithm.run_withTrace_toSrc, run_adaptive, prover, run_each, Bool.false_eq_true, if_false,
    DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, evaluate_acceptedPrompts]
  refine outer_bind_le _ fun x => ?_
  rw [play_translate h (reply := fun m => (promptsAt P h x.1.1.1 m.1 m.2.1, false)) fun m => by
    simp only [promptsAt, anyPrompts_code, marked_zip, L.verify]]
  simp only [PMF.bind_map]
  refine outer_bind_le _ fun l => outer_pure_le ?_
  rintro ⟨r, π, ev, ps, rd, mem, y, j, b⟩
  obtain ⟨m, i, ⟨⟩⟩ := List.mem_map.1 mem
  obtain ⟨j, a⟩ := List.mem_filter.1 j
  refine ⟨y, r.output, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem i, List.mem_map.2 ⟨y, by rwa [anyPrompts_code], ?_⟩⟩,
    mt (lifts.of fun _ => L.valid _ _ _) b⟩
  rw [← L.verify, a]

theorem onRequests (h E E') {F} (lifts : Lifts F e E) : ((A.succeeds true F (pull e' E')).run h).toOuterMeasure {won | won} ≤
    VerifiableInference.eventProbability (VerifiableInference.RandomizedOracleAlgorithm.run h do
        let x ← A.committer.toSrc.withQueryLog
        let checked ← (L.provider A x.1.2).interact (bitCheck.answer anyPrompts x.1.1)
        pure (E x.1.1.1 x.2, E' x.1.1.2 x.2, checked))
      {z | ∃ prompt y files evidence each readings x, ((prompt, y, files, evidence), each, readings) ∈ z.2.2 ∧ (x, true) ∈ each ∧
        ∃ r ∈ readings (bitCheck.slot files), ¬ ∃ w ∈ z.1, ∃ g ∈ z.2.1, IsRight w g x y r} := by
  simp only [Attack.succeeds, VerifiableInference.eventProbability, RandomizedAlgorithm.run_bind, Src.run_bind,
    RandomizedAlgorithm.run_withTrace_toSrc, run_adaptive, provider, run_party, VerifiableInference.BitCheck.answer, Src.evaluate_bind, Src.evaluate_pure,
    evaluate_checkEach, if_true, bothChecks_eq]
  refine outer_bind_le _ fun x => ?_
  rw [play_translate h (reply := fun m => bothAt P h x.1.1 m.1 m.2.1 m.2.2) fun m => by simp only [L.agrees.both, anyPrompts_code, marked_map]]
  simp only [PMF.bind_map]
  refine outer_bind_le _ fun l => outer_pure_le ?_
  rintro ⟨r, π, ev, ps, _, mem, y, j, rfl, s, b⟩
  obtain ⟨m, i, k⟩ := List.mem_map.1 mem
  obtain ⟨rfl, k⟩ := Prod.mk.inj k
  rw [L.agrees.both] at k
  obtain ⟨rfl, yes⟩ := Prod.mk.inj k
  replace yes := of_decide_eq_true yes
  obtain ⟨j, a⟩ := List.mem_filter.1 j
  refine ⟨_, _, _, _, _, _, y, List.mem_map.2 ⟨_, List.mem_map_of_mem i, rfl⟩, List.mem_map.2 ⟨y, by rwa [anyPrompts_code], congrArg _ a⟩, L.tag π.1 ev.bits, ?_,
    mt (lifts.of fun _ => pull_of fun _ => L.right _ _ _ ⟨_, _, _, ((L.agrees.check ..).1 a).1⟩ _ _ _) b⟩
  rw [L.agrees.slot]; exact (show _ = number _ from s) ▸ yes

variable {A} {n n' k : ℕ}

theorem prover_bound (b : A.Bound n n' k) (s) : (L.prover A s).Bound n' k := (bound_toEach ..).2 (bound_translate _ _ (b.2 s))
theorem provider_bound (b : A.Bound n n' k) (s) : (L.provider A s).Bound n' k := (bound_toParty ..).2 (bound_translate _ _ (b.2 s))

include L in
theorem counting {E E' ε F} (lifts : Lifts F e E) (src : VerifiableInference.SoundAdaptiveCounting S E claim anyPrompts (FlashProve.Compiler.EndsInUse [2]) ε ∧
      VerifiableInference.VerdictsSoundAdaptiveCounting bitCheck anyPrompts E E' IsRight (FlashProve.Compiler.EndsInUse [2]) ε)
    (mode : Bool) {s} (bound : A.Bound n n' k) (count : A.ExtensionBound s) :
    Prob (A.succeeds mode F (pull e' E')) {won | won} ≤ ε s (n + n') k := by
  obtain ⟨a, b, rfl, ca, cb⟩ := count
  have q := (RandomizedAlgorithm.queryBound_toSrc ..).2 bound.1
  cases mode
  · exact (MeasureTheory.lintegral_mono fun h => L.onOutputs A h E _ lifts).trans
      (src.1 n a n' b k _ _ (VerifiableInference.queryBound_map _ _ _ q) (count_map _ ca) (L.prover A) (L.prover_bound bound) fun s => count_each _ _ (cb s))
  · exact (MeasureTheory.lintegral_mono fun h => L.onRequests A h E E' lifts).trans
      (src.2 n a n' b k _ _ q (count_toSrc ca) (L.provider A) (L.provider_bound bound) fun s => count_party _ _ (cb s))

end Link

theorem picked {P : KL.Published → HolographicProtocol} {S : KL.Published → VerifiableInference.ArgumentSystem} {bitCheck : KL.Published → VerifiableInference.BitCheck} {G : KL.Published → Type}
    {claim : ∀ v, (S v).Weights → _} {IsRight : ∀ v, (S v).Weights → G v → _ → _ → (bitCheck v).Reading → Prop}
    {e : ∀ v, (S v).Weights → (P v).Weights} {e' : ∀ v, (P v).Safeguard ≃ G v} (L : ∀ v, Link (P v) (S v) (claim v) (bitCheck v) (IsRight v) (e v) (e' v))
    {E E' ε} {F : ∀ v, Commitment → Trace → Option (P v).Weights} (src : ManyPicked anyPrompts S E claim ε ∧ KL.ManyVerdictsPicked anyPrompts bitCheck E E' IsRight ε)
    (lifts : ∀ v, Lifts (F v) (e v) (E v)) (A : ∀ v, Attack (P v)) (mode : Bool) {n n' k} (bound : ∀ v, (A v).Bound n n' k) :
    ∫⁻ h, (let v := KL.shown h; (((A v).succeeds mode (fun c Q => F v c (VerifiableInference.withoutValues v Q))
      (pull (e' v) fun c Q => E' v c (VerifiableInference.withoutValues v Q))).run h).toOuterMeasure {won | won}) ∂VerifiableInference.uniformRandomOracle ≤ ε (n + n') k := by
  have q v := (RandomizedAlgorithm.queryBound_toSrc ..).2 (bound v).1
  cases mode
  · refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (src.1 n n' k _ (fun v => (A v).committer.toSrc.bind fun x => .done (x.1.1, x.2))
      (fun v => VerifiableInference.queryBound_map _ _ _ (q v)) (fun v => (L v).prover (A v)) fun v => (L v).prover_bound (bound v))
    exact (L _).onOutputs _ h (fun c Q => E _ c (VerifiableInference.withoutValues (KL.shown h) Q)) _ fun c _ => lifts _ c _
  · refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (src.2 n n' k _ _ q (fun v => (L v).provider (A v)) fun v => (L v).provider_bound (bound v))
    exact (L _).onRequests _ h (fun c Q => E _ c (VerifiableInference.withoutValues (KL.shown h) Q)) _ fun c _ => lifts _ c _

end Proofs.Attacks
