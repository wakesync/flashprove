-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Batches
import Statements.Code.Earlier.PlainRunning
import Proofs.Bridge.Argument
import Proofs.Bridge.Compiler
import Proofs.Bridge.Running
import Proofs.Family.PublishedGamesBridge
/-! The page's batch provers are those that the proofs use. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
section
variable {K P X Y : Type}
/-- The same prover, with its secrets given in another form. -/
@[reducible] def Surface.StatefulProver.onSecrets (Z : Surface.StatefulProver K P X Y) {S : Type} (e : S → Z.Secrets) : Surface.StatefulProver K P X Y :=
  { Z with Secrets := S, start k x := Z.start k (e x), Admits x := Z.Admits (e x) }
namespace Bridge
variable {Z : Surface.StatefulProver K P X Y} {T : Type} {e : T → Z.Secrets}
theorem after_map {α β : Type} {t} (index : DeterministicAlgorithm K) (c : K → Bounded t α) (f : α → β) :
    Surface.afterIndexer index (fun k => Proofs.Games2.mapB f (c k)) = Prod.map id f <$> Surface.afterIndexer index c := by
  simp only [Surface.afterIndexer, map_bind, Proofs.Games2.mapB, bind_map_left, map_pure]; rfl
theorem zk_onSecrets {index S ζ} (h : Z.IsZeroKnowledge index S ζ) : (Z.onSecrets e).IsZeroKnowledge index S ζ := fun t t' k A => by
  have := h t t' k ⟨A.State, fun k => Proofs.Games2.mapB (Prod.map e id) (A.firstStage k), A.secondStage⟩
  simp only [Surface.StatefulProver.realGame, after_map, bind_map_left] at this ⊢
  exact this
theorem zk_ofSecrets (s : Z.Secrets → T) (es : ∀ x, e (s x) = x) {index S ζ} (h : (Z.onSecrets e).IsZeroKnowledge index S ζ) : Z.IsZeroKnowledge index S ζ := by
  have : (Z.onSecrets e).onSecrets s = Z := by cases Z; simp only [Surface.StatefulProver.onSecrets, es]
  exact this ▸ zk_onSecrets h
theorem runs_onSecrets (hash keys x) : (Z.onSecrets e).possibleRuns hash keys x = Z.possibleRuns hash keys (e x) :=
  Set.ext fun (p, l) => exists_congr fun s => show (Z.onSecrets e).Reaches hash keys x p l s ↔ Z.Reaches hash keys (e x) p l s from by
    constructor <;> intro r
    · change (Z.onSecrets e).State at s
      induction r with
      | start s a => exact Surface.StatefulProver.Reaches.start (Z := Z) s a
      | step _ _ _ _ _ _ _ a b ih => exact Surface.StatefulProver.Reaches.step (Z := Z) _ _ _ _ _ _ ih a b
    · change Z.State at s
      induction r with
      | start s a => exact Surface.StatefulProver.Reaches.start (Z := Z.onSecrets e) s a
      | step _ _ _ _ _ _ _ a b ih => exact Surface.StatefulProver.Reaches.step (Z := Z.onSecrets e) _ _ _ _ _ _ ih a b
/-- Errors: the step bound goes into the error, and back. -/
theorem upTo_in {K₀} {Z : StatefulProver K₀ P X Y} {index : DeterministicAlgorithm K} {index₀} {f : K → K₀} {g : K₀ → K} (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index) {S} {N : ℕ} {ε}
    (h : Z.IsZeroKnowledge index₀ S N (upTo64 ε)) : (Z.pull f).IsZeroKnowledge index (S.pull f) (Surface.errorUpTo N ε) :=
  zk_mono (zk_pull gf e h) fun a b k => by
    unfold Surface.errorUpTo upTo64; by_cases u : k ≤ N <;> by_cases v : a + b ≤ 2 ^ 64 <;> simp [u, v]
theorem upTo_all {K₀} {Z : StatefulProver K₀ P X Y} {index : DeterministicAlgorithm K} {index₀} {f : K → K₀} {g : K₀ → K} (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index) {S} {ε}
    (h : ∀ N, Z.IsZeroKnowledge index₀ S N (upTo64 ε)) : (Z.pull f).IsZeroKnowledge index (S.pull f) (Surface.errorUpTo ⊤ ε) :=
  zk_mono (zk_pull_all gf e h) fun a b k => by simp [Surface.errorUpTo, upTo64]
theorem upTo_out {K₀} {Z : StatefulProver K₀ P X Y} {index : DeterministicAlgorithm K} {index₀} {f : K → K₀} {g : K₀ → K} (gf : ∀ k, g (f k) = k) (e : index₀ = (some ∘ f) <$> index) {S} {N : ℕ} {M : ℕ∞} {ε}
    (h : (Z.pull f).IsZeroKnowledge index S (Surface.errorUpTo M ε)) (le : N ≤ M) : Z.IsZeroKnowledge index₀ (S.pull g) N (upTo64 ε) := fun a b k A =>
  (zk_push gf e h N a b k A).trans_eq (by
    have : ((min k N : ℕ) : ℕ∞) ≤ M := le_trans (by exact_mod_cast min_le_right ..) le
    simp only [Surface.errorUpTo, upTo64, this, and_true])
end Bridge
end

namespace Bridge
variable {P : HolographicProtocol}
theorem start_eq (H : HonestProvers P) (j x f) : (H.slim j).start₁ x f = H.startBatchProver x f := rfl
theorem batchProver_prove (IsValid IsValid') (H : HonestProvers P) (j b b' secrets keys) :
    (P.slim.batchProver₁ IsValid (H.slim j) b).prove keys = (P.batchProver IsValid' H b' secrets).prove (oldKeys keys) := by
  funext ⟨x, ⟨ρ, salts⟩, ρ', outputs, published⟩ step requests
  rcases step with _ | ⟨p, disclosed⟩; · rfl
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun (_, _) => ?_
  simp only [List.unzip_eq_map, List.map_map]; rfl
theorem batchProver_admits (IsValid) (H : HonestProvers P) (j b) (secrets : Set P.Secrets) (x : secrets) :
    (P.slim.batchProver₁ IsValid (H.slim j) b).Admits x.1 = (P.batchProver IsValid H b.chosen secrets).Admits x := by
  funext earlier step requests
  simp only [Surface.HolographicIOP.batchProver₁, HolographicProtocol.batchProver, admits_eq, List.map_map]; rfl
/-- On a set of secrets. -/
theorem batchProver_on (IsValid) (H : HonestProvers P) (j b) (secrets : Set P.Secrets) :
    (P.slim.batchProver₁ IsValid (H.slim j) b).onSecrets (Subtype.val : secrets → _) = (P.batchProver IsValid H b.chosen secrets).pull oldKeys := by
  unfold Surface.StatefulProver.onSecrets StatefulProver.pull
  congr 1
  · exact funext (batchProver_prove IsValid IsValid H j b b.chosen secrets)
  · exact funext (batchProver_admits _ _ _ _ _)
theorem batchProver_eq (IsValid) (H : HonestProvers P) (j b) :
    P.slim.batchProver₁ IsValid (H.slim j) b = ((P.batchProver IsValid H b.chosen .univ).pull oldKeys).onSecrets fun x => ⟨x, trivial⟩ := by
  unfold Surface.StatefulProver.onSecrets StatefulProver.pull
  show Surface.StatefulProver.mk .. = _
  congr 1
  · exact funext (batchProver_prove IsValid IsValid H j b b.chosen .univ)
  · exact funext fun x => batchProver_admits _ _ j _ .univ ⟨x, trivial⟩
theorem checkPublished_eq (C C' strings) : P.slim.checkPublished₁ C C' strings = P.checkPublished (C, C') strings := by
  unfold HolographicProtocol.checkPublished Surface.HolographicIOP.checkPublished₁
  simp only [checkStrings_as (r := .weights), checkStrings_as (r := .safeguard), bind_assoc]; rfl
theorem decides_void {α} (c : Check α) (h) : (decides (c >>= fun _ => pure ())).evaluate h = (decides c).evaluate h := by
  simp only [decides, evaluate_workRuled, OptionT.run_bind, Option.elimM, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  cases c.run.evaluate _ <;> rfl
theorem disclosedPass_iff {x hash keys published steps} : P.slim.DisclosedPass₁ x hash keys published steps ↔
    P.DisclosedPass x hash (oldKeys keys).commitKeys (oldKeys keys).indexKey { key := published, proofs := steps } := by
  refine and_congr_right' (forall₄_congr fun step strings parts _ => and_congr (Iff.symm (Prod.ext_iff (x := (_, _)) (y := (_, _)))) ?_)
  rcases step with _ | ⟨p, disclosed⟩
  · refine and_congr_right' (and_congr_right' (iff_of_eq (congrArg (· = true) ?_)))
    rw [checkPublished_eq]
    refine (decides_void _ hash).symm.trans (congrArg (fun c => (decides c).evaluate hash) ?_)
    simp only [bind_assoc]
  · refine and_congr_right' (List.forall₂_iff_zip.trans (and_congr_right' ?_)).symm
    simp only [checkAll_eq]
    exact ⟨fun k _ _ _ _ u => k u, fun k _ _ u => k _ _ _ _ u⟩
end Bridge
end Statements
