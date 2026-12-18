-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Alone.Theorems
import Proofs.Extra.EqualExist
import Proofs.Extra.EqualRunWeights

/-! The weights' commitments of both protocols are the same. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Extra.Equal
open Statements Proofs.Front Proofs.Core Proofs.MasterSound Proofs.Steps

theorem opens_iff {Secret} {S : Encoding Secret} {g draw} {t : Secret → Tensors} {k cm W w r h} : (((S.scheme g draw).onTensors t).opens k cm W (w, r)).evaluate h = true ↔
    t w = W ∧ (S.commit g (draw.evaluate (ruledHash h)) w r).evaluate (ruledHash h) = cm.1 := by
  simp only [CommitmentScheme.onTensors, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq,
    Encoding.scheme, decides_iff, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]
  exact and_congr_right' (by simp)

variable {d e V E} (k : Reads d e V E) (x : DomainSeparators) (y : Bytes × Bytes × Bytes)

theorem commit_same (w : V.iop.Weights) (a : E.iop.Weights) (same : w.1 = a.1) (r r' : Padding) (salts s s' h) (u : r s = r' s') :
    ((((interp d e V E).under (joined x y)).iop.weights.commit false s a (r, salts)).evaluate h) =
      (((V.iopWith x).weights.commit false s' w (r', salts)).evaluate h) := by
  obtain ⟨a, _⟩ := a
  obtain rfl : w.1 = a := same
  have one {F : CommitmentFormat} {l p i} (w) (r : Padding) (s) : Encoding.commit { F.encoding with label := l, proofLabel := p, index := i } false s w (r, salts) =
    Encoding.commit { F.encoding with label := l, proofLabel := p, index := i } false [] w (fun _ => r s, salts) := rfl
  refine (congrArg _ (one (F := E.parameters.weights) ..)).trans (.trans ?_ (congrArg _ (one (F := V.format false) ..)).symm)
  rw [u]; rfl

theorem plain (pp : Params) : pp.translatedComparison.iop.indices = [] ∧ pp.translatedComparison.iop.safeguard.index = none ∧ pp.translatedComparison.iop.weights.index = pp.iop.weights.index := by
  obtain ⟨V, E, k, -⟩ := reads pp
  rw [k.comparison, show pp.iop = V.iopWith pp.separators from congrArg (·.iop) (k.chose.interpret _)]
  refine ⟨rfl, ?_, (congrArg (fun F : CommitmentFormat => F.encoding.index.map fun I : PublicIndex => ({ I with label := Option.getD (pp.separators.commitIndexLabels.map Prod.fst) I.label } : PublicIndex)) k.weights).trans rfl⟩
  exact congrArg (Option.map _) (safeguard_both E (meaning E)).1.noIndex

theorem opens_here (pp : Params) (h cm W o) (yes : ((oldArgument pp.toSeparatedParameters).model.opens {} cm W o).evaluate h = true) :
    ∃ o', ((oldSameWeightsArgument pp).model.opens {} cm W o').evaluate h = true := by
  obtain ⟨V, E, k, -⟩ := reads pp
  have a (I : KeyedIOP _) (u : I = (interp pp.description pp.sameWeights V E).under (joined pp.separators pp.referenceSeparators)) (J : KeyedIOP _) (u' : J = Core.interp pp.description V pp.separators) (o) :
      (((J.iop.weights.scheme false J.iop.drawString).onTensors J.weights).opens {} cm W o).evaluate h = true →
      ∃ o', (((I.iop.weights.scheme false I.iop.drawString).onTensors I.weights).opens {} cm W o').evaluate h = true := by
    subst u u'
    obtain ⟨w, r, salts⟩ := o
    intro yes
    obtain ⟨a, b⟩ := opens_iff.1 yes
    let s := (V.iopWith pp.separators).drawString.evaluate (ruledHash h)
    exact ⟨(⟨w.1, trivial⟩, fun _ => r s, salts), opens_iff.2 ⟨a, (commit_same pp.separators pp.referenceSeparators w ⟨w.1, trivial⟩ rfl (fun _ => r s) r salts _ s _ rfl).trans b⟩⟩
  exact a _ k.comparison _ (k.chose.interpret _) o yes

theorem opens_there (pp : ProverParams) (secrets) : ∀ provider ∈ pp.oldProviders secrets, ∀ w m, provider.Holds w m → ∀ hash, ∀ z ∈ ((provider.commitModel {} w).run hash).support, ∃ o,
    ((oldArgument pp.toSeparatedParameters).model.opens {} z.1.1 (provider.model w) o).evaluate hash = true := by
  obtain ⟨V, E, k, -⟩ := reads pp.toSameWeightsParameters
  rintro _ ⟨x, mx, rfl⟩
  suffices ∀ I J, I = (interp pp.description pp.sameWeights V E).under (joined pp.separators pp.referenceSeparators) → J = Core.interp pp.description V pp.separators → ∀ secrets, ∀ x ∈ I.provers pp.proverDescription secrets,
      ∀ y ∈ secrets, ∀ h c salts C, C = (I.iop.weights.commitOutput false false (I.iop.drawString.evaluate (ruledHash h)) y.1 c salts salts).evaluate (ruledHash h) →
        ∃ o, (((J.iop.weights.scheme false J.iop.drawString).onTensors J.weights).opens {} (I.iop.weights.split C.commitment C.proof).1 (I.weights y.1) o).evaluate h = true by
    intro w m held h z mz
    obtain ⟨ρ, -, mz⟩ := Serves.mem_bind.1 mz
    obtain ⟨salts, -, mz⟩ := Serves.mem_bind.1 mz
    obtain ⟨made, mm, mz⟩ := Serves.mem_bind.1 mz
    obtain rfl := Serves.mem_pure.1 mz
    rw [Prover.run_ruled, PMF.mem_support_pure_iff, DeterministicAlgorithm.evaluate_bind] at mm
    exact this _ _ k.comparison (k.chose.interpret _) secrets x mx (w, m) held h _ salts made mm
  rintro _ _ rfl rfl secrets _ ⟨_, ⟨held, setup, passes, weights, σ, σ', -, all, -⟩, -⟩ y m h c salts _ rfl
  obtain ⟨-, same, -⟩ := all y m
  let s := ((interp pp.description pp.sameWeights V E).under (joined pp.separators pp.referenceSeparators)).iop.drawString.evaluate (ruledHash h)
  refine ⟨(weights y.1, fun _ => c.randomness s, salts), opens_iff.2 ⟨congrArg (tensorsOf _) same, ?_⟩⟩
  exact (commit_same pp.separators pp.referenceSeparators (weights y.1) y.1 (Proofs.Setup.arrayOf_injective same) c.randomness _ salts s _ _ rfl).symm.trans (Serves.release_commitment ..).symm

end Proofs.Extra.Equal
