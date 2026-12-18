-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Not claimed; tied by no check. Face/Final/DerivedSeedsLaw.lean: **at any service with counted questions, draws that are hashed from secret roots, along a forest of any depth, give views near those of fresh draws**; one root for the whole tape is a case. Words: Face/DerivedSeeds, DerivedSeedsRules.
LIMITS, first. (1) **That a program derives so is shown by nothing here.** A protocol may have many roots (setups, files, batches, places), not one; no protocol's derivation is typed here as a Derivation, and the examples are made up. The law's second form counts kept values in the place of the nodes' hashes.
(2) **Premises**: the service's questions are bounded (AsksAtMost); an input tells parent and label (tells); Keeps, which is asked of ALL notes within the numbers of batches and asks, also of calls, answers and draws that never come. A rule that leaves every draw fresh keeps it too. Labels that are apart only by a digest, a draw or a client's number don't keep it; questions, and in the second form kept values, for each draw or request need a cap; a rule with counters or reads of a fixed width keeps it only if it widens, as the examples do, or turns to fresh draws past a cap, and then it isn't OneRoot.
(3) **Roots are fresh, uniform and secret, and kept values go into inputs of nodes alone**, by definition. A root or inner node that is shown, handed on, stored by a digest, shared by two services or used again after a restart, a retry or a take-up is outside; so is what the loss of one root opens. A leaf is hashed when its draw comes and read modulo the range; leaves that feed no draw or several, draws that are refused and repeated, and provers that hash a node again are not typed.
(4) One service in the game of Face/Service, over a drawn hash function: not at BLAKE2b, a fixed string or hashed noise, and no game with shares, turns, posts or lives. The derived service's own questions aren't counted, so it isn't set beside others or derived twice. Upper bounds that charge every question, the service's own too; that a short root shows is proved only for 0 bits, and no control bears on order, tells, bias or counts. Middle terms in proofs alone (FaceProof/Derived); no simulator or leak is new. Definitions, not programs.
-/
import FaceProof.Derived.Rules
import Lean

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference
variable {I : Interface} (service : Service I) (D : Derivation I.Call) {limits : Limits I.Mode} {start batch part : ℕ}

/-- **1. The law.** At a service with counted questions, the views with derived and with fresh draws are within the price and the bias: all questions over 2^min(root bits, 256) where no label is used twice; else (questions + roots + inner nodes) times (roots / 2^root bits + inner nodes / 2^256). -/
theorem derivedDrawsAreNear (few : service.AsksAtMost start batch part) {labelQueries : ℕ} {bias : ℝ≥0∞} : let queries := limits.queries + start + limits.batches * batch + limits.parts * part + labelQueries
    (D.Keeps limits LabelsApart labelQueries bias → NearViews (service.derived D) service limits (queries / 2 ^ min D.rootBits 256 + bias)) ∧
    ∀ roots inner, D.Keeps limits (SiblingsApart roots inner) labelQueries bias → NearViews (service.derived D) service limits ((queries + roots + inner : ℕ) * (roots / 2 ^ D.rootBits + inner / 2 ^ 256) + bias) :=
  ⟨fun keeps => Derived.nearViews few keeps fun _ _ => Derived.apart_le D, fun _ _ keeps => Derived.nearViews few keeps fun _ _ => Derived.shared_le D⟩

/-- **2. With a price for either form**: near views, and zero knowledge by the same simulator and leak at the error plus the price. -/
theorem derivedDrawsHide (few : service.AsksAtMost start batch part) {price : ℝ≥0∞} (costs : D.Costs limits start batch part price) : NearViews (service.derived D) service limits price ∧
    ∀ {AtBatch AtPart : Type} (simulator : ServiceSimulator I AtBatch AtPart) leak error, ZeroKnowledgeBy simulator service leak limits error → ZeroKnowledgeBy simulator (service.derived D) leak limits (error + price) := by
  have near : NearViews (service.derived D) service limits price := fun run => by
    obtain ⟨_, _, ⟨keeps, le⟩ | ⟨_, _, keeps, le⟩⟩ := costs
    exacts [((derivedDrawsAreNear service D few).1 keeps run).trans le, ((derivedDrawsAreNear service D few).2 _ _ keeps run).trans le]
  refine ⟨near, fun _ _ _ hides run => ⟨iSup_le fun event => ?_, (hides run).2⟩⟩
  have a := max_le_iff.1 ((le_iSup _ event).trans (near run))
  have b := max_le_iff.1 ((le_iSup _ event).trans (hides run).1)
  exact max_le (tsub_le_tsub_add_tsub.trans ((add_le_add a.1 b.1).trans_eq (add_comm ..))) (tsub_le_tsub_add_tsub.trans (add_le_add b.2 a.2))

/-- **3. No new view**, under any derivation and hash function; so what holds in every run goes on holding. -/
theorem derivedViewsAreViews : (∀ (run : Run I limits) hash, let views (service : Service I) := ((service.world.experiment run.scheduler run.adversary run.batchCount).run hash).support
    views (service.derived D) ⊆ views service) ∧ ∀ property, HoldsInEveryRun service limits property → HoldsInEveryRun (service.derived D) limits property :=
  ⟨Derived.sameViews service D, fun _ holds run hash view seen => holds run hash view (Derived.sameViews service D run hash seen)⟩

variable (I) (layout : SeedLayout) (name : ℕ ↪ layout.Label)
/-- **5. The first form is met at any depth**: the chain has one root, labels apart and a bias of 2^-256 in all, within any limits; its inner nodes hang one under the other, and any number of them arises. -/
theorem aChainFromOneRoot : let chain := Derivation.chain layout name I.Call
    chain.OneRoot ∧ (∀ limits, chain.Keeps limits LabelsApart 0 (1 / 2 ^ 256)) ∧
    (∀ notes, chain.Writes notes → let steps := notes.filterMap (·.step); ((steps.filter (·.isInner)).filterMap (·.node)).map (·.parent) = (List.range (steps.countP (·.isInner))).reverse) ∧
    ∀ depth, ∃ notes, chain.Writes notes ∧ notes.filterMap (·.called) = [] ∧ (notes.filterMap (·.step)).countP (·.isInner) = depth :=
  ⟨fun _ w => have ⟨_, _, _, d, e, f, _⟩ := Derived.chained w; ⟨e.trans_le (f.elim (fun none => (congrArg _ none).trans_le (Nat.zero_le _)) Eq.le), d⟩,
    fun _ _ w _ _ => have c := Derived.chained w; ⟨c.1.1, c.1.2.2, c.2.2.1.le, le_self_add.trans c.2.1⟩, fun _ w => (Derived.chained w).2.2.2.2.2.2, Derived.deep⟩

end VerifiableInference
