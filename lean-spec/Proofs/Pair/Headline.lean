-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Pair.Core
import Proofs.Pair.Members
import Proofs.Pair.Seals

open scoped Proofs.Conditions

/-! The theorems of part 1. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Pair
open Statements Proofs.Core

def given [KL.Final.Intake] (pp : Statements.PublicParameters flashProveChecker) : Given := ⟨pp, publishedSeparators pp.description⟩
def proving [KL.Final.Intake] (pp : Statements.ProverParameters flashProveChecker) : Proving := ⟨given pp.toPublicParameters, pp.proverDescription, pp.bound, pp.proverPasses⟩

abbrev readerOf [KL.Final.Intake] (pp : Statements.PublicParameters flashProveChecker) : RelationReader Statements.specRelation := let text := pp.spec.resolvedText
  ⟨tensorReaders.model text, fun G => ⟨tensorReaders.constraints text G, []⟩, encode text⟩

theorem total {D R} (I : KeyedIOP D) (read : RelationReader R) (s) (a : DeterministicAlgorithm DomainSeparators) (h) : ((I.compiled read s (some <$> a)).index.evaluate h).isSome := by
  simp only [KeyedIOP.compiled, DeterministicAlgorithm.evaluate_bind, map_eq_pure_bind, DeterministicAlgorithm.evaluate_pure]; rfl

theorem members [KL.Final.Intake] (pp : Given) : (∀ w, pp.onTensors.IsModel (pp.bare.weights w)) ∧ ∀ g, pp.onTensors.AreConstraints (pp.bare.safeguard g) := by
  obtain ⟨V, c, k⟩ := Core.reads pp
  rw [show pp.bare = _ from c.bare]
  exact ⟨k.model, k.constraints⟩

theorem _root_.Proved.flashProveBindsAndIsSound : delta% Statements.Goal.flashProveBindsAndIsSound :=
  ⟨modelExtractor, safeguardExtractor, bindingAndSound_of (R := Statements.specRelation) given (s := (·.spec.served)) _ _ made_few made_pass (fun pp w => Tie.model_of pp ((members (given pp)).1 w))
    (fun pp g => Tie.constraints_of pp ((members (given pp)).2 g)) Tie.holds_of, Core.flashProveBindsAndIsSound⟩

theorem _root_.Proved.flashProveIsComplete [KL.Final.Intake] : delta% Statements.Goal.flashProveIsComplete := fun pp => by
  obtain ⟨⟨y, m⟩, all⟩ := complete_of (R := Statements.specRelation) (read := readerOf pp.toPublicParameters) (s := pp.spec.served) (sep := some <$> makeSeparators pp.description) (proving pp) (Tie.unwire pp.toPublicParameters) (Tie.valid_of pp.toPublicParameters)
  refine ⟨⟨(index_few (given pp.toPublicParameters) ((made_few pp.toPublicParameters).mono (by norm_num) fun _ => id)).bound, fun h => ?_, served pp⟩, ⟨_, y, m, rfl⟩, ?_⟩
  · exact total ..
  · rintro own _ ⟨y, m, rfl⟩; exact all own y m

theorem derived [KL.Final.Intake] {G : Statements.Generator flashProveChecker} (x : G.Accepted) : x.parameters.proofs ≤ min x.derived.bound.batches (2 ^ 15) := by
  obtain ⟨s, par, k⟩ := x
  obtain ⟨pp, e⟩ := Option.isSome_iff_exists.1 k
  have : Statements.Generator.Accepted.derived ⟨s, par, k⟩ = pp := Option.get_of_eq_some _ e
  rw [this]
  obtain ⟨⟨d, d'⟩, -, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e; split at e; swap; · cases e
  obtain ⟨_, g, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  by_contra no
  rw [guard, if_neg fun k => no k.2.1] at g; cases g

theorem _root_.Proved.flashProveHides [KL.Final.Intake] : delta% Statements.Goal.flashProveHides := by
  intro K T A Hides N
  obtain ⟨S, all⟩ := hides_of (R := Statements.specRelation) proving (s := (·.spec.served)) (readerOf ·.toPublicParameters) (some <$> makeSeparators ·.description) (fun pp => (made_few pp.toPublicParameters).mono (by norm_num) fun _ => id)
    (Tie.unwire ·.toPublicParameters) (Tie.valid_of ·.toPublicParameters)
  refine ⟨⟨fun pp => many (proving pp), S, fun ι x P given => all ι x P _ (fun _ => le_rfl) fun i => let ⟨own, y, m, e⟩ := given i; ⟨own, y, m, e⟩⟩,
    fun G => ⟨fun x => S _, fun ι x P given => all ι (x · |>.derived) P _ (fun i => derived (x i)) fun i => let ⟨own, y, m, e⟩ := given i; ⟨own, y, m, e⟩⟩⟩

end Proofs.Pair
