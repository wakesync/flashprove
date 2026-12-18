-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FamilyOfChecker
import Proofs.Earlier.Attacks
import Proofs.Earlier.Core
import Proofs.Earlier.Judges
import Proofs.Earlier.Sites
import Proofs.Family.Across

/-! Each structure over the family of a checker and a translator has the data of the structure over these two, and each notion carries over. -/

noncomputable section
open scoped Classical ENNReal
set_option smartUnfolding false
namespace Statements
open Proofs.Family
variable {K L' : ValidityChecker} {T : Translator K} {J : Translator L'} {L : SameWeightsChecker K} {U : SameWeightsTranslator L}

abbrev ProtocolFamily.WithProver.old (pp : T.family.WithProver) : ProverParameters K := ⟨pp.name, pp.prover, pp.bound, pp.hasBound⟩
abbrev ProtocolFamily.SeparatedWithProver.old (pp : T.family.SeparatedWithProver) : SeparatedProverParameters K T := ⟨pp.toSeparated.parameters, pp.prover, pp.bound, pp.hasBound⟩
abbrev SharingRule.CoCommitted.old (z : T.sharing.CoCommitted) : SharedParameters K T :=
  ⟨z.last, fun i => (z.member i).parameters, by have := z.passes; simp only [List.map_ofFn] at this; exact this, z.oneLabel⟩
abbrev ProtocolFamily.AnyProof.old (π : T.family.AnyProof) : Statements.AnyProof T := ⟨π.1.parameters, π.2⟩
abbrev SameWeightsFamily.Separated.old (pp : (U.family T).Separated) : SameWeightsParameters T U :=
  ⟨pp.toServed.parameters, pp.sameWeights.val.1, pp.sameWeights.val.2, pp.sameWeights.property, pp.referenceSeparators⟩
abbrev SameWeightsFamily.SeparatedWithProver.old (pp : (U.family T).SeparatedWithProver) : SameWeightsProverParameters T U :=
  ⟨pp.toSeparated.old, pp.prover, pp.hasBound, pp.proofs, pp.hasProofs⟩
abbrev SameWeightsFamily.AnyProof.old (π : (U.family T).AnyProof) : AnySameWeightsProof T U := ⟨π.1.old, π.2⟩
abbrev JudgedPair.old (pp : JudgedPair T.family J.family) : JudgedParameters K L' := ⟨pp.served, pp.judge, pp.name, pp.item, pp.isJudged⟩
abbrev JudgedPair.WithProvers.old (pp : JudgedPair.WithProvers T.sharing J.family) : JudgedProverParameters K L' :=
  ⟨pp.toJudgedPair.old, pp.servedProver, pp.judgeProver, pp.servedBound, pp.judgeBound, pp.haveBounds, pp.tailsSuffice⟩
abbrev SeparatedParameters.new (pp : SeparatedParameters K T) : T.family.Separated := ⟨pp.toPublicParameters, pp.separators⟩

theorem SeparatedParameters.HasSecrets.new {pp : T.family.Separated} (k : pp.parameters.HasSecrets) : pp.HasSecrets := ⟨k.1, k.2, k.3⟩

theorem BindsOpenings.new {E} {Secret : SeparatedParameters K T → Type} {S : ∀ pp, Encoding (Secret pp)} {g tensors ε} (k : BindsOpenings T E S g tensors ε) :
    T.family.BindsOpenings E (fun pp => S pp.parameters) g (fun pp => tensors pp.parameters) ε := fun n n' c => by
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (k n n' (mapped (fun x => (x.1, mapped (fun y => ⟨y.1.parameters, y.2⟩) x.2)) c))
  rw [start_map]
  congr 1; funext ⟨⟨C, a⟩, Q⟩
  simp only [mapped, bind_map_left]

theorem SoundForAnyProofs.new {Holds E E' ε} (k : SoundForAnyProofs T Holds E E' ε) : T.family.SoundForAnyProofs Holds E E' ε :=
  fun l => repeatedly' ProtocolFamily.AnyProof.old (k l) (fun ⟨_, _⟩ ⟨_, _, _, _⟩ => rfl) fun ⟨_, _⟩ _ ⟨_, _, _, _⟩ => rfl

theorem BindsAndIsSound.new {E E'} (k : BindsAndIsSound T E E') : T.family.BindsAndIsSound E E' :=
  ⟨⟨rarely ProtocolFamily.Separated.parameters k.1.1, rarely ProtocolFamily.Separated.parameters k.1.2⟩, k.2.1.new, k.2.2.1.new, k.2.2.2.1.new, k.2.2.2.2⟩

theorem SoundForReference.new {E E' X ε} (k : SoundForReference T U E E' X ε) : (U.family T).SoundForReference E E' X ε := fun n n' m l j c => by
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (k n n' m l j (mapped (fun x => (x.1, fun i => (x.2.1 i).old, sent (fun y => (y.1, y.2.old)) x.2.2)) c))
  rw [start_map]
  congr 1; funext ⟨⟨⟨M, C, named⟩, comparisons, a⟩, Q⟩
  simp only [sent, run_sending, bind_map_left]
  congr 1; funext tied; congr 1; funext run; congr 1
  refine propext ⟨fun ⟨Q', p, q, i, t, π, h, w⟩ => ⟨Q', p, q, i, t, π.old, List.mem_map_of_mem h, w⟩, fun ⟨Q', p, q, i, t, π, h, w⟩ => ?_⟩
  obtain ⟨⟨⟨i, π⟩, b⟩, h', e⟩ := List.mem_map.1 h
  cases e; exact ⟨Q', p, q, i, t, π, h', w⟩

theorem SoundForCommitmentsAtAnyTime.new {X E' ε} (k : SoundForCommitmentsAtAnyTime T U X E' ε) : (U.family T).SoundForCommitmentsAtAnyTime X E' ε := fun n n' m l c => by
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (k n n' m l (mapped (fun x => (x.1, sent (fun y => (y.1, y.2.map (·.old) (·.old))) x.2)) c))
  rw [start_map]
  congr 1; funext ⟨⟨⟨M, named⟩, a⟩, Q⟩
  simp only [sent, run_sending, bind_map_left]
  congr 1
  · congr 1; funext ⟨C, x⟩; cases x <;> rfl
  funext run; congr 1
  refine propext (forall₂_congr fun W G => imp_congr_right fun _ => exists_congr fun C => or_congr ?_ ?_) <;>
    refine ⟨fun ⟨π, h, w⟩ => ⟨π.old, List.mem_map_of_mem h, w⟩, fun ⟨π, h, w⟩ => ?_⟩ <;>
    obtain ⟨⟨⟨C, π | π⟩, b⟩, h', e⟩ := List.mem_map.1 h <;> cases e <;> exact ⟨π, h', w⟩

theorem CachingVerifier.Gives.new {S : CachingVerifier K} {pp : T.family.Separated} {i o B e} (k : S.Gives pp.parameters i o B e) : S.onFiles.Gives pp.name.description pp i o B e := k

theorem accepted_old (π : T.family.AnyProof) (C) : π.accepted C = π.old.accepted C := by obtain ⟨_, _, _, _⟩ := π; rfl
theorem shows_old (π : T.family.AnyProof) (D D' text bit) : π.showsBit D D' text bit = π.old.showsBit D D' text bit := by obtain ⟨_, _, ⟨_, _, _⟩, _⟩ := π; rfl

end Statements
