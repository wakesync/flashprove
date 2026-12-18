-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.MakesKeys
import Proofs.Core.Without
import Proofs.Goals.ArgumentCalls

/-! The calls of the executable verifier and the verifier of the argument. -/

open scoped Classical
namespace Proofs.Calls
open Statements Proofs.Core Proofs.Steps

theorem no_links {π : ProofStrings} (e : π.links = (none, none)) : π.weights.link = none ∧ π.safeguard.link = none :=
  ⟨Option.map_eq_none_iff.1 (congrArg Prod.fst e), Option.map_eq_none_iff.1 (congrArg Prod.snd e)⟩

variable {D R} {I : KeyedIOP D} {read : RelationReader R} {spec sep} {x : DomainSeparators} {p : I.iop.BatchLayout} {C} {π : ProofStrings} {opening h}
/-- The strings with the published commit keys. -/
abbrev keyed (I : KeyedIOP D) (p : I.iop.BatchLayout) (π : ProofStrings) : ProofStrings := { π with weights.key := I.commitKey p false, safeguard.key := I.commitKey p true }

theorem all_iff (e : π.links = (none, none)) (r) : let P := I.iop.under x
    (decides (P.checkAll C π.safeguardCommitment (read.request r) (p, I.key p, keyed I p π) opening)).evaluate h = true ↔
      ((P.keyPasses p (I.key p)).evaluate h ∧ (P.weights.keyPasses (I.commitKey p false)).evaluate h ∧ (P.safeguard.keyPasses (I.commitKey p true)).evaluate h) ∧
      (I.inputsOfCall read spec sep x p C π opening).Accepted r h := by
  obtain ⟨a, b⟩ := no_links e
  refine (checkAll_steps (files := keyed I p π)).trans ?_
  simp only [a, b, Option.getD_none, Option.not_mem_none, false_imp_iff, implies_true, and_true]
  exact ⟨fun ⟨k, ⟨u, v⟩, ⟨y, z⟩, w⟩ => ⟨⟨k, u, y⟩, v, z, w⟩, fun ⟨⟨k, u, y⟩, v, z, w⟩ => ⟨k, ⟨u, v⟩, ⟨y, z⟩, w⟩⟩

theorem commits_of (yes : ((I.iop.under x).checkPublished (C, π.safeguardCommitment) (keyed I p π)).evaluate h = true) :
    let y := I.inputsOfCall read spec sep x p C π opening; let A := I.compiled read spec sep
    (A.model.verify y.modelKey y.model y.modelProof).evaluate h ∧ (A.constraints.verify y.constraintsKey y.constraints y.constraintsProof).evaluate h := by
  rw [HolographicProtocol.checkPublished, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind] at yes
  replace yes : (Check.at (ruledHash h) _).isSome := yes
  simp only [Check.at_bind, Check.at_liftM, Check.at_monadLift, Option.bind_some, checkFiles_eq] at yes
  split at yes; swap; · cases yes
  rename_i u; refine ⟨verify_split_iff.2 u.2.1, ?_⟩
  obtain ⟨_, yes⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨_, -, yes⟩ := Option.bind_eq_some_iff.1 yes
  exact verify_split_iff.2 (Option.ite_none_right_eq_some.1 yes).1.2.1

theorem answer_iff {i bytes} (m : p ∈ I.batchLayout i bytes) (e : π.links = (none, none)) (r) : let P := I.iop.under x; let h := blake2bHash
    (I.under x).answer i bytes C π [(read.request r, π.slotString, opening)] = [true] ↔
      ((P.keyPasses p (I.key p)).evaluate h ∧ (P.weights.keyPasses (I.commitKey p false)).evaluate h ∧ (P.safeguard.keyPasses (I.commitKey p true)).evaluate h) ∧
      (I.inputsOfCall read spec sep x p C π opening).Accepted r h := by
  refine List.singleton_inj.trans (.trans ?_ (all_iff e r))
  unfold KeyedIOP.passes
  dsimp only
  rw [show (I.under x).batchLayout i bytes = some p from m]; rfl

attribute [local irreducible] Statements.translate makeSeparators runVerifier publishedSeparators shapesOf KeyedIOP.answer VerifierInputs.Accepted KeyedIOP.inputsOfCall in
theorem _root_.Proved.executableRunsFlashProve : delta% Statements.Goal.executableRunsFlashProve := by
  intro pp build logging T I i lt bytes p m C π e r opening inputs
  let given : SeparatedParameters flashProveChecker flashProveTranslator := ⟨pp, publishedSeparators pp.description⟩
  have keys := ((Proved.indexerMakesKeys given).2.1.2 p).2
  refine (iff_of_eq (congrArg (· = _) (Proved.executableIsTheVerifier given build logging ⟨i, lt⟩ bytes C π _))).trans ?_
  exact (answer_iff (R := Statements.specRelation) (I := I) (x := publishedSeparators pp.description) (read := ⟨_, fun G => ⟨T.read.constraints pp.spec.resolvedText G, []⟩, encode pp.spec.resolvedText⟩) m e r).trans
    (and_iff_right ⟨keys _ (.head _), keys _ (.tail _ (.head _)), keys _ (.tail _ (.tail _ (.head _)))⟩)

section
variable {K L : ValidityChecker} {T : Translator K} {U : Translator L}
attribute [local irreducible] HolographicProtocol.verifyRequest HolographicProtocol.checkAll HolographicProtocol.checkPublished Encoding.verify decides SpecOnTensors.Takes SpecOnTensors.judgeRequest judgeText
  SeparatedParameters.separatorsPass KL.Eval.inOrder KL.Eval.withOuterFlag HolographicProtocol.makeKeys

/-- What a shown bit gives in the argument for the judge. -/
def Gave {pp : Statements.PublicParameters L} (y : VerifierInputs (judgeArgument U pp)) (text : List Token) (bit : Bool) (h : Hash) : Prop := let A := judgeArgument U pp
  ((A.model.verify y.modelKey y.model y.modelProof).evaluate h ∧ (A.constraints.verify y.constraintsKey y.constraints y.constraintsProof).evaluate h) ∧
  if (pp.spec.onTensors U.read).Takes text then (A.verify y.key y.model y.constraints (text, bit) y.proof).evaluate h = true else bit = true

theorem gave {pp : Statements.PublicParameters L} {D π bits opening opening' batch client x p text bit} (e : ProofStrings.links π = (none, none)) (few : bits < 2) {bits'} :
    let given : SeparatedParameters L U := ⟨pp, x⟩; let I := U.translate pp.description
    (¬ given.onTensors.Takes text ∨ (batch, bits', client, opening') = (π.batch, bits, π.slotString, opening)) →
    (AnyProof.showsBit ⟨given, given.onTensors.judgeRequest text bits', (p, I.key p, keyed I p { π with batch, slotString := client }), opening'⟩ D π.safeguardCommitment text bit).evaluate h = true →
    Gave (pp := pp) (I.inputsOfCall _ _ _ x p D π opening) text bit h := by
  intro given I origin shows
  unfold AnyProof.showsBit at shows
  dsimp only at shows
  split at shows; swap; · cases shows
  split at shows <;> rename_i takes
  · rw [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_bind] at shows
    obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 shows
    exact ⟨commits_of (π := { π with batch, slotString := client }) (opening := opening) v, (if_neg takes).mpr (Bool.and_eq_true_iff.1 u).1⟩
  replace takes := not_not.1 takes
  cases origin.resolve_left (· takes)
  rw [DeterministicAlgorithm.evaluate_bind] at shows
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 shows
  replace u := (Bool.and_eq_true_iff.1 u).1
  unfold AnyProof.accepted at u; dsimp only at u
  rw [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_bind] at u
  have is : bits = bit.toNat := by
    have : bit = bits.testBit 0 := by have := of_decide_eq_true v; unfold SpecOnTensors.judgeRequest at this; exact this
    rw [this]; interval_cases bits <;> rfl
  subst is
  obtain ⟨-, u, v, w⟩ := (all_iff (I := I) (read := ⟨U.read.model pp.spec.resolvedText, U.read.judge pp.spec.toSpec, fun (text, bit) => (pp.spec.onTensors U.read).judgeRequest text bit.toNat⟩)
    (R := ⟨Unit, _, _, List Token × Bool, ⊤, ⊤, ⊤⟩) (spec := ()) (sep := some <$> U.separators pp.description) e (text, bit)).1 (Bool.and_eq_true_iff.1 u).2
  exact ⟨⟨u, v⟩, (if_pos takes).mpr w⟩

theorem joined {pp : JudgedParameters K L} {r : Statements.Request} {inputs : VerifierInputs (Statements.flashProveArgument T pp.served)} {y : VerifierInputs (judgeArgument U pp.judge)}
    (yes : inputs.Accepted (pp.split r).1 h) (k : Gave y (pp.split r).2.1 (pp.split r).2.2 h)
    (order : r.2 = KL.Eval.inOrder pp.served.spec.toSpec (KL.Eval.withOuterFlag pp.served.spec.toSpec ⊥ ((pp.split r).1.2 ++ [(pp.name, (pp.split r).2.2)]))) :
    (inputs.withJudge y).Accepted r h := by
  obtain ⟨a, b, c⟩ := yes
  obtain ⟨⟨u, v⟩, k⟩ := k
  refine ⟨a, ?_, ?_⟩
  · simp only [judgedArgument, VerifierInputs.withJudge, DeterministicAlgorithm.evaluate_bind, b, u, v]; rfl
  simp only [judgedArgument, VerifierInputs.withJudge, DeterministicAlgorithm.evaluate_bind, c, ← order]
  split at k <;> rename_i takes
  · simp only [if_pos takes, DeterministicAlgorithm.evaluate_bind, Option.elim_some, k]; simp
  · simp only [if_neg takes, DeterministicAlgorithm.evaluate_bind, k]; simp
end

/-- What the theorem on the judge's calls says of a returned bit. -/
def JudgeBits : Prop := ∀ (judge : SeparatedParameters judgeModelChecker judgeModelTranslator) (s : Statements.Spec) name build logging D published batches requests,
  ∀ answers ∈ runJudge s.toSpec judge.description build logging name D published batches requests, ∃ J, judge.spec.judging = some (name, J) ∧
    let textOf := judgeText s J; let I := judge.published.translated
    ∀ number r bit, ((number, r), some bit) ∈ requests.zip answers → ∃ batch bits client opening,
      (¬ judge.onTensors.Takes (textOf r) ∨ ∃ lines, (batch, lines) ∈ batches ∧ (number, bits, client, opening) ∈ lines) ∧
      ∀ p, (AnyProof.showsBit ⟨judge.published, judge.onTensors.judgeRequest (textOf r) bits,
        (p, I.key p, { published with batch, slotString := client, weights.key := I.commitKey p false, safeguard.key := I.commitKey p true }), opening⟩ D published.safeguardCommitment (textOf r) bit).evaluate blake2bHash = true

attribute [local irreducible] Statements.translate runJudge AnyProof.showsBit VerifierInputs.Accepted KeyedIOP.inputsOfCall judgeText makeJudgeSeparators makeSeparators in
theorem judged_of (calls : JudgeBits) : delta% Statements.Goal.executableRunsJudgedArgument := by
  intro pp request T s
  suffices ∀ inputs : VerifierInputs (Statements.flashProveArgument T pp.served), inputs.Accepted (pp.split request).1 blake2bHash → ∀ build logging D (π : ProofStrings), π.links = (none, none) →
      ∀ bits < 2, ∀ number opening, runJudge s pp.judge.description build logging pp.name D π [(π.batch, [(number, bits, π.slotString, opening)])]
        [(number, request.toRequest)] = some [some (pp.split request).2.2] →
      request.bits = KL.Eval.inOrder s (KL.Eval.withOuterFlag s ⊥ ((pp.split request).1.2 ++ [(pp.name, (pp.split request).2.2)])) →
      ∀ p, (inputs.withJudge (U := judgeModelTranslator) ((judgeModelTranslator.translate pp.judge.description).inputsOfCall _ _ _ (judgeModelChecker.publishedSeparators pp.judge.description) p D π opening)).Accepted request blake2bHash from this
  intro inputs yes build logging D π e bits few number opening ran order p
  obtain ⟨J, is, shown⟩ := calls ⟨pp.judge, judgeModelChecker.publishedSeparators pp.judge.description⟩ pp.served.spec _ build logging D π _ _ _ ran
  obtain rfl : pp.item = J := (Prod.mk.inj (Option.some.inj (pp.isJudged.2.1.1.symm.trans is))).2
  obtain ⟨batch, bits', client, opening', origin, shows⟩ := shown number _ _ (.head _)
  have text : judgeText pp.served.spec pp.item request.toRequest = (pp.split request).2.1 := rfl
  refine joined yes ?_ order
  rw [← text]
  refine gave (U := judgeModelTranslator) (pp := pp.judge) (batch := batch) (client := client) (bits' := bits') (opening' := opening') e few (origin.imp_right fun ⟨_, a, b⟩ => ?_) (shows p)
  cases List.mem_singleton.1 a; cases List.mem_singleton.1 b; rfl

end Proofs.Calls
