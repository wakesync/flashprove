-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceBeside.lean: short statements beside those for kits, rings and courts under all keys. After KL/FinalKeyedTables, Alike, Pick, Bits and Court. -/
import KL.FinalOnceBegun
import KL.FinalOnceWhole
import KL.FinalOnceCourt
import KL.FinalShapesKits
import KL.FinalRootMore
import KL.FinalKeyedMore
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace Beside
variable {J : Beside}
set_option maxHeartbeats 800000 in
/-- **Routines are tables**, under any bytes and for kits begun at any turn. -/
theorem onceRoutines_areTables (x : J.Secrets) :
    let Alike (routines : Routines x) (tables : J.Tables) := (∀ bytes, routines.besideTagged bytes = taggedBesideUnder tables bytes x) ∧
      routines.onceUnruled = onceKeying x (taggedBesideUnder tables · x) ∧ routines.onceUnruledBegun = onceUnruledBegun tables x
    (∀ routines : Routines x, routines.Fit → ∃ tables, Tied tables x ∧ Alike routines tables) ∧ ∀ tables, Tied tables x → ∃ routines : Routines x, routines.Fit ∧ Alike routines tables := by
  refine ⟨fun routines fit => ⟨_, Proof.tiedAdopting routines fit, (Proof.sameTagged routines · fit), congrArg (onceKeying x) (funext (Proof.sameTagged routines · fit)), Proof.onceBegunAdopting routines fit⟩, fun tables tied => ?_⟩
  let routines : Routines x := fun i => ⟨(tables i).1.1, (Spun.Meets.at (tables i).2.1 _).less nofun, (tables i).1.2⟩
  have e b : routines.besideTagged b = taggedBesideUnder tables b x :=
    (Proof.taggedByUnder routines b).trans ((congrArg Prod.fst (Troupe.doings_eq _ _ _ _ _ _ _ _ _ _ _ _ fun _ => rfl)).trans (Proof.taggedOfUnder b _).symm)
  exact ⟨routines, fun i => ⟨(tables i).2.2 _ _, tied i⟩, e, congrArg (onceKeying x) (funext e),
    (Proof.onceBegunBy routines).trans ((congrArg (Proof.begunFrom x J.masters) (funext fun _ => Troupe.startsOn_eq _ _ _ _ _ _ _ _ fun _ => rfl)).trans (Proof.onceBegunOf _).symm)⟩
/-- With one function the verifier takes proofs of all kits. -/
theorem once_ofOne (function : ∀ kit, Sets.Same J.sets kit 0) (meant) {X : Type} (ask : X → ClientRequest) :
    onceVerifierAs meant ask = fun commitment x proof => (Sets.onceVerify J.sets commitment (ask x).prompt (ask x).output proof).asExperimentStep.toCommitAndProve := by
  funext c x π; exact congrArg (fun v => (DeterministicOracleAlgorithm.asExperimentStep v).toCommitAndProve) (if_pos ((function _).trans (function _).symm))
/-- At 2^22 turns and up to 16 kits: 2^-128 to 112 copies, 2^-125 to 908 and 2^-124 to 1,817. -/
theorem onceError_le [Lifetime] (turns : Lifetime.turns = 2 ^ 22) (kits : J.last ≤ 15) : (J.copies ≤ 112 → J.onceError ≤ 1 / 2 ^ 128) ∧ (J.copies ≤ 908 → J.onceError ≤ 1 / 2 ^ 125) ∧ (J.copies ≤ 1817 → J.onceError ≤ 1 / 2 ^ 124) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals rw [onceError, keyedError, turns]; grw [h, kits]; over_turns
/-- **Kits on one commitment are a ring under all keys too**: the same checks, with more files at the start. -/
theorem isRingOnce (tables : J.Tables) (ties) (x : (J.ring tables ties).circle.Secrets) : let R := J.ring tables ties
    (R.FormedOnce → J.FormedOnce) ∧ R.making = J.making ∧ ∀ hash view, Ring.OnceServed x hash view ↔
      OnceServed x.own hash { view with published := view.published.1.1 } ∧ R.circle.BondsPassOnce hash view.published.1 view.published.2 :=
  ⟨(·.1), rfl, fun _ _ => ⟨fun ⟨⟨⟨a, d⟩, b⟩, c⟩ => ⟨⟨⟨a, d⟩, c⟩, b⟩, fun ⟨⟨⟨a, d⟩, c⟩, b⟩ => ⟨⟨⟨a, d⟩, b⟩, c⟩⟩⟩
end Beside
/-- A judge's part is its own service under all keys, up to the form of its first files. -/
theorem Court.oncePartsAreTheJudges {J : Court} {x : J.Secrets} (j) (routine : Judge.Routine (J.judge j) (J.provider j).plans (x.judge j).2 (x.judge j).1) :
    routine.onceService (J.budget j) = ((Service.after (J.judge j).making fun made => routine.under ((J.judge j).kernel.tagsOf made) (J.budget j)).recast (J.judge j).addingOnceLinked).underRule endRule ∧
    ∀ made : J.Made, Court.stampingAt made (.other j) = (((J.judge j).stampingBy fun g => made (.inr (j, g))).withLinks _).showing (Sum.elim default id) Sum.inr := ⟨rfl, fun _ => rfl⟩
/-- The provider's own rule is a routine, with the provider's tables, under any bytes. -/
theorem Once.ownRoutine_isTheService {setup : Setup} (provider : Provider setup) (safeguard weights bytes trees) : let own := (provider.routine safeguard weights).tables
    provider.taggedUnder bytes own trees = provider.taggedUnder bytes provider.tables trees ∧ provider.renewingUnder bytes own trees = provider.renewingUnder bytes provider.tables trees ∧ provider.standIn.plans = provider.plans :=
  ⟨rfl, rfl, (Final.ownRoutine_isTheService provider safeguard weights).2.2.2.1⟩
end KL.Final
