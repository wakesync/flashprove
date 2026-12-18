-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSchemeSetup.lean: the single theorem for one setup, with an indexer that commits to the index. Inputs, planner, rules and relation are those of KL/KeyedSetup. -/
import KL.PathsSchemeWrap
import KL.KeyedSetup
import KL.PathsTight
noncomputable section
namespace KL.Keyed.Indexed.OneSetup
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve.Preprocessing (Named Scheme)
open Keyed.OneSetup (Planner PublicParameters Rules claims)
open Lifetime (turns)
open scoped ENNReal Classical
variable [Lifetime]
variable {pp : PublicParameters}
/-- One index serves all places and classes. -/
def index (passes : pp.Passes) : DeterministicOracleAlgorithm (pp.Key → Paths.Indexed Tag) := (pp.files.sealing.make passes.first).bind fun made => .done fun _ => made
end KL.Keyed.Indexed.OneSetup
namespace KL.Keyed.Indexed
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve.Preprocessing
open Lifetime (turns)
open scoped ENNReal Classical
namespace Proof
section
variable {M Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits} {provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → M × ℕ} {Valid IsVerdict Admits}
/-- Keyed.zeroKnowledge at any number of queries. -/
theorem hiddenUpTo (starts : Starts provider) {budget : LinkBudget} {turns most} {admits : Weights → Safeguard → M → List ClientRequest → Prop} (few : turns ≤ most)
    (takes : ∀ weights safeguard, Takes key Valid Admits (admits weights safeguard) weights) {inner} {tells : Weights → Safeguard → VerifiableInference.Batch M → PMF ((List Bool × List ℕ) × List ℕ)} {error}
    (told : ∀ weights safeguard name request, (relation key Valid IsVerdict Admits).holds name weights safeguard request → Admits (key name).1 [alone (key name).2 request] → ∃ reports,
      tells weights safeguard ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ weights safeguard, ZeroKnowledgeBy (inner.within budget) ((running provider budget weights safeguard).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakWithLinks (tells weights safeguard))) (Limits.withLinks ⟨admits weights safeguard, turns, most, most⟩) error) :
    ZeroKnowledge (relation key Valid IsVerdict Admits).withLinks (Keyed.linking modes part Fits provider key).argument (renewing budget.links budget.batches turns) (Keyed.simulator modes part Fits provider key inner turns).linked
      fun queries => if queries ≤ most then error else 1 := by
  intro weights safeguard t V Z fair bound
  refine ⟨?_, Keyed.Proof.Hides.consistent V Z⟩
  by_cases le : t ≤ most
  · exact (Keyed.Proof.Hides.near V Z fair starts (takes weights safeguard) (told weights safeguard) few le bound (hides weights safeguard)).trans (if_pos le).ge
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
end
theorem few_map {α β : Type} {x : DeterministicOracleAlgorithm α} {n} (g : α → β) (few : FewAlg x n Any) : FewAlg (x.bind fun a => .done (g a)) n Any := FewAlg.bind few (fun _ _ => trivial) le_rfl
/-- All queries that the service meets. -/
abbrev most [Lifetime] : ℕ := 2 ^ 65 + turns * 2 ^ 50
section
variable {files : PublicFiles} (formed : files.Formed) (yes : files.kernel.passes)
include formed
theorem fewIndex (places) : FewAlg (files.sealing.make places) (files.kernel.index.pieces.length + 41 * files.kernel.indexSizes.1 + 4) Any := by
  obtain ⟨-, le, -⟩ := Guarded.Formed.positive formed
  refine Counted.step (m := DeterministicOracleAlgorithm) (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => Counted.step (a := files.kernel.indexSizes.1 * 41) (build_few (one := indexShape files.kernel.indexSizes.1 files.kernel.indexSizes.2.2) ⟨Nat.clog_le_of_le_pow le, nofun⟩ rfl _) (fun _ _ => ?_) ?_) (by omega)
  · refine Counted.step (a := 2) (P := Any) (Counted.step (few_chain ..) (fun _ _ => few_cell _ _) (by omega)) (fun _ _ => Counted.step (a := 2) (P := Any) (Counted.step (few_hash _) (fun _ _ => few_hash _) (by omega)) (fun _ _ => done trivial) ?_) ?_ <;> omega
  · omega
include yes
theorem fewPaste (calls : files.kernel.calls ≤ 2 ^ 48) (mode sealed cs one kept word tree) : FewAlg ((files.sealing.key mode sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any := by
  obtain ⟨a, n, le, light, -, small, y⟩ := Guarded.Formed.few_parts formed files.schedules.describe.length files.indexFrame files.kernel.bareKinds id yes mode sealed
  refine FewAlg.bind (a := n + 2 ^ 47) (P := Any) ((Paths.few_by light (c := 2 ^ 47) (fun s o d d' t roots k => ?_) ..).mono (fun _ _ => trivial) (Nat.add_le_add_right (Nat.sub_le ..) _)) (fun _ _ => trivial) (by omega)
  obtain ⟨v, _, _, e, z⟩ := y s o d d'
  exact e ▸ Paths.few_recode (fun _ => done trivial) z k
end
theorem shortIndex (setup : Setup) (formed : setup.Formed) (places) : FewAlg (setup.sealing.make places) (2 ^ 49) Any := (fewIndex formed places).mono (fun _ => id) (by
  have := (Guarded.Formed.positive formed).2.1; have := setup.kernel.index.length_pieces; have : _ + 2 * setup.kernel.index.counts.sum ≤ 2 ^ 48 := (Final.Proof.checked setup.accepted).2.1; omega)
theorem fewPasted {M Mode Tag W S : Type} {modes : Modes M W S ℕ} {place : Mode × Tag → M} {X : Paths.Sealing (paired modes place)} {part : Committed modes.Name S} {n}
    (few : ∀ mode sealed cs one kept word tree, FewAlg ((X.key mode sealed).paste cs one kept word tree) n Any) (mode made model safeguard proof) : FewAlg (pasted X part mode made model safeguard proof) (4 + n) Any :=
  have keep {A} (p : Committed modes.Name A) c f : FewAlg (p.keep c f) 2 Any := FewAlg.bind (few_hash _) (fun _ _ => few_digest _) (by omega)
  FewAlg.bind (a := 4) (P := Any) (FewAlg.bind (keep ..) (fun _ _ => FewAlg.bind (keep ..) (fun _ _ => trivial) le_rfl) (by omega)) (fun _ _ => FewAlg.bind (few ..) (fun _ _ => trivial) (by omega)) (by omega)
end Proof

namespace OneSetup
open Keyed.OneSetup (Planner PublicParameters Rules claims)
open Keyed.OneSetup.Proof Final.Proof
variable [Lifetime] {pp : PublicParameters}
namespace Proof
variable {passes : pp.Passes} (rule : Keyed.OneSetup.Rule passes)
abbrev names (pp : PublicParameters) (name : pp.Key × Tag) : (pp.files.Places × Tag) × ℕ := (((pp.key name.1).1, name.2), (pp.key name.1).2)
theorem takes (weights) : Takes (names pp) (fun _ => pp.files.ValidOutput) (pp.files.Admitted ·.1) (pp.files.Admitted ·.1) weights := fun _ _ _ => id
variable (formed : pp.files.Formed)
include formed
omit rule
theorem honest (h) (name : pp.Key) : pp.files.sealing.Honest h ((index passes).evaluate h name) (pp.key name).1 := by rw [index, through_evaluate_bind]; exact Guarded.Formed.honest formed ..
theorem counted : FewAlg (index passes) (2 ^ 49) Any ∧ ∀ mode made model safeguard proof,
    FewAlg (pasted (modes := pp.files.tagged) (place := id) pp.files.sealing pp.files.safeguardPart mode made model safeguard proof) (4 + (2 ^ 49 + 4 + 2 ^ 47)) Any :=
  have c := checked passes.accepted
  ⟨Indexed.Proof.few_map _ (Indexed.Proof.shortIndex passes.setup formed _), Indexed.Proof.fewPasted (modes := pp.files.tagged) (place := id) (X := pp.files.sealing) (Indexed.Proof.fewPaste formed c.1.passes c.2.1)⟩
end Proof
end OneSetup
end KL.Keyed.Indexed
