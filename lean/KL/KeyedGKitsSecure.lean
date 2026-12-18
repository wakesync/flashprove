-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGKitsSecure.lean: all four properties for kits with their own counts. After KL/KeyedOnceKitsSealed. -/
import KL.KeyedGKitsTie
import KL.KeyedGKitsWrap
import KL.KeyedGKitsHides
import KL.KeyedGKitsServes
import KL.KeyedGByKeyCore
noncomputable section
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open scoped ENNReal
variable [Lifetime] {J : Final.Beside} {Key : Type} (key : Key → (seals J).Place × ℕ) (rule : Rule J) (standIn : J.StandIn)
/-- All four under keys for batches and commitments, with links by kit. -/
theorem byKit_secure (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (masters : J.guards ≤ 16) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) (all : Sets.AllFormedOnce J.sets) {N links turns}
    (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns) {ζ}
    (le' : J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 ≤ ζ) :
    ((outers J).namedByKit rule.onceProvider key (index J (roomOf key)) (Sets.extractor J.sets) (safeguardsExtractor J) (onceInner standIn) Lifetime.turns).Secure (relation J key) (fun name => (key name).1.1) N links turns 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms; have := Lifetime.least
  have same (name : Key) (tag : Tag) : (taggedRelation J ((seals J).names key)).holds (name, tag) = (relation J key).holds name ∧ (taggedRelation J ((seals J).names key)).takes (name, tag) = (relation J key).takes name := ⟨rfl, rfl⟩
  have core := (once_secure key rule standIn one kept masters rooms room all (N := 1) (links := 0) (turns := 1) (fun kit => ⟨Nat.zero_le _, (some kit).trans (within kit).2⟩) ⟨le_rfl, le_rfl, by omega⟩ le').core
  refine .of_linked ⟨?_, core.binding.byKey _ _, onceSoundByKit rooms all key rule.onceProvider masters one kept, fun w s t V Z fair bound => ?_⟩
  · exact Kits.Outers.ByKit.completeness (Y := outers J) (provider := rule.onceProvider) (key := key) (fun _ => rfl) (onceHonest formed.1) same ⟨index_few formed.1 _ rooms, fun x place made => held_few formed.1 x place made⟩
      (fun h name => index_honest formed.2 (roomOf key) h name (key name).1.2.2) (fun w s => (CommitAndProve.Preprocessing.Proof.ByKey.openExp_up ..).symm ▸ core.completeness.opens w s) fun x => onceCompleteByKit rule x formed.1 _ within some few
  refine (Kits.Outers.ByKit.zeroKnowledge (Y := outers J) (provider := rule.onceProvider) (key := key) same ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf key) rooms).2⟩ (make_few formed.1 kits) (pastes_few formed.1 kits)
    (onceHiddenByKit _ formed.1 room standIn rule (onceStarts rule) kits within few) w s t V Z fair bound).imp_left fun near => ?_
  split; swap; · exact iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
  refine near.trans ?_
  dsimp only; rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact onceError_le.trans le'
end KL.Keyed.Beside
namespace KL.Keyed.OwnCounts
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open scoped ENNReal Classical
variable [Lifetime] {copies : ℕ} {pp : PublicParameters}
theorem secure (passes : pp.Passes copies) (rule : Beside.Rule passes.beside) : (passes.keyed rule).Secure pp.relation pp.kitOf (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0
    (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 := by
  have fewer : passes.beside.copies ≤ copies := passes.few.2
  rw [Proof.relation_eq passes.toAreKits]
  exact Beside.byKit_secure (J := passes.beside) (ζ := (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155) pp.key rule passes.standIn passes.oneFrame passes.kept passes.few.1 passes.rooms
    passes.room passes.formed (fun _ => ⟨le_rfl, le_rfl⟩) (fun kit => (passes.each kit).requests.1) passes.turns.2 (by unfold Final.Beside.keyedError; gcongr)
end KL.Keyed.OwnCounts
