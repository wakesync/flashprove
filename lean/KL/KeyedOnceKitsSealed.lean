-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsSealed.lean: the single theorem for kits, with a key for each commitment. Inputs, planner, rules and relation are those of KL/KeyedKits. After KL/KeyedKitsSealed. -/
import KL.KeyedOnceKitsWrap
import KL.KeyedOnceKitsServes
import KL.KeyedOnceKitsHidden
import KL.KeyedOnceKitsGame
import KL.KeyedKitsSealed
import KL.FinalOnceSetsRun
noncomputable section
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open scoped ENNReal
variable [Lifetime] {J : Final.Beside} {Key : Type} (key : Key → (seals J).Place × ℕ) (rule : Rule J) (standIn : J.StandIn)
def once : Named 256 Key J.Weights (Safeguards J) Request Unit :=
  (outers J).named rule.onceProvider key (index J (roomOf key)) (Sets.extractor J.sets) (safeguardsExtractor J) (onceInner standIn) Lifetime.turns
omit [Lifetime] in
theorem anyOnce {K : Kits} {Y : K.Outers} (key : Key → Y.seals.Place × ℕ) (one other : Y.Made → K.Provider) (index model safeguards inner count) :
    let S := (Y.named one key index model safeguards inner count).simulator; let S' := (Y.named other key index model safeguards inner count).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
omit rule standIn in
/-- An opening to another secret needs a collision, after both indexers. -/
theorem onceOpened (formed : J.FormedOnce) (masters : J.guards ≤ 16) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) : ∃ β, (∀ q, β (q + 2 ^ 47) ≤ indexedError q) ∧
    (tagged J).Opened (J.sets · |>.extractor) (J.sets · |>.safeguardExtractor) ((index J (roomOf key)).underRule endRule) β := by
  refine ⟨fun q => collisionErrorAt (10 + (J.guards - 7)) (2 ^ 53 + q + 2 ^ 48) + 1 / 2 ^ 250, fun q => (Keyed.Beside.Proof.collide (k := 1) masters (q := q) (n := 2 ^ 53 + (q + 2 ^ 47) + 2 ^ 48) (m := q + 2 ^ 55) (by omega)).trans_eq (show _ = indexedError q by rw [Nat.cast_one, one_mul, indexedError]), ?_⟩
  rw [index_plain fun kit => (formed kit).1]; exact opened (index_few formed _ rooms)
/-- All four under keys for batches and commitments. -/
theorem once_secure (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (masters : J.guards ≤ 16) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) (all : Sets.AllFormedOnce J.sets) {N links turns}
    (within : ∀ kit, links ≤ (J.site kit).budget.links ∧ N ≤ (J.site kit).budget.batches) (few : 1 ≤ N ∧ N ≤ turns ∧ turns * (J.last + 1) ≤ Lifetime.turns) {ζ}
    (le' : J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 ≤ ζ) :
    (once key rule standIn).Secure (relation J key) N links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms
  have fewer := (Nat.le_mul_of_pos_right _ J.last.succ_pos).trans few.2.2
  have same (name : Key) (tag : Tag) : (taggedRelation J ((seals J).names key)).holds (name, tag) = (relation J key).holds name ∧ (taggedRelation J ((seals J).names key)).takes (name, tag) = (relation J key).takes name := ⟨rfl, rfl⟩
  obtain ⟨β, small, opened⟩ := onceOpened key formed.1 masters rooms
  obtain ⟨members, sound, -⟩ := onceSound rooms all key rule.onceProvider masters one kept
  refine Kits.Outers.secure (Y := outers J) (provider := rule.onceProvider) (key := key) (fun _ => rfl) (onceHonest formed.1) same ⟨index_few formed.1 _ rooms, fun x place made => held_few formed.1 x place made⟩
    (fun h name => index_honest formed.2 (roomOf key) h name (key name).1.2.2) (onceOpens rule) (fun x => onceComplete rule x formed.1 _ within few.1 fewer) few.2.1 ⟨make_few formed.1 kits, make_plain formed.1⟩
    (pastes_few formed.1 kits) (index_counted formed.2 (roomOf key) rooms).2 (taggedJoins one) opened small (onceHidden _ formed.1 room standIn rule (onceStarts rule) kits within few.2.2) (fun q le => ?_) sound members
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul fewer (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact onceError_le.trans le'
end KL.Keyed.Beside
namespace KL.Keyed.Once.Kits
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Named Scheme)
open SeveralKits (Par Planner PublicParameters claims)
open scoped ENNReal Classical
variable [Lifetime] {copies : ℕ}
variable (copies) in
/-- **The indexer's check**: that of KL/KeyedKits, the form that keys ask of batch and one-time programs, and up to 32 rooms in all. -/
structure Passes (pp : PublicParameters) : Prop extends pp.Passes copies where
  formed : Sets.AllFormedOnce toAreKits.beside.sets
  rooms : ∑ kit, ((pp.kit kit).last + 1) ≤ 32
def keyed {pp : PublicParameters} (passes : pp.Passes copies) (rule : Beside.Rule passes.beside) : Named 256 pp.Key pp.Model pp.Safeguards Request Unit := Beside.once pp.key rule passes.standIn
def named (rule : SeveralKits.Rule copies) (pp : PublicParameters) : Named 256 pp.Key pp.Model pp.Safeguards Request Unit := .ifPasses (Passes copies pp) fun passes => keyed passes.toPasses (rule pp passes.toPasses)
theorem secure {pp : PublicParameters} (passes : Passes copies pp) (rule : Beside.Rule passes.beside) : (keyed passes.toPasses rule).Secure pp.relation pp.par.requests pp.par.links pp.par.turns 0
    (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 := by
  have fewer : passes.beside.copies ≤ copies := le_of_eq_of_le (Fin.sum_const (pp.last + 1) (pp.par.links + 1)) passes.few.2
  rw [SeveralKits.Proof.relation_eq passes.toAreKits]
  exact Beside.once_secure (J := passes.beside) (ζ := (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155) pp.key rule passes.toPasses.standIn passes.oneFrame passes.kept passes.few.1 passes.rooms
    passes.room passes.formed (fun _ => ⟨le_rfl, le_rfl⟩) ⟨(passes.each 0).requests.1, passes.turns⟩ (by unfold Final.Beside.keyedError; gcongr)
end KL.Keyed.Once.Kits
