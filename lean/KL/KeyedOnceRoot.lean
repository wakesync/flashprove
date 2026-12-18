-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRoot.lean: kits under one root as a preprocessing commit-and-prove argument with links, with a key for each commitment. After KL/KeyedRoot. -/
import KL.KeyedOnceRootPlanned
import KL.KeyedOnceRootSound
import KL.KeyedOnceRootServes
import KL.KeyedOnceRootHidden
noncomputable section
namespace KL.Keyed.Tree
open KL.Klv KL.Final FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open scoped ENNReal
theorem anyProviders {Key : Type} {K : Kits} {R : K.Root} {Y : K.Outers} (key : Key → Y.seals.Place × ℕ) (one other : R.Providers Y.Made) (compare index rows safeguards inner count) :
    let S := (Kits.Root.namedOnce compare one key index rows safeguards inner count).simulator; let S' := (Kits.Root.namedOnce compare other key index rows safeguards inner count).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
/-- All four, under a root and all keys. -/
theorem onceSecure [Lifetime] {T : Tree} {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ) (rule : T.Rule) (standIn : T.ring.circle.Secrets) (one : Sets.OneFrame T.beside.sets) (kept : Sets.Kept T.beside.sets) (twins : T.under.Kept)
    (shaped : T.under.TwinsFormed) (digests : 2 * (T.last + 1) + T.guards ≤ 35) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (room : T.ring.HasRoom)
    (all : Sets.AllFormedOnce T.beside.sets) (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) {N links turns}
    (within : ∀ kit, links ≤ (T.site kit).budget.links ∧ N ≤ (T.site kit).budget.batches) (few : 1 ≤ N ∧ N ≤ turns ∧ turns * (T.last + 1) ≤ Lifetime.turns) {ζ} (le' : T.ring.error + Lifetime.square / 2 ^ 182 ≤ ζ) :
    (sealedOnce key rule standIn).Secure (T.relation key) N links turns 0 (fun a b => 2 * indexedError (a + b)) (fun a b => 2 * indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 :=
  have formed := ringFormed all
  .of_linked few.2.1 ⟨onceComplete rule key standIn formed rooms within few, onceBound rooms all one twins shaped kept digests key rule standIn, onceSound rooms all one twins shaped kept digests key rule standIn,
    onceHidden rule formed room quiet stands (startsAt rule) within key rooms few le'⟩
end KL.Keyed.Tree
namespace KL.Keyed.UnderRoot.Once
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Named Scheme)
open SeveralKits (Par)
open scoped ENNReal Classical
variable [Lifetime] {copies : ℕ}
def keyed {pp : PublicParameters} (passes : pp.Passes copies) (rule : passes.tree.Rule) : Named 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Unit := Tree.sealedOnce (T := passes.tree) pp.kits.key rule passes.standIn
def named (rule : Rule copies) (pp : PublicParameters) : Named 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Unit := .ifPasses (Passes copies pp) fun passes => keyed passes.toPasses (rule pp passes.toPasses)
/-- **The scheme**, for any planner and any rule. -/
def scheme (planner : Planner) (rule : Rule copies) : Scheme.WithLinks 256 claims := Named.scheme planner.derive (named rule) Par.requests Par.links Par.turns
theorem secure {pp : PublicParameters} (passes : Passes copies pp) (rule : passes.toPasses.tree.Rule) : (keyed passes.toPasses rule).Secure pp.relation pp.par.requests pp.par.links pp.par.turns 0
    (fun a b => 2 * indexedError (a + b)) (fun a b => 2 * indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 else 1 := by
  let P := passes.toPasses
  have fewer : P.tree.ring.copies ≤ copies := le_of_eq_of_le (Fin.sum_const (pp.last + 1) (pp.par.links + 1)) passes.few.2
  rw [P.relation_eq]
  exact Tree.onceSecure (T := P.tree) (ζ := (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182) pp.kits.key rule _ passes.oneFrame passes.kept passes.twinsKept passes.shaped passes.fewer passes.rooms P.hasRoom passes.formedOnce
    P.stands.choose_spec.1 P.stands.choose_spec.2 (fun _ => ⟨le_rfl, le_rfl⟩) ⟨(passes.each 0).requests.1, passes.turns⟩ (by unfold Final.Ring.error; gcongr)
end KL.Keyed.UnderRoot.Once
