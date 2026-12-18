-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsKeysJoined.lean: the single theorem for keys that share a commitment (KL/KeyedGJoinedTop) for the prover of KL/KeyedGRunKitsKeys: drawn tables, PRF keys that the kits share, fillers and a drawn slot.
For listed keys that aren't linked. Completeness and hiding speak of a provider's own commitment under secret keys; for commitments under the published PRF key only the games on digests and their ties hold.
The limits at the heads of KL/KeyedGJoinedRun and KL/KeyedGRunKitsKeysTop hold, but that draws are fresh. The kits share PRF keys in one unbroken state, turn after turn; not sites that run apart on linked keys, nor the published key. A dropped try leaves seeds, keys and notes unmoved, which no program checks. The slot shows. No real run is an instance. No root. No program is tied to this prover.
Verifier, extractor and simulator are those of KL/KeyedGJoinedRun (sameVerifier), so the ties and games of KL/KeyedGJoinedTop hold; not empty: KL/KeyedGJoinedMet. -/
import KL.KeyedGRunKitsKeysOwn
import KL.KeyedGRunKitsKeysTop
import KL.KeyedGJoinedRun
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Joined.WithKeys
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open Keyed.OwnCounts (Planner PublicParameters)
open Keyed.AsRun.Kits (Seatings)
open Keyed.AsRun.Kits.WithKeys (KeyPlans)
open InOrder.OwnCounts (Order Bit)
open Joined.AsRun (below claims whereDealt)
variable [Lifetime] {copies : ℕ}
/-- The steps of Below.own, with all draws from keys. -/
def own {pp : PublicParameters} (passes : pp.Passes copies) {seating : Seating pp.Place} (run : Beside.Run passes.beside seating) (keys : KeyPlan (Beside.tagged passes.beside).Turn) :
    NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Unit pp.Kit := let J := passes.beside
  (run.steps keys).ownNamed (Beside.outers J) run.provider pp.key (index passes) (Sets.extractor J.sets) (Beside.someSafeguards J) (below passes run).simulator
variable (copies) (seatings : Seatings) (order : Order) (kept : Bit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: what it runs, its key schedule, and a try that is kept only where a first program has tables. -/
structure Provider where
  runs : Keyed.AsRun.Kits.Runs copies seatings
  keys : KeyPlans copies
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Try ((Keyed.AsRun.Kits.relation pp).showing (kept pp)) (own passes (runs pp passes) (keys pp passes)).argument
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) key weights safeguards request, (Keyed.AsRun.Kits.relation pp).holds key weights safeguards request → (Keyed.AsRun.Kits.relation pp).takes key request → kept pp key weights safeguards request →
    (pp.kit key.1.1).first (order pp key.1.1 key.1.2).1 ∧ (runs pp passes).Deals weights safeguards (order.key key).1 (alone key.2 request)
variable {copies seatings}
/-- It proves in full under the key tried, and keeps all that it may keep. With AsRun.notEmpty and WithKeys.notEmpty, providers that keep tries exist. -/
def keepingAll (runs : Keyed.AsRun.Kits.Runs copies seatings) (keys : KeyPlans copies) : Provider copies seatings order (whereDealt order runs) :=
  ⟨runs, keys, fun pp _ => .inFull (fun key weights safeguards request => .pure (whereDealt order runs pp key weights safeguards request)) fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ k => (of_decide_eq_true k).2⟩
variable {order kept} (provider : Provider copies seatings order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Bool pp.Kit := (own passes (provider.runs pp passes) (provider.keys pp passes)).inOrder (provider.attempt pp passes) order.key
def named (pp : PublicParameters) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Bool pp.Kit := .ifPasses (InOrder.OwnCounts.Passes copies order pp) fun passes => keyed provider passes.once
variable {pp : PublicParameters}
attribute [local irreducible] CommitAndProve.Preprocessing.ZeroKnowledge NamedByKey.Secure Beside.Run.provider Beside.Run.steps Soundness in
theorem Proof.secure (passes : InOrder.OwnCounts.Passes copies order pp) : (keyed provider passes.once).Secure ((Keyed.AsRun.Kits.relation pp).showing (kept pp)) pp.kitOf (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0
    (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 + Lifetime.square / 2 ^ 195 else 1 := by
  have once := passes.once; let run := provider.runs pp once; let keys := provider.keys pp once; let Y := Beside.outers once.beside
  have fewer : once.beside.copies ≤ copies := once.few.2
  have k := Beside.Run.fromKeys_fitting (J := once.beside) (ζ := (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155)
    run keys pp.key once.standIn once.rooms once.room once.formed (fun _ => ⟨le_rfl, le_rfl⟩) (fun kit => (once.each kit).requests.1) once.turns.2 (by unfold Final.Beside.keyedError; gcongr)
  have covers : Covers order (Keyed.AsRun.Kits.relation pp) (run.fitting pp.key) (kept pp) := ⟨rfl, fun key w s r right takes =>
    have plain {key} (v : pp.relation.holds key w s r) : (Beside.relation once.beside pp.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
    ⟨(takes _ (.head _)).choose_spec.1.1, ⟨⟨plain right, List.forall_mem_singleton.2 (run.deals_ofRoom w s _ _ takes)⟩, trivial⟩, fun k => let fits := provider.fits pp once key w s r right takes k
      ⟨fits.1, ⟨plain ((passes.claims ..).mpr right), List.forall_mem_singleton.2 fits.2⟩, trivial⟩⟩⟩
  exact tried_secure passes (own once run keys) (provider.attempt pp once) covers
    ⟨Keyed.Kits.Steps.ownServes (T := run.steps keys) (Y := Y) (provider := run.provider) (key := pp.key) (index := index once) once.beside.keeps k.1, Keyed.Kits.Steps.ownHides (T := run.steps keys) (Y := Y) (provider := run.provider) (key := pp.key) (index := index once) k.2⟩
    (Keyed.Kits.Steps.ownSound (T := run.steps keys) (Y := Y) (provider := run.provider) (key := pp.key) (index := index once) (R := pp.relation.withLinks) _ (below once run).sound)
theorem Proof.givesKeys (passes : pp.Passes copies) : (keyed provider passes).argument.GivesKeys :=
  NamedByKey.inOrder_givesKeys _ _ (Keyed.Kits.Outers.Own.Proof.givesKeys (Y := Beside.outers passes.beside) (provider := (provider.runs pp passes).provider) (key := pp.key) (index := index passes) Keyed.Kits.Outers.Proof.givesKeys :)
attribute [local irreducible] Keyed.Kits.Outers.Own.namedByKit Keyed.Kits.Steps.ownNamed NamedByKey.inOrder in
/-- **Keys, verifiers, openings, extractor and simulator are those without keys**, at any try there. -/
theorem sameVerifier (passes : pp.Passes copies) {R} (attempt : Try R (below passes (provider.runs pp passes)).own.argument) :
    let own := keyed provider passes; let old := (below passes (provider.runs pp passes)).keyed order attempt; let A := own.linking.argument pp.kitOf; let B := old.linking.argument pp.kitOf; let S := own.simulator; let S' := old.simulator
    (A.Keys = B.Keys ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ A.index ≍ B.index ∧ A.verifyModel ≍ B.verifyModel ∧ A.verifySafeguards ≍ B.verifySafeguards ∧ A.verify ≍ B.verify ∧
      A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧ own.extractor.model ≍ old.extractor.model ∧ own.extractor.safeguards ≍ old.extractor.safeguards ∧ A.acceptsAll ≍ B.acceptsAll) ∧
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Keyed.Kits.Steps.ownSame (Y := Beside.outers passes.beside) (key := pp.key) (index := index passes) _ (provider.attempt pp passes) attempt
open Keyed.Once (steadyErrorForKits) in
/-- **Binding and soundness in stages**, as AsRun.isStaged. -/
theorem isStaged (passes : InOrder.OwnCounts.Passes copies order pp) : let own := keyed provider passes.once; let R := (Keyed.AsRun.Kits.relation pp).showing (kept pp); let ε t n := indexedError t + steadyErrorForKits t n
    IsStaged R own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment)) steadyErrorForKits ε ∧
      IsStaged R.withLinks (own.linking.extractor pp.kitOf own.extractor) (⟨id, id⟩ : CommitmentNames _ (List Commitment)) steadyErrorForKits ε :=
  Once.Proof.Staged.stagedByKey (J := passes.once.beside) passes.once.common passes.once.few.1 (X := keyed provider passes.once) ⟨id, id⟩
    (CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ (AsRun.Proof.short (below passes.once (provider.runs pp passes.once)) :)) (fun _ _ => rfl) (fun _ _ => rfl) (Proof.secure provider passes)
end KL.Keyed.Joined.WithKeys
