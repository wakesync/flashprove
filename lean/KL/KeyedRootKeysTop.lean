-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootKeysTop.lean: the single theorem under a pinned root (KL/KeyedRootJoinedTop) for the prover of KL/KeyedRootKeys, whose draws come from PRF keys that kits, root and twins share.
The limits at the heads of KL/KeyedRootJoinedTop and KL/KeyedGRunKitsKeysTop hold, except the limit that draws are fresh. One schedule in one unbroken state gives the coins of kits, root and twins, tied to no program. The slot is a fresh draw. A dropped try leaves seeds, keys and notes as they were.
Keys, verifier, extractor and simulator are those of KL/KeyedRootJoinedTop (sameVerifier), so its ties and games hold, and the check passes by its passes_ofPrograms. -/
import KL.KeyedRootKeysTree
import KL.KeyedRootJoinedTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Joined.UnderRoot.WithKeys
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open OwnRoot (Planner PublicParameters)
open Keyed.UnderRoot.Pinned (rootError)
open Keyed.AsRun.Kits (Seatings)
open InOrder.OwnCounts (Order)
variable [Lifetime] (copies : ℕ) (seatings : Seatings) (order : Order)
abbrev KeyPlans : Type 1 := ∀ (pp : PublicParameters) (passes : pp.Passes copies), KeyPlan (Beside.tagged passes.tree.beside).Turn
variable {copies} in
/-- The steps without tries. -/
def below {pp : PublicParameters} (passes : pp.Passes copies) {seating : Seating pp.kits.Place} (run : passes.tree.Run seating) (keys : KeyPlan (Beside.tagged passes.tree.beside).Turn) :
    NamedByKey 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Unit pp.kits.Kit := run.fromKeys keys pp.kits.key passes.standIn
variable (kept : Bit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: what it runs, a key schedule, and a try that is kept only where a first program has tables. -/
structure Provider where
  runs : Runs copies seatings
  keys : KeyPlans copies
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Try ((relation pp).showing (kept pp)) (below passes (runs pp passes) (keys pp passes)).argument
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) key rows safeguards request, (relation pp).holds key rows safeguards request → (relation pp).takes key request → kept pp key rows safeguards request →
    (pp.kits.kit key.1.1).first (order pp.kits key.1.1 key.1.2).1 ∧ (runs pp passes).kits.Deals ((runs pp passes).weights rows) safeguards (order.key key).1 (alone key.2 request)
variable {copies seatings}
/-- It proves in full under the key tried, and keeps all that it may keep. -/
def keepingAll (runs : Runs copies seatings) (keys : KeyPlans copies) : Provider copies seatings order (whereDealt order runs) :=
  ⟨runs, keys, fun pp _ => .inFull (fun key rows safeguards request => .pure (whereDealt order runs pp key rows safeguards request)) fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ k => (of_decide_eq_true k).2⟩
variable {order kept} (provider : Provider copies seatings order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : NamedByKey 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Bool pp.kits.Kit := (below passes (provider.runs pp passes) (provider.keys pp passes)).inOrder (provider.attempt pp passes) order.key
def named (pp : PublicParameters) : NamedByKey 256 pp.kits.Key pp.Model pp.kits.Safeguards Request Bool pp.kits.Kit := .ifPasses (Passes copies order pp) fun passes => keyed provider passes.once
/-- **The scheme**, for any planner, law of the slot, order, bit and provider. -/
def scheme (planner : Planner) : Scheme.WithLinksByKey 256 (claims kept) := ⟨planner.derive, fun pp => (named provider pp).argument, (·.kits.Kit), (·.kits.kitOf), fun pp => (named provider pp).linking, fun pp kit => (pp.kits.kit kit).par.requests, fun pp kit => (pp.kits.kit kit).par.links, OwnCounts.Par.turns⟩
variable {pp : PublicParameters}
namespace Proof
attribute [local irreducible] CommitAndProve.Preprocessing.ZeroKnowledge NamedByKey.Secure Tree.Run.fromKeys in
theorem secure (passes : Passes copies order pp) : (keyed provider passes.once).Secure ((relation pp).showing (kept pp)) pp.kits.kitOf (fun kit => (pp.kits.kit kit).par.requests) (fun kit => (pp.kits.kit kit).par.links) pp.par.turns 0
    (fun a b => rootError (a + b)) (fun a b => rootError (a + b)) fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 := by
  have P := passes.once; let run := provider.runs pp P; obtain ⟨quiet, stands⟩ := P.stands.choose_spec
  have fewer : P.tree.ring.copies ≤ copies := P.few.2
  have le : P.tree.ring.error + Lifetime.square / 2 ^ 182 ≤ (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 := by unfold Final.Ring.error; gcongr
  have within kit : (pp.kits.kit kit).par.links ≤ (P.tree.site kit).budget.links ∧ (pp.kits.kit kit).par.requests ≤ (P.tree.site kit).budget.batches := ⟨le_rfl, le_rfl⟩
  have some kit : 1 ≤ (pp.kits.kit kit).par.requests := (P.each kit).requests.1
  have old := run.keysSecure (T := P.tree) (provider.keys pp P) within P.turns.2 P.hasRoom quiet stands pp.kits.key P.formed P.rooms le some P.oneFrame P.kept P.twinsKept P.shaped P.few.1 P.common
  rw [← UnderRoot.Proof.relation_eq P] at old
  choose asked back using fun kit => (passes.ordered kit).back
  refine NamedByKey.inOrder_secure (R' := run.fitting pp.kits.key) _ (fun _ => rfl) old (run.keysServe (T := P.tree) _ within P.turns.2 pp.kits.key P.formed P.rooms some) (run.keysHide (T := P.tree) _ within P.turns.2 P.hasRoom quiet stands pp.kits.key P.formed P.rooms le)
    (fun _ _ _ _ k w of => (UnderRoot.Proof.claims passes ..).mp (k w of)) (fun key => ((⟨key.1.1, (asked _ key.1.2).1⟩, key.2), (asked _ key.1.2).2)) (fun _ => rfl) fun key w s r right takes => ?_
  have fits := provider.fits pp P key w s r right takes; have back := back _ key.1.2 (takes _ (.head _)).choose_spec.1.1; replace right := right _ ((run.rule 0).of w)
  have plain {key w} (v : pp.kits.relation.holds key w s r) : (Beside.relation P.beside pp.kits.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
  revert fits; cases kept pp key w s r <;> intro fits
  · exact ⟨⟨⟨plain right, List.forall_mem_singleton.2 (run.kits.deals_ofRoom _ s _ _ takes)⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) back.1⟩
  · exact ⟨⟨⟨plain ((UnderRoot.Proof.claims passes ..).mpr right), List.forall_mem_singleton.2 (fits rfl).2⟩, trivial⟩, congrArg (fun a : _ × Bool => (((⟨key.1.1, a.1⟩, key.2) : pp.kits.Key), a.2)) (back.2 (fits rfl).1)⟩
theorem givesKeys (passes : pp.Passes copies) : (keyed provider passes).argument.GivesKeys := fun f =>
  (CommitAndProve.Preprocessing.Proof.PrCoins_map f _ (Option.map _) _).trans ((congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | some _ => ⟨nofun, nofun⟩)).trans (UnderRoot.Proof.pinnedKeys (T := passes.tree) (provider.runs pp passes) pp.kits.key passes.standIn f))
omit [Lifetime] in
theorem same {Key W G Rq Group : Type} (X : NamedByKey 256 Key W G Rq Unit Group) (U : Prover X.linking) (group : Key → Group) {tried Q Q'} (T : Try Q (X.provedBy U).argument) (T' : Try Q' X.argument) :
    let own := (X.provedBy U).inOrder T tried; let other := X.inOrder T' tried; let A := own.linking.argument group; let B := other.linking.argument group; let S := own.simulator; let S' := other.simulator
    (A.Keys = B.Keys ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ A.index ≍ B.index ∧ A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧
      own.extractor.model ≍ other.extractor.model ∧ own.extractor.safeguards ≍ other.extractor.safeguards ∧ A.acceptsAll ≍ B.acceptsAll) ∧ S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  ⟨⟨rfl, rfl, rfl, rfl, .rfl, .rfl, .rfl, .rfl, .rfl, heq_of_eq (by funext keys cm cm' ⟨k, c, r, π⟩; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl)⟩, rfl, .rfl, .rfl, .rfl, .rfl⟩
end Proof
/-- **The single theorem under a pinned root, with drawn tables, shared keys, fillers and a drawn slot**, up to one bit a request. Keys add turns^2 / 2^195. It holds where the asker keeps the counts, and where the provider does. -/
theorem isPreprocessingArgument (planner : Planner) :
    let Admits spec par := Passes copies order (planner.derive spec par); let E pp := (named provider pp).extractor; let S pp := (named provider pp).simulator; let ε a b := rootError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1
    (scheme provider planner).IsSecure Admits E S 0 ε ε ζ ∧ (scheme provider planner).IsSecureCounting Admits E S 0 ε ε ζ := by
  intro Admits E S ε ζ
  have secure : (scheme provider planner).IsSecure Admits E S 0 ε ε ζ := fun spec par => ⟨NamedByKey.ifPasses_secure fun passes => Proof.secure provider passes, fun passes =>
    ⟨(NamedByKey.ifPasses_givesKeys fun p => Proof.givesKeys provider p.once).2 passes,
      ⟨⟨(⟨0, (passes.once.each 0).first⟩, 0)⟩, fun kit => ⟨(⟨kit, (passes.once.each kit).first⟩, 0), rfl⟩⟩, passes.once.turns.1, fun kit => (passes.once.each kit).requests.1⟩⟩
  exact ⟨secure, secure.counting⟩
open Keyed.Once (steadyErrorForKits) in
/-- **Binding and soundness in stages**, as UnderRoot.isStaged. -/
theorem isStaged (passes : Passes copies order pp) : let own := keyed provider passes.once; let R := (relation pp).showing (kept pp); let ε t n := rootError t + steadyErrorForKits t n
    IsStaged R own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment)) steadyErrorForKits ε ∧
      IsStaged R.withLinks (own.linking.extractor pp.kits.kitOf own.extractor) (⟨id, id⟩ : CommitmentNames _ (List Commitment)) steadyErrorForKits ε :=
  UnderRoot.Proof.staged (T := passes.once.tree) passes.once.common passes.once.few.1 (X := keyed provider passes.once) ⟨id, id⟩
    (CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ (UnderRoot.Proof.short (T := passes.once.tree) (provider.runs pp passes.once) passes.once.rooms passes.once.formed pp.kits.key passes.once.standIn)) (fun _ _ => rfl) (fun _ _ => rfl) (Proof.secure provider passes)
attribute [local irreducible] Tree.Run.pinned Tree.Run.prover NamedByKey.inOrder NamedByKey.provedBy LinkingByKey.argument in
/-- **Keys, openings, verifier, extractor and simulator are those without PRF keys**, on the same runs. -/
theorem sameVerifier (passes : Passes copies order pp) {kept'} (fresh : UnderRoot.Provider copies seatings order kept') (same : fresh.runs = provider.runs) :
    let own := keyed provider passes.once; let other := UnderRoot.keyed fresh passes.once; let A := own.linking.argument pp.kits.kitOf; let B := other.linking.argument pp.kits.kitOf; let S := own.simulator; let S' := other.simulator
    named provider pp = own ∧ (A.Keys = B.Keys ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ A.index ≍ B.index ∧ A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧
      own.extractor.model ≍ other.extractor.model ∧ own.extractor.safeguards ≍ other.extractor.safeguards ∧ A.acceptsAll ≍ B.acceptsAll) ∧ S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := by
  obtain ⟨runs, attempt, fits⟩ := fresh; obtain rfl : runs = provider.runs := same
  exact ⟨dif_pos passes, Proof.same ((provider.runs pp passes.once).pinned pp.kits.key passes.once.standIn) _ pp.kits.kitOf (provider.attempt pp passes.once) (attempt pp passes.once)⟩
omit provider in
/-- **Not empty**: key schedules exist; with UnderRoot.notEmpty and keepingAll, providers that keep tries exist. -/
theorem notEmpty : Nonempty (KeyPlans copies) := ⟨fun _ _ => .sample _ (fun _ => []) fun _ => []⟩
end KL.Keyed.Joined.UnderRoot.WithKeys
