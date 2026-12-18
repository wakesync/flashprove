-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGJoinedMet.lean: the single theorem for keys that share a commitment, with PRF keys (KL/KeyedGRunKitsKeysJoined), isn't empty, in one statement from the programs' yeses. Its key schedule is the sample one; tries are shown kept only at quiet weights. -/
import KL.KeyedGRunKitsKeysJoined
noncomputable section
namespace KL.Keyed.Joined.WithKeys
open KL.Klv KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open Keyed.OwnCounts (PublicParameters)
open InOrder (itsFirst)
open InOrder.OwnCounts (Order)
open Keyed.Own.ByKit (besideSaysYes)
open scoped ENNReal Classical
variable [Lifetime]
section
variable {copies : ℕ} {seatings order kept} (provider : Provider copies seatings order kept) {pp : PublicParameters}
/-- Where the check passes, the scheme's steps are those of sameVerifier. -/
theorem named_eq (passes : InOrder.OwnCounts.Passes copies order pp) : named provider pp = keyed provider passes.once := dif_pos passes
include provider in
/-- At a key that tries no first room the bit is never set. -/
theorem noBitWithoutFirst (passes : pp.Passes copies) {key weights safeguards request} (right : (Keyed.AsRun.Kits.relation pp).holds key weights safeguards request) (taken : (Keyed.AsRun.Kits.relation pp).takes key request)
    (total : ¬(pp.kit key.1.1).first (order pp key.1.1 key.1.2).1) : kept pp key weights safeguards request = false := Bool.eq_false_iff.2 fun k => total (provider.fits pp passes _ _ _ _ right taken k).1
end
/-- **Not empty, behind the programs.** Yeses, premises, check, secrets and requests as in Joined.notEmpty, at the relation of the prover as run.
Under a law that reaches each slot with room there is a provider with keys that keeps a try in each first room, at each class, for some quiet weights and all safeguards. -/
theorem notEmpty {last : ℕ} {size : Fin (last + 1) → ℕ} (given : ∀ kit, Fin (size kit + 1) → Own.Given) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String)
    (yes : ∀ kit room, (given kit room).Yes (spec kit) (parameters kit)) {own} {links : Fin (last + 1) → ℕ} (beside : besideSaysYes own (List.ofFn fun kit => List.ofFn fun room => (given kit room).line) (List.ofFn links)) :
    ∃ setup : ∀ kit, Fin (size kit + 1) → Setup, (∀ kit room, let x := given kit room
      (setup kit room).Read x.pin x.texts (some x.statement) x.tokens ∧ (setup kit room).Beside x.certificates x.oneTimeNames x.batchNames ∧ (setup kit room).KeptAs x.build x.kept) ∧ let head kit := (given kit 0).line
    (Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ (given kit room).hashed (setup kit room)} →
    ((∀ kit, (head kit).copy.2.2.idle) ∨ ∀ kit, (head kit).copy.2 = (head 0).copy.2) → ∑ kit, (size kit + 1) ≤ 32 →
    ∀ guards ≤ 16, ∀ (guardOf : Fin (last + 1) → Fin guards) keeper, (∀ master, guardOf (keeper master) = master) → (own → guardOf.Injective) → (∀ i j, guardOf i = guardOf j → (head i).shares (head j) true) →
    ∃ (kinds : Fin (last + 1) → ℕ → Bool) (checked : ∀ kit, Fin (size kit + 1) → Scrolls), (∀ kit room, (given kit room).plans.map Klp.Rooms.wide = some (checked kit room)) ∧ (∀ kit, 2 ^ 13 ≤ (head kit).serves ∧ 1 ≤ (head kit).links) ∧
      ∀ (requests : Fin (last + 1) → ℕ) turns, (∀ kit, 1 ≤ requests kit ∧ requests kit ≤ min (head kit).serves (2 ^ 15)) → 1 ≤ turns → turns ≤ Lifetime.turns →
        let pp : PublicParameters := ⟨⟨last, guards, fun kit => ⟨size kit, kinds kit, (given kit · |>.toPinned), (setup kit · |>.toFiles), (setup kit · |>.further), checked kit, (given kit · |>.first)⟩, guardOf, keeper⟩,
          List.ofFn spec, List.ofFn fun kit => ⟨parameters kit, requests kit, links kit⟩, turns⟩
        let order : Order := fun pp kit => itsFirst (pp.kit kit); let copies := ∑ kit, (links kit + 1)
        (∃ passes : InOrder.OwnCounts.Passes copies order pp, ∀ kit room, (passes.once.each kit).rooms.setup room = setup kit room) ∧ (Nonempty pp.Model ∧ Nonempty pp.Safeguards ∧ ∀ kit, ¬(given kit 0).first) ∧
        (∀ kit i, ∃ places, (¬(given kit i).first → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → (Keyed.AsRun.Kits.relation pp).takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ (Keyed.AsRun.Kits.relation pp).holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬(given kit i).first → (Keyed.AsRun.Kits.relation pp).takes (⟨kit, i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ ((pp.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬(Keyed.AsRun.Kits.relation pp).holds (⟨kit, i, places⟩, 0) weights safeguards request) ∧
        ∃ seatings kept, Nonempty (Provider copies seatings order kept) ∧
          (∀ (place : pp.Place) batch slot x, ((pp.kit place.1).room place.2.1).Admitted place.2.2 batch → batch[slot]? = some x → ∃ r ≤ (seatings pp).bound place x, (seatings pp).slot place x r = slot) ∧
          ∃ weights, ∀ safeguards kit room, (given kit room).first → ∀ scoreClass : Fin 42, ∃ asked request, let key : pp.Key := (⟨kit, asked⟩, scoreClass)
            ((order pp kit asked).1 = room ∧ request.bits.isSome ∧ (Keyed.AsRun.Kits.relation pp).holds key weights safeguards request ∧ (Keyed.AsRun.Kits.relation pp).takes key request) ∧ kept pp key weights safeguards request) := by
  obtain ⟨setup, read, k⟩ := Joined.notEmpty given spec parameters yes beside
  refine ⟨setup, read, fun no fixes rooms guards few guardOf keeper keeps alone shares => ?_⟩
  obtain ⟨kinds, checked, planned, sizes, k⟩ := k no fixes rooms guards few guardOf keeper keeps alone shares
  refine ⟨kinds, checked, planned, sizes, fun requests turns a b c => ?_⟩
  obtain ⟨⟨passes, same⟩, some', each, -⟩ := k requests turns a b c
  obtain ⟨seatings, runs, all⟩ := AsRun.notEmpty (copies := ∑ kit, (links kit + 1)); obtain ⟨keys⟩ := Keyed.AsRun.Kits.WithKeys.notEmpty (copies := ∑ kit, (links kit + 1))
  exact ⟨⟨passes, fun kit => (same kit).2⟩, some', fun kit i => (each kit i).imp fun _ y => ⟨fun n c r w => (Keyed.AsRun.Kits.sameRelation _).2 _ _ (y.1 n c r w), fun w s =>
    ⟨fun c => ((y.2 w s).1 c).imp fun _ => .imp_right (.imp_right fun z n => (Keyed.AsRun.Kits.sameRelation _).2 _ _ (z n)), (y.2 w s).2⟩⟩, seatings, _, ⟨keepingAll _ runs keys⟩, (all _).1, (all _).2 passes.once fun kit => (same kit).1⟩
end KL.Keyed.Joined.WithKeys
