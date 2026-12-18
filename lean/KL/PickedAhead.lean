-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedAhead.lean: the argument of KL/OnceScheme falls to games on digests. After KL/OnceSchemeSound. -/
import KL.PickedCheats
import KL.OnceSchemeSound
noncomputable section
namespace KL.Picked
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted KL.Keyed KL.Keyed.Once KL.Keyed.Once.Proof
open CommitAndProve CommitAndProve.Preprocessing
open Keyed.Proof.Sound Keyed.Indexed.Proof
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} (Y : Outer (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop)
  (provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode × ℕ) (index : Det (Key → Paths.Indexed Tag))
  (model : Commitment → QueryLog → Option Weights) (safeguard : Commitment → QueryLog → Option Safeguard)
/-- **The argument with a key for each commitment**, with the simulator of a service for each list of earlier queries. -/
def madeAhead (S : Trace 256 → (Indexed.directLinks part Fits (serving Y part provider) place key).Simulator Unit) : NamedAfter 256 Key Weights Safeguard Request Unit := let O := Once.ahead Y part Fits provider key index
  ⟨O.argument, O.linking, O.extractor (Indexed.extractor Y.inner part Fits _ key index model safeguard), fun asked => O.simulator (Indexed.simulator Y.inner part Fits _ key index (S asked))⟩
variable {Y part Fits provider key index model safeguard}
theorem index_made (S) : (madeAhead Y part Fits provider key index model safeguard S).argument.index = (Indexed.reading endRule (both index Y.make)).bind fun made =>
    .pure (some ((Once.ahead Y part Fits provider key index).keys (Indexed.Proof.keys Y.inner part Fits _ key index endRule made.1) (Y.keys made.2))) := by
  simp only [madeAhead, CommitKeys.argument, Indexed.argumentBy, Once.ahead, both, reading_bind, Preprocessing.Proof.bind_assoc, Preprocessing.Proof.pure_bind]; rfl
theorem keysAhead (S) : (madeAhead Y part Fits provider key index model safeguard S).argument.GivesKeys := fun f => by
  rw [PrCoins, index_made]; erw [CommitAndProve.run_bind, run_reading, PMF.pure_bind]; exact (prob_pure ..).trans (if_neg nofun)
theorem fallsAhead {Valid IsVerdict Admits takes S X W W' most loud all} {Ok : Hash → Prop} {Bad Other Other'} (has : modes.safeguard = some part) (honest : ∀ h, Y.Honest h (Y.make.evaluate h) ∧ Check.at h (takes (Y.make.evaluate h)) = some ())
    (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash (Y.inner.take ((key name).1, made.tag) made.sealed) = some ()) (pays : Pays (Indexed.reading endRule (both index Y.make)) loud all) (two : 2 ≤ most)
    (wrap : Commitment × Commitment → _ → Option X) (wins : ∀ h, Ok h → ∀ c log m, Y.Wrong takes part model safeguard Valid IsVerdict (endRule.on h) c log m → ∃ y ∈ wrap c m, Bad h [c.1, c.2] log y)
    (open₁ : _ → _ → Option W) (other : ∀ h, Ok h → ∀ c' log w r, let c := (modes.model.commit modes.randomString w r).evaluate (endRule.on h); model c log ≠ some w → ∃ y ∈ open₁ w r, Other h [c, c'] log y)
    (open₂ : _ → _ → Option W') (other' : ∀ h, Ok h → ∀ c log s r, let c' := (part.commit modes.randomString s r).evaluate (endRule.on h); safeguard c' log ≠ some s → ∃ y ∈ open₂ s r, Other' h [c, c'] log y) :
    Falls (madeAhead Y part Fits provider key index model safeguard S) (relation key Valid IsVerdict Admits) most loud all Ok Bad Other Other' := by
  have made {hash x} (m : x ∈ ((Indexed.reading endRule (both index Y.make)).run hash).support) : x = (index.evaluate (endRule.on hash), Y.make.evaluate (endRule.on hash)) := by
    rwa [run_reading, PMF.mem_support_pure_iff, both_eq] at m
  have sure {hash} {a : OracleAlgorithm 256 Bool} {b} (e : a.run hash = .pure b) (m : true ∈ (a.run hash).support) : b = true := by rw [e, PMF.mem_support_pure_iff] at m; exact m.symm
  refine ⟨_, _, _, index_made S, pays, fun c c' => [c.1, c'.1], fun _ _ => two, ⟨⟨fun m c c' _ (x : Bytes) => wrap (c.1, c'.1) (.inl (m.2, some (c.2 ++ x), none)), ?_⟩, fun m c c' _ (x : Bytes) => wrap (c.1, c'.1) (.inl (m.2, none, some (c'.2 ++ x))), ?_⟩,
    ⟨⟨fun _ _ _ _ x => open₁ x.1 x.2, ?_⟩, fun _ _ _ _ x => open₂ x.1 x.2, ?_⟩, fun m c c' _ (x : Key × (Bytes × Bytes) × Option Request × (Link ⊕ (Option Link × Keyed.Proof))) => let own := m.1 x.1
      wrap (c.1, c'.1) (x.2.2.1.elim (Sum.inl (m.2, some (c.2 ++ x.2.1.1), some (c'.2 ++ x.2.1.2))) fun r => Sum.inr ((key x.1).2 :: r.words, r.reply,
        ((((key x.1).1, own.tag), Y.pack (key x.1).1 own.sealed m.2, whole (c, x.2.1.1) (c', x.2.1.2) (Keyed.Proof.Sound.given x.2.2.2).2, linkFiles (Keyed.Proof.Sound.given x.2.2.2).1) : Y.Proof), (Keyed.Proof.Sound.given x.2.2.2).2.evidence)), ?_⟩ <;>
    rintro hash ok _ m _ ⟨⟩ cm cm' log x yes no <;> obtain rfl := made m
  · exact wins hash ok (cm.1, cm'.1) log _ ⟨⟨(honest _).2, loneFile (isSome_unit.1 (sure (run_decides ..) yes)), rfl⟩, fun k => (Option.isSome_iff_ne_none.1 (k.1 rfl)) no⟩
  · exact wins hash ok (cm.1, cm'.1) log _ ⟨⟨(honest _).2, rfl, loneFile (isSome_unit.1 (sure (run_decides ..) yes))⟩, fun k => (Option.isSome_iff_ne_none.1 (k.2 rfl)) no⟩
  · have e : _ = cm.1 := of_decide_eq_true ((through_evaluate_bind ..).symm.trans (sure (run_step ..) yes))
    have k := other hash ok cm'.1 log x.1 x.2; dsimp only at k; rw [e] at k; exact k no
  · have e : _ = cm'.1 := of_decide_eq_true ((through_evaluate_bind ..).symm.trans (sure (run_step ..) yes))
    have k := other' hash ok cm.1 log x.1 x.2; dsimp only at k; rw [e] at k; exact k no
  obtain ⟨name, ⟨π, π'⟩, request, proof⟩ := x
  replace yes := sure (run_acceptsAll hash (run_decides ..) (run_decides ..) (run_ahead ..)) yes
  simp only [Bool.and_eq_true] at yes
  obtain ⟨⟨once, once'⟩, last⟩ := yes
  change ¬∃ w ∈ model cm.1 log, ∃ s ∈ safeguard cm'.1 log, ∀ r ∈ request, (relation key Valid IsVerdict Admits).holds name w s r at no
  refine wins hash ok (cm.1, cm'.1) log _ ?_
  rcases request with _ | r
  · exact ⟨⟨(honest _).2, loneFile (isSome_unit.1 once), loneFile (isSome_unit.1 once')⟩, fun ⟨a, b⟩ => no ⟨_, Option.get_mem (a rfl), _, Option.get_mem (b rfl), nofun⟩⟩
  obtain _ | ⟨link, proof⟩ := proof; · cases last
  obtain ⟨linked, last⟩ := lastStep_iff.1 last
  exact wrong_of (Admits := Admits) (takes := takes) has ((honest _).1.own (_, _) _ (taken ..)) (taken ..) ⟨isSome_unit.1 once, isSome_unit.1 once'⟩ linked last fun ⟨w, a, s, b, k⟩ => no ⟨w, a, s, b, by rintro _ ⟨⟩; exact k⟩
end KL.Picked
