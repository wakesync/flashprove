-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.AnyFiles
import KL.PolicyGame

/-! The implementation's `Roster.underKeys` with its proof, where each proof lies under two of any number of told commitments. -/

set_option autoImplicit false
set_option backward.do.legacy true
noncomputable section
namespace KL.AnyFiles
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N O V I : Type} [DecidableEq N] {M : I → Member N O V} {round total : ℝ≥0∞} {fine more} {Known : I → Step → Game.Log → Prop} (R : Roster M round total fine more Known)
include R
theorem Roster.amongKeys [Inhabited O] {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {variants : List Token → List (List Token)} {n queries fields tests t : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (narrow : ∀ x, (more x).length ≤ fields)
    (gate : I → DeterministicOracleAlgorithm Bool) (brief : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (Compiler.asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H)
    {F Shared Read W G A : Type} (named : A → List Commitment) (count : ∀ a, (named a).length ≤ 7 + t) (under : Commitment × A → F → Commitment × Commitment) (among : ∀ c π, (under c π).1 ∈ c.1 :: named c.2 ∧ (under c π).2 ∈ c.1 :: named c.2) (who : F → I) (files : F → ProofFiles × LinkFiles) (mark : F → Option (Option V) → Read) {shared : F → Shared} {check : Commitment × A → List Token → List Token → F → DeterministicOracleAlgorithm Bool}
    {read : Commitment × A → Shared → List Bytes → DeterministicOracleAlgorithm (ℕ → Option Read)} {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option G} {IsRight}
    (checks : ∀ h c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((gate (who π)).evaluate h && (Check.at h ((M (who π)).client (under c π).1 p o (files π))).isSome))
    (reads : ∀ h c π evidence slot,
      DeterministicOracleAlgorithm.evaluate h (read c (shared π) evidence) slot = some (mark π (if (files π).1.safeguardCommitment = (under c π).2 then some (if (gate (who π)).evaluate h then ((M (who π)).unveil (under c π) (files π) evidence).evaluate h slot else none) else none)))
    (gives : ∀ c log π p o r, ∀ w ∈ (M (who π)).model.extractor (M (who π)).extract (under c π).1 log, Told more (gate (who π)) (M (who π)).model.frame (under c π).1 log ∧ (M (who π)).claim w p o →
      (∀ u ∈ r, Told more (gate (who π)) (M (who π)).guard.frame (under c π).2 log ∧ ∃ g ∈ (M (who π)).guard.extractor (M (who π)).extract' (under c π).2 log, ∀ v ∈ u, (M (who π)).IsRight w g p o v) → ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, IsRight w g p o (mark π r)) :
    VerdictsSoundAdaptiveAtEach (⟨F, Shared, List Bytes, Read, shared, fun π => number (((files π).1.client.drop 1).take 4), check, read⟩ : BitCheck A) variants e e' IsRight
      fun q k => q * round + k * (tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields + t) (q + k * (tests + queries + n * 35 + 2 ^ 32 * 34)) := by
  intro cq pq k State committer hc provider hp
  let bitCheck : BitCheck A := ⟨F, Shared, List Bytes, Read, shared, fun π => number (((files π).1.client.drop 1).take 4), check, read⟩
  let plain (c : Commitment × A) (π : F) := (M (who π)).batch ((under c π).1, (files π).1.safeguardCommitment) (files π).1 (files π).2
  let batch (c) (π : F) := liftM (gate (who π)) >>= fun ok : Bool => if ok then plain c π else failure
  have gated h c π : Check.at h (batch c π) = (if (gate (who π)).evaluate h then Check.at h (plain c π) else none) ∧
      Check.asked h (batch c π) = Compiler.asks h (gate (who π)) ++ if (gate (who π)).evaluate h then Check.asked h (plain c π) else [] := by
    rw [Check.asked_bind, Check.at_bind, Check.at_liftM, show Check.asked h (liftM (gate (who π))) = _ from (Check.does_liftM.2 ⟨rfl, rfl⟩).2]
    cases (gate (who π)).evaluate h <;> exact ⟨rfl, rfl⟩
  let once (c : Commitment × A) (v : List Token × List Token × F × List Bytes) : DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × V))) :=
    (M (who v.2.2.1)).protocol.thenAll (batch c v.2.2.1) false (variants v.1) v.2.1 (files v.2.2.1).1 v.2.2.2
  let seen' (c : Commitment × A) (π : F) (r : List (Option (ℕ × V))) (slot : ℕ) := if (files π).1.safeguardCommitment = (under c π).2 then some (((M (who π)).protocol.together r).bind (·.lookup slot)) else none
  let told (c : Commitment × A) (v : List Token × List Token × F × List Bytes) (r : List (List Token × Bool) × List (Option (ℕ × V))) : List (List Token × Bool) × (ℕ → Option Read) :=
    ((variants v.1).map fun p => (p, decide ((p, true) ∈ r.1)), fun slot => some (mark v.2.2.1 (seen' c v.2.2.1 r.2 slot)))
  have same : ∀ h (c : Commitment × A) v, (bitCheck.answer variants c v).evaluate h = told c v ((once c v).evaluate h) := by
    rintro h c ⟨p, o, π, evidence⟩
    rw [evaluate_answer]
    refine Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) ((checks h c v o π).trans (Bool.eq_iff_iff.2 ?_))) (funext fun slot => (reads h c π evidence slot).trans (congrArg (some <| mark π ·) ?_))
    · rw [decide_eq_true_iff, thenAll_yes h vm, (gated ..).1]
      cases (gate (who π)).evaluate h; · simp
      rw [Bool.true_and, Member.client, Check.at_bind]; rfl
    · dsimp only [seen']
      by_cases z : (files π).1.safeguardCommitment = (under c π).2; swap; · rw [if_neg z, if_neg z]
      rw [if_pos z, if_pos z]
      refine congrArg some (.trans ?_ (thenAll_read (protocol := (M (who π)).protocol.toProtocol) h slot))
      rw [(gated ..).1]; cases (gate (who π)).evaluate h; · rfl
      simp only [Member.unveil, evaluate_bind, evaluate_pure, if_true]
      rw [← Check.at_bind]
      simp only [plain, z]; rfl
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) ((KL.OneLog.games (fun _ : Unit => family M round fine more Known) (X := places more) (k := 10 + fields) (fun _ => rfl) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (narrow x))) (Fine := fun g => fine (pieceOf g)) rare (·.1) (named ·.2) (count ·.2)
    (n := k) (party := fun c s => (provider s).map id (told c)) (answer := once) (round := round) (V := tests + queries + n * 35 + 2 ^ 32 * 34) (price := tests * round + (4 * round + total + 3 * (1 / 2 ^ 256)))
    (Lost := fun c log x r => ∃ q, (q, true) ∈ r.1 ∧ ¬ ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, IsRight w g q x.2.1 (mark x.2.2.1 (seen' c x.2.2.1 r.2 (bitCheck.slot x.2.2.1))))
    hc (fun c s => (hp s).map _ _) (fun c v => ?_) ?_ ?_).trans_eq (by rw [Fintype.card_unit, Nat.cast_one, one_mul]))
  · show eventProbability ((committer.withQueryLog.bind fun a => ((provider a.1.2).interact (bitCheck.answer variants a.1.1)).bind fun r => .done (e a.1.1.1 a.2, e' a.1.1.2 a.2, r)).run h) _ ≤ _
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine ManyProofsKit.ep_bind_le fun a => ?_
    rw [ep_map, ep_map]
    refine AdaptiveParty.interact_move id (told a.1.1) h _ _ (same h _) _ _ _ ?_
    rintro r ⟨p, o, proof, evidence, decisions, readings, variant, mem, yes, u, mu, no⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 mem
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((same h _ _).symm.trans e')
    obtain ⟨v, vm, e⟩ := List.mem_map.1 yes
    have e1 : v = variant := (Prod.mk.inj e).1
    have e2 := of_decide_eq_true (Prod.mk.inj e).2
    subst e1
    obtain rfl := Option.some.inj mu
    exact ⟨_, List.mem_map.2 ⟨_, hx, rfl⟩, v, e2, no⟩
  · refine thenAll_bound (rest := fun _ => failure) ?_ ⟨R.slots _, le_rfl⟩ (wide _)
    rw [OptionT.run_bind, Option.elimM]
    have := FewAlg.queryBound (show FewAlg (batch c v.2.2.1).run (tests + queries) _ from Counted.step (Q := Any) (liftC (brief _)) (fun ok _ => by cases ok; exacts [failC, few_le (few ..) (by omega)]) (by omega))
    rw [← bind_pure (OptionT.run _)] at this
    exact bound_swap (k := 0) (fun b m _ => by cases b <;> cases m <;> trivial) _ _ this
  · rintro h c log ⟨p, o, π, evidence⟩ qs H both ok l₀ ⟨q, mem, no⟩
    have ended := both _ (among c π).1
    have good : Game.Good (places more) H := ended.good
    refine ⟨(), fun nb => ?_⟩
    · skip
      dsimp only [once, seen'] at mem no l₀
      rw [thenAll_evaluate] at mem no
      rw [thenAll_asks] at l₀
      rcases eb : Check.at h (batch c π) with _ | ⟨root, outcome⟩
      · rw [eb] at mem
        cases mem
      rw [eb, Option.elim_some] at mem no l₀
      rw [logged_append, logged_append, (gated ..).2, logged_append] at l₀
      rw [(gated ..).1, Option.ite_none_right_eq_some] at eb
      rw [if_pos eb.1] at l₀
      obtain ⟨q', hq, z⟩ := List.mem_map.1 mem
      obtain ⟨rfl, pass⟩ := Prod.mk.inj z
      obtain ⟨⟨⟩, pass⟩ := Option.isSome_iff_exists.1 pass
      obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := (M (who π)).protocol.toProtocol) good (Check.does_of_at pass) fun y hy => l₀.2.1 y (List.mem_flatMap.2 ⟨q', hq, hy⟩)
      obtain ⟨frames, y, y', ⟨my, my'⟩, w, ew, all⟩ := R.shows (who π) good (opens _ _ _ l₀.1.1 eb.1) ended.of ok nb (Check.does_of_at eb.2) l₀.1.2
      have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
      obtain ⟨g, eg, right⟩ := all _ lt _ s q' rfl holds
      have p := (R.priced (who π) (pieceOf (short (fn h)))).1
      have told {f d} (m : d ∈ c.1 :: named c.2) (q : Framed H f (digOfDigest d)) : Told more (gate (who π)) f d log :=
        let ⟨L, s, e, k⟩ := (both d m).first; ⟨h, L, H, good, s, e, l₀.1.1, eb.1, q.imp fun _ q => ⟨q.1, k _ q.2⟩⟩
      refine no (gives _ _ π _ _ _ w ((ended.extractor _ _ (p false).1.1 my.1 my.2).trans ew) ⟨told (among c π).1 frames.1, right.1⟩ fun u hu => ?_)
      obtain ⟨z, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hu
      refine ⟨told (among c π).2 (z ▸ frames.2), g, ((both _ (among c π).2).extractor _ _ (p true).1.1 (z ▸ my'.1) my'.2).trans eg, fun u hu => right.2 u ?_⟩
      obtain ⟨verdicts, ht, hl⟩ := Option.bind_eq_some_iff.1 hu
      obtain ⟨vs, hm, hp'⟩ := Option.bind_eq_some_iff.1 ht
      split at hp'
      swap
      · cases hp'
      obtain rfl := Option.some.inj hp'
      have within := mem_of_lookup_nat hl
      dsimp only at hm
      by_cases z : evidence.length = (M (who π)).slots
      swap
      · rw [if_neg z, List.mapM_nil] at hm
        obtain rfl : [] = vs := Option.some.inj hm
        cases within
      rw [if_pos z, option_mapM_id] at hm
      rw [if_pos z] at l₀
      obtain ⟨file, mf, ef⟩ := (mem_of_mapM hm).2 _ within
      exact ((slot_read (protocol := (M (who π)).protocol.toProtocol) (Check.does_of_at ef)).2 _ H good fun y hy => l₀.2.2 y (List.mem_flatMap.2 ⟨file, mf, hy⟩)).2 _ _ s
  · rintro - h c x H good shown l
    dsimp only [once, Function.comp] at l ⊢
    rw [thenAll_asks] at l ⊢
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ H (qs := Option.elim ..) ?_, add_zero]
    · rw [logged_append, (gated ..).2, logged_append] at l
      rw [(gated ..).2, List.map_append, List.sum_append]
      refine add_le_add ((List.sum_le_card_nsmul _ round (List.forall_mem_map.2 fun _ _ => iSup₂_le fun _ _ => Family.price_le ..)).trans (by rw [List.length_map, nsmul_eq_mul]; gcongr; exact asks_le (brief _))) ?_
      split; swap; · exact zero_le
      rw [if_pos ‹_›] at l; exact R.costs _ good (opens _ _ _ l.1.1 ‹_›) shown _ _ l.1.2
    cases Check.at h (batch c x.2.2.1) with
    | none => exact silent_nil
    | some b =>
      refine silent_append.2 ⟨fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent (M (who x.2.2.1)).protocol.toProtocol false p _ _ b h y hy, ?_⟩
      split
      · exact fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent (M (who x.2.2.1)).protocol.toProtocol b file h y hy
      · exact silent_nil
end KL.AnyFiles
