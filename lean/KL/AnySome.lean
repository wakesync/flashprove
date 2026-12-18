-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnySome.lean: members behind a gate, with files for some slots only. After KL/AnyAt (someSlots). -/
import KL.AnyAt
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.AnyFiles
open FlashProve FlashProve.Compiler FlashProve.Compiler.Proof VerifiableInference HashCore HashCore.Game OffString Counted
open scoped ENNReal Classical
local notation "Bytes" => Compiler.Bytes
variable {N O V I : Type} [DecidableEq N]
variable {M : I → Member N O V} {round total : ℝ≥0∞} {fine more} {Known : I → AnyFiles.Step → Game.Log → Prop} (R : Roster M round total fine more Known)
include R
/-- **Many proofs, each at a member of the prover's choice, behind a gate, with the files of some slots.** -/
theorem Roster.gatedSlots [Inhabited O] {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {variants : List Token → List (List Token)} {n queries fields tests : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (narrow : ∀ x, (more x).length ≤ fields)
    (gate : I → DeterministicOracleAlgorithm Bool) (brief : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (Compiler.asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H)
    {F Shared Read W G A : Type} (under : Commitment × A → F → Commitment × Commitment) (aim : Commitment × A → Commitment × Commitment) (who : F → I) (files : F → ProofFiles × LinkFiles) (mark : F → Option (List (ℕ × V)) → ℕ → Read)
    {shared : F → Shared} {check : Commitment × A → List Token → List Token → F → DeterministicOracleAlgorithm Bool}
    {read : Commitment × A → Shared → List Bytes → DeterministicOracleAlgorithm (ℕ → Option Read)} {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option G} {IsRight}
    (checks : ∀ h c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((gate (who π)).evaluate h && (Check.at h ((M (who π)).client (under c π).1 p o (files π))).isSome))
    (reads : ∀ h c π evidence slot, DeterministicOracleAlgorithm.evaluate h (read c (shared π) evidence) slot =
      some (mark π (if (files π).1.safeguardCommitment = (under c π).2 then some (if (gate (who π)).evaluate h then (Check.at h ((M (who π)).opened (under c π) (files π) evidence)).getD [] else []) else none) slot))
    (gives : ∀ c log π p o r slot, (under c π = aim c → ∃ w ∈ (M (who π)).model.extractor (M (who π)).extract (aim c).1 log, (Told more (gate (who π)) (M (who π)).model.frame (aim c).1 log ∧ (M (who π)).claim w p o) ∧
      ∀ l ∈ r, Told more (gate (who π)) (M (who π)).guard.frame (aim c).2 log ∧ ∃ g ∈ (M (who π)).guard.extractor (M (who π)).extract' (aim c).2 log, ∀ v, (slot, v) ∈ l → (M (who π)).IsRight w g p o v) → ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, IsRight w g p o (mark π r slot)) :
    VerdictsSoundAdaptiveAtEach (⟨F, Shared, List Bytes, Read, shared, fun π => number (((files π).1.client.drop 1).take 4), check, read⟩ : BitCheck A) variants e e' IsRight
      fun q k => q * round + k * (tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))) + string + collisionErrorAt (10 + fields) (q + k * (tests + queries + n * 35 + 2 ^ 32 * 34)) := by
  intro cq pq k State committer hc provider hp
  let bitCheck : BitCheck A := ⟨F, Shared, List Bytes, Read, shared, fun π => number (((files π).1.client.drop 1).take 4), check, read⟩
  let plain (c : Commitment × A) (π : F) := (M (who π)).batch ((under c π).1, (files π).1.safeguardCommitment) (files π).1 (files π).2
  let batch (c) (π : F) := liftM (gate (who π)) >>= fun ok : Bool => if ok then plain c π else failure
  have gated h c π : Check.at h (batch c π) = (if (gate (who π)).evaluate h then Check.at h (plain c π) else none) ∧ Check.asked h (batch c π) = Compiler.asks h (gate (who π)) ++ if (gate (who π)).evaluate h then Check.asked h (plain c π) else [] := by
    rw [Check.asked_bind, Check.at_bind, Check.at_liftM, show Check.asked h (liftM (gate (who π))) = _ from (Check.does_liftM.2 ⟨rfl, rfl⟩).2]
    cases (gate (who π)).evaluate h <;> exact ⟨rfl, rfl⟩
  let once (c : Commitment × A) (v : List Token × List Token × F × List Bytes) : DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × V))) :=
    (M (who v.2.2.1)).protocol.thenAll (batch c v.2.2.1) false (variants v.1) v.2.1 (files v.2.2.1).1 (v.2.2.2 ++ .replicate ((M (who v.2.2.1)).slots - v.2.2.2.length) [])
  let seen' (c : Commitment × A) (π : F) (y : List Bytes) (r : List (Option (ℕ × V))) := if (files π).1.safeguardCommitment = (under c π).2 then
    some (if y.length ≤ (M (who π)).slots then ((r.take y.length).mapM id).getD [] else []) else none
  let told (c : Commitment × A) (v : List Token × List Token × F × List Bytes) (r : List (List Token × Bool) × List (Option (ℕ × V))) : List (List Token × Bool) × (ℕ → Option Read) :=
    ((variants v.1).map fun p => (p, decide ((p, true) ∈ r.1)), fun slot => some (mark v.2.2.1 (seen' c v.2.2.1 v.2.2.2 r.2) slot))
  have full {y : List Bytes} {s} (le : y.length ≤ s) : (y ++ List.replicate (s - y.length) []).length = s := by simp; omega
  have same : ∀ h (c : Commitment × A) v, (bitCheck.answer variants c v).evaluate h = told c v ((once c v).evaluate h) := by
    rintro h c ⟨p, o, π, evidence⟩
    rw [evaluate_answer]
    refine Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) ((checks h c v o π).trans (Bool.eq_iff_iff.2 ?_))) (funext fun slot => (reads h c π evidence slot).trans (congrArg (some <| mark π · slot) ?_))
    · rw [decide_eq_true_iff, thenAll_yes h vm, (gated ..).1]
      cases (gate (who π)).evaluate h; · simp
      rw [Bool.true_and, Member.client, Check.at_bind]; rfl
    · dsimp only [seen', once]
      by_cases z : (files π).1.safeguardCommitment = (under c π).2; swap; · rw [if_neg z, if_neg z]
      rw [if_pos z, if_pos z, thenAll_evaluate, (gated ..).1]
      cases (gate (who π)).evaluate h; · simp
      rw [if_pos rfl, if_pos rfl, Member.opened, Check.at_bind]
      simp only [plain, z, Check.at_bind, Check.at_guard, Check.at_mapM]
      cases Check.at h ((M (who π)).batch (under c π) (files π).1 (files π).2); · simp only [Option.elim_none, List.take_nil, List.mapM_nil, Option.bind_none, Option.getD_none, Option.pure_def, Option.getD_some, ite_self]
      simp only [Option.elim_some, Option.bind_some]
      split; swap; · rfl
      rw [if_pos (full ‹_›), List.map_append, List.take_left' (List.length_map ..), option_mapM_id]; rfl
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (game (family M round fine more Known) (k := 10 + fields) (fun x => ((List.length_append ..).trans_le (add_le_add le_rfl (narrow x))).trans (le_max_right ..)) (Fine := fun g => fine (pieceOf g)) rare (aim · |>.1) (aim · |>.2) (n := k) (party := fun c s => (provider s).map id (told c)) (answer := once)
    (res := fun c log r => ∃ x ∈ r, ∃ q, (q, true) ∈ x.2.1 ∧ ¬ ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, IsRight w g q x.1.2.1 (mark x.1.2.2.1 (seen' c x.1.2.2.1 x.1.2.2.2 x.2.2) (bitCheck.slot x.1.2.2.1)))
    (E := {p | p}) hc (fun c s => (hp s).map _ _) (fun c v => ?_) fun h c s log sent H sends both ok yes => ?_)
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
  · have ended := both _ List.mem_cons_self
    have good : Game.Good (places more) H := ended.good
    have logged : ∀ x ∈ sent, Logged h H (Compiler.asks h (once c x)) := fun x mx y hy => ended.logged y (List.mem_flatMap.2 ⟨x, mx, hy⟩)
    obtain ⟨x, me, q, mem, no⟩ := yes
    obtain ⟨⟨p, o, π, evidence⟩, mv₀, rfl⟩ := List.mem_map.1 me
    have shown : ¬ (family M round fine more Known).Clean (short (fn h)) H := fun nb => by
      have l₀ := logged _ mv₀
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
      have known {f d} (m : d ∈ [(aim c).1, (aim c).2]) (q : Framed H f (digOfDigest d)) : Told more (gate (who π)) f d log :=
        let ⟨L, s, e, k⟩ := (both d m).first; ⟨h, L, H, good, s, e, l₀.1.1, eb.1, q.imp fun _ q => ⟨q.1, k _ q.2⟩⟩
      refine no (gives _ _ π _ _ _ _ fun at' => ?_); rw [at'] at my frames ⊢
      refine ⟨w, (ended.extractor _ _ (p false).1.1 my.1 my.2).trans ew, ⟨known (.head _) frames.1, right.1⟩, fun l hl => ?_⟩
      obtain ⟨z, hl⟩ := Option.ite_none_right_eq_some.1 hl; obtain rfl := Option.some.inj hl
      refine ⟨known (by simp) (z ▸ frames.2), g, ((both (aim c).2 (by simp)).extractor _ _ (p true).1.1 (z ▸ my'.1) my'.2).trans eg, fun u mem' => right.2 u ?_⟩
      split at mem'; swap; · cases mem'
      rename_i le; dsimp only at mem'
      rw [if_pos (full le), List.map_append, List.take_left' (List.length_map ..), option_mapM_id] at mem'
      rw [if_pos (full le)] at l₀
      generalize hm : List.mapM (m := Option) _ evidence = vs at mem'; cases vs; · cases mem'
      obtain ⟨file, mf, ef⟩ := (mem_of_mapM hm).2 _ mem'
      exact ((slot_read (protocol := (M (who π)).protocol.toProtocol) (Check.does_of_at ef)).2 _ H good fun y hy => l₀.2.2 y (List.mem_flatMap.2 ⟨file, List.mem_append_left _ mf, hy⟩)).2 _ _ s
    refine ⟨shown, (sum_toFinset_le _ _).trans ?_⟩
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 fun x mx => ?_)).trans (by rw [List.length_map, nsmul_eq_mul]; gcongr; exact sends_le ((hp s).map _ _) sends)
    have l := logged x mx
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
