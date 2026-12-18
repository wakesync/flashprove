-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PolicySome.lean: Roster.besideKeys‡, with the files of some slots. After KL/PolicyRoster and KL/AnySome. -/
import KL.PolicyRoster
import KL.AnyAt
noncomputable section
namespace KL.AnyFiles
open KL.OneLog KL.Visit FlashProve FlashProve.Compiler FlashProve.Compiler.Proof VerifiableInference HashCore HashCore.Game OffString Counted
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N O V I : Type} [DecidableEq N] {M : I → Member N O V} {round total : ℝ≥0∞} {fine more} {Known : I → Step → Game.Log → Prop} (R : Roster M round total fine more Known)
  {J : Type} {queries tests : ℕ} (lone : J → Aside N round total more queries)
local notation "Z" => families M fine more Known lone
local notation "price" => tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))
include R
/-- **Many proofs, each at a member and under a told pair, beside checks without a batch, with the files of some slots.** -/
theorem Roster.besideSome [Inhabited O] (leafy : ∀ i, Leafy (M i).protocol) {string} (rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ string) {variants : List Token → List (List Token)} {n fields t : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (narrow : ∀ x, (more x).length ≤ fields)
    (gate : I → DeterministicOracleAlgorithm Bool) (brief : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (Compiler.asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H)
    [Fintype J] {F X Shared Read W G A : Type} (told : A → List Commitment) (count : ∀ a, (told a).length ≤ 7 + t) (under : Commitment × A → F → Commitment × Commitment)
    (among : ∀ c π, (under c π).1 ∈ c.1 :: told c.2 ∧ (under c π).2 ∈ c.1 :: told c.2) (run : A → X → Check Unit) (who : F → I) (files : F → ProofFiles × LinkFiles) (mark : F → Option (Option V) → Read) (mark' : X → Read)
    {shared : F ⊕ X → Shared} {slot : F ⊕ X → ℕ} {check : Commitment × A → List Token → List Token → F ⊕ X → DeterministicOracleAlgorithm Bool}
    {read : Commitment × A → Shared → List Bytes → DeterministicOracleAlgorithm (ℕ → Option Read)} {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option G} {IsRight}
    (slots : ∀ π, slot (.inl π) = number (((files π).1.client.drop 1).take 4))
    (checks : ∀ h c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o (.inl π)) = ((gate (who π)).evaluate h && (Check.at h ((M (who π)).client (under c π).1 p o (files π))).isSome))
    (reads : ∀ h c π evidence slot,
      DeterministicOracleAlgorithm.evaluate h (read c (shared (.inl π)) evidence) slot = some (mark π (if (files π).1.safeguardCommitment = (under c π).2 then some (if (gate (who π)).evaluate h then (Check.at h ((M (who π)).opened (under c π) (files π) evidence)).bind (·.lookup slot) else none) else none)))
    (alone : ∀ h c x, (∀ p o, DeterministicOracleAlgorithm.evaluate h (check c p o (.inr x)) = (Check.at h (run c.2 x)).isSome) ∧
      ∀ evidence slot, DeterministicOracleAlgorithm.evaluate h (read c (shared (.inr x)) evidence) slot = some (mark' x))
    (gives : ∀ c log π p o r, ∀ w ∈ (M (who π)).model.extractor (M (who π)).extract (under c π).1 log, Told more (gate (who π)) (M (who π)).model.frame (under c π).1 log ∧ (M (who π)).claim w p o →
      (∀ u ∈ r, Told more (gate (who π)) (M (who π)).guard.frame (under c π).2 log ∧ ∃ g ∈ (M (who π)).guard.extractor (M (who π)).extract' (under c π).2 log, ∀ v ∈ u, (M (who π)).IsRight w g p o v) → ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, IsRight w g p o (mark π r))
    (extra : ∀ a x, Extra M fine more Known tests lone (run a x) (told a) fun log => ∀ c p o, ∃ w ∈ e c log, ∃ g ∈ e' a log, IsRight w g p o (mark' x)) :
    VerdictsSoundAdaptiveAtEach (⟨F ⊕ X, Shared, List Bytes, Read, shared, slot, check, read⟩ : BitCheck A) variants e e' IsRight
      fun q k => (Fintype.card J + 1 : ℕ) * (q * round + k * price) + string + collisionErrorAt (10 + fields + t) (q + k * (tests + queries + n * 35 + 2 ^ 32 * 34)) := by
  intro cq pq k State committer hc provider hp
  let bitCheck : BitCheck A := ⟨F ⊕ X, Shared, List Bytes, Read, shared, slot, check, read⟩
  let plain (c : Commitment × A) (π : F) := (M (who π)).batch ((under c π).1, (files π).1.safeguardCommitment) (files π).1 (files π).2
  let batch (c) (π : F) := liftM (gate (who π)) >>= fun ok : Bool => if ok then plain c π else failure
  have gated h c π : Check.at h (batch c π) = _ ∧ Check.asked h (batch c π) = _ := gated (gate (who π)) (plain c π) h
  let once (c : Commitment × A) (v : List Token × List Token × (F ⊕ X) × List Bytes) : DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × V))) :=
    v.2.2.1.elim (fun π => (M (who π)).protocol.thenAll (batch c π) false (variants v.1) v.2.1 (files π).1 (v.2.2.2 ++ .replicate ((M (who π)).slots - v.2.2.2.length) []))
      fun x => (run c.2 x).run >>= fun r => pure ((variants v.1).map (·, r.isSome), [])
  let seen' (c : Commitment × A) (π : F ⊕ X) (y : List Bytes) (r : List (Option (ℕ × V))) (slot : ℕ) :=
    π.elim (fun π => mark π (if (files π).1.safeguardCommitment = (under c π).2 then some ((if y.length ≤ (M (who π)).slots then ((r.take y.length).mapM id).getD [] else []).lookup slot) else none)) mark'
  let said (c : Commitment × A) (v : List Token × List Token × (F ⊕ X) × List Bytes) (r : List (List Token × Bool) × List (Option (ℕ × V))) : List (List Token × Bool) × (ℕ → Option Read) :=
    ((variants v.1).map fun p => (p, decide ((p, true) ∈ r.1)), fun slot => some (seen' c v.2.2.1 v.2.2.2 r.2 slot))
  have full {y : List Bytes} {s} (le : y.length ≤ s) : (y ++ List.replicate (s - y.length) []).length = s := by simp; omega
  have same : ∀ h (c : Commitment × A) v, (bitCheck.answer variants c v).evaluate h = said c v ((once c v).evaluate h) := by
    rintro h c ⟨p, o, π | x, evidence⟩ <;> rw [evaluate_answer]; swap
    · refine Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) (((alone h c x).1 v o).trans (Bool.eq_iff_iff.2 ?_))) (funext ((alone h c x).2 evidence))
      simp only [once, Sum.elim_inr, evaluate_bind, evaluate_pure, Check.at]; simp [vm]
    refine Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) ((checks h c v o π).trans (Bool.eq_iff_iff.2 ?_))) (funext fun slot => (reads h c π evidence slot).trans (congrArg (some <| mark π ·) ?_)) <;> dsimp only [once, Sum.elim_inl]
    · rw [decide_eq_true_iff, thenAll_yes h vm, (gated ..).1]
      cases (gate (who π)).evaluate h; · simp
      rw [Bool.true_and, Member.client, Check.at_bind]; rfl
    · by_cases z : (files π).1.safeguardCommitment = (under c π).2; swap; · rw [if_neg z, if_neg z]
      rw [if_pos z, if_pos z, thenAll_evaluate, (gated ..).1]
      cases (gate (who π)).evaluate h; · simp
      rw [if_pos rfl, if_pos rfl, Member.opened, Check.at_bind]
      simp only [plain, z, Check.at_bind, Check.at_guard, Check.at_mapM]
      cases Check.at h ((M (who π)).batch (under c π) (files π).1 (files π).2); · simp
      simp only [Option.elim_some, Option.bind_some]
      split; swap; · rfl
      rw [if_pos (full ‹_›), List.map_append, List.take_left' (List.length_map ..), option_mapM_id, Option.bind_some]
      cases List.mapM (m := Option) _ evidence <;> rfl
  rw [← Fintype.card_option]
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (games Z (X := places more) (k := 10 + fields) (fun i => by cases i <;> rfl) (fun x => (List.length_append ..).trans_le (add_le_add le_rfl (narrow x))) (Fine := fun g => fine (pieceOf g)) rare (·.1) (told ·.2) (count ·.2)
    (n := k) (party := fun c s => (provider s).map id (said c)) (answer := once) (Lost := fun c log x r => ∃ q, (q, true) ∈ r.1 ∧ ¬ ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, IsRight w g q x.2.1 (seen' c x.2.2.1 x.2.2.2 r.2 (slot x.2.2.1)))
    hc (fun c s => (hp s).map _ _) ?_ ?_ ?_)
  · show eventProbability ((committer.withQueryLog.bind fun a => ((provider a.1.2).interact (bitCheck.answer variants a.1.1)).bind fun r => .done (e a.1.1.1 a.2, e' a.1.1.2 a.2, r)).run h) _ ≤ _
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine ManyProofsKit.ep_bind_le fun a => ?_
    rw [ep_map, ep_map]
    refine AdaptiveParty.interact_move id (said a.1.1) h _ _ (same h _) _ _ _ ?_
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
  · rintro c ⟨p, o, π | x, evidence⟩; swap
    · exact FewAlg.queryBound (Q := Any) (FewAlg.bind (extra ..).1 (fun _ _ => trivial) (by omega))
    refine thenAll_bound (protocol := (M (who π)).protocol.toProtocol) (check := batch c π) (rest := fun _ => failure) ?_ ⟨R.slots _, le_rfl⟩ (wide _)
    rw [OptionT.run_bind, Option.elimM]
    have := FewAlg.queryBound (show FewAlg (batch c π).run (tests + queries) _ from Counted.step (Q := Any) (liftC (brief _)) (fun ok _ => by cases ok; exacts [failC, few_le (few ..) (by omega)]) (by omega))
    rw [← bind_pure (OptionT.run _)] at this
    exact bound_swap (k := 0) (fun b m _ => by cases b <;> cases m <;> trivial) _ _ this
  · rintro h c log ⟨p, o, π | x, evidence⟩ qs H all ok l₀ ⟨q, mem, no⟩ <;> dsimp only [once, seen', Sum.elim_inl, Sum.elim_inr] at mem no l₀; swap
    · rw [evaluate_bind, evaluate_pure] at mem; rw [asks_bind] at l₀
      obtain ⟨_, -, z⟩ := List.mem_map.1 mem; obtain ⟨⟨⟩, ran⟩ := Option.isSome_iff_exists.1 (Prod.mk.inj z).2
      exact not_forall.1 fun nb => no ((extra c.2 x).2.2 _ h log qs H _ (fun d m => all d (.tail _ m)) ok (Check.does_of_at ran) (logged_append.1 l₀).1 nb ..)
    have both := And.intro (all _ (among c π).1) (all _ (among c π).2); have good := both.1.good
    refine ⟨none, fun nb => ?_⟩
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
    obtain ⟨frames, y, y', ⟨my, my'⟩, w, ew, each⟩ := R.shows (who π) good (opens _ _ _ l₀.1.1 eb.1) both.1.of ok nb (Check.does_of_at eb.2) l₀.1.2
    have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
    obtain ⟨g, eg, right⟩ := each _ lt _ s q' rfl holds
    have p := (R.priced (who π) (pieceOf (short (fn h)))).1
    have known {f d} (m : Ended (places more) (cq + pq) h d log qs H) (q : Framed H f (digOfDigest d)) : Told more (gate (who π)) f d log :=
      let ⟨L, s, e, k⟩ := m.first; ⟨h, L, H, good, s, e, l₀.1.1, eb.1, q.imp fun _ q => ⟨q.1, k _ q.2⟩⟩
    refine no (gives _ _ π _ _ _ w ((both.1.extractor _ _ (p false).1.1 my.1 my.2).trans ew) ⟨known both.1 frames.1, right.1⟩ fun u hu => ?_)
    obtain ⟨z, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hu
    refine ⟨known both.2 (z ▸ frames.2), g, (both.2.extractor _ _ (p true).1.1 (z ▸ my'.1) my'.2).trans eg, fun u hu => right.2 u ?_⟩
    have within := mem_of_lookup_nat hu
    rw [slots] at within; split at within; swap; · cases within
    rename_i le; dsimp only at within
    rw [if_pos (full le), List.map_append, List.take_left' (List.length_map ..), option_mapM_id] at within
    rw [if_pos (full le)] at l₀
    generalize hm : List.mapM (m := Option) _ evidence = vs at within; cases vs; · cases within
    obtain ⟨file, mf, ef⟩ := (mem_of_mapM hm).2 _ within
    exact ((slot_read (protocol := (M (who π)).protocol.toProtocol) (Check.does_of_at ef)).2 _ H good fun y hy => l₀.2.2 y (List.mem_flatMap.2 ⟨file, List.mem_append_left _ mf, hy⟩)).2 _ _ s
  · rintro i h c ⟨p, o, π | x, evidence⟩ H good shown l <;> dsimp only [once, Sum.elim_inl, Sum.elim_inr] at l ⊢; swap
    · rw [asks_bind, asks_pure, List.append_nil] at l ⊢; exact (extra c.2 x).2.1 i h H good shown l
    rw [thenAll_asks] at l ⊢
    rw [List.map_append, List.sum_append, Family.weight_silent _ _ H (qs := Option.elim ..) ?_, add_zero]
    · refine gate_costs lone (brief _) (fun l yes => ?_) (logged_append.1 l).1
      cases i; · exact R.costs _ good (opens _ _ _ l yes) shown _ _
      refine (R.walksAfter (leafy _) (Member.front_walks _) _ _ _ ⟨_, _, _, (lone _).caps⟩ _ h H good).mono ?_
      exact le_add_right (le_of_eq_of_le (by simp [soloCap, label, Step, Bool.exists_bool, Option.exists]; ring) (add_le_add ((lone _).pays (n := 3) (by decide)) le_rfl))
    cases Check.at h (batch c π) with
    | none => exact silent_nil
    | some b =>
      refine silent_append.2 ⟨fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent (M (who π)).protocol.toProtocol false p _ _ b h y hy, ?_⟩
      split; exacts [fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent (M (who π)).protocol.toProtocol b file h y hy, silent_nil]
end KL.AnyFiles
