-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PolicyRoster
import KL.RootTurnsKeys

/-! Proofs at any members under commitments that are named at any time: what they cost any family, and what they show on the last log. After the implementation's Roster.bench. -/

set_option autoImplicit false
set_option backward.do.legacy true
noncomputable section
namespace KL.AnyFiles
open KL.OneLog KL.Visit FlashProve FlashProve.Compiler FlashProve.Compiler.Proof VerifiableInference HashCore HashCore.Game OffString Counted
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes

def labelCap (round total : ℝ≥0∞) (l : String) : ℝ≥0∞ := if l = "sample" ∨ l = "sample2" ∨ l = "sample3" then round else if ∃ k, l = label k then total else ⊤

theorem labelCap_sum (round total) : (checkLabels.map (labelCap round total)).sum = 7 * round + 5 * total := by
  have a : labelCap round total "weights" = total := (if_neg (by decide)).trans (if_pos ⟨some (false, some false), rfl⟩)
  have b : labelCap round total "link" = total := (if_neg (by decide)).trans (if_pos ⟨some (false, some true), rfl⟩)
  have c : labelCap round total "safeguard" = total := (if_neg (by decide)).trans (if_pos ⟨some (true, some false), rfl⟩)
  have d : labelCap round total "link2" = total := (if_neg (by decide)).trans (if_pos ⟨some (true, some true), rfl⟩)
  have e : labelCap round total "batch" = total := (if_neg (by decide)).trans (if_pos ⟨none, rfl⟩)
  have f : labelCap round total "sample" = round := if_pos (.inl rfl)
  have g : labelCap round total "sample2" = round := if_pos (.inr (.inl rfl))
  have i : labelCap round total "sample3" = round := if_pos (.inr (.inr rfl))
  simp only [checkLabels, List.map, List.sum_cons, List.sum_nil, a, b, c, d, e, f, g, i]; ring

/-- A kind of checks with its family: their cost in any family, and what a wrong reading shows. -/
def Desk {A : Type} (X : Bytes → List Dig) (round total : ℝ≥0∞) (tests : ℕ) (Fine : Game.Fn → Prop) (B : BitCheck A) (variants : List Token → List (List Token))
    (IsRight : QueryLog → Commitment × A → List Token → List Token → B.Reading → Prop) : Prop :=
  ∃ (b : Visit.Book) (plain : Commitment × A → List Token × List Token × B.ClientFiles × B.Evidence → DeterministicOracleAlgorithm (List (List Token × Bool) × (ℕ → Option B.Reading))),
    b.Z.X = X ∧ b.Z.bound = round ∧ b.T = labelCap round total ∧ ∀ c x, (∀ h, endRule.on h = h → (B.answer variants c x).evaluate h = (plain c x).evaluate h) ∧ FewAlg (plain c x) (2 ^ 49) Any ∧
      (∀ b : Visit.Book, b.Z.bound ≤ round → ∀ h H, Game.Good b.Z.X H → Logged h H (Compiler.asks h (plain c x)) → ((Compiler.asks h (plain c x)).map (b.Z.weight (short (fn h)) H)).sum ≤ tests * round + (checkLabels.map b.T).sum) ∧
      ∀ h q H log, (∀ d, Ended X q h d log [] H) → Fine (short (fn h)) → Logged h H (Compiler.asks h (plain c x)) →
        (∃ p, (p, true) ∈ ((plain c x).evaluate h).1 ∧ ∃ r ∈ ((plain c x).evaluate h).2 (B.slot x.2.2.1), ¬ IsRight log c p x.2.1 r) → ¬ b.Z.Clean (short (fn h)) H

theorem Desk.offRule {C X round total tests Fine} {A : BitCheck C} {check read variants} {right : QueryLog → Commitment × C → List Token → List Token → A.Reading → Prop} (s : Desk X round total tests Fine { A with check, read } variants right)
    (same : ∀ h, endRule.on h = h → (∀ c p o π, (A.check c p o π).evaluate h = (check c p o π).evaluate h) ∧ ∀ c x y, (A.read c x y).evaluate h = (read c x y).evaluate h) :
    Desk X round total tests Fine A variants right := by
  obtain ⟨b, plain, u, v, w, k⟩ := s
  refine ⟨b, plain, u, v, w, fun c x => ⟨fun h e => .trans ?_ ((k c x).1 h e), (k c x).2⟩⟩
  obtain ⟨_, _, _, _⟩ := x; simp only [evaluate_answer, same h e]

theorem gate_pays {α N : Type} [DecidableEq N] {Z : Family N} {round tests} (le : Z.bound ≤ round) {gate : DeterministicOracleAlgorithm Bool} (brief : Few gate tests Any) {x : Check α} {h H g B} (k : Check.Costs h H (Z.weight g H) x B) :
    Check.Costs h H (Z.weight g H) (liftM gate >>= fun ok : Bool => if ok then x else failure) (tests * round + B) := fun l => by
  rw [(gated ..).2] at l ⊢; rw [logged_append] at l; rw [List.map_append, List.sum_append]
  refine add_le_add ((List.sum_le_card_nsmul _ round (List.forall_mem_map.2 fun _ _ => iSup₂_le fun _ _ => (Family.price_le ..).trans le)).trans (by rw [List.length_map, nsmul_eq_mul]; gcongr; exact asks_le brief)) ?_
  split; swap; · exact zero_le
  rw [if_pos ‹_›] at l; exact k l.2

variable {N O V I : Type} [DecidableEq N] {M : I → Member N O V} {round total : ℝ≥0∞} {fine more} {Known : I → Step → Game.Log → Prop} (R : Roster M round total fine more Known)
include R
theorem Roster.mildCaps (g) : Caps (family M round fine more Known) g (labelCap round (total + 3 * (1 / 2 ^ 256))) := fun l st d L => by
  have up (e : Bytes → List ℝ≥0∞) (o) : (e o).sum ≤ most e := le_iSup (fun o => (e o).sum) o
  have key k : ((family M round fine more Known).start g ((firstInput (label k) st, d) :: L)).errors.sum ≤ k.elim (total + 3 * (1 / 2 ^ 256)) fun q => q.2.elim round fun _ => total + 3 * (1 / 2 ^ 256) := by
    show (dite ..: Spot N).errors.sum ≤ _
    split; swap
    · split; swap; · exact zero_le
      rename_i e; obtain ⟨-, -, _, -, a⟩ := e.choose_spec
      exact (label_ne a.symm).elim
    rename_i e; obtain ⟨⟨r, a⟩, -⟩ := e.choose_spec; generalize e.choose.1 = i, e.choose.2 = j at a
    obtain rfl : k = j := by rcases j with _ | ⟨_, _ | _⟩; exacts [(first_inj a.2.1).1, (first_inj a.2).1, (first_inj a.2.1).1]
    have p := (R.priced i (pieceOf g)).2.2
    rcases k with _ | ⟨_ | _, _ | _ | _⟩
    · exact (up ..).trans ((le_add_self.trans le_self_add).trans p)
    · exact (add_zero _).le
    · exact (up ..).trans ((le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans p)
    · exact (up ..).trans ((le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans p)
    · exact (add_zero _).le
    · exact (up ..).trans ((le_self_add.trans (le_add_self.trans (le_self_add.trans le_self_add))).trans p)
    · exact (up ..).trans ((le_add_self.trans (le_add_self.trans (le_self_add.trans le_self_add))).trans p)
  unfold labelCap; split_ifs with a b
  · obtain rfl | rfl | rfl := a
    exacts [key (some (false, none)), key (some (true, none)), (members_three R g ..).trans_eq (if_pos rfl)]
  · obtain ⟨k, rfl⟩ := b
    rcases k with _ | ⟨_ | _, _ | _⟩
    exacts [key _, (a (.inl rfl)).elim, key _, (a (.inr (.inl rfl))).elim, key _]
  · exact le_top

theorem Roster.deskAll [Inhabited O] (leafy : ∀ i, Leafy (M i).protocol) {variants : List Token → List (List Token)} {n queries tests : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (brisk : tests + queries + n * 35 + 2 ^ 32 * 34 ≤ 2 ^ 49)
    (gate : I → DeterministicOracleAlgorithm Bool) (brief : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (Compiler.asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H)
    {F Shared Read A : Type} (under : Commitment × A → F → Commitment × Commitment) (who : F → I) (files : F → ProofFiles × LinkFiles) (mark : F → Option (Option V) → Read)
    {shared : F → Shared} {slot : F → ℕ} {check : Commitment × A → List Token → List Token → F → DeterministicOracleAlgorithm Bool}
    {read : Commitment × A → Shared → List Bytes → DeterministicOracleAlgorithm (ℕ → Option Read)} {IsRight : QueryLog → Commitment × A → List Token → List Token → Read → Prop}
    (slots : ∀ π, slot π = number (((files π).1.client.drop 1).take 4))
    (checks : ∀ h c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((gate (who π)).evaluate h && (Check.at h ((M (who π)).client (under c π).1 p o (files π))).isSome))
    (reads : ∀ h c π evidence slot,
      DeterministicOracleAlgorithm.evaluate h (read c (shared π) evidence) slot = some (mark π (if (files π).1.safeguardCommitment = (under c π).2 then some (if (gate (who π)).evaluate h then ((M (who π)).unveil (under c π) (files π) evidence).evaluate h slot else none) else none)))
    (gives : ∀ c log π p o r, ∀ w ∈ (M (who π)).model.extractor (M (who π)).extract (under c π).1 log, Told more (gate (who π)) (M (who π)).model.frame (under c π).1 log ∧ (M (who π)).claim w p o →
      (∀ u ∈ r, Told more (gate (who π)) (M (who π)).guard.frame (under c π).2 log ∧ ∃ g ∈ (M (who π)).guard.extractor (M (who π)).extract' (under c π).2 log, ∀ v ∈ u, (M (who π)).IsRight w g p o v) → IsRight log c p o (mark π r)) :
    Desk (places more) round (total + 3 * (1 / 2 ^ 256)) tests (fun g => fine (pieceOf g)) (⟨F, Shared, List Bytes, Read, shared, slot, check, read⟩ : BitCheck A) variants IsRight := by
  let bitCheck : BitCheck A := ⟨F, Shared, List Bytes, Read, shared, slot, check, read⟩
  let plain (c : Commitment × A) (π : F) := (M (who π)).batch ((under c π).1, (files π).1.safeguardCommitment) (files π).1 (files π).2
  let batch (c) (π : F) := liftM (gate (who π)) >>= fun ok : Bool => if ok then plain c π else failure
  have gated h c π : Check.at h (batch c π) = (if (gate (who π)).evaluate h then Check.at h (plain c π) else none) ∧
      Check.asked h (batch c π) = Compiler.asks h (gate (who π)) ++ if (gate (who π)).evaluate h then Check.asked h (plain c π) else [] := by
    rw [Check.asked_bind, Check.at_bind, Check.at_liftM, show Check.asked h (liftM (gate (who π))) = _ from (Check.does_liftM.2 ⟨rfl, rfl⟩).2]
    cases (gate (who π)).evaluate h <;> exact ⟨rfl, rfl⟩
  let once (c : Commitment × A) (v : List Token × List Token × F × List Bytes) : DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × V))) :=
    (M (who v.2.2.1)).protocol.thenAll (batch c v.2.2.1) false (variants v.1) v.2.1 (files v.2.2.1).1 v.2.2.2
  let seen' (c : Commitment × A) (π : F) (r : List (Option (ℕ × V))) (slot : ℕ) := if (files π).1.safeguardCommitment = (under c π).2 then some (((M (who π)).protocol.together r).bind (·.lookup slot)) else none
  let said (c : Commitment × A) (v : List Token × List Token × F × List Bytes) (r : List (List Token × Bool) × List (Option (ℕ × V))) : List (List Token × Bool) × (ℕ → Option Read) :=
    ((variants v.1).map fun p => (p, decide ((p, true) ∈ r.1)), fun slot => some (mark v.2.2.1 (seen' c v.2.2.1 r.2 slot)))
  have same : ∀ h (c : Commitment × A) v, (bitCheck.answer variants c v).evaluate h = said c v ((once c v).evaluate h) := by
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
  refine ⟨⟨N, family M round fine more Known, labelCap round (total + 3 * (1 / 2 ^ 256)), R.mildCaps⟩, fun c v => once c v >>= fun r => pure (said c v r), rfl, rfl, rfl, fun c v => ⟨fun h _ => by rw [same, evaluate_bind, evaluate_pure], FewAlg.bind (few_of_bound ?_) (fun _ _ => trivial) (le_of_eq_of_le (add_zero _) brisk),
    fun b le h H good l => ?_, ?_⟩⟩
  · refine thenAll_bound (protocol := (M (who v.2.2.1)).protocol.toProtocol) (check := batch c v.2.2.1) (rest := fun _ => failure) ?_ ⟨R.slots _, le_rfl⟩ (wide _)
    rw [OptionT.run_bind, Option.elimM]
    have := FewAlg.queryBound (show FewAlg (batch c v.2.2.1).run (tests + queries) _ from Counted.step (Q := Any) (liftC (brief _)) (fun ok _ => by cases ok; exacts [failC, few_le (few ..) (by omega)]) (by omega))
    rw [← bind_pure (OptionT.run _)] at this
    exact bound_swap (k := 0) (fun b m _ => by cases b <;> cases m <;> trivial) _ _ this
  · rw [asks_bind, asks_pure, List.append_nil] at l ⊢
    exact then_costs l (gate_pays le (brief _) (R.walksAfter (leafy _) (Member.front_walks _) _ _ _ b _ h H good))
  obtain ⟨p, o, π, evidence⟩ := v
  rintro h qn H log both ok l₀ ⟨q, mem, u, mu, no⟩ nb
  rw [asks_bind, asks_pure, List.append_nil] at l₀
  simp only [evaluate_bind, evaluate_pure] at mem mu
  obtain rfl := Option.some.inj mu
  clear mu
  obtain ⟨_, -, z⟩ := List.mem_map.1 mem; obtain ⟨rfl, z'⟩ := Prod.mk.inj z; replace mem := of_decide_eq_true z'; clear z z'
  have ended := both (under c π).1
  have good : Game.Good (places more) H := ended.good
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
  have told {f d} (q : Framed H f (digOfDigest d)) : Told more (gate (who π)) f d log :=
    let ⟨L, s, e, k⟩ := (both d).first; ⟨h, L, H, good, s, e, l₀.1.1, eb.1, q.imp fun _ q => ⟨q.1, k _ q.2⟩⟩
  refine no (gives _ _ π _ _ _ w ((ended.extractor _ _ (p false).1.1 my.1 my.2).trans ew) ⟨told frames.1, right.1⟩ fun u hu => ?_)
  obtain ⟨z, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hu
  refine ⟨told (z ▸ frames.2), g, ((both (under c π).2).extractor _ _ (p true).1.1 (z ▸ my'.1) my'.2).trans eg, fun u hu => right.2 u ?_⟩
  obtain ⟨verdicts, ht, hl⟩ := Option.bind_eq_some_iff.1 hu
  obtain ⟨vs, hm, hp'⟩ := Option.bind_eq_some_iff.1 ht
  split at hp'
  swap
  · cases hp'
  obtain rfl := Option.some.inj hp'
  rw [slots] at hl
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

theorem Roster.deskSome [Inhabited O] (leafy : ∀ i, Leafy (M i).protocol) {variants : List Token → List (List Token)} {n queries tests : ℕ} (wide : ∀ prompt, (variants prompt).length ≤ n)
    (few : ∀ i c files links, Few ((M i).batch c files links) queries Any) (brisk : tests + queries + n * 35 + 2 ^ 32 * 34 ≤ 2 ^ 49)
    (gate : I → DeterministicOracleAlgorithm Bool) (brief : ∀ i, Few (gate i) tests Any) (opens : ∀ i h H, Logged h H (Compiler.asks h (gate i)) → (gate i).evaluate h = true → ∀ k, Known i k H)
    {F Shared Read A : Type} (under : Commitment × A → F → Commitment × Commitment) (who : F → I) (files : F → ProofFiles × LinkFiles) (mark : F → Option (Option V) → Read)
    {shared : F → Shared} {slot : F → ℕ} {check : Commitment × A → List Token → List Token → F → DeterministicOracleAlgorithm Bool}
    {read : Commitment × A → Shared → List Bytes → DeterministicOracleAlgorithm (ℕ → Option Read)} {IsRight : QueryLog → Commitment × A → List Token → List Token → Read → Prop}
    (slots : ∀ π, slot π = number (((files π).1.client.drop 1).take 4))
    (checks : ∀ h c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = ((gate (who π)).evaluate h && (Check.at h ((M (who π)).client (under c π).1 p o (files π))).isSome))
    (reads : ∀ h c π evidence slot,
      DeterministicOracleAlgorithm.evaluate h (read c (shared π) evidence) slot = some (mark π (if (files π).1.safeguardCommitment = (under c π).2 then some (if (gate (who π)).evaluate h then (Check.at h ((M (who π)).opened (under c π) (files π) evidence)).bind (·.lookup slot) else none) else none)))
    (gives : ∀ c log π p o r, ∀ w ∈ (M (who π)).model.extractor (M (who π)).extract (under c π).1 log, Told more (gate (who π)) (M (who π)).model.frame (under c π).1 log ∧ (M (who π)).claim w p o →
      (∀ u ∈ r, Told more (gate (who π)) (M (who π)).guard.frame (under c π).2 log ∧ ∃ g ∈ (M (who π)).guard.extractor (M (who π)).extract' (under c π).2 log, ∀ v ∈ u, (M (who π)).IsRight w g p o v) → IsRight log c p o (mark π r)) :
    Desk (places more) round (total + 3 * (1 / 2 ^ 256)) tests (fun g => fine (pieceOf g)) (⟨F, Shared, List Bytes, Read, shared, slot, check, read⟩ : BitCheck A) variants IsRight := by
  let bitCheck : BitCheck A := ⟨F, Shared, List Bytes, Read, shared, slot, check, read⟩
  let plain (c : Commitment × A) (π : F) := (M (who π)).batch ((under c π).1, (files π).1.safeguardCommitment) (files π).1 (files π).2
  let batch (c) (π : F) := liftM (gate (who π)) >>= fun ok : Bool => if ok then plain c π else failure
  have gated h c π : Check.at h (batch c π) = _ ∧ Check.asked h (batch c π) = _ := gated (gate (who π)) (plain c π) h
  let once (c : Commitment × A) (v : List Token × List Token × F × List Bytes) : DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × V))) :=
    (M (who v.2.2.1)).protocol.thenAll (batch c v.2.2.1) false (variants v.1) v.2.1 (files v.2.2.1).1 (v.2.2.2 ++ .replicate ((M (who v.2.2.1)).slots - v.2.2.2.length) [])
  let seen' (c : Commitment × A) (π : F) (y : List Bytes) (r : List (Option (ℕ × V))) (slot : ℕ) :=
    mark π (if (files π).1.safeguardCommitment = (under c π).2 then some ((if y.length ≤ (M (who π)).slots then ((r.take y.length).mapM id).getD [] else []).lookup slot) else none)
  let said (c : Commitment × A) (v : List Token × List Token × F × List Bytes) (r : List (List Token × Bool) × List (Option (ℕ × V))) : List (List Token × Bool) × (ℕ → Option Read) :=
    ((variants v.1).map fun p => (p, decide ((p, true) ∈ r.1)), fun slot => some (seen' c v.2.2.1 v.2.2.2 r.2 slot))
  have full {y : List Bytes} {s} (le : y.length ≤ s) : (y ++ List.replicate (s - y.length) []).length = s := by simp; omega
  have same : ∀ h (c : Commitment × A) v, (bitCheck.answer variants c v).evaluate h = said c v ((once c v).evaluate h) := by
    rintro h c ⟨p, o, π, evidence⟩; rw [evaluate_answer]
    refine Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) ((checks h c v o π).trans (Bool.eq_iff_iff.2 ?_))) (funext fun slot => (reads h c π evidence slot).trans (congrArg (some <| mark π ·) ?_)) <;> dsimp only [once]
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
  refine ⟨⟨N, family M round fine more Known, labelCap round (total + 3 * (1 / 2 ^ 256)), R.mildCaps⟩, fun c v => once c v >>= fun r => pure (said c v r), rfl, rfl, rfl, fun c v => ⟨fun h _ => by rw [same, evaluate_bind, evaluate_pure], FewAlg.bind (few_of_bound ?_) (fun _ _ => trivial) (le_of_eq_of_le (add_zero _) brisk),
    fun b le h H good l => ?_, ?_⟩⟩
  · refine thenAll_bound (protocol := (M (who v.2.2.1)).protocol.toProtocol) (check := batch c v.2.2.1) (rest := fun _ => failure) ?_ ⟨R.slots _, le_rfl⟩ (wide _)
    rw [OptionT.run_bind, Option.elimM]
    have := FewAlg.queryBound (show FewAlg (batch c v.2.2.1).run (tests + queries) _ from Counted.step (Q := Any) (liftC (brief _)) (fun ok _ => by cases ok; exacts [failC, few_le (few ..) (by omega)]) (by omega))
    rw [← bind_pure (OptionT.run _)] at this
    exact bound_swap (k := 0) (fun b m _ => by cases b <;> cases m <;> trivial) _ _ this
  · rw [asks_bind, asks_pure, List.append_nil] at l ⊢
    exact then_costs l (gate_pays le (brief _) (R.walksAfter (leafy _) (Member.front_walks _) _ _ _ b _ h H good))
  obtain ⟨p, o, π, evidence⟩ := v
  rintro h qn H log both ok l₀ ⟨q, mem, u, mu, no⟩ nb
  rw [asks_bind, asks_pure, List.append_nil] at l₀
  simp only [evaluate_bind, evaluate_pure] at mem mu
  obtain rfl := Option.some.inj mu
  clear mu
  obtain ⟨_, -, z⟩ := List.mem_map.1 mem; obtain ⟨rfl, z'⟩ := Prod.mk.inj z; replace mem := of_decide_eq_true z'; clear z z'
  have ended := both (under c π).1
  have good : Game.Good (places more) H := ended.good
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
  obtain ⟨frames, y, y', ⟨my, my'⟩, w, ew, each⟩ := R.shows (who π) good (opens _ _ _ l₀.1.1 eb.1) ended.of ok nb (Check.does_of_at eb.2) l₀.1.2
  have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
  obtain ⟨g, eg, right⟩ := each _ lt _ s q' rfl holds
  have p := (R.priced (who π) (pieceOf (short (fn h)))).1
  have known {f d} (m : Ended (places more) qn h d log [] H) (q : Framed H f (digOfDigest d)) : Told more (gate (who π)) f d log :=
    let ⟨L, s, e, k⟩ := m.first; ⟨h, L, H, good, s, e, l₀.1.1, eb.1, q.imp fun _ q => ⟨q.1, k _ q.2⟩⟩
  refine no (gives _ _ π _ _ _ w ((ended.extractor _ _ (p false).1.1 my.1 my.2).trans ew) ⟨known ended frames.1, right.1⟩ fun u hu => ?_)
  obtain ⟨z, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hu
  refine ⟨known (both (under c π).2) (z ▸ frames.2), g, ((both (under c π).2).extractor _ _ (p true).1.1 (z ▸ my'.1) my'.2).trans eg, fun u hu => right.2 u ?_⟩
  have within := mem_of_lookup_nat hu
  rw [slots] at within; split at within; swap; · cases within
  rename_i le; dsimp only at within
  rw [if_pos (full le), List.map_append, List.take_left' (List.length_map ..), option_mapM_id] at within
  rw [if_pos (full le)] at l₀
  generalize hm : List.mapM (m := Option) _ evidence = vs at within; cases vs; · cases within
  obtain ⟨file, mf, ef⟩ := (mem_of_mapM hm).2 _ within
  exact ((slot_read (protocol := (M (who π)).protocol.toProtocol) (Check.does_of_at ef)).2 _ H good fun y hy => l₀.2.2 y (List.mem_flatMap.2 ⟨file, List.mem_append_left _ mf, hy⟩)).2 _ _ s

end KL.AnyFiles
