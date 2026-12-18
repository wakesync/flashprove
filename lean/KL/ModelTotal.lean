-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelTotal.lean: the honest values keep the safeguard's rules, and a total body makes a total branch. -/
import KL.ModelFillTurn
namespace KL.Ends.Model
open Finset Function FlashProve Spec Request
variable {S : Model} {H : Body.Honest} {most : ℕ} {W : World} {R : ℕ → ℕ → Request} {e : Env} {c s t : ℕ} {Λ : List ℕ → Row} {z : Request → ℕ → ℤ}
theorem wide_lt {j d} (hj : j < S.many) (hd : d < S.channels) : S.channels * j + d < S.channels * S.many := by have := Nat.mul_le_mul_left S.channels hj; rw [Nat.mul_succ] at this; omega
theorem Shaped.figure {g} (h : S.Shaped g) (k) (hk : 5 * k + 5 ≤ S.channels := by omega) : |S.figure g k| < 2 ^ 80 := by
  have a (i) (hi : i < 5 := by omega) := h.1 (S.body.probes + S.spare) (by omega) (5 * k + i) (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have := a 0; have := a 1; have := a 2; have := a 3; have := a 4
  simp only [Model.figure, sum_range_succ, range_zero, sum_empty, abs_lt]; omega
theorem Shaped.bias {g j} (h : S.Shaped g) (x : S.testable) (hj : j < S.many) : |S.bias g j| ≤ if (S.probeAt j).biased then 2 ^ 80 else 0 := by
  unfold Model.bias; split; exacts [(h.figure _ (by have := (x.2 j hj).2.2.1 ‹_›; omega)).le, abs_zero.le]
theorem excess_le {g T b} (ok : S.ok) (q : S.question ≠ 0) (h : S.Shaped g) (B : ∀ key i l n, Bits (T key i l) n) (hit answer capped : ℕ) (few : capped ≠ 0 → S.gauged → S.bears S.rows := by exact (absurd rfl ·)) :
    |S.excessOf g T c s b hit answer capped| < min (2 ^ S.verdictBits) (2 ^ 103) := by
  obtain ⟨⟨-, -, -, -, _, -, sp⟩, _, ⟨-, -, -, -, _⟩, -, -, ⟨-, -, _, vb, -⟩, G⟩ := ok
  obtain ⟨-, -, _, ⟨-, x⟩, -, p1, _⟩ := G q; replace vb := two_pow_le vb
  have one (key i l k) : |T key i l k| ≤ 1 := by have := (B key i l _).le k.lt_succ_self; rw [abs_le]; omega
  have rp (t) : |if 1 ≤ t then T "safeguard/judged" 0 [c, s, t - 1, 1] 0 else 0| ≤ 1 := by split_ifs; exacts [one .., by simp]
  have part (P) [Decidable P] {f : ℕ → ℤ} {a y z : ℤ} (hf : ∀ t, |f t| ≤ a) (hy : |y| ≤ z) : |when P * (∑ t ∈ range S.rows, f t - y)| ≤ 1 * (S.rows * a + z) :=
    abs_mul_le (by unfold when; split_ifs <;> simp) ((abs_sub _ _).trans (add_le_add (abs_sum_le fun t _ => hf t) hy))
  have en (i p t) : |S.endedOf T c s i p t| ≤ 1 * 1 := by
    unfold endedOf; split; swap; simp
    exact abs_mul_le (by split <;> exact one ..) (by split; exacts [by have := (B "safeguard/after" 0 [c, s, t - 1, p] 8).le (k := 7) (by omega); rw [abs_le]; omega, by simp])
  have cb := two_pow_le (show S.capBits ≤ 17 by have := clog_le p1; unfold capBits; omega)
  refine (abs_add_le' (abs_add_le' (abs_add_le' (abs_add_le' (abs_add_le' (A := min (2 ^ S.verdictBits) (2 ^ 103) - 2 ^ 81) ?_ (part _ (fun _ => abs_mul_le (one ..) (one ..)) abs_one.le))
    (part _ (fun _ => abs_mul_le (A := 2 ^ 16) ((abs_sum_le fun _ _ => one ..).trans (by unfold heeded; split <;> omega)) (B := 2 ^ 17 + 1) (by split; exacts [by simp, abs_add_le' (((B _ _ _ _).abs_spell _ _ le_rfl).trans cb) (by split; exacts [by simp, one ..])])) abs_one.le))
    (abs_sum_le (A := 2 ^ 22) fun _ _ => (part _ (fun _ => abs_add_le' (abs_mul_le ((abs_sub _ _).trans (add_le_add (one ..) (rp _))) (one ..)) (en ..)) abs_one.le).trans (by omega)))
    (abs_sum_le (A := 2 ^ 22) fun _ _ => (part _ (fun _ => abs_add_le' (abs_mul_le (rp _) (one ..)) (en ..)) abs_one.le).trans (by omega))) (part _ (z := 2 ^ 21) (fun _ => by split_ifs <;> exact one ..) (abs_le.2 (by unfold enough; split_ifs <;> omega)))).trans_lt (by omega)
  have := x.1.2.2.1; have wa (k) (F : ℕ → ℤ) (f : ∀ t, |F t| ≤ 1) : |S.watchedAt c s T k F| ≤ S.rows * (1 * 1) := abs_sum_le fun t _ => abs_mul_le (one ..) (by split; exacts [f _, by simp])
  split; · exact (abs_mul_le (A := 1) (by unfold when; split_ifs <;> simp) ((abs_sub ..).trans (add_le_add (wa _ _ fun _ => one ..) (h.figure _ (by have := S.shelf_lt (k := 1) (by omega); omega)).le))).trans (by omega)
  rename_i z; unfold polledAt; dsimp only; split; swap
  · split; swap; · rw [abs_zero]; omega
    exact ((abs_sub ..).trans (add_le_add (abs_sum_le fun t _ => abs_mul_le (one ..) (B := 2) (by have := abs_le.1 (one "safeguard/logit" (b - S.upper) [c, s, t] 96); rw [abs_le]; split <;> omega)) abs_one.le)).trans (by omega)
  rename_i k; split; swap; · exact ((abs_sub ..).trans (add_le_add (wa _ _ fun _ => one ..) (h.figure _).le)).trans (by omega)
  have y := (x.2 b k).2.1 (.inr ‹_›); have u := (x.2 b k).2.2.2.2 ‹_›; have := two_pow_le u.2
  have : (S.rows : ℤ) * 2 ^ 82 ≤ 2 ^ S.verdictBits := (few z u.1).elim (fun _ => by omega) fun k => by
    exact_mod_cast k.elim (fun k => (Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two _)).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (add_comm 82 _ ▸ (sp k.1).2.2)))) (·.2.2)
  have := two_pow_le y.2; have := abs_le.1 (h.bias x k)
  refine (led_le (g := id) (A := 2 ^ 60 + 2 ^ 80) (fun t _ => ⟨one .., ?_⟩) (h.figure b).le).trans (by split <;> omega)
  have := (B "safeguard/sums" (S.body.probes - 1) [c, s, t, b] _).spell 0 (S.levelBits + 1) le_rfl; rw [pow_succ] at this; rw [probedAt, abs_le, id]; split_ifs at * <;> omega
namespace Common
variable [Hush] (A : Common S W R Λ z) (q : S.question ≠ 0)
include A q
theorem len (c s) : (R c s).length + S.question ≤ S.rows ∧ 0 < (R c s).promptLength ∧ (R c s).promptLength < (R c s).length ∨ (R c s).promptLength = S.rows ∧ (R c s).length = S.rows :=
  (A.served c s).imp (fun ⟨_, _, _, _, _, p⟩ => by rw [if_neg q] at p; omega) fun k => by simp [k, blank, Request.length]
theorem shutting (he : Ok e) : ∀ a ∈ S.shutting, prime ∣ a.val W e := by
  unfold Model.shutting; split; · nofun
  have := (A.sizes he).2.2.1; have := A.len q (e S.card) (e S.slot)
  have : (R (e S.card) (e S.slot)).length + (S.question + _) ≤ S.shut ∨ (R (e S.card) (e S.slot)).length = S.rows := (A.served (e S.card) (e S.slot)).imp (·.2.2.2.2.2.2 ‹_›) fun k => by simp [k, blank, Request.length]
  refine List.forall_mem_singleton.2 (zero_dvd ?_)
  simp [A.mark, A.judgedAt, closing, q, when, Judged, byPosition_flat A.ok]; intro; split_ifs <;> omega
theorem markRules : S.markRules.Hold W := fun e he => by
  have := A.shaped.1 (e S.line) (by have := he S.line; simp only at this; omega) _ (wide_lt (which_lt he) (A.sizes he).2.2.2.2); have d := size_eq (A.sizes he).2.2.2.2; have := (A.sizes he).2.2.1; have := A.len q (e S.card) (e S.slot)
  have i : e S.stepRule < S.question := by have := he S.stepRule; simp only at this; omega
  simp only [Model.markRules, all_at, at_iff, List.forall_mem_cons, Ex.val_sub, Ex.val_add]
  refine ⟨lay_fit (x := W.guard 0 "safeguard/words" [e S.line, S.channels * e S.which + e S.channel] + 32896) (by simp [A.laid.1, commonKeys, common, Ix.val_on, d]) (by simp [World.guard, Ix.val_on, d]) (by omega), ⟨⟨zero_dvd ?_, nofun⟩, A.bits _ _ _, nofun⟩, ⟨A.shutting q he, nofun⟩, nofun⟩
  rw [back_val A.data A.ok (.inl rfl) (by simp) (A.sizes he).2.2.1, byRule_val i, byRule_val (by simpa)]
  simp [A.mark, when, byPosition_flat A.ok]; split_ifs <;> omega
theorem patternRules : S.patternRules.Hold W := fun e he => by
  rcases S.patterns.eq_zero_or_pos with pt | pt; · rw [Model.patternRules, if_pos pt]; exact at_iff.2 ⟨nofun, List.forall_mem_singleton.2 (A.bits _ _ _)⟩
  have ht := (A.sizes he).2.2.1; have := A.len q (e S.card) (e S.slot)
  have sh (c s t) := A.shaped.2.1 _ ((A.lt c s t).1.trans_le A.ok.2.2.1.2.2.1) (e S.pattern) (by have := he S.pattern; simp only at this; omega)
  have up : S.sunk = 0 ∧ S.anchored.toNat = 0 ∨ S.sunk = 128 ∧ S.anchored.toNat = 1 := by unfold sunk; cases S.anchored <;> simp
  have st (c s t k) (hk : k < 64) : W (cell "safeguard/steps") [c, s, t, e S.pattern, k] = W.guard 0 "safeguard/steps" [S.tokenAt W.guard (R c s) t, e S.pattern, k] := by
    rw [A.laid.2 _ (by simp) _ _ (by have := sh c s t k hk; simp [store, abs_le]; omega)]; simp [store]
  have lt (r p t) : S.stateAt W.guard r p t ≤ 63 := by cases t <;> unfold stateAt <;> [skip; split_ifs] <;> omega
  have lit (c s t p k) : planes W (cell "safeguard/states") [c, s, t, p, k] 0 = if k = S.stateAt W.guard (R c s) p t then 1 else 0 := by simp [A.laid.1, commonKeys, common, shared]
  have af (c s t p) : planes W (cell "safeguard/after") [c, s, t, p] = bit (W.guard 0 "safeguard/steps" [S.tokenAt W.guard (R c s) t, p, S.stateAt W.guard (R c s) p t] + S.sunk) := by simp [A.laid.1, commonKeys, common, shared]
  have an (c s t) : planes W (cell "safeguard/anew") [c, s, t] = bit (when (t = (R c s).promptLength)) := by simp [A.laid.1, commonKeys, common, shared]
  have l := Nat.lt_succ_of_le (lt (R (e S.card) (e S.slot)) (e S.pattern) (e S.row))
  simp only [Model.patternRules, if_neg pt.ne', all_at, at_iff, List.forall_mem_cons]
  refine ⟨lay_fit (by simpa using an ..) ?_ (by unfold when; split_ifs <;> omega), lay_fit (by simpa using af ..) (by simp [lit, st, l]) (by have := sh (e S.card) (e S.slot) (e S.row) _ l; rcases up with u | u <;> rw [u.2] <;> omega),
    ⟨⟨zero_dvd ?_, zero_dvd (by simp [lit, l]), zero_dvd ?_, nofun⟩, A.bits _ _ _, A.bits _ _ _, nofun⟩, nofun⟩
  · rw [Ex.val_add, Ex.val_sub, back_val A.data A.ok (.inl rfl) (by simp) ht, back_val A.data A.ok (.inr rfl) (by simp) ht]
    simp [A.mark, A.judgedAt, when, Judged]; split_ifs <;> omega
  · rw [Ex.val_sub, (A.tokens (self_here he)).1.2.2 _ (by intro K e i j k l; simp)]; simp [st _ _ _ _ (Nat.lt_succ_of_le (he state)), World.guard]
  · rw [Ex.val_sub, Ex.val_mul, back_val A.data A.ok (.inl rfl) (by simp) ht]
    simp [counting, lit, l, range_at A.data (v := state) (.head _) (lt ..), an, af, spell_bit]
    cases e S.row <;> simp [stateAt]; split_ifs <;> omega
theorem excess_val (he : Ok e) {U hit answer capped} (T : ∀ key ∈ ["safeguard/marks", "safeguard/judged", "safeguard/hits", "safeguard/answer", "safeguard/after", "safeguard/sums", "safeguard/anew", "safeguard/acted", "safeguard/logit"], ∀ i l, planes W (cell key i) l = U key i l) :
    (S.excess hit answer capped).val W e = S.excessOf W.guard U (e S.card) (e S.slot) (e S.flag) hit answer capped := by
  have ht := (A.sizes he).2.2.1
  have cp (c s t) : alarmAt S W c s t capped = if capped = 0 then 0 else spell (planes W (cell "safeguard/sums" (capped - 1)) [c, s, t, 0]) (S.levelBits + 1) S.capBits +
    if S.ticks = 0 ∨ S.start.isSome ∧ t = 0 then 0 else planes W (cell "safeguard/acted") [c, s, t] 116 := by cases capped <;> rfl
  have bk (p t) (h : t ∈ range S.rows) := back_val (e := update (update e S.pattern p) (S.row 42) t) (a := (S.judged ·)) (p := 42) A.data A.ok (.inl rfl) (by simp) (by simpa using h)
  simp only [excess, excessOf, overRows_flat A.ok, Ex.val_add, Ex.val_mul, Ex.val_sub, Ex.val_sum, size_eq ht]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) (by cases S.marked <;> simp [T])
  · rw [show Ex.val W (if capped = 0 then _ else _) e = if capped = 0 then when (e S.flag = 0) * (S.watchedAt (e S.card) (e S.slot) U S.pool (U "safeguard/hits" 0 [e S.card, e S.slot, ·] hit) - S.number W.guard 1) else S.polledAt (e S.card) (e S.slot) W.guard U (e S.flag) by
      split; swap; · rw [polled_val A.ok A.data q he]; unfold polledAt watchedAt probedAt; simp only [List.forall_mem_cons] at T; simp only [tabled, T]
      rw [Ex.val_mul, Ex.val_sub, ← overRows_flat A.ok, watched_val A.ok A.data q he (F := (U "safeguard/hits" 0 [e S.card, e S.slot, ·] hit)) fun p u o => by simp [T, o.2 S.card (by simp), o.2 S.slot (by simp)]]; simp [watchedAt, T, numberEx_val]]
    simp [T, closing, q, numberEx_val, alarm_val A.ok, cp, List.map_map, comp_def, sum_map_range]
  all_goals
   rcases S.patterns.eq_zero_or_pos with pt | pt; · simp [matched, pt]
   simp only [matched, if_neg pt.ne', overRows_flat A.ok, Ex.val_add, Ex.val_mul, Ex.val_sub, Ex.val_sum, size_eq ht, size_eq pt]
   exact sum_congr rfl fun p _ => congrArg₂ _ (by simp [Aff.val, var]) (congrArg (· - _) (sum_congr rfl fun t m => by
    rw [bk p t m]; unfold ended endedOf; cases S.anchored; simp [T]
    rw [if_pos rfl, if_pos rfl, Ex.val_mul, back_val A.data A.ok (.inl rfl) (by simp) (by simpa using m)]; simp [T]))
theorem seen (c s k) : SeenBy S W c s (S.tokenAt W.guard (R c s)) (S.nextAt Λ W.guard (R c s)) (R c s) Λ k :=
  ⟨fun t _ => ⟨(A.mark c s t 0).trans (if_congr (by omega) rfl rfl), fun i _ => (A.mark c s t (i + 1)).trans (if_congr (by omega) rfl rfl)⟩, fun _ _ => rfl, fun t _ => A.judgedAt c s t, fun _ t _ => A.pieceAt c s t,
    fun t m => (if_neg (by have := mem_Ico.1 m; omega)).trans (following_eq (mem_Ico.1 m).1),
    fun _ k v hv => by rw [nextAt, if_pos ⟨q, rfl⟩] at *; have a := S.answer_rank (A.ok.2.2.2.2.2.2 q).1; rw [(a _).1.1 k]; exact (a _).2 ((a _).1.1 k) v hv⟩
omit q in
theorem unveilRule (M : ∀ c < S.cards, ∀ s < S.slots, prime ∣ W ⟨.own, 0, "reveal"⟩ [S.cards * s + c] ∨
    prime ∣ ∑ b ∈ range S.flags, 2 ^ b * planes W (cell "safeguard/verdict") [c, s, 0, b] S.verdictBits - W ⟨.own, 0, "verdict"⟩ []) : S.unveilRule.Hold W := fun e he => by
  obtain ⟨hc, hs, -⟩ := A.sizes he
  refine at_iff.2 ⟨List.forall_mem_singleton.2 (dvd_sum fun i hi => dvd_sum fun k hk => ?_), nofun⟩
  simp only [size_eq hc, size_eq hs, mem_range] at hi hk
  simp only [A.ok.2.2.2.2.2.1.2.1, Bool.false_eq_true, if_false]
  exact (M i hi k hk).elim (fun m => Dvd.dvd.mul_right (by simpa [Ix.val_on, size_eq hc] using m) _) fun m => Dvd.dvd.mul_left (by simpa [List.map_map, comp_def, sum_map_range] using m) _
omit q in
theorem named : (lay (S.rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - S.next)).Hold W := fun e he => by
  have y := (A.lt (e S.card) (e S.slot) (e S.row)).2; have k := Nat.le_pow_clog one_lt_two S.vocabulary
  zify at k
  exact lay_fit (by simp [A.laid.1, commonKeys, common, shared]; rfl) (by simp [(A.tokens (self_here he)).2.2.1]) (by omega)
end Common
/-- What clients' checks and bit checks bring fits. -/
theorem Common.asked {texts : List (List ℕ × List ℕ)} (A : Common S W (fun c s => S.served (texts.getD (S.cards * s + c) ([], []))) Λ z) {b : Branch} {H own n m D} (ask : b.Asks H S.toTerms n W.weights W.guard texts own) (O : Owns S.toTerms W own)
    (claim : ∀ p r, b.claim W.weights p r → (request p r).Valid { S.toTerms with rows := min S.rows m } ∧ (request p r).ScoredBy ((request p r).gaps D)) (said : S.question ≠ 0 → ∀ c < S.cards, ∀ s < S.slots,
      ∑ b ∈ range S.flags, 2 ^ b * planes W (cell "safeguard/verdict") [c, s, 0, b] S.verdictBits = H.verdict W.weights W.guard (texts.getD (S.cards * s + c) ([], []))) :
    MineBy S W (fun c s => S.served (texts.getD (S.cards * s + c) ([], []))) D ∧ (S.question ≠ 0 → S.unveilRule.Hold W) := by
  have num : "number" ∈ S.keys := by unfold Terms.keys; split <;> simp
  refine ⟨fun c hc s => ?_, fun q => A.unveilRule fun c hc s hs => ?_⟩
  · rcases ask with rfl | ⟨n, text, m, cl, rfl⟩ | ⟨n, -, rfl⟩
    · exact .inl (by simpa using O _ num _)
    · replace cl := (claim _ _ cl).imp_left (·.more (n := S.rows) (min_le_left ..))
      by_cases k : S.cards * s + c = n
      · refine .inr ?_; simp only [k, List.getD_eq_getElem?_getD, Option.mem_def.1 m, Option.getD_some, Model.served, if_pos cl.1]; exact ⟨cl, O⟩
      · exact .inl (by simpa [Request.own, k] using O _ num [S.cards * s + c])
    · exact .inl (by simpa [unveilOwn] using O _ num _)
  have rd := O "reveal" (by simp [Terms.keys, q]) [S.cards * s + c]
  rcases ask with rfl | ⟨n, text, m, cl, rfl⟩ | ⟨n, -, rfl⟩
  · exact .inl (by simpa using rd)
  · exact .inl (by simpa [Request.own] using rd)
  by_cases k : S.cards * s + c = n
  swap; · exact .inl (by simpa [unveilOwn, k] using rd)
  have v := dvd_sub_comm.1 (O "verdict" (by simp [Terms.keys, q]) [])
  subst k
  exact .inr (said q c hc s hs ▸ v)
namespace Filled
variable [Hush] (A : Filled S H most W R) (q : S.question ≠ 0)
include A q
theorem sumsAt (h : Here S c s t e) {t} (ht : t < S.rows) {i} (hi : i ≤ S.body.probes) {j} (hj : j < S.many) : (0 ≤ S.levelAt W.weights W.guard (R c s) i t j ∧ S.levelAt W.weights W.guard (R c s) i t j < 2 ^ (S.levelBits + 1)) ∧
    (∀ e, Here S c s t e → e S.which = j → (S.levels i).val W e = S.levelAt W.weights W.guard (R c s) i t j) ∧ capsAt S W [c, s, t, j] i = S.capsUpTo W.weights W.guard (R c s) i t := by
  obtain ⟨e', h', g⟩ := (A.base h).here ht
  have P := (A.rows h).probe h' g
  have f := A.fits.2.1.2.2; have := Nat.mul_le_mul_right (S.channels * (32775 * 32896)) hi
  have a := abs_le.1 (abs_sum_le fun k (hk : k < i) => abs_sum_le fun d hd => abs_mul_le ((P k (by omega)).1 d hd).2 (B := 32896) (y := W.guard 0 "safeguard/words" [k, S.channels * j + d]) (abs_le.2 (by have := A.shaped.1 k (by omega) _ (wide_lt hj hd); omega)))
  zify at f this
  have l : 0 ≤ S.levelAt W.weights W.guard (R c s) i t j ∧ S.levelAt W.weights W.guard (R c s) i t j < 2 ^ (S.levelBits + 1) := by simp only [levelAt, upTo, pow_succ _ S.levelBits]; norm_num at *; omega
  refine ⟨l, ?_⟩
  cases i with
  | zero => simp [levels, levelAt, capsAt, capsUpTo]
  | succ i =>
    have p : planes W (cell "safeguard/sums" i) [c, s, t, j] = pack [(S.levelBits + 1, S.levelAt W.weights W.guard (R c s) (i + 1) t j), (S.capBits, S.capsUpTo W.weights W.guard (R c s) (i + 1) t)] := by
      simp [A.laid.1, tableKeys, commonKeys, table, early]
    refine ⟨fun e h w => by simpa [levels, w, h.card, h.slot, h.row, p] using pack_at _ 0 _ _ _ rfl rfl l, (congrArg (spell · _ _) p).trans (pack_at _ 1 _ _ _ rfl rfl ⟨sum_nonneg fun k m => (P k (by have := mem_range.1 m; omega)).2.2.1, ?_⟩)⟩
    have := abs_le.1 (abs_sum_le (A := 127) fun k (hk : k < i + 1) => abs_le.2 (show _ ≤ S.body.capped W.weights (S.embed W.weights (S.upTo W.guard (R c s) t)) k t ∧ _ by have := (P k (by omega)).2.2; simp only [upTo]; omega))
    have k := Nat.le_pow_clog one_lt_two S.body.probes
    zify at k; rw [capBits, pow_add, capsUpTo]; omega
theorem probeRules {i} (hi : i < S.body.probes) : (S.probeRules i).Hold W := fun e he => by
  have h := self_here (S := S) he; have ht := (A.common.sizes he).2.2.1; have ht' := (A.base h).place he
  obtain ⟨e', h', g⟩ := (A.base h).here ht
  refine at_iff.2 ⟨?_, List.forall_mem_singleton.2 (A.bits _ _ _)⟩
  have hj := S.which_lt he
  simp only [List.forall_mem_cons, Ex.val_sub, Ex.val_add, (A.sumsAt q h ht hi hj).2.1 e h rfl, (A.sumsAt q h ht hi.le hj).2.1 e h rfl, (A.rows h).capping h rfl hi, (A.sumsAt q h ht' hi hj).2.2, (A.sumsAt q h ht' hi.le hj).2.2]
  refine ⟨zero_dvd ?_, zero_dvd (by simp [capsUpTo, sum_range_succ]), nofun⟩
  rw [levelAt, levelAt, sum_range_succ, ← add_assoc, sub_eq_zero]
  exact congrArg _ (sum_congr rfl fun d hd => by simp [(((A.rows h).probe h' g i hi).1 d (mem_range.1 hd)).1, World.guard, Ix.val_on, size_eq (show d < S.channels from mem_range.1 hd)])
omit q in
theorem limitRules : S.limitRules.Hold W := fun e he => by
  have h := self_here (S := S) he; have ht := (A.common.sizes he).2.2.1; have ht' := (A.base h).place he; have few := (A.rows h).held.1
  have up {t} (ht : t < S.rows) {n} (hn : n ≤ S.gatherings) : let x := S.heldUpTo W.weights W.guard (R (e S.card) (e S.slot)) (S.reached n) t; gatheredAt W [e S.card, e S.slot, t] n = x ∧ 0 ≤ x ∧ x ≤ 2 ^ 115 := by
    obtain ⟨e', h', g⟩ := (A.base h).here ht
    have P := (A.rows h).held.2 h' g
    obtain ⟨k, ek, hk⟩ : ∃ k, k = S.reached n ∧ k ≤ S.ticks := ⟨_, rfl, by unfold Model.reached; unfold gatherings at hn; split <;> omega⟩
    have a := abs_le.1 (abs_sum_le (A := 2 ^ 107) fun j (hj : j < k) => abs_le.2 (show _ ≤ S.limits.held W.weights (S.embed W.weights (S.upTo W.guard (R (e S.card) (e S.slot)) t)) j t ∧ _ by have := (P j (by omega)).2; simp only [upTo]; omega))
    have b : 0 ≤ S.heldUpTo W.weights W.guard (R (e S.card) (e S.slot)) k t ∧ S.heldUpTo W.weights W.guard (R (e S.card) (e S.slot)) k t ≤ 2 ^ 115 := ⟨sum_nonneg fun j m => (P j (by have := mem_range.1 m; omega)).2.1, by rw [heldUpTo]; omega⟩
    subst ek; refine ⟨?_, b⟩
    cases n; · simp [gatheredAt, heldUpTo, reached_all]
    rw [gatheredAt, ← spell_fit (n := 116) ⟨b.1, by omega⟩]; simp [A.laid.1, tableKeys, commonKeys, table, early]
  simp only [Model.limitRules, all_at, List.forall_mem_cons, List.forall_mem_map, List.mem_range]
  refine ⟨?_, fun k hk => at_iff.2 ⟨List.forall_mem_singleton.2 (zero_dvd ?_), List.forall_mem_singleton.2 (A.bits _ _ _)⟩⟩
  · split_ifs; · exact ⟨nofun, nofun, nofun⟩
    have := up ht le_rfl; rw [reached_all.1] at this
    exact lay_fit (by simp [A.laid.1, tableKeys, commonKeys, table, early, numberAt]; rfl) (by simp [gathered_val, this.1]) (by omega)
  simp only [limiting, Ex.val_sub, Ex.val_add, gathered_val,
    show vals e S.toBatch.token = [e S.card, e S.slot, (radix [S.toBatch.span, pos]).val e] by simp [Batch.token, Ix.val_on [_, _], Batch.card, Batch.slot], (up ht' hk).1, (up ht' hk.le).1]
  exact sub_eq_zero.2 (val_joined hk fun j m => ((A.rows h).held.2 h rfl j m).1).symm
theorem guardRules : S.guardRules.Hold W := by
  refine .all ?_
  simp only [List.forall_mem_cons, List.forall_mem_map, List.mem_range]
  refine ⟨A.common.markRules q, A.common.patternRules q, fun e he => ?_, A.limitRules, fun i => A.probeRules q⟩
  have h := self_here (S := S) he; obtain ⟨hc, hs, ht, -⟩ := A.common.sizes he
  obtain ⟨-, -, ⟨-, -, l0, -⟩, ⟨w0, w1, -⟩, -, -, G⟩ := A.ok
  obtain ⟨c0, -, -, ⟨b1, ta⟩, p0, -, _⟩ := G q
  have K g := (A.rowBends g h).imp_right (· (c0.trans_le l0))
  have L1 := (A.rows h).chosen A.data h (K · |>.1) ht; have L2 := (A.rows h).clear A.data h (K · |>.2) (c0.trans_le l0); have L3 := ((A.rows h).raw h).2.2
  have y := (A.common.lt (e S.card) (e S.slot) (e S.row)).2
  have a1 := abs_le.1 (L3 _ (y.trans_le l0)).2; have a2 := abs_le.1 (L3 _ (c0.trans_le l0)).2; have hj := S.which_lt he; have := ta.1.2.2.1
  have := abs_lt.1 (A.shaped.figure (e S.which)); have := two_pow_le b1; have pos := two_pow_pos S.low; have := two_pow_le (w0.trans w1)
  have := abs_lt.1 (excess_le (c := e S.card) (s := e S.slot) (b := e S.flag) A.ok q A.shaped (early_bits S W.weights W.guard R) 0 96 S.body.probes fun _ => A.reach.2); have := two_pow_le A.ok.2.2.2.2.2.1.2.2.2.1
  generalize hx : S.headSum W.weights (fed (S.tokenAt W.guard (R (e S.card) (e S.slot))) (e S.row)) S.clear = x at a2
  have := Int.mul_ediv_self_le (x := x + 2 ^ 95) pos.ne'; have := Int.lt_mul_ediv_self_add (x := x + 2 ^ 95) pos
  have cl : planes W (cell "safeguard/clear") [e S.card, e S.slot, e S.row] = bit (x + 2 ^ 95) := by simp [A.laid.1, tableKeys, commonKeys, table, early, numberAt, hx]
  have hi := spell_high (x := x + 2 ^ 95) (f := 0) (k := S.low) (n := 96 - S.low) (bit_bits (x + 2 ^ 95)) (by rw [Nat.add_sub_cancel' (by omega)]; exact spell_fit (by omega))
  rw [zero_add] at hi
  have p := Nat.le_pow_clog one_lt_two S.lines; zify at p
  have er : (lay S.earlier (Nat.clog 2 S.lines + 1) (.num (S.clear - 1) - S.next + power (Nat.clog 2 S.lines))).At W e := lay_fit (x := S.clear - 1 - S.nextAt (S.logits W.weights) W.guard (R (e S.card) (e S.slot)) (e S.row) + 2 ^ Nat.clog 2 S.lines)
    (by simp [A.laid.1, tableKeys, commonKeys, table, early]; rfl) (by simp [(A.common.tokens h).2.2.1]) (by rw [pow_succ]; omega)
  have so (a) : (S.sooner a).val W e = a.val W e + 2 ^ S.low * when (S.ranked ∧ S.nextAt (S.logits W.weights) W.guard (R (e S.card) (e S.slot)) (e S.row) < S.clear) := by
    unfold sooner; by_cases z : S.ranked; swap; simp [z]
    have := lay_at.1 er; simp only [Ex.val_add, Ex.val_sub, Ex.val_num, (A.common.tokens h).2.2.1] at this; have l1 := A.ok.2.2.1.2.2.2.1
    simp only [z, if_true, true_and, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_plane, when, top_bit this ((clog_le l1).trans (by omega)) (by rw [abs_le]; omega)]; split_ifs <;> first | rfl | omega
  have hv := led_val (c := (S.hitting (e S.which)).2) (F := (S.levelAt W.weights W.guard (R (e S.card) (e S.slot)) S.body.probes · (e S.which) - 2 ^ S.levelBits + S.bias W.guard (e S.which))) he ((placed_flat A.ok.2.2.2.2.2.1.2.1).sum A.data (ta.wide hj) he) fun p e' k => (probing_val A.data ta p e' k).imp_left (·.trans (by
    have l : e' (S.row p) < S.rows := by have := k.1.1 (S.row p); simp only at this; omega
    obtain ⟨u, g, -, w⟩ := (A.base h).probed l hj
    rw [← (A.sumsAt q h l le_rfl hj).2.1 u g w, ← congrArg S.levels (Nat.sub_add_cancel p0)]; simp [probedAt, levels, w, g.card, g.slot, g.row]))
  have := abs_lt.1 ((led_le (c := (S.hitting (e S.which)).2) (n := min (S.hitting (e S.which)).1 (e S.row + 1)) (u := 1) (g := (e S.row - ·)) (f := (S.levelAt W.weights W.guard (R (e S.card) (e S.slot)) S.body.probes · (e S.which) - 2 ^ S.levelBits + S.bias W.guard (e S.which)))
    (fun k _ => ⟨abs_one.le, abs_add_le' (A := 2 ^ S.levelBits) (by have := (A.sumsAt q h (show e S.row - k < _ by omega) le_rfl hj).1; rw [pow_succ] at this; rw [abs_le]; omega) (A.shaped.bias ta hj)⟩) (B := 2 ^ 80 - 1) (T := S.figure W.guard (e S.which)) (by rw [abs_le]; omega)).trans_lt (c := 2 ^ S.hitBits) (by
      replace ta := ta.2 _ hj; have w := ta.1; have u := two_pow_pos S.test.wider; have v := ta.2.2.2.1; zify at v; rw [pow_add]; generalize hn : min (S.hitting (e S.which)).1 _ = n; have : 0 < n ∧ n ≤ (S.hitting (e S.which)).1 := by omega
      have : (n : ℤ) * 2 ^ S.levelBits ≤ 2 ^ 80 := by
        by_cases z : 1 < (S.hitting (e S.which)).1; exacts [(mul_le_mul (b := 1024) (by omega) (two_pow_le (ta.2.1 (.inl z)).2) (two_pow_pos _).le (by omega)).trans (by norm_num), by rw [show n = 1 by omega]; omega]
      rw [mul_add]; split_ifs with a b b <;> simp [*] at v <;> omega))
  simp only [Pi.one_apply, one_mul] at this
  simp only [verdictRules, all_at, at_iff, List.forall_mem_cons]
  refine ⟨lay_fit (by simp [A.laid.1, tableKeys, commonKeys, table, early, numberAt]; rfl) (by rw [Ex.val_add, byKind_val he, hv]; rfl) (by rw [pow_succ _ S.hitBits]; omega),
    lay_fit (by simpa only [bits_eq, vals_cons, vals_nil, Ix.val_one] using cl) (by simp [L2, hx]) (by omega),
    lay_fit (x := _ + 2 ^ 95 - 2 ^ S.low * ((x + 2 ^ 95) / 2 ^ S.low + 1) + 2 ^ S.low * when _ + 2 ^ 96) (by simp [A.laid.1, tableKeys, commonKeys, table, early, numberAt, hx]; rfl) (by simp only [so, Ex.val_add, Ex.val_sub, Ex.val_mul, L1, Cell.val_number, bits_eq, vals_cons, vals_nil, Ix.val_one, cl, hi]; rfl) (by simp only [mul_add, upTo, when]; split_ifs <;> omega),
    A.common.named e he,
    lay_fit (by simp [A.laid.1, tableKeys, table]; rfl) (by simp [A.common.excess_val q he (U := S.early W.weights W.guard R) (by simp [A.laid.1, tableKeys, table])]) (by rw [pow_succ _ S.verdictBits]; omega),
    by split_ifs with g; exacts [all_at.2 (List.forall_mem_cons.2 ((K g).imp_right List.forall_mem_singleton.2)), ⟨nofun, nofun, nofun⟩], ?_, List.forall_mem_map.2 fun i m => ?_, nofun⟩; swap
  · have := abs_le.1 (ta.lowest (by omega) (List.mem_range.1 m)); have l := (A.base h).format.loss (y.trans_le l0) w1
    exact lay_fit (by simp [A.laid.1, tableKeys, commonKeys, table, early]; rfl) (by simp [L1, ((A.rows h).raw h).1.2]) (by simp only [upTo]; rcases l with l | l; rw [l]; all_goals omega)
  unfold rankRules; split_ifs with z; swap; exact ⟨nofun, nofun, nofun⟩
  refine all_at.2 (List.forall_mem_cons.2 ⟨er, List.forall_mem_singleton.2 ⟨List.forall_mem_singleton.2 (zero_dvd ?_), nofun, nofun⟩⟩)
  rw [Ex.val_mul, A.allClear z h]; simp +contextual [(A.common.tokens h).2.2.1]
omit q in
theorem rules (body : (S.body.rules S.toBatch).Hold W) (M : MineBy S W R) (G : S.question ≠ 0 → S.unveilRule.Hold W) : S.rules.Hold W := by
  refine .all ?_
  simp only [List.forall_mem_cons, List.cons_append, List.forall_mem_append, List.forall_mem_map, List.mem_range]
  refine ⟨body, A.tokenRules, fun j hj => (A.turnRules M hj).1, ?_⟩
  split_ifs with q; · nofun
  simp only [List.forall_mem_cons, List.forall_mem_map, List.mem_range]
  exact ⟨A.guardRules q, G q, fun j hj => (A.turnRules M hj).2 q⟩
theorem verdict (hc : c < S.cards) (hs : s < S.slots) {text} (h : R c s = S.served text) :
    ∑ b ∈ range S.flags, 2 ^ b * planes W (cell "safeguard/verdict") [c, s, 0, b] S.verdictBits = (S.honest H).verdict W.weights W.guard text := by
  have ok := A.ok
  obtain ⟨e, he⟩ := here hc hs (show 0 < S.rows by have := ok.1.2.2.2.1; have := ok.2.1; omega)
  have B : Watched S W c s := ⟨A.base he, fun q => .of (A.guardRules q)⟩
  simp only [honest, Nat.cast_sum]
  refine sum_congr rfl fun b hb => ?_
  by_cases k : (request text.1 text.2).Valid S.toTerms
  · have r : R c s = _ := h.trans (if_pos k)
    rw [B.verdict (A.rows he) q (r ▸ k) (A.common.seen q c s _) (mem_range.1 hb), r]; simp [-List.getD_eq_getElem?_getD]; exact @if_congr _ _ _ (_) (_) _ _ _ _ (if_pos k).to_iff.symm rfl rfl
  · have r : R c s = _ := h.trans (if_neg k)
    have x := excess_le (c := 0) (s := 0) (b := b) ok q A.shaped (early_bits S W.weights W.guard fun _ _ => S.blank) 0 96 S.body.probes fun _ => A.reach.2
    have := abs_lt.1 x; have := two_pow_le A.ok.2.2.2.2.2.1.2.2.2.1
    rw [A.laid.1 _ (by simp [tableKeys]), table, if_pos rfl, show S.excessOf W.guard (S.early W.weights W.guard R) _ _ _ = S.excessOf W.guard (S.early W.weights W.guard fun _ _ => S.blank) 0 0 b by unfold excessOf polledAt watchedAt probedAt; simp [Model.endedOf, early, commonKeys, Model.common, r],
      top_bit ⟨zero_dvd (sub_eq_zero.2 (spell_fit (by rw [pow_succ _ S.verdictBits]; omega))), bit_bits _ _⟩ ok.2.2.2.2.2.1.2.2.2.2 (x.le.trans (by norm_num))]; simp only [k, if_false]; simp
end Filled
theorem verdict_lt [Hush] (w g text) : (S.honest H).verdict w g text < 2 ^ S.flags := by
  classical
  refine (sum_le_sum (s := range S.flags) (g := (2 ^ ·)) fun b _ => ite_le_sup .. |>.trans (by simp)).trans_lt ?_
  rw [Nat.geomSum_eq le_rfl]; have := Nat.two_pow_pos S.flags; omega
theorem filling [Hush] (ok : S.ok) (F : S.fits H most) (forced : S.body.ForcedOn S.toBatch S.Lined) (T : S.body.TotalOn H S.toBatch S.Lined) (reach : S.Reaches H most ∧ (S.gauged → S.bears S.rows)) (lim : S.Limited)
    {w g} (h : S.Valid H w) (sh : S.Shaped g) (texts : List (List ℕ × List ℕ)) : Fills (·.kind = .cell) fun W => Based S.branch.data W → W.weights = w → W.guard = g →
      Filled S H most W (fun c s => S.served (texts.getD (S.cards * s + c) ([], []))) ∧ (S.body.rules S.toBatch).Hold W ∧ (H.promised S.toBatch).Hold W := by
  let R c s := S.served (texts.getD (S.cards * s + c) ([], []))
  have served (c s) : (R c s).Valid S.toTerms ∨ R c s = S.blank := by simp only [R, Model.served]; split_ifs with k; exacts [.inl k, .inr rfl]
  refine ((T.batch w (fun c s t d => S.looked w (S.tokenAt g (R c s) t) d) (fun _ _ _ => ⟨_, rfl⟩) h.1 fun _ _ _ _ => h.2.looked ok ..).append (fills_laid S w g R) F.2.2.2.1).mono (fun _ a => a.1) ?_
  rintro W ⟨b, l⟩ D rfl rfl
  have b := b (based_append D).1 rfl fun c _ s _ t _ d _ => (l.2 "embedded" (by simp [storeKeys]) 0 _ (by
    simp only [store, if_true]; exact (h.2.looked ok ..).trans (by have := ok.2.2.2.2.1.2.2.1; omega))).trans (by simp [store])
  exact ⟨⟨ok, F, fun k _ a _ => .of ok forced lim D h.2 b.1 k a, fun u t a k => T.short _ u t a.2 h.1 a.1 (ok.2.1 ▸ k), reach, h, sh, (based_append D).2, l, served⟩, b⟩
theorem total (ok : S.ok) (F : S.fits H most) (forced : S.body.ForcedOn S.toBatch S.Lined) (T : S.body.TotalOn H S.toBatch S.Lined) (reach : S.Reaches H most ∧ (S.gauged → S.bears S.rows) := by exact ⟨nofun, nofun⟩)
    (lim : S.Limited := by exact fun z => absurd (ite_self _) z) : S.branch.Total (S.honest H) S.toTerms (S.cards * S.slots) (2 ^ S.flags) := by
  refine ⟨fun w h => h.2, fun w h => ((T.once w h.1).append (once_fills ok F h) F.2.2.2.2).mono (fun _ a => a.1) fun W a D q =>
    append_hold (a.1 (based_append D).1 q) (a.2 (based_append D).2 q), fun w g texts h sh _ V => ?_, verdict_lt⟩
  refine (filling ok F forced T reach lim h sh texts).imp fun W filled D hw hg own ask O => ?_
  obtain ⟨A, bd, p⟩ := filled D hw hg
  subst hw hg
  have := A.common.asked ask O (fun _ _ => id) fun q c hc s hs => A.verdict q hc hs rfl
  exact ⟨A.rules bd this.1 this.2, p⟩
end KL.Ends.Model
