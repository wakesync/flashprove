-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BlockOnto.lean: a second stack's format is that of its values, and all lawful values can be committed. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.BlockApart
import KL.SaysToldBlank
import KL.AllowGuard
namespace KL.Blocks
open Finset KL.Klv KL.Bridge KL.Ends KL.Says Spec HashCore.F128 _root_.KL.Even Allow.GuardRules Further
variable (X : Further) (T : Papers) (L : Setup)
def Lawful (x : Values) : Prop := let Z := (tableOf T L).sizes
  Z.Lawful X.toFacts X.steps.shown (fun v p k => (pairAt T L oneSlot).head?.elim 0 fun P => X.steps.worth (X.steps.step P.ends p k v)) x
variable {X T L}
theorem widened_eq (s : Rows) : tensors .guard ((widened L).laid.getD 0 []) s = tensors .guard (L.laid.getD 0 []) s := by
  unfold widened; cases h : L.laid; · rfl
  rename_i l _; funext i key
  have : (l ++ l.filter (·.n = ⟨.guard, 0, "safeguard/word_rows"⟩)).find? (·.n = ⟨.guard, i, key⟩) = l.find? (·.n = ⟨.guard, i, key⟩) := by
    rw [List.find?_append]; cases e : l.find? (·.n = ⟨.guard, i, key⟩); swap; rfl
    exact List.find?_eq_none.2 fun x m => List.find?_eq_none.1 e x (List.mem_of_mem_filter m)
  simp only [List.map_cons, List.getD_cons_zero, List.headD_cons]; unfold tensors Bridge.read; simp only [this]
section
variable {S : Model} {raw} {g : Tensors} {x : Values} (room : (sizesOf S S.channels raw).Roomy)
  (w : ∀ i ≤ S.body.probes + S.spare, ∀ j < S.many, ∀ c < S.channels, g 0 "safeguard/words" [i, S.channels * j + c] = x.word i j c) (t : ∀ v < S.lines, ∀ p < S.patterns, ∀ k < 64, g 0 "safeguard/steps" [v, p, k] = x.step v p k)
include room w
theorem figure_eq {n} (h : n < 3 * S.many + S.question + S.prompted.getD 0) : S.figure g n = (sizesOf S S.channels raw).figure x n :=
  sum_congr rfl fun i m => by have := mem_range.1 m; have k : 5 * (3 * S.many + S.question + S.prompted.getD 0) ≤ S.channels := room.1.2.1; exact congrArg _ (by simpa [sizesOf] using w _ le_rfl 0 room.1.1 (5 * n + i) (by omega))
theorem tokens_iff (some : S.prompted ≠ some 0) : let Z := sizesOf S S.channels raw; (∀ n < Z.numbers, (Z.kind n ≠ 0 → 0 ≤ Z.figure x n ∧ Z.figure x n < Z.vocabulary) ∧ (Z.kind n = 2 → ∀ s ∈ Z.start, Z.figure x n = s)) ↔
    (∀ k < S.question, 0 ≤ S.number g (2 + k) ∧ S.number g (2 + k) < S.vocabulary) ∧ Facts.Ahead S g := by
  intro Z
  have a k (h : k < S.question) : S.number g (2 + k) = Z.figure x (2 * S.many + k) := by rw [Model.number, S.shelf_ask h.le, figure_eq room w (by omega)]
  have b k (h : k < S.prompted.getD 0) : S.number g (3 + S.question + k) = Z.figure x (3 * S.many + S.question + k) := by
    rw [← figure_eq room w (by omega), Model.number]; congr 1; unfold Model.shelf Model.many; split_ifs <;> omega
  have kind n : Z.kind n = if n < 2 * S.many then 0 else if n < 2 * S.many + S.question then 1 else if n < 3 * S.many + S.question then 0 else if n = 3 * S.many + S.question then 2 else 1 := rfl
  have all : Z.numbers = 3 * S.many + S.question + S.prompted.getD 0 := rfl
  refine ⟨fun h => ⟨fun k hk => a k hk ▸ (h _ (by omega)).1 (by rw [kind]; split_ifs <;> omega), fun n m => ?_⟩, fun ⟨h, u⟩ n hn => ?_⟩
  · rw [m] at b all some; have : n ≠ 0 := fun z => some (z ▸ rfl); simp only [Option.getD_some] at b all
    exact ⟨fun k hk => b k hk ▸ (h _ (by omega)).1 (by rw [kind]; split_ifs <;> omega), fun s e => (b 0 (by omega)).trans ((h _ (by omega)).2 (by rw [kind]; split_ifs <;> omega) s e)⟩
  by_cases c : n < 3 * S.many + S.question
  · refine ⟨fun k => ?_, fun k => by rw [kind] at k; split_ifs at k <;> omega⟩
    obtain ⟨j, hj, rfl⟩ : ∃ j < S.question, n = 2 * S.many + j := ⟨n - 2 * S.many, by rw [kind] at k; split_ifs at k <;> omega⟩
    exact a j hj ▸ h j hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c); rw [← b j (by omega)]
  cases p : S.prompted <;> simp only [p, Option.getD] at all; · omega
  exact ⟨fun _ => (u _ p).1 j (by omega), fun k => by obtain rfl : j = 0 := (by rw [kind] at k; split_ifs at k <;> omega); exact (u _ p).2⟩
theorem facts_iff {F : Facts} : let Z := sizesOf S S.channels raw; F.Hold S g ↔ (∀ j < Z.many, (∀ l ∈ F.reads.getD j none, ∀ i < Z.lines, i ∉ l → ∀ c < Z.pitch, x.word i j c = 0) ∧
    (∀ t ∈ F.thresholds.getD j none, Z.figure x j = t) ∧ ∀ t ∈ F.counts.getD j none, Z.figure x (Z.many + j) = t) ∧ ∀ t ∈ F.first, ∀ k < Z.question, Z.figure x (2 * Z.many + k) = t + k := by
  intro Z
  have u : (∀ q ∈ F.unread S, ∀ c < S.channels, g 0 "safeguard/words" [q.1, S.channels * q.2 + c] = 0) ↔ ∀ j < S.many, ∀ l ∈ F.reads.getD j none, ∀ i < S.body.probes + S.spare, i ∉ l → ∀ c < S.channels, x.word i j c = 0 := by
    simp only [Facts.unread, List.forall_mem_flatMap, List.mem_range]
    refine forall₂_congr fun j hj => ?_
    cases F.reads.getD j none; · simp
    simp +contextual only [Option.elim_some, List.forall_mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, and_imp, Option.mem_def, Option.some.injEq, forall_eq', w _ (le_of_lt _) _ hj]
  have a j (h : j < S.many) : S.figure g (0 + j) = Z.figure x j ∧ S.figure g (S.many + j) = Z.figure x (S.many + j) := ⟨by rw [zero_add, figure_eq room w (by omega)], figure_eq room w (by omega)⟩
  have b k (h : k < S.question) : S.number g (2 + k) = Z.figure x (2 * S.many + k) := by rw [Model.number, S.shelf_ask h.le, figure_eq room w (by omega)]
  rw [Facts.Hold, u]
  exact ⟨fun ⟨p, q, r, s⟩ => ⟨fun j h => ⟨p j h, (a j h).1 ▸ q j h, (a j h).2 ▸ r j h⟩, fun t m k h => b k h ▸ s t m k h⟩, fun ⟨p, s⟩ => ⟨fun j h => (p j h).1, fun j h => (a j h).1 ▸ (p j h).2.1, fun j h => (a j h).2 ▸ (p j h).2.2, fun t m k h => b k h ▸ s t m k h⟩⟩
include t in
theorem plain (some : S.prompted ≠ some 0) (h : S.Shaped g) (a : Facts.Ahead S g) : (sizesOf S S.channels raw).Plain x :=
  ⟨fun i hi j hj c hc => w i hi j hj c hc ▸ h.1 i (by change i ≤ _ + _ at hi; omega) _ (by rw [mul_comm, mul_comm S.channels]; exact below hj hc), fun v hv p hp k hk => t v hv p hp k hk ▸ h.2.1 v hv p hp k hk, (tokens_iff room w some).2 ⟨h.2.2, a⟩⟩
end
theorem seen (r : Reads T L) : ∃ P, pairAt T L oneSlot = [P] ∧ let S := P.ends; let Z := sizesOf S S.channels (rawSizes (L.only .guard)); (tableOf T L).sizes = Z ∧ Z.Roomy ∧ ∀ s, let g := tensors .guard (L.laid.getD 0 []) s; let x := (tableOf T L).values s
    (∀ i < Z.per * 8, ∀ j < S.many, ∀ c < S.channels, g 0 "safeguard/words" [i, S.channels * j + c] = x.word i j c) ∧ ∀ v < S.lines, ∀ p < S.patterns, ∀ k < 64, g 0 "safeguard/steps" [v, p, k] = x.step v p k := by
  obtain ⟨P, e, z⟩ := one T L; unfold Reads Table.Views at r; simp only [raw_eq] at r; rw [z] at r; exact ⟨P, e, z, r⟩
theorem per_lt {Z : Sizes} {i} (h : i ≤ Z.lines) : i < Z.per * 8 := by unfold Sizes.per; omega
theorem shaped_of {P s} (e : pairAt T L oneSlot = [P]) (h : guards T L s) : P.ends.Shaped (tensors .guard (L.laid.getD 0 []) s) := h.2 0 three_pos _ (by simp [e])
theorem plain_stock (r : Reads T L) (none : ∀ P ∈ pairAt T L oneSlot, P.ends.prompted = none) {s} (h : guards T L s) : (tableOf T L).sizes.Plain ((tableOf T L).values s) := by
  obtain ⟨P, e, z, room, k⟩ := seen r; have n := none P (by simp [e]); rw [z]
  exact plain room (fun i hi => (k s).1 i (per_lt hi)) (k s).2 (by simp [n]) (shaped_of e h) fun _ m => by simp [n] at m
theorem checked {once batch shared P} (c : X.faultsBy T L once batch shared = []) (e : pairAt T L oneSlot = [P]) : (P.ends.ok ∧ P.ends.question ≠ 0) ∧ X.toFacts.ok P.ends (cut T L) ∧ (X.steps.shown ≠ [] → X.steps.ok P.ends) := by
  obtain ⟨B, F, Q, c⟩ : ∃ B F Q, X.ruleFaults T L once batch B F Q = [] := by
    cases shared; exact ⟨_, _, _, (List.append_eq_nil_iff.1 c).2⟩
    change X.sharedFaults T L once batch = [] at c; unfold Further.sharedFaults at c; split at c <;> exact ⟨_, _, _, (List.append_eq_nil_iff.1 c).2⟩
  simp only [Further.ruleFaults, sideFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, e, List.map_singleton, List.forall_mem_singleton, List.flatMap_singleton] at c
  exact ⟨c.1.2.1, c.1.1.2.2.1, fun n => (Door.spares_nil.1 c.2).elim (·.2 n) fun c => (of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 ((if_neg n).symm.trans (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c.2).2).1)).1)).2.1⟩
theorem lawful {once batch shared} (c : X.faultsBy T L once batch shared = []) (r : Reads T L) {s} (h : (X.meaning T L).Shaped s) : Lawful X T L ((tableOf T L).values s) := by
  obtain ⟨P, e, z, room, k⟩ := seen r; obtain ⟨a, b, d, -⟩ := h; have w i hi := (k s).1 i (per_lt hi)
  replace b := b.2 0 three_pos P (by simp [e]); replace d := d P (by simp [e]); rw [widened_eq] at b d
  have f := (facts_iff room w).1 b.1
  unfold Lawful; rw [z, e]
  exact ⟨plain room w (k s).2 (fun n => ((checked c e).2.1.2.2.2.2.2.2 0 n).1.false) (shaped_of e a) b.2, f.1, f.2, fun p m v hv j hj => have o := (checked c e).2.2 (List.ne_nil_of_mem m); (k s).2 v hv p (o.2.1.1 ▸ o.2.2.2.2.2.2 p m) j hj ▸ d p m j hj v hv⟩
/-- Raw rows with these values; past the steps they have further entries. -/
def Sizes.rows (Z : Sizes) (x : Values) (rest : ℕ → ℕ → ℤ) : Tensors := fun _ key l => let a := l.headD 0; let c := l.getD 1 0; let n := Z.tokens / 8; let i := Z.per * a + c / Z.pitch / Z.many
  if key = "safeguard/word_rows" then if c < Z.per * Z.many * Z.pitch ∧ i ≤ Z.lines then x.word i (c / Z.pitch % Z.many) (c % Z.pitch) else 0
  else if a < 8 ∧ c / 64 < n * Z.patterns then x.step (n * a + c / 64 / Z.patterns) (c / 64 % Z.patterns) (c % 64) else rest a c
theorem cut_up {a b m : ℕ} (k : b < m) : (a * m + b) / m = a ∧ (a * m + b) % m = b := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k]; exact ⟨rfl, rfl⟩
section
variable {Z : Sizes} {x : Values} {rest}
theorem rows_word {a b j c} (hb : b < Z.per) (hj : j < Z.many) (hc : c < Z.pitch) : Z.rows x rest 0 "safeguard/word_rows" [a, (b * Z.many + j) * Z.pitch + c] = if Z.per * a + b ≤ Z.lines then x.word (Z.per * a + b) j c else 0 := by
  simp [Sizes.rows, cut_up hc, cut_up hj, below (below hb hj) hc]
theorem rows_step {a b p k} (ha : a < 8) (hb : b < Z.tokens / 8) (hp : p < Z.patterns) (hk : k < 64) : Z.rows x rest 0 "safeguard/step_rows" [a, 64 * (Z.patterns * b + p) + k] = x.step (Z.tokens / 8 * a + b) p k := by
  rw [mul_comm 64, mul_comm Z.patterns]; simp [Sizes.rows, cut_up hk, cut_up hp, below hb hp, ha]
theorem rows_range (h : Z.Plain x) (r : ∀ a c, -Z.sunk ≤ rest a c ∧ rest a c ≤ 127) (i key l) : let y := Z.rows x rest i key l; (-32896 ≤ y ∧ y ≤ 32639) ∧ (key ≠ "safeguard/word_rows" → -Z.sunk ≤ y ∧ y ≤ 127) := by
  have s : Z.sunk ≤ 128 := by unfold Sizes.sunk; split <;> omega
  simp only [Sizes.rows]; split_ifs with a b c
  · have := b.1.trans_le' (Nat.zero_le _); exact ⟨h.1 _ b.2 _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right this))) _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_left this)), (absurd a ·)⟩
  · exact ⟨by omega, (absurd a ·)⟩
  · have := h.2.1 (Z.tokens / 8 * l.headD 0 + l.getD 1 0 / 64 / Z.patterns) (by have := below c.1 (Nat.div_lt_of_lt_mul (mul_comm Z.patterns _ ▸ c.2)); rw [mul_comm] at this; omega) _ (Nat.mod_lt (l.getD 1 0 / 64) (Nat.pos_of_mul_pos_left (c.2.trans_le' (Nat.zero_le _)))) _ (Nat.mod_lt (l.getD 1 0) (by omega)); omega
  · have := r (l.headD 0) (l.getD 1 0); omega
end
/-- The committed rows hold any raw rows. -/
def Holding (shape : List ℕ) (L : Setup) (patterns : ℕ) : Prop := ∀ g : Tensors, (∀ i k l, 2 * |g i k l| < prime) → let n := rawSizes (L.only .guard); ∃ s : Rows, clip shape s = s ∧ ∀ a < 8, let t := tensors .guard (L.laid.getD 0 []) s
  (∀ c < n.1, t 0 "safeguard/word_rows" [a, c] = g 0 "safeguard/word_rows" [a, c]) ∧ (patterns ≠ 0 → ∀ c < n.2, t 0 "safeguard/step_rows" [a, c] = g 0 "safeguard/step_rows" [a, c])
theorem holding {shape door} {S : Model} {R : Spec.Rules} {k} (cards : S.cards = 8) : let laid := [wordRows, stepRows].filterMap fun n => (((widened L).safeguard 0).laid.getD 0 []).find? (·.n = n); let n := rawSizes (L.only .guard)
    withinAxes laid (S.rawRules n.1 k n.2 ++ R) [] → ontoBy door p128 shape laid [] 0 [] = [] → Holding shape L S.patterns := by
  intro laid n held onto g small
  obtain ⟨s, a, same, -⟩ := ontoBy_ok (p := p128) prime_eq onto g small
  refine ⟨s, a, ?_⟩; rw [← widened_eq, ← tensors_safeguard]; unfold laid at held same; generalize List.getD (Layout.safeguard _ 0).laid 0 [] = all at *; generalize hR : S.rawRules _ _ _ ++ R = U at held
  have k {key n lo hi} (m : (Model.kept key, [.on [S.card], .on [⟨n - 1, 66⟩]], lo, hi) ∈ U.within) {u c} (hu : u < 8) (hc : c < n) : tensors .weight all s 0 key [u, c] = g 0 key [u, c] := by
    obtain z | ⟨x, m, y, z⟩ := of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true held).2.2.1 _ m); · exact absurd rfl z
    have := same x m [u, c] (by generalize tops x.axes = l at z; obtain _ | ⟨p, _ | ⟨q, _ | _⟩⟩ := z; simp [Ix.top, volume, tops, cards] at p q; exact .cons (by omega) (.cons (by omega) .nil))
    rw [y] at this; refine .trans ?_ this
    obtain ⟨n, m, v⟩ := List.mem_filterMap.1 (List.mem_filter.1 m).1; obtain rfl : Model.kept key = n := by simpa [y] using List.find?_some v
    simp only [tensors, Bridge.read]; congr 2
    have := fun a => @List.find?_some _ (·.n = wordRows) a all; clear * - m v y this
    cases u : all.find? (·.n = wordRows) <;> cases v : all.find? (·.n = stepRows) <;> rcases List.mem_pair.1 m with m | m <;> simp only [List.filterMap, u, v] <;> simp_all
  subst hR; exact fun u hu => ⟨fun c hc => k (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (.head _)))) hu hc,
    fun z c hc => k (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (by rw [if_neg z]; exact .head _)))) hu hc⟩
theorem rows_ok {B} (c : rowFaults T L = []) (e : pairAt T L oneSlot = [B]) : B.ends.cards = 8 ∧ Holding T.pair.bare L B.ends.patterns := by
  simp only [rowFaults, e, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.forall_mem_singleton] at c; exact ⟨c.1.1, holding c.1.1 c.1.2 c.2⟩
/-- The file's bytes are steps, and 0 at private patterns. -/
def Filled (S : Model) (F : Filed) (deep : ℕ) : Prop := F.ok S ∧ (128 * F.room ≤ deep ∧ (F.shown.length = F.patterns → ∀ p < F.patterns, p ∈ F.shown)) ∧
  ∀ a < 8, ∀ c < 128 * F.room, -S.sunk ≤ pub F a c ∧ pub F a c ≤ 127 ∧ (F.shown.length = F.patterns ∨ c / 64 % F.patterns ∈ F.shown ∨ pub F a c = 0)
theorem blank_gives {P B once} (c : X.blankFaults T L P once = []) (e : pairAt T L oneSlot = [B]) (pk : X.steps.shown ≠ [] → X.steps.ok B.ends) : Holding T.pair.guard.shape L B.ends.patterns ∧
    (X.spots B.ends (cut T L) ≠ [] → (cut T L).run * (cut T L).width = B.ends.channels) ∧ (X.steps.shown ≠ [] → Filled B.ends X.steps (rawSizes (L.only .guard)).2) := by
  simp only [Further.blankFaults, e, List.head?_cons, Option.elim, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.foldl, Nat.zero_max, marked] at c
  obtain ⟨⟨roomy, held, -, pitch, deep⟩, onto, -⟩ := c; obtain ⟨⟨-, cards, -⟩, -, even, file⟩ := of_decide_eq_true roomy
  refine ⟨holding cards held onto, pitch, fun ne => ⟨pk ne, deep ne, fun a ha c hc => ?_⟩⟩; generalize X.steps = F at *
  obtain ⟨-, ⟨-, mask⟩, -, -, b, -⟩ := pk ne; have := Nat.mul_le_mul_left (32 * F.block) (show a ≤ 7 by omega); have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero even).mul_right a)
  have u := of_decide_eq_true (allIn_at (file ne) (l := [32 * F.block * a + c / 4, c % 4]) (.cons (by unfold Filed.top; omega) (.cons (by omega) .nil)))
  refine ⟨u.1, u.2.1, mask.elim .inl fun m => ?_⟩
  rw [← Nat.mod_mod_of_dvd _ m, ← show (32 * (F.block * a) + c / 4) / 16 % 128 = c / 64 % 128 by omega, ← mul_assoc]; exact u.2.2
theorem onto_at {B shape x} (e : pairAt T L oneSlot = [B]) (r : Reads T L) (ends : (B.ends.ok ∧ B.ends.question ≠ 0) ∧ B.ends.cards = 8 ∧ B.ends.prompted ≠ some 0) (holds : Holding shape L B.ends.patterns)
    (filled : X.steps.shown ≠ [] → Filled B.ends X.steps (rawSizes (L.only .guard)).2) (h : Lawful X T L x) : ∃ s, clip shape s = s ∧ guards T L s ∧ (tableOf T L).sizes.Agree x ((tableOf T L).values s) ∧
      (X.toFacts.ok B.ends (cut T L) → (X.spots B.ends (cut T L) ≠ [] → (cut T L).run * (cut T L).width = B.ends.channels) → (X.meaning T L).Shaped s) := by
  obtain ⟨_, e', z, room, k⟩ := seen r; cases e.symm.trans e'; obtain ⟨⟨ok, q⟩, cards, some⟩ := ends
  unfold Lawful at h; rw [z, e] at h; simp only [List.head?_cons, Option.elim] at h
  set S := B.ends; set n := rawSizes (L.only .guard); set Z := sizesOf S S.channels n; set F := X.steps
  have pk ne := (filled ne).1; have deep ne := (filled ne).2.1; have file ne := (filled ne).2.2
  let rest a c := if F.shown ≠ [] ∧ a < 8 ∧ c < 128 * F.room then pub F a c else 0
  have rng := rows_range (rest := rest) h.1 fun a c => by
    unfold rest; split_ifs with u; exacts [let v := file u.1 a u.2.1 c u.2.2; ⟨v.1, v.2.1⟩, by unfold Sizes.sunk; split <;> omega]
  obtain ⟨s, clipped, same⟩ := holds (Z.rows x rest) fun i k l => by have := (rng i k l).1; rw [Spec.prime_val, Int.abs_eq_natAbs]; omega
  obtain ⟨kw, kt⟩ := k s; obtain ⟨⟨many, five, len⟩, ⟨m, e8⟩, m0, d0, dp⟩ := id room
  have per : 0 < Z.per := by unfold Sizes.per; omega
  have m8 : S.lines / 8 = m := by change S.lines = _ at e8; omega
  have vw i j c : ((tableOf T L).values s).word i j c = tensors .guard (L.laid.getD 0 []) s 0 "safeguard/word_rows" [i / Z.per, (i % Z.per * Z.many + j) * Z.pitch + c] := by rw [← raw_eq T, ← z]; rfl
  have vt v p k : ((tableOf T L).values s).step v p k = tensors .guard (L.laid.getD 0 []) s 0 "safeguard/step_rows" [v / m, 64 * (Z.patterns * (v % m) + p) + k] := by rw [← raw_eq T, ← m8, show S.lines = Z.tokens from rfl, ← z]; rfl
  generalize tv : (tableOf T L).values s = y at *; generalize tt : tensors .guard (L.laid.getD 0 []) s = t at *
  have small i k l : 2 * |t i k l| < prime := tt ▸ least_small prime_eq _
  have inw i j (hj : j < Z.many) c (hc : c < Z.pitch) := (below (below (Nat.mod_lt i per) hj) hc).trans_le len
  have yw i (hi : i < Z.per * 8) j (hj : j < Z.many) c (hc : c < Z.pitch) : y.word i j c = if i ≤ Z.lines then x.word i j c else 0 := by rw [vw, (same _ (Nat.div_lt_of_lt_mul hi)).1 _ (inw i j hj c hc), rows_word (Nat.mod_lt _ per) hj hc, Nat.div_add_mod]
  have int b (hb : b < m) p (hp : p < Z.patterns) k (hk : k < 64) : 64 * (Z.patterns * b + p) + k < n.2 := by have := below hb hp; rw [show Z.tokens / 8 = m from m8, mul_assoc, mul_comm _ m] at dp; rw [mul_comm _ b]; change _ ≤ n.2 at dp; omega
  have yt v (hv : v < Z.tokens) p (hp : p < Z.patterns) k (hk : k < 64) : y.step v p k = x.step v p k := by
    have a : v / m < 8 := Nat.div_lt_of_lt_mul (by omega); have b := Nat.mod_lt v (show 0 < m by omega)
    rw [vt, (same _ a).2 (Nat.ne_of_gt (hp.trans_le' (Nat.zero_le _))) _ (int _ b p hp k hk), rows_step a (b.trans_eq m8.symm) hp hk, show Z.tokens / 8 = m from m8, Nat.div_add_mod]
  have w i (hi : i ≤ S.body.probes + S.spare) j hj c hc := (kw i (per_lt hi) j hj c hc).trans ((yw i (per_lt hi) j hj c hc).trans (if_pos hi))
  have tk := (tokens_iff room w some).1 h.1.2.2
  have ch : 0 < S.channels := Nat.succ_pos _
  have shaped : S.Shaped t := ⟨fun i hi c hc => by
    have hj := Nat.div_lt_of_lt_mul hc; have hc := Nat.mod_lt c ch; rw [← Nat.div_add_mod c S.channels, kw i hi _ hj _ hc, yw i hi _ hj _ hc]; split; exacts [h.1.1 _ ‹_› _ hj _ hc, by omega],
    fun v hv p hp k hk => by rw [kt v hv p hp k hk, yt v hv p hp k hk]; exact h.1.2.1 v hv p hp k hk, tk.1⟩
  have kept k (hk : k < S.question) : stored S n.1 S.channels t (2 * S.many + k) = S.figure t (2 * S.many + k) := sum_congr rfl fun i hi => by
    have := mem_range.1 hi; have lt : 5 * (2 * S.many + k) + i < Z.pitch := by change 5 * (3 * S.many + S.question + _) ≤ _ at five; omega
    have a := kw _ (per_lt le_rfl) 0 many _ lt; have b := inw Z.lines 0 many _ lt
    rw [vw, mul_zero, zero_add] at a; rw [add_zero, mul_assoc] at a b
    rw [show S.asker = Z.lines / Z.per from min_eq_right (by rw [cards]; exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))]; exact congrArg _ ((if_pos b).trans a.symm)
  have raw : Allow.GuardRules.Raw S n.1 S.channels n.2 t := ⟨fun a ha c hc => by rw [(same a (cards ▸ ha)).1 c hc]; exact (rng ..).1, fun u a ha c hc => by rw [(same a (cards ▸ ha)).2 u c hc]; exact (rng ..).2 (by decide),
    fun k hk => by rw [kept k hk, ← S.shelf_ask hk.le]; exact tk.1 k hk⟩
  have hold := (facts_iff room w).2 ⟨h.2.1, h.2.2.1⟩
  have steps : F.Hold S t := fun p u k hk v hv => by have o := pk (List.ne_nil_of_mem u); have hp := o.2.1.1 ▸ o.2.2.2.2.2.2 p u; rw [kt v hv p hp k hk, yt v hv p hp k hk]; exact h.2.2.2 p u v hv k hk
  have zeros (pitch : X.spots S (cut T L) ≠ [] → (cut T L).run * (cut T L).width = S.channels) : Zeros S X.toFacts (cut T L) t := fun u m c hc => by
    have e := pitch (List.ne_nil_of_mem (List.mem_flatMap.2 ⟨u, m, List.mem_map_of_mem (List.mem_range.2 (Nat.pos_of_mul_pos_right (hc.trans_le' (Nat.zero_le _))))⟩))
    rw [e] at hc; have a := kw _ (per_lt (unread_lt m).1.le) _ (unread_lt m).2 c hc
    rw [vw, hold.1 u m c hc] at a; simp only [Facts.spot, add_zero, mul_assoc, e]; exact a.symm
  have filed (ne : F.shown ≠ []) : Allow.GuardRules.Steps S F t := fun a ha => by
    obtain ⟨-, ⟨two, -⟩, -, -, -, -, few⟩ := pk ne; change Z.patterns = _ at two
    have pos : 0 < F.patterns := let ⟨_, u⟩ := List.exists_mem_of_ne_nil _ ne; (few _ u).trans_le' (Nat.zero_le _)
    have lt {b} (hb : b < m) : m * a + b < S.lines := by have := below ha hb; rw [mul_comm] at this; change S.lines = _ at e8; omega
    have one b (hb : b < m) p (hp : p < F.patterns) k (hk : k < 64) : t 0 "safeguard/steps" [m * a + b, p, k] = t 0 "safeguard/step_rows" [a, 64 * (F.patterns * b + p) + k] := by
      rw [kt _ (lt hb) p (two ▸ hp :) k hk, vt, mul_comm m, (cut_up hb).1, (cut_up hb).2, two]
    refine ⟨m8 ▸ one, fun c hc => ?_⟩
    split_ifs with u; swap; · exact ((file ne a ha c hc).2.2.resolve_left (u <| .inl ·)).resolve_left (u <| .inr ·)
    by_cases v : c / 64 < m * F.patterns; swap
    · rw [(same a ha).2 (by change Z.patterns ≠ 0; omega) c (hc.trans_le (deep ne).1)]; simp [Sizes.rows, rest, show Z.tokens / 8 = m from m8, two, v, ne, ha, hc]
    have hb := Nat.div_lt_of_lt_mul (mul_comm m _ ▸ v); have hp := Nat.mod_lt (c / 64) pos; have hk := Nat.mod_lt c (show 0 < 64 by omega)
    have := (one _ hb _ hp _ hk).symm.trans (steps _ (u.elim ((deep ne).2 · _ hp) id) _ hk _ (lt hb))
    rw [Nat.div_add_mod, Nat.div_add_mod, Filed.step, m8, mul_comm m, (cut_up hb).1, (cut_up hb).2, Nat.div_add_mod] at this
    rw [this, pub]; congr 2 <;> omega
  have base : guards T L s := by
    constructor
    · simp only [guarding, guardingAt, e, List.map_singleton, List.head?_cons, Option.elim, List.foldl, Nat.zero_max, tt]; exact (raw_iff ok q ((inw 0 0 many 0 ch).trans_le' (Nat.zero_le _)) d0 small).2 raw
    · simp only [guarding, guardingAt, e]; rintro (_ | d) - _ ⟨⟩; rwa [tt]
  refine ⟨s, clipped, base, by rw [z, tv]; exact ⟨fun i hi j hj c hc => ((yw i (per_lt hi) j hj c hc).trans (if_pos hi)).symm, fun v hv p hp k hk => (yt v hv p hp k hk).symm⟩, fun fk pitch => ⟨base, ⟨trivial, ?_⟩, ?_, ?_⟩⟩
  · simp only [showing, e]; rintro (_ | d) - _ ⟨⟩; rw [widened_eq, tt]; exact ⟨hold, tk.2⟩
  · rw [widened_eq, tt, e]; exact List.forall_mem_singleton.2 steps
  have := (further_iff ok q ((inw 0 0 many 0 ch).trans_le' (Nat.zero_le _)) d0 fk pk small).2 ⟨raw, shaped, ⟨hold, tk.2, steps⟩, kept, zeros pitch, filed⟩
  simp only [widened_eq, tt, Further.raw, rawData, showing, marked, Further.filed, apply_ite Prod.snd, guarding, guardingAt, e, List.map_singleton, List.head?_cons, Option.elim, List.foldl, Nat.zero_max]; exact this
/-- **All lawful values can be committed.** -/
theorem onto {once batch shared P} (c : X.faultsBy T L once batch shared = []) (c' : X.blankFaults T L P once = []) (r : Reads T L) {x} (h : Lawful X T L x) :
    ∃ s : (T.guarded (X.meaning T L)).safe.Weights, (tableOf T L).sizes.Agree x ((tableOf T L).values s.1) := by
  obtain ⟨B, e, -⟩ := one T L; obtain ⟨ok, fk, pk⟩ := checked c e; obtain ⟨a, b, d⟩ := blank_gives c' e pk
  obtain ⟨s, u, -, v, w⟩ := onto_at e r ⟨ok, fk.2.2.1, fun n => (fk.2.2.2.2.2.2 0 n).1.false⟩ a d h
  exact ⟨⟨s, u, w fk b⟩, v⟩
end KL.Blocks
