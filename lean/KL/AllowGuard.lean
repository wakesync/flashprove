-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowGuard.lean: the safeguard's one-time rules against plain conditions. From an earlier text of ../lean-spec. -/
import KL.CardsTold
/-! What the implementation's rules on a safeguard say, without advice. -/
namespace Allow.GuardRules
open KL KL.Spec KL.Ends KL.Ends.Model KL.Says Finset Function
variable (S : Model) (len pitch steps : ℕ) (g : Tensors)
abbrev first : ℕ := (S.body.probes + S.spare) % ((S.body.probes + S.spare + 8) / 8) * (S.many * pitch)
def stored (k : ℕ) : ℤ := ∑ i ∈ range 5, 2 ^ (16 * i) * if first S pitch + (5 * k + i) < len then g 0 "safeguard/word_rows" [S.asker, first S pitch + (5 * k + i)] else 0
structure Raw : Prop where
  words : ∀ a < S.cards, ∀ c < len, -32896 ≤ g 0 "safeguard/word_rows" [a, c] ∧ g 0 "safeguard/word_rows" [a, c] ≤ 32639
  rows : S.patterns ≠ 0 → ∀ a < S.cards, ∀ c < steps, -S.sunk ≤ g 0 "safeguard/step_rows" [a, c] ∧ g 0 "safeguard/step_rows" [a, c] ≤ 127
  question : ∀ k < S.question, 0 ≤ stored S len pitch g (2 * S.many + k) ∧ stored S len pitch g (2 * S.many + k) < S.vocabulary
def asked (col : Var) (word : Ex) (f : ℕ) : Ex := is S.card S.asker * .total ((List.range 5).map fun i => power (16 * i) * .sum col (.tie (var col) ⟨f + (10 * S.many + i), [(5, S.asking)]⟩ * word))
abbrev askedRaw : Ex := asked S ⟨len - 1, 66⟩ (.leaf (kept "safeguard/word_rows") [.on [S.card], .on [⟨len - 1, 66⟩]]) (first S pitch)
abbrev askedWords : Ex := asked S S.channel (.leaf (kept "safeguard/words") [.num (S.body.probes + S.spare), .on [S.channel]]) 0
variable {S len pitch steps g} {W : World} {e : Env}
theorem askedRaw_val (pos : 0 < len) : (askedRaw S len pitch).val W e = if e S.card = S.asker then stored S len pitch W.weights (2 * S.many + e S.asking) else 0 := by
  by_cases a : e S.card = S.asker; swap; · simp [asked, a]
  simp only [asked, Ex.val_mul, Ex.val_total, List.map_map]
  rw [List.map_congr_left (g := fun i => 2 ^ (16 * i) * if first S pitch + (5 * (2 * S.many + e S.asking) + i) < len then W.weights 0 "safeguard/word_rows" [S.asker, first S pitch + (5 * (2 * S.many + e S.asking) + i)] else 0) fun i m => by
    have k (c) : Aff.val (update e ⟨len - 1, 66⟩ c) ⟨first S pitch + (10 * S.many + i), [(5, S.asking)]⟩ = first S pitch + (5 * (2 * S.many + e S.asking) + i) := by simp [Aff.val]; omega
    generalize first S pitch = f at *
    simp [k, World.weights, a, Nat.sub_add_cancel pos]]
  simp [a]; simp only [stored, mul_ite, mul_zero]; rfl
theorem askedWords_val (h : 5 * (2 * S.many + e S.asking) + 5 ≤ S.channels) : (askedWords S).val W e = if e S.card = S.asker then S.figure W.weights (2 * S.many + e S.asking) else 0 := by
  by_cases a : e S.card = S.asker; swap; · simp [asked, a]
  have := Facts.numbered_val (S := S) (W := W) (j := ⟨10 * S.many, [(5, S.asking)]⟩) (x := 0) (n := 2 * S.many + e S.asking) a (by simp) ⟨by simp [Aff.val]; omega, h⟩
  rw [if_pos a]; simpa only [asked, Facts.numbered, Ex.val_mul, Ex.val_sub, zero_add, show (0 : Ex).val W e = 0 from rfl, sub_zero] using this
theorem asker_lt (ok : S.ok) : S.asker < S.cards := by have := ok.1.1; unfold asker; omega
theorem stored_small (ok : S.ok) (h : ∀ a < S.cards, ∀ c < len, -32896 ≤ g 0 "safeguard/word_rows" [a, c] ∧ g 0 "safeguard/word_rows" [a, c] ≤ 32639) (k) : |stored S len pitch g k| < 2 ^ 80 := by
  have b (c) : -32896 ≤ (if c < len then g 0 "safeguard/word_rows" [S.asker, c] else 0) ∧ (if c < len then g 0 "safeguard/word_rows" [S.asker, c] else 0) ≤ 32639 := by
    split; exacts [h _ (asker_lt ok) _ ‹_›, by omega]
  have := b (first S pitch + (5 * k + 0)); have := b (first S pitch + (5 * k + 1)); have := b (first S pitch + (5 * k + 2)); have := b (first S pitch + (5 * k + 3)); have := b (first S pitch + (5 * k + 4))
  simp only [stored, sum_range_succ, sum_range_zero, abs_lt]; omega
/-- The limbs at a token of the question. -/
def spelt (W : World) (key : String) (a k : ℕ) : ℤ := W (cell key) [0, a, k] + 128 * W (cell key) [1, a, k] + 16384 * W (cell key) [2, a, k]
theorem vocabulary_of {col word f} (H : (S.inVocabulary col word f).Hold W) (o : Ok e) (v : S.vocabulary ≤ 2 ^ 20) (small : |(asked S col word f).val W e| < 2 ^ 80) :
    (asked S col word f).val W e = spelt W "safeguard/word_rows/limbs0" (e S.card) (e S.asking) ∧ 0 ≤ (asked S col word f).val W e ∧ (asked S col word f).val W e < S.vocabulary := by
  have l0 (i) (hi : i ≤ 2) := (H _ (o.update (v := limb 3) hi)).within _ (.head _)
  have l1 (i) (hi : i ≤ 2) := (H _ (o.update (v := limb 3) hi)).within _ (.tail _ (.head _))
  have z0 : prime ∣ (asked S col word f - _).val W e := (H _ o).zero _ (.head _)
  have z1 : prime ∣ (_ - asked S col word f - _).val W e := (H _ o).zero _ (.tail _ (.head _))
  simp only [Ex.val_sub] at z0 z1; generalize (asked S col word f).val W e = x at *
  simp [limbs, List.range_succ] at l0 l1 z0 z1
  have := l0 0; have := l0 1; have := l0 2; have := l1 0; have := l1 1; have := l1 2; rw [abs_lt] at small
  have := near_eq z0; have := near_eq z1; unfold spelt; omega
theorem small_vocabulary (ok : S.ok) : S.vocabulary ≤ 2 ^ 20 := by have := ok.2.2.1; omega
def at' (S : Model) (k : ℕ) : Env := update (update (fun _ => 0) S.card S.asker) S.asking k
theorem at_ok {k} (hk : k < S.question) : Ok (at' S k) := (ok_zero.update (v := S.card) (i := S.asker) (min_le_left ..)).update (v := S.asking) (Nat.le_sub_one_of_lt hk)
@[simp] theorem at_card {k} : at' S k S.card = S.asker := by simp [at']
@[simp] theorem at_asking {k} : at' S k S.asking = k := by simp [at']
theorem raw_of (ok : S.ok) (pos : 0 < len) (H : (S.rawRules len pitch steps).Hold W) : Raw S len pitch steps W.weights ∧
    ∀ k < S.question, stored S len pitch W.weights (2 * S.many + k) = spelt W "safeguard/word_rows/limbs0" S.asker k := by
  obtain ⟨H, G⟩ := hold_append H
  have o {len a c} (ha : a < S.cards) (hc : c < len) := (ok_zero.update (v := S.card) (Nat.le_sub_one_of_lt ha)).update (v := ⟨len - 1, 66⟩) (Nat.le_sub_one_of_lt hc)
  have w : ∀ a < S.cards, ∀ c < len, -32896 ≤ W.weights 0 "safeguard/word_rows" [a, c] ∧ W.weights 0 "safeguard/word_rows" [a, c] ≤ 32639 := fun a ha c hc => by
    simpa [World.weights] using (G _ (o ha hc)).within _ (List.mem_append_right _ (.head _))
  have q k (hk : k < S.question) := vocabulary_of H (at_ok hk) (small_vocabulary ok) (by erw [askedRaw_val pos]; simpa using stored_small ok w _)
  replace q k hk := by have := q k hk; erw [askedRaw_val pos] at this; simp only [at_card, at_asking, if_true] at this; exact this
  exact ⟨⟨w, fun p a ha c hc => by simpa [World.weights] using (G _ (o ha hc)).within (kept "safeguard/step_rows", [.on [S.card], .on [⟨steps - 1, 66⟩]], -S.sunk, 127) (List.mem_append_left _ (by rw [if_neg p]; exact .head _)),
    fun k hk => (q k hk).2⟩, fun k hk => (q k hk).1⟩

/-- A world holds the limbs of x under these two keys. -/
def Limbs (S : Model) (W : World) (low high : String) (x : ℕ → ℤ) : Prop := ∀ i a k,
  W (cell low) [i, a, k] = (if a = S.asker then x k else 0) / 128 ^ i % 128 ∧ W (cell high) [i, a, k] = (S.vocabulary - 1 - if a = S.asker then x k else 0) / 128 ^ i % 128
theorem limbs_at {low high x} {v : Var} {X : Ex} (L : Limbs S W low high x) (n : v.name ≠ 53) (big : 0 < S.vocabulary ∧ S.vocabulary ≤ 2 ^ 20) (r : 0 ≤ x (e v) ∧ x (e v) < S.vocabulary) (h : X.val W e = if e S.card = S.asker then x (e v) else 0) :
    Rules.At { zero := [X - limbs low 3 [.on [S.card], .on [v]], .num (S.vocabulary - 1) - X - limbs high 3 [.on [S.card], .on [v]]]
               within := [(cell low, [.on [limb 3], .on [S.card], .on [v]], 0, 127), (cell high, [.on [limb 3], .on [S.card], .on [v]], 0, 127)] } W e := by
  have a i := (L i (e S.card) (e v)).1; have b i := (L i (e S.card) (e v)).2
  have y : 0 ≤ (if e S.card = S.asker then x (e v) else 0) ∧ (if e S.card = S.asker then x (e v) else 0) < S.vocabulary := by split <;> omega
  generalize (if e S.card = S.asker then x (e v) else 0) = z at *
  refine ⟨List.forall_mem_cons.2 ⟨zero_dvd ?_, List.forall_mem_singleton.2 (zero_dvd ?_)⟩, nofun, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩ <;>
    simp [limbs, List.range_succ, a, b, h] <;> omega
theorem sizes (ok : S.ok) (q : S.question ≠ 0) : (0 < S.vocabulary ∧ S.vocabulary ≤ 2 ^ 20) ∧ 5 * (2 * S.many + S.question) ≤ S.channels := by
  have := (ok.2.2.2.2.2.2 q).1; exact ⟨⟨by omega, small_vocabulary ok⟩, (ok.2.2.2.2.2.2 q).2.2.2.1.2.1.2.2.1⟩
theorem raw_hold (ok : S.ok) (q : S.question ≠ 0) (pos : 0 < len) (some : 0 < steps) (R : Raw S len pitch steps W.weights) (L : Limbs S W "safeguard/word_rows/limbs0" "safeguard/word_rows/limbs1" fun k => stored S len pitch W.weights (2 * S.many + k)) :
    (S.rawRules len pitch steps).Hold W := fun e o => by
  have ask : e S.asking < S.question := by have := o S.asking; simp only at this; omega
  have card : e S.card < S.cards := by have := o S.card; have := ok.1.1; simp only at *; omega
  have col : e ⟨len - 1, 66⟩ < len := by have := o ⟨len - 1, 66⟩; simp only at this; omega
  have A := limbs_at (e := e) (v := S.asking) (X := askedRaw S len pitch) L (by simp) (sizes ok q).1 (R.question _ ask) (askedRaw_val pos)
  refine ⟨List.forall_mem_append.2 ⟨A.zero, nofun⟩, nofun, List.forall_mem_append.2 ⟨A.within, List.forall_mem_append.2 ⟨?_, List.forall_mem_singleton.2 (by simpa [World.weights] using R.words _ card _ col)⟩⟩⟩
  split; exacts [nofun, List.forall_mem_singleton.2 (by simpa [World.weights] using R.rows ‹_› _ card (e ⟨steps - 1, 66⟩) (by have := o ⟨steps - 1, 66⟩; simp only at this; omega))]
theorem shape_hold (ok : S.ok) (q : S.question ≠ 0) (R : S.Shaped W.weights) {x} (L : Limbs S W "safeguard/word_rows/limbs0" "safeguard/word_rows/limbs1" x) (same : ∀ k < S.question, x k = S.figure W.weights (2 * S.many + k)) :
    S.shapeRules.Hold W := fun e o => by
  have ask : e S.asking < S.question := by have := o S.asking; simp only at this; omega
  have z := sizes ok q
  have A := limbs_at (e := e) (v := S.asking) (X := askedWords S) L (by simp) z.1 (by rw [same _ ask, ← shelf_ask ask.le]; exact R.2.2 _ ask) (by rw [same _ ask]; exact askedWords_val (by omega))
  refine ⟨List.forall_mem_append.2 ⟨A.zero, nofun⟩, nofun, List.forall_mem_append.2 ⟨A.within, List.forall_mem_cons.2 ⟨?_, ?_⟩⟩⟩
  · have hc : e S.channel < S.channels := by have := o S.channel; simp at this; omega
    simpa [World.weights, Ix.val_on, size_eq hc] using R.1 (e S.line) (by have := o S.line; simp only at this; omega) _ (wide_lt (S.which_lt o) hc)
  · split; · nofun
    have := ok.2.2.1
    exact List.forall_mem_singleton.2 (by simpa [World.weights] using R.2.1 (e S.word) (by have := o S.word; simp only at this; omega) (e S.pattern) (by have := o S.pattern; simp only at this; omega) (e state) (Nat.lt_succ_of_le (o state)))

/-! ## Further settings -/
variable {F : Facts} {C : Facts.Cut} {P : Filed}
def Zeros (S : Model) (F : Facts) (C : Facts.Cut) (g : Tensors) : Prop := ∀ q ∈ F.unread S, ∀ c < C.run * C.width, g 0 "safeguard/word_rows" [(Facts.spot S C q 0).1, (Facts.spot S C q 0).2 * C.width + c] = 0
theorem zero_small {x : ℤ} (h : prime ∣ x) (s : 2 * |x| < prime) : x = 0 := Int.eq_zero_of_abs_lt_dvd h (by have := abs_nonneg x; omega)
theorem eq_small {x y : ℤ} (h : prime ∣ x - y) (s : 2 * |x| < prime) (t : 2 * |y| < prime) : x = y := sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h (by have := abs_sub x y; omega))
theorem unread_lt {i} (m : i ∈ F.unread S) : i.1 < S.body.probes + S.spare ∧ i.2 < S.many := by
  obtain ⟨j, a, m⟩ := List.mem_flatMap.1 m; cases e : F.reads.getD j none <;> rw [e] at m; · cases m
  obtain ⟨_, n, rfl⟩ := List.mem_map.1 m; exact ⟨List.mem_range.1 (List.mem_filter.1 n).1, List.mem_range.1 a⟩
theorem spot_lt (k : F.ok S C) {i j} (m : i ∈ F.unread S) (a : j < C.run) : (Facts.spot S C i j).1 < 8 ∧ (Facts.spot S C i j).2 < C.places := by
  have lt := unread_lt m; have fit := k.2.2.2.2.2.1
  refine ⟨Nat.div_lt_of_lt_mul (by omega), ?_⟩
  have := Nat.mul_le_mul_right S.many (Nat.mod_lt i.1 (show 0 < (S.body.probes + S.spare + 8) / 8 by omega)); rw [Nat.succ_mul] at this
  have := Nat.mul_le_mul_right C.run ((Nat.add_lt_add_left lt.2 _).trans_le this); rw [Nat.succ_mul] at this; simp only [Facts.spot]; omega
theorem zeros_of (k : F.ok S C) (D : Based (C.mask (F.spots S C)) W) (H : (F.rules S C).Hold W) : Zeros S F C W.weights := fun i m c hc => by
  have H := (hold_append (hold_append H).2).1; have wide := k.2.2.2.1; have cards := k.2.2.1
  have a : c / C.width < C.run := Nat.div_lt_of_lt_mul (by rwa [mul_comm]); have b := spot_lt k m a
  have d : (Facts.spot S C i 0).2 * C.width + c = C.width * (Facts.spot S C i (c / C.width)).2 + c % C.width := by simp only [Facts.spot]; rw [add_zero, mul_add, add_assoc (_ * _), Nat.div_add_mod, mul_comm]
  have u := (H _ (((ok_zero.update (v := S.card) (i := (Facts.spot S C i (c / C.width)).1) (by simp; omega)).update (v := C.place) (Nat.le_sub_one_of_lt b.2)).update (v := C.word) (Nat.le_sub_one_of_lt (Nat.mod_lt c wide)))).zero _ (List.mem_append_right _ (.head _))
  have one := (D.2 _ (.head _) _ (.cons (Nat.le_of_lt_succ b.1) (.cons (Nat.le_sub_one_of_lt b.2) .nil))).trans (if_pos (List.mem_flatMap.2 ⟨i, m, List.mem_map_of_mem (List.mem_range.2 a)⟩))
  simp only at one; simp [one, Ix.val_on, Nat.sub_add_cancel wide] at u
  rw [d]; exact zero_small u (D.1 _ _)
theorem facts_hold (ok : S.ok) (q : S.question ≠ 0) (k : F.ok S C) (D : Based (C.mask (F.spots S C)) W) (sh : S.shapeRules.Hold W) (H : F.Hold S W.weights) (A : Facts.Ahead S W.weights) (Z : Zeros S F C W.weights)
    (L : Limbs S W "safeguard/word_rows/limbs2" "safeguard/word_rows/limbs3" fun k => S.number W.weights (3 + S.question + k)) : (F.rules S C).Hold W := fun e o => by
  have z := sizes ok q; have hw := S.which_lt o; have wide := k.2.2.2.1; have cards := k.2.2.1; have room := k.2.2.2.2.1
  have ask : e S.asking < S.question := by have := o S.asking; simp only at this; omega
  have said {j y n} (no : S.channel ∉ j.ms.map (·.2)) (v : j.val e = 5 * n ∧ 5 * n + 5 ≤ S.channels) (w : Ex.val W y e = S.figure W.weights n) : prime ∣ (Facts.numbered S j y).val W e := by
    by_cases a : e S.card = S.asker; swap; · simp [Facts.numbered, a]
    rw [Facts.numbered_val a no v, w]; simp
  have rest : (Facts.ahead S (Facts.numbered S)).At W e := by
    unfold Facts.ahead; cases p : S.prompted; · exact ⟨nofun, nofun, nofun⟩
    rename_i n; have more := k.2.2.2.2.2.2 n p
    have lt : e (Facts.spoken n) < n := by have := o (Facts.spoken n); simp only at this; omega
    have B := limbs_at (e := e) (v := Facts.spoken n) (X := Facts.numbered S ⟨5 * (3 * S.many + S.question), [(5, Facts.spoken n)]⟩ 0) L (by simp) z.1 ((A n p).1 _ lt) (by
      by_cases a : e S.card = S.asker; swap; · simp [Facts.numbered, a]
      rw [Facts.numbered_val (n := 3 * S.many + S.question + e (Facts.spoken n)) a (by simp) ⟨by simp [Aff.val]; omega, by omega⟩, if_pos a, Model.number, shelf_prompt]; exact sub_zero _)
    refine ⟨List.forall_mem_append.2 ⟨B.zero, List.forall_mem_map.2 fun s m => said (n := 3 * S.many + S.question) (by simp [num]) ⟨rfl, by omega⟩ ?_⟩, nofun, B.within⟩
    have := (A n p).2 s (Option.mem_toList.1 m); rw [Model.number, show S.shelf (3 + S.question) = _ from shelf_prompt 0] at this; exact this.symm
  refine ⟨List.forall_mem_append.2 ⟨(sh e o).zero, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, ?_⟩, rest.zero⟩⟩, List.forall_mem_append.2 ⟨(sh e o).bits, rest.bits⟩, List.forall_mem_append.2 ⟨(sh e o).within, rest.within⟩⟩
  · have pub {f l} (b : f ≤ S.many) (h : ∀ x ∈ List.getD l (e S.which) none, S.figure W.weights (f + e S.which) = x) : ∀ a ∈ Facts.known S (Facts.numbered S) f l, prime ∣ a.val W e := by
      unfold Facts.known; split; swap; · nofun
      have p := Facts.byProbe_val (S := S) (n := f) o
      refine List.forall_mem_singleton.2 ?_
      rw [Ex.val_mul, among_val o]; cases x : List.getD l (e S.which) none; · simp
      exact (said (fun m => nomatch p.2 _ m) ⟨p.1, by omega⟩ (by rw [Facts.values_val o, x]; exact (h _ x).symm)).mul_left _
    simp only [Facts.numbers, List.forall_mem_append, List.forall_mem_map, Option.mem_toList]
    refine ⟨⟨pub (by omega) (H.2.1 _ hw), pub le_rfl (H.2.2.1 _ hw)⟩, fun y m => said (n := 2 * S.many + e S.asking) (by simp) ⟨by simp [Aff.val]; omega, by omega⟩ ?_⟩
    have := H.2.2.2 y m _ ask; rw [Model.number, shelf_ask ask.le] at this; rw [this]
    simp only [Ex.val_total, List.map_map]; exact (sum_eq_single_of_mem _ (mem_range.2 ask) fun k _ ne => by simp [ne.symm]).trans (by simp)
  refine List.forall_mem_cons.2 ⟨zero_dvd ?_, List.forall_mem_map.2 fun i m => zero_dvd ?_⟩
  · have one := D.2 _ (.head _) [e S.card, e C.place] (.cons (by have := o S.card; simp only at this; omega) (.cons (o C.place) .nil))
    have w : e C.word < C.width := by have := o C.word; simp only at this; omega
    simp only at one; simp [one, Ix.val_on, Nat.sub_add_cancel wide]; intro m
    obtain ⟨i, m, h⟩ := List.mem_flatMap.1 m; obtain ⟨j, a, h⟩ := List.mem_map.1 h; have a := List.mem_range.1 a
    have := Z i m (C.width * j + e C.word) (by nlinarith)
    simp only [Facts.spot, Prod.mk.injEq] at h this; rw [← h.1, ← h.2]; refine Eq.trans (congrArg (fun c => W (kept "safeguard/word_rows") [i.1 / ((S.body.probes + S.spare + 8) / 8), c]) ?_) this; ring
  have hc : e S.channel < S.channels := by have := o S.channel; simp at this; omega
  have lt := unread_lt m; have a := H.1 i m _ hc; have b := Z i m (e S.channel) (by omega)
  simp only [World.weights] at a b
  simp [size_eq hc, Nat.le_sub_one_of_lt lt.2, Ix.val_on]
  simp [Aff.val, a, b]

def pub (P : Filed) (a c : ℕ) : ℤ := P.worth (Word.digitOf P.file (8 * (c % 4)) 8 (32 * P.block * a + c / 4))
def Steps (S : Model) (P : Filed) (g : Tensors) : Prop := ∀ a < 8,
  (∀ b < S.lines / 8, ∀ p < P.patterns, ∀ k < 64, g 0 "safeguard/steps" [S.lines / 8 * a + b, p, k] = g 0 "safeguard/step_rows" [a, 64 * (P.patterns * b + p) + k]) ∧
  ∀ c < 128 * P.room, pub P a c = if P.shown.length = P.patterns ∨ c / 64 % P.patterns ∈ P.shown then g 0 "safeguard/step_rows" [a, c] else 0
open Filed in
def rule1 (S : Model) (F : Filed) : Ex := (if F.shown.length = F.patterns then 1 else .leaf (datum "steps/open") [.on [run 75, run 76]]) * .leaf (kept "safeguard/step_rows") [.on [S.card], .on [F.line, run 75, run 76, quad, byte]] - .total ((List.range 4).map fun b => is byte b *
    .sum F.gate (.tie (var F.gate) ⟨0, [(32 * F.block, S.card), (2048, F.line), (128, run 75), (8, run 76), (1, quad)]⟩ * counting value (.leaf (datum "steps/byte" b) [.on [F.gate], .on [value]])))
open Filed in
def rule2 (S : Model) (F : Filed) : Ex := .leaf (kept "safeguard/steps") [.on [S.card, token (S.lines / 8)], .on [S.pattern], .on [state]] - .sum F.deck (.sum F.col (.tie ⟨0, [(F.wide, F.deck), (1, F.col)]⟩ ⟨0, [(64 * F.patterns, token (S.lines / 8)), (64, S.pattern), (1, state)]⟩ * .leaf (kept "safeguard/step_rows") [.on [S.card], .on [F.deck, F.col]]))
theorem rules_eq : P.rules S = S.shapeRules ++ { zero := [rule1 S P, rule2 S P] } := rfl
theorem rule2_val (h : P.ok S) (b : e (Filed.token (S.lines / 8)) < S.lines / 8) (p : e S.pattern < P.patterns) (k : e state < 64) : (rule2 S P).val W e =
    W.weights 0 "safeguard/steps" [S.lines / 8 * e S.card + e (Filed.token (S.lines / 8)), e S.pattern, e state] - W.weights 0 "safeguard/step_rows" [e S.card, 64 * (P.patterns * e (Filed.token (S.lines / 8)) + e S.pattern) + e state] := by
  have := Nat.mul_le_mul_left P.patterns b; rw [Nat.mul_succ] at this; have := h.2.2.2.1
  obtain ⟨u, hu⟩ : ∃ u, u = P.patterns * e (Filed.token (S.lines / 8)) + e S.pattern := ⟨_, rfl⟩; rw [← hu]
  have cut := h.2.2.2.2.2.1.2
  have decks (f : ℕ → ℤ) (n) (hn : n < P.rows * P.wide) : ∑ r ∈ range (P.rows - 1 + 1), ∑ q ∈ range (P.wide - 1 + 1), (if P.wide * r + q = n then f (P.wide * r + q) else 0) = f n := by
    have w := Nat.pos_of_mul_pos_left (hn.trans_le' n.zero_le); have w' := Nat.pos_of_mul_pos_right (hn.trans_le' n.zero_le); rw [Nat.sub_add_cancel w, Nat.sub_add_cancel w']
    rw [sum_eq_single_of_mem (n / P.wide) (mem_range.2 (Nat.div_lt_of_lt_mul (mul_comm P.rows _ ▸ hn))) fun r _ ne => sum_eq_zero fun q m => if_neg fun e => ne (by rw [← e, Nat.mul_add_div w, Nat.div_eq_of_lt (mem_range.1 m), add_zero]),
      sum_eq_single_of_mem (n % P.wide) (mem_range.2 (Nat.mod_lt _ w)) fun q _ ne => if_neg fun e => ne (by have := Nat.div_add_mod n P.wide; omega), Nat.div_add_mod, if_pos rfl]
  have wide : P.wide - 1 + 1 = P.wide := Nat.sub_add_cancel (Nat.pos_of_mul_pos_left (a := P.rows) (by omega))
  simp [rule2, Ix.val_on]
  simp [Aff.val, World.weights, show 64 * P.patterns * e (Filed.token (S.lines / 8)) + (64 * e S.pattern + e state) = 64 * u + e state by rw [hu]; ring, size_eq b]
  simpa only [wide] using decks (W (Model.kept "safeguard/step_rows") [e S.card, ·]) (64 * u + e state) (by omega)
theorem rule1_val (h : P.ok S) (D : Based (P.counts ++ P.data) W) (o : Ok e) (pos : 0 < P.room) {c} (hc : c = 8192 * e P.line + (512 * e (Filed.run 75) + (32 * e (Filed.run 76) + (4 * e Filed.quad + e Filed.byte)))) :
    (rule1 S P).val W e = (if P.shown.length = P.patterns ∨ c / 64 % P.patterns ∈ P.shown then W.weights 0 "safeguard/step_rows" [e S.card, c] else 0) - pub P (e S.card) c := by
  obtain ⟨cards, ⟨two, mask⟩, even, a, b, nd, few⟩ := h
  have h1 := o (Filed.run 75); have h2 := o (Filed.run 76); have h3 := o Filed.quad; have hb := o Filed.byte; have h4 := o P.line; have h5 := o S.card; simp only at h1 h2 h3 hb h4 h5
  have lt : 32 * P.block * e S.card + c / 4 ≤ P.top := by have := Nat.mul_le_mul_left (32 * P.block) (show e S.card ≤ 7 by omega); unfold Filed.top; omega
  have z (n) (hn : n ≤ P.top) : ∑ u ∈ range 256, W (datum "ends/range" 255) [u] * W (datum "steps/byte" (e Filed.byte)) [n, u] = P.worth (Word.digitOf P.file (8 * e Filed.byte) 8 n) :=
    sum_one (v := Filed.value) (g := P.worth) (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) fun u hu => by
      rw [D.2 _ (.head _) _ (.cons hu .nil), D.2 _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hb))))) _ (.cons hn (.cons hu .nil)), mul_comm]; rfl
  unfold rule1; rw [Ex.val_sub]; congr 1
  · by_cases n : P.shown.length = P.patterns; · simp [n, Ix.val_on, hc, World.weights]
    have one : W (datum "steps/open") [16 * e (Filed.run 75) + e (Filed.run 76)] = if c / 64 % P.patterns ∈ P.shown then 1 else 0 := (D.2 _ (.tail _ (.head _)) _ (.cons (by omega) .nil)).trans (by
      refine if_congr ?_ rfl rfl; simp only [List.headD]; rw [show (16 * e (Filed.run 75) + e (Filed.run 76)) / 2 = c / 64 % 128 by omega, Nat.mod_mod_of_dvd _ (mask.resolve_left n)])
    simp [n, Ix.val_on, one, ← hc, World.weights]
  simp [counting, comp_def, sum_map_range, Ix.val_on]
  simp [Aff.val, Nat.lt_succ_of_le hb, hb, show 2048 * e P.line + (128 * e (Filed.run 75) + (8 * e (Filed.run 76) + e Filed.quad)) = c / 4 by omega, lt, z _ lt, pub, show c % 4 = e Filed.byte by omega]
theorem pub_small (a c) : 2 * |pub P a c| < prime := by
  have : Word.digitOf P.file (8 * (c % 4)) 8 (32 * P.block * a + c / 4) < 256 := Nat.mod_lt _ (by omega)
  simp only [pub, Filed.worth, Spec.prime_val, Int.abs_eq_natAbs]; split_ifs <;> omega
theorem steps_of (h : P.ok S) (D : Based (P.counts ++ P.data) W) (H : (P.rules S).Hold W) : Steps S P W.weights := fun a ha => by
  rw [rules_eq] at H; have H := (hold_append H).2; have cards := h.1; have two := h.2.1.1; have nd := h.2.2.2.2.2.1
  have o := ok_zero.update (v := S.card) (i := a) (by simp only; omega)
  refine ⟨fun b hb p hp k hk => ?_, fun c hc => ?_⟩
  · have y := (H _ (((o.update (v := S.pattern) (i := p) (by simp only; omega)).update (v := Filed.token (S.lines / 8)) (i := b) (by simp only; omega)).update (v := state) (i := k) (by simp only; omega))).zero _ (.tail _ (.head _))
    rw [rule2_val h (by simpa) (by simpa) (by simpa)] at y
    exact eq_small (by simpa using y) (D.1 _ _) (D.1 _ _)
  have u := ((((o.update (v := P.line) (i := c / 8192) (by simp only; omega)).update (v := Filed.run 75) (i := c / 512 % 16) (by simp only; omega)).update (v := Filed.run 76) (i := c / 32 % 16) (by simp only; omega)).update
    (v := Filed.quad) (i := c / 4 % 8) (by simp only; omega)).update (v := Filed.byte) (i := c % 4) (by simp only; omega)
  have x := (H _ u).zero _ (.head _)
  rw [rule1_val (c := c) h D u (by omega) (by simp; omega)] at x
  exact (eq_small (by simpa using x) (by split; exacts [D.1 _ _, by simp [Spec.prime_val]]) (pub_small _ _)).symm
theorem steps_hold (ok : S.ok) (q : S.question ≠ 0) (h : P.ok S) (ne : P.shown ≠ []) (D : Based (P.counts ++ P.data) W) (sh : S.shapeRules.Hold W) (H : Steps S P W.weights) : (P.rules S).Hold W := fun e o => by
  have z := sizes ok q; have l := ok.2.2.1.2.2.1; have ⟨cards, ⟨two, _⟩, even, a, _, _, few⟩ := h
  have pp : 0 < P.patterns := by obtain ⟨p, m⟩ := List.exists_mem_of_ne_nil _ ne; have := few p m; omega
  have ll : 0 < S.lines / 8 := by omega
  have pos : 0 < P.room := by have := Nat.mul_pos pp ll; omega
  have h1 := o (Filed.run 75); have h2 := o (Filed.run 76); have h3 := o Filed.quad; have hb := o Filed.byte; have h4 := o P.line; have h5 := o S.card; have h6 := o S.pattern; have h7 := o state; have h8 := o (Filed.token (S.lines / 8)); simp only at h1 h2 h3 hb h4 h5 h6 h7 h8
  rw [rules_eq]
  refine ⟨List.forall_mem_append.2 ⟨(sh e o).zero, List.forall_mem_cons.2 ⟨zero_dvd ?_, List.forall_mem_singleton.2 (zero_dvd ?_)⟩⟩, List.forall_mem_append.2 ⟨(sh e o).bits, nofun⟩, List.forall_mem_append.2 ⟨(sh e o).within, nofun⟩⟩
  · rw [rule1_val h D o pos rfl, (H _ (by omega)).2 _ (by omega), sub_self]
  · rw [rule2_val h (by omega) (by omega) (by omega), (H _ (by omega)).1 _ (by omega) _ (by omega) _ (by omega), sub_self]

/-! ## The advice -/
def world (S : Model) (len pitch : ℕ) (spots : List (ℕ × ℕ)) (P : Filed) (g : Tensors) : World := fun n l => let a := l.headD 0; let b := l.getD 1 0
  let x := if b = S.asker then stored S len pitch g (2 * S.many + l.getD 2 0) else 0; let y := if b = S.asker then S.number g (3 + S.question + l.getD 2 0) else 0
  if n.kind = .weight then g n.layer n.key l
  else if n.key = "safeguard/word_rows/limbs0" then x / 128 ^ a % 128 else if n.key = "safeguard/word_rows/limbs1" then (S.vocabulary - 1 - x) / 128 ^ a % 128
  else if n.key = "safeguard/word_rows/limbs2" then y / 128 ^ a % 128 else if n.key = "safeguard/word_rows/limbs3" then (S.vocabulary - 1 - y) / 128 ^ a % 128
  else if n.key = "safeguard/unread" then if (a, b) ∈ spots then 1 else 0 else if n.key = "ends/range" then P.worth (min a 255) else if n.key = "steps/open" then if a / 2 % P.patterns ∈ P.shown then 1 else 0
  else if b = Word.digitOf P.file (8 * n.layer) 8 a then 1 else 0
variable {spots : List (ℕ × ℕ)}
theorem world_weights : (world S len pitch spots P g).weights = g := by funext _ _ _; simp [World.weights, world]
theorem world_small (small : ∀ i key l, 2 * |g i key l| < prime) (n l) : 2 * |world S len pitch spots P g n l| < prime := by
  have m (x : ℤ) : 2 * |x % 128| < prime := by simp only [Spec.prime_val, Int.abs_eq_natAbs]; omega
  have b (c : Prop) [Decidable c] : 2 * |(if c then 1 else 0 : ℤ)| < prime := by split <;> simp [Spec.prime_val]
  have i {c : Prop} [Decidable c] {x y : ℤ} (a : 2 * |x| < prime) (b : 2 * |y| < prime) : 2 * |if c then x else y| < prime := by split <;> assumption
  exact i (small ..) (i (m _) (i (m _) (i (m _) (i (m _) (i (b _) (i (by simp only [Filed.worth, Spec.prime_val, Int.abs_eq_natAbs]; split_ifs <;> omega) (i (b _) (b _))))))))
theorem world_limbs : Limbs S (world S len pitch spots P g) "safeguard/word_rows/limbs0" "safeguard/word_rows/limbs1" fun k => stored S len pitch g (2 * S.many + k) := fun i a k => by simp [world]
/-- **Without further settings.** -/
theorem raw_iff (ok : S.ok) (q : S.question ≠ 0) (pos : 0 < len) (some : 0 < steps) (small : ∀ i key l, 2 * |g i key l| < prime) : (S.rawRules len pitch steps).Passes [] g ↔ Raw S len pitch steps g :=
  ⟨by rintro ⟨W, -, rfl, H⟩; exact (raw_of ok pos H).1, fun R => ⟨world S len pitch [] ⟨.empty, 0, 0, [], [], false, 0, 0⟩ g, ⟨world_small small, nofun⟩, world_weights,
    raw_hold ok q pos some (by rwa [world_weights]) (by rw [world_weights]; exact world_limbs)⟩⟩
/-- **With further settings.** -/
theorem further_iff (ok : S.ok) (q : S.question ≠ 0) (pos : 0 < len) (some : 0 < steps) (k : F.ok S C) (h : P.shown ≠ [] → P.ok S) (small : ∀ i key l, 2 * |g i key l| < prime) :
    (Rules.all [S.rawRules len pitch steps, F.rules S C, if P.shown = [] then {} else P.rules S]).Passes (C.mask (F.spots S C) ++ P.counts ++ if P.shown = [] then [] else P.data) g ↔
    Raw S len pitch steps g ∧ S.Shaped g ∧ (F.Hold S g ∧ Facts.Ahead S g ∧ P.Hold S g) ∧ (∀ k < S.question, stored S len pitch g (2 * S.many + k) = S.figure g (2 * S.many + k)) ∧ Zeros S F C g ∧ (P.shown ≠ [] → Steps S P g) := by
  constructor
  · rintro ⟨W, D, rfl, H⟩
    have R := raw_of ok pos (H.of_all (.head _)); have G : (F.rules S C).Hold W := H.of_all (.tail _ (.head _)); have sh := (hold_append G).1; have z := sizes ok q
    have D1 : Based (C.mask (F.spots S C)) W := D.mono fun _ m => List.mem_append_left _ (List.mem_append_left _ m)
    have K (ne : P.shown ≠ []) : Based (P.counts ++ P.data) W ∧ (P.rules S).Hold W := ⟨D.mono fun _ m => by rw [if_neg ne, List.append_assoc]; exact List.mem_append_right _ m, by have := H.of_all (.tail _ (.tail _ (.head _))); rwa [if_neg ne] at this⟩
    have f := Facts.holds ok q k D1 G
    refine ⟨R.1, shaped S ok sh, ⟨f.1, f.2, fun p m => have ne := List.ne_nil_of_mem m; Filed.holds ok (h ne) (K ne).1 (K ne).2 p m⟩, fun j hj => ?_, zeros_of k D1 G, fun ne => steps_of (h ne) (K ne).1 (K ne).2⟩
    have v : (askedWords S).val W (at' S j) = S.figure W.weights (2 * S.many + j) := by rw [askedWords_val (by simp; omega)]; simp
    have := (vocabulary_of (hold_append sh).1 (at_ok hj) z.1.2 (by erw [v]; exact (shaped S ok sh).figure _)).1
    erw [v] at this; rw [R.2 j hj, this]; simp
  rintro ⟨R, sh, ⟨H, A, -⟩, same, Z, T⟩
  let W := world S len pitch (F.spots S C) P g; have w : W.weights = g := world_weights
  have D1 : Based (C.mask (F.spots S C)) W := ⟨world_small small, List.forall_mem_singleton.2 fun _ _ => by simp [W, world]⟩
  have D2 : Based (P.counts ++ P.data) W := ⟨world_small small, by
    simp only [Filed.counts, List.forall_mem_append, List.forall_mem_cons]
    exact ⟨⟨by rintro _ (_ | ⟨a, _ | _⟩); simp [W, world, a], fun _ _ => by simp [W, world], nofun⟩, List.forall_mem_map.2 fun _ _ _ _ => by simp [W, world]⟩⟩
  have s : S.shapeRules.Hold W := shape_hold ok q (by rwa [w]) world_limbs (by rwa [w])
  refine ⟨W, ⟨D1.1, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨D1.2, fun x m => D2.2 x (List.mem_append_left _ m)⟩, by split; exacts [nofun, fun x m => D2.2 x (List.mem_append_right _ m)]⟩⟩, w, .all ?_⟩
  simp only [List.forall_mem_cons]
  refine ⟨raw_hold ok q pos some (by rwa [w]) (by rw [w]; exact world_limbs), facts_hold ok q k D1 s (by rwa [w]) (by rwa [w]) (by rwa [w]) (by rw [w]; intro i a k; simp [W, world]), ?_, nofun⟩
  split; exacts [fun _ _ => ⟨nofun, nofun, nofun⟩, steps_hold ok q (h ‹_›) ‹_› D2 s (by rw [w]; exact T ‹_›)]
end Allow.GuardRules
