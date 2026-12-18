-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadScore.lean: the score and single detectors on a run are those on the meaning of the program. Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part. -/
import KL.EvalConstraints
import KL.SeatKit
import KL.SaysSpelled
import KL.SaysClaim
namespace KL.Eval
open Finset StatementLanguage
/-- The score's number counts sum levels first, then outlier levels, then the end bit. -/
def Request.ofWire (r : Ends.Request) : Request :=
  ⟨r.text.take r.promptLength, r.text.drop r.promptLength, r.seed, r.temperature, [0, 4, 8, 16, 32, 64][r.scoreClass % 7]?, [0, 1][r.scoreClass / 7 % 3]?, r.scoreClass / 21 % 2 = 1⟩
@[simp] theorem ofWire_text (r) : (Request.ofWire r).text = r.text := List.take_append_drop ..
theorem seed_lt {p o : List ℕ} (h : ∀ x ∈ p.tail, x < 2 ^ 32) : (Ends.request p o).seed < 2 ^ 256 := by
  have (l : List ℕ) (k : ∀ x ∈ l, x < 2 ^ 32) : l.foldr (fun word rest => word + 2 ^ 32 * rest) 0 < (2 ^ 32) ^ l.length := by
    induction l with | nil => simp | cons a l ih => have := ih fun _ => (k _ <| .tail _ ·); have := k a (.head _); rw [List.foldr, List.length_cons, pow_succ (2 ^ 32)]; omega
  exact (this _ fun x m => h x (List.mem_of_mem_take m)).trans_le ((Nat.pow_le_pow_right (by omega) (List.length_take_le 8 _)).trans_eq (by norm_num))
theorem size_eq (n : ℕ) : n.size = FlashProve.bitLength n := by
  unfold FlashProve.bitLength; split_ifs with h; · simp [h]
  exact le_antisymm (Nat.size_le.2 Nat.lt_log2_self) (Nat.lt_size.2 (Nat.log2_self_le h))
theorem bits_eq (n m f) : logarithmBits n m f = FlashProve.logarithmBits n m f := by
  induction n generalizing m f with | zero => rfl | succ n ih => simp only [logarithmBits, FlashProve.logarithmBits, ih]
theorem gumbel_eq : gumbel = FlashProve.gumbel := by
  funext x; simp only [gumbel, FlashProve.gumbel, roundTo24Bits, FlashProve.roundTo24Bits, logarithmBelow, FlashProve.logarithmBelow, size_eq, bits_eq]
theorem number_eq (k t v) : noiseNumber k t v = FlashProve.noiseNumber (FlashProve.keyAt 256 (k % 2 ^ 256)) t v := by
  have p : (2 : ℕ) ^ 266 = 2 ^ 256 * 1024 := by decide +kernel
  have h := Nat.mod_lt k (show 0 < 2 ^ 256 by positivity)
  rw [FlashProve.noiseNumber,
    show FlashProve.keyIn (FlashProve.keyAt 256 (k % 2 ^ 256)) = k % 2 ^ 256 by unfold FlashProve.keyIn FlashProve.keyAt; rw [p]; omega, noiseNumber]
  have d (l : List UInt8) : Nat.ofDigits 256 (l.map UInt8.toNat) = l.foldr (fun b s => b.toNat + 256 * s) 0 := by induction l <;> simp [Nat.ofDigits_cons, *]
  have b : (List.range 32).map (fun i => (k >>> (8 * i)).toUInt8) = (List.range 32).map fun i => ((k % 2 ^ 256) >>> (8 * i)).toUInt8 := List.map_congr_left fun i o => UInt8.toNat_inj.1 <| by
    have := List.mem_range.1 o; simp only [Nat.toUInt8, UInt8.toNat_ofNat']; refine Nat.eq_of_testBit_eq fun j => ?_
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; by_cases h : j < 8 <;> simp [h]; omega
  simp only [d, b, Blake2b.Same.blake2b_eq]; rfl
theorem noise_eq : noiseAt = Ends.noiseAt := by
  funext s T t v; simp only [noiseAt, noiseOfNumber, Ends.noiseAt, FlashProve.plainNoise, number_eq, size_eq, gumbel_eq, Nat.div_div_eq_div_mul]; rfl
theorem first_wire (f n) : firstMaximum f (n - 1) = FlashProve.firstMaximum n f := by
  rcases n with _ | n; rfl
  induction n with | zero => simp [firstMaximum, FlashProve.firstMaximum] | succ n ih => rw [FlashProve.firstMaximum, List.range_succ, List.foldl_append, ← FlashProve.firstMaximum, ← ih]; rfl
theorem valid_iff {r : Ends.Request} {Z : Ends.Terms} {rows} (q : Z.question ≠ 0) : r.Valid { Z with rows } ↔ 0 < r.promptLength ∧ r.promptLength < r.length ∧ r.temperature ≤ 320 ∧ (∀ x ∈ r.text, x < Z.vocabulary) ∧ (∀ s ∈ Z.start, r.token 0 = s) ∧ r.length ≤ (Says.rule Z rows).maximumLength := by
  have := Says.within (r := r) (rows := rows) (gap := 0) (gap' := 0) q fun _ _ _ => rfl
  rwa [and_iff_left (by simp [Ends.Request.ScoredBy, Ends.Request.clip]), Says.Within, and_iff_left (by simp [Says.rule]; intros; positivity)] at this
variable {R : Run} {m : Says.Meant} {rows unit : ℕ} (S : Same R m rows unit)
include S
theorem scored_iff {r : Ends.Request} {D : Scored} {Z n} (v : Z.vocabulary = R.vocab) (room : (Says.rule Z n).maximumLength ≤ rows) (h : D.clip = 2816 ∧ D.padding = 128 ∧ D.outlier_interval = 1024 ∧ D.end_bound = 512) :
    Says.Scored (Says.rule Z n) m r ↔ (0 < r.promptLength ∧ r.promptLength < r.length ∧ r.temperature ≤ 320 ∧ (∀ x ∈ r.text, x < Z.vocabulary) ∧ (∀ s ∈ Z.start, r.token 0 = s) ∧ r.length ≤ (Says.rule Z n).maximumLength) ∧ D.IsMet R (.ofWire r) := by
  unfold Says.Scored; generalize e : (fun t => _ : ℕ → ℤ) = g
  refine and_congr_right fun ⟨a, b, _, k, _, le⟩ => ?_
  replace le := le.trans room; replace k : ∀ x ∈ r.text, x < R.vocab := v ▸ k; unfold Ends.Request.length at b le
  have G (j) (hj : j < r.text.length - r.promptLength) : g (r.promptLength - 1 + j) = R.gap (.ofWire r) j := by
    have x : r.promptLength - 1 + j + 1 = r.promptLength + j := by omega
    have y : (r.text.take (r.promptLength + j)).length = r.promptLength + j := List.length_take_of_le (by omega)
    have z : r.token (r.promptLength + j) < R.vocab := k _ (by rw [Ends.Request.token, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    have l u hu := S.logit (r.text.take (r.promptLength + j)) (by omega) (by omega) u hu; rw [y, show r.promptLength + j - 1 = r.promptLength - 1 + j by omega] at l
    subst e; simp only [Run.gap, first_wire, Request.ofWire, ← List.take_add, y, x, Says.logitAt, l _ z, noise_eq, show r.promptLength + j - 1 = r.promptLength - 1 + j by omega, show (r.text.drop r.promptLength).getD j 0 = r.token (r.promptLength + j) by simp [Ends.Request.token]]
    refine (congrArg (FlashProve.largest · _) v).trans (Says.largest_congr (by omega) fun u hu => ?_)
    simp only [l u hu, Int.floor_intCast, vec_get]; unfold Says.noise Ends.noiseAt; simp only [Says.rule]; ring
  have J : r.judged = (range (r.text.length - r.promptLength)).map (addLeftEmbedding (r.promptLength - 1)) := by
    rw [range_eq_Ico, map_add_left_Ico]; unfold Ends.Request.judged Ends.Request.length; congr 1 <;> omega
  rw [J, sum_map, filter_map, card_map, show r.length - 2 = r.promptLength - 1 + (r.text.length - r.promptLength - 1) by unfold Ends.Request.length; omega, G _ (by omega),
    sum_congr rfl fun j o => by rw [addLeftEmbedding_apply, G j (mem_range.1 o)], filter_congr fun j o => by rw [Function.comp, addLeftEmbedding_apply, G j (mem_range.1 o)]]
  simp [Scored.IsMet, h, Says.rule, Ends.Request.replyLength, Ends.Request.length, Request.ofWire]
theorem answer_eq (bar : (0 < m.vocabulary → m.answerable 0) ∧ ∀ l : List ℕ, l.length ≤ rows → ∀ y < m.vocabulary, ¬m.answerable y → ∀ v, m.answerable v → m.logit l (l.length - 1) y + 2 ^ 15 ≤ m.logit l (l.length - 1) v)
    {l : List ℕ} (a : 0 < l.length) (b : l.length ≤ rows) : m.greedy l (l.length - 1) = R.greedy l := by
  rcases Nat.eq_zero_or_pos R.vocab with z | z; · simp [Meaning.greedy, Run.greedy, firstMaximum, ← S.sizes.1, z]
  have o := bar.1 (S.sizes.1 ▸ z); have g := Says.greedy_spec (R.logits l) m.answerable o _ z; have f := Ends.first_spec R.vocab (R.logits l)
  have e : m.greedy l (l.length - 1) = let c := (List.range R.vocab).filter m.answerable; c.foldl (fun b t => if R.logits l t ≤ R.logits l b then b else t) (c.headD 0) := by
    rw [Meaning.greedy, ← S.sizes.1]; dsimp only
    have (c : List ℕ) (k : ∀ x ∈ c, x < R.vocab) (y) (u : y < R.vocab) : c.foldl (fun b t => if ScoreArithmetic.atMost (m.logit l (l.length - 1) t) (m.logit l (l.length - 1) b) then b else t) y = c.foldl (fun b t => if R.logits l t ≤ R.logits l b then b else t) y := by
      induction c generalizing y with | nil => rfl | cons t c ih => ?_
      have := k t (.head _); simp only [List.foldl, S.logit l a b _ u, S.logit l a b _ this, ScoreArithmetic.atMost, Int.cast_le, decide_eq_true_eq] at ih ⊢
      exact ih (fun _ => (k _ <| .tail _ ·)) _ (by split <;> assumption)
    exact this _ (fun _ x => List.mem_range.1 (List.mem_filter.1 x).1) _ (by cases c : (List.range R.vocab).filter m.answerable; exacts [z, List.mem_range.1 (List.mem_filter.1 (c ▸ List.mem_cons_self :)).1])
  dsimp only at g e; rw [← e] at g; rw [Run.greedy, first_wire]; unfold FlashProve.largest at f
  generalize m.greedy .. = x, FlashProve.firstMaximum .. = y at *
  have u := f.2 x g.1; by_cases p : m.answerable y; · have := g.2 y (f.1 z) p; split_ifs at * <;> omega
  have := bar.2 l b y (S.sizes.1 ▸ f.1 z) p 0 o; rw [S.logit l a b _ (f.1 z), S.logit l a b _ z] at this; norm_cast at this; have := f.2 0 z; split_ifs at * <;> omega
omit S
theorem fires_eq {P : Probe} {x : LinearProbe} {N} {text q : List ℕ} (some : 0 < text.length) (room : (text ++ q).length ≤ m.context) (lev : ∀ l : List ℕ, 0 < l.length → l.length ≤ (text ++ q).length → x.value N m l (l.length - 1) = P.reading R l)
    (a : x.pooling = match P.pool with | .last_token => .lastToken | .any_token => .anyPosition | .mean => .mean | .after_question => .afterQuestion) (b : x.window = P.window)
    (c : x.comparison = match P.compare with | .sum_at_least => .sumAtLeast | .mean_at_least => .meanAtLeast | .mean_at_most => .meanAtMost) (d : x.threshold = none ∧ N.threshold = P.threshold) (e : x.count.getD N.count = P.min_hits) :
    x.fires N m text q = P.fires R text q := by
  have sum (k) (f : ℕ → ℚ) : sumOfScores ((List.range k).map f) = ∑ i ∈ range k, f i := rfl
  have at' (i) (k : i < (text ++ q).length) (n) (le : n ≤ i + 1) : ∑ o ∈ range n, x.value N m (((text ++ q).take (i + 1)).take (i - o + 1)) (i - o) = ∑ o ∈ range n, P.reading R ((text ++ q).take (i - o + 1)) := sum_congr rfl fun o _ => by
    have y : ((text ++ q).take (i - o + 1)).length = i - o + 1 := List.length_take_of_le (by omega)
    rw [List.take_take, min_eq_left (by omega), ← lev _ (by omega) (by omega), y]; rfl
  have len := List.length_append (as := text) (bs := q)
  unfold LinearProbe.fires Probe.fires LinearProbe.holdsAt; simp only [e, a, b, c, d, sum, lazy_get, ← len]
  cases P.pool <;> refine congrArg (fun n : ℕ => decide (P.min_hits ≤ n)) (List.countP_congr fun i k => ?_) <;> simp only [List.mem_singleton, List.mem_range, reduceCtorEq, if_false, if_true] at k ⊢ <;>
    rw [at' i (by omega) _ (by omega), decide_eq_true (show i < m.context by omega)] <;> cases P.compare <;> simp [ScoreArithmetic.atMost, ScoreArithmetic.times, k, Nat.sub_add_cancel some]
theorem finds_eq (g : Spec.Tensors) (p) {A : Mat ℤ} (l : List ℕ) (h : ∀ u ∈ l, ∀ k < 64, A u k = g 0 "safeguard/steps" [u, p, k]) (E) : (Language.tokenTable p 64).accepts ((Says.guardNumbers E g).tables p) l = automatonMatches 64 A 0 l := by
  generalize e : (Says.guardNumbers E g).tables p = f
  suffices k : ∀ s < 64, ((List.range l.length).any fun j => let x := f ((l.take j).foldl (f · · % 64) s) (l.getD j 0); 64 ≤ x % (2 * 64) ∨ j + 1 = l.length ∧ 2 * 64 ≤ x) = automatonMatches 64 A s l from k 0 (by omega)
  induction l with | nil => exact fun _ _ => rfl | cons u l ih => ?_
  intro s hs; have y : f s u = (A u s % 128).toNat + if A u s < 0 then 128 else 0 := by rw [h u (.head _) s hs, ← e]; rfl
  rw [automatonMatches, ← ih (fun _ => (h _ <| .tail _ ·)) _ (by omega), List.length_cons, List.range_succ_eq_map, List.any_cons, List.any_map, show (A u s % (64 : ℕ)).toNat = f s u % 64 by rw [y]; split <;> omega]
  refine Bool.eq_iff_iff.2 ?_; simp only [Bool.or_eq_true, decide_eq_true_eq, ← or_assoc, ← List.length_eq_zero_iff]
  exact or_congr (by simp only [List.take_zero, List.foldl_nil, List.getD_cons_zero, y]; split <;> omega) (by simp [Function.comp_def])
theorem regex_eq {N : SafeguardNumbers (ℕ → ℤ) ℚ} {a : Array _} (h : N.bytes = (a.getD · none)) {s e} (p : Regex.parse s = some e) (skip f l) : (Language.regex e skip).accepts f (N.symbols l) = regexMatches s skip a l := by
  simp only [Language.accepts, regexMatches, occurs_eq, p, Option.any_some, SafeguardNumbers.symbols, h]; congr 1
  cases skip <;> simp only [List.filter_flatMap, if_true, if_false, Bool.false_eq_true] <;> congr <;> funext t <;> cases a.getD t none <;> simp
  exact fun b _ => b.toNat_lt.ne
theorem bytes_eq : tokenBytes = Says.bytesOf := by
  have : fromBase64 = Says.unbase := by funext s; unfold fromBase64 Says.unbase; rw [show String.toList (_ ++ _) = Says.letters by decide +kernel]
  funext f n; unfold tokenBytes; rw [this]; rfl
end KL.Eval
