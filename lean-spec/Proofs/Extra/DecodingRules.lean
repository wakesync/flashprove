-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FewSeeds
import KL.ReadScore
import Proofs.Goals.ExtraDecodingRules

/-! Gaps, scores and tables of noise. -/

set_option exponentiation.threshold 400
namespace Proofs.Decoding
open Statements KL KL.Eval Finset
open scoped ENNReal Classical

theorem first_spec (f : ℕ → ℤ) (n) : firstMaximum f n ≤ n ∧ ∀ v ≤ n, f v + (if v < firstMaximum f n then 1 else 0) ≤ f (firstMaximum f n) := by
  induction n with
  | zero => simp [firstMaximum]
  | succ n ih =>
    obtain ⟨a, b⟩ := ih
    rw [firstMaximum]; split
    · refine ⟨le_rfl, fun v h => ?_⟩
      rcases h.eq_or_lt with rfl | h; · simp
      have := b v (by omega); rw [if_pos h]; split at this <;> omega
    · refine ⟨by omega, fun v h => ?_⟩
      rcases h.eq_or_lt with rfl | h
      · rw [if_neg (by omega)]; omega
      · exact b v (by omega)

/-- The largest lead over a token is at least 0, and is 0 just at the first maximum. -/
theorem lead_spec (f : ℕ → ℤ) {n a} (h : a ≤ n) : let lead u := f u - f a + if u < a then 1 else 0
    0 ≤ lead (firstMaximum lead n) ∧ (lead (firstMaximum lead n) ≤ 0 ↔ a = firstMaximum f n) := by
  intro lead
  obtain ⟨x, y⟩ := first_spec lead n
  obtain ⟨z, w⟩ := first_spec f n
  have own := y a h; have top := y _ z; have here := w a h; have back := w _ x
  simp only [lead, lt_irrefl, if_false] at *
  generalize firstMaximum f n = p at *
  generalize firstMaximum (fun u => f u - f a + if u < a then 1 else 0) n = q at *
  refine ⟨by split at own <;> omega, fun k => ?_, ?_⟩
  · split_ifs at * <;> omega
  · rintro rfl; split_ifs at * <;> omega

theorem gap_spec (R : Run) (r : Eval.Request) (j) (h : r.reply.getD j 0 ≤ R.vocab - 1) : 0 ≤ R.gap r j ∧
    (R.gap r j ≤ 0 ↔ r.reply.getD j 0 = sampledToken R r.seed r.temperature (r.prompt ++ r.reply.take j)) := lead_spec _ h

theorem token_le {R : Run} {r : Eval.Request} (h : ∀ x ∈ r.reply, x < R.vocab) (j) : r.reply.getD j 0 ≤ R.vocab - 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : r.reply[j]?
  exacts [Nat.zero_le _, Nat.le_sub_one_of_lt (h _ (List.mem_of_getElem? e))]

theorem _root_.Proved.exactScoreGivesModelOutput : delta% Statements.Goal.exactScoreGivesModelOutput := by
  intro D clip bound R r _ added ⟨_, full, tokens, _⟩ exact
  have g j := gap_spec R r j (token_le (fun x m => tokens x (List.mem_append_right _ m)) j)
  have e j (lt : j < r.reply.length) {x} : r.reply[j]? = Option.some x ↔ r.reply.getD j 0 = x := by simp [lt]
  constructor
  · intro ⟨sum, _⟩ j lt
    have := (single_le_sum (f := fun j => min (R.gap r j) D.clip) (fun j _ => le_min (g j).1 (by omega)) (mem_range.2 lt)).trans (sum 0 exact)
    exact (e j lt).2 ((g j).2.1 (by simp at this; omega))
  · intro all
    have z j (lt : j < r.reply.length) : R.gap r j ≤ 0 := (g j).2.2 ((e j lt).1 (all j lt))
    refine ⟨fun a _ => (sum_nonpos fun j m => min_le_of_left_le (z j (mem_range.1 m))).trans (by positivity), fun b _ => ?_, fun _ => ?_⟩
    · rw [filter_false_of_mem fun j m => by have := z j (mem_range.1 m); simp; omega]; simp
    · have := z (r.reply.length - 1) (by have := List.length_pos_iff.2 full; omega); simp; omega

theorem sum_le {D : Scored} (standard : IsStandard D) {R r} (meets : D.IsMet R r) :
    ∑ j ∈ range r.reply.length, min (R.gap r j) 2816 ≤ (numbersOfScore r.score r.reply.length).1 := by
  have all : ∑ j ∈ range r.reply.length, min (R.gap r j) 2816 ≤ (2816 * r.reply.length : ℕ) :=
    (sum_le_card_nsmul _ _ 2816 fun _ _ => min_le_right ..).trans (by simp [mul_comm])
  have := meets.1
  simp only [standard.1, vec_get] at this
  unfold numbersOfScore
  cases e : r.score.sum_level with
  | none => exact all
  | some a => have := this a e; simp only [Option.elim]; push_cast at *; omega

theorem _root_.Proved.thresholdBoundsGaps : delta% Statements.Goal.thresholdBoundsGaps := by
  intro D standard R r passes meets m
  have := sum_le standard meets
  obtain ⟨a, b⟩ : (numbersOfScore r.score r.reply.length).1 ≤ _ ∧ (_ → (numbersOfScore r.score r.reply.length).1 ≤ _) := passes
  simp only [m]; omega

theorem _root_.Proved.flatLogitsPassAll : delta% Statements.Goal.flatLogitsPassAll := by
  intro D standard R flat r cold inexact
  have g j : R.gap r j ≤ 1 := by simp only [Run.gap, vec_get, flat, noiseAt, cold, Nat.mul_zero, Nat.zero_div]; split_ifs <;> simp
  simp only [Scored.IsMet, standard.1, vec_get]
  refine ⟨fun a m => (sum_le_card_nsmul _ _ 1 fun j _ => min_le_of_left_le (g j)).trans ?_, fun b _ => ?_, fun _ => (g _).trans_lt (by decide)⟩
  · have : 1 ≤ a := Nat.pos_of_ne_zero fun z => inexact (z ▸ m)
    have := Nat.mul_le_mul_left (r.reply.length + 128) this
    simp only [card_range, nsmul_eq_mul, mul_one]; omega
  · rw [filter_false_of_mem fun j _ => by have := g j; omega]; simp

theorem least {P : Option ℕ → Prop} (h : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → ∀ y ∈ b, ∃ x ∈ a, x ≤ y := by
  by_cases k : ∃ x, P (some x)
  · exact ⟨_, Nat.find_spec k, fun b p y m => ⟨_, rfl, Nat.find_min' k (Option.mem_def.1 m ▸ p)⟩⟩
  · exact h.imp fun a p => ⟨p, fun b q y m => (k ⟨y, Option.mem_def.1 m ▸ q⟩).elim⟩

theorem _root_.Proved.strictestScoreExists : delta% Statements.Goal.strictestScoreExists := by
  intro D R r Available AtMost ⟨s, h⟩
  obtain ⟨_, ⟨x, p, rfl⟩, a⟩ := least (P := fun a => ∃ s, Available s ∧ s.sum_level = a) ⟨_, s, h, rfl⟩
  obtain ⟨_, ⟨y, q, rfl⟩, b⟩ := least (P := fun a => ∃ s, Available s ∧ s.outlier_level = a) ⟨_, s, h, rfl⟩
  refine ⟨⟨x.sum_level, y.outlier_level, decide (∃ z, Available z ∧ z.end_bit)⟩, ⟨⟨p.1.1, q.1.2⟩, p.2.1, q.2.2.1, fun e => ?_⟩,
    fun z k => ⟨a _ ⟨z, k, rfl⟩, b _ ⟨z, k, rfl⟩, fun e => decide_eq_true ⟨z, k, e⟩⟩⟩
  obtain ⟨z, k, e⟩ := of_decide_eq_true e
  exact k.2.2.2 e

theorem _root_.Proved.unboundedScoreIsValid : delta% Statements.Goal.unboundedScoreIsValid := fun _ _ _ r well free cold lists =>
  ⟨_, well, fun name D k => ⟨lists name D k, by simp [Scored.IsMet, free]⟩, rfl, fun e => ⟨free, cold e⟩⟩

theorem _root_.Proved.revealedValuesAreFew : delta% Statements.Goal.revealedValuesAreFew := by
  intro spec D names r
  let F := ((univ : Finset Bool) ×ˢ D.sum_levels.toFinset ×ˢ D.outlier_levels.toFinset ×ˢ (univ : Finset (Fin names.length → Bool))).image
    fun z => ((⟨z.2.1, z.2.2.1, z.1⟩ : Score), names.zip (List.ofFn z.2.2.2))
  refine (Set.encard_le_encard (t := F) ?_).trans ?_
  · rintro ⟨s, bits⟩ ⟨rfl, M, B, ⟨name, k⟩, -, scores, -⟩
    obtain ⟨⟨a, b, -⟩, -⟩ := scores name D k
    refine mem_coe.2 (mem_image.2 ⟨(s.end_bit, s.sum_level, s.outlier_level, fun i => (bits[i.1]'(by simpa using i.2)).2), by simpa using ⟨a, b⟩, congrArg _ ?_⟩)
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  · rw [Set.encard_coe_eq_coe_finsetCard]
    have : F.card ≤ 2 * D.sum_levels.length * D.outlier_levels.length * 2 ^ names.length := card_image_le.trans (by
      simp only [card_product, card_univ, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, mul_assoc]
      gcongr <;> exact List.toFinset_card_le _)
    exact_mod_cast this

theorem close_eq (R : Run) (N) (text : List ℕ) (m g) : closeReplies R N text m (2 ^ (g + 1)) = Ends.replies R.vocab (R.logits ·) N text m g := by
  ext y
  simp only [closeReplies, Ends.replies, Ends.within, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have noise w : noiseOfNumber w = FlashProve.noiseOfNumber 10 w := by
    simp only [noiseOfNumber, FlashProve.noiseOfNumber, size_eq, gumbel_eq, Nat.div_div_eq_div_mul]; rfl
  refine iff_of_eq (congrArg₂ _ (sum_congr rfl fun j _ => congrArg₂ _ ?_ rfl) (by push_cast; rfl))
  simp only [Run.gap, Ends.gapFrom, vec_get, first_wire, noiseAt, Nat.mul_zero, Nat.zero_div, noise, Nat.mul_div_cancel _ (by norm_num : 0 < 256)]
  have L (row : ℕ → ℤ) (N : ℕ → ℕ) (a : ℕ) : (let lead (u : ℕ) : ℤ := row u + N u + (0 : ℕ) - (row a + N a + (0 : ℕ)) + if u < a then 1 else 0; lead (FlashProve.firstMaximum R.vocab lead)) =
      FlashProve.largest R.vocab fun v => row v - row a + ((N v : ℤ) - N a + if v < a then 1 else 0) :=
    congrArg (FlashProve.largest R.vocab) (a₁ := fun u : ℕ => row u + N u + (0 : ℕ) - (row a + N a + (0 : ℕ)) + if u < a then 1 else 0) (funext fun u => by push_cast; ring)
  exact L _ (fun u => FlashProve.noiseOfNumber 10 (N _ u)) _

theorem share_eq {n} {Λ : Set Run} (vocab : ∀ R ∈ Λ, R.vocab = n) (L s N) : permissiveShare Λ L s N = Ends.manyShare n L (fun R : Λ => (R.1.logits ·)) N s := by
  unfold permissiveShare Ends.manyShare Ends.share
  generalize (2 : ℕ) ^ 256 = M
  rw [iSup_subtype']
  refine iSup_congr fun ⟨R, m⟩ => iSup_congr fun text => ?_
  obtain rfl := vocab R m
  by_cases h : text ≠ [] ∧ ∀ a ∈ text, a < R.vocab
  · rw [iSup_pos h]
    refine congrArg (fun S : Set (Fin M) => (S.ncard : ENNReal) / 2 ^ 256) (Set.ext fun seed => ?_)
    simp only [Set.mem_ofPred_eq, ← close_eq, h, Ends.levels, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, true_and, ne_eq, not_false_eq_true, and_or_left, exists_or, pow_add _ _ s, mul_comm _ (2 ^ s)]
    simp only [and_iff_right h.2]; rfl
  · rw [iSup_neg h]; simp only [h, false_and]; simp

theorem _root_.Proved.permissiveSeedsAreRare : delta% Statements.Goal.permissiveSeedsAreRare := by
  intro n tokens L short s small Λ few vocab numbers rare below
  have e : numbers = fun N : Ends.NoiseTables L n => N.read := by
    funext N seed t u
    by_cases h : seed < 2 ^ 256 <;> simp only [numbers, Ends.NoiseTables.read, TableOfNoise.numbers, h, dite_true, dite_false, true_and, false_and, Pi.zero_apply]
  simp only [share_eq (Λ := Λ) vocab, e]
  have most := Ends.mostTables (P := L) (k := s) (c := rare) (fun R : (Λ : Set Run) => (R.1.logits ·)) tokens (by omega) (by
    have two {x y : ℕ} (h : x ≤ y) : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right two_pos h
    have c : Fintype.card (Λ : Set Run) ≤ 2 ^ Λ.card.size := by simpa using (Nat.lt_size_self _).le
    have d := (Nat.pow_le_pow_left (show n + 1 ≤ 2 ^ 19 by omega) L).trans_eq (pow_mul ..).symm
    have e := two (show 128 ≤ 256 - s by omega)
    have f : Λ.card.size + (19 * L + 24) + rare ≤ 2 * 2 ^ (256 - s) := by omega
    clear few; generalize 2 ^ (256 - s) = M at f ⊢
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul c (Nat.mul_le_mul d (show _ ≤ 2 ^ 24 by omega)))).trans ?_
    rw [← pow_add, ← pow_add, ← pow_add, show 4 = 2 ^ 2 from rfl, ← pow_mul]; exact two f)
  rw [le_div_iff₀' (by positivity), ← Nat.card_eq_fintype_card] at most
  simp only [not_le] at most
  exact_mod_cast most

end Proofs.Decoding
