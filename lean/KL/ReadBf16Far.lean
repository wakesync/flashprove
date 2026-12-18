-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadBf16Far.lean: attention with rounded scores, and the tables that the words define. -/
import KL.ReadBf16Kit
set_option exponentiation.threshold 900
namespace KL.Eval.Bf16
open Finset
open StatementLanguage hiding Model Layer Block Decimal Position
open KL.Bf16 (Layer line)
open Says Says.Floats
theorem shifted {α} [AddCommMonoid α] {a t : ℕ} (le : a ≤ t) (f : ℕ → α) : ∑ j ∈ Icc a t, f j = ∑ j ∈ range (t - a + 1), f (a + j) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.sub_add_comm le]
theorem best {a t : ℕ} (le : a ≤ t) (s : ℕ → ℤ) : (Icc a t).fold max (s t) s = (range (t - a + 1)).sup' nonempty_range_add_one fun j => s (a + j) := by
  have up (j) (p : a ≤ j) (q : j ≤ t) : s j ≤ (range (t - a + 1)).sup' nonempty_range_add_one fun j => s (a + j) := (le_sup'_iff _).2 ⟨j - a, mem_range.2 (by omega), by rw [Nat.add_sub_cancel' p]⟩
  exact le_antisymm ((fold_max_le _).2 ⟨up t le le_rfl, fun j m => up j (mem_Icc.1 m).1 (mem_Icc.1 m).2⟩) (sup'_le _ _ fun j m => (le_fold_max _).2 (.inr ⟨_, mem_Icc.2 (by have := mem_range.1 m; omega), le_rfl⟩))
theorem rounded_eq {a t} (le : a ≤ t) {q : Vec ℚ} {k : ℕ → Vec ℚ} {s : ℕ → ℤ} (h : ∀ j ≤ t - a, s (a + j) = ∑ c ∈ range 128, Far.near (q c * k j c / 8 * 2 ^ 15)) (v : ℕ → ℚ) : let x := softmaxRounded (t - a) q k; let p j := Far.decay (Far.cellOf (Far.least (Icc a t) t s) (s j))
    x.2 * dotQ (t - a + 1) x.1 (fun j => v (a + j)) = ⌊2 ^ 24 / ∑ j ∈ Icc a t, p j⌋ / 2 ^ 24 * ∑ j ∈ Icc a t, p j * v j := by
  have e (j) (m : j ∈ range (t - a + 1)) : ∑ c ∈ range 128, roundHalfAway (2 ^ 12 * (q c * k j c)) = s (a + j) := by
    rw [h j (Nat.le_of_lt_succ (mem_range.1 m))]; exact sum_congr rfl fun c _ => congrArg Far.near (by ring)
  simp only [softmaxRounded, vec_get, total, dotQ, Far.least, Far.mass, exp2NegBin_eq, shifted le, best le]
  rw [sup'_congr _ rfl e]; simp +contextual only [e]; rfl
variable {width rows : ℕ} {w : Layer} {apart : Bool} {A : StatementLanguage.Attention} {T : RotaryTable × RotaryTable} {X : Vec Input} {Y : ℕ → Floats.Input} {t : ℕ}
/-- What the function multiplies queries by. -/
def heat (A : StatementLanguage.Attention) (t : ℕ) : ℚ := A.queryFactor.elim 1 fun f => KL.Bf16.heatOf f (min ((t + f.offset) / f.step) 16) / 2 ^ 16
theorem far_eq (h : ∀ r ≤ t, Alike (X r) (Y r)) (size : A.size = 128 ∧ A.mask.first = .bySpan)
    (tables : (A.mask.span = .all ∧ ∀ p < 64, T.1 t p = (66856 / 2 ^ 16 * heat A t, 0) ∧ ∀ j ≤ t, T.2 j p = (1, 0)) ∨ ∃ n, (A.mask.span = .chunk n ∧ A.queryFactor = none) ∧ ∀ j ≤ t, ∀ p < 64,
      T.1 j p = (w "turn_q" [j % n, p, 0, 0] + w "turn_q" [j % n, p, 0, 1], w "turn_q" [j % n, p, 1, 0] + w "turn_q" [j % n, p, 1, 1]) ∧
      T.2 j p = (w "turn_k" [j % n, p, 0, 0] + w "turn_k" [j % n, p, 0, 1], w "turn_k" [j % n, p, 1, 0] + w "turn_k" [j % n, p, 1, 1])) (d) :
    (Attention.read width rows apart A w).apply T .rounded_scores width X t d = Remote.attention width w A Y t d := by
  generalize e : (Attention.read width rows apart A w).mask.elim 0 (fun n => t - t % n) = a
  have k : a ≤ t ∧ (range (t + 1)).filter (A.mask.sees t ·) = Icc a t := by
    subst e; obtain ⟨z, -⟩ | ⟨n, ⟨z, -⟩, -⟩ := tables <;> simp only [Attention.read, z, chunkOf, Option.elim, Mask.sees, size.2, Span.sees] <;> exact ⟨by omega, by ext j; simp <;> omega⟩
  simp only [Attention.apply, rows_get, vec_get, e, total, Remote.attention, size.1, k.2, if_true]
  refine sum_congr rfl fun i m => ?_; rw [group_eq m]
  refine sum_congr rfl fun c u => ?_
  rcases hg : A.grouping.group A.heads A.keyHeads i with _ | g
  · simp [Attention.read, cubeOf, matOf, vecOf, hg, show KL.Bf16.nearest 0 = 0 by decide +kernel]
  refine rounded_mul ?_ (if_pos (by simp [hg]))
  refine (rounded_eq k.1 (fun j o => sum_congr rfl fun c u => ?_) fun j => roundBf16 (linear 128 width ((Attention.read width rows apart A w).v g) (X j).normed c)).trans
    (congrArg _ (sum_congr rfl fun j o => by rw [linear, vec_get, dotQ, (h j (mem_Icc.1 o).2).normed]; rfl))
  have o : a + j ≤ t := by omega
  have c' : c / 2 < 64 := by have := mem_range.1 u; omega
  simp only [Option.elim_some, Option.getD_some]; rw [← (h t le_rfl).normed, ← (h _ o).normed]
  obtain ⟨z, f⟩ | ⟨n, ⟨z, y⟩, f⟩ := tables
  · simp only [rotate, vec_get, f _ c', (f _ c').2 _ o, z, mul_zero, sub_zero, zero_add, ite_self, mul_one, one_mul, roundBf16_eq]
    congr 4; exact congrArg _ ((show ∀ a b c : ℚ, a * (b * c) = c * (b * a) from fun _ _ _ => by ring) _ _ _)
  · rw [turn_eq (fun p m => (f t le_rfl p m).1) _ u, turn_eq (fun p m => (f _ o p m).2) _ u]; simp only [z, y, Option.elim_none, one_mul]; rfl

/-! ## Tables -/
/-- The words that the language has. -/
def worded (x : Words) : Bool := x.free && x.span = .all || x.scale = .inverseRoot 128 && match x.position with
  | .none => x.factor.all (· matches ⟨.value _, _, _, false, false, false⟩) | .rotary _ 0 128 128 .neighbours s => (s matches .none | .llama3 ..) && x.factor = none | _ => false
open Real in
theorem turns_eq {x : Words} {c rows' t j} (ok : worded x) (h : ¬x.free → Fix.Turns x.position x.scale x.factor w rows') (lt : t < c ∧ j < rows' ∧ t < rows) (at' : j = (chunkOf x.span).elim t (t % ·)) (late : apart → ∀ f ∈ x.factor, t + f.offset < f.step) (e : j = t ∨ x.factor = none)
    {p} (m : p < 64) : let T := (Position.read rows apart x w).rotaryTables c
    T.1 t p = (w "turn_q" [j, p, 0, 0] + w "turn_q" [j, p, 0, 1], w "turn_q" [j, p, 1, 0] + w "turn_q" [j, p, 1, 1]) ∧ T.2 t p = (w "turn_k" [j, p, 0, 0] + w "turn_k" [j, p, 0, 1], w "turn_k" [j, p, 1, 0] + w "turn_k" [j, p, 1, 1]) := by
  obtain ⟨P, s, f, y⟩ := x
  have k (a : ℝ) : 8 / log 2 * (1 / √((128 : ℕ) : ℝ)) * ((1 : ℚ) : ℝ) ^ 2 * a = 8 / log 2 / √128 * a := by push_cast; ring
  simp only [worded, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.decide_or, Bool.decide_and, Bool.decide_eq_true] at ok
  obtain ⟨a, rfl⟩ | ⟨rfl, b⟩ := ok
  · subst at'; cases P <;> first | (cases a; done) | simp [Position.read, Position.rotaryTables, pieces, table, chunkOf, lt.2.2, m]
  split at b; rotate_right; · cases b
  all_goals obtain ⟨-, _, ⟨⟨⟩⟩ | ⟨_, ⟨⟩, rfl⟩, h⟩ := h (by simp [Words.free]); have u := h j lt.2.1 p m 0 two_pos; have v := h j lt.2.1 p m 1 one_lt_two
  · simp only [Fix.angle, mul_zero, cos_zero, sin_zero, if_true, one_ne_zero, if_false, mul_one, Fix.rounded_zero, Fix.rounded_one, Fix.lift, k] at u v
    simp only [Position.read, Position.rotaryTables, table, mat_get, lt.1, m, and_self, if_true, u, v, round16_eq, and_true, Prod.mk.injEq]
    rcases f with _ | ⟨_ | s, _, _, _ | _, _ | _, _ | _⟩ <;> first | (cases b; done) | skip
    · simp [Fix.later]
    obtain rfl : j = t := e.resolve_right nofun
    simp only [Option.map_some, Fix.later]; cases apart; · rfl
    rw [Nat.div_eq_of_lt (late rfl _ rfl)]; simp [Fix.rounded_one]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at b; obtain ⟨b, rfl⟩ := b
    have q : ¬128 ≤ 2 * p := by omega
    rename_i s _; cases s <;> first | (cases b; done) | skip
    all_goals simp only [Fix.angle, q, if_true, one_ne_zero, if_false, mul_one, Fix.lift, Fix.later, ite_self] at u v
    all_goals simp only [Position.read, Position.rotaryTables, table, mat_get, lt.1, m, and_self, if_true, u, v, round16_eq, ← at', one_mul, RoPE.frequency]
    all_goals refine ⟨?_, rfl⟩; rw [show 8 / log 2 * (1 / √((128 : ℕ) : ℝ)) * ((1 : ℚ) : ℝ) ^ 2 = 8 / log 2 / √128 by push_cast; ring]; rfl
theorem scale_ok : Fix.numberOf (.num 8 / .log (.num 2) * .fall 128 1 2) = some (66856 * 2 ^ 36) := by decide +kernel
open Real in
/-- A layer that sees all keys of a long request. -/
theorem heat_eq {c n} (x : Words.of A = .far A.queryFactor) (h : KL.Bf16.heated A.queryFactor ∧ Fix.plainWords .none A.queryFactor ∧ A.queryFactor.all fun f => f.step = n ∧ f.offset = 1) (lt : t < c ∧ c ≤ 16 * n) {p} (m : p < 64) :
    let T := (Position.read rows true (.of A) w).rotaryTables c; T.1 t p = (66856 / 2 ^ 16 * heat A t, 0) ∧ ∀ j ≤ t, T.2 j p = (1, 0) := by
  have s : Fix.rounded (8 / log 2 / √128) = 66856 / 2 ^ 16 := by
    rw [show 8 / log 2 / √128 = (Re.num 8 / .log (.num 2) * .fall 128 1 2).val by simp [Re.val, sqrt_eq_rpow, rpow_neg, div_eq_mul_inv], (Fix.number_ok scale_ok).1]; norm_num
  rw [x]; refine ⟨?_, fun j o => by simp [Position.read, Words.far, Position.rotaryTables, table, m, o.trans_lt lt.1]⟩
  unfold heat; generalize A.queryFactor = q at h
  rcases q with _ | ⟨_ | z, a, b, _ | _, _ | _, _ | _⟩ <;> simp only [Fix.plainWords, Bool.and_false, Bool.false_eq_true, false_and, and_false] at h
  · simp [Position.read, Words.far, Position.rotaryTables, table, m, lt.1, round16_eq, s]
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true h.2.2
  have k : (t + 1) / a ≤ 16 := Nat.div_le_of_le_mul (by dsimp only at lt; omega)
  simp only [Position.read, Words.far, Position.rotaryTables, table, mat_get, m, lt.1, round16_eq, s, and_self, if_true, Option.map_some, Option.elim_some, min_eq_left k, KL.Bf16.heat_is h.1 k]
  simp [KL.Bf16.heatTerm, Fix.Row.lateTerm, Re.val, decimalValue, decimalOf, Fix.exactly]
end KL.Eval.Bf16
