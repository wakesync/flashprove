-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A class without a circuit. -/
import Direct.Twins.Rerun
import Direct.Batching
import Direct.Stack
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] {μ : Meanings} {s : State} {U n unit : ℕ} {W : SecretV} {wholes : List SecretV} {sizes : List ℕ}
  {Φ : Values → Values} {w y m : Values}
local notation "c" => Setting.parameters.cards
theorem oldClaim_degree {f : F → Values} (h : ∀ l, OfDegree n (f · l)) : OfDegree n fun t => oldClaim wholes sizes μ (f t) := by
  simp only [oldClaim, sub_eq_add_neg, neg_eq_neg_one_mul (f _ _)]
  refine OfDegree.add ?_ (((OfDegree.const (n := 0) _).mul (h _)).mono (by simp))
  induction wholes.zip _ with
  | nil => exact .const 0
  | cons q l ih => exact OfDegree.add (.added fun _ _ => .added fun _ _ => (h _).mul (m := 0) (.const _)) ih
def _root_.Readable.Line.V.each (x : Line.V) (U n : ℕ) (f : ℕ → ℕ → F) : F :=
  ∑ card ∈ range c, ∑ h ∈ range n, ∑ l ∈ range U, x.onRun [card, h] * x.onLow [l] * f card (U * h + l)
theorem each_eq (x : Line.V) (f) : x.each U n f = overAll [c, n] fun l => x.onRun l * ∑ i ∈ range U, x.onLow [i] * f l[0]! (U * l[1]! + i) := by
  simp [Line.V.each, mul_sum, mul_assoc]
theorem wp_lineClaim [Judge] {x : Line.V} (fine : s.Fine) (a : Lin W.entry) (b : ∀ z ∈ wholes, Lin z.entry) :
    wp (Line.claim.V x U n W wholes sizes) s fun _ s' => Gains s s' fun μ => oldClaim wholes sizes μ x.y - linePowers (fun k => x.g [k] - W.at μ 1 [0, k]) (x.t []) +
      x.each U n fun card j => W.at μ 1 [card, 64 + j] - x.u [j, card] := by
  unfold Line.claim.V
  wp_use wp_forGains (fun q μ => ∑ card ∈ range c, ∑ i ∈ range q.2.1, x.y [card, q.2.2 + i] * q.1.at μ 1 [card, i]) fine fun q m s f => ?_
  · have := b _ (List.of_mem_zip m).1
    wp_use wp_claim f (by linear); exact fun _ _ g => wp_pure ⟨rfl, g.1⟩
  intro _ _ g; wp_use wp_claim g.fine (by linear)
  rintro _ _ ⟨g', -⟩; refine wp_mono (wp_addKnown g'.fine) fun _ _ g'' => ((g.trans g').trans g'').congr fun μ => ?_
  simp only [Pi.add_apply, oldClaim, linePowers, Line.V.each, mul_sub, sum_sub_distrib]; ring
/-- With the right message, the verifier's point is on the line. -/
theorem onLine_eq {a : F} {u : Values} (ne : a ≠ 0) (boxed : clip (tops [n, c]) w = w) (h : ∀ j < n, ∀ card < c, u [j, card] = m [card, 64 + j] + a * w [j, card])
    (pos : 0 ∉ [n, c]) : clip (tops [n, c]) (onFirst fun j => onFirst fun card => onNone (a⁻¹ * u [j, card])) = onLine n w m a⁻¹ := funext fun l => by
  rw [onLine, ← boxed]; unfold clip; split; swap; · simp
  obtain ⟨j, hj, card, hc, rfl⟩ := In.two ‹_›
  simp at pos hj hc
  simp [h j (by omega) card (by omega)]; field_simp; ring
theorem wp_drawLine {w : LeafV} {shape} (old : Values → F) (degree : OfDegree 64 fun t => old (Φ (onLine (2 ^ unit * n) w m t)))
    (boxed : clip (tops [2 ^ unit * n, c]) w = w) : wp (drawLine.V unit n (applies [2 ^ unit * n, c] shape Φ) W w) s fun x s' => (∃ u o, s' = s.at u o) ∧
      x.onLow.shape = [2 ^ unit] ∧ (old x.y - linePowers (fun k => x.g [k] - m [0, k]) (x.t []) +
        x.each (2 ^ unit) n (fun card j => m [card, 64 + j] - x.u [j, card] + x.s.val 0 * w [j, card]) = 0 → old (Φ w) = 0) := by
  have this (g) : OfDegree 64 fun t => old (Φ (onLine (2 ^ unit * n) w m t)) + -1 * linePowers g t := degree.add <| (OfDegree.const (n := 0) _).mul (m := 64) <|
    .added fun k u => (((OfDegree.line (0 : F) 1).pow (k + 1)).mul (m := 0) (.const (g k))).imp fun _ h => ⟨by have := mem_range.1 u; omega, by simpa using h.2⟩
  have inv (a : F) (ne : a ≠ 0) := eq_inv_of_mul_eq_one_left (inverse_coin ne)
  unfold drawLine.V applies; generalize prime - 2 = d at inv ⊢
  wp_step; refine wp_send fun sent _ _ => ?_
  generalize hg : (fun k => sent [k] - m [0, k]) = coefs
  obtain ⟨q, le, zero, root⟩ := (this coefs).turned
  wp_step; refine wp_newWork ?_; wp_step
  refine wp_strings (fun x => q.eval (coinOf prime (x 0)) = 0 → q = 0) (fun _ => luck_degree q le) fun x luck => ?_
  change q.eval (CoinV.val { size := 1, raw := x } 0) = 0 → _ at luck
  generalize CoinV.mk .. = x at luck ⊢
  wp_step; refine wp_ghost ?_; wp_step
  by_cases pos : 0 ∈ [2 ^ unit * n, c]; · exact fun _ _ _ => sound_ite (absurd pos)
  refine wp_send fun u _ _ => ?_
  wp_step; refine wp_define_clip fun t _ ht => ?_
  wp_step; generalize hp : clip (tops [2 ^ unit * n, c]) (onFirst _ : Values) = p
  obtain ⟨gap, g⟩ : ∃ gap, (fun card j => m [card, 64 + j] - u [j, card] + x.val 0 * w [j, card]) = gap := ⟨_, rfl⟩
  unfold coinsByCard.V; wp_step
  refine wp_point (fun (j : Fin c × Fin n) l => gap j.1 (2 ^ unit * j.2 + l)) fun r _ _ len one => ?_
  wp_step; refine wp_eqArray (fun e => by simpa [← len] using e) fun low e is => ?_
  wp_step; refine wp_coinBox (fun _ : Unit => old (Φ p) - linePowers coefs (t []))
    (fun _ l => ∑ i ∈ range (2 ^ unit), low [i] * gap l[0]! (2 ^ unit * l[1]! + i)) fun run _ _ _ two => wp_pure ⟨⟨_, _, rfl⟩, e, fun z => ?_⟩
  dsimp only at z; rw [g, hg, each_eq] at z; dsimp only at z
  obtain ⟨a, b⟩ := two (fun _ => z) ()
  have one := one fun j => (sum_congr rfl fun i k => by rw [is i (mem_range.1 k)]; rfl).trans (b [j.1, j.2] (by simp))
  have := zero (luck (root _ fun ne => ?_))
  · simpa [show onLine (2 ^ unit * n) w m 0 = w from funext fun _ => by simp [onLine], linePowers] using this
  replace ht : t [] = (x.val 0)⁻¹ := by simp [ht, inv _ ne]
  rw [← onLine_eq (u := u) ne boxed (fun j k card k' => ?_) pos, ← ht, hp, neg_one_mul, ← sub_eq_add_neg, a]
  have := one (⟨card, k'⟩, ⟨j / 2 ^ unit, Nat.div_lt_of_lt_mul k⟩) _ (Nat.mod_lt j (by positivity))
  simp only [← g, Nat.div_add_mod] at this; linear_combination -this
/-- Tensor 0 of k has the words, if the rows are good. -/
def HasWords [Decoding] (o : Oracles.V) (k : Kept.V) (w : LeafV) : Prop := k.tiling.isNone ∧ clip (tops w.shape) w = w ∧ ∃ z ∈ o.stack[k.stack]?, let t := k.tensors[0]!
  0 < z.limbs ∧ t.rows * t.pitch = w.shape[0]! ∧ ((∀ row < z.oracle.rows, z.oracle.Good row) →
    ∀ card < c, ∀ j < w.shape[0]!, z.read (Kept.place.V k) t.part card 0 (t.first + j) = w [j, card])
theorem HasWords.later [Decoding] {o o' : Oracles.V} {k w} (h : HasWords o k w)
    (stack : o'.stack.map (fun z => (z.oracle, z.width, z.limbs)) = o.stack.map fun z => (z.oracle, z.width, z.limbs)) : HasWords o' k w := by
  obtain ⟨a, b, z, m, h⟩ := h
  have := congrArg (·[k.stack]?) stack
  simp only [Array.getElem?_map, Option.mem_def.1 m, Option.map_some, Option.map_eq_some_iff, Prod.mk.injEq] at this
  obtain ⟨y, u, d, -, e⟩ := this
  exact ⟨a, b, y, u, by simpa only [Stack.V.read, Stack.V.entry, d, e] using h⟩
/-- Claims on rows that take d off, if the oracle has the words. -/
def WordsClaimed (o : Oracles.V) (s : State) (words : Option (LeafV × Kept.V)) (d : F) (p : Oracles.V × State) : Prop :=
  (∃ rowClaims closing, p = ({ o with rowClaims, closing }, s)) ∧ ∀ [Decoding] μ, o.Fine μ s → o.Later μ s μ p.1 s ∧ p.1.Fine μ s ∧
    ((∀ q ∈ words, HasWords o q.2 q.1) → ∀ r, p.1.Holds μ s r ↔ o.Holds μ s (r + d))
/-- A claim on the words, by units of U. -/
theorem wp_claimWords [Judge] {o : Oracles.V} {w : LeafV} {k : Kept.V} {a : Values} {b : ArrV} (shape : w.shape = [U * n, c]) (low : b.shape = [U])
    [Decoding] (fine : o.Fine μ s) (plain : k.tiling.isNone) : wp (claimWords.V k ⟨[c, n], a⟩ b) (o, s) fun _ =>
      WordsClaimed o s (w, k) (∑ card ∈ range c, ∑ h ∈ range n, ∑ l ∈ range U, a [card, h] * b [l] * w [U * h + l, card]) := by
  unfold claimWords.V; wp_steps; rename_i shut
  refine Exact.use (fun [_] => exact_claimKept rfl (by rw [low]; rfl)) fine ?_
  rintro _ o₁ _ f₁ ⟨-, e₁, rfl, -⟩ h₁
  refine Exact.use (fun [_] => exact_close plain) f₁ ?_
  rintro _ _ _ - ⟨rfl, rfl⟩ h₂
  refine ⟨⟨_, _, by rw [e₁]⟩, fun μ f => ?_⟩
  obtain ⟨l₁, f₁, h₁⟩ := h₁ μ f; obtain ⟨l₂, f₂, h₂⟩ := h₂ μ f₁
  refine ⟨later_trans l₁ l₂, f₂, fun held r => .trans (add_zero r ▸ (h₂ r).trans (h₁ r) :) (and_congr_left fun owes => Eq.congr_left ?_)⟩
  obtain ⟨-, -, z, m, limbs, size, held⟩ : HasWords o k w := held _ rfl
  obtain rfl : o.stack[k.stack]! = z := by rw [getElem!_def, Option.mem_def.1 m]
  replace held := held fun row lt => ((owes.stack _ (Array.mem_of_getElem? m)).2.2 shut row lt).1
  rw [shape] at size held
  refine congrArg _ (congrArg _ ?_)
  rw [low, size]
  refine sum_congr rfl fun card u => sum_congr rfl fun h v => sum_congr rfl fun l u' => ?_
  simp only [mem_range, List.getElem!_cons_zero, List.getElem!_cons_succ] at u v u'
  simp [limbs, ← held card u (U * h + l) ((Nat.add_lt_add_left u' _).trans_le (Nat.mul_le_mul_left _ v)), Nat.mul_div_cancel _ (Nat.zero_lt_of_lt v), add_assoc]
theorem each_words (x : Line.V) (f) : (x.each U n fun card j => f card j + x.s.val 0 * w [j, card]) = x.each U n f +
    ∑ card ∈ range c, ∑ h ∈ range n, ∑ l ∈ range U, x.s.val 0 * x.onRun [card, h] * x.onLow [l] * w [U * h + l, card] := by
  simp only [Line.V.each, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem oldClaim_congr {ν} (h : ∀ q ∈ wholes.zip sizes, ∀ card < c, ∀ i < q.2, q.1.at μ 1 [card, i] = q.1.at ν 1 [card, i]) : oldClaim wholes sizes μ = oldClaim wholes sizes ν :=
  funext fun _ => congrArg (· - _) (congrArg _ (List.map_congr_left fun q m => sum_congr rfl fun _ u => sum_congr rfl fun _ v => congrArg _ <|
    h (q.1, q.2.1) (by obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m; simp at lt ⊢; exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩) _ (mem_range.1 u) _ (mem_range.1 v)))
/-- **Soundness.** -/
theorem spec_alongLine {o : Oracles.V} {w : LeafV} {k : Kept.V} {shape} (along : Along 64 w y Φ) (b : ∀ z ∈ wholes, Lin z.entry ∧ s.Fixed z.key) (held : HasWords o k w) :
    Spec (alongLine.V unit (applies w.shape shape Φ) w k wholes sizes) μ o s (oldClaim wholes sizes μ y) 0 fun _ _ o' _ => o'.stack = o.stack ∧ o'.ending = o.ending := fun r fine => by
  unfold alongLine.V; wp_steps; rename_i e
  generalize w.shape[0]! / 2 ^ unit = n at e ⊢
  replace e := of_decide_eq_true e
  refine spec_masks.use (r + oldClaim wholes sizes μ y) fine fun W μ₀ o₀ s₀ l₀ f₀ ⟨quiet, _, _, stack, _, picks, _⟩ h₀ => ?_
  wp_step; refine wp_ghost ?_; rw [e]
  wp_use wp_drawLine (m := W.at μ₀) (s₀.worth μ₀ + o₀.worth μ₀ + r + oldClaim wholes sizes μ₀ ·) ((OfDegree.const _).add (oldClaim_degree (along.2 _ _))) (e ▸ held.2.1)
  rintro x _ ⟨⟨_, _, rfl⟩, low, luck⟩
  wp_use wp_lineClaim (f₀.state.1.at _ _) picks.linear fun z m => (b z m).1
  intro _ s₁ g; obtain ⟨f₁, l₁⟩ := fine_gains f₀ g.at
  refine wp_mono (wp_claimWords e low f₁ held.1) ?_
  rintro _ _ ⟨⟨_, _, rfl⟩, h₂⟩; obtain ⟨l₂, f₂, h₂⟩ := h₂ μ₀ f₁
  refine ⟨_, later_trans l₀ (later_trans l₁ l₂), f₂, ⟨stack, quiet.2.2.1⟩, fun h => add_zero (r + _) ▸ h₀
    (((holds_gains f₀ g.at).1 ((h₂ (by rintro _ ⟨⟩; exact held.later l₀.stack) _).1 h)).imp_left fun z => ?_)⟩
  rw [oldClaim_congr (ν := μ₀) fun q m _ _ _ _ => by rw [l₀.keeps.at (b _ (List.of_mem_zip m).1).2], ← along.1]
  rw [each_words] at luck
  simp only [Pi.zero_apply, onFirst_cons, onNone_nil] at z ⊢
  linear_combination luck (by linear_combination z)
end Readable.Direct
