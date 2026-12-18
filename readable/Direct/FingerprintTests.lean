-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tests that are batched into the running claim, for both judges at once. -/
import Direct.Logic
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] [J : Judge] {s s' s'' : State} {δ : Meanings → F} {x : SecretV} {n : ℕ} {μ : Meanings} {r : F} {P P' : Prop} {H H' : Meanings → Prop}

/-- Luck holds for the judge of soundness. -/
def Strictly : Prop := J = strict
omit J in
theorem strictly : Strictly (J := strict) := rfl
theorem wp_luckyCoins {risk C} (E : (ℕ → ℕ) → Prop) (luck : n ≤ 2 ^ 60 → Pr [n] (fun raw => ¬ E (raw 0)) ≤ up risk)
    (h : ∀ x u o, (Strictly → E x) → C { size := n, raw := x } (s.at u o)) : wp (V.coins n risk) s C := by
  by_cases e : J = strict
  · subst e; exact wp_coins E luck fun x u o a => h x u o fun _ => a
  · exact wp_coins_of fun u o => wp_strings_all fun x _ => h x u o (absurd · e)
theorem wp_luckyBatch {I : Type} {C} (c : I → F) (a : I → ℕ → F) (h : ∀ (k : CoinV) u o, k.size = n →
    (Strictly → (∀ j, c j + ∑ i ∈ range n, k i * a j i = 0) → ∀ j, c j = 0 ∧ ∀ i < n, a j i = 0) → C k (s.at u o)) :
    wp (V.coins n (degreeRisk 1)) s C := by
  by_cases e : J = strict
  · subst e; exact wp_batch c a fun k u o a b => h k u o a fun _ => b
  · exact wp_coins_all fun k u o a _ => h k u o a (absurd · e)

/-- **A test**: if the claim holds afterwards, beside r, then it held before, and so does P. Meanings in H add nothing. -/
structure Tests (s s' : State) (μ : Meanings) (r : F) (P : Prop) (H : Meanings → Prop) : Prop where
  gains : ∃ δ, Gains s s' δ
  sound : Strictly → s'.worth μ + r = 0 → s.worth μ + r = 0 ∧ P
  honest : ∀ ν, H ν → s'.worth ν = s.worth ν
theorem Tests.fine (h : Tests s s' μ r P H) : s'.Fine := let ⟨_, g⟩ := h.gains; g.fine
theorem Gains.tests (g : Gains s s' δ) (sound : Strictly → s.worth μ + r + δ μ = 0 → s.worth μ + r = 0 ∧ P) (honest : ∀ ν, H ν → δ ν = 0) :
    Tests s s' μ r P H := ⟨⟨_, g⟩, fun l e => sound l (by rw [← e, g.worth]; ring), fun ν h => by rw [g.worth, honest ν h, add_zero]⟩
theorem Tests.trans (h : Tests s s' μ r P H) (g : Tests s' s'' μ r P' H') : Tests s s'' μ r (P ∧ P') fun ν => H ν ∧ H' ν :=
  ⟨let ⟨_, a⟩ := h.gains; let ⟨_, b⟩ := g.gains; ⟨_, a.trans b⟩,
    fun l e => have a := g.sound l e; have b := h.sound l a.1; ⟨b.1, b.2, a.2⟩, fun ν e => (g.honest ν e.2).trans (h.honest ν e.1)⟩
theorem Tests.mono (h : Tests s s' μ r P H) (a : P → P') (b : ∀ ν, H' ν → H ν) : Tests s s' μ r P' H' :=
  ⟨h.gains, fun l e => (h.sound l e).imp_right a, fun ν e => h.honest ν (b ν e)⟩
theorem wp_forTests {α : Type} {l : List α} {f : α → PUnit → V (ForInStep PUnit)} (Q : α → Meanings → Prop) (fine : s.Fine)
    (h : ∀ a ∈ l, ∀ s : State, s.Fine → wp (f a ()) s fun b s' => b = .yield () ∧ Tests s s' μ r (Q a μ) (Q a)) :
    wp (forIn l () f) s fun _ s' => Tests s s' μ r (∀ a ∈ l, Q a μ) fun ν => ∀ a ∈ l, Q a ν :=
  wp_for (fun l s' => Tests s s' μ r (∀ a ∈ l, Q a μ) fun ν => ∀ a ∈ l, Q a ν) ((Gains.refl fine).tests (by simp) fun _ _ => rfl)
    fun _ a _ s' e g => wp_mono (h a (by simp [e]) s' g.fine) fun _ _ q => ⟨q.1, (g.trans q.2).mono (fun e => List.forall_mem_append.2 ⟨e.1, List.forall_mem_singleton.2 e.2⟩)
      fun _ e => (List.forall_mem_append.1 e).imp_right (· a (.head _))⟩

omit J
/-- Its entries are entries of the whole. -/
def SecretV.Reads (x : SecretV) : Prop := ∃ r : List ℕ → List ℕ, ∀ y l, x.entry y l = y (r l)
/-- Squares of its entries on (card, n, w) may be claimed. -/
def SecretV.Squared (x : SecretV) (n w : ℕ) : Prop := x.Reads ∧ ∀ card l, InBox l [n, w] → Under x.stop (x.entry · (card :: l))
theorem SecretV.reads_of_id (h : x.entry = id) : x.Reads := ⟨id, fun _ _ => by rw [h]; rfl⟩
theorem SecretV.Reads.part (h : x.Reads) (first shape) : (Secret.part.V x first shape).Reads :=
  let ⟨r, e⟩ := h; ⟨_, fun y _ => e y _⟩
theorem SecretV.Reads.power (h : x.Reads) (μ n l) : x.at μ n l = x.at μ 1 l ^ n := let ⟨r, e⟩ := h; by simp [SecretV.at, e]
theorem SecretV.Reads.linear (h : x.Reads) {w : Values → F} (linear : IsLinearMap F w) : IsLinearMap F fun y => w (x.entry y) :=
  let ⟨r, e⟩ := h; ⟨fun a b => by simp only [funext₂ e]; exact linear.1 _ _, fun a b => by simp only [funext₂ e]; exact linear.2 _ _⟩
/-- Sums of multiples of entries are linear. -/
macro "linear_sum" : tactic => `(tactic| exact ⟨fun _ _ => by simp only [Pi.add_apply, mul_add, sum_add_distrib, neg_add] <;> ring1,
  fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_neg, mul_add, mul_sum, mul_left_comm]⟩)
theorem wp_claims [Judge] (fine : s.Fine) (h : x.Reads) {w n} (linear : IsLinearMap F w) {Q} (go : ∀ s', Gains s s' (fun μ => w (x.at μ n)) → Q () s')
    (under : n = 2 → Under x.stop fun y => w (x.entry y) := by nofun) : wp (V.claim x w n) s Q := wp_mono (wp_claim fine (h.linear linear) under) fun _ s' g => go s' g.1
variable {R : Type} [CommRing R]
theorem clip_one (n : ℕ) (f : List ℕ → R) (i) : clip (tops [n]) f [i] = if i ≤ n - 1 then f [i] else 0 := by simp [clip, tops]
theorem clip_two (m n : ℕ) (f : List ℕ → R) (h i) : clip (tops [m, n]) f [h, i] = if h ≤ m - 1 ∧ i ≤ n - 1 then f [h, i] else 0 := by simp [clip, tops]
theorem clip_at {n i : ℕ} (h : i < n) (f : List ℕ → R) : clip (tops [n]) f [i] = f [i] := by rw [clip_one, if_pos (by omega)]
theorem clip_at₂ {m n h i : ℕ} (a : h < m) (b : i < n) (f : List ℕ → R) : clip (tops [m, n]) f [h, i] = f [h, i] := by rw [clip_two, if_pos (by omega)]
end Readable.Direct
