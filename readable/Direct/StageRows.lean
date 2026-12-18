-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Rows on twins. -/
import Direct.Twins.Rows
import Direct.Batching
import Direct.StageRowsCells
import Direct.Signed
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {s : State}
section
variable [Judge]
theorem wp_given_dense {shape a Q} (h : ∀ y : LeafV, y.shape = shape → (∀ l, InBox l shape → y l = (a.getD (digits.V (l.zip shape)) 0 : ℤ)) → Q y s) :
    wp (V.given shape (.dense a)) s Q := wp_given fun y b c => h y b fun l m => by
  have : volume (tops shape) = shape.prod ∧ flat (tops shape) l = digits.V (l.zip shape) := by
    clear b c h
    induction m with
    | nil => exact ⟨rfl, rfl⟩
    | cons lt m ih =>
      rw [digitsV_cons _ _ m, List.prod_cons, ← ih.1, ← ih.2]
      exact ⟨(volume_cons ..).trans (congrArg (· * _) (Nat.sub_add_cancel (Nat.zero_lt_of_lt lt))), congrArg (· + _) (mul_comm ..)⟩
  rw [c, ← this.2]
  exact congrArg _ (if_pos (List.forall₂_map_right_iff.2 (m.imp fun _ _ => Nat.le_sub_one_of_lt)))
/-- The judge grants that n coins meet E. -/
def Grants (n : ℕ) (E : (ℕ → F) → Prop) : Prop :=
  (n = 0 → E 0) ∧ ∀ s C, (∀ (k : CoinV) u o, k.size = n → E k → C k (State.at s u o)) → wp (V.coins n (degreeRisk 1)) s C
theorem grants_true {n} : Grants n fun _ => True := ⟨fun _ => trivial, fun _ _ h => wp_coins_all fun k u o a _ => h k u o a trivial⟩
theorem stack_getD (l : List Form) (w : ℕ) (g : Form → ℕ → ℤ) {k i} (hi : i < w) : ∀ f ∈ l[k]?,
    (l.flatMap fun f => (List.range w).map (g f)).toArray.getD (w * k + i) 0 = g f i := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    intro f m
    cases k with
    | zero => obtain rfl : a = f := by simpa using m
              simp [List.getElem?_append_left, hi]
    | succ k => simpa [List.getElem?_append_right, show w ≤ w * (k + 1) + i by nlinarith, show w * (k + 1) + i - w = w * k + i by rw [mul_add]; omega] using ih f m
/-- **What entryConstraints adds to the claim.** -/
theorem entryConstraints_gains (t : Table.V) (rows chunks) (fine : s.Fine) (even : ∀ k ∈ s.pending, k % 2 = 0) (z : t.zeros ≤ t.width) {E} {E' : (ℕ → F) → (ℕ → F) → Prop}
    (luck : Grants (Table.rows.V t - t.slots * t.width) E) (luck' : ∀ k, Grants (t.rules.length + t.zeros) (E' k)) :
    wp (entryConstraints.V t rows chunks) s fun x s' => (x.shape = [rows, rows] ∧ x.entry = id ∧ x.key % 2 = 1 ∧ ¬ s.Fixed x.key ∧ s'.Fixed x.key ∧
      Definite t.rules (t.width - t.zeros) (32 * Setting.parameters.cards * t.A * (t.J1 * t.J2) * t.slots)) ∧ ∃ k k', E k ∧ E' k k' ∧ Gains s s' fun μ =>
        ∑ i ∈ range (Table.rows.V t - t.slots * t.width), k i * μ x.key [t.slots * t.width + i, t.slots * t.width + i] +
        ∑ i ∈ range (t.rules.length + t.zeros), k' i *
          weighedRow t.rules t.slots t.width t.zeros (32 * Setting.parameters.cards * t.A * chunks) (μ x.key [·, ·]) i := by
  unfold entryConstraints.V
  refine wp_then (wp_newSecret fine) fun x s₁ ⟨g₁, shape, whole, odd, new, old⟩ => ?_
  have fixed : s₁.Fixed x.key := ⟨old, fun m => by have := even _ (g₁.pending ▸ m); omega⟩
  have read μ : x.at μ 1 = μ x.key := by simp [SecretV.at, whole]
  extract_lets used pairs w stack single others rest
  suffices ∀ s₂ k, E k → Gains s₁ s₂ (fun μ => ∑ i ∈ range (Table.rows.V t - used), k i * μ x.key [used + i, used + i]) → wp (rest ()) s₂ _ by
    refine wp_ite (fun _ => wp_bind (luck.2 _ _ fun k u o size e => wp_then (wp_claim (g₁.fine.at u o) ?_) fun _ s₂ g => this _ _ e ?_)) fun _ => this _ _ (luck.1 (by omega)) ?_
    · rw [whole]; exact ⟨fun _ _ => by simp [mul_add, sum_add_distrib], fun _ _ => by simp [mul_sum, mul_left_comm]⟩
    · exact g.1.at.congr fun μ => by rw [read, size]
    · exact (Gains.refl g₁.fine).congr (by simp)
  intro s₂ k e g₂
  have fin {s₃ k'} (e' : E' k k') (d : Definite t.rules w (32 * Setting.parameters.cards * t.A * (t.J1 * t.J2) * t.slots)) {δ} (g : Gains s₂ s₃ δ) := And.intro (show _ ∧ _ ∧ _ ∧ ¬ s.Fixed x.key ∧ _ ∧ _ from
    ⟨shape, whole, odd, fun a => by have := a.1; omega, g.keeps _ (g₂.keeps _ fixed), d⟩) ((g₁.trans g₂).trans g)
  refine wp_ite (fun none => wp_pure ((fin ((luck' k).1 none) (by rw [List.length_eq_zero_iff.1 (show t.rules.length = 0 by omega)]; exact ⟨nofun, rfl⟩) (.refl g₂.fine)).imp_right fun g => ⟨k, 0, e, (luck' k).1 none, g.congr (by simp [used])⟩))
    fun _ => wp_bind ((luck' k).2 _ _ fun c u o _ e' => ?_)
  refine wp_bind (wp_require fun _ => wp_bind (wp_pure (wp_bind (wp_bind (wp_require fun few => wp_require fun up => ?_)))))
  have stacked (forms s Q) (h : ∀ f f₀ : LeafV, (∀ n, ∀ q ∈ forms[n]?, f₀ [n] = q.const.num ∧ ∀ i < w, f [n, i] = (q.coef i).num) → Q (f, f₀) s) :
      wp (stack forms) s Q := wp_bind (wp_given_dense fun f _ a => wp_bind (wp_given_dense fun f₀ _ b => wp_pure (h _ _ fun n q m => by
    have lt := (List.getElem?_eq_some_iff.1 m).1
    refine ⟨(b _ (.cons lt .nil)).trans (by simp [digits.V, show forms[n]? = some q from m]), fun i hi => (a _ (.cons lt (.cons hi .nil))).trans ?_⟩
    rw [← stack_getD forms w (fun f i => (f.coef i).num) hi q m]; simp [digits.V])))
  refine wp_bind (stacked _ _ _ fun f f₀ hf => wp_bind (stacked _ _ _ fun g g₀ hg => ?_))
  replace hf n (q) (m : q ∈ pairs[n]?) := hf n q.1 (by simp [show pairs[n]? = some q from m])
  replace hg n (q) (m : q ∈ pairs[n]?) := hg n q.2 (by simp [show pairs[n]? = some q from m])
  extract_lets overProducts
  have byRule (e φ) (h) : overProducts e = _ := over_products c e φ t.rules h
  refine wp_bind (wp_define fun cells _ hc => wp_then (wp_claim (g₂.fine.at u o) ?_) fun _ s₃ g₃ => wp_bind (wp_pure
    (wp_then (wp_addKnown g₃.1.fine) fun _ s₄ g₄ => wp_pure ((fin e' ⟨fun l m => of_decide_eq_true (List.all_eq_true.1 few l m), up⟩ (g₃.1.at.trans g₄)).imp_right fun g => ⟨k, c, e, e', g.congr fun μ => ?_⟩))))
  · rw [whole]; exact ⟨fun _ _ => by simp [mul_add, sum_add_distrib], fun _ _ => by simp [mul_sum, mul_left_comm]⟩
  · simp only [Pi.add_apply, Pi.zero_apply, zero_add, read]
    rw [← cells_sum t.rules z, byRule _ (fun q => (q.1.const.num : F) * q.2.const.num) fun n q m => by rw [(hf n q m).1, (hg n q m).1]]
    refine congrArg _ (congrArg₂ _ (sum_congr rfl fun _ _ => sum_congr rfl fun i a => sum_congr rfl fun j b => congrArg (· * _) ?_) (by push_cast; ring))
    rw [hc _ (.cons (mem_range.1 a) (.cons (mem_range.1 b) .nil))]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i a => sum_congr rfl fun j b => congrArg _ (byRule _ _ fun n q m => ?_))
    rw [(hf n q m).1, (hg n q m).1, (hf n q m).2 i (mem_range.1 a), (hf n q m).2 j (mem_range.1 b), (hg n q m).2 i (mem_range.1 a), (hg n q m).2 j (mem_range.1 b)]
    rfl
theorem grants_batch {n} (c : F) (a : ℕ → F) : Grants n fun k => Sure → c + ∑ i ∈ range n, k i * a i = 0 → c = 0 ∧ ∀ i < n, a i = 0 :=
  ⟨by rintro rfl; simp, fun _ _ h => wp_batch_if (fun _ : Unit => c) (fun _ => a) fun k u o b e => h k u o b fun y z => e y (fun _ => z) ()⟩
/-- A new secret for a Gram matrix. -/
def Squared (s s' : State) (rows : ℕ) (x : SecretV) : Prop := x.shape = [rows, rows] ∧ x.entry = id ∧ x.key % 2 = 1 ∧ ¬ s.Fixed x.key ∧ s'.Fixed x.key
/-- δ vanishes where On holds, and by luck it shows On of G, and that c is 0. -/
def Gauges {α} (On : α → Prop) (c : F) (G : α) (δ : α → F) : Prop := (∀ y, On y → δ y = 0) ∧ (Sure → c + δ G = 0 → c = 0 ∧ On G)
/-- **entryConstraints**, in both directions. -/
theorem wp_entryConstraints (t : Table.V) (rows chunks) (fine : s.Fine) (even : ∀ k ∈ s.pending, k % 2 = 0) (z : t.zeros ≤ t.width) (c : F) (G : Values) :
    wp (entryConstraints.V t rows chunks) s fun x s' => Squared s s' rows x ∧
      Definite t.rules (t.width - t.zeros) (32 * Setting.parameters.cards * t.A * (t.J1 * t.J2) * t.slots) ∧ ∃ δ, Gains s s' (δ <| · x.key) ∧
      Gauges (fun y => OnGram t.rules t.slots t.width t.zeros (Table.rows.V t) (32 * Setting.parameters.cards * t.A * chunks) (y [·, ·])) c G δ := by
  refine wp_mono (entryConstraints_gains t rows chunks fine even z (grants_batch c fun i => G [t.slots * t.width + i, t.slots * t.width + i])
    fun k => grants_batch (c + ∑ i ∈ range (Table.rows.V t - t.slots * t.width), k i * G [t.slots * t.width + i, t.slots * t.width + i])
      (weighedRow t.rules t.slots t.width t.zeros (32 * Setting.parameters.cards * t.A * chunks) (G [·, ·]))) ?_
  rintro x s' ⟨⟨a, b, d, f, i, j⟩, k, k', e, e', g⟩
  refine ⟨⟨a, b, d, f, i⟩, j, fun y => ∑ i ∈ range (Table.rows.V t - t.slots * t.width), k i * y [t.slots * t.width + i, t.slots * t.width + i] +
    ∑ i ∈ range (t.rules.length + t.zeros), k' i * weighedRow t.rules t.slots t.width t.zeros (32 * Setting.parameters.cards * t.A * chunks) (y [·, ·]) i, g,
    fun y on => ?_, fun y h => ?_⟩
  · obtain ⟨u, w⟩ := weighed_iff.1 on
    exact (congrArg₂ _ (sum_eq_zero fun i n => mul_eq_zero_of_right _ (u i (mem_range.1 n)))
      (sum_eq_zero fun i n => mul_eq_zero_of_right _ (w i (mem_range.1 n)))).trans (add_zero 0)
  · rw [← add_assoc] at h; exact ⟨(e y (e' y h).1).1, weighed_iff.2 ⟨(e y (e' y h).1).2, (e' y h).2⟩⟩
end
end Readable.Direct
