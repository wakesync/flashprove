-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperKit.lean: lines of weights, their sizes, and the rows that a block reads. -/
import KL.SuperGadget
namespace KL.Super
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified Weight times Carries
open Nemotron.Axis
variable {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {w : Layer} {A A' : ℤ} {S : Site} {r : ℕ → Row} {K : Code}

/-- The features are bytes, and read bits under this one. -/
def Code.ok (K : Code) (bits : ℕ) : Prop := 0 < K.forms.length ∧ ∀ q ∈ K.forms, K.first + q.2.length ≤ bits ∧ -2 ^ 7 ≤ q.1 + (q.2.map (min 0)).sum ∧ q.1 + (q.2.map (max 0)).sum ≤ 2 ^ 7
instance : Decidable (K.ok n) := by unfold Code.ok; infer_instance
theorem streamCode_ok : streamCode.ok 14 := by decide +kernel
theorem Code.ok.form (h : K.ok n) (hi : i < K.forms.length) : let q := K.form i; K.first + q.2.length ≤ n ∧ -2 ^ 7 ≤ q.1 + (q.2.map (min 0)).sum ∧ q.1 + (q.2.map (max 0)).sum ≤ 2 ^ 7 :=
  h.2 _ (by rw [Code.form, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
theorem feature_le (h : K.ok n) (r : Row) (i c) : |r.feature K i c| ≤ 2 ^ 7 := by
  by_cases hi : i < K.forms.length; swap; · simp [Row.feature, Code.form, List.getElem?_eq_none (not_lt.1 hi), weigh]
  have := h.form hi; have := weigh_le (bit_bits (r.code c) _) (first := K.first) (K.form i).2 le_rfl
  rw [Row.feature, abs_le]; omega
/-- The site's tensors hold these rows. -/
structure Carries (S : Site) (B : Batch) (W : World) (a s n : ℕ) (r : ℕ → Row) : Prop where
  x : ∀ t < n, ∀ c ≤ S.axis.top, W (S.name "out") [a, s, t, c] = (r t).x c ∧ |(r t).x c| ≤ 2 ^ 14
  features : ∀ t < n, ∀ c ≤ S.axis.top, ∀ i ≤ S.bytes.top, W (S.name "features") [a, s, t, i, c] = (r t).feature S.K i c
  step : ∀ e, In B a s n e → (S.step B).val W e = (r (row B e)).step ∧ |(r (row B e)).step| ≤ 2 ^ (S.C.cap + 1) ∧ (S.marker B).val W e = (r (row B e)).marker ∧ 0 ≤ (r (row B e)).marker ∧ (r (row B e)).marker ≤ 1
theorem padded_at {t w z} (h : (padded t w z).At W e) : Bits (t.bits W e) w ∧ ∀ a ∈ z, prime ∣ a.val W e := ⟨fun k hk => (laid_at h).1 k (by omega), (laid_at h).2⟩
@[simp] theorem val_matrix (k fs) : (matrix i k fs).val W e = W.weights i k (fs.map e) := by simp [matrix]
@[simp] theorem val_stored (k fs) : (stored B i k fs).val W e = W (cell i k) (e B.card :: e B.slot :: row B e :: fs.map e) := by simp [stored]
theorem val_times {x k lines v} {X : ℕ → ℤ} (hx : ∀ j ≤ v.top, x.val W (update e v j) = X j) (hl : ∀ j, vals (update e v j) lines = vals e lines := by simp) :
    (times i x k lines v).val W e = line (v.top + 1) X (W.weights i k) (vals e lines) := Nemotron.val_times hx hl
theorem val_coded {x k lines v m} {X : ℕ → ℕ → ℤ} (hx : ∀ c ≤ m, ∀ j ≤ v.top, x.val W (update (update e (byte (m + 1)) c) v j) = X c j) (hv : v.name ≠ 28 := by simp)
    (hl : ∀ c j, vals (update (update e (byte (m + 1)) c) v j) lines = vals e lines ∧ vals (update e (byte (m + 1)) c) lines = vals e lines := by simp) :
    (timesCoded i x k lines v (m + 1)).val W e = coded (m + 1) (v.top + 1) X (W.weights i k) (vals e lines) :=
  sum_congr rfl fun c hc => by rw [val_times (hx c (by simpa [Nat.lt_succ_iff] using hc)) fun j => by simp [hl c j, hv.symm]]; simp [(hl c 0).2]
theorem coded_le {m n l} {X : ℕ → ℕ → ℤ} {u : List ℕ → ℤ} (hx : ∀ c < m, ∀ j ≤ n, |X c j| ≤ A) (hu : ∀ c < m, ∀ j ≤ n, |u (l ++ [c] ++ [j])| ≤ A') : |coded m (n + 1) X u l| ≤ m * ((n + 1 : ℕ) * (A * A')) :=
  abs_sum_le fun c hc => line_le (hx c hc) (hu c hc)
/-- The site is one of the stream's. -/
def Site.main (S : Site) : Prop := S.axis = d ∧ S.K = streamCode ∧ S.X = streamBox
def Site.named (S : Site) : Prop := S.scope ∈ ["start/", "mamba/add/", "attention/add/", "experts/after_experts/"]
end KL.Super
