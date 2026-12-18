-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridMambaTop.lean: the gate's rules force the Mamba block's update. -/
import KL.HybridScan
namespace KL.Super.Hybrid.MambaRules
open Super.MambaRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq val_times
open Nemotron.Axis
variable [Shape] {κ : ℕ} {ε : Ex} {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {S : Source} {r : ℕ → Row} {L : Starts} {finer : Bool}
structure Scene (W B L i a s n S r finer κ ε) : Prop extends Windows W B L i a s n S r finer κ where
  (gate : (gateTab B i κ finer S).own.Hold W) (squares : ∀ e, Ok e → prime ∣ (squareRule B κ).val W e) (length : (lengthTab B κ).own.Hold W) (multiplier : (multiplierTab B i κ).own.Hold W)
  (norm : ∀ R ∈ norm B i κ finer ε, R.Hold W) (least : ∀ e, ε.val W e = Shape.least)
namespace Scene
variable (H : Scene W B L i a s n S r finer κ ε) (he : In B a s n e)
include H he
theorem wholes {k n} (hk : (k, n) ∈ [("mamba/gate/y", 88), ("mamba/gate/silu", 88), ("mamba/gate/normed", if finer then 88 else 84)]) : |(stored B κ k channels).val W e| ≤ 2 ^ n :=
  abs_le.2 ((H.gate e he.ok).within _ (List.mem_map_of_mem hk))
theorem gated_le (ρ τ) : ∀ h ≤ head.top, ∀ c ≤ 63, |Mamba.gated finer (W.weights i) ρ τ (e group) h c| ≤ 2 ^ 55 - 1 := fun _ hh c _ => (Mamba.y_le finer ρ τ H.kept (he.ok group) hh H.extra c).2.2
theorem gated_val : (stored B κ "mamba/gate/sums" channels).val W e = Mamba.gated finer (W.weights i) (request B L a s r (row B e)) (row B e - B.start L a s (row B e)) (e group) (e head) (e channel) := by
  obtain ⟨b, z⟩ := laid_at (H.gate e he.ok)
  obtain ⟨u, v⟩ := H.gate_val he
  simp only [List.forall_mem_append, List.forall_mem_cons] at z
  obtain ⟨⟨z1, z2, -⟩, z3⟩ := z
  rw [Ex.val_sub, Ex.val_mul, shifted_forces b z1 (H.wholes he (.head _)) (u ▸ (Mamba.y_le finer _ _ H.kept (he.ok group) (he.ok head) H.extra _).1.trans (by split <;> norm_num)) (by omega) (by split <;> omega),
    Silu.forces (Silu.all_ok.2.2 finer) b z3 (H.wholes he (.tail _ (.head _)))
    (v ▸ (abs_mul_le (sized H.kept "z_scale" [group, head, channel] 64 (by shape)) (onStream_le fun c hc j hj => sized H.kept "z" [group, head, channel, byte 3, d] _ (by shape))).trans (by norm_num)) (by cases finer <;> decide), u, v] at z2
  exact eq_of_small z2 (H.based.small ..) ((H.gated_le he _ _ _ (he.ok head) _ (he.ok channel)).trans (by norm_num))
theorem length_val : let ρ := request B L a s r (row B e); let τ := row B e - B.start L a s (row B e)
    ((holder B κ).number 35 59).val W e = Gate.length (Mamba.gain (W.weights i) ρ τ (e group)) (Mamba.gated finer (W.weights i) ρ τ (e group)) (e head) := by
  intro ρ τ
  obtain ⟨b, z⟩ := laid_at (H.length e he.ok)
  obtain ⟨b', z'⟩ := laid_at (H.norm _ (.tail _ (.tail _ (.head _))) e he.ok)
  obtain ⟨A, a0, a1, a2, -⟩ := root_lay b z (.inl ⟨rfl, rfl, by omega⟩)
  have l := Gate.length_le (G := Mamba.gain (W.weights i) ρ τ (e group)) (fun _ => gaining_le _) (H.gated_le he ρ τ) (he.ok head); have l0 := squares_nonneg (n := 64) (Mamba.gated finer (W.weights i) ρ τ (e group) (e head))
  have q := dvd_add a1 (H.squares e he.ok); have y := z' _ (.head _); have c := (spell_cut b' 0 94 35).1; have := b'.spell 0 94
  rw [squareRule, Ex.val_sub, sub_add_sub_cancel, Ex.val_sum, sum_congr rfl (g := fun c => (fun x => x * x) (Mamba.gated finer (W.weights i) ρ τ (e group) (e head) c)) fun c hc => by
    rw [Ex.val_mul, H.gated_val (he.update (Nat.le_of_lt_succ (mem_range.1 hc)))]; simp [ρ, τ]] at q
  obtain rfl := eq_of_near q (abs_le.2 (by omega)) (abs_le.2 ⟨le_trans (by norm_num) l0, l.1.le.trans (by norm_num)⟩)
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number, a2, sub_add_cancel, (H.gain_val he).1, channel_top, Nat.reduceAdd, Nat.reduceSub, Gate.length, near, ρ, τ] at y c l ⊢
  have := zero_of_le y (by omega) (by omega); omega
theorem multiplier_val : let ρ := request B L a s r (row B e); let τ := row B e - B.start L a s (row B e)
    (MambaRules.multiplier B κ finer).val W e = Gate.multiplier finer (Mamba.gain (W.weights i) ρ τ (e group)) (Mamba.gated finer (W.weights i) ρ τ (e group)) (e head) := by
  intro ρ τ
  obtain ⟨b1, z1⟩ := laid_at (H.norm _ (.head _) e he.ok)
  obtain ⟨b2, z2⟩ := laid_at (H.norm _ (.tail _ (.head _)) e he.ok)
  obtain ⟨b3, z3⟩ := laid_at (H.multiplier e he.ok)
  obtain ⟨A, a0, a1, a2, -⟩ := root_lay b1 z1 (.inr ⟨rfl, rfl, by omega⟩)
  have hG (h) : 0 ≤ Mamba.gain (W.weights i) ρ τ (e group) h ∧ Mamba.gain (W.weights i) ρ τ (e group) h ≤ _ := gaining_le _
  have l := (Gate.whole_le hG (H.gated_le he ρ τ)).1; have v : _ = Mamba.gain (W.weights i) ρ τ (e group) (e head) := (H.gain_val he).1
  rw [Ex.val_add, Ex.val_sum, sum_congr rfl (g := fun h => (fun x => x * x) (Gate.length (Mamba.gain (W.weights i) ρ τ (e group)) (Mamba.gated finer (W.weights i) ρ τ (e group)) h)) fun h hh => by
    rw [Ex.val_mul, H.length_val (he.update (Nat.le_of_lt_succ (mem_range.1 hh)))]; simp [ρ, τ]] at a1
  generalize Mamba.gain (W.weights i) ρ τ (e group) = G at *; generalize Mamba.gated finer (W.weights i) ρ τ (e group) = g at *
  have := squares_nonneg (n := head.top + 1) (Gate.length G g); have := b1.spell 0 63
  have := fits; simp only [H.least] at a1
  obtain rfl := eq_of_near a1 (abs_le.2 (by omega)) (abs_le.2 (by omega))
  have f := divide_forces b2 z2 (by cases finer <;> simp [Gate.unit]) (by simp only [Ex.val_add, Ex.val_one, Cell.val_number, abs_le]; omega)
  have y := z3 _ (.head _); have c := (spell_cut b3 0 95 45).1; have c' := (spell_cut b3 0 95 47).1; have := b3.spell 0 95; have k := Gate.factor_le finer g G
  have := mul_nonneg k.1 (hG (e head)).1; have := mul_le_mul k.2.le (hG (e head)).2 (hG _).1 (by norm_num)
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number, f, a2, sub_add_cancel, v, ← Gate.whole.eq_1, Gate.multiplier, MambaRules.multiplier, apply_ite (Ex.val W · e), Nat.reduceAdd, Nat.reduceSub] at y c c' ⊢
  have := zero_of_le y (by omega) (by omega); split <;> omega
theorem out_val : (stored B κ "mamba/gate/normed" channels).val W e = Mamba.out finer (W.weights i) (request B L a s r (row B e)) (row B e - B.start L a s (row B e)) (e group) (e head) (e channel) := by
  obtain ⟨b, z⟩ := laid_at (H.gate e he.ok)
  have m : |(MambaRules.multiplier B κ finer).val W e| ≤ 2 ^ 50 := by
    have b := (laid_at (H.multiplier e he.ok)).1; have := b.spell 45 50; have := b.spell 47 48
    unfold MambaRules.multiplier; split <;> simp only [Ex.val_add, Ex.val_one, Cell.val_number, abs_le] <;> omega
  rw [shifted_forces b (z _ (List.mem_append_left _ (.tail _ (.tail _ (.head _))))) (H.wholes he (.tail _ (.tail _ (.head _)))) (by
    rw [Ex.val_mul, H.gated_val he]; exact (abs_mul_le (H.gated_le he _ _ _ (he.ok head) _ (he.ok channel)) m).trans (by norm_num)) (by cases finer <;> decide) (by cases finer <;> decide),
    Ex.val_mul, H.gated_val he, H.multiplier_val he]; rfl
end Scene
/-- **The block's rules force its update.** -/
theorem forces (hB : B.broad) (has : Has B a s n) (based : Based (data B) W) (hL : Lays B L W) (K : Kept weights (W.weights i)) (X : Extra (W.weights i)) (hold : (rules B i S).Hold W)
    (own : (ownRules B i κ finer S ε).Hold W) (least : ∀ e, ε.val W e = Shape.least)
    (hx : Carries S B W a s n r) (he : In B a s n e) :
    (update B i κ finer).val W e = Mamba.update finer (W.weights i) (request B L a s r (row B e)) (row B e - B.start L a s (row B e)) (e d) := by
  have M {R} := hold.of_all (R := R); have N {R} := own.of_all (R := R)
  simp only [tabs, hashed, ownTabs, List.map, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp] at M N
  obtain ⟨m2, m3, m4, m5, m0, m9, m10, m11, -⟩ := M
  obtain ⟨m1, m6, m7, m8, m12, m13⟩ := N
  have H : Scene W B L i a s n S r finer κ ε := ⟨⟨⟨⟨⟨hB, has, based, hL, K, X, hx⟩, m1, m2, m9⟩, m3, m0, m4, m10⟩, fun e he => (m11 e he).zero _ (.head _), m5⟩, m6, fun e he => (m12 e he).zero _ (.head _), m7, m8, m13, least⟩
  refine sum_congr rfl fun g hg => sum_congr rfl fun h hh => ?_
  have p := (he.update (v := group) (Nat.le_of_lt_succ (mem_range.1 hg))).update (v := head) (Nat.le_of_lt_succ (mem_range.1 hh))
  rw [List.foldr_nil, val_times fun c hc => H.out_val (p.update hc)]; simp
end KL.Super.Hybrid.MambaRules
