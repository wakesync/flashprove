-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaGate.lean: the gate's rules force the block's update. After HybridMambaTop. -/
import KL.ReachMambaScan
namespace KL.Reach.MambaRules
open Super
open Super.MambaRules hiding Extra weights
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq earlier In Has val_times
open Nemotron.Axis hiding d group head
open Super.Hybrid (Shape Source d group head)
open Super.Hybrid.MambaRules (weights Extra)
variable [Shape] [Deal] {κ i g γ ρ N n : ℕ} {ε : Ex} {W : World} {e : Env} {S : Source} {r : ℕ → Row} {finer : Bool} {w : Layer}
structure Scene (W i g ρ N r w γ finer κ ε) : Prop extends Windows W i g ρ N r w γ finer κ where
  (gate : (gateTab i κ finer).own.Hold W) (squares : ∀ e, Ok e → prime ∣ (squareRule κ).val W e) (length : (lengthTab κ).own.Hold W) (multiplier : (multiplierTab i κ).own.Hold W)
  (norm : ∀ R ∈ norm i κ finer ε, R.Hold W) (least : ∀ e, ε.val W e = Shape.least)
namespace Scene
variable (H : Scene W i g ρ N r w γ finer κ ε) (he : In g ρ N e)
include H he
theorem wholes {k n} (hk : (k, n) ∈ [("mamba/gate/y", 88), ("mamba/gate/silu", 88), ("mamba/gate/normed", if finer then 88 else 84)]) : |(stored room κ k channels).val W e| ≤ 2 ^ n :=
  abs_le.2 ((H.gate e he.ok).within _ (List.mem_map_of_mem hk))
omit he in
theorem gated_le (τ) : ∀ h ≤ head.top, ∀ c ≤ 63, |Hybrid.Far.Mamba.gated finer w r τ γ h c| ≤ 2 ^ 55 - 1 := fun _ hh c _ => (Hybrid.Far.Mamba.y_le finer r τ H.kept H.live hh H.extra c).2.2
theorem gated_val : (stored room κ "mamba/gate/sums" channels).val W e = Hybrid.Far.Mamba.gated finer w r (tick e) γ (e head) (e channel) := by
  obtain ⟨b, z⟩ := laid_at (H.gate e he.ok)
  obtain ⟨u, v⟩ := H.gate_val he
  have := H.live; have := he.ok head; have := he.ok channel
  simp only [List.forall_mem_append, List.forall_mem_cons] at z
  obtain ⟨⟨z1, z2, -⟩, z3⟩ := z
  rw [Ex.val_sub, Ex.val_mul, shifted_forces b z1 (H.wholes he (.head _)) (u ▸ (Hybrid.Far.Mamba.y_le finer _ _ H.kept H.live (he.ok head) H.extra _).1.trans (by split <;> norm_num)) (by omega) (by split <;> omega),
    Silu.forces (Silu.all_ok.2.2 finer) b z3 (H.wholes he (.tail _ (.head _)))
    (v ▸ (abs_mul_le (sized H.kept "z_scale" [group, head, channel] 64 (by shape)) (Hybrid.onStream_le fun c hc j hj => sized H.kept "z" [group, head, channel, byte 3, d] _ (by shape))).trans (by norm_num)) (by cases finer <;> decide), u, v] at z2
  exact eq_of_small z2 (H.based.small ..) ((H.gated_le _ _ (he.ok head) _ (he.ok channel)).trans (by norm_num))
theorem length_val : let τ := tick e
    ((holder κ).number 35 59).val W e = Gate.length (Hybrid.Far.Mamba.gain w r τ γ) (Hybrid.Far.Mamba.gated finer w r τ γ) (e head) := by
  intro τ
  obtain ⟨b, z⟩ := laid_at (H.length e he.ok)
  obtain ⟨b', z'⟩ := laid_at (H.norm _ (.tail _ (.tail _ (.head _))) e he.ok)
  obtain ⟨A, a0, a1, a2, -⟩ := root_lay b z (.inl ⟨rfl, rfl, by omega⟩)
  have l := Hybrid.Gate.length_le (G := Hybrid.Far.Mamba.gain w r τ γ) (fun _ => gaining_le _) (H.gated_le τ) (he.ok head); have l0 := squares_nonneg (n := 64) (Hybrid.Far.Mamba.gated finer w r τ γ (e head))
  have q := dvd_add a1 (H.squares e he.ok); have y := z' _ (.head _); have c := (spell_cut b' 0 94 35).1; have := b'.spell 0 94
  rw [squareRule, Ex.val_sub, sub_add_sub_cancel, Ex.val_sum, sum_congr rfl (g := fun c => (fun x => x * x) (Hybrid.Far.Mamba.gated finer w r τ γ (e head) c)) fun c hc => by
    rw [Ex.val_mul, H.gated_val (he.update (Nat.le_of_lt_succ (mem_range.1 hc)))]; simp [τ]] at q
  obtain rfl := eq_of_near q (abs_le.2 (by omega)) (abs_le.2 ⟨le_trans (by norm_num) l0, l.1.le.trans (by norm_num)⟩)
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number, a2, sub_add_cancel, (H.gain_val he).1, channel_top, Nat.reduceAdd, Nat.reduceSub, Gate.length, near, τ] at y c l ⊢
  have := zero_of_le y (by omega) (by omega); omega
theorem multiplier_val : let τ := tick e
    (MambaRules.multiplier κ finer).val W e = Hybrid.Gate.multiplier finer (Hybrid.Far.Mamba.gain w r τ γ) (Hybrid.Far.Mamba.gated finer w r τ γ) (e head) := by
  intro τ
  obtain ⟨b1, z1⟩ := laid_at (H.norm _ (.head _) e he.ok)
  obtain ⟨b2, z2⟩ := laid_at (H.norm _ (.tail _ (.head _)) e he.ok)
  obtain ⟨b3, z3⟩ := laid_at (H.multiplier e he.ok)
  obtain ⟨A, a0, a1, a2, -⟩ := root_lay b1 z1 (.inr ⟨rfl, rfl, by omega⟩)
  have hG (h) : 0 ≤ Hybrid.Far.Mamba.gain w r τ γ h ∧ Hybrid.Far.Mamba.gain w r τ γ h ≤ _ := gaining_le _
  have l := (Hybrid.Gate.whole_le hG (H.gated_le τ)).1; have v : _ = Hybrid.Far.Mamba.gain w r τ γ (e head) := (H.gain_val he).1
  rw [Ex.val_add, Ex.val_sum, sum_congr rfl (g := fun h => (fun x => x * x) (Gate.length (Hybrid.Far.Mamba.gain w r τ γ) (Hybrid.Far.Mamba.gated finer w r τ γ) h)) fun h hh => by
    rw [Ex.val_mul, H.length_val (he.update (Nat.le_of_lt_succ (mem_range.1 hh)))]; simp [τ]] at a1
  generalize Hybrid.Far.Mamba.gain w r τ γ = G at *; generalize Hybrid.Far.Mamba.gated finer w r τ γ = g at *
  have := squares_nonneg (n := head.top + 1) (Gate.length G g); have := b1.spell 0 63
  have := Hybrid.fits; simp only [H.least] at a1
  obtain rfl := eq_of_near a1 (abs_le.2 (by omega)) (abs_le.2 (by omega))
  have f := divide_forces b2 z2 (by cases finer <;> simp [Gate.unit]) (by simp only [Ex.val_add, Ex.val_one, Cell.val_number, abs_le]; omega)
  have y := z3 _ (.head _); have c := (spell_cut b3 0 95 45).1; have c' := (spell_cut b3 0 95 47).1; have := b3.spell 0 95; have k := Hybrid.Gate.factor_le finer g G
  have := mul_nonneg k.1 (hG (e head)).1; have := mul_le_mul k.2.le (hG (e head)).2 (hG _).1 (by norm_num)
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number, f, a2, sub_add_cancel, v, ← Hybrid.Gate.whole.eq_1, Hybrid.Gate.multiplier, MambaRules.multiplier, apply_ite (Ex.val W · e), Nat.reduceAdd, Nat.reduceSub] at y c c' ⊢
  have := zero_of_le y (by omega) (by omega); split <;> omega
theorem out_val : (stored room κ "mamba/gate/normed" channels).val W e = Hybrid.Far.Mamba.out finer w r (tick e) γ (e head) (e channel) := by
  obtain ⟨b, z⟩ := laid_at (H.gate e he.ok)
  have m : |(MambaRules.multiplier κ finer).val W e| ≤ 2 ^ 50 := by
    have b := (laid_at (H.multiplier e he.ok)).1; have := b.spell 45 50; have := b.spell 47 48
    unfold MambaRules.multiplier; split <;> simp only [Ex.val_add, Ex.val_one, Cell.val_number, abs_le] <;> omega
  rw [shifted_forces b (z _ (List.mem_append_left _ (.tail _ (.tail _ (.head _))))) (H.wholes he (.tail _ (.tail _ (.head _)))) (by
    rw [Ex.val_mul, H.gated_val he]; exact (abs_mul_le (H.gated_le _ _ (he.ok head) _ (he.ok channel)) m).trans (by norm_num)) (by cases finer <;> decide) (by cases finer <;> decide),
    Ex.val_mul, H.gated_val he, H.multiplier_val he]; rfl
end Scene
/-- A token's seat, seen from the card of group g. -/
theorem home_val (ok : Deal.ok) (he : Ok e) (few : group.top ≤ 7) : (backRule κ).val W e = (stored room κ "mamba/back" [group, head, channel]).val W e -
    W (cell κ "mamba/gate/normed") (spot (e group) (start (Deal.request (e room.card)) + clock e) [e head, e channel]) := by
  have p := place he; have c := (counts ok).1 _ p.1 _ p.2.1; have : e group ≤ 7 := (he _).trans few
  have t : start (Deal.request (e room.card)) + clock e = 8192 * counted (e room.card) (e room.slot) + row room e := by unfold start clock Deal.time counted; ring
  rw [backRule, Ex.val_sub, t, spot, show (8192 * counted (e room.card) (e room.slot) + row room e) / 8192 = counted (e room.card) (e room.slot) by omega,
    show (8192 * counted (e room.card) (e room.slot) + row room e) % 8192 = row room e by omega, c.2.1, c.2.2]
  simp [Nat.lt_succ_of_le this, Nat.lt_succ_of_le p.1, Ix.val, row, ite_and]
/-- **The block's rules force its update.** -/
theorem forces (ok : Deal.ok) (few : group.top ≤ 7) (based : Based data W) (K : Hybrid.Kept weights (W.weights i)) (X : Extra (W.weights i)) (hold : (rules i S).Hold W)
    (own : (ownRules i κ finer ε).Hold W) (least : ∀ e, ε.val W e = Shape.least) (hx : Carried S W ρ n r) (he : At ρ n e) :
    (update i κ finer).val W e = Hybrid.Far.Mamba.update finer (W.weights i) r (clock e) (e d) := by
  have M {R} := hold.of_all (R := R); have O {R} := own.of_all (R := R)
  simp only [tabs, hashed, ownTabs, ownOthers, List.map, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp] at M O
  obtain ⟨m2, m3, m4, m5, m0, m9, m10, m11, mx, -⟩ := M
  obtain ⟨m1, m6, m7, m8, m12, m13⟩ := O
  refine sum_congr rfl fun g hg => sum_congr rfl fun h hh => ?_
  have hg := Nat.le_of_lt_succ (mem_range.1 hg); have hh := Nat.le_of_lt_succ (mem_range.1 hh)
  have has : Has g ρ (min n (8192 * Deal.n)) := ⟨ok, hg.trans few, he.request ▸ Deal.request_lt ok (place he.ok).1, min_le_right ..⟩
  have sees : Sees W i g (W.weights i) g := fun _ _ => if_pos hg
  have x {copy name u v} (m : across i S copy name [u, v] ∈ crossing i S) (hu : 4 ≤ u.name ∧ u.name < v.name ∧ v.name < 210) (hf : ∀ x ∈ [u, v], x.name ≠ 8 ∧ x.name ≠ 6 ∧ x.name ≠ 28)
      (s : ∀ a ≤ u.top, ∀ b ≤ v.top, ∀ c ≤ 2, ∀ j ≤ d.top, |W.weights i name ([g, a, b] ++ [c] ++ [j])| ≤ 2 ^ 7) : Crossed W i g ρ (min n (8192 * Deal.n)) r (W.weights i) g copy name [u, v] := by
    rintro t ht _ (_ | ⟨ha, _ | ⟨hb, _ | _⟩⟩)
    exact has.index2 u v (P := fun t a b => W _ (spot g (start ρ + t) [a, b]) = Hybrid.onStream (r t) _ [g, a, b]) (fun e he => eq_of_small (sees.across ok he (min_le_left ..) hx copy name hf ▸ (mx e he.ok).zero _ m) (based.small ..)
      ((Hybrid.onStream_le (s _ (he.ok u) _ (he.ok v))).trans (by norm_num))) hu t ht _ ha _ hb
  have H : Scene W i g ρ (min n (8192 * Deal.n)) r (W.weights i) g finer κ ε := ⟨⟨⟨⟨⟨has, based, sees, hg, K, X, x (.head _) (by simp) (by simp) fun _ _ _ _ _ _ _ _ => sized K "x" [group, head, channel, byte 3, d] _ (by shape),
      x (.tail _ (.head _)) (by simp) (by simp) fun _ _ _ _ _ _ _ _ => sized K "bc" [group, side, state, byte 3, d] _ (by shape), x (.tail _ (.tail _ (.head _))) (by simp) (by simp) fun _ _ _ _ _ _ _ _ => sized K "z" [group, head, channel, byte 3, d] _ (by shape), by
        rintro t ht _ (_ | ⟨ha, _ | _⟩)
        exact has.index1 head (P := fun t a => W _ (spot g (start ρ + t) [a]) = Hybrid.onStream (r t) _ [g, a]) (fun e he => eq_of_small (sees.across ok he (min_le_left ..) hx _ _ (fs := [head]) ▸ (mx e he.ok).zero _ (.tail _ (.tail _ (.tail _ (.head _))))) (based.small ..)
          ((Hybrid.onStream_le fun _ _ _ _ => have := he.ok head; sized K "step" [group, head, byte 3, d] _ (by shape)).trans (by norm_num))) (by simp) t ht _ ha⟩,
    m1, m2, m9⟩, m3, m0, m4, m10⟩, fun e he => (m11 e he).zero, m5⟩, m6, fun e he => (m12 e he).zero _ (.head _), m7, m8, m13, least⟩
  have out := has.index2 head channel (P := fun t h c => W (cell κ "mamba/gate/normed") (spot g (start ρ + t) [h, c]) = Hybrid.Far.Mamba.out finer (W.weights i) r t g h c) fun e he => (H.stored_val he _ _ [head, channel]).symm.trans (H.out_val he)
  have p := (he.update (v := group) hg).update (v := head) hh
  rw [List.foldr_nil, val_times (X := Hybrid.Far.Mamba.out finer (W.weights i) r (clock e) g h) fun c hc => ?_]; · simp
  have q := p.update (v := channel) hc; have z := (m12 _ q.ok).zero _ (.tail _ (.head _))
  rw [home_val ok q.ok few, q.request, clock_update (by simp), clock_update (by simp), clock_update (by simp)] at z
  simp only [update_self, update_other, group_name, head_name, channel_name, Hybrid.group_name, Hybrid.head_name, ne_eq, Nat.reduceEqDiff, not_false_eq_true, out _ (lt_min he.row (clock_lt ok he.ok).1) h hh c hc] at z
  exact eq_of_small z (based.small ..) (((Hybrid.Far.Mamba.out_le finer r _ K hg X).2 h hh c hc).trans (by split <;> norm_num))
end KL.Reach.MambaRules
