-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridFillMamba.lean: a Mamba block's tables can always be filled. -/
import KL.HybridFillSteps
import KL.HybridScan
namespace KL.Super.Hybrid.MambaRules
open Super.MambaRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq
open Nemotron.Axis
open KL.Mamba (row_lt data_val known)
variable [Shape] {κ : ℕ} {ε : Ex} {W : World} {B : Batch} {i a s : ℕ} {e : Env} {S : Source} {r : ℕ → ℕ → ℕ → Row} {L : Starts} {finer : Bool}
namespace Ready
variable (H : Ready W B L i S r finer κ ε) (he : In B a s (32 * B.spans) e)
include H he
theorem marked : (marksTab B i).own.At W e := by
  have I := H.walked he; have y := (I.walks he.row (he.ok group) (he.ok head)).2.1; have x := (H.state_is he).2.1; have : B.spans ≤ 256 := (by have := H.ok.2.2.2.2; omega)
  have few : (more B = 0 ∧ min (more B) 1 = 0) ∧ B.spans ≤ 32 ∨ (more B ≠ 0 ∧ min (more B) 1 = 1) ∧ 32 < B.spans := (by have := more_is (B := B); omega); have q := row_lt I.wide he.ok
  simp only [← own_bits he, x] at y
  obtain ⟨-, -, -, -, -, -, -, -, c1, -, c2⟩ := data_val I.theirs
  have T (k) := H.tables 6 (by omega) (a := a) (s := s) (e := e) (marksAt B i (.on [edge]) (.num k)) [e group, e head, e edge, k] rfl (by simp [marksAt, heads, he.card, he.slot])
  have v (j k) : (marksAt B i (.on [edge]) (.on [mark])).bits W (Function.update e mark k) j = (marksAt B i (.on [edge]) (.num k)).bits W e j := by simp [marksAt, Cell.bits, heads]
  have p2 (c : min (more B) 1 = 1) (k) : (marksAt B i (.on [edge]) (.num k)).bits W e 0 = if k = _ then 1 else 0 := spell_one.symm.trans (c ▸ (T k).2.1 (by dsimp only; omega) (by rw [c]; dsimp only; omega))
  have p0 (k) : (marksAt B i (.on [edge]) (.num k)).bits W e (0 + min (more B) 1) = if k = _ then 1 else 0 := spell_one.symm.trans ((T k).2.2.1 (by dsimp only; omega) (by dsimp only; omega))
  have p1 (k) : (marksAt B i (.on [edge]) (.num k)).bits W e (0 + min (more B) 1 + 1) = if k = _ then 1 else 0 := spell_one.symm.trans ((T k).2.2.2.1 (by dsimp only; omega) (by dsimp only; omega))
  refine ⟨dvd_of ?_, List.forall_mem_cons.2 ⟨fun j _ => by simpa [Cell.bits, marksAt] using (T (e mark)).1 _ j j.lt_succ_self, List.forall_mem_map.2 fun k _ => (T k).1 _⟩, nofun⟩
  have ag : (age (more B) (own B i)).val W e = (honestAt w₀ ρ₀ τ₀ (e group) (e head)).age ∧ (length (more B) (own B i)).val W e = (honestAt w₀ ρ₀ τ₀ (e group) (e head)).length := by rw [← x]; simp [age, length, St.age, St.length, MambaRules.read]
  unfold marksTab; clear T x; dsimp only; generalize min (more B) 1 = n at *; generalize more B = m at *
  obtain ⟨⟨c, rfl⟩, few⟩ | ⟨⟨c, rfl⟩, few⟩ := few <;> [subst c; skip] <;> simp only [Nat.reduceAdd, forall_const] at p0 p1 p2
  all_goals
    try rw [if_neg c, if_neg c]
    simp only [if_true, Ex.val_zero, zero_add, List.forall_mem_cons, Ex.val_sub, Ex.val_sum, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Cell.val_plane, v, p0, p1, p2, ag, known, Ex.val_leaf, List.map, vals_cons, vals_nil, Ix.val_one, update_self, Ex.val_tie, val_var, val_num,
      c1 (e B.span) (by omega) (e pos) (he.ok pos), mark_top, Nat.reduceAdd, ← row.eq_1]
    rw [sum_congr rfl (f := fun k => W _ [k] * _) fun k hk => by rw [show W _ [k] = _ from c2 k (Nat.le_of_lt_succ (mem_range.1 hk))]]
    simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
    exact ⟨by split_ifs <;> omega, by split_ifs <;> omega, nofun⟩
theorem weighed : (weightRule B i).val W e = 0 := ((H.walked he).weight_val he).trans (sub_eq_zero.2 (H.stores 8 (by omega) [_, _, _] (by
  have := (walk_total (w₀ "floor" [e group, e head]) (Mamba.token w₀ ρ₀ (e group) (e head)) τ₀).2.1; rw [store, abs_le, Mamba.words]; omega)))
theorem windows : Windows W B L i a s (32 * B.spans) S (r a s) finer κ :=
  ⟨H.walked he, fun e h => (H.all (R := { zero := [weightRule B i] }) (fun he => ⟨dvd_of (List.forall_mem_singleton.2 (H.weighed he)), nofun, nofun⟩) e h).zero _ (.head _), H.all H.marked⟩
theorem sizes : ∀ h ≤ head.top, ∀ c ≤ 63, |Mamba.gated finer w₀ ρ₀ τ₀ (e group) h c| ≤ 2 ^ 55 - 1 := fun _ hh c _ => (Mamba.y_le finer ρ₀ τ₀ (H.base he).kept (he.ok group) hh (H.base he).extra c).2.2
theorem measured : (squareRule B κ).val W e = 0 ∧ ((lengthTab B κ).own.At W e ∧ ∀ R ∈ (norm B i κ finer ε).drop 2, R.At W e) ∧
    ((holder B κ).number 35 59).val W e = Gate.length (Mamba.gain w₀ ρ₀ τ₀ (e group)) (Mamba.gated finer w₀ ρ₀ τ₀ (e group)) (e head) := by
  obtain ⟨b, z⟩ := H.tables 8 (by omega) (lengths B κ) _ rfl (tok_at he _)
  obtain ⟨b', s1, -⟩ := H.tables 13 (by omega) (holder B κ) _ rfl (tok_at he _)
  have l := Gate.length_le (G := Mamba.gain w₀ ρ₀ τ₀ (e group)) (fun _ => gaining_le _) (H.sizes he) (he.ok head)
  have v := (H.held he 7 heads ((abs_of_nonneg (squares_nonneg _)).trans_le l.1.le)).1
  obtain ⟨z1, q, s3⟩ := root_of b z v (squares_nonneg _) l.2.1 (.inl ⟨rfl, rfl⟩)
  replace s1 : spell _ 0 94 = _ + _ := s1 (by dsimp only; omega) (by dsimp only; omega)
  refine ⟨(Ex.val_sub ..).trans (sub_eq_zero.2 (v.trans (sum_congr rfl fun c hc => ?_))), ⟨laid_of b (fun _ => s3 2) z1, List.forall_mem_singleton.2 (laid_of b' nofun (List.forall_mem_singleton.2 ?_))⟩,
    by rw [Cell.val_number, ← (spell_cut (b' 94) 0 94 35).1, s1]; rfl⟩
  · have h := he.update (v := channel) (Nat.le_of_lt_succ (mem_range.1 hc))
    have := (H.held h 5 channels (H.sizes h _ (h.ok head) _ (h.ok channel))).1
    exact ((congrArg₂ (· * ·) this this).trans (by simp [channels, store])).symm
  · simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_one, Ex.val_num, Cell.val_number, s1, q, (H.state_is he).2.2.1, sub_self]
theorem normed : let G := Mamba.gain w₀ ρ₀ τ₀ (e group); let g := Mamba.gated finer w₀ ρ₀ τ₀ (e group)
    (∀ R ∈ norm B i κ finer ε, R.At W e) ∧ (multiplierTab B i κ).own.At W e ∧ (multiplier B κ finer).val W e = Gate.multiplier finer G g (e head) := by
  intro G g
  obtain ⟨b1, s1⟩ := H.tables 9 (by omega) (roots B κ) _ rfl (tok_at he _)
  obtain ⟨b2, s2⟩ := H.tables 10 (by omega) (factors B κ) _ rfl (tok_at he _)
  obtain ⟨b3, s3, s4⟩ := H.tables 11 (by omega) (multipliers B κ) _ rfl (tok_at he _)
  have l : Gate.whole G g ≤ _ := (Gate.whole_le (fun _ => gaining_le _) (H.sizes he)).2
  have l' := (Gate.whole_is g G).1; have f := Gate.factor_le finer g G; have := Gate.unit_le finer; have u : 0 ≤ G (e head) ∧ G (e head) ≤ _ := gaining_le _
  obtain ⟨z1, q, s5⟩ := root_of (a := .sum head ((holder B κ).number 35 59 * (holder B κ).number 35 59) + ε) b1 s1 (congrArg₂ (· + ·) (sum_congr rfl fun h hh => by
    rw [Ex.val_mul, (H.measured (he.update (v := head) (Nat.le_of_lt_succ (mem_range.1 hh)))).2.2]; simp) (H.least e)) (add_nonneg (squares_nonneg _) (by have := Hybrid.fits; omega)) l (.inr ⟨rfl, rfl⟩)
  obtain ⟨z2, p⟩ := divide_of (n := .num (Gate.unit finer)) (d := (roots B κ).number 0 63 + 1) (D := Gate.whole G g) s2 rfl (by rw [Ex.val_add, Cell.val_number]; exact q) this.1 (by omega) l (by omega)
  replace s3 : spell _ 0 95 = _ / Gate.whole G g * G (e head) := s3 (mul_nonneg f.1 u.1) ((mul_le_mul f.2.le u.2 u.1 (by norm_num)).trans_lt (by norm_num))
  exact ⟨List.forall_mem_cons.2 ⟨laid_of b1 (fun _ => s5 1) z1, List.forall_mem_cons.2 ⟨laid_of b2 (fun _ => s2.2.2.2 1) z2, (H.measured he).2.1.2⟩⟩,
    laid_of b3 (fun _ => s4 1) (List.forall_mem_singleton.2 (by simp only [Ex.val_sub, Ex.val_mul, Cell.val_number, s3, p, (H.state_is he).2.2.1]; exact sub_self _)),
    by simp only [multiplier, Gate.multiplier, apply_ite (Ex.val W · e), Ex.val_add, Ex.val_one, Cell.val_number, ← s3, (spell_cut (b3 95) 0 95 45).1, (spell_cut (b3 95) 0 95 47).1]⟩
theorem gated : (gateTab B i κ finer S).own.At W e ∧ (promised B i).At W e ∧ (ownPromised B κ finer).At W e := by
  obtain ⟨b, s0, z⟩ := H.tables 7 (by omega) (entry B κ _ channels) _ rfl (tok_at he _)
  have I := H.windows he; have g := I.gate_val he; have l := abs_lt.1 (Mamba.x_fits τ₀ I.kept (he.ok group) (he.ok head) (ρ := ρ₀) (fun _ => H.short ..) (he.ok channel)).2
  have v3 := H.held he 3 channels (Mamba.y_le finer ρ₀ τ₀ I.kept (he.ok group) (he.ok head) I.extra _).2.1 (by split <;> omega)
  have v4 := H.held he 4 channels (A := 2 ^ if finer then 20 else 21) ((Silu.value_le (Silu.all_ok.2.2 finer) _).trans (by cases finer <;> decide)) (by split <;> omega)
  have v5 := (H.held he 5 channels (H.sizes he _ (he.ok head) _ (he.ok channel))).1; have v6 := H.held he 6 channels ((Mamba.out_le finer ρ₀ τ₀ I.kept (he.ok group) I.extra).2 _ (he.ok head) _ (he.ok channel)) (by split <;> omega)
  obtain ⟨z, s1, -⟩ := Silu.all_of (f := 30) (Silu.all_ok.2.2 finer) (by cases finer <;> exact ⟨l.1.le, l.2⟩) b z g.2 v4.1
  refine ⟨laid_of b nofun (List.forall_mem_append.2 ⟨?_, z⟩) ?_, ⟨nofun, nofun, ?_⟩, nofun, nofun, ?_⟩ <;> simp only [promised, ownPromised, List.map, List.forall_mem_cons]
  · exact ⟨shifted_of s0 g.1 v3.1, (Ex.val_sub ..).trans (sub_eq_zero.2 (v5.trans (congrArg₂ (· * ·) v3.1 v4.1).symm)), shifted_of (by cases finer <;> exact s1) (congrArg₂ (· * ·) v5 (H.normed he).2.2) v6.1, nofun⟩
  · exact ⟨v3.2 _ (by cases finer <;> decide), v4.2 _ (by cases finer <;> decide), v6.2 _ (by cases finer <;> decide), nofun⟩
  · exact ⟨(H.held he 1 states (Mamba.long_le ..)).2 _ (by norm_num), (H.held he 2 states (bc_le he)).2 _ le_rfl, nofun⟩
  exact ⟨(H.held he 0 channels (Mamba.x_le ..) (by split <;> omega)).2 _ (by cases finer <;> decide), v4.2 _ le_rfl, v3.2 _ le_rfl, v6.2 _ le_rfl, nofun⟩
theorem holds : (rules B i S).At W e ∧ (ownRules B i κ finer S ε).At W e := by
  have I := H.windows he; have h := he.ok; have m := H.measured he; have n := H.normed he
  refine ⟨.all ?_, .all ?_⟩ <;> simp only [tabs, ownTabs, hashed, List.map, List.forall_mem_cons, List.forall_mem_append]
  exacts [⟨⟨I.bc e h, I.step e h, I.gain e h, I.marks e h, I.weigh e h, nofun⟩, I.choices e h, I.state e h, ⟨dvd_of (by simp [H.weighed he]), nofun, nofun⟩, nofun⟩,
    ⟨⟨I.x e h, (H.gated he).1, m.2.1.1, n.2.1, nofun⟩, ⟨dvd_of (by simp [m.1]), nofun, nofun⟩, n.1⟩]
end Ready
theorem fill {w} (hB : B.broad) (L : Starts) (F : Kept weights w ∧ Extra w) (X : ℕ → ℕ → ℕ → Row) (short : ∀ a s t, Short (X a s t)) (apart : i ≠ κ) :
    Fills (fun n => KeyedAt i (tableKeys ++ storeKeys) n ∨ KeyedAt κ (tableKeys ++ storeKeys) n) fun W => Based (data B) W → Lays B L W → W.weights i = w → (∀ e, ε.val W e = Shape.least) →
      (∀ e, Ok e → Carries S B W (e B.card) (e B.slot) (32 * B.spans) (X (e B.card) (e B.slot))) →
      ((rules B i S).Hold W ∧ (ownRules B i κ finer S ε).Hold W) ∧ (promised B i).Hold W ∧ (ownPromised B κ finer).Hold W := by
  have f (j) := (fills_all (i := j) ((List.range 14).map fun k => (tableKeys.getD k "", fun | a :: s :: t :: l => table finer w (request B L a s (X a s) t) (t - B.start L a s t) (more B) t k l | _ => []))
    ((List.range 9).map fun k => (storeKeys.getD k "", fun | a :: s :: t :: l => store finer w (request B L a s (X a s) t) (t - B.start L a s t) k l | _ => 0))
    (by simp only [List.map_map, comp_def]; decide +kernel)).more (k' := tableKeys ++ storeKeys) (by simp only [List.map_map, comp_def]; decide +kernel)
  refine ((f i).and (f κ) fun _ p q => apart (p.1.symm.trans q.1)).imp ?_
  rintro W ⟨⟨T, U⟩, T', U'⟩ based hL rfl least hx
  have H : Ready W B L i S X finer κ ε := ⟨least, hB, short, fun he => he.card ▸ he.slot ▸ ⟨hB, ⟨he.ok _, he.ok _, le_rfl⟩, based, hL, F.1, F.2, hx _ he.ok⟩,
    fun k hk _ _ e t _ => by unfold tableAt; split <;> first | exact List.forall_mem_map.1 T _ (List.mem_range.2 hk) t e _ | exact List.forall_mem_map.1 T' _ (List.mem_range.2 hk) t e _,
    fun k hk _ _ _ _ => by unfold storeAt; split <;> first | exact List.forall_mem_map.1 U _ (List.mem_range.2 hk) (_ :: _ :: _ :: _) | exact List.forall_mem_map.1 U' _ (List.mem_range.2 hk) (_ :: _ :: _ :: _)⟩
  exact ⟨⟨H.all fun he => (H.holds he).1, H.all fun he => (H.holds he).2⟩, H.all fun he => (H.gated he).2.1, H.all fun he => (H.gated he).2.2⟩
end KL.Super.Hybrid.MambaRules
