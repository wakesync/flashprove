-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ExactChart.lean: copies of a table's rules, and the reference of a table with exact rules. -/
import KL.ExactKit
import KL.More
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function
/-- A copied rule is the rule at the place that is picked, on the copy's place. -/
theorem copied_val {F : Type} [CommRing F] {σ : Leaves F} {ρ : Coins F} {t : Table} {hd : Head} {C d n rule} {e : Env} (he : Ok e) (hn' : n ≤ d.top) (apart : (d :: t.ps).Nodup) (hn : names rule = [])
    (hm : ∀ j < volume (tops t.ps), hd.val σ ρ [n, j] = if j = (radix t.ps).val e then 1 else 0)
    (h : ∀ u ∈ rule, (∀ v ∈ t.ps, v ∉ u.bound) ∧ d ∉ u.bound ∧ d ∉ u.vars ∧ ∀ f ∈ u.fs, ∀ i ∈ t.T :: t.inner, f.1 ≠ .power i) :
    sumT σ (update e d n) (t.copied (hd, [var d, radix t.ps]) C d rule) ρ = sumT (fun j => if j ∈ t.T :: t.inner then fun l => σ (reidBy C j) (n :: l.tail) else σ j) e rule 0 := by
  refine sumT_map _ _ fun u hu => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h u hu
  rw [List.nodup_cons] at apart
  rw [u.congr (e' := update e d n) (ρ' := ρ) (fun _ _ => rfl) (fun k hk => absurd hk (not_named (by simp [hn]) hu))
    fun v hv => (update_of_ne (ne_of_mem_of_not_mem (Term.mem_free.1 hv).1 h3) _ _).symm]
  refine congrArg (HMul.hMul (u.coef : F)) ?_
  simp only [sumOver_append, prodF_cons_fun]
  have same : (radix t.ps).val (update e d n) = (radix t.ps).val e := Aff.val_update _ (by simpa using apart.1) _
  have out (f) (x : Env) := sumOver_mul_left u.bound (fun e => hd.val σ ρ ([var d, radix t.ps].map (Aff.val e))) f x fun e' he' =>
    congrArg _ (List.map_congr_left fun a ha => a.congr fun v y => he' v (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl; exacts [List.mem_singleton.1 y ▸ h2, h1 v (by simpa using y)]))
  rw [sumOver_single apart.2 (he.update hn') fun e' he' off ⟨v, hv, ne⟩ => by
    rw [out]; simp [off d apart.1, hm _ (radix_lt he' _), show (radix t.ps).val e' ≠ (radix t.ps).val e from fun x => ne (radix_inj he' (he.update hn') (x.trans same.symm) v hv)], out]
  simp only [List.map_cons, List.map_nil, val_var, update_self, same, hm _ (radix_lt he _), if_true, one_mul]
  refine sumOver_ext _ _ fun e' he' => ?_
  simp only [prodF, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
  by_cases hT : ∃ i ∈ t.T :: t.inner, f.1 = .leaf i
  · rw [comp_apply, if_pos hT]
    obtain ⟨i, hi, hT⟩ := hT
    simp [hT, he' d h2, if_pos hi, Head.reid, -List.mem_cons]
  · simp only [comp_apply, if_neg hT]
    refine f.1.congr (fun i hi => (if_neg fun a => ?_).symm) (fun _ _ => rfl) _
    have := h4 f hf i a
    have := fun b => hT ⟨i, a, b⟩
    clear hT h h4
    cases hf : f.1 <;> simp_all [Head.ids]
theorem copied_plain {t : Table} {hd : Head} {as C d ts} (h : hd.names = []) (h' : names ts = []) {c} : c ∉ names (t.copied (hd, as) C d ts) := fun x => by
  obtain ⟨_, a, f, g, y⟩ := mem_names.1 x
  obtain ⟨u, b, rfl⟩ := List.mem_map.1 a
  rcases List.mem_cons.1 g with rfl | g'
  · rw [h] at y; cases y
  obtain ⟨f, g'', rfl⟩ := List.mem_map.1 g'
  have : c ∈ names ts := mem_names.2 ⟨u, b, f, g'', by split at y; (revert y; cases f.1 <;> exact id); exact y⟩
  rw [h'] at this; cases this
theorem fit_val {F : Type} [CommRing F] {σ τ : Leaves F} {t : Chart} {hd : Head} {own s n d ok ts T inner k} {e : Env} (fit : t.fit own s n d ok ts) (he : Ok e) (hk : k ≤ d.top) (apart : (d :: t.ps).Nodup)
    (hm : ∀ j, hd.val σ 0 [k, j] = if j = (radix t.ps).val e then 1 else 0) (sub : ∀ i ∈ T :: inner, i / s ∈ t.T :: own) (out : ∀ i, i / s ∉ t.T :: own → i / s < n → σ i = τ i)
    (mine : ∀ i as e, Ok e → i / s ∈ t.T :: own → ok i as → i ∈ T :: inner ∧ σ i (k :: (as.map (Aff.val e)).tail) = τ i (as.map (Aff.val e))) :
    sumT σ (update e d k) (Table.copied ⟨T, t.ps, [], [], [], {}, inner⟩ (hd, [var d, radix t.ps]) [] d ts) 0 = sumT τ e ts 0 := by
  obtain ⟨a, b⟩ := of_decide_eq_true fit
  refine (copied_val (t := ⟨T, t.ps, [], [], [], {}, inner⟩) he hk apart a (fun j _ => hm j) fun u hu => ⟨fun v x => (b u hu).1 v (.tail _ x), (b u hu).1 d (.head _), (b u hu).2.1, fun f g j x y => ?_⟩).trans ?_
  · have := (b u hu).2.2 f g j (by simp [y, Head.ids])
    rw [if_pos (sub j x), y] at this; cases this.1
  refine congrArg List.sum (List.map_congr_left fun u hu => congrArg _ (sumOver_congr _ he fun e₁ ok _ => congrArg List.prod (List.map_congr_left fun f g => ?_)))
  by_cases y : ∃ j ∈ f.1.ids, j / s ∈ t.T :: own
  · obtain ⟨j, y, z⟩ := y
    have := (b u hu).2.2 f g j y
    rw [if_pos z] at this
    obtain ⟨x, w⟩ := mine j f.2 e₁ ok z this.2
    rw [this.1, Head.val, Head.val, if_pos x]; exact w
  · refine f.1.congr (fun j z => ?_) (fun _ _ => rfl) _
    have no : j / s ∉ t.T :: own := fun w => y ⟨j, z, w⟩
    have := (b u hu).2.2 f g j z
    rw [if_neg no] at this
    rw [if_neg (mt (sub j) no), out j no this]
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {facts : List Fact} {q : Option ℕ} {t : Chart}
theorem ints_wide (r : ℕ → ℕ) : ints σ (2⁻¹ : ℚ) ∘ wide r = ints (σ ∘ r) 2⁻¹ := funext fun i => by
  have := view_at (r (i / 8)) (Nat.mod_lt i (show 0 < 8 by decide))
  unfold ints wide; simp only [comp_apply, this]
theorem best_strict {i x} (h : t.meets σ true i x) : t.meets σ true i (t.best σ i) := by
  unfold Chart.best; rw [dif_pos ⟨x, h⟩]; exact Exists.choose_spec (p := t.meets σ true i) _
theorem best_meets {b i x} (h : t.meets σ b i x) : ∃ s, t.meets σ s i (t.best σ i) := by
  unfold Chart.best; split_ifs with a c
  exacts [⟨_, a.choose_spec⟩, ⟨_, c.choose_spec⟩, by cases b; exacts [absurd ⟨x, h⟩ c, absurd ⟨x, h⟩ a]]
theorem listed_at {outer more : List ℕ} {j} (h : j < outer.length) : σ ((outer ++ more).getD j 0) = listed σ outer j := by simp [listed, List.getElem?_append_left h, h]
theorem own_views {own : List ℕ} {T i} (h : i ∈ 8 * T :: own.flatMap fun i => [8 * i, 8 * i + 2]) : i / 8 ∈ T :: own := by
  simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | ⟨j, m, rfl | rfl⟩
  exacts [.inl (by omega), .inr (by simpa), .inr (by rwa [(view_at j (show 2 < 8 by decide)).1])]
/-- A copy that keeps the copied rules meets them at the place that is picked. -/
theorem copy_meets {b outer more M d k i} (fits : t.fits b outer.length d) (h : (t.copies b ((outer ++ more).getD · 0) M d).Holds G σ ρ now) (hk : k ≤ d.top)
    (hot : ∀ j, (M.elim (.tie 0) .leaf : Head).val (σ <| (outer ++ more).getD · 0) 0 [k, j] = if j = i then 1 else 0) : t.meets (listed σ outer) b i fun l => σ ((outer ++ more).getD t.T 0) (k :: l) := by
  obtain ⟨apart, f1, f2⟩ := of_decide_eq_true fits
  obtain ⟨h1, h2⟩ := h
  simp only [Chart.copies, List.forall_mem_map] at h1 h2
  refine ⟨fun j => if j ∈ t.T :: t.inner then fun l => σ ((outer ++ more).getD j 0) (k :: l.tail) else listed σ outer j, if_pos (.head _), fun j x => if_neg x, fun e he hp => ⟨fun r m => ?_, fun r m => ?_⟩⟩
  · rw [← fit_val (σ := (σ <| (outer ++ more).getD · 0)) (T := t.T) (inner := t.inner) (f1 r m) he hk apart (hp ▸ hot) (by simp only [Nat.div_one]; exact fun _ => id)
      (fun j x y => by rw [Nat.div_one] at x y; exact (listed_at y).trans (if_neg x).symm) fun j _ _ _ x _ => by rw [Nat.div_one] at x; exact ⟨x, by rw [if_pos x]⟩]
    have := h1 r m _ (he.update hk) ρ (.refl _ _)
    rw [cube_nil, sumT_reid] at this
    exact Eq.trans (sumT_congr _ (fun _ _ => rfl) (fun c x => absurd x (copied_plain (by cases M <;> rfl) (of_decide_eq_true (f1 r m)).1)) fun _ _ _ _ => rfl) this
  · have := h2 r m _ (he.update hk)
    unfold Extent.Met at this ⊢
    rwa [Chart.copied, sumT_reid, ints_wide, fit_val (f2 r m) he hk apart (fun j => ?_) (fun _ => own_views) (fun j x y => ?_) fun j as e _ x y => ?_] at this
    · have := hot j
      cases M
      · simp only [Option.elim, Head.val_tie] at this ⊢; rw [hp]; split_ifs at this ⊢ <;> simp_all
      · simp only [Option.elim, Head.val, ints_int, comp_apply, hp] at this ⊢; rw [this]; split <;> simp [least_one]
    · exact ints_congr _ (is := [j]) (fun i a => List.mem_singleton.1 (under_sub a) ▸ (listed_at y).trans (if_neg x).symm) j (.head _)
    · rcases of_decide_eq_true y with y | ⟨y, z, w⟩
      · refine ⟨?_, by simp only [ints, y, if_pos x, comp_apply]⟩
        rcases List.mem_cons.1 x with x | x
        exacts [List.mem_cons.2 (.inl (by omega)), .tail _ (List.mem_flatMap.2 ⟨_, x, List.mem_cons.2 (.inl (by omega))⟩)]
      · refine ⟨.tail _ (List.mem_flatMap.2 ⟨_, z, .tail _ (List.mem_singleton.2 (by omega))⟩), ?_⟩
        obtain _ | ⟨_, _ | ⟨_, _ | _⟩⟩ := as <;> try simp at w
        simp only [ints, y, if_pos x, comp_apply, limbed, List.map_cons, List.tail_cons, List.dropLast_cons_cons, List.getLastD_cons, List.cons_append]
theorem place_env {ps : List Var} (nd : ps.Nodup) {i} (hi : i < volume (tops ps)) {e} (he : Ok e) : ∃ e', Ok e' ∧ (radix ps).val e' = i ∧ ∀ v ∉ ps, e' v = e v := by
  obtain ⟨k, hk, e1⟩ := flat_onto (shape := tops ps) (i := i) hi
  obtain ⟨e', he', rfl, same⟩ := In.exists_env nd hk he
  exact ⟨e', he', (val_radix ..).trans e1, same⟩
theorem nought_sound {back ts} : Sound G σ ρ now ((Exact.nought back ts).apply facts q) := sound_when fun h => by
  have : (Debt.late none ⟨[], 0, [], ts⟩).Holds G σ ↔ (Debt.ranged ⟨ts, 0, 0, true⟩).Holds G σ :=
    (imp_iff_right nofun).trans ((on_plain rfl h).trans (forall₂_congr fun e _ => ⟨fun x => ⟨x.ge, .inr ⟨rfl, x⟩⟩, fun x => x.2.elim (fun y => absurd x.1 y.not_ge) (·.2)⟩))
  cases back
  exacts [fun x => ⟨nofun, List.forall_mem_singleton.2 (this.1 (x.2 _ (.head _)))⟩, fun x => ⟨nofun, List.forall_mem_singleton.2 (this.2 (x.2 _ (.head _)))⟩]
theorem holds_exactly {ts} (h : names ts = []) : (exactly ⟨[], ts⟩).Holds G σ ↔ ∀ e, Ok e → sumT (ints σ (2⁻¹ : ℚ)) e ts 0 = 0 := (imp_iff_right nofun).trans (on_plain rfl h)
theorem of_exactly {ts} (h : (exactly ⟨[], ts⟩).Holds G σ) {e} (he : Ok e) : sumT (ints σ (2⁻¹ : ℚ)) e ts 0 = 0 := h nofun e he 0 nofun
theorem le_sumOver {f : Env → ℚ} (h : ∀ e, 0 ≤ f e) : ∀ vs e, Ok e → 0 ≤ sumOver vs f e ∧ f e ≤ sumOver vs f e
  | [], e, _ => ⟨h e, le_rfl⟩
  | v :: vs, e, he => by
    have pos i (hi : i ∈ range (v.top + 1)) := (le_sumOver h vs _ (he.update (Nat.le_of_lt_succ (mem_range.1 hi)))).1
    exact ⟨sum_nonneg pos, (le_sumOver h vs e he).2.trans (by simpa only [update_eq_self, sumOver] using single_le_sum pos (mem_range.2 (he.lt v)))⟩
theorem squares_sound {rest fs vs R given defs} : Sound G σ ρ now ((Exact.squares rest fs vs R given defs).apply facts q) := sound_when fun ⟨_, h2⟩ ⟨_, h⟩ => by
  simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, hold_debts] at h
  refine ⟨nofun, List.forall_mem_singleton.2 fun e he => ?_⟩
  obtain ⟨s, a, b⟩ := (Option.any_eq_true _ _).1 h2
  obtain ⟨n, lo, -, val⟩ := spanOf_has h.2.2 (sized_of h.2.2 fun d m => h.2.1 d m nofun) (ρ := 0) a he
  have zero := of_exactly h.1 he
  rw [sumT_cons, Term.val, Int.cast_one, one_mul, prodF_append_fun] at zero
  have le := (le_sumOver (fun e => mul_self_nonneg (prodF (ints σ (2⁻¹ : ℚ)) 0 fs e)) vs e he).2
  have : ((-(R ^ 2 * 2 ^ _) : ℤ) : ℚ) ≤ n := Int.cast_le.2 ((of_decide_eq_true b).trans lo)
  rw [← val] at this
  push_cast at this
  rw [← neg_mul, mul_le_mul_iff_left₀ (by positivity)] at this
  have := abs_le_of_sq_le_sq' (a := prodF (ints σ (2⁻¹ : ℚ)) 0 fs e) (b := R) (by dsimp only at zero; linarith) (by positivity)
  simpa [Extent.Met, ← le_iff_lt_or_eq] using this
theorem restate_sound {x ts d ds ps n} : Sound G σ ρ now ((Exact.restate x ts d ds ps n).apply facts q) := sound_when fun ⟨_, h1, h2, h3, h4, h5, h6⟩ ⟨_, h⟩ => by
  refine ⟨nofun, List.forall_mem_singleton.2 fun e he => ?_⟩
  rw [List.nodup_cons] at h1
  obtain ⟨e', he', hp, same⟩ := place_env h1.2 ((he d).trans_lt h2) he
  have zero := of_exactly (h _ (.tail _ (.head _))) he'
  rw [sumT_map (σ' := ints σ 2⁻¹) (e' := e') (ρ' := 0) _ _ fun t m => by rw [t.val_times' _ _ (by simpa using h4 t m)]; simp [hp, same d h1.1], sumT_append, sumT_neg, sumT_inst _ h6,
    add_neg_eq_zero, sumT_congr (e' := e) _ (fun _ _ => rfl) (fun _ _ => rfl) fun t m v y => same v fun z => h3 t m v z (Term.mem_free.1 y).1] at zero
  have := h _ (.head _) _ (subBy_ok h5 he')
  unfold Extent.Met at this ⊢
  rwa [zero]
theorem closed_plain {params ts} (h : closedIn 0 params [] ts) : names ts = [] := List.eq_nil_iff_forall_not_mem.2 fun k m => by simpa using h.1 k m
theorem whole_in {x : Extent} {g} (h : (spanOf [] [] g x.terms).isSome) {e} (m : x.Met σ e) (he : Ok e) : ∃ n : ℤ, x.lo * 2 ^ g ≤ n ∧ n ≤ x.hi * 2 ^ g ∧ sumT (ints σ (2⁻¹ : ℚ)) e x.terms 0 * 2 ^ g = n := by
  obtain ⟨s, h⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨n, -, -, val⟩ := spanOf_has (σ := σ) (List.forall_mem_nil _) (List.forall_mem_nil _) (ρ := 0) h he
  refine ⟨n, ?_, ?_, val⟩ <;> rw [← Int.cast_le (R := ℚ), ← val] <;> push_cast <;> gcongr
  exacts [m.1, m.2.elim le_of_lt (·.2.le)]
theorem reached_sound {ts lo hi given ranges defs} : Sound G σ ρ now ((Exact.reached ts lo hi given ranges defs).apply facts q) := sound_when fun ⟨h1, h2⟩ ⟨_, h⟩ => by
  simp only [List.forall_mem_append, List.forall_mem_map, hold_debts] at h
  refine ⟨nofun, List.forall_mem_singleton.2 fun e he => ?_⟩
  obtain ⟨n, a, b, val⟩ := spanned_int h.2.2 (sized_of h.2.2 (fun d m => h.2.1 d m nofun) (List.forall_mem_map.2 fun r m => by
    simp only [List.dropLast_concat, List.getLastD_concat]
    refine all_env (h1 r m) fun e he => ⟨_, ?_, ?_, rfl⟩ <;> have := h.1 r m e he <;>
      simp only [Extent.Met, Let.claim, equal, List.take_succ_cons, List.take_zero, sumT_cons, sumT_nil, val_one, long_val, map_val_var, true_and, ← le_iff_lt_or_eq, inv_pow, Int.cast_one, one_mul, add_zero,
        le_mul_inv_iff₀ (pow_pos (two_pos (α := ℚ)) _), mul_inv_le_iff₀ (pow_pos (two_pos (α := ℚ)) _)] at this
    exacts [by exact_mod_cast this.1, by exact_mod_cast this.2])) (ρ := 0) h2 he
  rw [Int.lt_add_one_iff] at b
  rw [← Int.cast_le (R := ℚ), ← val] at a b
  push_cast at a b
  exact ⟨le_of_mul_le_mul_right a (by positivity), (le_of_mul_le_mul_right b (by positivity)).lt_or_eq.imp_right (⟨rfl, ·⟩)⟩
theorem carry_step {L : ℕ → ℤ} {R : ℤ} {n} (small : ∀ i ≤ n, |L i| ≤ R) (zero : ∑ i ∈ range (n + 1), L i * 256 ^ i = 0) {c} (hc : c ≤ n + 1) :
    256 ^ c ∣ ∑ i ∈ range c, L i * 256 ^ i ∧ 255 * |∑ i ∈ range c, L i * 256 ^ i| + R ≤ R * 256 ^ c := by
  refine ⟨?_, ?_⟩
  · rw [← sum_range_add_sum_Ico _ hc, add_eq_zero_iff_eq_neg] at zero
    exact zero ▸ (dvd_sum fun i hi => (pow_dvd_pow _ (mem_Ico.1 hi).1).mul_left _).neg_right
  · induction c with
    | zero => simp
    | succ c ih =>
      have := abs_add_le (∑ i ∈ range c, L i * 256 ^ i) (L c * 256 ^ c)
      rw [abs_mul, abs_of_pos (a := 256 ^ c) (by positivity)] at this
      rw [sum_range_succ, pow_succ]
      linarith [ih (by omega), mul_le_mul_of_nonneg_right (small c (by omega)) (show (0 : ℤ) ≤ 256 ^ c by positivity)]
variable (hf : ∀ f ∈ facts, f.Says G σ ρ)
include hf
theorem rangedPick_sound {x M d v} : Sound G σ ρ now ((Exact.rangedPick x M d v).apply facts q) := sound_when fun ⟨h1, ne, h2⟩ h => by
  refine ⟨nofun, List.forall_mem_singleton.2 fun e he => ?_⟩
  obtain ⟨i, hi, hot⟩ := hf _ h1 _ (he.lt d)
  have := h.2 _ (.head _) _ (he.update (Nat.le_of_lt_succ hi))
  unfold Extent.Met at this ⊢
  rw [sumT_inside _ _ (by simpa [Term.vars, leaf] using h2), Int.cast_one, one_mul, sumOver_cons]
  simp only [sumOver_nil]
  rwa [sum_hot hi (fun j => by simp [ints_int, ne, hot]; split <;> simp [least_one])]
theorem carried_sound {id a j c R} : Sound G σ ρ now ((Exact.carried id a j c R).apply facts q) := sound_when fun ⟨h1, top, le⟩ h => by
  have small i (hi : i ≤ j.top) : |(σ a [i]).valMinAbs| ≤ R := by
    obtain ⟨n, x, y, z⟩ := h.2 _ (.head _) [i] (.cons hi .nil)
    rw [z, least_cast (by omega) (by omega)]; exact abs_le.2 ⟨x, y⟩
  have zero : ∑ i ∈ range (j.top + 1), (σ a [i]).valMinAbs * 256 ^ i = 0 := by
    have := of_exactly (h.2 _ (.tail _ (.head _))) ok_zero
    simp [val_bound, ints, pow_mul] at this
    norm_num at this; exact_mod_cast this
  let k (i : ℕ) : ℤ := (∑ i ∈ range i, (σ a [i]).valMinAbs * 256 ^ i) / 256 ^ i
  have back i (hi : i ≤ j.top + 1) : 256 ^ i * k i = _ := Int.mul_ediv_cancel' (carry_step small zero hi).1
  have val i (hi : i ≤ c.top) : σ id [i] = k (i + 1) := by rw [show σ id = _ from hf _ h1, Ghost.val, clip_inside (by exact .cons hi .nil)]; rfl
  have ne : j ≠ c := fun x => by simp [x] at top
  refine ⟨List.forall_mem_singleton.2 fun e he r _ => ?_, List.forall_mem_singleton.2 fun l hl => ?_⟩
  · have le := he j
    have step : (σ a [e j]).valMinAbs + k (e j) = 256 * k (e j + 1) := mul_left_cancel₀ (show (256 : ℤ) ^ e j ≠ 0 by positivity) (by
      rw [mul_add, back _ (by omega), ← mul_assoc, ← pow_succ, back _ (by omega), sum_range_succ]; ring)
    have a1 : ∑ i ∈ range (c.top + 1), (if e j = 1 + i then σ id [i] else 0) = k (e j) := by
      rcases x : e j with _ | n
      · simp [k, add_comm 1]
      · simp [add_comm 1, show n ≤ c.top by omega, val n (by omega), Nat.lt_succ_iff]
    have a2 : (if e j ≤ c.top then σ id [e j] else 0) = k (e j + 1) := by
      split; · exact val _ ‹_›
      simp [k, show e j = j.top by omega, zero]
    have := congrArg (Int.cast : ℤ → ZMod p) step
    simp [val_bound, ne, a1, a2, Nat.lt_succ_iff] at this ⊢
    linear_combination this
  · obtain _ | @⟨i, _, _, _, hi, ⟨⟩⟩ := hl
    have := (carry_step small zero (show i + 1 ≤ j.top + 1 by omega)).2
    rw [← back _ (by omega), abs_mul, abs_of_pos (a := 256 ^ (i + 1)) (by positivity)] at this
    have : 255 * |k (i + 1)| ≤ R := le_of_mul_le_mul_right (by linarith [Int.natCast_nonneg R]) (show (0 : ℤ) < 256 ^ (i + 1) by positivity)
    exact ⟨_, by have := neg_abs_le (k (i + 1)); omega, by have := le_abs_self (k (i + 1)); omega, val i hi⟩
theorem chart_at {id outer i l} (h : .is id (.chart t outer) ∈ facts) (hi : i < volume (tops t.ps)) (hl : In l (tops t.rows)) : σ id (i :: l) = t.best (listed σ outer) i l := by
  rw [show σ id = _ from hf _ h, Ghost.val, Ghost.shape, clip_inside (.cons (by omega) hl)]; rfl
theorem chartBits_sound {id outer v} : Sound G σ ρ now ((Exact.chartBits id t outer v).apply facts q) := sound_when fun ⟨h1, h2, h3, h4⟩ _ => by
  props
  refine holds_bits.2 fun e he => ?_
  rw [List.map_cons, chart_at hf h1 (h4 ▸ he.lt v) (In.env he _)]
  by_cases h : ∃ b x, t.meets (listed σ outer) b (e v) x
  · rw [List.nodup_append] at h3
    obtain ⟨e', he', e1, same⟩ := place_env h3.1 (h4 ▸ he.lt v) he
    have rows : t.rows.map e' = t.rows.map e := List.map_congr_left fun v hv => same v fun x => h3.2.2 v x v hv rfl
    obtain ⟨_, τ, a, -, c⟩ := best_meets h.choose_spec.choose_spec
    simpa [add_neg_eq_zero, mul_left_eq_self₀, or_comm, a, rows] using (c e' he' e1).1 _ (List.mem_append_left _ h2)
  · left; unfold Chart.best
    rw [dif_neg fun y => h ⟨_, y⟩, dif_neg fun y => h ⟨_, y⟩]; rfl
theorem strictly_sound {id outer more M d v} : Sound G σ ρ now ((Exact.strictly id t outer more M d v).apply facts q) := sound_when fun ⟨h1, h2, h4, h5, h6, top⟩ h => by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h6
  refine ⟨List.forall_mem_singleton.2 ((holds_picked h6.2.1).2 fun e he r _ => ?_), nofun⟩
  obtain ⟨i, hi, hot⟩ : ∃ i < v.top + 1, ∀ j, (M.elim (.tie 0) .leaf : Head).val (σ <| (outer ++ more).getD · 0) 0 [e d, j] = if j = i then 1 else 0 := by
    cases M with
    | none => exact ⟨e d, Nat.lt_succ_of_le ((he d).trans (h4 rfl)), fun j => by simp [eq_comm]⟩
    | some id => exact hf _ (h5 id rfl) _ (he.lt d)
  have meets := copy_meets (G := G) (ρ := ρ) (now := now) h2 ⟨fun c m => h.1 c (List.mem_append_left _ m), fun c m => h.2 c (List.mem_append_left _ m)⟩ (he d) hot
  rw [sum_hot hi (fun j => by cases M <;> simpa [h6.1.1] using hot j) fun j => σ id (j :: t.rows.map e), chart_at hf h1 (top ▸ hi) (In.env he _)]
  exact (h.2 _ (List.mem_append_right _ (.head _)) i (top ▸ hi) _ _).1 meets (best_strict meets) _ (In.env he _)
theorem loosely_sound {id outer more d} : Sound G σ ρ now ((Exact.loosely id t outer more d).apply facts q) := sound_when fun ⟨h1, h2, top, h3⟩ h => by
  refine ⟨nofun, List.forall_mem_map.2 fun o m _ e he r _ => ?_⟩
  have hi := (he d).trans_lt top
  have meets := copy_meets (G := G) (ρ := ρ) (now := now) (i := e d) h2 ⟨fun c m => h.1 c (List.mem_append_left _ m), fun c m => h.2 c (List.mem_append_left _ m)⟩ (he d) fun j => by simp [eq_comm]
  have apart := (of_decide_eq_true h2).1
  obtain ⟨e', he', hp, same⟩ := place_env apart.of_cons hi he
  have val (s : ℕ → ℕ) (out : ∀ j ≠ t.T, s j = (outer ++ more).getD j 0) {x : List ℕ → ZMod p} (hx : ∀ l, In l (tops t.rows) → σ (s t.T) (e d :: l) = x l) :
      sumT (ints σ (2⁻¹ : ℚ)) e (t.copied [] s none d o) r = sumT (ints (update (listed σ outer) t.T (x ·.tail)) 2⁻¹) e' o 0 := by
    rw [Chart.copied, sumT_reid, ints_wide, ← fit_val (σ := ints (σ ∘ s) 2⁻¹) (hd := .tie 0) (h3 o m) he' (he d) apart (fun j => by simp [hp, eq_comm]) (fun _ => own_views) (fun j a b => ?_) fun j as e₁ ok a b => ?_,
      ← same d (List.nodup_cons.1 apart).1, update_eq_self]
    · refine sumT_congr _ (fun _ _ => rfl) (fun c x => absurd x (copied_plain rfl (of_decide_eq_true (h3 o m)).1)) fun u hu w hw => (same w fun y => ?_).symm
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hu
      exact (Term.mem_free.1 hw).2 (List.mem_append_left _ y)
    · rw [List.mem_singleton] at a
      unfold ints; rw [update_of_ne a, comp_apply, out _ a, listed_at (σ := σ) b]
    · rw [List.mem_singleton] at a
      obtain ⟨y, z⟩ := of_decide_eq_true b
      exact ⟨List.mem_cons.2 (.inl (by omega)), by simp only [ints, y, a, update_self, comp_apply, ← List.map_tail, hx _ (inShape_val z ok)]⟩
  rw [cube_nil, sumT_append, sumT_neg, val _ (fun j a => update_of_ne a ..) fun l hl => by rw [update_self, chart_at hf h1 hi hl], val _ (fun _ _ => rfl) fun _ _ => rfl, add_neg_eq_zero]
  exact (h.2 _ (List.mem_append_right _ (.head _)) _ hi _ _).2 _ _ (best_meets meets).choose_spec meets o m e' he' hp
end KL.RulesKit
