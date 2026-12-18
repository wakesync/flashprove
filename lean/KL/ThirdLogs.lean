-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdLogs.lean: the rules between products in G and sums of logarithms. -/
import KL.ThirdKit
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function Chain
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {facts : List Fact} {log : Bool}
theorem unlog_sound {under L R live bounds} : Sound G σ ρ now ((Third.unlog under L R live bounds).apply facts log) := by
  intro _ _ h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
  refine sound_when (fun ⟨bits, ok⟩ ⟨_, hn⟩ => ⟨nofun, List.forall_mem_singleton.2 (inG_holds.2 (on_zero.2 fun e he r => ?_))⟩) _ _ h
  simp only [List.forall_mem_cons, List.forall_mem_append, hold_debts, inL_holds, on_zero] at hn
  obtain ⟨sum, all, held⟩ := hn
  have ok := List.forall_mem_append.1 (of_decide_eq_true ok)
  have x := lives_ne all he r ha (decide_eq_true ok.1)
  have y := lives_ne all he r hb (decide_eq_true ok.2)
  have := sum e he 0
  rw [sumT_append, logs_val 0 r ha x, logs_val 0 r hb y, litL held he bits] at this
  simp only [sumT_cons, sumT_nil, Term.val_flat, prodF_append, litG held he bits]
  split_ifs at this ⊢
  · rw [← Gf.exp_log x, ← Gf.exp_log y, show (prodF (viewG σ) r L e).log = (prodF (viewG σ) r R e).log by simpa [add_neg_eq_zero] using this]; simp
  · simp
theorem relog_sound {back under Y as bits fs live bounds} : Sound G σ ρ now ((Third.relog back under Y as bits fs live bounds).apply facts log) := by
  intro _ _ h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
  refine sound_when (fun ⟨all, fine⟩ ⟨hc, hn⟩ => ?_) _ _ h
  simp only [List.forall_mem_cons, List.forall_mem_append, hold_debts, inG_holds, on_equal] at hn
  obtain ⟨def', more, held⟩ := hn
  obtain ⟨hu, hs⟩ := allBits_append.1 all
  have val e (he : Ok e) : pairOf (σ Y) (as.map (Aff.val e)) = (if lit σ bits e then 1 else 0) * prodF (viewG σ) 0 fs e := by
    simpa [viewG_pair, litG held he hs] using def' e he 0
  have ok : Claim.Holds σ ρ now ⟨[], [⟨1, [], under ++ bits⟩, ⟨-1, [], under⟩]⟩ ↔ ∀ e, Ok e → lit σ under e → lit σ bits e := by
    refine forall₂_congr fun e he => ?_
    simp only [cube_nil, sumT_cons, sumT_nil, Term.val_flat, prodF_append, (lit_val held he hu).1, (lit_val held he hs).1, all_ext]
    split_ifs <;> simp [*]
  have logged (up : ∀ e, Ok e → lit σ under e → pairOf (σ Y) (as.map (Aff.val e)) ≠ 0) : (inL ⟨[], ⟨1, [], eight under ++ [(.leaf (8 * Y + 3), as)]⟩ :: b⟩).Holds G σ := inL_holds.2 (on_zero.2 fun e he r => by
    by_cases u : lit σ under e
    · have := up e he u
      rw [val e he, mul_ne_zero_iff] at this
      simp [logs_val r 0 hb this.2, litL held he hu, u, viewL_log, val e he, show lit σ bits e by simpa using this.1]
    · have none : ∀ t ∈ b, t.val (viewL σ) r e = 0 := fun t m => by
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem m
        have all := mapM_some hb
        obtain ⟨l, -, x⟩ := Option.map_eq_some_iff.1 ((List.forall₂_iff_get.1 all).2 n (all.length_eq ▸ hn) hn)
        rw [← show _ = b[n] from x]; simp [litL held he hu, u]
      rw [sumT_cons, sumT, List.sum_eq_zero (List.forall_mem_map.2 none)]; simp [litL held he hu, u])
  cases back
  · have up := (alive_iff held hu).1 (more _ (.head _))
    exact ⟨List.forall_mem_singleton.2 (ok.2 fun e he u => by_contra fun n => left_ne_zero_of_mul (val e he ▸ up e he u) (if_neg n)), List.forall_mem_singleton.2 (logged up)⟩
  · have up e (he : Ok e) (u : lit σ under e) : pairOf (σ Y) (as.map (Aff.val e)) ≠ 0 := by
      rw [val e he, if_pos (ok.1 (hc _ (.head _)) e he u), one_mul]; exact lives_ne more he 0 hb (fine rfl)
    exact ⟨nofun, List.forall_mem_cons.2 ⟨logged up, List.forall_mem_singleton.2 ((alive_iff held hu).2 up)⟩⟩
theorem logLevel_sound {back under P Q pre j r post bounds} : Sound G σ ρ now ((Third.level back under P Q pre j r post bounds).apply facts log) := by
  refine sound_when fun ⟨bits, size, apart⟩ ⟨_, hn⟩ => ?_
  simp only [List.forall_mem_cons, hold_debts, inG_holds, on_equal, List.mem_append, not_or, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hn apart
  obtain ⟨def', given, held⟩ := hn
  let at' (a : ℕ) (e : Env) (x : ℕ) := pairOf (σ a) (pre.map e ++ x :: post.map e)
  have args (e : Env) (x : Aff) : (pre.map var ++ x :: post.map var).map (Aff.val e) = pre.map e ++ x.val e :: post.map e := by simp
  have val e (he : Ok e) i (hi : i ≤ j.top) : at' P e i = at' Q e (2 * i) * at' Q e (2 * i + 1) := by
    simpa [viewG_pair, args, map_update apart.1.1.1, map_update apart.1.1.2, Aff.val, var, add_comm 1] using def' _ (he.update hi) 0
  have row {a v} (hv : (v ∉ pre ∧ v ∉ post) ∧ v ∉ varsOf under) : (alive under a (pre.map var ++ var v :: post.map var)).Holds G σ ↔ ∀ e, Ok e → lit σ under e → ∀ i ≤ v.top, at' a e i ≠ 0 := by
    simp only [alive_iff held bits, args, val_var]
    refine ⟨fun h e he u i hi => ?_, fun h e he u => h e he u _ (he v)⟩
    simpa [map_update hv.1.1, map_update hv.1.2] using h _ (he.update hi) ((lit_env fun w m => update_of_ne (ne_of_mem_of_not_mem m hv.2) _ _).2 u)
  have both e (he : Ok e) : (∀ i ≤ j.top, at' P e i ≠ 0) ↔ ∀ i ≤ r.top, at' Q e i ≠ 0 := ⟨fun h i hi => by
      have := mul_ne_zero_iff.1 (val e he (i / 2) (by omega) ▸ h (i / 2) (by omega))
      rcases Nat.mod_two_eq_zero_or_one i with x | x
      exacts [by rw [show i = 2 * (i / 2) by omega]; exact this.1, by rw [show i = 2 * (i / 2) + 1 by omega]; exact this.2],
    fun h i hi => val e he i hi ▸ mul_ne_zero (h _ (by omega)) (h _ (by omega))⟩
  have low : ∀ e, Ok e → lit σ under e → ∀ i ≤ r.top, at' Q e i ≠ 0 := by
    cases back; exacts [fun e he u => (both e he).1 ((row apart.1).1 given e he u), (row apart.2).1 given]
  refine ⟨nofun, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 (inL_holds.2 (on_zero.2 fun e he c => ?_))⟩⟩
  · cases back; exacts [(row apart.2).2 low, (row apart.1).2 fun e he u => (both e he).2 (low e he u)]
  · have one {a v} (hv : (v ∉ pre ∧ v ∉ post) ∧ v ∉ varsOf under) : ∑ i ∈ range (v.top + 1), prodF (viewL σ) c (eight under ++ [(.leaf (8 * a + 3), pre.map var ++ var v :: post.map var)]) (update e v i) =
        if lit σ under e then ∑ i ∈ range (v.top + 1), (at' a e i).log else 0 := by
      refine (sum_congr rfl (g := fun i => if lit σ under e then (at' a e i).log else 0) fun i hi => ?_).trans (by split_ifs <;> simp)
      rw [prodF_append, litL held (he.update (mem_range_succ_iff.1 hi)) bits, if_congr (lit_env fun w m => update_of_ne (ne_of_mem_of_not_mem m hv.2) _ _) rfl rfl]
      simp [viewL_log, args, map_update hv.1.1, map_update hv.1.2, at']
    rw [sumT_cons, sumT_cons, val_bound, val_bound, one apart.1, one apart.2]
    split_ifs with u; swap; · simp
    rw [size, mul_comm 2, sum_range_mul, sum_congr rfl fun i hi => by
      rw [val e he i (mem_range_succ_iff.1 hi), Gf.log_mul (low e he u _ (by have := mem_range.1 hi; omega)) (low e he u _ (by have := mem_range.1 hi; omega))]]
    simp only [sum_range_succ _ 1, sum_range_one, add_zero, sumT_nil]; push_cast; ring
theorem logPick_sound {back under L ls once m Y ys bounds} : Sound G σ ρ now ((Third.pick back under L ls once m Y ys bounds).apply facts log) := by
  refine sound_when fun ⟨bits, apart⟩ ⟨hc, hn⟩ => ?_
  simp only [List.forall_mem_cons, hold_debts, inG_holds, on_equal] at hn
  obtain ⟨def', given, held⟩ := hn
  obtain ⟨hm, hu⟩ := allBits_cons.1 bits
  let js := once.toList.map (·.1)
  let y (e : Env) := pairOf (σ Y) (ys.map (Aff.val e))
  let near (e e' : Env) := Ok e' ∧ ∀ v ∉ js, e' v = e v
  -- A sum over the picks has at most one term.
  have one {F : Type} [Field F] (f : Env → F) e (he : Ok e) : (∀ e', near e e' → lit σ [m] e' → sumOver js (fun e => (if lit σ [m] e then 1 else 0) * f e) e = f e') ∧
      ((∀ e', near e e' → ¬ lit σ [m] e') → sumOver js (fun e => (if lit σ [m] e then 1 else 0) * f e) e = 0) := by
    refine ⟨fun e' ⟨he', off⟩ u => ?_, fun h => sumOver_eq_zero _ he fun e' a b => by simp [h e' ⟨a, b⟩]⟩
    rcases once with _ | ⟨j, j'⟩
    · obtain rfl : e' = e := funext fun v => off v (by simp [js])
      simp [js, u]
    obtain ⟨top, fresh, -⟩ := apart _ rfl
    simp only [List.mem_cons, not_or] at fresh top
    refine (sumOver_off _ _ fun v hv => (off v hv).symm).trans ((sumOver_single (by simp [js]) he' fun e'' he'' off' ⟨v, hv, ne⟩ => ?_).trans (by simp [u]))
    obtain rfl : v = j := by simpa [js] using hv
    refine mul_eq_zero_of_left (if_neg fun u' => ne ?_) _
    have ok : Ok (update e' j' (e'' v)) := he'.update (top ▸ he'' v)
    have := hc _ (.head _) _ ok ρ (.refl _ _)
    have a : prodF σ ρ [m] (update e' j' (e'' v)) = 1 := by
      rw [prodF_env (e' := e') _ fun w x => update_of_ne (ne_of_mem_of_not_mem x fresh.2) _ _, (lit_val held he' hm).1, if_pos u]
    have b : prodF σ ρ (subAll (update var v (var j')) [m]) (update e' j' (e'' v)) = 1 := by
      rw [prodF_sub, val_update_var, prodF_env (e' := e'') _ fun w x => ?_, (lit_val held he'' hm).1, if_pos u']
      by_cases g : w = v
      · simp [g]
      · rw [update_of_ne g, update_of_ne (ne_of_mem_of_not_mem x fresh.2), off' w (by simpa [js] using g)]
    rw [prodF_cons, prodF_nil, mul_one] at a
    simp only [cube_nil, sumT_cons, sumT_nil, Term.val_flat, prodF_cons, a, b, prodF_nil] at this
    by_contra g
    simp [Ne.symm fresh.1, Ne.symm g] at this
  have same {e e'} (h : near e e') : ls.map (Aff.val e') = ls.map (Aff.val e) ∧ (lit σ under e' ↔ lit σ under e) := by
    have off v (x : v ∈ varsOf ((.tie 0, ls) :: under)) : e' v = e v := h.2 v fun g => by
      obtain ⟨q, a, rfl⟩ := List.mem_map.1 g; exact (apart q (Option.mem_toList.1 a)).2.2 x
    exact ⟨List.map_congr_left fun a x => a.congr fun v g => off v (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, x, g⟩)), lit_env fun v x => off v (List.mem_append_right _ x)⟩
  have val e (he : Ok e) : pairOf (σ L) (ls.map (Aff.val e)) = 1 + sumOver js (fun e => (if lit σ [m] e then 1 else 0) * (y e - 1)) e := by
    have := def' e he 0
    simp only [Head.val_leaf, viewG_pair, sumT_cons, sumT_nil, Term.val, sumOver_nil, prodF_nil, prodF_append_fun] at this
    rw [this, sumOver_congr (g := fun e => (if lit σ [m] e then 1 else 0) * y e) _ he fun e' he' _ => by simp [litG held he' hm, viewG_pair, y], sumOver_congr _ he fun e' he' _ => litG held he' hm 0]
    simp only [mul_sub, sumOver_sub, mul_one]; push_cast; ring
  have cases e (he : Ok e) : (∃ e', near e e' ∧ lit σ [m] e' ∧ pairOf (σ L) (ls.map (Aff.val e)) = y e') ∨ (∀ e', near e e' → ¬ lit σ [m] e') ∧ pairOf (σ L) (ls.map (Aff.val e)) = 1 := by
    by_cases h : ∃ e', near e e' ∧ lit σ [m] e'
    · obtain ⟨e', a, b⟩ := h; exact .inl ⟨e', a, b, by rw [val e he, (one _ e he).1 e' a b]; ring⟩
    · push Not at h; exact .inr ⟨h, by rw [val e he, (one _ e he).2 h, add_zero]⟩
  have all : allBits bounds (under ++ [m]) := allBits_append.2 ⟨hu, hm⟩
  refine ⟨nofun, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 (inL_holds.2 (on_equal.2 fun e he r => ?_))⟩⟩
  · cases back
    · refine (alive_iff held all).2 fun e he u => ?_
      obtain ⟨a, b⟩ := (lit_append held he hu hm).1 u
      have := (alive_iff held hu).1 given e he a
      rwa [val e he, (one _ e he).1 e ⟨he, fun _ _ => rfl⟩ b, add_sub_cancel] at this
    · refine (alive_iff held hu).2 fun e he u => ?_
      rcases cases e he with ⟨e', a, b, c⟩ | ⟨-, c⟩ <;> rw [c]
      exacts [(alive_iff held all).1 given e' a.1 ((lit_append held a.1 hu hm).2 ⟨(same a).2.2 u, b⟩), one_ne_zero]
  · simp only [Head.val_leaf, viewL_log, sumT_cons, sumT_nil, Term.val, prodF_append_fun, Int.cast_one, one_mul, add_zero]
    rw [sumOver_congr (g := fun e => (if lit σ [m] e then 1 else 0) * (y e).log) _ he fun e' he' _ => by simp [litL held he' hm, viewL_log, y]]
    rcases cases e he with ⟨e', a, b, c⟩ | ⟨a, c⟩ <;> rw [c]
    exacts [((one (fun e => (y e).log) e he).1 e' a b).symm, by rw [(one _ e he).2 a, Gf.log_one]]
end KL.RulesKit
