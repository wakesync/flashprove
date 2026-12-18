-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HalfRule.lean: the luck and the rules at half the distance. -/
import KL.HalfPoints
import KL.Rules2
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {G : Ground p} {σ σ' : Leaves (ZMod p)} {ρ ρ' : Coins (ZMod p)} {now : ℕ} {book : Book} {facts : List Fact} {counts : List ℕ}
namespace Halved
variable (h : Halved) {start : ℕ} {steps : Slopes} {q : Name × ℕ}
theorem congr (a : ∀ i ∈ h.ids, σ i = σ' i) (b : ∀ k ∈ h.names, ρ k = ρ' k) : h.corners σ ρ h.r = h.corners σ' ρ' h.r ∧ h.corners σ ρ h.y = h.corners σ' ρ' h.y ∧
    h.weights σ ρ = h.weights σ' ρ' ∧ h.point ρ = h.point ρ' ∧ σ h.K = σ' h.K ∧ σ h.r = σ' h.r ∧ σ h.y = σ' h.y := by
  have c (j : Fin h.count) (i) (hi : i < h.g + h.k) := b (h.c.1, h.label j i) (List.mem_map_of_mem (.tail _ (List.mem_map.2 ⟨(j.1, i), by simp [hi], rfl⟩)))
  simp only [ids, List.forall_mem_cons] at a
  simp only [corners, a, b h.c (.head _), true_and, and_true]
  unfold weights heldF eqF
  exact ⟨funext₂ fun s i => sum_congr rfl fun _ _ => congrArg₂ (· * ·) (prod_congr rfl fun i hi => congrArg (fun x : ℕ → ZMod p => lineWeights (x 0) _) (c s.1 i (by have := mem_range.1 hi; omega))) (congrFun a.2.2.1 _),
    funext fun s => congrArg (_ :: _ :: ·) (List.map_congr_left fun i hi => congrFun (c _ _ (by have := List.mem_range.1 hi; omega)) 0)⟩
theorem drawn_congr (a : ∀ i ∈ h.ids, σ i = σ' i) (b : ∀ k ∈ h.names, ρ k = ρ' k) : h.Drawn σ ρ ↔ h.Drawn σ' ρ' := by simp only [Drawn, Tells, h.congr a b]
theorem sampled_congr (a : ∀ i ∈ h.ids, σ i = σ' i) (b : ∀ k ∈ h.names, ρ k = ρ' k) (c : σ start = σ' start) (d : ∀ s ∈ steps, ρ s.1 = ρ' s.1 ∧ σ s.2 = σ' s.2) :
    h.Sampled σ ρ start steps ↔ h.Sampled σ' ρ' start steps := by
  simp only [Sampled, h.congr a b, c]
  rw [List.map_congr_left fun s hs => congrFun (d s hs).1 0]
  exact iff_of_eq (congrArg _ (funext fun s => by rw [List.map_congr_left fun q hq => by rw [(d _ (List.fst_mem_of_mem_zipIdx hq)).1, (d _ (List.fst_mem_of_mem_zipIdx hq)).2]]))
theorem round_congr (a : ∀ i ∈ (Fact.sampled h start steps q).ids, σ i = σ' i) (b : ∀ k ∈ (Fact.sampled h start steps q).names, ρ k = ρ' k) :
    (Fact.sampled h start steps q).Says G σ ρ ↔ (Fact.sampled h start steps q).Says G σ' ρ' := by
  simp only [Fact.ids, Fact.names, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map (l := steps)] at a b
  have d s hs := And.intro (b.2.2 s hs) (a.2.2.2 s hs)
  simp only [Fact.Says, Tells, h.congr a.2.2.1 b.2.1, h.sampled_congr a.2.2.1 b.2.1 a.1 d,
    h.sampled_congr a.2.2.1 b.2.1 a.1 (List.forall_mem_append.2 ⟨d, List.forall_mem_singleton.2 ⟨b.1, a.2.1⟩⟩)]
theorem drawn_bound (hk : h.c.1 = now) (a : 2 * (h.top + 1) ≤ counts.getD h.c.2 0) (b : ∀ l ∈ h.labels, 0 < counts.getD l 0) (c : h.labels.Nodup) (few : counts.sum ≤ 2 ^ 60) (d : h.held ≤ 2 ^ h.g) (e : h.e < p) :
    Pr counts (fun raw => ¬ (Fact.corners h).Says G σ (drawAt ρ now (coinsOf p raw))) ≤ up (errPoints p h.k h.g h.count + errPair p h.e) := by
  refine (Pr_mono fun raw bad => ?_).trans (Pr_unless (P := ¬ (distF (σ h.K) h.n h.m (2 * h.e) ∧ distF (σ h.K) h.n (h.m + h.held) (3 * h.e))) fun far => up_add _ _ ▸ (Pr_or _ _).trans (add_le_add
    (half_points (r := σ h.r) (y := σ h.y) _ _ h.label a (fun j hj i hi => b _ (.tail _ (List.mem_map.2 ⟨(j, i), by simp [hj, hi], rfl⟩))) c few (σ h.M) (not_not.1 far).1 (not_not.1 far).2 d)
    (half_pair (r := σ h.r) (y := σ h.y) _ _ a few (σ h.M) (.replicate h.k 1) e (not_not.1 far).1)))
  unfold Fact.Says Drawn Tells corners weights point at bad
  simp only [drawAt, hk, if_true, Classical.not_imp, not_and_or] at bad
  exact ⟨bad.2.2, not_not.2 ⟨bad.1, bad.2.1⟩⟩
theorem round_bound (hk : q.1.1 = now) (a : 0 < counts.getD q.1.2 0) (few : counts.sum ≤ 2 ^ 60) (b : h.c.1 < now) (c : ∀ s ∈ steps, s.1.1 < now) (d : steps.length < h.k + 2) :
    Pr counts (fun raw => ¬ (Fact.sampled h start steps q).Says G σ (drawAt ρ now (coinsOf p raw))) ≤ up (errLine p h.e) := by
  refine (Pr_mono fun raw bad => ?_).trans (Pr_unless (P := ¬ h.Tells σ ρ) fun tells => half_round _ a few (ts := steps.map (ρ ·.1 0)) (not_not.1 tells) (by simp [point, pointF]) (by simpa using d)
    (fun s => σ start [s.1, s.2] + (steps.zipIdx.map fun q => (ρ q.1.1 0 - (h.point ρ s).getD q.2 0) * σ q.1.2 [s.1, s.2]).sum) fun s => σ q.2 [s.1, s.2])
  have old {k : Name} (hk : k.1 < now) : drawAt ρ now (coinsOf p raw) k = ρ k := if_neg hk.ne
  have e1 := h.congr (σ := σ) (fun _ _ => rfl) (List.forall_mem_map.2 fun l _ => old (k := (_, l)) b)
  have e2 := List.map_congr_left fun s hs => congrFun (old (c s hs)) 0
  have e3 (f g : (Name × ℕ) × ℕ → ZMod p) := List.map_congr_left fun s (hs : s ∈ steps.zipIdx) => congrArg (fun x => (x 0 - f s) * g s) (old (c _ (List.fst_mem_of_mem_zipIdx hs)))
  simp only [Fact.Says, Tells, Sampled, e1, e2, e3, Classical.not_imp, List.map_append, List.zipIdx_append, List.sum_append, List.map_singleton, List.zipIdx_singleton, List.sum_singleton,
    show drawAt ρ now (coinsOf p raw) q.1 = _ from if_pos hk, zero_add, ← add_assoc] at bad
  exact ⟨by simpa only [List.length_map] using bad.2, not_not.2 bad.1⟩
end Halved

namespace RulesKit
/-- Some of the places keep the distance. -/
theorem part_pick {K : List ℕ → ZMod p} {n n' m v d : ℕ} (h : partF K n m v d) (f : ℕ → ℕ) (into : ∀ i < n', f i < n) (inj : ∀ i < n', ∀ j < n', f i = f j → i = j) :
    partF (fun l => K (f (l.headD 0) :: l.tail)) n' m v d := fun z B hB zero off i hi => by
  have := h (fun x => ∑ j ∈ range n', if f j = x then z j else 0) (B.image f) (card_image_le.trans hB) (fun t ht low => ?_) (fun x _ out => sum_eq_zero fun j hj => ?_) _ (into i hi)
  · rwa [sum_eq_single_of_mem i (mem_range.2 hi) fun j hj ne => if_neg fun e => ne (inj j (mem_range.1 hj) i hi e), if_pos rfl] at this
  · simp only [sum_mul]
    rw [sum_comm]
    exact (sum_congr rfl fun j hj => by simp [into j (mem_range.1 hj)]).trans (zero t ht low)
  · exact ite_eq_right_iff.2 fun e => off j (mem_range.1 hj) fun a => out (mem_image.2 ⟨j, a, e⟩)
theorem farBy_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {K₀ K A n m slots s q o b l d d'} : Sound G σ ρ now ((Rule.farBy K₀ K A n m slots s q o b l d d').apply book facts) :=
  sound_when fun ⟨h1, h2, h3, h4, h5, h6⟩ => by
    props
    have high i (hi : i < (s.top + 1) * (q.top + 1)) : i / (q.top + 1) ≤ s.top := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (mul_comm (s.top + 1) _ ▸ hi))
    have low i : i % (q.top + 1) ≤ q.top := Nat.le_of_lt_succ (Nat.mod_lt _ q.top.succ_pos)
    refine fun H z B hB zero => part_pick (hf _ h1) (fun i => slots * (i / (q.top + 1)) + i % (q.top + 1)) (fun i hi => ?_) (fun i _ j _ e => ?_) z B (hB.trans h3) fun t ht few => ?_
    · have := Nat.mul_le_mul_left slots (high i hi); have := low i; rw [Nat.mul_succ] at h6; omega
    · have := (digit_eq ((low i).trans_lt h5) ((low j).trans_lt h5)).1 e
      rw [← Nat.div_add_mod i (q.top + 1), this.1, this.2, Nat.div_add_mod]
    have key := all_env (vs := [s, q, b, l]) (P := fun x => σ K₀ [slots * x.headD 0 + x.getD 1 0, 16 * x.getD 2 0 + x.getD 3 0] =
        ∑ j ∈ range (o.top + 1), σ K [(q.top + 1) * x.headD 0 + x.getD 1 0, j] * σ A (j :: x.drop 2)) (h4.sublist (by simp)) fun e he => by
      simp only [List.nodup_cons, List.mem_cons, not_or] at h4
      simpa [val_bound, show ∀ c u v, Aff.val e ⟨0, [(c, u), (1, v)]⟩ = c * e u + e v by simp [Aff.val], h4] using holds_equal.1 H e he ρ (.refl _ _)
    rw [sum_congr rfl (g := fun i => z i * ∑ j ∈ range (o.top + 1), σ K [i, j] * σ A [j, t / 16, t % 16]) fun i hi => congrArg _ (by
      simpa [Nat.div_add_mod] using key [i / (q.top + 1), i % (q.top + 1), t / 16, t % 16] (.cons (high i (mem_range.1 hi)) (.cons (low i) (.cons (by omega) (.cons (by omega) .nil)))))]
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun j hj => by rw [← sum_mul, zero j (mem_range.1 hj), zero_mul]
def rowAt : List (ℕ × Var) → ℕ → ℕ | [], _ => 0 | r :: rs, x => if x ≤ r.2.top then r.1 + x else rowAt rs (x - (r.2.top + 1))
theorem rowAt_mem : ∀ {rs : List (ℕ × Var)} {x}, x < (rs.map (·.2.top + 1)).sum → ∃ r ∈ rs, r.1 ≤ rowAt rs x ∧ rowAt rs x ≤ r.1 + r.2.top
  | r :: rs, x, h => by
    rw [rowAt]; split
    · exact ⟨r, .head _, by omega, by omega⟩
    · obtain ⟨q, a, b⟩ := rowAt_mem (rs := rs) (x := x - (r.2.top + 1)) (by simp only [List.map_cons, List.sum_cons] at h; omega)
      exact ⟨q, .tail _ a, b⟩
theorem rowAt_inj : ∀ {rs : List (ℕ × Var)}, (rs.Pairwise fun a b => a.1 + a.2.top < b.1 ∨ b.1 + b.2.top < a.1) → ∀ x < (rs.map (·.2.top + 1)).sum, ∀ y < (rs.map (·.2.top + 1)).sum, rowAt rs x = rowAt rs y → x = y
  | [], _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | r :: rs, H, x, hx, y, hy, e => by
    simp only [List.map_cons, List.sum_cons] at hx hy
    have out z (h : ¬ z ≤ r.2.top) (hz : z < r.2.top + 1 + (rs.map (·.2.top + 1)).sum) : rowAt rs (z - (r.2.top + 1)) < r.1 ∨ r.1 + r.2.top < rowAt rs (z - (r.2.top + 1)) := by
      obtain ⟨q, a, b⟩ := rowAt_mem (rs := rs) (x := z - (r.2.top + 1)) (by omega)
      have := (List.pairwise_cons.1 H).1 q a; omega
    simp only [rowAt] at e
    split at e <;> split at e
    · omega
    · have := out y ‹_› hy; omega
    · have := out x ‹_› hx; omega
    · have := rowAt_inj (List.pairwise_cons.1 H).2 (x - (r.2.top + 1)) (by omega) (y - (r.2.top + 1)) (by omega) e; omega
theorem rowRuns_at {K K' o} : ∀ {rs : List (ℕ × Var)} {first}, (∀ r ∈ rs, r.2 ≠ o) → (∀ c ∈ rowRuns K K' o first rs, c.Holds σ ρ now) →
    ∀ x < (rs.map (·.2.top + 1)).sum, ∀ t ≤ o.top, σ K [first + x, t] = σ K' [rowAt rs x, t]
  | [], _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | r :: rs, first, ne, H, x, hx, t, ht => by
    simp only [List.map_cons, List.sum_cons] at hx
    rw [rowAt]; split
    · have key := all_env (vs := [r.2, o]) (P := fun l => σ K [first + l.headD 0, l.getD 1 0] = σ K' [r.1 + l.headD 0, l.getD 1 0]) (by simp [ne r (.head _)]) fun e he => by
        simpa [Aff.val, var] using holds_equal.1 (H _ (.head _)) e he ρ (.refl _ _)
      simpa using key [x, t] (.cons ‹_› (.cons ht .nil))
    · have := rowRuns_at (fun q m => ne q (.tail _ m)) (fun c m => H c (.tail _ m)) (x - (r.2.top + 1)) (by omega) t ht
      rwa [show first + (r.2.top + 1) + (x - (r.2.top + 1)) = first + x by omega] at this
theorem farRows_sound {K K' n runs o d} : Sound G σ ρ now ((Rule.farRows K K' n runs o d).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ H => by
    refine ⟨nofun, List.forall_mem_singleton.2 fun z B hB zero => part_pick (v := 16) (fun z B hB zero => H.2 _ (.head _) z B hB fun t ht => zero t ht (by omega)) (rowAt runs)
      (fun i hi => ?_) (rowAt_inj h2) z B hB fun t ht _ => (sum_congr rfl fun i hi => congrArg _ ?_).trans (zero t ht)⟩
    · obtain ⟨r, a, b⟩ := rowAt_mem hi; have := (h1 r a).2; omega
    · simpa using (rowRuns_at (fun r m => (h1 r m).1) H.1 i (mem_range.1 hi) t (by omega)).symm
theorem fitsSigns_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {v K y q o rows n B} : Sound G σ ρ now ((Rule.fitsSigns v K y q o rows n B).apply book facts) :=
  sound_when fun ⟨h1, h2, h3, h4⟩ => by
    props
    refine fun hv hy => all_env h4.of_cons fun e he => ?_
    simp only [List.nodup_cons, List.mem_cons, not_or] at h4
    have sign i (hi : i ∈ range (q.top + 1)) : ∃ c : ℤ, (c = (σ K [i, e o]).valMinAbs.natAbs ∨ c = -(σ K [i, e o]).valMinAbs.natAbs) ∧ σ v (i :: rows.map e) * σ K [i, e o] = c := by
      have := hv _ (he.update (Nat.le_of_lt_succ (mem_range.1 hi))) ρ (.refl _ _)
      simp [map_update h4.1.2, add_neg_eq_zero, mul_self_eq_one_iff] at this
      rcases this with a | a
      exacts [⟨(σ K [i, e o]).valMinAbs, by omega, by simp [a]⟩, ⟨-(σ K [i, e o]).valMinAbs, by omega, by simp [a]⟩]
    choose! c hc hc' using sign
    have most : (sizes (σ K) (q.top + 1) [e o] : ℤ) ≤ 2 * B := by exact_mod_cast (sum_le_sum_of_subset (range_mono h3)).trans (hf _ h1 [e o])
    have two : 2 ∣ ∑ i ∈ range (q.top + 1), c i - sizes (σ K) (q.top + 1) [e o] := by
      rw [sizes, Nat.cast_sum, ← sum_sub_distrib]; exact dvd_sum fun i hi => by have := hc i hi; omega
    have small : |∑ i ∈ range (q.top + 1), c i| ≤ sizes (σ K) (q.top + 1) [e o] := (abs_sum_le_sum_abs ..).trans (by
      rw [sizes, Nat.cast_sum]; exact sum_le_sum fun i hi => abs_le.2 (by have := hc i hi; omega))
    obtain ⟨w, hw⟩ := hf _ h2 [e o]
    obtain ⟨x, hx⟩ : 2 ∣ ∑ i ∈ range (q.top + 1), c i := by omega
    rw [abs_le] at small
    refine ⟨x, by omega, by omega, mul_left_cancel₀ (a := ((2 : ℕ) : ZMod p)) (fun z => ?_) ?_⟩
    · have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 z); have := Big.low (p := p); omega
    · have := hy e he ρ (.refl _ _)
      simp [val_bound, map_update h4.1.2, Ne.symm h4.1.1, add_neg_eq_zero] at this
      rw [sum_congr rfl hc', ← Int.cast_sum, hx] at this
      simpa using this
theorem uniqueBy_sound {a b r y K q o rows e} : Sound G σ ρ now ((Rule.uniqueBy a b r y K q o rows e).apply book facts) :=
  sound_when fun h => by
    props
    rw [holds_sums h, holds_sums h, holds_same]
    exact fun ha hb ha' hb' far x hx => near_unique far ha hb ha' hb' _ (hx.lt q) _ (In.env hx rows)
theorem folds_over {i : Var} : ∀ {vs : List Var} {ks : List Name} (_ : (i :: vs).Nodup) (_ : tops vs = .replicate ks.length 1) (f : List ℕ → ZMod p) (e : Env),
    foldsF (ks.map (ρ · 0)) f [e i] = sumOver vs (fun e' => prodF σ ρ (ks.zipWith (fun k b => (.bit k 0, [var b])) vs) e' * f (e' i :: vs.map e')) e
  | [], [], _, _, _, _ => (one_mul _).symm
  | v :: vs, k :: ks, a, b, f, e => by
    simp only [List.nodup_cons, List.mem_cons, not_or, tops_cons, List.length_cons, List.replicate_succ, List.cons.injEq] at a b
    rw [List.map_cons, folds_cons, folds_over (List.nodup_cons.2 ⟨a.1.2, a.2.2⟩) b.2, sumOver_perm _ (List.perm_append_singleton v vs).symm, sumOver_append]
    refine sumOver_ext _ _ fun e' _ => ?_
    have same j := prodF_env (σ := σ) (ρ := ρ) (e := update e' v j) (e' := e') (ks.zipWith (fun k b => (.bit k 0, [var b])) vs) fun u hu => update_of_ne (ne_of_mem_of_not_mem (by
      obtain ⟨f, hf, x, hx, hu⟩ := mem_varsOf.1 hu
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
      simp_all) a.2.1) _ _
    simp [sumOver_cons, b.1, sum_range_succ, same, map_update a.2.1, a.1.1, fold_line]; ring
theorem holds_halved {h : Halved} {a f ks i row u v bits} (hn : (row :: i :: u :: v :: bits).Nodup) (ht : tops (u :: v :: bits) = .replicate ks.length 1) (top : h.top = row.top)
    (H : (h.folded a f ks i row u v bits).Holds σ ρ now) : ∀ x < i.top + 1, ∀ l, In l [] → foldsF (ks.map (ρ · 0)) (h.corners σ ρ f) (x :: l) = σ a (x :: l) := by
  refine all_env1 (vs := []) (by simp) fun e he => ((folds_over (σ := σ) hn.of_cons ht _ e).trans ?_).trans (holds_leaf H he).symm
  simp only [List.map_cons, List.map_nil, sumT_cons, sumT_nil, Term.val, Int.cast_one, one_mul, add_zero, ← sumOver_add, sumOver_append]
  refine sumOver_congr _ he fun e' he' _ => ?_
  have same j := prodF_env (σ := σ) (ρ := ρ) (e := update e' row j) (e' := e') (ks.zipWith (fun k b => (.bit k 0, [var b])) (u :: v :: bits)) fun w hu => update_of_ne (ne_of_mem_of_not_mem (by
      obtain ⟨f, hf, x, hx, hu⟩ := mem_varsOf.1 hu
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
      simp only [List.getElem_zipWith, List.mem_singleton] at hx
      obtain rfl : w = _ := by simpa [hx] using hu
      exact .tail _ (List.getElem_mem _)) hn.notMem) _ _
  have one {w} (hw : w ∈ u :: v :: bits) : e' w ≤ 1 := (he' w).trans_eq (List.eq_of_mem_replicate (ht ▸ show _ ∈ tops _ from List.mem_map_of_mem hw))
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  simp only [sumOver_cons, sumOver_nil, prodF_append, same, Halved.corners, cornersF, top, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hu := Nat.mod_eq_of_lt (Nat.lt_succ_of_le (one (.head _)))
  obtain hv | hv : e' v = 0 ∨ e' v = 1 := by have := one (.tail _ (.head _)); omega
  all_goals simp [hv, hu, map_update hn.1.2.2.2, Ne.symm hn.1.1, Ne.symm hn.1.2.1, Ne.symm hn.1.2.2.1, mul_comm]
theorem halved_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {h start steps u r y q o o' row a b bits} : Sound G σ ρ now ((Rule.halved h start steps u r y q o o' row a b bits).apply book facts) :=
  sound_when fun ⟨h1, h2, h3, ⟨e1, e2, e3, e4⟩, h5, h6⟩ => by
    props
    intro hu hr hy hs close near far
    obtain ⟨tells, pair⟩ := hf _ h1 near far
    have back : ∀ i ≤ steps.length, h.Sampled σ ρ start (steps.take i) → h.Sampled σ ρ start [] := fun i => i.rec (fun _ => id) fun i ih hi H =>
      ih (by omega) (hf _ (h2 (steps[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp))) tells (by rwa [List.take_append_getElem]))
    have ht := h5
    simp only [tops_cons, List.replicate_succ, List.cons.injEq] at ht
    rw [tops_cons, ht.2.2, ← e1, ← e2, ← e4]
    refine pair ((back _ le_rfl ⟨σ u, ?_, fun s => ?_⟩).imp fun _ => And.left) <;> rw [List.take_length]
    · rw [levelF, List.length_map, h3, Nat.sub_self, e1, e2, ← comp_def (ρ · 0), ← List.map_map]
      exact ⟨((holds_sums (h6.sublist (by simp))).1 hu).congr (fun _ _ _ _ => rfl) (holds_halved ((List.Perm.swap ..).nodup (h6.sublist (by simp))) (by rwa [List.length_map, h3]) e4 hy),
        close.congr (fun _ _ _ _ => rfl) (holds_halved ((List.Perm.swap ..).nodup (h6.sublist (by simp))) (by rwa [List.length_map, h3]) e4 hr)⟩
    · have := hs _ (List.mem_map_of_mem (List.mem_range.2 s.1.2)) _ (ok_zero.update (v := b) (i := s.2) (by omega)) ρ (.refl _ _)
      simp only [List.nodup_cons, List.mem_cons, not_or] at h6
      rw [List.drop_of_length_le (by simp [Halved.point, pointF, h3])]
      simp only [Halved.sample, cube_nil, sumT_cons] at this
      rw [show sumT σ _ (List.flatMap _ _) ρ = (steps.zipIdx.map fun q => (ρ q.1.1 0 - (h.point ρ s).getD q.2 0) * σ q.1.2 [s.1, s.2]).sum from ?_,
        show Term.val σ ρ _ ⟨-1, _, _⟩ = -sampleF (h.weights σ ρ s) h.n [] (σ u) from ?_] at this
      · simp only [val_one, Head.val_leaf, List.map_cons, List.map_nil, val_num, val_var, update_self] at this
        push_cast at this; linear_combination -this
      · clear * - e1 e3 h6
        simp [Term.val, sumOver_cons, prodF, sampleF, foldsF, Halved.weights, heldF, eqF, lineWeights, e1, e3, h6, mul_sum, comp_def, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range, mul_comm]
      · have : ∀ q ∈ steps.zipIdx, q.2 < h.k + 2 := fun q hq => by simpa [h3] using List.snd_lt_of_mem_zipIdx hq
        clear * - this
        generalize steps.zipIdx = l at this ⊢
        induction l with
        | nil => rfl
        | cons q l ih =>
          rw [List.flatMap_cons, sumT_append, ih fun x hx => this x (.tail _ hx), List.map_cons, List.sum_cons]
          have := this q (.head _)
          obtain ⟨q, _ | _ | i⟩ := q
          · simp [Halved.point, pointF]
          · obtain ⟨j, _ | _ | _, _⟩ := s <;> first | omega | simp [Halved.point, pointF, add_mul, sub_eq_add_neg]
          · simp [Halved.point, pointF, show i < h.k by simpa using this, show ¬ i + 1 + 1 < 2 by omega]; ring
end RulesKit
end KL
