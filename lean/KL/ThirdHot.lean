-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdHot.lean: the rules on one-hot ghosts and on sums by cases. -/
import KL.ThirdKit
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function Chain
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {facts : List Fact} {log : Bool}
variable {e : Env}
theorem cast_apart {a b : ℕ} (ha : a < 2 ^ 127) (hb : b < 2 ^ 127) : (a : ZMod p) = b ↔ a = b := by
  have := Big.low (p := p)
  exact ⟨fun h => by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (show a < p by omega), Nat.mod_eq_of_lt (show b < p by omega)] using congrArg ZMod.val h, congrArg _⟩
variable (hf : ∀ f ∈ facts, f.Says G σ ρ)
include hf
theorem hotAt {H a shape top} (h : .is H (.hot a shape top) ∈ facts) {l} (hl : In l shape) {x : ℕ} (hx : x ≤ top) : σ H (l ++ [x]) = if σ a l = x then 1 else 0 := by
  rw [show σ H = _ from hf _ h, Ghost.val, clip_inside (by exact List.rel_append hl (.cons hx .nil)), List.dropLast_concat, List.getLastD_concat]
/-- Anywhere: a bit, and 1 at one last index at most. -/
theorem hot_any {H a shape top} (h : .is H (.hot a shape top) ∈ facts) (small : top < 2 ^ 126) (l : List ℕ) : (∀ x, σ H (l ++ [x]) = 0 ∨ σ H (l ++ [x]) = 1) ∧ ∀ x y, σ H (l ++ [x]) ≠ 0 → σ H (l ++ [y]) ≠ 0 → x = y := by
  have key x (n : σ H (l ++ [x]) ≠ 0) : x ≤ top ∧ σ a l = x ∧ σ H (l ++ [x]) = 1 := by
    rw [show σ H = _ from hf _ h, Ghost.val, clip] at n ⊢
    split at n; swap; · exact absurd rfl n
    rename_i inside
    rw [List.dropLast_concat, List.getLastD_concat] at n ⊢
    have := List.forall₂_reverse_iff.2 inside
    simp only [Ghost.shape, List.reverse_append, List.reverse_singleton, List.singleton_append, List.forall₂_cons] at this
    exact ⟨this.1, by simpa using n, by rw [if_pos inside]; simpa using n⟩
  exact ⟨fun x => or_iff_not_imp_left.2 fun n => (key x n).2.2, fun x y a b => (cast_apart (by have := key x a; omega) (by have := key y b; omega)).1 ((key x a).2.1.symm.trans (key y b).2.1)⟩
omit hf in
theorem counts_up {N y} (h : ∀ c ∈ counting N y, c.Holds σ ρ now) : ∀ x ≤ y.top + 1, σ N [x] = x
  | 0, _ => by simpa using holds_zero.1 (h _ (.head _)) _ ok_zero
  | x + 1, hx => by
    have := h _ (.tail _ (.head _)) _ (ok_zero.update (Nat.le_of_succ_le_succ hx)) ρ (.refl _ _)
    simp [counts_up h x (by omega), add_comm 1] at this
    push_cast; linear_combination this
theorem hotOnce_sound {H a vs x x'} : Sound G σ ρ now ((Third.hotOnce H a vs x x').apply facts log) := by
  refine sound_when fun ⟨h, small, top⟩ _ => ⟨List.forall_mem_singleton.2 fun e he r _ => ?_, List.forall_mem_cons.2 ⟨fun l hl => ?_, List.forall_mem_singleton.2 (inL_holds.2 (on_zero.2 fun e he r => ?_))⟩⟩
  · obtain ⟨a, b⟩ := hot_any hf h small (vs.map e)
    by_cases g : e x = e x'
    · rcases a (e x') with u | u <;> simp [g, u]
    · by_cases u : σ H (vs.map e ++ [e x]) = 0
      · simp [u]
      · simp [g, show σ H (vs.map e ++ [e x']) = 0 from by_contra fun v => g (b _ _ u v)]
  · rw [show σ H = _ from hf _ h, Ghost.val, clip]; split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩]
  · have := he x
    simp only [sumT_cons, sumT_nil, Term.val_flat, prodF_cons, prodF_nil, val_leaf, List.map_append, List.map_singleton, viewL_int, viewL_index, hotAt hf h (In.env he vs) (he x)]
    split_ifs with g
    · rw [g, ← Int.cast_natCast (R := ZMod p), least_cast (by omega) (by omega)]; simp
    · simp
theorem hotIs_sound {H a vs x N y} : Sound G σ ρ now ((Third.hotIs H a vs x N y).apply facts log) := by
  refine sound_when fun ⟨h, top⟩ hn => ⟨List.forall_mem_singleton.2 fun e he r _ => ?_, nofun⟩
  simp only [cube_nil, sumT_cons, sumT_nil, Term.val_flat, prodF_cons, prodF_nil, val_leaf, List.map_append, List.map_singleton, hotAt hf h (In.env he vs) (he x), counts_up hn.1 _ ((he x).trans top)]
  split_ifs with g <;> simp [g]
theorem hotSum_sound {H a vs x} : Sound G σ ρ now ((Third.hotSum H a vs x).apply facts log) := by
  refine sound_when fun ⟨h, small, apart⟩ hn => ⟨List.forall_mem_singleton.2 fun e he r _ => ?_, nofun⟩
  obtain ⟨n, lo, hi, val⟩ := hn.2 _ (.head _) _ (In.env he vs)
  lift n to ℕ using lo
  rw [cube_nil, sumT_cons, val_bound, sum_congr rfl (g := fun i => if i = n then 1 else 0) fun i hi' => by
    have := mem_range.1 hi'
    simp [map_update apart, hotAt hf h (In.env he vs) (mem_range_succ_iff.1 hi'), val, cast_apart (p := p) (a := n) (b := i) (by omega) (by omega), eq_comm]]
  simp [show n ≤ x.top by omega]
theorem hotAlike_sound {H a shape as H' a' shape' as' guard x} : Sound G σ ρ now ((Third.hotAlike H a shape as H' a' shape' as' guard x).apply facts log) := by
  refine sound_when fun ⟨h, h', i, i'⟩ hn => ⟨List.forall_mem_singleton.2 fun e he r hr => ?_, nofun⟩
  have := hn.1 _ (.head _) e he r hr
  simp [add_neg_eq_zero, -mul_ite, hotAt hf h (inShape_val i he) (he x), hotAt hf h' (inShape_val i' he) (he x)] at this ⊢
  rcases this with g | g <;> simp [g]
theorem isHot_sound {C cs H a vs x N y} : Sound G σ ρ now ((Third.isHot C cs H a vs x N y).apply facts log) := by
  refine sound_when fun ⟨h, small, top, apart⟩ ⟨hn, _⟩ => ⟨List.forall_mem_singleton.2 (holds_equal.2 fun e he r _ => ?_), nofun⟩
  simp only [List.forall_mem_cons] at hn
  obtain ⟨bit, sum, index, count⟩ := hn
  let c (i : ℕ) := σ C (cs.map (Aff.val (update e x i)))
  have bits i (hi : i ∈ range (x.top + 1)) : c i = 0 ∨ c i = 1 := by
    simpa [add_neg_eq_zero, mul_left_eq_self₀, or_comm] using bit _ (he.update (mem_range_succ_iff.1 hi)) ρ (.refl _ _)
  let S := {i ∈ range (x.top + 1) | c i = 1}
  have picks (f : ℕ → ZMod p) : ∑ i ∈ range (x.top + 1), c i * f i = ∑ i ∈ S, f i := by
    rw [sum_filter]; exact sum_congr rfl fun i hi => by rcases bits i hi with u | u <;> simp [u]
  have size : #S = 1 := (cast_apart (p := p) (((card_filter_le _ _).trans_eq (card_range _)).trans_lt (by omega)) (by omega)).1 (by
    have := picks fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at this
    rw [← this]; simpa [val_bound, add_neg_eq_zero, c] using sum e he ρ (.refl _ _))
  obtain ⟨n, hS⟩ := card_eq_one.1 size
  have hn := mem_filter.1 (hS ▸ mem_singleton_self n : n ∈ S)
  have lt := mem_range.1 hn.1
  have val : σ a (vs.map e) = n := by
    have := picks fun i => σ N [i]
    rw [hS, sum_singleton, counts_up count n (by omega)] at this
    rw [← this]; simpa [val_bound, c] using holds_leaf index he
  have here : σ C (cs.map (Aff.val e)) = c (e x) := by simp [c]
  have := he x
  simp only [Head.val_leaf, sumT_cons, sumT_nil, val_one, val_leaf, List.map_append, List.map_singleton, hotAt hf h (In.env he vs) (he x), val, here, cast_apart (p := p) (a := n) (b := e x) (by omega) (by omega)]
  split_ifs with g
  · simp [← g, hn.2]
  · have := (bits _ (mem_range.2 (he.lt x))).resolve_right fun u => g (mem_singleton.1 (hS ▸ mem_filter.2 ⟨mem_range.2 (he.lt x), u⟩ : e x ∈ ({n} : Finset ℕ))).symm
    simp [this]
omit hf in
theorem has_factors {bounds : Bounds} (hb : bounds.Hold σ) {fs : List Factor} {ss} (h : fs.mapM (factorSpan bounds) = some ss) (he : Ok e) : (ss.foldr Span.mul (1, 1)).Has (prodF σ ρ fs e) := by
  have := mapM_some h
  clear h
  induction this with
  | nil => exact ⟨1, by simp⟩
  | cons h _ ih => simpa using (has_factor hb h he).mul ih
theorem has_hot {bounds : Bounds} (hb : bounds.Hold σ) {hots : List (ℕ × ℕ × List ℕ × ℕ)} (hh : ∀ q ∈ hots, .is q.1 (.hot q.2.1 q.2.2.1 q.2.2.2) ∈ facts ∧ q.2.2.2 < 2 ^ 126)
    {k} {t : Term} {s} (h : t.spanHot bounds (hots.map (·.1)) k = some s) (he : Ok e) : s.Has (t.val σ ρ e) := by
  unfold Term.spanHot at h
  split at h; · exact has_term hb h he
  obtain ⟨c, bs, fs⟩ := t
  split at h; swap; · cases h
  rename_i H as gs e1
  cases e1
  obtain ⟨⟨mem, ne, nd, free, same⟩, h'⟩ := Option.ite_none_right_eq_some.1 h
  clear h
  obtain ⟨ss, h, e2⟩ := Option.map_eq_some_iff.1 h'
  clear h'; subst e2
  obtain ⟨q, m, rfl⟩ := List.mem_map.1 mem
  dsimp only at *
  generalize hx : bs.drop (bs.length - k) = xs at *
  obtain ⟨as, x, rfl⟩ := (List.eq_nil_or_concat' as).resolve_left ne
  rw [List.dropLast_concat] at free; rw [List.getLastD_concat] at same
  let s := Span.mul (0, 1) (ss.foldr Span.mul (1, 1))
  have each e (he : Ok e) : s.Has (prodF σ ρ ((.leaf q.1, as ++ [x]) :: gs) e) := by
    rw [prodF_cons]; refine Span.Has.mul ?_ (has_factors hb h he)
    rcases (hot_any hf (hh q m).1 (hh q m).2 (as.map (Aff.val e))).1 (x.val e) with u | u
    exacts [⟨0, by simpa using u⟩, ⟨1, by simpa using u⟩]
  have inner e (he : Ok e) : s.Has (sumOver xs (prodF σ ρ ((.leaf q.1, as ++ [x]) :: gs)) e) := by
    by_cases any : ∃ e', Ok e' ∧ (∀ v ∉ xs, e' v = e v) ∧ σ q.1 (as.map (Aff.val e') ++ [x.val e']) ≠ 0
    · obtain ⟨e', he', off, n⟩ := any
      rw [← sumOver_off _ _ off, sumOver_single nd he' fun e'' he'' off' ⟨v, hv, ne⟩ => ?_]
      · exact each e' he'
      refine by_contra fun z => ne (radix_inj he'' he' ?_ v hv)
      have l : as.map (Aff.val e'') = as.map (Aff.val e') := List.map_congr_left fun a m => a.congr fun v g => off' v fun u => free a m v u g
      have := (hot_any hf (hh q m).1 (hh q m).2 _).2 _ (x.val e'') n (by rw [prodF_cons] at z; simpa [l] using left_ne_zero_of_mul z)
      rw [Aff.same_val same, Aff.same_val same e'', Aff.val_add, Aff.val_add, Aff.congr (e := e'') (e' := e') _ fun v g => off' v (by
        obtain ⟨u, a, rfl⟩ := List.mem_map.1 g; simpa using (List.mem_filter.1 a).2)] at this
      omega
    · rw [sumOver_eq_zero _ he fun e' a b => by rw [prodF_cons]; exact mul_eq_zero_of_left (by simpa using by_contra fun n => any ⟨e', a, b, n⟩) _]
      simpa using Span.Has.mul (s := (0, 1)) (x := (0 : ZMod p)) ⟨0, by simp⟩ (has_factors (ρ := ρ) hb h he)
  have := Span.Has.mul (s := (c, c)) ⟨c, le_rfl, le_rfl, rfl⟩ (has_sumOver inner (bs.take (bs.length - k)) he)
  rw [← sumOver_append, ← hx, List.take_append_drop] at this
  convert this using 1
  · simp only [Span.mul, mul_assoc, s]
  · rfl
theorem withinHot_sound {a groups ts hots bounds lo hi} : Sound G σ ρ now ((Third.withinHot a groups ts hots bounds lo hi).apply facts log) := by
  intro _ _ h
  obtain ⟨ss, hs, h⟩ := Option.bind_eq_some_iff.1 h
  refine sound_when (fun ⟨h1, hh, h2, h3⟩ ⟨ha, hb⟩ => ⟨nofun, List.forall_mem_singleton.2 fun l hl => ?_⟩) _ _ h
  obtain ⟨e, he, rfl⟩ := all_flat h1 hl
  suffices Span.Has ((ss.map (·.1)).sum, (ss.map (·.2)).sum) (sumT σ e (ts.map (·.2)) ρ) from
    let ⟨n, a, b, c⟩ := this; ⟨n, h2.trans a, b.trans h3, (holds_equal.1 (ha _ (.head _)) e he ρ (.refl _ _)).trans c⟩
  have := mapM_some hs
  replace hb := hold_debts.1 hb
  clear * - this hf hb hh he
  induction this with
  | nil => exact ⟨0, by simp⟩
  | cons h _ ih => simpa using (has_hot hf hb hh h he).add ih
omit hf
theorem cases_val {v : Var} {r} : ∀ {ts : List (ℕ × Term)}, (∀ q ∈ ts, v ∉ q.2.bound) → sumT σ e (cases v ts) r = sumT σ e ((ts.filter (·.1 = e v)).map (·.2)) r
  | [], _ => rfl
  | q :: ts, h => by
    have := cases_val (v := v) (r := r) fun u m => h u (.tail _ m)
    rw [cases] at this
    rw [cases, List.map_cons, sumT_cons, this, Term.val_times' _ _ _ (by simpa using h q (.head _)), List.filter_cons]
    by_cases g : q.1 = e v
    · simp [g]
    · simp [g, Ne.symm g]
theorem withinCases_sound {a vs v ts bounds lo hi} : Sound G σ ρ now ((Third.withinCases a vs v ts bounds lo hi).apply facts log) := by
  intro _ _ h
  obtain ⟨ss, hs, h⟩ := Option.bind_eq_some_iff.1 h
  refine sound_when (fun ⟨h1, nd, free, h2, h3, h4⟩ ⟨ha, hb⟩ => ⟨nofun, List.forall_mem_singleton.2 (all_env h1 fun e he => ?_)⟩) _ _ h
  rw [holds_leaf (ha _ (.head _)) he, cases_val free]
  have := mapM_some hs
  replace hb := hold_debts.1 hb
  clear * - this hb he nd h2 h3 h4
  induction this with
  | nil => exact ⟨0, h2, h3, by simp⟩
  | @cons q s ts ss h _ ih =>
    obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
    rw [List.filter_cons]; split
    · obtain ⟨n, x, y, z⟩ := has_term (ρ := ρ) hb h he
      rw [List.filter_eq_nil_iff.2 fun u m g => new (List.mem_map.2 ⟨u, m, by simp_all⟩)]
      exact ⟨n, (h4 s (.head _)).1.trans x, y.trans (h4 s (.head _)).2, by simpa using z⟩
    · exact ih nd fun u m => h4 u (.tail _ m)
theorem put_val {F : Type} [CommRing F] {τ : Leaves F} {r v c} (a : ℤ) (fs : List Factor) : ∀ {bs : List Var} {e}, v ∉ bs → Term.val τ r e ⟨a, bs, subAll (update var v (num c)) fs⟩ = Term.val τ r (update e v c) ⟨a, bs, fs⟩ := by
  intro bs e out
  refine congrArg ((a : F) * ·) ?_
  induction bs generalizing e with
  | nil => simp [prodF_sub, val_update_var]
  | cons b bs ih => exact sum_congr rfl fun i _ => by rw [update_comm (ne_of_mem_of_not_mem List.mem_cons_self out).symm]; exact ih fun x => out (List.mem_cons_of_mem _ x)
theorem atCase_val {F : Type} [CommRing F] {τ : Leaves F} {r v c} : ∀ {ts : List Term}, (∀ t ∈ ts, v ∉ t.bound) → sumT τ e (ts.filterMap (·.atCase v c)) r = sumT τ (update e v c) ts r
  | [], _ => rfl
  | ⟨a, bs, fs⟩ :: ts, h => by
    have out := h _ (.head _)
    rw [sumT_cons, ← atCase_val fun t m => h t (.tail _ m), List.filterMap_cons]
    have tied {c' gs} : Term.val τ r (update e v c) ⟨a, bs, (.tie 0, [var v, ⟨c', []⟩]) :: gs⟩ = (if c = c' then 1 else 0) * Term.val τ r (update e v c) ⟨a, bs, gs⟩ := by
      simpa [Term.times, Aff.val, var] using Term.val_times' (σ := τ) (ρ := r) (e := update e v c) ⟨a, bs, gs⟩ (.tie 0, [var v, ⟨c', []⟩]) 1 (by simpa [Aff.vars, var] using out)
    suffices ((Term.atCase v c ⟨a, bs, fs⟩).elim 0 (·.val τ r e)) = Term.val τ r (update e v c) ⟨a, bs, fs⟩ by rw [← this]; cases Term.atCase v c ⟨a, bs, fs⟩ <;> simp
    unfold Term.atCase; dsimp only; split
    · split_ifs with x y
      · subst x y; simp [tied, put_val _ _ out]
      · subst x; simp [tied, Ne.symm y]
      · simp [put_val _ _ out]
    · simp [put_val _ _ out]
theorem caseIn_sound {o v c} : Sound G σ ρ now ((Third.caseIn o v c).apply facts log) := by
  obtain ⟨F, _, τ, -, iff⟩ := third_ring σ log
  refine sound_when fun ⟨le, free⟩ hn => ⟨nofun, List.forall_mem_singleton.2 fun g => (iff _ _).2 fun e he r hr => ?_⟩
  dsimp only
  rw [show sumT τ e _ = _ from funext fun r => atCase_val (r := r) free]
  exact (iff _ _).1 (hn.2 _ (.head _) g) _ (he.update le) r hr
theorem caseAt_sound {a as v ts c} : Sound G σ ρ now ((Third.caseAt a as v ts c).apply facts log) := by
  refine sound_when fun ⟨le, free⟩ hn => ⟨List.forall_mem_singleton.2 (holds_equal.2 fun e he r hr => ?_), nofun⟩
  have := holds_equal.1 (hn.1 _ (.head _)) _ (he.update le) r hr
  rw [cases_val free, update_self] at this
  simp only [Head.val_leaf, List.map_map, comp_def, Aff.val_sub, val_update_var, val_num] at this ⊢
  rw [this, sumT, sumT, List.map_map, List.map_map]
  exact congrArg _ (List.map_congr_left fun q m => (put_val _ _ (free q (List.mem_filter.1 m).1)).symm)
end KL.RulesKit
