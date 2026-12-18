-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Rules3.lean. -/
import KL.RulesKit
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function

/-! ## The rules on whole numbers -/
section
variable {F : Type} [Field F] {σ : Leaves F} {ρ : Coins F} {e : Env}
def _root_.KL.Span.Has (s : Span) (x : F) : Prop := ∃ n : ℤ, s.1 ≤ n ∧ n ≤ s.2 ∧ x = n
theorem mul_mem {a b n : ℤ} (h1 : a ≤ n) (h2 : n ≤ b) (c : ℤ) : min (c * a) (c * b) ≤ c * n ∧ c * n ≤ max (c * a) (c * b) := by
  rcases le_total 0 c with h | h
  · exact ⟨(min_le_left _ _).trans (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
theorem _root_.KL.Span.Has.mul {s t : Span} {x y : F} : s.Has x → t.Has y → (s.mul t).Has (x * y)
  | ⟨n, h1, h2, hx⟩, ⟨m, h3, h4, hy⟩ => by
    have a := mul_mem h1 h2 m
    have b := mul_mem h3 h4 s.1
    have c := mul_mem h3 h4 s.2
    simp only [mul_comm m] at a
    exact ⟨n * m, (min_le_min b.1 c.1).trans a.1, a.2.trans (max_le_max b.2 c.2), by simp [hx, hy]⟩
theorem _root_.KL.Span.Has.add {s t : Span} {x y : F} : s.Has x → t.Has y → Span.Has (s.1 + t.1, s.2 + t.2) (x + y)
  | ⟨n, h1, h2, hx⟩, ⟨m, h3, h4, hy⟩ => ⟨n + m, add_le_add h1 h3, add_le_add h2 h4, by simp [hx, hy]⟩
theorem has_range {s : Span} {f : ℕ → F} : ∀ n : ℕ, (∀ i < n, s.Has (f i)) → Span.Has (n * s.1, n * s.2) (∑ i ∈ range n, f i)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, h => by simpa [sum_range_succ, add_mul] using (has_range n fun i hi => h i (by omega)).add (h n (by omega))
theorem has_sumOver {s : Span} {f : Env → F} (h : ∀ e, Ok e → s.Has (f e)) (vs : List Var) (he : Ok e) :
    Span.Has (volume (tops vs) * s.1, volume (tops vs) * s.2) (sumOver vs f e) := by
  induction vs generalizing e with
  | nil => simpa using h e he
  | cons v vs ih => simpa [mul_assoc, sumOver] using has_range (v.top + 1) fun i hi => ih (he.update (Nat.le_of_lt_succ hi))
theorem mapM_some {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r) : List.Forall₂ (fun a b => f a = some b) l r := by
  induction l generalizing r with
  | nil => obtain rfl : r = [] := by simpa [eq_comm] using h
           exact .nil
  | cons a l ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, hb, r, hr, rfl⟩ := h
    exact .cons hb (ih hr)
theorem val_weight (b : Aff) (v : Var) (i : ℕ) : b.val (update e v i) = b.val (update e v 0) + b.weight v * i := by
  obtain ⟨c, ms⟩ := b
  simp only [Aff.val, Aff.weight]
  induction ms with
  | nil => simp
  | cons m ms ih => by_cases h : m.2 = v <;> simp [h, add_mul] at ih ⊢ <;> omega
theorem has_roaming {t : Term} {s : Span} (c : F) (h : ∀ e, Ok e → s.Has (c * prodF σ ρ t.fs e)) (zero : t.roaming ≠ t.bound → s.Has (0 : F)) (he : Ok e) :
    Span.Has (volume (tops t.roaming) * s.1, volume (tops t.roaming) * s.2) (sumOver t.bound (c * prodF σ ρ t.fs ·) e) := by
  by_cases same : t.roaming = t.bound
  · exact same ▸ has_sumOver h _ he
  have zero := zero same
  unfold Term.roaming at same ⊢
  split at same; swap; · exact absurd rfl same
  rename_i a b fs v e1 e2
  split at same; swap; · exact absurd rfl same
  rename_i g
  rw [if_pos g]
  conv_rhs => rw [← List.dropLast_append_getLast? v e2, sumOver_append]
  refine has_sumOver (fun e he => ?_) _ he
  show s.Has (∑ i ∈ range (v.top + 1), c * prodF σ ρ t.fs (update e v i))
  by_cases any : ∃ i ≤ v.top, c * prodF σ ρ t.fs (update e v i) ≠ 0
  · obtain ⟨i, hi, ne⟩ := any
    have key {j} (x : c * prodF σ ρ t.fs (update e v j) ≠ 0) : a.val e = b.val (update e v 0) + b.weight v * j := by
      rw [e1, prodF_cons] at x
      simpa [a.val_update g.1, val_weight b v j] using left_ne_zero_of_mul (right_ne_zero_of_mul x)
    rw [sum_eq_single_of_mem i (mem_range.2 (by omega)) fun j _ x => by_contra fun y => x (Nat.eq_of_mul_eq_mul_left g.2 (Nat.add_left_cancel ((key y).symm.trans (key ne))))]
    exact h _ (he.update hi)
  · rwa [sum_eq_zero fun i hi => by_contra fun x => any ⟨i, Nat.le_of_lt_succ (mem_range.1 hi), x⟩]
variable {bounds : List (ℕ × List ℕ × Span)} (hb : ∀ b ∈ bounds, withinF (σ b.1) b.2.1 b.2.2.1 b.2.2.2)
include hb
theorem has_factor {f : Factor} {s} (h : factorSpan bounds f = some s) (he : Ok e) : s.Has (f.1.val σ ρ (f.2.map (Aff.val e))) := by
  obtain ⟨hd, args⟩ := f
  cases hd <;> simp only [factorSpan, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  · obtain ⟨b, h1, h2, rfl⟩ := h
    obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h1
    exact hb (_, b) (by simp) _ (inShape_val h2 he)
  · subst h
    simp only [Head.val]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
theorem has_term {t : Term} {s} (h : t.span bounds = some s) (he : Ok e) : s.Has (t.val σ ρ e) := by
  obtain ⟨ss, h', rfl⟩ := Option.map_eq_some_iff.1 h
  have : ∀ e, Ok e → (ss.foldr Span.mul (1, 1)).Has (prodF σ ρ t.fs e) := fun e he => by
    have := mapM_some h'
    clear h h'
    generalize t.fs = fs at this
    induction this with
    | nil => exact ⟨1, by simp⟩
    | cons h _ ih => exact prodF_cons (σ := σ) _ _ ▸ (has_factor hb h he).mul ih
  have := Span.Has.mul (s := (t.coef, t.coef)) ⟨t.coef, le_rfl, le_rfl, rfl⟩ (has_roaming (σ := σ) (ρ := ρ) (t := t) 1 (fun e he => (one_mul (prodF σ ρ t.fs e)).symm ▸ this e he) (fun x => by
    unfold Term.roaming at x; split at x; swap; · exact absurd rfl x
    rename_i e1 _
    rw [e1] at h'
    obtain _ | ⟨⟨⟩, -⟩ := mapM_some h'
    exact ⟨0, by simp [Span.mul], by simp [Span.mul], by simp⟩) he)
  simpa only [Span.mul, mul_assoc, Term.val, one_mul] using this
theorem has_terms {ts : List Term} {ss} (h : ts.mapM (Term.span bounds) = some ss) (he : Ok e) :
    Span.Has ((ss.map (·.1)).sum, (ss.map (·.2)).sum) (sumT σ e ts ρ) := by
  have := mapM_some h
  clear h
  induction this with
  | nil => exact ⟨0, by simp⟩
  | cons h _ ih => simpa using (has_term hb h he).add ih
end
theorem sum_box_cons (n : ℕ) (ns : List ℕ) (t : List ℕ → ℕ) : ((box (n :: ns)).map t).sum = ∑ i ∈ range (n + 1), ((box ns).map fun l => t (i :: l)).sum := by
  rw [box]
  induction n + 1 with
  | zero => simp
  | succ n ih => simp [sum_range_succ, List.range_succ, ih, comp_def]
theorem sum_box_le {shape : List ℕ} {t : List ℕ → ℕ} {c : ℕ} (h : ∀ l, In l shape → t l ≤ c) : ((box shape).map t).sum ≤ volume shape * c := by
  simpa [box_length] using List.sum_le_card_nsmul ((box shape).map t) c (List.forall_mem_map.2 fun l hl => h l (mem_box.1 hl))
theorem sum_bits (n : ℕ) : ∀ w, ((List.range w).map fun i => 2 ^ i * if n.testBit i then 1 else 0).sum = n % 2 ^ w
  | 0 => by simp [Nat.mod_one]
  | w + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_bits n w, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ w) with h | h <;> simp [h, Nat.testBit_eq_decide_div_mod_eq]
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {book : Book} {facts : List Fact}

theorem bitWithin_sound {a vs} : Sound G σ ρ now ((Rule.bitWithin a vs).apply book facts) :=
  sound_when fun h => by
    props
    refine fun hb => all_env h fun e he => ?_
    rcases holds_bits.1 hb e he with h | h
    exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
theorem withinBy_sound {a vs ts bounds lo hi} : Sound G σ ρ now ((Rule.withinBy a vs ts bounds lo hi).apply book facts) := by
  rw [Rule.apply]
  cases h : ts.mapM (Term.span bounds) with
  | none => exact fun _ _ h => by cases h
  | some ss =>
    refine sound_when fun ⟨h1, h2, h3⟩ => ?_
    simp only [Props.Holds, List.forall_mem_map]
    props
    refine fun ha hb => all_env h1 fun e he => ?_
    obtain ⟨n, h4, h5, h6⟩ := has_terms (ρ := ρ) hb h he
    exact ⟨n, h2.trans h4, h5.trans h3, (holds_leaf ha he).trans h6⟩
theorem withinPick_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {C M a d q rows lo hi} : Sound G σ ρ now ((Rule.withinPick C M a d q rows lo hi).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    props
    refine fun hc ha => all_env (h2.sublist (by simp)) fun e he => ?_
    simp only [List.nodup_cons, List.mem_cons, not_or] at h2
    obtain ⟨i, hi, h⟩ := hf _ h1 _ (he.lt d)
    rw [List.map_cons, (holds_picked h2.2.1).1 hc e he ρ (.refl _ _), sum_hot hi (fun j => by simp [h2.1.1, h]) fun j => σ a (j :: rows.map e)]
    exact ha _ (.cons (Nat.le_of_lt_succ hi) (In.env he rows))
theorem bySubsets_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {y Z A B row col block u u' R} :
    Sound G σ ρ now ((Rule.bySubsets y Z A B row col block u u' R).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    props
    refine fun hz hw => hf _ h1 (all_env (vs := [block, u, u']) h2.of_cons.of_cons fun e he => ?_)
    have := hw _ (In.env he _)
    rw [holds_leaf hz he] at this
    simp only [List.nodup_cons, List.mem_cons, not_or] at h2
    obtain ⟨⟨a, b, c, d, -⟩, ⟨b', c', d', -⟩, -⟩ := h2
    simpa [Term.val, sumOver, a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm b', Ne.symm c', Ne.symm d'] using this
theorem tallyBits_sound {a X r q rows e R T} : Sound G σ ρ now ((Rule.tallyBits a X r q rows e R T).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    props
    intro hr ha ⟨B, hB, same⟩ hX
    have key : ∀ l, In l (tops (q :: rows)) → ∃ t : ℕ, σ a l = t ∧ t ≤ if l.headD 0 ∈ B then R * R + R else 0 := all_env h1 fun e he => by
      have ha : σ a _ = σ X ((q :: rows).map e) * σ X ((q :: rows).map e) - σ X ((q :: rows).map e) :=
        (holds_leaf ha he).trans (by simp [bitTerms, sub_eq_add_neg])
      rw [ha]
      split_ifs with h
      · obtain ⟨n, h3, h4, h5⟩ := hX _ (In.env he _)
        obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n * n - n by nlinarith [Int.le_self_sq n])
        exact ⟨t, by rw [h5]; exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) ht, by zify; nlinarith⟩
      · rw [show σ X ((q :: rows).map e) = σ r ((q :: rows).map e) from same _ (he.lt q) h _ (In.env he rows)]
        rcases holds_bits.1 hr e he with h | h <;> exact ⟨0, by rw [h]; simp, le_rfl⟩
    choose! t ht using key
    refine ⟨t, fun l hl => (ht l hl).1, le_trans ?_ ((Nat.mul_le_mul_right _ hB).trans h2)⟩
    rw [tops_cons, sum_box_cons]
    refine (sum_le_sum fun i hi => sum_box_le (c := if i ∈ B then R * R + R else 0) fun l hl => (ht (i :: l) (.cons (Nat.le_of_lt_succ (mem_range.1 hi)) hl)).2).trans ?_
    simp only [mul_ite, mul_zero, sum_ite_mem, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
theorem tallyWithin_sound {a shape hi T} : Sound G σ ρ now ((Rule.tallyWithin a shape hi T).apply book facts) :=
  sound_when fun h => by
    props
    intro ha
    choose! n h1 h2 h3 using ha
    refine ⟨fun l => (n l).toNat, fun l hl => ?_, (sum_box_le fun l hl => ?_).trans h⟩
    · rw [h3 l hl, ← Int.cast_natCast, Int.toNat_of_nonneg (h1 l hl)]
    · simpa using h2 l hl
theorem zeroBySum_sound {a vs T} : Sound G σ ρ now ((Rule.zeroBySum a vs T).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    props
    intro h ⟨t, ht, hT⟩
    refine holds_zero.2 fun e he => ?_
    have h3 : sumOver vs (fun e => σ a (vs.map e)) e = 0 := by simpa [Term.val, prodF_cons_fun] using h e he ρ (.refl _ _)
    rw [sumOver_box h1, List.map_congr_left fun l hl => ht l (mem_box.1 hl), ← comp_def Nat.cast t, ← List.map_map, ← Nat.cast_list_sum,
      ZMod.natCast_eq_zero_iff] at h3
    have := Big.low (p := p)
    have h4 := List.sum_eq_zero_iff.1 (Nat.eq_zero_of_dvd_of_lt h3 (by omega)) _ (List.mem_map_of_mem (mem_box.2 (In.env he vs)))
    rw [map_val_var, ht _ (In.env he vs), h4, Nat.cast_zero]
theorem binaryBits_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {b a i vs} : Sound G σ ρ now ((Rule.binaryBits b a i vs).apply book facts) :=
  sound_when fun h _ => by
    props
    refine holds_bits.2 fun e _ => ?_
    rw [show σ b = _ from hf _ h, binaryF, clip]
    split_ifs <;> simp
theorem spell_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {b a vs w} : Sound G σ ρ now ((Rule.spell b a vs w).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    props
    refine fun ha => holds_equal.2 fun e he r _ => ?_
    obtain ⟨n, h3, h4, h5⟩ := ha _ (In.env he vs)
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h3
    have h6 : n < 2 ^ w := by zify; omega
    have h7 := Nat.pow_le_pow_right (show 2 > 0 by omega) h2
    have := Big.low (p := p)
    have h8 : (σ a (vs.map e)).val = n := by rw [h5, Int.cast_natCast, ZMod.val_cast_of_lt (by omega)]
    rw [val_leaf, h5, Int.cast_natCast, ← Nat.mod_eq_of_lt h6, ← sum_bits, Nat.cast_list_sum, sumT, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have := List.mem_range.1 hi
    simp only [comp_apply, val_one, Head.val_leaf, List.map_cons, val_num, map_val_var]
    rw [show σ b = _ from hf _ h1, binaryF, clip_inside (.cons (by omega) (In.env he vs))]
    simp [h8]
theorem spellAll_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {b a vs} : Sound G σ ρ now ((Rule.spellAll b a vs).apply book facts) :=
  sound_when fun h1 => by
    props
    refine holds_equal.2 fun e he r _ => ?_
    obtain ⟨n, h8⟩ : ∃ n, (σ a (vs.map e)).val = n := ⟨_, rfl⟩
    have h6 : n < 2 ^ 128 := h8 ▸ (ZMod.val_lt _).trans Big.high
    rw [val_leaf, ← ZMod.natCast_zmod_val (σ a _), h8, ← Nat.mod_eq_of_lt h6, ← sum_bits, Nat.cast_list_sum, sumT, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have := List.mem_range.1 hi
    simp only [comp_apply, val_one, Head.val_leaf, List.map_cons, val_num, map_val_var]
    rw [show σ b = _ from hf _ h1, binaryF, clip_inside (.cons (by omega) (In.env he vs))]
    simp [h8]
end KL.RulesKit
