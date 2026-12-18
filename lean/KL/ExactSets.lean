-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ExactSets.lean: sets whose entries are rows of limbs. -/
import KL.More2
import KL.BinKit
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
variable {p : ℕ} [Big p] {G : Ground p} {σ σ' : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {book : Book} {facts : List Fact}
theorem rowBag_reid (parts : Parts) (r : ℕ → ℕ) (w pre) : rowBag σ w pre (parts.map (Prod.map r id)) = rowBag (σ ∘ r) w pre parts := List.flatMap_map ..
theorem rowBag_length (parts : Parts) (w pre) : (rowBag σ w pre parts).length = parts.size := by simp [rowBag, Parts.size, box_length]
theorem rowsTallied_length (V c : List ℕ → ZMod p) (w top) : (rowsTallied w V c top).length = (tallied V c top).length := by simp [tallied, rowsTallied]
theorem limbRow_length (w) (a : List ℕ → ZMod p) (l) : (limbRow w a l).length = max w 1 := by unfold limbRow; split <;> simp <;> omega
theorem rowsF_congr {α : Type} {all : List α} {L R L' R' : α → List (List (ZMod p))} {x x'} (h : ∀ s ∈ all, L s = L' s ∧ R s = R' s ∧ x s = x' s) : rowsF all L R x ↔ rowsF all L' R' x' :=
  imp_congr (forall₂_congr fun j _ => by rw [List.map_congr_left fun s a => by rw [(h s a).1, (h s a).2.2], List.map_congr_left (f := fun s => ((R s).map _).prod) fun s a => by
    rw [(h s a).2.1, (h s a).2.2]]) (forall₂_congr fun s a => by rw [(h s a).1, (h s a).2.1])
open MvPolynomial in
theorem rows_catch {counts : List ℕ} {α : Type} (all : List α) (lab w : α → ℕ) (apart : (all.map lab).Nodup) (fit : ∀ s ∈ all, 2 * (w s + 1) ≤ counts.getD (lab s) 0) (few : counts.sum ≤ 2 ^ 60)
    (L R : α → List (List (ZMod p))) (long : ∀ s, ∀ r ∈ L s ++ R s, r.length = max (w s) 1) (d : α → ℕ) (size : ∀ s ∈ all, max (L s).length (R s).length ≤ d s) :
    Pr counts (fun raw => ¬ rowsF all L R fun s => rowGap (w s) (coinsOf p raw (lab s))) ≤ up (errSets p (all.map d).sum) := by
  classical
  simp only [rowsF, Classical.not_imp]
  refine Pr_unless fun no => ?_
  let ι := (i : Fin all.length) × Fin (w all[i.1] + 1)
  let low (i : Fin all.length) (r : List (ZMod p)) : MvPolynomial ι (ZMod p) := if w all[i.1] = 0 then C (r.headD 0) else ∑ h : Fin (w all[i.1]), X ⟨i, h.succ⟩ * C (r.getD h 0)
  let A (L : α → List (List (ZMod p))) : MvPolynomial ι (ZMod p) := ∏ i, ((L all[i.1]).map (X ⟨i, 0⟩ - low i ·)).prod
  have deg L (h : ∀ s ∈ all, (L s).length ≤ d s) : (A L).totalDegree ≤ (all.map d).sum := by
    refine (totalDegree_finsetProd _ _).trans (le_trans (sum_le_sum fun i _ => (totalDegree_list_prod _).trans (le_trans ?_ (h _ (List.getElem_mem i.2)))) (Fin.sum_univ_fun_getElem all d).le)
    simpa using List.sum_le_card_nsmul _ 1 (List.forall_mem_map.2 (List.forall_mem_map.2 fun a _ => (totalDegree_sub _ _).trans (max_le (by simp) (by
      dsimp only [low]; split
      exacts [by simp, totalDegree_finsetSum_le fun h _ => (totalDegree_mul _ _).trans (by simp)]))))
  have ne : A L - A R ≠ 0 := fun e => no fun s hs => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    let φ : MvPolynomial ι (ZMod p) →+* MvPolynomial (Fin all.length) (MvPolynomial ι (ZMod p)) := eval₂Hom (C.comp C) fun v => if v.2 = 0 then X v.1 else C (X v)
    have lift L : φ (A L) = ∏ i, (((L all[i.1]).map (low i)).map (X i - C ·)).prod := by
      simp only [A, map_prod, map_list_prod, List.map_map]
      refine prod_congr rfl fun i _ => congrArg _ (List.map_congr_left fun r _ => ?_)
      dsimp only [low, comp_apply]; split <;> simp [φ]
    have := factors_eq ((lift L).symm.trans (sub_eq_zero.1 e ▸ lift R)) ⟨i, hi⟩
    let back (P : MvPolynomial ι (ZMod p)) : List (ZMod p) := (List.range (max (w all[i]) 1)).map fun h => eval (fun v => if v.2.1 = h + 1 then 1 else 0) P
    have undo r (m : r ∈ L all[i] ++ R all[i]) : (back ∘ low ⟨i, hi⟩) r = id r := by
      have := long _ r m
      refine List.ext_getElem (by simp [back, this]) fun h a b => ?_
      simp only [back, low, comp_apply, List.getElem_map, List.getElem_range, id] at b ⊢
      split
      · obtain _ | ⟨_, _ | _⟩ := r <;> simp_all
      · rw [map_sum, sum_eq_single_of_mem (⟨h, by omega⟩ : Fin _) (mem_univ _) fun k _ x => by simp [Fin.val_ne_of_ne x]]; simp [b]
    have := this.map back
    rwa [List.map_map, List.map_map, List.map_congr_left fun r m => undo r (List.mem_append_left _ m), List.map_congr_left fun r m => undo r (List.mem_append_right _ m), List.map_id, List.map_id] at this
  let E := Fintype.equivFin ι
  have sz := (schwartz_zippel_totalDegree (mt (map_eq_zero_iff _ (rename_injective E E.injective)).1 ne) univ).trans (div_le_div_of_nonneg_right (Nat.cast_le.2 ((totalDegree_rename_le _ _).trans
    ((totalDegree_sub _ _).trans (max_le (deg L fun s a => le_of_max_le_left (size s a)) (deg R fun s a => le_of_max_le_right (size s a)))))) (by positivity))
  simp only [Fintype.piFinset_univ, card_univ, ZMod.card] at sz
  generalize hS : filter (fun x => eval x (rename E (A L - A R)) = 0) univ = S at sz
  refine (Pr_mono fun raw h => ?_).trans ((CodesKit.law_count (p := p) (counts := counts) (fun i : Fin 2 × ι => (lab all[i.2.1.1], (w all[i.2.1.1] + 1) * i.1 + i.2.2)) ?_
    (fun ⟨j, i, a⟩ => lt_of_lt_of_le (by have := j.2; have := a.2; dsimp only; nlinarith) (fit _ (List.getElem_mem i.2))) few (fun x => ((fun i => x (0, i)) ∘ E.symm, (fun i => x (1, i)) ∘ E.symm))
    (fun x y e => funext fun ⟨j, i⟩ => by fin_cases j; exacts [by simpa using congrFun (congrArg Prod.fst e) (E i), by simpa using congrFun (congrArg Prod.snd e) (E i)]) (S ×ˢ S)).trans (up_mono ?_))
  · have val (j : ℕ) L : eval (fun i : ι => coinsOf p raw (lab all[i.1.1]) ((w all[i.1.1] + 1) * j + i.2)) (A L) = (all.map fun s => ((L s).map (rowGap (w s) (coinsOf p raw (lab s)) j)).prod).prod := by
      rw [← Fin.prod_univ_fun_getElem]
      simp only [A, map_prod, map_list_prod, List.map_map]
      refine prod_congr rfl fun i _ => congrArg _ (List.map_congr_left fun r _ => ?_)
      dsimp only [low, comp_apply, rowGap]; split <;> simp [sum_range, add_assoc, add_comm 1]
    simp only [← hS, mem_product, mem_filter, mem_univ, true_and, eval_rename, comp_assoc, E.symm_comp_self, comp_id, map_sub, sub_eq_zero]
    exact ⟨(val 0 L).trans ((h 0 (by omega)).trans (val 0 R).symm), (val 1 L).trans ((h 1 (by omega)).trans (val 1 R).symm)⟩
  · rintro ⟨j, i, a⟩ ⟨j', i', a'⟩ e
    obtain rfl : i = i' := Fin.ext ((List.Nodup.getElem_inj_iff apart (hi := by simp) (hj := by simp)).1 (by simpa using (Prod.ext_iff.1 e).1))
    obtain ⟨x, y⟩ := (digit_eq a.2 a'.2).1 (Prod.ext_iff.1 e).2
    rw [show j = j' from Fin.ext x, Fin.ext y]
  · rw [errSets, mul_div_assoc, card_product, Fintype.card_prod, Fintype.card_fin, two_mul, pow_add, Nat.cast_mul, ← div_mul_div_comm, sq]
    gcongr

namespace RulesKit
theorem rowsFlat_sound {a groups b args shape V top h} : Sound G σ ρ now ((Rule.rowsFlat a groups b args shape V top h).apply book facts) :=
  sound_when fun ⟨h1, h2, h3⟩ => by
    props
    intro ha hb l hl
    rw [List.nodup_cons] at h1
    obtain ⟨e, he, rfl⟩ := all_flat h1.2 hl
    refine (hb _ (inShape_val h2 he)).imp fun v => .imp_right (Eq.trans ?_)
    rw [limbRow, limbRow, if_neg h.top.succ_ne_zero, if_neg h.top.succ_ne_zero]
    refine List.map_congr_left fun i hi => ?_
    have := holds_equal.1 ha _ (he.update (Nat.le_of_lt_succ (List.mem_range.1 hi))) ρ (.refl _ _)
    simp only [Head.val, List.map_append, List.map_congr_left fun x m => Aff.val_update x (h3 x m) i, List.map_congr_left (l := groups.map radix) (f := Aff.val _) fun x m => Aff.val_update (e := e) x (v := h) (by
      obtain ⟨g, m', rfl⟩ := List.mem_map.1 m; exact fun y => h1.1 (List.mem_flatten.2 ⟨g, m', by simpa using y⟩)) i, sumT_cons, val_one] at this
    simpa using this
theorem rowsCounted_sound {pre parts V top c w} : Sound G σ ρ now ((Rule.rowsCounted pre parts V top c w).apply book facts) :=
  sound_some <| by
    simp only [Props.Holds, List.forall_mem_cons, List.forall_mem_map]
    props
    refine fun h => ⟨fun l₀ h₀ => ?_, fun q hq l₀ h₀ => ?_⟩ <;> obtain ⟨a, l, ha, hl, rfl⟩ := in_append h₀ <;> replace h := h a ha
    · obtain _ | @⟨v, _, _, _, hv, ⟨⟩⟩ := hl
      refine ⟨(σ c (a ++ [v])).val, by omega, Nat.cast_le.2 ?_, by simp⟩
      rw [← rowBag_length (σ := σ) parts w a, h.length_eq, rowsTallied_length, tallied_length]
      exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun v => (σ c (a ++ [v])).val) (List.mem_range.2 (by omega)))
    · obtain ⟨v, hv, e⟩ := List.mem_flatMap.1 (h.subset (List.mem_flatMap_of_mem hq (List.mem_map_of_mem (mem_box.2 hl))))
      exact ⟨v, Nat.le_of_lt_succ (List.mem_range.1 hv), List.eq_of_mem_replicate e⟩
theorem countRows_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {pre parts V top c w} : Sound G σ ρ now ((Rule.countRows pre parts V top c w).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    simp only [Props.Holds, List.forall_mem_map]
    props
    intro h a ha
    refine count_core (V := limbRow w (σ V)) (c := fun v => σ c (a ++ v)) ((rowBag_length parts _ _).trans_lt h2) (List.forall_mem_flatMap.2 fun q hq => List.forall_mem_map.2 fun l hl => h q hq _ (List.rel_append ha (mem_box.1 hl))) fun v hv => ?_
    rw [show σ c = _ from hf _ h1, Ghost.val, clip_inside (by exact List.rel_append ha (.cons hv .nil)), List.dropLast_concat, List.getLastD_concat, countRows]
theorem gap_val {x w j h a vs} {e : Env} (hw : w = 0 ∨ w = h.top + 1) (apart : h ∉ j :: vs) : sumT σ e (gapTerms x w j h a vs) ρ = rowGap w (ρ x) (e j) (limbRow w (σ a) (vs.map e)) := by
  rw [List.mem_cons, not_or] at apart
  rcases hw with rfl | rfl
  · simp [gapTerms, rowGap, limbRow, sub_eq_add_neg]
  · simp [gapTerms, rowGap, limbRow, sub_eq_add_neg, val_bound, map_update apart.2, Ne.symm apart.1, add_assoc]
    exact sum_congr rfl fun i hi => by simp [mem_range.1 hi]
theorem byRows_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {back all j k h as} : Sound G σ ρ now ((Rule.byRows back all j k h as).apply book facts) :=
  sound_when fun ⟨h1, h2, h3, h4⟩ ⟨hc, H⟩ => by
    let L a (s : Joined × Name) := rowBag σ s.1.x a s.1.listed.parts
    let R a (s : Joined × Name) := rowsTallied s.1.x (σ s.1.V) (fun v => σ s.1.c (a ++ v)) s.1.v.top
    have val s (hs : s ∈ all) {i a} (hi : In (i :: a) (tops (j :: as))) : (∀ u ≤ s.1.v.top, (σ s.1.c (a ++ [u])).val < 2 ^ (k.top + 1)) ∧
        (bag σ (i :: a) (s.1.parts.map fun q => (q.2.1, tops q.2.2))).prod = ((L a s).map (rowGap s.1.x (ρ s.2) i)).prod ∧
        prodBox [k.top, s.1.v.top] (fun l => σ s.1.N (i :: a ++ l)) = ((R a s).map (rowGap s.1.x (ρ s.2) i)).prod := by
      obtain ⟨hw, n1, n2⟩ := h4 s hs
      have := fun c a => hc c (List.mem_flatMap_of_mem hs a)
      simp only [Joined.rowClaims, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map] at this
      obtain ⟨hD, mid, hL⟩ := this
      obtain ⟨small, right⟩ := joined_core h3 n1.of_cons mid hi
      refine ⟨small, ?_, right.trans ?_⟩
      · simp only [L, bag, rowBag, Joined.listed, List.flatMap_map, List.map_flatMap, List.map_map]
        refine congrArg _ (List.flatMap_congr fun q hq => List.map_congr_left fun l hl => ?_)
        exact all_app (n2 q hq).of_cons (P := fun a l => σ q.2.1 (a ++ l) = rowGap s.1.x (ρ s.2) (a.headD 0) (limbRow s.1.x (σ q.1) (a.tail ++ l)))
          (fun e he => by simpa using (holds_leaf (hL q hq) he).trans (gap_val hw (List.nodup_cons.1 (n2 q hq)).1)) _ hi l (mem_box.1 hl)
      · simp only [R, rowsTallied, List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map, comp_def, List.map_replicate, List.prod_replicate, range_prod]
        refine prod_congr rfl fun u hu => congrArg (· ^ _) ?_
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at n1
        exact all_env2 n1.2.1.2.2.1 (P := fun i u => σ s.1.D [i, u] = rowGap s.1.x (ρ s.2) i (limbRow s.1.x (σ s.1.V) [u]))
          (fun e he => (holds_leaf hD he).trans (gap_val hw (by simp [n1.1.1, n1.1.2.2.2.1]))) i (Nat.lt_succ_of_le (List.forall₂_cons.1 hi).1) u (mem_range.1 hu)
    have even {i a} (hi : In (i :: a) (tops (j :: as))) : (bag σ (i :: a) (all.flatMap (·.1.parts.map fun q => (q.2.1, tops q.2.2)))).prod = (bag σ (i :: a) (all.map fun s => (s.1.N, [k.top, s.1.v.top]))).prod ↔
        (all.map fun s => ((L a s).map (rowGap s.1.x (ρ s.2) i)).prod).prod = (all.map fun s => ((R a s).map (rowGap s.1.x (ρ s.2) i)).prod).prod := by
      rw [← List.map_congr_left fun s hs => (val s hs hi).2.1, ← List.map_congr_left fun s hs => (val s hs hi).2.2, bag_prod _ (all.map _), List.map_map, bag, List.flatMap_assoc, List.flatMap_def,
        List.prod_flatten, List.map_map]
      rfl
    have counted (s : Joined × Name) : (if s.1.x = 0 then Debt.counted (tops as) s.1.listed.parts s.1.V s.1.v.top s.1.c else .countedRows (tops as) s.1.listed.parts s.1.V s.1.v.top s.1.c s.1.x).Holds G σ ↔
        ∀ a, In a (tops as) → (L a s).Perm (R a s) := by
      split; swap; rfl
      rename_i zero
      refine forall₂_congr fun a _ => ?_
      rw [← List.map_perm_map_iff (f := fun x => [x]) List.singleton_injective]
      simp only [L, R, bag, rowBag, tallied, rowsTallied, limbRow, if_pos zero, List.map_flatMap, List.map_map, List.map_replicate, comp_def]
    refine ⟨nofun, ?_⟩
    cases back <;> simp only [Bool.false_eq_true, if_false, if_true, List.forall_mem_singleton, List.forall_mem_map, counted] at H ⊢
    · intro s hs a ha
      refine hf _ (h1 nofun) a ha (List.forall_mem_map.2 fun s hs => (val s hs (.cons j.top.zero_le ha)).1) (fun i hi => ?_) _ (List.mem_map_of_mem hs)
      have : In (i :: a) (tops (j :: as)) := .cons (by omega) ha
      rw [List.map_map, List.map_map]; exact (even this).1 (H _ this)
    · rintro _ (_ | ⟨hi, ha⟩)
      exact (even (.cons hi ha)).2 (congrArg _ (List.map_congr_left fun s hs => (List.Perm.map _ (H s hs _ ha)).prod_eq))
end RulesKit
end KL
