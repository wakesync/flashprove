-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/More2.lean: sets, counts and product trees. -/
import KL.More
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
variable {p : ℕ} [Big p] {G : Ground p} {σ σ' : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {book : Book} {facts : List Fact}
theorem bag_congr {parts : Parts} (h : ∀ q ∈ parts, σ q.1 = σ' q.1) (pre) : bag σ pre parts = bag σ' pre parts :=
  List.flatMap_congr fun q hq => by rw [h q hq]
theorem bag_reid (parts : Parts) (r : ℕ → ℕ) (pre) : bag σ pre (parts.map (Prod.map r id)) = bag (σ ∘ r) pre parts := List.flatMap_map ..
theorem bag_length (parts : Parts) (pre) : (bag σ pre parts).length = parts.size := by simp [bag, Parts.size, box_length]
theorem tallied_length (V c : List ℕ → ZMod p) (top) : (tallied V c top).length = ((List.range (top + 1)).map fun v => (c [v]).val).sum := by simp [tallied]
theorem tallied_le {V c : List ℕ → ZMod p} {top w} (small : ∀ v ≤ top, (c [v]).val < 2 ^ w) : (tallied V c top).length ≤ (top + 1) * 2 ^ w := by
  simpa using (tallied_length V c top).trans_le (List.sum_le_card_nsmul _ (2 ^ w) (List.forall_mem_map.2 fun v hv => (small v (Nat.le_of_lt_succ (List.mem_range.1 hv))).le))
theorem countsF_congr {pre V top} {parts : Parts} (h : ∀ q ∈ parts, σ q.1 = σ' q.1) : countsF σ pre parts V top = countsF σ' pre parts V top := by
  funext l; simp only [countsF, bag_congr h]
theorem setsF_congr {α : Type} {all : List α} {L R L' R' : α → List (ZMod p)} {x x'} (h : ∀ s ∈ all, L s = L' s ∧ R s = R' s ∧ x s = x' s) : setsF all L R x ↔ setsF all L' R' x' :=
  imp_congr (forall₂_congr fun j _ => by rw [List.map_congr_left fun s a => by rw [(h s a).1, (h s a).2.2], List.map_congr_left (f := fun s => ((R s).map _).prod) fun s a => by
    rw [(h s a).2.1, (h s a).2.2]]) (forall₂_congr fun s a => by rw [(h s a).1, (h s a).2.1])
open Polynomial in
/-- Products of monic polynomials in separate variables are equal only factor by factor. -/
theorem factors_eq {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [CommRing K] [IsDomain K] {L R : ι → List K}
    (h : ∏ i, ((L i).map (MvPolynomial.X i - MvPolynomial.C ·)).prod = ∏ i, ((R i).map (MvPolynomial.X i - MvPolynomial.C ·)).prod) (i : ι) : (L i).Perm (R i) := by
  let P (L : List K) : K[X] := ((L : Multiset K).map fun a => X - C a).prod
  have monic L : (P L).Monic := monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have key (L : ι → List K) : MvPolynomial.eval₂Hom (C.comp C) (fun j => if j = i then X else C X) (∏ i, ((L i).map (MvPolynomial.X i - MvPolynomial.C ·)).prod) =
      (P (L i)).map C * C (∏ j ∈ univ.erase i, P (L j)) := by
    rw [map_prod, ← mul_prod_erase _ _ (mem_univ i), map_prod]
    refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => ?_)
    · simp [P, map_list_prod, Polynomial.map_list_prod, comp_def]
    · simp [P, map_list_prod, comp_def, ne_of_mem_erase hj]
  have e := (key L).symm.trans (h ▸ key R)
  have lead := congrArg leadingCoeff e
  simp only [leadingCoeff_mul, ((monic _).map C).leadingCoeff, leadingCoeff_C, one_mul] at lead
  rw [lead, mul_left_inj' (C_ne_zero.2 (monic_prod_of_monic _ _ fun _ _ => monic _).ne_zero)] at e
  exact Multiset.coe_eq_coe.1 (by simpa only [P, roots_multiset_prod_X_sub_C] using congrArg roots (map_injective _ C_injective e))
open MvPolynomial in
theorem sets_catch (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) {counts : List ℕ} {α : Type} (all : List α) (lab : α → ℕ) (apart : (all.map lab).Nodup)
    (fit : ∀ s ∈ all, Made.points.fits (counts.getD (lab s) 0)) (few : counts.sum ≤ 2 ^ 60) (L R : α → List (ZMod p)) (d : α → ℕ) (size : ∀ s ∈ all, max (L s).length (R s).length ≤ d s) :
    Pr counts (fun raw => ¬ setsF all L R fun s => Made.points.val gen (raw (lab s))) ≤ up (errSets p (all.map d).sum) := by
  simp only [setsF, Classical.not_imp]
  refine Pr_unless fun no => ?_
  let A (L : α → List (ZMod p)) : MvPolynomial (Fin all.length) (ZMod p) := ∏ i, ((L all[i.1]).map (X i - C ·)).prod
  have deg L (h : ∀ s ∈ all, (L s).length ≤ d s) : (A L).totalDegree ≤ (all.map d).sum := by
    refine (totalDegree_finsetProd _ _).trans (le_trans (sum_le_sum fun i _ => (totalDegree_list_prod _).trans (le_trans ?_ (h _ (List.getElem_mem i.2)))) (Fin.sum_univ_fun_getElem all d).le)
    simpa using List.sum_le_card_nsmul _ 1 (List.forall_mem_map.2 (List.forall_mem_map.2 fun a _ => (totalDegree_sub _ _).trans (by simp)))
  have ne : A L - A R ≠ 0 := fun e => no fun s hs => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact factors_eq (L := fun i : Fin all.length => L all[i.1]) (R := fun i => R all[i.1]) (sub_eq_zero.1 e) ⟨i, hi⟩
  have sz := (schwartz_zippel_totalDegree ne univ).trans (div_le_div_of_nonneg_right (Nat.cast_le.2 ((totalDegree_sub _ _).trans
    (max_le (deg L fun s a => le_of_max_le_left (size s a)) (deg R fun s a => le_of_max_le_right (size s a))))) (by positivity))
  simp only [Fintype.piFinset_univ, card_univ, ZMod.card] at sz
  generalize hS : filter (fun x => eval x (A L - A R) = 0) univ = S at sz
  refine (Pr_mono fun raw h => ?_).trans ((CodesKit.law_count (p := p) (counts := counts) (fun i : Fin 2 × Fin all.length => (lab all[i.2.1], i.1)) (fun i j e => ?_)
    (fun i => i.1.2.trans_le (of_decide_eq_true (fit _ (List.getElem_mem i.2.2)))) few (fun x => (fun i => x (0, i), fun i => x (1, i)))
    (fun x y e => funext fun ⟨j, i⟩ => by fin_cases j; exacts [congrFun (congrArg Prod.fst e) i, congrFun (congrArg Prod.snd e) i]) (S ×ˢ S)).trans (up_mono ?_))
  · simp only [← Fin.prod_univ_fun_getElem] at h
    simpa [Made.val, Made.shape, clip, coinsOf, ← hS, A, sub_eq_zero, map_list_prod, comp_def] using And.intro (h 0 (by omega)) (h 1 (by omega))
  · refine Prod.ext (Fin.ext (Prod.ext_iff.1 e).2) (Fin.ext ((List.Nodup.getElem_inj_iff apart (hi := by simp) (hj := by simp)).1 ?_))
    simpa using (Prod.ext_iff.1 e).1
  · rw [errSets, mul_div_assoc, card_product, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, two_mul, pow_add, Nat.cast_mul, ← div_mul_div_comm, sq]
    gcongr

namespace RulesKit
def prodBox (s : List ℕ) (f : List ℕ → ZMod p) : ZMod p := ((box s).map f).prod
theorem prodBox_nil (f : List ℕ → ZMod p) : prodBox [] f = f [] := by simp [prodBox, box]
theorem prodBox_cons (n : ℕ) (ns : List ℕ) (f : List ℕ → ZMod p) : prodBox (n :: ns) f = ∏ i ∈ range (n + 1), prodBox ns fun l => f (i :: l) := by
  rw [prodBox, box]
  induction n + 1 with
  | zero => simp
  | succ n ih => simp [prod_range_succ, List.range_succ, ih, comp_def, prodBox]
theorem prodBox_congr {s : List ℕ} {f g : List ℕ → ZMod p} (h : ∀ l, In l s → f l = g l) : prodBox s f = prodBox s g :=
  congrArg List.prod (List.map_congr_left fun l hl => h l (mem_box.1 hl))
theorem prodBox_append : ∀ (s s' : List ℕ) (f : List ℕ → ZMod p), prodBox (s ++ s') f = prodBox s fun l => prodBox s' fun l' => f (l ++ l')
  | [], _, _ => by simp [prodBox_nil]
  | n :: s, s', f => by simp [prodBox_cons, prodBox_append s]
theorem prod_range_mul (f : ℕ → ZMod p) (a b : ℕ) : ∏ i ∈ range (a * b), f i = ∏ i ∈ range a, ∏ j ∈ range b, f (b * i + j) :=
  sum_range_mul (R := Additive (ZMod p)) f a b
theorem prodBox_flat : ∀ (s : List ℕ) (g : ℕ → ZMod p), prodBox s (fun l => g (flat s l)) = ∏ i ∈ range (volume s), g i
  | [], _ => by simp [prodBox_nil, flat]
  | n :: s, g => by
    rw [prodBox_cons, volume_cons, prod_range_mul]
    exact prod_congr rfl fun i _ => by simpa only [flat, mul_comm] using prodBox_flat s fun j => g (volume s * i + j)
theorem prodBox_list {α : Type} (s : List ℕ) (g : α → List ℕ → ZMod p) : ∀ as : List α, prodBox s (fun l => (as.map (g · l)).prod) = (as.map fun a => prodBox s (g a)).prod
  | [] => by simp [prodBox]
  | a :: as => by simp only [List.map_cons, List.prod_cons, ← prodBox_list s g as]; exact List.prod_map_mul
theorem prod_bag (f : ZMod p → ZMod p) (pre) : ∀ parts : Parts, ((bag σ pre parts).map f).prod = (parts.map fun q => prodBox q.2 fun l => f (σ q.1 (pre ++ l))).prod
  | [] => rfl
  | q :: parts => by rw [List.map_cons, List.prod_cons, ← prod_bag f pre parts]; simp [bag, prodBox, comp_def]
theorem bag_prod (j : List ℕ) (parts : Parts) : (bag σ j parts).prod = (parts.map fun q => prodBox q.2 fun l => σ q.1 (j ++ l)).prod := by
  simpa using prod_bag id j parts
theorem all_app {us vs : List Var} (h : (us ++ vs).Nodup) {P : List ℕ → List ℕ → Prop} (H : ∀ e, Ok e → P (us.map e) (vs.map e)) (l) (a : In l (tops us)) (l') (b : In l' (tops vs)) : P l l' := by
  obtain ⟨e, he, eq, -⟩ := In.exists_env h (l := l ++ l') (by simp only [tops, List.map_append]; exact List.rel_append a b) ok_zero
  obtain ⟨rfl, rfl⟩ := List.append_inj (List.map_append ▸ eq) (by simpa [tops] using a.length_eq.symm)
  exact H e he
theorem in_append {l s s' : List ℕ} (h : In l (s ++ s')) : ∃ a b, In a s ∧ In b s' ∧ l = a ++ b :=
  ⟨_, _, by simpa using List.forall₂_take s.length h, by simpa using List.forall₂_drop s.length h, (List.take_append_drop _ _).symm⟩
theorem range_prod (f : ℕ → ZMod p) (n : ℕ) : ((List.range n).map f).prod = ∏ i ∈ range n, f i := rfl

theorem level_sound {T' T j pre us post n} : Sound G σ ρ now ((Rule.level T' T j pre us post n).apply book facts) :=
  sound_when fun ⟨h2, h3⟩ => by
    props
    intro h i hi
    have := Nat.mul_pos (volume_pos (tops us)) h2
    simp only [bag_prod, List.map_singleton, List.prod_singleton, prodBox_append, prodBox_cons, Nat.sub_add_cancel this, prod_range_mul, ← prodBox_flat (tops us)]
    refine prodBox_congr fun l₁ a => prodBox_congr fun l₂ b => ?_
    rw [← range_prod, ← prodBox_list]
    refine prodBox_congr fun l₃ c => ?_
    obtain ⟨e, he, eq, -⟩ := In.exists_env h3 (l := i ++ (l₁ ++ (l₂ ++ l₃))) (by
      simp only [tops, List.map_append]; exact List.rel_append hi (List.rel_append a (List.rel_append b c))) ok_zero
    rw [← eq, holds_leaf h he]
    simp only [List.map_append] at eq
    obtain ⟨rfl, eq₀⟩ := List.append_inj eq (by simpa [tops] using hi.length_eq.symm)
    obtain ⟨rfl, eq'⟩ := List.append_inj eq₀ (by simpa [tops] using a.length_eq.symm)
    obtain ⟨rfl, rfl⟩ := List.append_inj eq' (by simpa [tops] using b.length_eq.symm)
    simp [prodF, comp_def, val_radix]
theorem pair_sound {T' Ts j vs} : Sound G σ ρ now ((Rule.pair T' Ts j vs).apply book facts) :=
  sound_when fun h2 => by
    props
    intro h i hi
    simp only [bag_prod, List.map_singleton, List.prod_singleton, List.map_map, comp_def, ← prodBox_list]
    exact prodBox_congr (all_app h2 (P := fun i l => (Ts.map (σ · (i ++ l))).prod = σ T' (i ++ l))
      (fun e he => by simpa [prodF, comp_def] using (holds_leaf h he).symm) i hi)
theorem cut_sound {T T₁ T₂ j v₁ v₂ post} : Sound G σ ρ now ((Rule.cut T T₁ T₂ j v₁ v₂ post).apply book facts) :=
  sound_when fun ⟨h2, h3⟩ => by
    props
    intro a b i hi
    have a := all_app h2 (P := fun i l => σ T₁ (i ++ l) = σ T (i ++ l)) (by simpa using holds_same.1 a) i hi
    have b := all_app h3 (P := fun i l => σ T₂ (i ++ l) = σ T (i ++ (v₁.top + 1 + l.headD 0) :: l.tail)) (fun e he => by simpa using holds_leaf b he) i hi
    simp only [bag_prod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, prodBox_congr a, prodBox_congr b]
    simp only [tops_cons, prodBox_cons, add_assoc _ v₂.top, prod_range_add _ (v₁.top + 1), List.headD_cons, List.tail_cons]
theorem regroup_sound {pre A B X L L' R} : Sound G σ ρ now ((Rule.regroup pre A B X L L' R).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    props
    intro a b
    have c : ∀ j, In j pre → (bag σ j L').prod = (bag σ j R).prod := fun j hj => by
      have := a j hj
      simp only [← b j hj, bag_prod, (h1.map _).prod_eq, (h2.map _).prod_eq, List.map_append, List.prod_append] at this ⊢
      rw [this]
    exact ⟨c, fun j hj => (c j hj).symm, fun j hj => (a j hj).symm⟩
theorem root_sound {a b j} : Sound G σ ρ now ((Rule.root a b j).apply book facts) :=
  sound_some <| by
    props
    exact fun h => holds_same.2 fun e he => by simpa [bag, box] using (h _ (In.env he j)).symm
theorem amongFlat_sound {a groups b args shape V top} : Sound G σ ρ now ((Rule.amongFlat a groups b args shape V top).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    props
    intro ha hb l hl
    obtain ⟨e, he, rfl⟩ := all_flat h1 hl
    exact (hb _ (inShape_val h2 he)).imp fun v => .imp_right fun h => (holds_equal.1 ha e he ρ (.refl _ _)).trans (by simpa using h)
theorem amongWithin_sound {a shape V top lo hi} : Sound G σ ρ now ((Rule.amongWithin a shape V top lo hi).apply book facts) :=
  sound_some <| by
    props
    intro ha hV l hl
    obtain ⟨v, hv, h⟩ := ha l hl
    exact h ▸ hV _ (.cons hv .nil)
theorem countedAmong_sound {pre parts V top c} : Sound G σ ρ now ((Rule.countedAmong pre parts V top c).apply book facts) :=
  sound_some <| by
    simp only [Props.Holds, List.forall_mem_cons, List.forall_mem_map]
    props
    refine fun h => ⟨fun l₀ h₀ => ?_, fun q hq l₀ h₀ => ?_⟩ <;> obtain ⟨a, l, ha, hl, rfl⟩ := in_append h₀ <;> replace h := h a ha
    · obtain _ | @⟨v, _, _, _, hv, ⟨⟩⟩ := hl
      refine ⟨(σ c (a ++ [v])).val, by omega, Nat.cast_le.2 ?_, by simp⟩
      rw [← bag_length (σ := σ) parts a, h.length_eq, tallied_length]
      exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun v => (σ c (a ++ [v])).val) (List.mem_range.2 (by omega)))
    · obtain ⟨v, hv, e⟩ := List.mem_flatMap.1 (h.subset (List.mem_flatMap_of_mem hq (List.mem_map_of_mem (mem_box.2 hl))))
      exact ⟨v, Nat.le_of_lt_succ (List.mem_range.1 hv), List.eq_of_mem_replicate e⟩
theorem count_core {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] {L : List α} {V : List ℕ → α} {c : List ℕ → ZMod p} {top : ℕ} (few : L.length < 2 ^ 127) (h : ∀ y ∈ L, ∃ v ≤ top, y = V [v])
    (hc : ∀ v ≤ top, c [v] = if ∀ u < v, V [u] ≠ V [v] then (L.count (V [v]) : ZMod p) else 0) : L.Perm ((List.range (top + 1)).flatMap fun v => List.replicate (c [v]).val (V [v])) := by
  refine List.perm_iff_count.2 fun y => ?_
  have key n (hn : n ≤ top + 1) : ((List.range n).flatMap fun v => List.replicate (c [v]).val (V [v])).count y = if ∃ v < n, V [v] = y then L.count y else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := Big.low (p := p)
      have := L.count_le_length (a := V [n])
      rw [List.range_succ, List.flatMap_append, List.count_append, ih (by omega), List.flatMap_singleton, List.count_replicate, hc n (by omega)]
      simp only [Nat.exists_lt_succ_right, beq_iff_eq]
      by_cases e : V [n] = y
      · subst e
        by_cases a : ∃ v < n, V [v] = V [n]
        · rw [if_neg (c := ∀ v < n, _) (by simpa using a)]; simp [a]
        · rw [if_pos (c := ∀ v < n, _) (by simpa using a), ZMod.val_cast_of_lt (by omega)]; simp [a]
      · simp [e]
  rw [key _ le_rfl]
  split
  · rfl
  · next no => exact List.count_eq_zero.2 fun hy => no ((h y hy).imp fun v a => ⟨Nat.lt_succ_of_le a.1, a.2.symm⟩)
theorem count_perm {L : List (ZMod p)} {V : List ℕ → ZMod p} {top : ℕ} (few : L.length < 2 ^ 127) (h : ∀ y ∈ L, ∃ v ≤ top, y = V [v]) : L.Perm (tallied V (countF L V top) top) :=
  count_core few h fun _ hv => by rw [countF, clip_inside (.cons hv .nil)]; congr
theorem count_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {pre parts V top c} : Sound G σ ρ now ((Rule.count pre parts V top c).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    simp only [Props.Holds, List.forall_mem_map]
    props
    intro h a ha
    simp only [show σ c = _ from hf _ h1, countsF, ← ha.length_eq, List.take_left', List.drop_left']
    exact count_perm ((bag_length parts _).trans_lt h2) (List.forall_mem_flatMap.2 fun q hq => List.forall_mem_map.2 fun l hl => h q hq _ (List.rel_append ha (mem_box.1 hl)))
theorem joined_core {s : Joined} {j k as} (h3 : k.top < 127) (h4 : (j :: as ++ [k, s.v]).Nodup) (h : ∀ c ∈ (s.claims j k as).tail.take 4, c.Holds σ ρ now) {i a} (hi : In (i :: a) (tops (j :: as))) :
    (∀ u ≤ s.v.top, (σ s.c (a ++ [u])).val < 2 ^ (k.top + 1)) ∧ prodBox [k.top, s.v.top] (fun l => σ s.N (i :: a ++ l)) = ∏ u ∈ range (s.v.top + 1), σ s.D [i, u] ^ (σ s.c (a ++ [u])).val := by
  obtain ⟨parts, V, c, b, x, D, P, N, v⟩ := s
  simp only [Joined.claims, List.tail_cons, List.take_succ_cons, List.forall_mem_cons] at *
  obtain ⟨hP, hN, hb, hc, -⟩ := h
  have kv : k ∉ as ++ [v] := by simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append] at h4 ⊢; grind
  have bits (e) (he : Ok e) := spelled_val (c := fun i => σ b (i :: (as ++ [v]).map e)) (x := σ c ((as ++ [v]).map e)) h3
    (fun i hi => by simpa only [List.map_cons, update_self, map_update kv] using holds_bits.1 hb _ (he.update (Nat.le_of_lt_succ hi))) ((holds_leaf hc he).trans (by simp [sumT, comp_def]))
  have small : ∀ u ≤ v.top, (σ c (a ++ [u])).val < 2 ^ (k.top + 1) := fun u hu =>
    all_app h4 (P := fun a l => (σ c (a.tail ++ l.tail)).val < 2 ^ (k.top + 1)) (fun e he => by simpa using (bits e he).1) _ hi [0, u] (.cons k.top.zero_le (.cons hu .nil))
  refine ⟨small, ?_⟩
  have := all_app h4 (P := fun a l => σ N (a ++ l) = σ D (a.headD 0 :: l.tail) ^ (2 ^ l.headD 0 * if (σ c (a.tail ++ l.tail)).val.testBit (l.headD 0) then 1 else 0)) (fun e he => by
    have q : σ P [e j, e k, e v] = σ D [e j, e v] ^ 2 ^ e k := (holds_leaf hP he).trans (by
      simp [sumT, comp_def, ← List.sum_toFinset _ List.nodup_range, he k])
    rw [← List.map_append]
    refine (holds_leaf hN he).trans ?_
    have := (bits e he).2 _ (he.lt k)
    simp only [List.map_append, List.map_cons, List.map_nil] at this
    split_ifs at this with g <;> simp [this, q, g]) _ hi
  refine (prodBox_congr this).trans ?_
  simp only [tops_cons, tops_nil, prodBox_cons, prodBox_nil, List.headD_cons, List.tail_cons]
  rw [prod_comm]
  refine prod_congr rfl fun u hu => ?_
  rw [prod_pow_eq_pow_sum]
  exact congrArg _ ((sum_bits _ _).trans (Nat.mod_eq_of_lt (small u (Nat.le_of_lt_succ (mem_range.1 hu)))))
theorem joined_val {s : Joined} {j k as} (h3 : k.top < 127) (h4 : (j :: as ++ [k, s.v]).Nodup) (h5 : ∀ q ∈ s.parts, (j :: as ++ q.2.2).Nodup)
    (h : ∀ c ∈ s.claims j k as, c.Holds σ ρ now) {i a} (hi : In (i :: a) (tops (j :: as))) : (∀ u ≤ s.v.top, (σ s.c (a ++ [u])).val < 2 ^ (k.top + 1)) ∧
      (bag σ (i :: a) (s.parts.map fun q => (q.2.1, tops q.2.2))).prod = ((bag σ a s.listed.parts).map (σ s.x [i] - ·)).prod ∧
      prodBox [k.top, s.v.top] (fun l => σ s.N (i :: a ++ l)) = ((tallied (σ s.V) (fun v => σ s.c (a ++ v)) s.v.top).map (σ s.x [i] - ·)).prod := by
  obtain ⟨small, right⟩ := joined_core h3 h4 (fun c m => h c (List.mem_of_mem_tail (List.mem_of_mem_take m))) hi
  simp only [Joined.claims, List.forall_mem_cons, List.forall_mem_map, Joined.listed] at *
  obtain ⟨hD, -, -, -, -, hL⟩ := h
  refine ⟨small, ?_, right.trans ?_⟩
  · rw [bag_prod, prod_bag, List.map_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun q hq => prodBox_congr (all_app (h5 q hq) (P := fun a l => σ q.2.1 (a ++ l) = σ s.x [a.headD 0] - σ q.1 (a.tail ++ l))
      (fun e he => by simpa [sub_eq_add_neg] using holds_leaf (hL q hq) he) _ hi))
  · simp only [tallied, List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map, comp_def, List.map_replicate, List.prod_replicate, range_prod]
    refine prod_congr rfl fun u hu => congrArg (· ^ _) ?_
    simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at h4
    exact all_env2 h4.1.2.2.1 (P := fun i u => σ s.D [i, u] = σ s.x [i] - σ s.V [u])
      (fun e he => (holds_leaf hD he).trans (by simp [sub_eq_add_neg])) i (Nat.lt_succ_of_le (List.forall₂_cons.1 hi).1) u (mem_range.1 hu)
theorem bySets_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {back all j k as} : Sound G σ ρ now ((Rule.bySets back all j k as).apply book facts) :=
  sound_when fun ⟨h1, h2, h3, h4⟩ ⟨hc, h⟩ => by
    have val s (hs : s ∈ all) := @joined_val _ _ σ ρ now s j k as h3 (h4 s hs).1 (h4 s hs).2 fun c a => hc c (List.mem_flatMap_of_mem hs a)
    have even {i a} (hi : In (i :: a) (tops (j :: as))) : (bag σ (i :: a) (all.flatMap (·.parts.map fun q => (q.2.1, tops q.2.2)))).prod = (bag σ (i :: a) (all.map fun s => (s.N, [k.top, s.v.top]))).prod ↔
        (all.map fun s => ((bag σ a s.listed.parts).map (σ s.x [i] - ·)).prod).prod = (all.map fun s => ((tallied (σ s.V) (fun v => σ s.c (a ++ v)) s.v.top).map (σ s.x [i] - ·)).prod).prod := by
      rw [← List.map_congr_left fun s hs => (val s hs hi).2.1, ← List.map_congr_left fun s hs => (val s hs hi).2.2, bag_prod _ (all.map _), List.map_map, bag, List.flatMap_assoc, List.flatMap_def,
        List.prod_flatten, List.map_map]
      rfl
    refine ⟨nofun, ?_⟩
    cases back <;> simp only [Bool.false_eq_true, if_false, if_true, List.forall_mem_singleton, List.forall_mem_map, Debt.Holds] at h ⊢
    · intro s hs a ha
      refine hf _ (h1 nofun) a ha (List.forall_mem_map.2 fun s hs => (val s hs (.cons j.top.zero_le ha)).1) (fun i hi => ?_) _ (List.mem_map_of_mem hs)
      have : In (i :: a) (tops (j :: as)) := .cons (by omega) ha
      rw [List.map_map, List.map_map]; exact (even this).1 (h _ this)
    · rintro _ (_ | ⟨hi, ha⟩)
      exact (even (.cons hi ha)).2 (congrArg _ (List.map_congr_left fun s hs => (List.Perm.map _ (h s hs _ ha)).prod_eq))
end RulesKit
end KL
