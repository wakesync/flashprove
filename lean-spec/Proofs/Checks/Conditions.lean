-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.RecipeEq
import Proofs.Checks.ScriptsEq

/-! The page's conditions, rules and forced arrays are the implementation's. -/
open Statements Finset
noncomputable section
namespace Check
variable [KL.Big modulus]
theorem holds_map {F K : Type} [CommRing F] [CommRing K] (ψ : F →+* K) (bij : Function.Bijective ψ) {τ : Arrays F} {τ' : Arrays K} {κ : CoinTable F} {ρ : CoinTable K} (h : ∀ i l, ψ (τ i l) = τ' i l)
    (k : ∀ j i, ψ (κ j i) = ρ j i) (t) (c : KL.Claim) :
    (∀ e : KL.Var → ℕ, (∀ v, e v ≤ v.top) → ∀ κ' : CoinTable F, (∀ j, j.1 < t → κ' j = κ j) → sumOverCube τ c.terms e c.pending κ' = 0) ↔ c.Holds τ' ρ t := by
  refine forall₂_congr fun e _ => ⟨fun a ρ' x => ?_, fun a κ' x => bij.1 ?_⟩
  · choose inv back using bij.2
    rw [← cube_map ψ h _ _ _ (fun j i => inv (ρ' j i)) _ fun _ _ => back _, a _ fun j m => funext fun i => bij.1 (by rw [back, x j m, k]), map_zero]
  · rw [cube_map ψ h _ _ _ _ _ fun _ _ => rfl, map_zero]; exact a _ fun j m => funext fun i => by rw [x j m, k]
theorem under_map {F K : Type} [CommRing F] [CommRing K] (ψ : F →+* K) (bij : Function.Bijective ψ) (σ : Arrays Scalar) {τ : Arrays F} {τ' : Arrays K} (h : ∀ i l, ψ (τ i l) = τ' i l) (o : KL.Over) :
    ((∀ i shape low high, (i, shape, low, high) ∈ o.given → ∀ l ∈ indicesWithin shape, ∃ n : ℤ, low ≤ n ∧ n ≤ high ∧ σ i l = n) →
      ∀ e : KL.Var → ℕ, (∀ v, e v ≤ v.top) → ∀ κ' : CoinTable F, (∀ j, j.1 < o.now → κ' j = fun i => τ j.2 [i]) → sumOverCube τ o.c.terms e o.c.pending κ' = 0) ↔
    (o.given.Hold σ → o.c.On τ' o.now) := by
  refine imp_congr ?_ (holds_map ψ bij h (κ := fun j i => τ j.2 [i]) (fun _ _ => h _ _) _ _)
  simp only [boxes, KL.mem_box, KL.Bounds.Hold, Prod.forall]; rfl
theorem further_iff (G : KL.Ground modulus) (pt : G.pt = codePoint) (σ : Arrays Scalar) (d : KL.Debt)
    (other : ¬d matches .within .. | .among .. | .ranged _ | .format) : FurtherCondition σ d ↔ d.Holds G σ := by
  have same {F : Type} [CommRing F] : Function.Bijective (RingHom.id F) := Function.bijective_id
  have bag (l parts) : KL.rowBag σ 0 l parts = (KL.bag σ l parts).map ([·]) := by simp [KL.rowBag, KL.bag, KL.limbRow, List.map_flatMap, Function.comp_def]
  cases d
  case within | among | ranged | format => exact absurd rfl other
  case «over» o => exact under_map ψE ψE_bij σ (view_eq σ) o
  case third log o => cases log; exacts [under_map ψG ψG_bij σ (viewG_eq σ) o, under_map _ same σ (viewL_eq σ) o]
  case late q o => cases q <;> exact under_map _ same σ (congrFun₂ (ints_eq σ _)) o
  case follows => simp only [FurtherCondition, determined_eq, cube_id]; rfl
  case single T outer =>
    have a := meets_iff (KL.listed σ outer) T true; have b := meets_iff (KL.listed σ outer) T false
    simp only [FurtherCondition, KL.Debt.Holds, KL.Chart.Single, vol_eq, boxes, KL.mem_box, terms_self, ints_eq, KL.val_radix, flat_eq, Bool.forall_bool, ← a, ← b, or_imp, forall_and]
    exact and_congr .rfl (by tauto)
  all_goals simp only [FurtherCondition, KL.Debt.Holds, allBut_iff, boxes, KL.mem_box, pt]
  case member =>
    simp only [Finset.sum_Ico_eq_sum_range, Nat.sub_zero, Nat.zero_add, Finset.mem_Ico]
    exact ⟨fun ⟨w, a, b⟩ => ⟨fun l => w (l.getD 1 0) (l.headD 0), a, fun s m c x y => b s m c ⟨y, x⟩⟩, fun ⟨u, a, b⟩ => ⟨fun r k => u [k, r], a, fun s m c x => b s m c x.2 x.1⟩⟩
  case good => simp only [Finset.sum_Ico_eq_sum_range, Nat.sub_zero, Nat.zero_add]; rfl
  case shaped => rw [within_clip fun _ _ => rfl]
  case near => exact exists_congr fun _ => and_comm
  case far => exact forall_congr' fun z => ⟨fun h B a b c => h b ⟨B, a, c⟩, fun h b ⟨B, a, c⟩ => h B a b c⟩
  case counted s parts j top c =>
    refine forall₂_congr fun l _ => .trans (b := (KL.rowBag σ 0 l parts).Perm ((KL.tallied (σ j) (fun v => σ c (l ++ v)) top).map ([·]))) ?_ ?_
    · simp [KL.tallied, List.map_flatMap, KL.rowBag, KL.limbRow]
    · rw [bag]; exact List.map_perm_map_iff fun _ _ => List.singleton_inj.1
  case balance s A B =>
    refine forall₂_congr fun l _ => .trans (b := (KL.rowBag σ 0 l A).flatten.prod = (KL.rowBag σ 0 l B).flatten.prod) .rfl ?_
    simp only [bag, ← List.flatMap_def, List.flatMap_singleton']
  all_goals rfl
theorem one_debt (G : KL.Ground modulus) (pt : G.pt = codePoint) (σ : Arrays Scalar) (d : KL.Debt) {P} (f : P (σ 5) ↔ G.Format (σ 5)) : rulesOf [] [⟨[], [d]⟩] 0 σ P ↔ d.Holds G σ := by
  simp only [rulesOf, List.not_mem_nil, false_imp_iff, implies_true, true_and, List.forall_mem_singleton]
  split
  case h_5 a b c e => exact further_iff G pt σ d (by cases d <;> first | exact Bool.false_ne_true | exact (a _ _ _ _ rfl).elim | exact (b _ _ _ _ rfl).elim | exact (c _ _ _ _ rfl).elim | exact (e rfl).elim)
  all_goals simp only [KL.Debt.Holds, boxes, KL.mem_box, terms_self, ints_eq]
  case h_1 => rfl
  case h_3 => rfl
  case h_4 => exact f
theorem rules_iff (G : KL.Ground modulus) (pt : G.pt = codePoint) (base) (Rs : List KL.Props) (pub σ : Arrays Scalar) {P} (f : P (σ 5) ↔ G.Format (σ 5)) :
    rulesOf base Rs pub σ P ↔ (∀ i ∈ base, σ i = pub i) ∧ ∀ R ∈ Rs, R.Holds G σ 0 0 := by
  refine and_congr_right' (forall₂_congr fun R m => and_congr (forall₂_congr fun c _ => vanishes_iff σ c) (forall₂_congr fun d k => ?_))
  refine Iff.trans ?_ (one_debt G pt σ d f)
  simp only [rulesOf, List.not_mem_nil, false_imp_iff, implies_true, true_and, List.forall_mem_singleton]
omit [KL.Big modulus] in
theorem arrays_iff (R : KL.Props) (i) : i ∈ arraysOfRules R ↔ i ∈ R.ids := by
  have coins (now) (ts : List KL.Term) : ((KL.names ts).filter (·.1 < now)).map (·.2) = ts.flatMap (·.fs.flatMap fun
      | (.vec k, _) | (.pow k _, _) | (.bit k _, _) => if k.1 < now then [k.2] else [] | _ => []) := by
    simp only [KL.names, List.filter_flatMap, List.map_flatMap]
    congr; funext t; congr; funext ⟨f, _⟩; cases f <;> simp [KL.Head.names, List.filter_cons] <;> split <;> rfl
  simp only [arraysOfRules, KL.Props.ids, ScriptsEq.ids_eq, List.mem_append, List.mem_flatMap (l := R.debts)]
  refine or_congr_right (exists_congr fun d => and_congr_right' ?_)
  cases d <;> simp only [KL.Debt.ids, KL.Over.ids, KL.Claim.reads, coins, KL.Word.ids, List.map_append, List.mem_append] <;> first | rfl | exact or_comm | exact or_congr_right or_comm
theorem forced_eq (G : KL.Ground modulus) (pt : G.pt = codePoint) (σ : Arrays Scalar) (i R inner j s) :
    forcedArray G.Format σ R inner j s = KL.ghostVal G σ (.forced i R inner j s) := by
  refine within_clip fun l _ => congrArg (fun P : Arrays Scalar → Prop => Classical.epsilon P j l) (funext fun τ => propext ?_)
  simp [rules_iff G pt _ _ σ τ .rfl, arrays_iff]
end Check
