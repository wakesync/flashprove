-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldLine.lean: the points of a line of tables at which a code word fits without coming from a pair. -/
import KL.FoldCount
set_option linter.unusedSectionVars false
namespace KL.Single
open Finset Function FlashProve Polynomial CodesKit
variable {F Row : Type} [Field F] {len : ℕ}
abbrev Words (F Row : Type) [Field F] (len : ℕ) := Row → degreeLT F len
noncomputable def col (x : F) : Words F Row len →ₗ[F] Row → F := .pi fun r => (leval x).comp ((degreeLT F len).subtype.comp (.proj r))
theorem col_at (x : F) (c : Words F Row len) (r) : col x c r = (c r).1.eval x := rfl
noncomputable def cols {m : ℕ} (z : Fin m → F) : Words F Row len →ₗ[F] Fin m → Row → F := .pi fun j => col (z j)
theorem low (c : Words F Row len) (r) : (c r).1.degree < len := mem_degreeLT.1 (c r).2
open Classical in
theorem rare [Fintype F] (m : ℕ) (d : Words F Row len) (ne : d ≠ 0) : #{z : Fin m → F | cols z d = 0} ≤ len ^ m := by
  obtain ⟨r, ne⟩ := Function.ne_iff.1 ne
  have ne : (d r).1 ≠ 0 := fun e => ne (Subtype.ext e)
  refine (card_le_card (t := Fintype.piFinset fun _ => (d r).1.roots.toFinset) fun z hz => Fintype.mem_piFinset.2 fun j => ?_).trans ?_
  · exact Multiset.mem_toFinset.2 ((mem_roots ne).2 (congrFun (congrFun (mem_filter.1 hz).2 j) r))
  · rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_le_iff_degree_le.2 (low d r).le))) _

variable (pt : ℕ → F) (C : Code) {m : ℕ}
def On (B : Finset ℕ) (u : ℕ → Row → F) (c : Words F Row C.len) : Prop := ∀ i < C.n, i ∉ B → u i = col (pt i) c
/-- A word within C.e of the line's point x fits the answers, which φ reads, and lies on no fitting pair within e. -/
def Stray {Y : Type} [AddCommGroup Y] [Module F Y] (e : ℕ) (φ : Words F Row C.len →ₗ[F] Y) (u₀ u₁ : ℕ → Row → F) (y₀ y₁ : Y) (x : F) : Prop :=
  ∃ c, (∃ B, #B ≤ C.e ∧ On pt C B (u₀ + x • u₁) c) ∧ φ c = y₀ + x • y₁ ∧
    ¬ ∃ c₀ c₁ B, #B ≤ e ∧ On pt C B u₀ c₀ ∧ On pt C B u₁ c₁ ∧ φ c₀ = y₀ ∧ φ c₁ = y₁ ∧ c = c₀ + x • c₁
variable {pt C} (inj : Injective fun i : Fin C.n => pt i) (h : C.johnson)
include inj h
theorem list (u : ℕ → Row → F) : ∃ L : Finset (Words F Row C.len), #L ≤ C.list ∧ ∀ c B, #B ≤ C.e → On pt C B u c → c ∈ L := by
  obtain ⟨L, size, -, mem⟩ := lists inj h fun r i => u i r
  have one : Injective fun (c : Words F Row C.len) r => (c r).1 := fun _ _ e => funext fun r => Subtype.ext (congrFun e r)
  refine ⟨L.preimage _ one.injOn, (card_le_card_of_injOn _ (fun c hc => mem_preimage.1 hc) one.injOn).trans size, fun c B few lies => mem_preimage.2 ?_⟩
  convert mem (fun r => (c r).1.coeff) B few fun i hi hB r => by rw [evalF_coeff (low c r), lies i hi hB, col_at] using 2 with r
  ext k; rw [coeff_polyOf]; split
  · rfl
  · exact (degree_lt_iff_coeff_zero _ _).1 (low c r) k (by omega)
theorem On.same {B u} {c c' : Words F Row C.len} (few : #B ≤ C.e) (a : On pt C B u c) (b : On pt C B u c') : c = c' := funext fun r => Subtype.ext <| by
  have := exact_iff.1 (johnson_iff.1 h).1
  have large : (C.len : WithBot ℕ) ≤ #(off C.n B) := by exact_mod_cast le_trans (by omega) (card_off C.n B few)
  exact eq_of_degrees_lt_of_eval_index_eq (off C.n B) inj.injOn ((low c r).trans_le large) ((low c' r).trans_le large) fun i hi =>
    congrFun ((a i i.2 (mem_off.1 hi)).symm.trans (b i i.2 (mem_off.1 hi))) r
variable [Fintype F] {R : Type} (all : Finset R) (u₀ u₁ : R → ℕ → Row → F) {e τ : ℕ} (le : C.e ≤ e) (room : strayTop e C.e < τ)
  {Y : Type} [AddCommGroup Y] [Module F Y] (φ : (Fin m → F) → Words F Row C.len →ₗ[F] Y) (finer : ∀ z d, φ z d = 0 → cols z d = 0)
include le room finer
open Classical in
/-- But for few outside points, the strays within sets X of k points are at most τ in the mean. -/
theorem strays (X : R → Finset F) {k : ℕ} (few : ∀ ρ, #(X ρ) ≤ k) : ∃ S : Finset (Fin m → F), #S * triples (strayTop e C.e) τ ≤ (k * C.list) ^ 3 * C.len ^ m ∧
    ∀ z ∉ S, ∀ y₀ y₁ : R → _, ∑ ρ ∈ all, #{x ∈ X ρ | Stray pt C e (φ z) (u₀ ρ) (u₁ ρ) (y₀ ρ) (y₁ ρ) x} ≤ τ * #all := by
  choose L size mem using list (Row := Row) inj h
  obtain ⟨S, a, b⟩ := mean_le all φ (fun d ne => (card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, finer z d (mem_filter.1 hz).2⟩).trans (rare m d ne)) (fun ρ => (X ρ).biUnion fun x => {x} ×ˢ L (u₀ ρ + x • u₁ ρ))
    (fun ρ => (card_biUnion_le_card_mul _ _ _ fun x _ => by simpa using size _).trans (Nat.mul_le_mul_right C.list (few ρ))) room
  refine ⟨S, a, fun z out y₀ y₁ => b z out _ fun ρ _ => ?_⟩
  choose! c near fit no using fun x (hx : Stray pt C e (φ z) (u₀ ρ) (u₁ ρ) (y₀ ρ) (y₁ ρ) x) => hx
  refine ⟨c, _, _, fun x hx => ⟨mem_biUnion.2 ⟨x, (mem_filter.1 hx).1, ?_⟩, fit x (mem_filter.1 hx).2⟩, fun c₀ c₁ a₀ a₁ A sub lies => ?_⟩
  · obtain ⟨B, few, lies⟩ := near x (mem_filter.1 hx).2
    simpa using mem _ _ B few lies
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  refine line_holds (n := C.n) (fun i => u₀ ρ i - col (pt i) c₀) (fun i => u₁ ρ i - col (pt i) c₁) (fun B few both => no x (mem_filter.1 (sub hx)).2
    ⟨c₀, c₁, B, few, fun i hi hB => sub_eq_zero.1 (both i hi hB).1, fun i hi hB => sub_eq_zero.1 (both i hi hB).2, a₀, a₁, lies x hx⟩) A le fun x hx => ?_
  refine (near x (mem_filter.1 (sub hx)).2).imp fun B g => ⟨g.1, fun i hi hB => ?_⟩
  have := g.2 i hi hB
  rw [lies x hx, map_add, map_smul, Pi.add_apply, Pi.smul_apply] at this
  rw [smul_sub, sub_add_sub_comm, this, sub_self]
open Classical in
/-- With the bound on a line's bad points the outside points need less, and the strays are a list more. -/
theorem strays_line [Finite Row] : ∃ S : Finset (Fin m → F), #S * triples (strayTop e C.e) τ ≤ (C.line * C.list) ^ 3 * C.len ^ m ∧
    ∀ z ∉ S, ∀ y₀ y₁ : R → _, ∑ ρ ∈ all, #{x | Stray pt C e (φ z) (u₀ ρ) (u₁ ρ) (y₀ ρ) (y₁ ρ) x} ≤ (τ + C.list) * #all := by
  obtain ⟨S, a, b⟩ := strays inj h all u₀ u₁ le room φ finer _ fun ρ => (Set.ncard_eq_toFinset_card _).symm.trans_le (lines h inj (fun r i => u₀ ρ i r) fun r i => u₁ ρ i r)
  refine ⟨S, a, fun z out y₀ y₁ => le_trans ?_ ((Nat.add_le_add_right (b z out y₀ y₁) _).trans_eq (add_mul ..).symm)⟩
  rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun ρ _ => ?_
  obtain ⟨L, size, mem⟩ := list inj h fun i => Sum.elim (u₀ ρ i) (u₁ ρ i)
  let meets (P : Words F (Row ⊕ Row) C.len) : Finset F := {x | ¬ (φ z (P ∘ .inl) = y₀ ρ ∧ φ z (P ∘ .inr) = y₁ ρ) ∧ φ z (P ∘ .inl) + x • φ z (P ∘ .inr) = y₀ ρ + x • y₁ ρ}
  refine (card_le_card fun x hx => ?_).trans ((card_union_le _ (L.biUnion meets)).trans (Nat.add_le_add_left ((card_biUnion_le_card_mul _ _ 1 fun P _ => ?_).trans (by omega)) _))
  · refine mem_union.2 (or_iff_not_imp_left.2 fun good => ?_)
    obtain ⟨c, ⟨B, few, lies⟩, fit, no⟩ := id (mem_filter.1 hx).2
    have both := by_contra fun none => good (mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨off C.n B, card_off _ _ few,
      fun r => ⟨c r, low c r, fun i hi => congrFun (lies i i.2 (mem_off.1 hi)) r⟩, none⟩, (mem_filter.1 hx).2⟩)
    choose P₀ d₀ v₀ using fun r => (both r).1
    choose P₁ d₁ v₁ using fun r => (both r).2
    have o₀ : On pt C B (u₀ ρ) fun r => ⟨P₀ r, mem_degreeLT.2 (d₀ r)⟩ := fun i hi hB => funext fun r => v₀ r ⟨i, hi⟩ (mem_off.2 hB)
    have o₁ : On pt C B (u₁ ρ) fun r => ⟨P₁ r, mem_degreeLT.2 (d₁ r)⟩ := fun i hi hB => funext fun r => v₁ r ⟨i, hi⟩ (mem_off.2 hB)
    generalize (fun r => Subtype.mk (P₀ r) _) = c₀ at o₀
    generalize (fun r => Subtype.mk (P₁ r) _) = c₁ at o₁
    obtain rfl : c = c₀ + x • c₁ := On.same inj h few lies fun i hi hB => by rw [map_add, map_smul, ← o₀ i hi hB, ← o₁ i hi hB]; rfl
    refine mem_biUnion.2 ⟨Sum.elim c₀ c₁, mem _ B few fun i hi hB => funext (Sum.rec (congrFun (o₀ i hi hB)) (congrFun (o₁ i hi hB))),
      mem_filter.2 ⟨mem_univ _, fun g => no ⟨c₀, c₁, B, few.trans le, o₀, o₁, g.1, g.2, rfl⟩, ?_⟩⟩
    rw [← fit, map_add, map_smul]; rfl
  · rcases (meets P).eq_empty_or_nonempty with e | ⟨x, hx⟩
    · simp [e]
    exact line_holds (n := 1) (a := 0) (b := 0) (fun _ => φ z (P ∘ .inl) - y₀ ρ) (fun _ => φ z (P ∘ .inr) - y₁ ρ)
      (fun B few g => (mem_filter.1 hx).2.1 (by simpa only [sub_eq_zero] using g 0 one_pos (by simp [card_eq_zero.1 (Nat.le_zero.1 few)]))) _ le_rfl
      fun x hx => ⟨∅, le_rfl, fun _ _ _ => by rw [smul_sub, sub_add_sub_comm, (mem_filter.1 hx).2.2, sub_self]⟩
end KL.Single
