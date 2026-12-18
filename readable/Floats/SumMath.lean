-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The spelled sum of a late claim as an integer polynomial. -/
import Floats.Carries
import Floats.Runs
import Direct.Match
import KL.ExactKit
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable
open Direct Finset Polynomial KL
variable [Setting] {R S : Type} [CommRing R] [CommRing S]
local notation "c" => cardCount
namespace LateSum.V
variable {x : LateSum.V} {z z' : Tabs R} {w w' : Number → List ℕ → R}
variable (x z z' w w') in
/-- The terms read the same. -/
structure Agrees : Prop where
  tables : ∀ y ∈ LateSum.claims.V x, let t := y.1; ∀ card < c, ∀ j1 < t.J1, ∀ p < t.A, ∀ j2 < t.J2, ∀ row < Table.rows.V t, ∀
      lane < 32,
    t.slab.entry z card j1 p j2 row lane = t.slab.entry z' card j1 p j2 row lane
  weights : ∀ y ∈ x.weights, let u := y.1; ∀ n < c * (y.2.1.shape.prod / c) * y.2.2.shape.prod, if u.bits = 0
    then ∀ l < 4, z u.commitment [u.part, n, l] = z' u.commitment [u.part, n, l] else z u.commitment [u.part, n] = z'
        u.commitment [u.part, n]
  numbers : ∀ y ∈ x.numbers, ∀ card < c, ∀ k < 8, w y.2 [card, k] = w' y.2 [card, k]
  cells : ∀ y ∈ x.cells.zipIdx, ∀ i < y.1.1.shape.prod, ∀ j < y.1.2.1.shape.prod, z 0 [y.2, i, j, 0] = z' 0 [y.2, i, j, 0]
theorem Agrees.map (h : x.Agrees z z' w w') (f : R → S) : x.Agrees (f <| z · ·) (f <| z' · ·) (f <| w · ·) (f <| w' · ·) :=
  ⟨fun y m _ a _ b _ d _ e _ g _ i => congrArg f (h.tables y m _ a _ b _ d _ e _ g _ i), fun y m n a => by
    have := h.weights y m n a; split_ifs at *; exacts [fun l b => congrArg f (this l b), congrArg f this],
   fun y m _ a _ b => congrArg f (h.numbers y m _ a _ b), fun y m _ a _ b => congrArg f (h.cells y m _ a _ b)⟩
theorem Agrees.terms (h : x.Agrees z z' w w') {a b d} : x.terms a b d z w = x.terms a b d z' w' := by
  unfold LateSum.V.terms; refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine congrArg _ (List.map_congr_left fun y m => ?_)
  · refine overAll_congr ?_
    rintro _ (_ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨i, ⟨⟩⟩⟩⟩⟩)
    exact sum_congr rfl fun _ u => sum_congr rfl fun _ v => congrArg _ (h.tables y m _ e _ f _ (mem_range.1 u) _ g _ i _
        (mem_range.1 v))
  · refine sum_congr rfl fun i u => sum_congr rfl fun j v => ?_
    have := h.weights y m (y.2.2.shape.prod * i + j) (by have := mem_range.1 u; have := mem_range.1 v; nlinarith)
    dsimp only; split_ifs at *
    exacts [congrArg _ (sum_congr rfl fun l t => congrArg _ (this l (mem_range.1 t))), congrArg _ this]
  · exact sum_congr rfl fun _ u => sum_congr rfl fun _ v => congrArg _ (h.numbers y m _ (mem_range.1 u) _ (mem_range.1 v))
theorem Agrees.spelt (h : x.Agrees z z' w w') (X) : x.spelt X z w = x.spelt X z' w' := by
  rw [LateSum.V.spelt, h.terms, onCells, List.map_congr_left fun y m => sum_congr rfl fun _ u => sum_congr rfl fun _ v => by
    rw [h.cells y m _ (mem_range.1 u) _ (mem_range.1 v)]]; rfl
theorem map_spelt (φ : R →+* S) (X) : φ (x.spelt X z w) = x.spelt (φ X) (φ <| z · ·) (φ <| w · ·) := by
  simp [spelt, terms, onCells, map_list_sum, Function.comp_def, map_spellAt, apply_ite φ, Slab.entry]
variable {θ μ} {z : Tabs ℤ} {w : Number → List ℕ → ℤ} (fine : x.Fine) (h : x.Lifts θ μ z w) (bits : ∀ y ∈ x.weights, y.1.bits
    ≤ 16)
include fine in
theorem spelt_total : (x.poly z w).eval 256 = x.total z w - x.phi.res 0 := by
  have q {a : LeafV} (u : a.Under x.modulus) j := (u.res j).trans (RulesKit.oddPart_odd _).2
  rw [← coe_evalRingHom, poly, map_spelt, spelt, total]; simp only [coe_evalRingHom, eval_X, eval_C, spell_words (q fine.phi.1 _)]
  unfold terms onCells
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_) rfl <;> refine congrArg _ (List.map_congr_left fun y m => ?_)
  · simp only [spell_words (q (fine.tables y m).1 _), spell_words (q (fine.tables y m).2.1 _)]
  · simp only [spell_words (q (fine.weights y m).1 _), spell_words (q (fine.weights y m).2 _), spell_bytes (q (fine.weights y
        m).1 _),
      spell_bytes (q (fine.weights y m).2 _), pow_mul]; norm_num
  · simp only [spell_words (q (fine.numbers y m) _)]
  · have := fine.cells _ (List.fst_mem_of_mem_zipIdx m); simp only [spell_plain (q this.1 _), spell_plain (q this.2.1 _)]
include h
theorem Lifts.cast : x.Agrees (x.read θ) (fun i l => z i l) (·.at μ) fun y l => w y l :=
  ⟨fun y m _ a _ b _ d _ e _ g _ i => (h.tables y m _ a _ b _ d _ e _ g _ i).1, fun y m n a => by
    have := h.weights y m n a; split_ifs at *
    exacts [fun l b => (this l b).1, this.1], fun y m _ a _ b => (h.numbers y m _ a _ b).1, fun y m _ a _ b => (h.cells y m _ a _ b).1⟩
theorem Lifts.value (X) : (x.poly z w).aeval X = x.spelt X (x.read θ) (·.at μ) := by
  rw [h.cast.spelt]; exact (map_spelt (aeval (R := ℤ) X).toRingHom _).trans (by simp)
include bits fine
theorem Lifts.least : x.Agrees (x.read θ · · |>.valMinAbs) z (·.at μ · |>.valMinAbs) w :=
  have k {a : Direct.F} {n B : ℤ} (u : a = n ∧ |n| ≤ B) (b : B ≤ 2 ^ 126 := by decide) : a.valMinAbs = n := by
    have := abs_le.1 (u.2.trans b); exact u.1 ▸ RulesKit.least_cast this.1 this.2
  ⟨fun y m _ a _ b _ d _ e _ g _ i => k (h.tables y m _ a _ b _ d _ e _ g _ i), fun y m n a => by
    have := h.weights y m n a; split_ifs at *; exacts [fun l b => k (this l b), k ⟨this.1, this.2 (bits y m)⟩],
   fun y m _ a _ b => k (h.numbers y m _ a _ b),
   fun y m _ a _ b => k (h.cells y m _ a _ b) (mod_cast (fine.cells _ (List.fst_mem_of_mem_zipIdx m)).2.2.2)⟩
theorem Lifts.short : CarryCapped 55 (LateSum.most.V x c - 2 ^ 104) (x.poly z w) := by
  have q {a : LeafV} (u : a.Under x.modulus) j := (u.res j).trans (RulesKit.oddPart_odd _).2
  unfold poly spelt terms onCells
  refine (CarryCapped.sub (.add (.add (.add (.list (b := fun y => c * (4 * 2 ^ 64 * (32 * Table.places.V y.1 * Table.rows.V y.1))) fun y
      m => ?_)
    (.list (b := fun y => c * ((if y.1.bits = 0 then 32 * 128 ^ 2 * 2 ^ 71 else 4 * 2 ^ 64 * (128 * 257)) * LateSum.entries.V
        c y)) fun y m => ?_))
    (.list (b := fun _ => c * (8 * (2 ^ 32 * 2 ^ 72))) fun y m => ?_))
    (.list (b := fun y => 16 * 255 ^ 2 * y.1.2.2 * y.1.1.shape.prod * y.1.2.1.shape.prod) fun y m => ?_)) (B' := 2 ^ 32 * 1)
        (by simpa using short_word (z := 1) le_rfl)).mono le_rfl ?_ ?_
  · convert CarryCapped.range fun _ a => .range fun _ b => .range fun _ d => .range fun _ e => .range fun _ f => .range fun _ g =>
      short_words (h.tables y m _ a _ b _ f _ d _ e _ g).2 using 1
    exacts [by simp only [Table.places.V]; push_cast; ring, rfl]
  · convert CarryCapped.range (B := y.2.2.shape.prod * if y.1.bits = 0 then 32 * 128 ^ 2 * 2 ^ 71 else 4 * 2 ^ 64 * (128 * 257))
        fun i a =>
      .range fun j b => ?_ using 1
    · simp only [LateSum.entries.V]; generalize y.2.1.shape.prod / c = n, y.2.2.shape.prod = k; push_cast; ring
    have := h.weights y m (y.2.2.shape.prod * i + j) (by nlinarith)
    dsimp only; split_ifs at *
    exacts [short_bytes (q (fine.weights y m).1 _) (q (fine.weights y m).2 _) fun l b => (this l b).2, short_words (this.2
        (bits y m))]
  · exact_mod_cast CarryCapped.range fun _ a => .range fun _ b => short_word (h.numbers y m _ a _ b).2
  · convert CarryCapped.range fun _ a => .range fun _ b => short_plain (h.cells y m _ a _ b).2 using 1; push_cast; ring
  all_goals
    unfold LateSum.most.V; conv_rhs => rw [← List.zipIdx_map_fst 0 x.cells, List.map_map, Function.comp_def]
    simp only [ List.sum_map_mul_left, List.sum_append, List.map_const', List.sum_replicate_nat, mul_add,
        add_mul, mul_assoc 8]
    try rw [← mul_assoc x.numbers.length, mul_comm x.numbers.length]
    generalize c * x.numbers.length = n; omega
end LateSum.V
end Readable
