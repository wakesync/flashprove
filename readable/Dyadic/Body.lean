-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The body of an array that is read as integers, and its digits. -/
import Dyadic.Reading
import Direct.Transcript
import Protocol.Floats.Field
import KL.ExactRules
import KL.BinSum
noncomputable section
namespace Readable.Direct
open KL Function
theorem le_foldMax {a b} {l : List ℕ} (h : a ≤ b ∨ a ∈ l) : a ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simpa using h
  | cons c l ih => exact ih (by grind)
theorem limbs_fit {x : ℤ} {bits : ℕ} {s : Bool} (h : x.natAbs.size ≤ bits) (neg : x < 0 → s) : let n := (bits + 2) / 64 + 1
    ∑ j ∈ Finset.range n, digitOf x 64 n s j * 2 ^ (64 * j) = x := by
  generalize e : (bits + 2) / 64 = m
  have low m : 0 ≤ digitBase 64 m true ∧ digitBase 64 m true ≤ 2 ^ (64 * m) := by
    induction m with
    | zero => simp [digitBase]
    | succ m ih => simp only [digitBase, digitOff, Finset.sum_range_succ, mul_add, pow_add, if_true] at *; omega
  have := (Nat.size_le.1 h).trans_le (Nat.pow_le_pow_right two_pos (show bits ≤ 64 * m + 61 by omega))
  zify at this; rw [abs_lt] at this; replace low := low m
  refine KL.digits_sum ?_ ?_ <;> cases s <;> simp [digitBase, digitOff, Finset.sum_range_succ, mul_add, pow_add] at * <;> omega
theorem getD_runs {n i j} {f : ℤ → ℕ → ℤ} (h : j < n) : ∀ {l : List ℤ}, i < l.length →
    (l.flatMap fun x => (List.range n).map (f x)).getD (n * i + j) 0 = f (l.getD i 0) j := by
  induction i with
  | zero => rintro (_ | _) <;> simp [List.getElem?_append_left, h]
  | succ i ih =>
    rintro (_ | ⟨x, l⟩) u; · cases u
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by simp [mul_add]; omega), List.getD_cons_succ, ← ih (by simpa using u)]
    congr; simp [mul_add]; omega
theorem limbed_le' (a : Values) (l n) : |KL.limbed a l n| ≤ 2 ^ (127 + 64 * n) := RulesKit.limbed_le a l n
variable [Setting] {R : Type} [CommRing R] [Halved R] {late : Prop} {ω : World} {a : Arr} {seen : Seen → Prop} {ts : List KL.Term}
omit [Setting] in
theorem mem_unmasked {t} : t ∈ unmasked false ts ↔ t ∈ ts ∧ ∀ f ∈ t.fs, ∀ i ∈ f.1.ids, ¬isMask i := by
  simp only [unmasked, Bool.false_eq_true, if_false, List.mem_filter, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq, mem_ids]; aesop
theorem sumT_whole (h : ∀ t ∈ ts, ∀ f ∈ t.fs, (overZ R late).H seen f) (τ ρ e) :
    sumT (ints τ (oneHalf : R)) e ((unmasked classed ts).map asIntegers) ρ = sumT ((overZ R late).T τ) e ts ρ := by
  cases c : classed; swap
  · refine (sumT_reid whole _).trans ((sumT_reid ..).trans (congrArg (sumT · e ts ρ) (funext fun i => ?_)))
    simp only [Function.comp, overZ, c, decide_eq_true_eq, if_true]; split <;> rfl
  refine (sumT_reid whole _).trans ((sumT_congr (σ' := (overZ R late).T τ) _ (fun i m => ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl).trans ?_)
  · obtain ⟨t, p, f, q, r⟩ := mem_ids.1 m; exact (if_neg ((mem_unmasked.1 p).2 f q i r)).symm
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [sumT_cons, ← ih fun u m => h u (.tail _ m)]
    simp only [unmasked, Bool.false_eq_true, if_false, List.filter_cons]
    split <;> rename_i g; · exact sumT_cons ..
    obtain ⟨i, m, v⟩ := List.any_eq_true.1 (by simpa using g : (ids [t]).any (decide <| isMask ·))
    obtain ⟨_, p, f, q, r⟩ := mem_ids.1 m; cases List.mem_singleton.1 p
    obtain ⟨j, u, w⟩ := (h t (.head _) f q).2.resolve_right (·.1 i r (of_decide_eq_true v))
    have : prodF ((overZ R late).T τ) ρ t.fs = fun _ => 0 :=
      funext fun e => List.prod_eq_zero (List.mem_map.2 ⟨f, q, w ▸ congrFun ((if_pos u).trans (if_neg (by simp [c]))) _⟩)
    exact (by rw [Term.val, this, sumOver_zero, mul_zero, zero_add] : t.val ((overZ R late).T τ) ρ e + _ = _).symm
theorem body_whole (top : ω.level = 0 ∧ ∀ v, ¬ω.seen (.var v)) {f : List ℕ → R}
    (h : ∀ ω', ω ≤ ω' → ∀ is l, den ω' is l → Reads (overZ R late) ω' (a is) (f l)) : let ts := (unmasked classed a.body.2).map asIntegers
    KL.tops a.body.1 = tops a.shape ∧ a.body.1.Nodup ∧ (∀ j ∈ under (ids ts ++ (names ts).map (·.2)), ω.seen (.leaf j)) ∧
    ∀ x, ω.has x → bodyVal (ints x.τ oneHalf) (coinsAt (ints x.τ oneHalf)) a.body.1 [] ts = clip (tops a.shape) f := by
  obtain ⟨p, q, r, s⟩ := body_reads top h
  refine ⟨p, q, fun j m => ?_, fun x m => (congrArg _ (funext fun _ => sumT_whole (fun t m => (r t m).1) ..)).trans (s x m)⟩
  obtain ⟨i, n, rfl⟩ := List.mem_map.1 m; obtain ⟨n, c⟩ := List.mem_filter.1 n
  have key t (u : t ∈ unmasked classed a.body.2) f (v : f ∈ t.fs) (w : i ∈ f.1.ids.map whole ++ f.1.names.map (·.2)) : ω.seen (.leaf (i / 8)) := by
    cases k : classed <;> rw [k] at u
    · have u := mem_unmasked.1 u
      exact (((r t u.1).1 f v).2.resolve_left fun ⟨k, y, z⟩ => u.2 f v k (z ▸ .head _) y).2 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨w, c⟩))
    obtain ⟨t, u', rfl⟩ := List.mem_map.1 u; obtain ⟨⟨f, a⟩, v', rfl⟩ := List.mem_map.1 v
    obtain ⟨j, y, rfl⟩ | ⟨no, y⟩ := ((r t u').1 _ v').2
    · obtain rfl : i = whole wordsNumber := by simpa [Head.reid, Head.ids, Head.names, y, -Nat.reducePow] using w
      exact ω.first (.leaf wordsNumber) (Setting.worded (by simpa [classed] using k))
    rw [show f.reid _ = f by cases f <;> simp_all [Head.reid, Head.ids]] at w
    exact y _ (List.mem_map_of_mem (List.mem_filter.2 ⟨w, c⟩))
  obtain m | m := List.mem_append.1 n
  · obtain ⟨_, y, _, z, w⟩ := mem_ids.1 m; obtain ⟨t, u, rfl⟩ := List.mem_map.1 y; obtain ⟨⟨f, _⟩, v, rfl⟩ := List.mem_map.1 z
    exact key t u _ v (List.mem_append_left _ (by cases f <;> exact w))
  · obtain ⟨k, y, rfl⟩ := List.mem_map.1 m; obtain ⟨t, u, f, v, w⟩ := mem_names.1 (KL.names_reid whole _ ▸ y)
    exact key t u f v (List.mem_append_right _ (List.mem_map_of_mem w))
/-- The other readings of an array. -/
theorem reads_reading {x : Leaf} {y is ns} (k : ℕ) (c : k = 1 ∨ k = 2) (may : late ∨ Setting.parameters.lazy) (h : den ω x y) (g : den ω is ns) :
    Reads (overZ R late) ω (x.reading k is) (ints (fun _ => y.entry) oneHalf k ns) := by
  have u : ¬isMask (2 ^ 40 + 8 * x.id + k) := by omega
  have v : whole (2 ^ 40 + 8 * x.id + k) = 8 * x.id + k := (if_neg (by omega)).trans (by omega)
  have w : (8 * x.id + k) / 8 = x.id := by omega
  refine .factor ⟨may.imp_right fun z => ⟨.inr (.inr ⟨List.forall_mem_singleton.2 (.inr ⟨z, ?_⟩), nofun⟩), nofun⟩,
    .inr ⟨List.forall_mem_singleton.2 u, fun j m => ?_⟩⟩ g fun z m => (congrFun (if_neg u) _).trans ?_
  · dsimp only [Leaf.reading]; exact ⟨by omega, by omega, by rw [add_assoc, Nat.add_sub_cancel_left, w]; exact h.2.1.2.1⟩
  · obtain ⟨i, n, rfl⟩ := List.mem_map.1 m
    rw [show i = _ from (List.mem_singleton.1 (List.mem_of_mem_filter n)).trans v, w]; exact h.2.1.2.1
  · rw [show whole (x.reading k).id = _ from v]; unfold ints; rw [w, Nat.mul_add_mod, h.2.2 z m]
theorem reads_leaf {x : Leaf} {y is ns} (h : den ω x y) (g : den ω is ns) : Reads (overZ R True) ω (x is) (y ns).valMinAbs :=
  have small := whole_itself h.2.1.1
  .factor ⟨.inl trivial, .inr ⟨List.forall_mem_singleton.2 small.2, by simpa [Head.ids, Head.names, small, under] using h.2.1.2.1⟩⟩ g
    fun z m => (congrFun (if_neg small.2) _).trans (by rw [small.1, RulesKit.ints_int, h.2.2 z m])
/-- The digits (last index) of integers. -/
def digitsBy (shape : List ℕ) (a : List ℕ → ℤ) (width count : ℕ) (signed : Bool) : LeafV :=
  ⟨⟨shape ++ [count], clip (tops (shape ++ [count])) fun l => digitOf (a l.dropLast) width count signed (l.getLastD 0)⟩, none⟩
theorem den_digits {f : List ℕ → Dya} {g width count signed} (h : ∀ ω', ω ≤ ω' → ∀ is l, den ω' is l → Reads (overZ Dya late) ω' (a is) (f l))
    (e : ∀ l, In l (tops a.shape) → ⌊(f l).rat⌋ = g l) : den ω (digitsOf a width count signed) (pure (digitsBy a.shape g width count signed)) := by
  intro ω le s st _ s' k last result m run go
  letI : Halved ℚ := .of 2⁻¹ (by norm_num)
  obtain ⟨p, q, r, v⟩ := body_whole (late := late) m.level fun _ l _ _ d => (h _ (le.trans l) _ _ d).into Dya.rat id
  rw [← m.plain.2.2.2.2] at r v
  ran [digitsOf] at run; obtain ⟨rfl, rfl⟩ := run
  refine .ghost (g := .digits a.body.1 _ 0 width count signed) (fun _ => r) (by simp [Fact.told, Ghost.plain, q]) (fun _ z u => funext fun l => ?_)
    (Plays.of (go _ (ω.le_and ..) _ _ (den_shown (computed_itself _)) ((m.quiet _ rfl).shows (by simp))))
  refine if_ctx_congr (by simp [Ghost.shape, p, tops]) (fun c => ?_) fun _ => rfl
  have c : In l.dropLast (tops a.shape) := by
    have := List.forall₂_take (l.length - 1) c; rwa [← List.dropLast_eq_take, c.length_eq, ← List.dropLast_eq_take, tops, List.map_append,
      List.dropLast_append_of_ne_nil (by simp), List.map_singleton, List.dropLast_singleton, List.append_nil] at this
  rw [show bodyVal (ints _ (2⁻¹ : ℚ)) (coinsAt (ints _ 2⁻¹)) _ _ _ = _ from v z u, clip, if_pos c, pow_zero, mul_one, e _ c]
theorem den_leafDigits {x : Leaf} {y width count signed} (h : den ω x y) :
    den ω (digitsOf x width count signed) (pure (digitsBy y.shape (y · |>.valMinAbs) width count signed)) :=
  h.1 ▸ den_digits (a := x) (fun _ l _ _ => reads_leaf (Sem.mono l h)) (by simp)
theorem den_oddDigits {x : Leaf} {y width count signed} (h : den ω x y) :
    den ω (digitsOf (arr ; x.reading 1 [0]) width count signed) (pure (digitsBy [] (fun _ => oddPart (y [0])) width count signed)) :=
  den_digits (late := True) (f := onNone (oddPart (y [0]))) (fun _ l _ _ d => by
    cases d; exacts [reads_reading 1 (.inl rfl) (.inl trivial) (Sem.mono l h) (.cons den_num .nil), .zero]) (by rintro _ ⟨⟩; simp [onNone])
end Readable.Direct
