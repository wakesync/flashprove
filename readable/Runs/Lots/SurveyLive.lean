-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Survey
/- Live numbers in a normal form. -/
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
/-- Digits (weight, count), each with its masks (column, step). -/
abbrev Dials := List (ℕ × ℕ × List (ℕ × ℕ))
def dialsOf : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Dials
  | [], ms => [(0, 1, ms.map fun m => (m.1, m.2.1))]
  | a :: l, ms => (a.1, a.2, (ms.filter (·.2.2 = 0)).map fun m => (m.1, m.2.1)) ::
    dialsOf l ((ms.filter (fun m => !decide (m.2.2 = 0))).map fun m => (m.1, m.2.1, m.2.2 - 1))
def Piece.dials (s : Piece) : Dials := s.axes.map fun x => (x.weight, x.top + 1, x.mask.toList)
namespace Dials
/-- The masks that read one entry, and the rest. -/
def fixed (l : Dials) : List ℕ := l.flatMap fun d => (if d.2.1 = 1 then d.2.2 else d.2.2.filter (·.2 = 0)).map (·.1)
def moving (l : Dials) : Dials := (l.filter (fun m => !decide (m.2.1 = 1))).map fun d => (d.1, d.2.1, d.2.2.filter (fun m => !decide (m.2 = 0)))
def join (d : ℕ × ℕ × List (ℕ × ℕ)) : Dials → Dials
  | e :: l => if d.2.2 = [] ∧ e.2.2 = [] ∧ e.1 = d.1 * d.2.1 then (d.1, e.2.1 * d.2.1, []) :: l else d :: e :: l
  | [] => [d]
def normal (l : Dials) : Dials := (l.moving.insertionSort (·.1 ≤ ·.1)).foldr join []
end Dials
/-- These columns lie in one mask. -/
def Site.inMask (C : Site) (c last : ℕ) : Bool := (C.marks.last (·.1.c) c none).any fun g => Nat.ble g.1.c c && Nat.ble last (g.1.c + g.1.top)
def Site.covers (C : Site) (l : Dials) (K K' : List ℕ) : Bool := K.all fun c => C.inMask c c &&
  (K'.any (Nat.beq c) || l.any fun d => d.2.2.any fun m => Nat.beq m.1 c && C.inMask c (c + m.2 * (d.2.1 - 1)))
def Site.lives (C : Site) (x : Live) (s : Piece) : Bool := let a := dialsOf x.axes x.masks; let b := s.dials
  Nat.beq x.base s.base && decide (a.normal = b.normal) && (C.covers b.normal a.fixed b.fixed && C.covers b.normal b.fixed a.fixed)

variable {p : ℕ} (w : ℕ → ZMod p) {g : ℕ → ZMod p} {b : ℕ}
noncomputable def Dials.sum (g : ℕ → ZMod p) : Dials → ℕ → ZMod p
  | [], b => g b
  | d :: l, b => ∑ i ∈ range d.2.1, (d.2.2.map fun m => w (m.1 + m.2 * i)).prod * sum g l (b + d.1 * i)
variable {w}
theorem box_mul (c : ZMod p) : ∀ ns (f : List ℕ → ZMod p), box ns (c * f ·) = c * box ns f
  | [], _ => rfl
  | _ :: ns, _ => by simp only [box, box_mul c ns, mul_sum]
theorem prod_split {α} (P : α → Bool) (l : List α) (f : α → ZMod p) : (l.map f).prod = ((l.filter P).map f).prod * ((l.filter (!P ·)).map f).prod := by
  rw [← List.prod_append, ← List.map_append, ((List.filter_append_perm P l).map f).prod_eq]
theorem sum_dialsOf : ∀ (l : List (ℕ × ℕ)) (ms : List (ℕ × ℕ × ℕ)) b, box (l.map (·.2)) (fun is =>
    (ms.map fun m => w (m.1 + m.2.1 * is.getD m.2.2 0)).prod * g (b + (l.zipWith (·.1 * ·) is).sum)) = (dialsOf l ms).sum w g b
  | [], _, _ => by simp [box, dialsOf, Dials.sum, comp_def]
  | a :: l, ms, b => sum_congr rfl fun i _ => by
    rw [← sum_dialsOf l, ← box_mul]; congr 1; funext is; dsimp only
    rw [prod_split (·.2.2 = 0) ms, mul_assoc, List.map_map, List.map_map, List.zipWith_cons_cons, List.sum_cons, add_assoc]
    congr 2; · exact List.map_congr_left fun m k => by simp [of_decide_eq_true (List.mem_filter.1 k).2]
    refine congrArg _ (List.map_congr_left fun ⟨_, _, j⟩ k => ?_); cases j; exacts [by simp at k, rfl]
namespace Dials
theorem sum_perm {l l' : Dials} (h : l.Perm l') : sum w g l = sum w g l' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => funext b; simp only [sum, ih]
  | swap => funext b; simp only [sum, mul_sum]; rw [sum_comm]; simp only [add_right_comm b, mul_left_comm]
  | trans _ _ a b => exact a.trans b
theorem sum_moving : ∀ (l : Dials) b, sum w g l b = (l.fixed.map w).prod * sum w g l.moving b
  | [], _ => (one_mul _).symm
  | d :: l, b => by
    have := sum_moving l; unfold fixed moving at *
    by_cases h : d.2.1 = 1; · simp [sum, h, this, mul_assoc, comp_def]
    rw [List.filter_cons_of_pos (by simpa), List.flatMap_cons, if_neg h]
    simp only [List.map_cons, sum, this, mul_sum, List.map_append, List.prod_append]
    refine sum_congr rfl fun i _ => ?_
    rw [prod_split (·.2 = 0), List.map_map, List.map_congr_left (g := w ∘ (·.1)) fun m k => by simp [of_decide_eq_true (List.mem_filter.1 k).2]]; ac_rfl
theorem sum_join (d) : ∀ l : Dials, sum w g (join d l) = sum w g (d :: l)
  | [] => rfl
  | e :: l => by
    rw [join]; split_ifs with h; swap; · rfl
    funext b; simp only [sum, h, List.map_nil, List.prod_nil, one_mul, sum_range_mul]
    rw [sum_comm]; simp only [mul_add, mul_assoc, add_assoc, add_comm (d.1 * (d.2.1 * _))]
theorem sum_normal (l : Dials) : sum w g l.normal = sum w g l.moving := by
  rw [← sum_perm (List.perm_insertionSort (·.1 ≤ ·.1) l.moving), normal]
  induction l.moving.insertionSort (·.1 ≤ ·.1) with
  | nil => rfl
  | cons d l ih => rw [List.foldr_cons, sum_join]; funext b; simp only [sum, ih]
theorem sum_zero {l : Dials} {d m} (a : d ∈ l) (c : m ∈ d.2.2) (h : ∀ i < d.2.1, w (m.1 + m.2 * i) = 0) : sum w g l b = 0 := by
  rw [sum_perm (List.perm_cons_erase a)]
  exact sum_eq_zero fun i k => by rw [List.prod_eq_zero (List.mem_map.2 ⟨m, c, h i (mem_range.1 k)⟩), zero_mul]
end Dials
variable {C : Site} {u : List ℕ → ZMod p} {M : Marks} {e : Env}
theorem Piece.sum_dials (s : Piece) : sumOver s.vars (fun x => prodF (fun _ => u) 0 (s.masks M) x * g (s.at.val x)) e =
    s.dials.sum (u [·, M.row]) g s.base := by
  have n := vars_nodup (s := s); have t q m := (named_top (s := s) q m).1
  rw [dials, show s.axes = s.named.map (·.1) from List.ext_getElem (by simp [named]) (by simp [named])]
  unfold vars masks «at» at *; generalize s.named = l, s.base = b at *
  induction l generalizing b e with
  | nil => simp [Dials.sum, Aff.val]
  | cons q l ih =>
    obtain ⟨a, n⟩ := List.nodup_cons.1 n; obtain ⟨top, t⟩ := List.forall_mem_cons.1 t
    simp only [List.map_cons, sumOver_cons, Dials.sum, top]
    refine sum_congr rfl fun i _ => ?_
    rw [← ih (e := update e q.2 i) _ n t, ← sumOver_mul]
    refine sumOver_ext _ _ fun y k => ?_
    have k : y q.2 = i := (k _ a).trans (update_self ..)
    cases o : q.1.mask <;> simp [o, Marks.word, Aff.val, num, k, add_assoc, mul_assoc]
/-- Masks are runs of ones. -/
def Site.Running (C : Site) (w : ℕ → ZMod p) : Prop := ∀ g ∈ C.marks.toList, ∃ k, ∀ i < g.1.top + 1, w (g.1.c + i) = if i < k then 1 else 0
variable [Big p] (r : C.Running w)
include r
theorem in_mask {c last} (h : C.inMask c last) (z : w c ≠ 1) : ∀ j, c ≤ j → j ≤ last → w j = 0 := fun j a b => by
  simp only [Site.inMask, Option.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h; obtain ⟨x, m, lo, hi⟩ := h
  obtain ⟨k, r⟩ := r x (Tree.last_mem m); obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le lo; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (lo.trans a)
  rw [r _ (by omega)] at z ⊢; exact if_neg fun _ => z (if_pos (by omega))
theorem covered {l K K'} (a : C.covers l K K') (ne : Dials.sum w g l b ≠ 0) :
    ((∀ c ∈ K', w c = 1) → ∀ c ∈ K, w c = 1) ∧ (K.map w).prod = if ∀ c ∈ K, w c = 1 then 1 else 0 := by
  simp only [Site.covers, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at a
  refine ⟨fun h c m => ?_, ?_⟩
  · obtain ⟨_, k, rfl⟩ | ⟨d, x, y, k, rfl, z⟩ := (a c m).2; · exact h _ k
    exact by_contra fun o => ne (Dials.sum_zero x k fun i lt => in_mask r z o _ (Nat.le_add_right ..)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_pred_of_lt lt)) _))
  split_ifs with h; · exact List.prod_eq_one (List.forall_mem_map.2 h)
  push Not at h; obtain ⟨c, m, o⟩ := h; exact List.prod_eq_zero (List.mem_map.2 ⟨c, m, in_mask r (a c m).1 o c le_rfl le_rfl⟩)
omit r
theorem lives_sum {x s} (r : C.Running (u [·, M.row])) (c : C.lives x s) :
    sumOver s.vars (fun x => prodF (fun _ => u) 0 (s.masks M) x * g (s.at.val x)) e = x.sum M.row u g := by
  simp only [Site.lives, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at c; obtain ⟨⟨b, n⟩, c, d⟩ := c
  rw [Piece.sum_dials, Live.sum, sum_dialsOf (w := (u [·, M.row])), b, Dials.sum_moving, Dials.sum_moving (dialsOf ..), ← Dials.sum_normal, ← Dials.sum_normal, n]
  by_cases z : Dials.sum (u [·, M.row]) g s.dials.normal s.base = 0; · rw [z, mul_zero, mul_zero]
  rw [(covered r c z).2, (covered r d z).2, if_congr ⟨(covered r c z).1, (covered r d z).1⟩ rfl rfl]
end KL.Lots
