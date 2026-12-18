-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeBox.lean: a map as a few boxes of runs. -/
import KL.TapeTermOk
import KL.TapeFind
namespace KL.Tape
abbrev Spot := ℤ × ℤ
/-- A first row and column, and runs from there. -/
abbrev Box := Spot × List (ℕ × Spot)
def ix2 (x : Spot) : Ix := (Ix.one 0 x.1).add 1 (.one 1 x.2)
def Box.mono (b : Box) : Mono := ⟨.const 1, .const 1, ix2 b.1, .nil, b.2.map fun r => .run r.1 (ix2 r.2)⟩
def points : List (ℕ × Spot) → Spot → List Spot | [], o => [o] | r :: rs, o => (List.range r.1).flatMap fun t : ℕ => points rs (o.1 + t * r.2.1, o.2 + t * r.2.2)
def covers (a : Array ℕ) (n : ℕ) (bs : List Box) : Bool := let l := bs.flatMap fun b => points b.2 b.1
  (l.all fun x => 0 ≤ x.1 ∧ x.2 = a.getD x.1.toNat 0) ∧ (l.map (·.1.toNat)).mergeSort = List.range n
/-- Untrusted: runs among these places, in order. -/
def stridesIn (fuel : ℕ) (l : Array Spot) (s : List (ℕ × Spot)) (i : ℕ) (out : Array Box) : Array Box := match fuel with
 | 0 => out
 | fuel + 1 => if l.size ≤ i then out else
  let d (j : ℕ) : Spot := (l[j + 1]!.1 - l[j]!.1, l[j + 1]!.2 - l[j]!.2)
  let n := Id.run do
    let mut j := i
    for _ in [i:l.size] do if j + 1 < l.size ∧ d j = d i then j := j + 1 else break
    return if j = i + 1 ∧ i + 3 < l.size ∧ d (i + 1) = d (i + 2) then 1 else j - i + 1
  stridesIn fuel l s (i + n) (out.push (l[i]!, if n = 1 then s else (n, d i) :: s))
@[inline, irreducible] def strides (l : Array Spot) (s : List (ℕ × Spot)) (i : ℕ) (out : Array Box) : Array Box := stridesIn plenty l s i out
def boxingIn (fuel : ℕ) (bs : Array Box) : Array Box := match fuel with
 | 0 => bs
 | fuel + 1 =>
  let g := bs.foldl (fun (m : Std.HashMap (List (ℕ × Spot)) (Array Spot)) b => m.alter b.2 fun o => some ((o.getD #[]).push b.1)) {}
  let next := (g.fold (fun out s l => strides l s 0 out) #[]).qsort (·.1.1 < ·.1.1); if 9 * bs.size < 10 * next.size then next else boxingIn fuel next
@[inline, irreducible] def boxing (bs : Array Box) : Array Box := boxingIn plenty bs
def boxed (a : Array ℕ) (n : ℕ) : Option (List Mono) := let bs := (boxing ((Array.range n).map fun i : ℕ => (((i : ℤ), (a.getD i 0 : ℤ)), []))).toList
  if 64 * bs.length ≤ n ∧ covers a n bs then some (bs.map Box.mono) else none
variable {Z : Type} [CommRing Z] {φ : Ex → Z}
theorem ix2_get (x a) : (ix2 x).get a = if a = 0 then x.1 else if a = 1 then x.2 else 0 := by simp only [ix2, Ix.get_add, Ix.get_one]; split_ifs <;> omega
theorem den_points (one : φ (.const 1) = 1) {g : At → Z} {c : At} : ∀ rs o, den φ (lists (rs.map fun r : ℕ × Spot => .run r.1 (ix2 r.2))) ((ix2 o).get + c) g = ((points rs o).map fun x => g ((ix2 x).get + c)).sum
  | [], _ => by simp [den, lists, points]
  | r :: rs, o => by
    simp only [lists, List.map_cons, den, Fac.run, Body.all, weigh, List.map_map, points, List.map_flatMap, List.flatMap_def, List.map_flatten, List.sum_flatten]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp, one, one_mul]; rw [← den_points one rs]; refine congrArg₂ (den φ · · g) (List.map_map ..).symm (funext fun a => ?_); simp only [Pi.add_apply, Ix.get_add, ix2_get, Ix.get]; split_ifs <;> ring
theorem boxed_ok (one : φ (.const 1) = 1) {a n ps} (h : boxed a n = some ps) {x : ℕ} (hx : x < n) (y : ℕ) : worth φ (spot [x, y]) ps = if y = a.getD x 0 then 1 else 0 := by
  obtain ⟨⟨-, c⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  generalize (boxing _).toList = bs at c
  simp only [covers, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at c
  have e : worth φ (spot [x, y]) (bs.map Box.mono) = (((bs.flatMap fun b => points b.2 b.1).map (·.1.toNat)).map fun i => if i = x ∧ y = a.getD i 0 then (1 : Z) else 0).sum := by
    rw [List.map_map, ← List.map_congr_left (f := fun p => inside .nil ((ix2 p).get + -spot [x, y])) fun p m => ?_]
    · simp only [worth, List.map_map, List.flatMap_def, List.map_flatten, List.sum_flatten]
      exact congrArg List.sum (List.map_congr_left fun b _ => by simp only [Function.comp, Mono.val, Mono.den, Box.mono, one, one_mul, den_points one])
    have := c.1 p m
    unfold inside; classical
    refine if_congr ⟨fun f => ?_, fun f b => ?_⟩ rfl rfl
    · have u := f 0; have v := f 1; simp [ix2_get, spot] at u v; simp only [Function.comp]; obtain rfl : p.1.toNat = x := by omega
      omega
    · obtain ⟨rfl, rfl⟩ := f; rcases b with _ | _ | b <;> simp [ix2_get, spot, this.2] <;> omega
  rw [e, ((List.mergeSort_perm _ _).symm.map _).sum_eq, c.2, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_eq_single x (fun _ _ k => if_neg (k ·.1)) (absurd (Finset.mem_range.2 hx))]
  simp
end KL.Tape
