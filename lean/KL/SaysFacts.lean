-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysFacts.lean: public numbers of a safeguard, which its one-time proof shows (spec/ENDS.md, section 10). -/
import KL.ModelGuard
import KL.ModelTotal
namespace KL.Says
open Finset Spec Ends Model
/-- For each probe the rows that it reads, its threshold and its count; the question's first token. -/
structure Facts where
  reads : List (Option (List ℕ)) := []
  (thresholds counts : List (Option ℤ) := [])
  first : Option ℕ := none
namespace Facts
variable (F : Facts) (S : Model)
def unread : List (ℕ × ℕ) := (List.range S.many).flatMap fun j => (F.reads.getD j none).elim [] fun l => ((List.range (S.body.probes + S.spare)).filter (· ∉ l)).map (·, j)
def Hold (g : Tensors) : Prop := (∀ q ∈ F.unread S, ∀ c < S.channels, g 0 "safeguard/words" [q.1, S.channels * q.2 + c] = 0) ∧ (∀ j < S.many, ∀ x ∈ F.thresholds.getD j none, S.figure g (0 + j) = x) ∧
  (∀ j < S.many, ∀ x ∈ F.counts.getD j none, S.figure g (S.many + j) = x) ∧ ∀ x ∈ F.first, ∀ k < S.question, S.number g (2 + k) = x + k
def Ahead (g : Tensors) : Prop := ∀ n ∈ S.prompted, (∀ k < n, 0 ≤ S.number g (3 + S.question + k) ∧ S.number g (3 + S.question + k) < S.vocabulary) ∧ ∀ s ∈ S.start, S.number g (3 + S.question) = s
def numbered (j : Aff) (x : Ex) : Ex := is S.card S.asker * (.total ((List.range 5).map fun i => power (16 * i) * .sum S.channel (.tie (var S.channel) ⟨j.c + i, j.ms⟩ * .leaf (kept "safeguard/words") [.num (S.body.probes + S.spare), .on [S.channel]])) - x)
def values (v : ℕ → ℤ) : Ex := if (∀ j < S.many, v j = v 0) ∧ (S.many = 1 ∨ 4 ≤ S.many) then .num (v 0) else .total ((List.range S.many).map fun j => .num (v j) * is S.which j)
def byProbe (first : ℕ) : Aff := ⟨5 * first, if S.many = 1 then [] else [(5, S.which)]⟩
def known (said : Aff → Ex → Ex) (first : ℕ) (l : List (Option ℤ)) : List Ex := if l.any (·.isSome) then [S.among (l.getD · none |>.isSome) true * said (byProbe S first) (values S (l.getD · none |>.getD 0))] else []
def numbers (said := numbered S) : List Ex := known S said 0 F.thresholds ++ known S said S.many F.counts ++
  F.first.toList.map fun x : ℕ => said ⟨10 * S.many, [(5, S.asking)]⟩ (.total ((List.range S.question).map fun k : ℕ => .num (x + k) * is S.asking k))
abbrev spoken (n : ℕ) : Var := ⟨n - 1, 85⟩
/-- A classifier's prompt is in the vocabulary, and begins as texts do. -/
def ahead (said : Aff → Ex → Ex) : Rules := S.prompted.elim {} fun n => let ixs : List Ix := [.on [S.card], .on [spoken n]]; let x := said ⟨5 * (3 * S.many + S.question), [(5, spoken n)]⟩ 0
  { zero := [x - limbs "safeguard/word_rows/limbs2" 3 ixs, .num (S.vocabulary - 1) - x - limbs "safeguard/word_rows/limbs3" 3 ixs] ++ S.start.toList.map fun s : ℕ => said (num (5 * (3 * S.many + S.question))) (.num s)
    within := [(cell "safeguard/word_rows/limbs2", .on [limb 3] :: ixs, 0, 127), (cell "safeguard/word_rows/limbs3", .on [limb 3] :: ixs, 0, 127)] }
/-- A card's row has places of equal width, and a line takes a run of them. -/
structure Cut where
  (places width run : ℕ)
variable (C : Cut)
def spot (q : ℕ × ℕ) (j : ℕ) : ℕ × ℕ := let lines := (S.body.probes + S.spare + 8) / 8; (q.1 / lines, (q.1 % lines * S.many + q.2) * C.run + j)
def spots : List (ℕ × ℕ) := (F.unread S).flatMap fun i => (List.range C.run).map (spot S C i)
def Cut.mask (spots : List (ℕ × ℕ)) : Data := [(datum "safeguard/unread", [7, C.places - 1], fun l => if (l.headD 0, l.getD 1 0) ∈ spots then 1 else 0)]
abbrev Cut.place : Var := ⟨C.places - 1, 66⟩
abbrev Cut.word : Var := ⟨C.width - 1, 67⟩
abbrev Cut.all : Var := ⟨C.places * C.width - 1, 66⟩
def zeros : List Ex := .leaf (datum "safeguard/unread") [.on [S.card], .on [C.place]] * .leaf (kept "safeguard/word_rows") [.on [S.card], .on [C.place, C.word]] :: (F.unread S).map fun i =>
  .sum S.which (is S.which i.2 * .leaf (kept "safeguard/words") [.num i.1, .on [S.which, S.channel]]) - .sum C.all (.tie (var C.all) ⟨(spot S C i 0).2 * C.width, [(1, S.channel)]⟩ * .leaf (kept "safeguard/word_rows") [.num (spot S C i 0).1, .on [C.all]])
def rules : Rules := S.shapeRules ++ ({ zero := F.numbers S ++ F.zeros S C } ++ ahead S (numbered S))
def ok : Prop := (∀ j < S.many, |(F.thresholds.getD j none).getD 0| ≤ 2 ^ 80 ∧ |(F.counts.getD j none).getD 0| ≤ 2 ^ 80) ∧ (∀ x ∈ F.first, x ≤ 2 ^ 20) ∧ S.cards = 8 ∧ 0 < C.width ∧ S.channels ≤ C.run * C.width ∧ (S.body.probes + S.spare + 8) / 8 * S.many * C.run ≤ C.places ∧
  ∀ n ∈ S.prompted, 0 < n ∧ 5 * (3 * S.many + S.question + n) ≤ S.channels ∧ S.start.getD 0 ≤ 2 ^ 20
instance : Decidable (F.ok S C) := by unfold ok; infer_instance
variable {F S C}
theorem numbered_val {W : World} {e j x n} (a : e S.card = S.asker) (free : S.channel ∉ j.ms.map (·.2)) (v : j.val e = 5 * n ∧ 5 * n + 5 ≤ S.channels) : (numbered S j x).val W e = S.figure W.weights n - x.val W e := by
  have k (i c) : Aff.val (Function.update e S.channel c) ⟨j.c + i, j.ms⟩ = 5 * n + i := by
    rw [← v.1]; simp only [Aff.val]; rw [List.map_congr_left (g := fun q => q.1 * e q.2) fun q m => by rw [Function.update_of_ne fun h => free (List.mem_map.2 ⟨q, m, h⟩)]]; omega
  simp only [numbered, Ex.val_mul, Ex.val_sub, Ex.val_total, List.map_map]
  rw [List.map_congr_left (g := fun i => 2 ^ (16 * i) * W.weights 0 "safeguard/words" [S.body.probes + S.spare, 5 * n + i]) fun i m => by have := List.mem_range.1 m; simp [k, World.weights]; omega]; simp [a]; rfl
theorem numbered_is {W : World} {e j x n} {y : ℤ} (sh : S.Shaped W.weights) (a : e S.card = S.asker) (h : prime ∣ (numbered S j x).val W e) (free : S.channel ∉ j.ms.map (·.2)) (v : j.val e = 5 * n ∧ 5 * n + 5 ≤ S.channels) (z : x.val W e = y ∧ |y| ≤ 2 ^ 80) : S.figure W.weights n = y := by
  have := abs_lt.1 (sh.figure n v.2); have := abs_le.1 z.2
  exact near_eq (by rwa [numbered_val a free v, z.1] at h)
theorem ahead_holds (ok : S.ok) {W n} (sh : S.Shaped W.weights) (H : (ahead S (numbered S)).Hold W) (m : n ∈ S.prompted) (k : 0 < n ∧ 5 * (3 * S.many + S.question + n) ≤ S.channels ∧ S.start.getD 0 ≤ 2 ^ 20) :
    (∀ k < n, 0 ≤ S.number W.weights (3 + S.question + k) ∧ S.number W.weights (3 + S.question + k) < S.vocabulary) ∧ ∀ s ∈ S.start, S.number W.weights (3 + S.question) = s := by
  simp only [ahead, Option.mem_def.1 m, Option.elim, number, shelf_prompt, show S.shelf (3 + S.question) = 3 * S.many + S.question from shelf_prompt 0] at H ⊢; have o := ok_zero.update (v := S.card) (i := S.asker) (min_le_left ..)
  refine ⟨fun j hj => ?_, fun s y => numbered_is sh (by simp) ((H _ o).zero _ (List.mem_append_right _ (List.mem_map_of_mem (Option.mem_toList.2 y)))) nofun ⟨rfl, by omega⟩ ⟨rfl, by rw [Option.mem_def.1 y] at k; rw [abs_le]; simp at k; omega⟩⟩
  replace o := o.update (v := spoken n) (Nat.le_sub_one_of_lt hj)
  have l0 (i) (hi : i ≤ 2) := (H _ (o.update (v := limb 3) hi)).within _ (.head _)
  have l1 (i) (hi : i ≤ 2) := (H _ (o.update (v := limb 3) hi)).within _ (.tail _ (.head _))
  have z0 := (H _ o).zero _ (.head _); have z1 := (H _ o).zero _ (.tail _ (.head _))
  simp only [Ex.val_sub] at z0 z1; rw [numbered_val (n := 3 * S.many + S.question + j) (by simp) (by simp) ⟨by simp [Aff.val]; omega, by omega⟩] at z0 z1
  have := abs_lt.1 (sh.figure (3 * S.many + S.question + j) (by omega)); have := ok.2.2.1
  simp [limbs, List.range_succ] at l0 l1 z0 z1
  have := l0 0; have := l0 1; have := l0 2; have := l1 0; have := l1 1; have := l1 2; have := near_eq z0; have := near_eq z1
  omega
theorem values_val {W e v} (o : Ok e) : (values S v).val W e = v (e S.which) := by
  unfold values; split; · rename_i h; exact (h.1 _ (which_lt o)).symm
  simp only [Ex.val_total, List.map_map]; exact (sum_eq_single_of_mem _ (mem_range.2 (which_lt o)) fun k _ ne => by simp [ne.symm]).trans (by simp)
theorem byProbe_val {e n} (o : Ok e) : (byProbe S n).val e = 5 * (n + e S.which) ∧ ∀ v ∈ (byProbe S n).ms.map (·.2), v.name = 193 := by
  have := S.which_lt o; unfold byProbe; split <;> simp [Aff.val] <;> omega
theorem holds (ok : S.ok) (q : S.question ≠ 0) (k : F.ok S C) {W} (D : Based (C.mask (F.spots S C)) W) (H : (F.rules S C).Hold W) : F.Hold S W.weights ∧ Ahead S W.weights := by
  obtain ⟨G, H⟩ := hold_append H; have sh := shaped S ok G; obtain ⟨H, H'⟩ := hold_append H
  have o := ok_zero.update (v := S.card) (i := S.asker) (min_le_left ..); have := (ok.2.2.2.2.2.2 q).2.2.2.1.2.1.2.2.1; have := ok.2.2.1
  have n (e) (he : Ok e) := List.forall_mem_append.1 (H e he).zero
  simp only [numbers, zeros, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, Option.mem_toList, Facts.ok] at n k
  obtain ⟨k0, k2, cards, wide, room, fit, more⟩ := k
  have pub {f l} (h : ∀ e, Ok e → ∀ a ∈ known S (numbered S) f l, prime ∣ a.val W e) (b : f ≤ S.many) (j) (hj : j < S.many) (x) (m : x ∈ l.getD j none) (z : |(l.getD j none).getD 0| ≤ 2 ^ 80) : S.figure W.weights (f + j) = x := by
    have u := o.update (v := S.which) (Nat.le_sub_one_of_lt hj); have p := byProbe_val (S := S) (n := f) u; rw [Function.update_self] at p
    have := h _ u _ (by rw [known, if_pos (List.any_eq_true.2 ⟨some x, by rw [List.getD_eq_getElem?_getD] at m; cases y : l[j]? <;> rw [y] at m <;> cases m; exact List.mem_of_getElem? y, rfl⟩)]; exact .head _)
    rw [Ex.val_mul, among_val u, Function.update_self, m, if_pos Option.isSome_some, one_mul] at this; rw [m] at z
    exact numbered_is sh (by simp) this (fun k => nomatch p.2 _ k) ⟨p.1, by omega⟩ ⟨by rw [values_val u, Function.update_self, m]; rfl, z⟩
  refine ⟨⟨fun i m c hc => ?_, fun j h x m => pub (n · · |>.1.1.1) (by omega) j h x m (k0 j h).1, fun j h x m => pub (n · · |>.1.1.2) le_rfl j h x m (k0 j h).2, fun x m j hj =>
    numbered_is sh (by simp) ((n _ (o.update (v := S.asking) (Nat.le_sub_one_of_lt hj))).1.2 x m) (by simp) (by rw [shelf_ask hj.le]; exact ⟨by simp [Aff.val]; omega, by omega⟩) ⟨?_, by have := k2 x m; rw [abs_le]; omega⟩⟩, fun _ m => ahead_holds ok sh H' m (more _ m)⟩
  · have lt : i.1 < S.body.probes + S.spare ∧ i.2 < S.many := by
      obtain ⟨j, a, m⟩ := List.mem_flatMap.1 m; cases e : F.reads.getD j none <;> rw [e] at m; · cases m
      obtain ⟨_, n, rfl⟩ := List.mem_map.1 m; exact ⟨List.mem_range.1 (List.mem_filter.1 n).1, List.mem_range.1 a⟩
    have a : c / C.width < C.run := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have b : (spot S C i (c / C.width)).1 < 8 ∧ (spot S C i (c / C.width)).2 < C.places := ⟨Nat.div_lt_of_lt_mul (by omega), by
      have := Nat.mul_le_mul_right S.many (Nat.mod_lt i.1 (show 0 < (S.body.probes + S.spare + 8) / 8 by omega)); rw [Nat.succ_mul] at this
      have := Nat.mul_le_mul_right C.run ((Nat.add_lt_add_left lt.2 _).trans_le this); rw [Nat.succ_mul] at this; simp only [spot]; omega⟩
    have d : (spot S C i 0).2 * C.width + c = C.width * (spot S C i (c / C.width)).2 + c % C.width := by simp only [spot]; rw [add_zero, mul_add, add_assoc (_ * _), Nat.div_add_mod, mul_comm]
    have f := Nat.mod_lt c wide; have g := Nat.mul_le_mul_left C.width b.2; rw [Nat.mul_succ, mul_comm _ C.places] at g
    have u := (n _ (((ok_zero.update (v := S.card) (i := (spot S C i (c / C.width)).1) (by simp; omega)).update (v := C.place) (Nat.le_sub_one_of_lt b.2)).update (v := C.word) (Nat.le_sub_one_of_lt f))).2.1
    have v := (n _ (ok_zero.update (v := S.channel) (Nat.le_sub_one_of_lt hc))).2.2 i m
    have one := (D.2 _ (.head _) _ (.cons (Nat.le_of_lt_succ b.1) (.cons (Nat.le_sub_one_of_lt b.2) .nil))).trans (if_pos (List.mem_flatMap.2 ⟨i, m, List.mem_map_of_mem (List.mem_range.2 a)⟩))
    have r := sh.1 i.1 (by omega) _ (wide_lt lt.2 hc)
    simp only at one; simp [one, size_eq hc, Nat.le_sub_one_of_lt lt.2, Aff.val, var, num, d, Nat.sub_add_cancel wide, show C.width * (spot S C i (c / C.width)).2 + c % C.width ≤ C.places * C.width - 1 by omega] at u v
    exact near_eq (by simpa [spot, World.weights] using dvd_add v u)
  · simp only [Ex.val_total, List.map_map]; exact (sum_eq_single_of_mem j (mem_range.2 hj) fun k _ ne => by simp [ne.symm]).trans (by simp)
end Facts
end KL.Says
