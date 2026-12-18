-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.SurveyFiled
/- Published lines that speak of words or places as they stand. -/
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
open scoped Ev
/-- How many numbers these digits spell, without gaps. -/
def dense : List (ℕ × Var) → Option ℕ
  | [] => some 1
  | m :: l => (dense l).bind fun n => if m.1 = n ∧ m.2 ∉ l.map (·.2) then some (n * (m.2.top + 1)) else none
def column (row : ℕ) : Factor → Option Aff | (.leaf _, [a, ⟨r, []⟩]) => if r = row then some a else none | _ => none
def placed (ts : List Term) (lo hi : ℤ) : Option (List Rule) := let o := ts.flatMap fun t => (Ev.grow quick ([] : List _) none 99 [] t).map Ev.tidy
  (o.head?.bind fun t => t.fs.findSome? fun | (.leaf _, [a, b]) => some (a, b.c) | _ => none).bind fun (a, r) => match Site.down a with
    | ⟨0, [(W, c), (n, y), (1, x)]⟩ => (o.mapM (Site.run a (num r) y)).bind fun l =>
      if ((W = 2 ^ 25 ∧ n = 512) ∧ (c.top = 7 ∧ x.top = 511 ∧ 511 < y.top) ∧ lo ≤ 0 ∧ 0 ≤ hi) ∧ l.all (fun q => q.1 + q.2.top ≤ y.top) ∧
        rising (·.1) (fun q => q.1 + q.2.top) 0 (l.insertionSort (·.1 ≤ ·.1)) then some (l.map fun q => .places r q.1 (q.2.top + 1) lo hi) else none
    | _ => none
def parsed (row : ℕ) (q : Said) : Option (List Rule) := match bare q.1.terms with
  | [⟨1, [], [f]⟩] => (column row f).bind fun a => (dense a.ms).map fun n => [if q.2 = (0, 1) then .bits a.c n else .range a.c n q.2.1 q.2.2]
  | [⟨1, [], [f, g]⟩, ⟨-1, [], [h]⟩] => (column row f).bind fun a => (column row g).bind fun b => (dense b.ms).bind fun n =>
    if q.2 = (0, 0) ∧ column row h = some b then if a = b then some [.bits b.c n] else if a = num b.c then some [.first b.c n] else
      if b = ⟨a.c + 1, a.ms⟩ then some [.after a.c n] else none else none
  | [⟨1, [], [h]⟩, ⟨-1, [], [f, g]⟩] => (column row f).bind fun a => (column row g).bind fun b =>
    if q.2 = (0, 0) ∧ a.ms = [] ∧ b.ms = [] then if column row h = some a then some [.within a.c b.c] else
      if column row h = some b then some [.within b.c a.c] else none else none
  | ts => placed ts q.2.1 q.2.2

variable {p : ℕ} [Big p] [_root_.Fact p.Prime] {u : List ℕ → ZMod p} {row : ℕ} {e : Env}
theorem dense_ok : ∀ {l n}, dense l = some n → (∀ e, Ok e → Aff.val e ⟨0, l⟩ < n) ∧ ∀ i < n, ∃ e, Ok e ∧ Aff.val e ⟨0, l⟩ = i
  | [], _, rfl => ⟨fun _ _ => one_pos, fun _ h => ⟨_, ok_zero, (Nat.lt_one_iff.1 h).symm⟩⟩
  | (n, v) :: l, _, h => by
    obtain ⟨_, d, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨⟨rfl, out⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨a, b⟩ := dense_ok d; have pos := Nat.zero_lt_of_lt (a _ ok_zero); dsimp only at *
    have val e : Aff.val e ⟨0, (n, v) :: l⟩ = n * e v + Aff.val e ⟨0, l⟩ := by simp [Aff.val]
    refine ⟨fun e he => by have := a e he; have := Nat.mul_le_mul_left n (he v); rw [val, mul_add]; omega, fun i lt => ?_⟩
    obtain ⟨e, he, k⟩ := b _ (Nat.mod_lt i pos)
    exact ⟨_, he.update (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul lt)), by rw [val, update_self, Aff.val_update ⟨0, l⟩ out, k, Nat.div_add_mod]⟩
theorem dense_iff {a : Aff} {n} (h : dense a.ms = some n) (P : ℕ → Prop) : (∀ e, Ok e → P (a.val e)) ↔ ∀ i < n, P (a.c + i) :=
  have val e : a.val e = a.c + Aff.val e ⟨0, a.ms⟩ := by simp [Aff.val]
  ⟨fun k i lt => let ⟨e, he, z⟩ := (dense_ok h).2 i lt; z ▸ val e ▸ k e he, fun k e he => val e ▸ k _ ((dense_ok h).1 e he)⟩
omit [Big p] in
theorem column_val {f a} (h : column row f = some a) : f.1.val (fun _ => u) 0 (f.2.map (Aff.val e)) = u [a.val e, row] := by
  unfold column at h; split at h; swap; · cases h
  obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h; simp [Head.val, Aff.val]
theorem sum_runs {R} [AddCommMonoid R] (x : R) (y : ℕ) {l : List (ℕ × Var)} (up : l.Pairwise fun a b => a.1 + a.2.top < b.1) :
    (l.map fun q => if q.1 ≤ y ∧ y ≤ q.1 + q.2.top then x else 0).sum = if ∃ q ∈ l, q.1 ≤ y ∧ y ≤ q.1 + q.2.top then x else 0 := by
  induction up with
  | nil => simp
  | @cons q l n _ ih =>
    rw [List.map_cons, List.sum_cons, ih]; by_cases i : q.1 ≤ y ∧ y ≤ q.1 + q.2.top; swap; · simp only [List.exists_mem_cons_iff, i, false_or, if_false, zero_add]
    rw [if_pos i, if_neg fun ⟨q, m, _⟩ => by have := n q m; omega, if_pos ⟨q, .head _, i⟩, add_zero]
theorem placed_iff {ts lo hi l} (c : placed ts lo hi = some l) : (∀ e, Ok e → Between lo hi (sumT (fun _ => u) e ts 0)) ↔ ∀ x ∈ l, x.Holds row u := by
  obtain ⟨⟨a, r⟩, -, c⟩ := Option.bind_eq_some_iff.1 c; dsimp only at c; split at c; swap; · cases c
  rename_i W k n y x form; obtain ⟨l, m, c⟩ := Option.bind_eq_some_iff.1 c
  obtain ⟨⟨⟨⟨rfl, rfl⟩, ⟨t, t', t''⟩, z⟩, le, up⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 c
  have perm := List.perm_insertionSort (fun x y : ℕ × Var => x.1 ≤ y.1) l
  have val e (he : Ok e) : sumT (fun _ => u) e ts 0 = if ∃ q ∈ l, q.1 ≤ e y ∧ e y ≤ q.1 + q.2.top then u [2 ^ 25 * e k + 512 * e y + e x, r] else 0 := by
    rw [show sumT _ e ts 0 = sumT (fun _ => u) e (ts.flatMap fun t => (Ev.grow quick ([] : List _) none 99 [] t).map Ev.tidy) 0 by
      clear * - he; induction ts with
      | nil => rfl
      | cons t ts ih =>
        rw [List.flatMap_cons, sumT_append, ← ih, Ev.sumT_tidy, sumT_cons]
        simpa using (Ev.grow_val («σ» := fun _ => u) (G := quick) (cond := none) Site.none_hold ⟨he, nofun⟩ 99 [t] []).symm]
    simp only [← perm.mem_iff]; rw [← sum_runs _ _ (rising_ok up).2, (perm.map _).sum_eq]
    rw [show 2 ^ 25 * e k + 512 * e y + e x = a.val e by rw [← Site.down_val, form]; simp [Aff.val, add_assoc]]
    generalize List.flatMap _ ts = o at m; clear * - m; induction o generalizing l with
    | nil => cases m; rfl
    | cons t o ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at m; obtain ⟨q, s, l, m, rfl⟩ := m
      have := (Site.run_val (p := p) (w := fun l => (u l).valMinAbs) (e := e) s).2
      rw [cast_least] at this; rw [sumT_cons, ih l m, this]; simp
  rw [List.forall_mem_map]; refine ⟨fun h q j a ha i hi b hb => ?_, fun h e he => ?_⟩
  · have := of_decide_eq_true (List.all_eq_true.1 le q j)
    have he := ((ok_zero.update (v := k) (i := a) (by omega)).update (v := y) (i := q.1 + i) (by omega)).update (v := x) (i := b) (by omega)
    have ne : k ≠ x ∧ k ≠ y ∧ y ≠ x := by refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; omega)
    have := h _ he; rw [val _ he, if_pos ⟨q, j, by simp [ne]; omega⟩] at this; simpa [ne] using this
  rw [val e he]; split; swap; · exact ⟨0, z.1, z.2, by simp⟩
  obtain ⟨q, j, a, b⟩ := ‹∃ _, _›; have := he k; have := he x
  simpa [Nat.add_sub_cancel' a] using h q j (e k) (by omega) (e y - q.1) (by omega) (e x) (by omega)
omit [Big p] in
theorem between_zero {x : ZMod p} : Between 0 0 x ↔ x = 0 := ⟨fun ⟨_, a, b, c⟩ => by simpa [le_antisymm b a] using c, fun h => ⟨0, le_rfl, le_rfl, by simpa⟩⟩
omit [Big p] in
theorem between_one {x : ZMod p} : Between 0 1 x ↔ IsIdempotentElem x := .trans ⟨fun ⟨n, _, _, c⟩ => by interval_cases n <;> simp [c],
  fun h => h.elim (⟨0, le_rfl, zero_le_one, by simpa using ·⟩) (⟨1, zero_le_one, le_rfl, by simpa using ·⟩)⟩ IsIdempotentElem.iff_eq_zero_or_one.symm
theorem parsed_iff {q l} (c : parsed row q = some l) : Bridge.Tidy [q] u ↔ ∀ x ∈ l, x.Holds row u := by
  rw [show Bridge.Tidy [q] u ↔ ∀ e, Ok e → Between q.2.1 q.2.2 (sumT (fun _ => u) e (bare q.1.terms) 0) from
    List.forall_mem_singleton.trans (forall₂_congr fun e he => by rw [bare_val _ he]; rfl)]
  unfold parsed at c; split at c; rotate_right; · exact placed_iff c
  all_goals rename_i z; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some] at c; rw [z]
  · obtain ⟨a, f, n, d, rfl⟩ := c; have := dense_iff d (Between q.2.1 q.2.2 <| u [·, row])
    split_ifs with r; exacts [by simpa [column_val f, Rule.Holds, r, between_one] using this, by simpa [column_val f, Rule.Holds] using this]
  · obtain ⟨a, f, b, g, n, d, ⟨r, h⟩, c⟩ := c
    simp only [r, between_zero, sumT_cons, sumT_nil, Term.val_flat, prodF_cons, prodF_nil, column_val f, column_val g, column_val h]
    split_ifs at c <;> cases c <;> subst_vars
    · simpa [Rule.Holds, add_neg_eq_zero, IsIdempotentElem] using dense_iff d fun i => u [i, row] * u [i, row] = u [i, row]
    · simpa [Rule.Holds, add_neg_eq_zero, mul_comm] using dense_iff d fun i => u [i, row] * u [b.c, row] = u [i, row]
    · simpa [Rule.Holds, add_neg_eq_zero, mul_comm, Aff.val, add_right_comm _ 1] using dense_iff (a := a) d fun i => u [i + 1, row] * u [i, row] = u [i + 1, row]
  obtain ⟨⟨a, _⟩, f, ⟨b, _⟩, g, ⟨r, rfl, rfl⟩, c⟩ := c
  have all {P : Prop} : (∀ e, Ok e → P) ↔ P := ⟨fun h => h _ ok_zero, fun h _ _ => h⟩
  split_ifs at c with h h' <;> cases c
  · simp [r, between_zero, column_val f, column_val g, column_val h, Aff.val, all, Rule.Holds, add_neg_eq_zero, eq_comm]
  · simp [r, between_zero, column_val f, column_val g, column_val h', Aff.val, all, Rule.Holds, add_neg_eq_zero, eq_comm, mul_comm]
end KL.Lots
