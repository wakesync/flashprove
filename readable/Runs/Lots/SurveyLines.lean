-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.SurveyParse
import Lots.SurveyLabels
/- The published lines say what the survey says. -/
namespace KL.Lots
open _root_.KL.Even Spec Bridge
open scoped Ev
variable {p : ℕ} [Big p] [_root_.Fact p.Prime] {C : Site} {S : Survey} {u : List ℕ → ZMod p} {filed : List (Entry × ℕ × Cuts)} {more : List Entry}
structure Lined (C : Site) (S : Survey) (filed : List (Entry × ℕ × Cuts)) : Prop where
  yards : (∀ R ∈ C.regions, ∃ Y ∈ S.yards, C.yard Y R) ∧ ∀ Y ∈ S.yards, ∃ R ∈ C.regions, C.yard Y R
  books : (∀ P ∈ C.pages, ∃ G ∈ S.books, C.book G P) ∧ ∀ G ∈ S.books, ∃ P ∈ C.pages, C.book G P
  cover : ∀ z ∈ C.labelled.flatten, ∃ q ∈ filed, neat [q.1] ≠ [] ∧ q.2.2 ≠ [] ∧ pick C.labelled q.2.1 = some z
  said : ∀ q ∈ filed, q.2.2 = [] → ∀ z ∈ neat [q.1], ∃ l ∈ parsed S.row z, l ⊆ S.rules ++ S.yards.flatMap (·.rules)
  all : ∀ x ∈ S.rules ++ S.yards.flatMap (·.rules), ∃ q ∈ filed, ∃ z ∈ neat [q.1], ∃ l ∈ parsed S.row z, x ∈ l
theorem neat_one {y : Entry} {z} (m : z ∈ neat [y]) : y.n.kind = .weight ∧ y.n.key = "tidy" := by
  obtain ⟨_, a, k⟩ := List.mem_filterMap.1 m; cases List.mem_singleton.1 a; exact (Option.ite_none_right_eq_some.1 k).1.imp_right (·.1)
theorem mem_neat {l : List Entry} {z} : z ∈ neat l ↔ ∃ y ∈ l, z ∈ neat [y] := by simp only [neat, List.mem_filterMap, List.mem_singleton, exists_eq_left]
/-- Masks are tested. -/
def Survey.Masked (S : Survey) : Prop := ∀ m ∈ S.masks, .bits m.1 m.2 ∈ S.rules ∧ (1 < m.2 → .after m.1 (m.2 - 1) ∈ S.rules)
omit [Big p] in
theorem Survey.Masked.runs (h : S.Masked) (k : ∀ x ∈ S.rules, x.Holds S.row u) : S.Runs u := fun ⟨c, n⟩ m => by
  have a := k _ (h _ m).1; have b (i) (lt : i + 1 < n) := k _ ((h _ m).2 (by omega)) i (Nat.lt_sub_of_add_lt lt); clear * - a b; dsimp only at *
  induction n with
  | zero => exact ⟨0, nofun⟩
  | succ n ih =>
    obtain ⟨k, e⟩ := ih (fun i lt => a i (by omega)) fun i lt => b i (by omega)
    obtain z | z := IsIdempotentElem.iff_eq_zero_or_one.1 (a n n.lt_succ_self)
    · exact ⟨min k n, Nat.forall_lt_succ_right.2 ⟨fun i lt => by simp [e i lt, lt], by simp [z]⟩⟩
    refine ⟨n + 1, Nat.forall_lt_succ_right.2 ⟨fun i lt => ?_, by simp [z]⟩⟩
    have := b (n - 1) (by omega); rw [show c + 1 + (n - 1) = c + n by omega, z, e _ (by omega)] at this
    rw [e i lt, if_pos, if_pos] <;> simp at this <;> omega
theorem tidy_iff (h : Filed p C S filed more) (k : Lined C S filed) (masked : S.Masked) :
    Bridge.Tidy (neat (filed.map (·.1) ++ more)) u ↔ S.Holds u := by
  have each {l} : Bridge.Tidy l u ↔ ∀ z ∈ l, Bridge.Tidy [z] u := by simp only [Bridge.Tidy, List.forall_mem_singleton]
  have line (t : Bridge.Tidy _ u) q (m : q ∈ filed) z n := each.1 t z (mem_neat.2 ⟨_, List.mem_append_left more (List.mem_map_of_mem (f := (·.1)) m), n⟩)
  have rules t x m := let ⟨q, a, z, b, _, c, d⟩ := k.all x m; (parsed_iff c).1 (line t q a z b) x d
  by_cases r : S.Runs u; swap; · exact iff_of_false (fun t => r (masked.runs fun x m => rules t x (List.mem_append_left _ m))) (r <| masked.runs ·.2.2)
  have run : C.Running (u [·, C.row]) := fun g m => h.sizes.1 ▸ r _ (h.marks g m)
  have yard {Y R} e := yard_iff (Y := Y) (R := R) run h.sizes.2 e; have book {G P} e := book_iff (G := G) (P := P) run e; rw [h.sizes.1] at yard book
  have label q (m : q ∈ filed) (o : q.2.2 ≠ []) z (n : z ∈ neat [q.1]) : ∃ y ∈ pick C.labelled q.2.1, Bridge.Tidy [y] u ↔ Bridge.Tidy [z] u := by
    have := List.all_eq_true.1 h.all q m; rw [Site.filed, if_pos (neat_one n).2] at this
    obtain ⟨y, a, ⟨-, b⟩, c⟩ := Site.kept_iff (Site.sorted h.sorted) (h.hold r) (List.all_eq_true.1 (of_decide_eq_true this).2 z n) o
    rw [cast_least] at c; exact ⟨y, a, by simpa only [Bridge.Tidy, List.forall_mem_singleton, b, Between] using c (Between z.2.1 z.2.2)⟩
  have : Bridge.Tidy (neat (filed.map (·.1) ++ more)) u ↔ Bridge.Tidy C.labelled.flatten u ∧ ∀ x ∈ S.rules ++ S.yards.flatMap (·.rules), x.Holds S.row u := by
    refine ⟨fun t => ?_, fun ⟨a, b⟩ => each.2 fun z m => ?_⟩
    · refine ⟨each.2 fun y m => ?_, rules t⟩
      obtain ⟨q, a, b, c, d⟩ := k.cover y m; obtain ⟨z, b⟩ := List.exists_mem_of_ne_nil _ b; obtain ⟨_, e, f⟩ := label q a c z b
      cases d.symm.trans e; exact f.2 (line t q a z b)
    obtain ⟨y, i, n⟩ := mem_neat.1 m; clear m; obtain ⟨q, m, rfl⟩ := List.mem_map.1 ((List.mem_append.1 i).resolve_right (h.other y · (neat_one n).1))
    by_cases o : q.2.2 = []; · obtain ⟨l, c, d⟩ := k.said q m o z n; exact (parsed_iff c).2 fun x j => b x (d j)
    obtain ⟨y, c, d⟩ := label q m o z n; exact d.1 (each.1 a y (picked c))
  rw [this, show Bridge.Tidy C.labelled.flatten u ↔ (∀ R ∈ C.regions, Bridge.Tidy (R.lines C.M ++ R.marked C.M C.W) u) ∧ ∀ P ∈ C.pages, Bridge.Tidy (P.lines C.M) u by
    simp only [Bridge.Tidy, Site.labelled, List.flatten_append, List.forall_mem_append, List.forall_mem_flatten, List.forall_mem_map],
    List.forall_mem_append, List.forall_mem_flatMap]
  refine ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨fun Y m => let ⟨R, n, e⟩ := k.yards.2 Y m; (yard e).1 ⟨a R n, d Y m⟩,
    fun G m => let ⟨P, n, e⟩ := k.books.2 G m; (book e).1 (b P n), c⟩, fun ⟨a, b, c⟩ => ⟨⟨fun R m => let ⟨Y, n, e⟩ := k.yards.1 R m; ((yard e).2 (a Y n)).1,
    fun P m => let ⟨G, n, e⟩ := k.books.1 P m; (book e).2 (b G n)⟩, c, fun Y m => let ⟨_, _, e⟩ := k.yards.2 Y m; ((yard e).2 (a Y m)).2⟩⟩

/-! ## Tests -/
/-- What an entry gives: rules, or the number of a line on labels. -/
def told (row : ℕ) (q : Entry × ℕ × Cuts) : List (Option (Rule ⊕ ℕ)) :=
  (neat [q.1]).flatMap fun z => if q.2.2 = [] then (parsed row z).elim [none] (·.map (some <| .inl ·)) else [some (.inr q.2.1)]
def wanted (C : Site) (S : Survey) : List (Rule ⊕ ℕ) := (S.rules ++ S.yards.flatMap (·.rules)).map .inl ++
  C.labelled.zipIdx.flatMap fun q => (List.range q.1.length).map fun j => .inr (4096 * q.2 + j)
def entryAt {α : Type} (ls : List (List α)) (k : ℕ) : Option α := ls[k / 128]?.bind (·[k % 128]?)
/-- The numbers reachAll all entries. -/
def reachAll {α : Type} (ls : List (List α)) (ks : List ℕ) : Bool := ls.all (·.length ≤ 128) ∧ ks.foldl (fun a k => a ||| 1 <<< k) 0 + 1 = 2 ^ (128 * ls.length)
theorem reach_iff {α : Type} {ls : List (List α)} {ks} (h : reachAll ls ks) {x} : x ∈ ks.filterMap (entryAt ls) ↔ x ∈ ls.flatten := by
  obtain ⟨a, b⟩ := of_decide_eq_true h
  refine List.mem_filterMap.trans ⟨fun ⟨_, _, h⟩ => let ⟨l, u, v⟩ := Option.bind_eq_some_iff.1 h; List.mem_flatten.2 ⟨l, List.mem_of_getElem? u, List.mem_of_getElem? v⟩, fun m => ?_⟩
  obtain ⟨l, u, v⟩ := List.mem_flatten.1 m; have := of_decide_eq_true (List.all_eq_true.1 a l u)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem u; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem v
  refine ⟨128 * i + j, ?_, by simp [entryAt, show (128 * i + j) / 128 = i by omega, show j % 128 = j by omega, hi, hj]⟩
  have bit n z : (ks.foldl (fun a k => a ||| 1 <<< k) z).testBit n → z.testBit n ∨ n ∈ ks := by
    clear * -; induction ks generalizing z with
    | nil => exact .inl
    | cons k ks ih => intro h; have := ih _ h; simp [Nat.one_shiftLeft, Nat.testBit_two_pow] at this ⊢; tauto
  exact (bit _ 0 (by rw [Nat.eq_sub_of_add_eq b, Nat.testBit_two_pow_sub_one]; simp; omega)).resolve_left (by simp)
/-- Each of l has a partner among ls, by number, and all of ls are taken. -/
def mated {α β : Type} (f : α → β → Bool) (ls : List (List α)) (q : β × ℕ) : Bool := (entryAt ls q.2).any (f · q.1)
theorem mated_ok {α β : Type} {f : α → β → Bool} {ls l ks ks'} (a : (List.zip l ks).all (mated f ls)) (n : l.length = ks.length) (b : reachAll ls (ks ++ ks')) (c : ks'.filterMap (entryAt ls) = []) :
    (∀ y ∈ l, ∃ x ∈ ls.flatten, f x y) ∧ ∀ x ∈ ls.flatten, ∃ y ∈ l, f x y := by
  replace a q m := (Option.any_eq_true ..).1 (List.all_eq_true.1 a q m); replace b {x} := reach_iff b (x := x); rw [List.filterMap_append, c, List.append_nil] at b
  refine ⟨fun y m => ?_, fun x m => ?_⟩
  · obtain ⟨q, j, rfl⟩ := List.mem_map.1 (List.map_fst_zip n.le ▸ m :); obtain ⟨x, u, v⟩ := a q j
    exact ⟨x, b.1 (List.mem_filterMap.2 ⟨_, (List.of_mem_zip j).2, u⟩), v⟩
  obtain ⟨k, m, e⟩ := List.mem_filterMap.1 (b.2 m); obtain ⟨q, j, rfl⟩ := List.mem_map.1 (List.map_snd_zip n.ge ▸ m :); obtain ⟨_, u, v⟩ := a q j
  cases e.symm.trans u; exact ⟨_, (List.of_mem_zip j).1, v⟩
theorem mem_told {row q x} (m : some x ∈ told row q) :
    x.elim (fun x => ∃ z ∈ neat [q.1], ∃ l ∈ parsed row z, x ∈ l) fun k => neat [q.1] ≠ [] ∧ q.2.2 ≠ [] ∧ q.2.1 = k := by
  obtain ⟨z, a, m⟩ := List.mem_flatMap.1 m; split at m; swap; · cases List.mem_singleton.1 m; exact ⟨List.ne_nil_of_mem a, ‹_›, rfl⟩
  cases e : parsed row z <;> rw [e] at m; · cases List.mem_singleton.1 m
  obtain ⟨_, b, ⟨⟩⟩ := List.mem_map.1 m; exact ⟨z, a, _, e, b⟩
/-- **The entries give just what is wanted.** -/
theorem lined {ls ks} (a : filed.flatMap (told S.row) = (List.filterMap (entryAt ls) ks).map some) (b : wanted C S = ls.flatten) (c : reachAll ls ks = true)
    (d : C.labelled.all (·.length ≤ 4096) = true) (yards : (∀ R ∈ C.regions, ∃ Y ∈ S.yards, C.yard Y R) ∧ ∀ Y ∈ S.yards, ∃ R ∈ C.regions, C.yard Y R)
    (books : (∀ P ∈ C.pages, ∃ G ∈ S.books, C.book G P) ∧ ∀ G ∈ S.books, ∃ P ∈ C.pages, C.book G P) : Lined C S filed := by
  have h x : x ∈ filed.flatMap (told S.row) ↔ x ∈ (wanted C S).map some := by simp only [a, b, List.mem_map, reach_iff c]
  have given {x} (m : x ∈ wanted C S) := List.mem_flatMap.1 ((h _).2 (List.mem_map_of_mem m))
  refine ⟨yards, books, fun z m => ?_, fun q m o z n => ?_, fun x m => (given (List.mem_append_left _ (List.mem_map_of_mem m))).imp fun _ => .imp_right mem_told⟩
  · obtain ⟨l, a, b⟩ := List.mem_flatten.1 m; have := of_decide_eq_true (List.all_eq_true.1 d l a)
    obtain ⟨i, a⟩ := List.getElem?_of_mem a; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem b
    obtain ⟨q, c, d⟩ := given (List.mem_append_right _ (List.mem_flatMap.2 ⟨(l, i), List.mem_zipIdx_iff_getElem?.2 a, List.mem_map_of_mem (List.mem_range.2 hj)⟩))
    obtain ⟨d, e, f⟩ := mem_told d
    exact ⟨q, c, d, e, by simp [pick, f, show (4096 * i + j) / 4096 = i by omega, show j % 4096 = j by omega, a, hj]⟩
  have all x (k : x ∈ (parsed S.row z).elim [none] (·.map (some <| Sum.inl ·))) := (h x).1 (List.mem_flatMap.2 ⟨q, m, List.mem_flatMap.2 ⟨z, n, by rwa [if_pos o]⟩⟩)
  cases e : parsed S.row z <;> rw [e] at all; · simpa using all _ (.head _)
  exact ⟨_, rfl, fun x k => by simpa [wanted] using all _ (List.mem_map_of_mem k)⟩
end KL.Lots
