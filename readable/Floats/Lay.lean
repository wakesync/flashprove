-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The residues of a late claim are laid into sections, and read from there. -/
import Floats.Runs
import Floats.CloseTwins
import Direct.QueryCopies
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
variable {s : Section.V} {r : Run.V} {y : LeafV} {q k : ℕ} {α β γ : Type}
/-- The run has all entries of its array. -/
def _root_.Readable.Run.V.Whole (r : Run.V) : Prop := r.x.shape.prod ≤ c * r.rows * r.n ∧ (r.rows = 1 ∨ ∃ m, r.held = .own m)
theorem laid_lay {ys held rows n key} (h : s.Laid q) (u : ∀ y ∈ ys, LeafV.Under y q) : (Section.lay.V s ys held rows n key).2.Laid q := by
  have le := le_roundUp (a := s.size) (lt_min (Nat.two_pow_pos (log2 (ys.length * (rows * pitch rows n)))) (by decide : 0 < 1024))
  have step {a z i j : ℕ} (lt : i < j) : a + i * z + z ≤ a + j * z := by nlinarith
  refine ⟨h.kind, List.forall_mem_append.2 ⟨fun r m => (h.runs r m).imp_right (·.trans (le.trans (Nat.le_add_right ..))), fun r m => ?_⟩,
    List.pairwise_append.2 ⟨h.apart, List.pairwise_iff_getElem.2 fun i j _ _ lt => ?_, fun r m z n => ?_⟩⟩
  · obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 m; exact ⟨u _ (List.getElem_mem _), step lt⟩
  · simpa only [List.getElem_mapIdx] using step lt
  · obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 n; exact (h.runs r m).2.trans (le.trans (Nat.le_add_right ..))
theorem spelled_place (h : s.Laid q) (e : 0 < s.size → s.Advised) (m : r ∈ s.runs) {card row i} (u : card < c) (a : row < r.rows) (b : i < r.n) :
    s.spelled [card, Run.place.V r row i] = s.spell (r.x.res (Run.number.V r c card row i)) := by
  obtain ⟨lt, v⟩ := h.res_place (card := card) m a b
  rw [e (Nat.zero_lt_of_lt lt), ← v]; exact if_pos (.cons u (.cons (lt.trans_le (le_roundUp (by decide))) .nil))
theorem parts_read (h : s.Laid q) (e : 0 < s.size → s.Advised) : ∃ l : List (ℕ → F), Section.parts.V s = pure l ∧
    ∀ i : ℕ, ∀ r ∈ s.runs[i]?, r.Whole → ∀ j < r.x.shape.prod, l[i]! j = s.spell (r.x.res j) := by
  refine ⟨_, by simp only [Section.parts.V, V.define, pure_bind, map_pure]; exact List.mapM_pure, fun i r m ⟨le, w⟩ j lt => ?_⟩
  have at' := @spelled_place _ _ _ _ h e (List.mem_of_getElem? m); replace lt := lt.trans_le le
  have split {a b j} (lt : j < a * b) : ∃ u < a, ∃ v < b, j = b * u + v :=
    ⟨_, Nat.div_lt_of_lt_mul (mul_comm a b ▸ lt), _, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)), (Nat.div_add_mod ..).symm⟩
  have flat {f : ℕ → F} (lt : j < c * r.n) : Leaf.numbered.V ⟨⟨[c * r.n], clip (tops [c * r.n]) (onFirst fun j => onNone (f j))⟩, none⟩ j = f j := by
    simpa [digits.V, lt] using numbered_digits (x := ⟨⟨[c * r.n], clip (tops [c * r.n]) (onFirst fun j => onNone (f j))⟩, none⟩) (.cons lt .nil)
  rw [getElem!_def, List.getElem?_map, Option.mem_def.1 m]
  cases held : r.held <;> simp only [Run.number.V, held, Option.map, if_true, Bool.false_eq_true, if_false] at at' ⊢
  · obtain ⟨z, a, i, b, rfl⟩ := split lt; obtain ⟨card, u, row, v, rfl⟩ := split a
    have this f := numbered_digits (x := ⟨⟨[c, r.rows, r.n], f⟩, none⟩) (.cons u (.cons v (.cons b .nil)))
    simp [digits.V] at this; simp [this, u, v, b, at' u v b]
  all_goals have one : r.rows = 1 := w.resolve_right (by simp [held]); simp only [one, mul_one, one_mul, add_zero] at *; rw [flat lt]
  · rw [sum_split lt fun a i => s.spelled [a, Run.place.V r 0 i], at' (Nat.div_lt_of_lt_mul (mul_comm c _ ▸ lt)) one_pos
      (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt))), add_zero, Nat.div_add_mod]
  · rw [sum_comm, sum_split (mul_comm c _ ▸ lt) fun i a => s.spelled [a, Run.place.V r 0 i],
      at' (Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt lt))) one_pos (Nat.div_lt_of_lt_mul lt), Nat.div_add_mod]

abbrev Sections := List Section.V
variable (x : LateSum.V) (kinds : ℕ → ℕ × Bool × LeafV)
/-- The array under a key. -/
def keyedBy (k n : ℕ) : ArrV := if k = 5 then x.cells.head!.2.1.toArrV else x.tables[n]!.1.toArrV
def Ordered' (σ : Sections) : Prop := σ.length = 8 ∧ ∀ k < 8, let s := σ[k]!
  (s.digits, s.signed, s.powers) = kinds k ∧ s.Laid x.modulus ∧ ∀ r ∈ s.runs, ∀ n ∈ r.key, r.Whole ∧ r.x.toArrV = keyedBy x k n
def RunsOn (σ σ' : Sections) : Prop := ∀ k i : ℕ, ∀ r ∈ σ[k]!.runs[i]?, r ∈ σ'[k]!.runs[i]?
def LiesAt (σ : Sections) (k : ℕ) (y : LeafV) (p : RunAt) : Prop := p.1 = k ∧ ∃ r ∈ σ[k]!.runs[p.2]?, r.Whole ∧ r.x.toArrV = y.toArrV
/-- m lays runs, and R holds from then on. -/
def Lays' (m : StateT Sections V α) (R : Sections → α → Prop) : Prop := ∀ σ, Ordered' x kinds σ → Makes (m σ) fun p =>
  Ordered' x kinds p.2 ∧ RunsOn σ p.2 ∧ ∀ σ', RunsOn p.2 σ' → R σ' p.1
/-- The first run of the numbers. -/
def NumbersAt (σ : Sections) (i : ℕ) : Prop := ∃ first, ∀ k, ∀ a ∈ x.numbers[k]?, ⟨a.1, .runs, first + k * 8, 1, 8, none⟩ ∈ σ[1]!.runs[i + k]?
structure Spotted (σ : Sections) (p : Spots) : Prop where
  tables : List.Forall₂ (fun a z => ∃ k, k ∈ [0, 6] ∧ LiesAt σ (k + 1) a.2.1 z.1 ∧ LiesAt σ k a.2.2 z.2) (LateSum.claims.V x) p.tables
  weights : List.Forall₂ (fun a z => LiesAt σ (if a.1.bits = 0 then 2 else 1) a.2.1 z.1 ∧ LiesAt σ (if a.1.bits = 0 then 3 else 0) a.2.2 z.2)
    x.weights p.weights
  (numbers : NumbersAt x σ p.numbers) (phi : LiesAt σ 1 x.phi p.phi)
  cells : List.Forall₂ (fun a z => LiesAt σ 4 a.1 z.1 ∧ LiesAt σ 5 a.2.1 z.2) x.cells p.cells
variable {x kinds} {σ : Sections}
theorem Lays'.pure {a : α} {R} (h : ∀ σ, R σ a) : Lays' x kinds (pure a) R := fun _ o => .pure ⟨o, fun _ _ _ => id, fun _ _ => h _⟩
theorem Lays'.bind {m : StateT Sections V α} {f : α → StateT Sections V β} {R S} (h : Lays' x kinds m R)
    (g : ∀ a, Lays' x kinds (f a) fun σ b => R σ a → S σ b) : Lays' x kinds (m >>= f) S := fun σ o =>
  Makes.bind (m := m σ) (h σ o) fun p ⟨o', a, b⟩ => (g p.1 p.2 o').mono fun _ ⟨o'', d, e⟩ =>
    ⟨o'', fun _ _ _ m => d _ _ _ (a _ _ _ m), fun σ' u => e σ' u (b σ' fun _ _ _ m => u _ _ _ (d _ _ _ m))⟩
theorem Lays'.mono {m : StateT Sections V α} {R S} (h : Lays' x kinds m R) (g : ∀ σ a, R σ a → S σ a) : Lays' x kinds m S :=
  fun σ o => (h σ o).mono fun _ => .imp_right (.imp_right fun e σ' u => g _ _ (e σ' u))
theorem Lays'.mapM {l : List α} {f : α → StateT Sections V β} {R : _ → _ → _ → Prop} (h : ∀ a ∈ l, Lays' x kinds (f a) (R · a)) :
    Lays' x kinds (l.mapM f) fun σ => List.Forall₂ (R σ) l := by
  induction l with
  | nil => exact .pure fun _ => .nil
  | cons a l ih => rw [List.mapM_cons]; exact (h a (.head _)).bind fun _ => (ih fun b m => h b (.tail _ m)).bind fun _ => .pure fun _ p q => .cons q p
theorem Lays'.flatMapM {l : List α} {f : α → StateT Sections V (List β)} {g : α → List γ} {R : _ → _ → _ → Prop}
    (h : ∀ a ∈ l, Lays' x kinds (f a) fun σ => List.Forall₂ (R σ) (g a)) : Lays' x kinds (l.flatMapM f) fun σ => List.Forall₂ (R σ) (l.flatMap g) := by
  induction l with
  | nil => exact .pure fun _ => .nil
  | cons a l ih =>
    rw [List.flatMapM_cons]; exact (h a (.head _)).bind fun _ => (ih fun b m => h b (.tail _ m)).bind fun _ => .pure fun _ p q => List.rel_append q p
theorem Ordered'.lay (o : Ordered' x kinds σ) (lt : k < 8) {ys held rows n key} (u : ∀ y ∈ ys, LeafV.Under y x.modulus ∧ ∀ first, ∀ i ∈ key,
      Run.V.Whole ⟨y, held, first, rows, n, key⟩ ∧ y.toArrV = keyedBy x k i) : let s := (Section.lay.V σ[k]! ys held rows n key).2
    Ordered' x kinds (σ.set k s) ∧ RunsOn σ (σ.set k s) ∧ (σ.set k s)[k]! = s := by
  intro s; have e j : (σ.set k s)[j]! = if k = j then s else σ[j]! := by
    split; exacts [by subst j; simp [o.1, lt], by simp [getElem!_def, *]]
  refine ⟨⟨List.length_set.trans o.1, fun j h => ?_⟩, fun j i r m => ?_, by simp [e]⟩ <;> rw [e] <;> split <;> try first | exact o.2 j h | exact m
  all_goals subst j
  · refine ⟨(o.2 k h).1, laid_lay (o.2 k h).2.1 (u · · |>.1), List.forall_mem_append.2 ⟨(o.2 k h).2.2, fun r m => ?_⟩⟩
    obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 m; exact (u _ (List.getElem_mem _)).2 _
  · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1).trans m
theorem lays_in {held key} (lt : k < 8) (u : y.Under x.modulus) (named : ∀ i ∈ key, y.toArrV = keyedBy x k i) :
    Lays' x kinds (layIn.V k y held key) (LiesAt · k y) := fun σ o => by
  refine Makes.bind (m := Section.take.V σ[k]! y held key) (Q := fun p => Ordered' x kinds (σ.set k p.2) ∧ RunsOn σ (σ.set k p.2) ∧
    LiesAt (σ.set k p.2) k y (k, p.1)) (Makes.require.bind fun _ le => .pure ?_) fun p ⟨a, b, d, r, m, e⟩ =>
      .pure ⟨a, b, fun _ g => ⟨d, r, g _ _ _ m, e⟩⟩
  cases e : List.findIdx? _ _ with
  | none =>
    have w first : Run.V.Whole ⟨y, held, first, _, _, key⟩ := ⟨of_decide_eq_true le, by cases held <;> simp⟩
    obtain ⟨a, b, d⟩ := o.lay lt (List.forall_mem_singleton.2 ⟨u, fun f i m => ⟨w f, named i m⟩⟩)
    exact ⟨a, b, rfl, _, (congrArg (·.runs[_]?) d).trans List.getElem?_concat_length, w _, rfl⟩
  | some i =>
    obtain ⟨h, p, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true p).1
    have := (o.2 k lt).2.2 _ (List.getElem_mem h) n (of_decide_eq_true p).2
    rw [Option.elim_some, show σ.set k σ[k]! = σ by simp [o.1, lt]]
    exact ⟨o, fun _ _ _ => id, rfl, _, List.getElem?_eq_getElem h, this.1, this.2.trans (named n rfl).symm⟩
theorem Lays'.set (f : Sections → α × Section.V) (g : α → StateT Sections V β) {R S}
    (h : Lays' x kinds (StateT.get >>= fun σ => StateT.modifyGet fun s => ((f σ).1, s.set k (f σ).2)) R) (u : ∀ a, Lays' x kinds (g a) fun σ b => R σ a → S σ b) :
    Lays' x kinds (StateT.get >>= fun σ => StateT.modifyGet (fun s => (PUnit.unit, s.set k (f σ).2)) >>= fun _ => g (f σ).1) S := h.bind u
theorem lays (fine : x.Fine) : Lays' x kinds (LateSum.lay.V x c) (Spotted x) := by
  unfold LateSum.lay.V; generalize hm : x.cells.mapM (m := StateT Sections V) _ = last
  have cells : Lays' x kinds last fun σ => List.Forall₂ (fun a z => LiesAt σ 4 a.1 z.1 ∧ LiesAt σ 5 a.2.1 z.2) x.cells := by
    subst hm; refine .mapM fun a m => (lays_in (by decide) (fine.cells a m).1 (by simp)).bind fun _ =>
      (lays_in (by decide) (fine.cells a m).2.1 fun _ _ => ?_).bind fun _ => .pure fun _ a b => ⟨b, a⟩
    rw [keyedBy, if_pos rfl, (fine.cells a m).2.2.1]
  clear hm
  have e : LateSum.claims.V x = x.tables.zipIdx.flatMap fun z => z.1.2.map fun a => (a.1, a.2, z.1.1) := by
    conv_lhs => rw [LateSum.claims.V, ← List.zipIdx_map_fst 0 x.tables, List.flatMap_map]
  refine .bind (R := fun σ => List.Forall₂ (fun a z => ∃ k, k ∈ [0, 6] ∧ LiesAt σ (k + 1) a.2.1 z.1 ∧ LiesAt σ k a.2.2 z.2) (LateSum.claims.V x))
    (e ▸ .flatMapM fun z m => .mono (.mapM fun a n => ?_) fun _ _ => List.forall₂_map_left_iff.2) fun T => .bind (.mapM (R := fun σ a z =>
      LiesAt σ (if a.1.bits = 0 then 2 else 1) a.2.1 z.1 ∧ LiesAt σ (if a.1.bits = 0 then 3 else 0) a.2.2 z.2) fun a m => ?_) fun W => ?_
  rotate_right
  · have u := fine.tables (a.1, a.2, z.1.1) (e ▸ List.mem_flatMap.2 ⟨z, m, List.mem_map_of_mem n⟩)
    refine (lays_in (by split <;> decide) u.2.1 ?_).bind fun _ => (lays_in (by split <;> decide) u.1 (by simp)).bind fun _ =>
      .pure fun _ a b => ⟨_, by split <;> decide, a, b⟩
    rintro _ ⟨⟩; rw [keyedBy, if_neg (by split <;> decide), getElem!_def, List.mem_zipIdx_iff_getElem?.1 m]
  · exact (lays_in (by split <;> decide) (fine.weights a m).1 (by simp)).bind fun _ => (lays_in (by split <;> decide) (fine.weights a m).2 (by simp)).bind
      fun _ => .pure fun _ a b => ⟨b, a⟩
  · refine .set (fun σ : Sections => Section.lay.V σ[1]! (x.numbers.map Prod.fst) Held.runs 1 8 none) (R := NumbersAt x) (fun n => layIn.V 1 x.phi Held.turns none >>= fun phi =>
      last >>= fun y => pure (Spots.mk T W y n phi)) (fun σ o => .pure ?_) fun _ => (lays_in (by decide) fine.phi.1 (by simp)).bind fun _ =>
      cells.bind fun _ => .pure fun _ g a b d f => ⟨f, d, b, a, g⟩
    obtain ⟨a, b, d⟩ := o.lay (k := 1) (by decide) (held := .runs) (rows := 1) (n := 8) (key := none)
      (List.forall_mem_map.2 fun y m => ⟨fine.numbers y m, fun _ => nofun⟩)
    exact ⟨a, b, fun _ g => ⟨_, fun k y m => g _ _ _ (by
      rw [d]; simp [Section.lay.V, List.getElem?_append_right, show x.numbers[k]? = _ from m, pitch]; rfl)⟩⟩
end Readable.Direct
