-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Look-ups in the codes. -/
import Chain.OneHot
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
variable [Setting] [M : Far] (f : Framed) {t : Grid.V} {A : Axes} {eq : List ArrV}
omit [Setting] in
theorem bare_rank : Bare [rank] := by simp [Bare, rank, axis]
include f
theorem makes_byPosition' {w : LeafV} (b : Bare A) :
    Makes (byPosition.V w A) (Is · (position ++ A) fun _ η => w (index position η % stripLength :: A.map η)) := by
  have p : Proper position := (framed_proper f).of_sub (by simp [position, Outline.spanAxes, pos, axis]) (by simp +contextual [tokens, List.subset_def])
  obtain ⟨-, n, -, -, k, -⟩ := framed_volumes f
  refine .map ((makes_knownOn (List.forall_mem_append.2 ⟨p.2.1, b⟩)).mono fun _ h => (h.of fun _ η r => ?_).is)
  have lt : index position η < strips * stripLength := (index_lt r p.volume_pos).trans_eq (n.trans k.symm)
  rw [List.map_append, flat_map, List.drop_left' (List.length_map _), ← sum_same' lt fun j => w (j % stripLength :: A.map η), sum_digits]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun i m => by rw [(cut_up (mem_range.1 m)).2]
theorem makes_byPosition {w : LeafV} : Makes (byPosition.V w []) (Is · position fun _ η => w [index position η % stripLength]) :=
  (makes_byPosition' (A := []) f nofun).mono fun _ h => List.append_nil position ▸ h
variable (laid : Laid t (tokens ++ A) code.width) (sub : A.Sublist (heads ++ source :: coordinates))
include laid sub
theorem Laid.proper : Proper (Grid.axes.V t) ∧ rank ∉ Grid.axes.V t := by
  have s : (tokens ++ A).Sublist (tokens ++ heads ++ source :: coordinates) := List.append_assoc .. ▸ sub.append_left _
  refine ⟨(framed_proper f).of_sub (laid.1.nodup_iff.2 ((framed_proper f).1.sublist s)) fun _ m => s.subset (laid.1.subset m), fun m => ?_⟩
  have := List.mem_map_of_mem (f := (·.name)) (s.subset (laid.1.subset m)); revert this
  simp [tokens, position, Outline.spanAxes, heads, coordinates, Bfloat.pairs, splitAxis, axis, rank, Model.card, cardAxis, slot, pos, source, Bfloat.side]
  decide
theorem makes_stepped {w : LeafV} : Makes (stepped.V t w) (Is · (Grid.axes.V t) fun θ η =>
    ∑ s ∈ range (code.ranks + 1), w [index position η % stripLength, s] * rankOf (t.at θ η) s) := by
  obtain ⟨p, out⟩ := laid.proper f sub
  refine (makes_stored (List.forall_mem_append.2 ⟨p.2.1, bare_rank⟩) (has_states p laid.2.1 laid.2.2).2).bind fun _ h =>
    (makes_byPosition' f bare_rank).bind fun _ k => (makes_stored p.2.1 ((k.mul h).summed (by simp) bare_rank).2).bind fun _ u =>
      .pure (u.congr (fun _ => .rfl) fun θ η _ => sum_congr rfl fun s _ => ?_)
  have e v (m : v ∈ Grid.axes.V t) : Function.update η rank s v = η v := Function.update_of_ne (by rintro rfl; exact out m) ..
  simp only [sumOn, List.map_singleton, Function.update_self]
  rw [index_congr fun v m => e v (laid.1.symm.subset (by simp [tokens, m]))]; unfold Grid.V.at; rw [List.map_congr_left e]
variable {query : Option OnPairs.V}
theorem makes_rankAt (h : eq.map (·.shape) = (ranks query.isNone).map ([·])) : Makes (rankAt.V t query eq) (Is · (Grid.axes.V t) fun θ η =>
    ∑ a ∈ range (ranks query.isNone).head!, ∑ d ∈ range downs, eq[0]! [a] * (if isTotal then eq[1]! [d] else 1) *
      query.elim keyAt (·.onRank (index position η % stripLength)) (t.at θ η) a d) := by
  have p := (laid.proper f sub).1; have pos {w} := makes_byPosition f (w := w)
  unfold rankAt.V; extract_lets read
  have R first n w : Makes (read first n w) (Is · (Grid.axes.V t) fun θ η => ∑ s ∈ range (n + 1), w s * stateOf (t.at θ η) first n s) :=
    .map (makes_read p laid.2.1)
  have L : 0 < stripLength := Nat.pos_of_ne_zero fun z => by simpa [z] using (framed_volumes f).2.2.2.2.1
  unfold keyAt OnPairs.V.onRank coarseAt fineAt downs rankOf; unfold ranks at h ⊢
  cases tot : isTotal <;> simp only [tot, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, List.head!_cons] at h ⊢
  · obtain _ | ⟨u, _ | _⟩ := eq <;> try (simp at h; done)
    cases query; · exact (R _ _ _).mono fun _ h => h.congr (fun _ => .rfl) fun θ η _ => by simp [-ite_mul, sum_states]
    refine pos.bind fun _ a => (R _ _ _).bind fun _ b => pos.bind fun _ c => (R _ _ _).bind fun _ d =>
      (makes_stored p.2.1 ((a.mul b).add (c.mul d)).2).bind fun _ k => .pure (k.congr (fun _ => .rfl) fun θ η _ => ?_)
    simp only [sum_states, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by simp; ring
  obtain _ | ⟨u, _ | ⟨v, _ | _⟩⟩ := eq <;> try (cases query <;> simp at h; done)
  have size : Arr.size.V u = if query.isNone then 66 else 68 := by cases query <;> simp_all [Arr.size.V]
  have K : code.ranks = 65 ∧ code.powers = 12 := by rw [code, KL.Far.Setting.code, if_pos tot]; exact ⟨rfl, rfl⟩
  refine makes_given_pick.bind fun y Q => ?_
  have B (w : ℕ → 𝔽) : Makes (read code.power code.powers fun s => ∑ d ∈ range 4, y [s, d] * w d)
      (Is · (Grid.axes.V t) fun θ η => ∑ d ∈ range 4, w d * belowAt (t.at θ η) d) :=
    (R _ _ _).mono fun _ h => h.congr (fun _ => .rfl) fun θ η _ => by
      simp only [belowAt, sum_mul, mul_sum]; rw [sum_comm, K.2]
      exact sum_congr rfl fun d i => sum_congr rfl fun s j => by rw [Q _ (mem_range.1 j) _ (mem_range.1 i)]; simp [mem_range.1 j]
  cases query
  · refine (R _ _ _).bind fun _ a => (B _).bind fun _ b => (makes_stored p.2.1 (a.mul b).2).bind fun _ k => .pure (k.congr (fun _ => .rfl) fun θ η _ => ?_)
    simp only [sum_above, size, sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp; ring
  rename_i w
  refine makes_define.bind fun z Z => (R _ _ _).bind fun _ a₁ => (B _).bind fun _ b₁ => (R _ _ _).bind fun _ a₂ => (B _).bind fun _ b₂ =>
    (makes_stepped f laid sub).bind fun _ s => (B _).bind fun _ b => pos.bind fun _ c =>
    (makes_stored p.2.1 ((s.mul b).add (c.mul ((a₁.mul b₁).add (a₂.mul b₂)))).2).bind fun _ k => .pure (k.congr (fun _ => .rfl) fun θ η _ => ?_)
  have lt := Nat.mod_lt (index position η) L; generalize index position η % stripLength = i, t.at θ η = x at lt
  have four : belowAt x 4 = 0 := sum_eq_zero fun s _ => if_neg (by omega)
  have step : ∑ s ∈ range (code.ranks + 1), z [i, s] * rankOf x s =
      ∑ a ∈ range 68, u [a] * ∑ rung ∈ range 65, w.coarse [rung, i] * rankOf x (rung + a) := by
    rw [sum_congr rfl fun s m => by rw [Z.2 _ (.cons lt (.cons (K.1 ▸ mem_range.1 m :) .nil))]]
    simp only [onFirst_cons, onNone_nil, sum_mul (range 65)]; rw [sum_comm]
    simp only [size, eq_comm (a := _ + _), mul_assoc (ite ..), rankOf, sum_states, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  simp only [step, sum_above, size, Option.isNone_some, Bool.false_eq_true, if_false, List.head!_cons, Option.elim_some, ← mul_assoc, ← sum_mul]
  rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold rankOf; generalize (∑ rung ∈ range 65, _ : 𝔽) = S
  split_ifs <;> simp [sum_range_succ, *] <;> ring
theorem makes_looked (h : CodeShaped eq query.isNone) : Makes (looked.V t query eq) (Is · (tokens ++ A) fun θ η => overCodes query.isNone fun a d h l =>
    eqCode eq a d h l * (query.elim keyAt (·.onRank (index position η % stripLength)) (t.at θ η) a d * mantissaAt (t.at θ η) h l)) := by
  have p := (laid.proper f sub).1
  obtain ⟨on, u, v, rfl, shape, e⟩ : ∃ on u v, eq = on ++ [u, v] ∧ on.map (·.shape) = (ranks query.isNone).map ([·]) ∧
      ∀ a d h l, eqCode eq a d h l = on[0]! [a] * (if isTotal then on[1]! [d] else 1) * u [h] * v [l] := by
    have c := h.cases; unfold CodeShaped at h; rw [ranks_eq] at h ⊢; unfold eqCode
    split at c; · obtain ⟨a, d, u, v, rfl⟩ := c; exact ⟨[a, d], u, v, rfl, by simp_all⟩
    obtain ⟨a, u, v, rfl⟩ := c; exact ⟨[a], u, v, rfl, by simp_all⟩
  unfold looked.V; simp only [List.splitAt_eq, List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel, List.take_left, List.drop_left,
    bind_assoc, pure_bind]
  refine (makes_read p laid.2.1).bind fun _ a => (makes_rankAt f laid sub shape).bind fun _ b => (makes_read p laid.2.1).bind fun _ c =>
    (makes_stored p.2.1 (a.mul c).2).bind fun _ k => .pure ((b.mul k).congr (by simp [laid.1.mem_iff]) fun θ η _ => ?_)
  simp only [sub_mul, sum_sub_distrib, sum_states]
  simp only [← sub_mul, ← sum_sub_distrib, overCodes, e, mantissaAt]
  rw [sum_mul_sum, sum_mul]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_mul]; refine sum_congr rfl fun _ _ => ?_
  simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Readable.Chain
