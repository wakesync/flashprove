-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a run of moves does to the compiler's state. -/
import Direct.HonestPlanRig
noncomputable section
open scoped Classical
namespace Readable.Direct.Rig
open KL Function
local notation "F" => ZMod prime
variable {cfg : Config} {z y : KL.State} {m : Move} {a b : List Move}
structure Grown (a : List Move) (z y : KL.State) : Prop where
  (fixed : z.fixed ⊆ y.fixed) (shown : z.shown ⊆ y.shown) (now : y.now = z.now + rounds a)
  old : ∀ i ∈ z.ids, i ∈ y.shown → i ∈ z.shown
  only : y.shown ⊆ z.shown ++ a.flatMap showsOf
  oracles : ∀ f ∈ y.oracles, f ∈ z.oracles ∨ ∃ n r, .commit f n r ∈ a
  hot : ∀ M t n, .oneHot M t n ∈ y.sure → .oneHot M t n ∈ z.sure ∨ M ∈ drawn a
  new : ∀ i ∈ drawn a, i ∉ z.ids
theorem rounds_append : rounds (a ++ b) = rounds a + rounds b := List.countP_append
theorem drawn_append : drawn (a ++ b) = drawn a ++ drawn b := List.flatMap_append
theorem draws_append : drawsOf (a ++ b) = drawsOf a ++ drawsOf b := List.filterMap_append
theorem draws_length : (drawsOf a).length = rounds a := by
  induction a with
  | nil => rfl
  | cons m a ih => cases m <;> simp_all [drawsOf, rounds]
theorem drawn_shows : drawn a ⊆ a.flatMap showsOf := fun i h => by
  obtain ⟨m, x, y⟩ := List.mem_flatMap.1 h
  exact List.mem_flatMap.2 ⟨m, x, by cases m <;> first | exact y | cases y⟩
theorem draws_at {w c d t} : (drawsOf (a ++ .draw w c d t :: b))[rounds a]? = some (c, d) := by
  rw [draws_append, List.getElem?_append_right draws_length.le, draws_length, Nat.sub_self]; rfl
theorem draws_split {r d} (h : (drawsOf a)[r]? = some d) : ∃ x w t y, a = x ++ .draw w d.1 d.2 t :: y ∧ rounds x = r := by
  induction a generalizing r with
  | nil => cases h
  | cons m a ih =>
    cases m
    case draw w c e t =>
      cases r with
      | zero => cases h; exact ⟨[], w, t, a, rfl, rfl⟩
      | succ r => obtain ⟨x, u, v, y, rfl, rfl⟩ := ih (r := r) h; exact ⟨_ :: x, u, v, y, rfl, by simp [rounds]⟩
    all_goals obtain ⟨x, u, v, y, rfl, rfl⟩ := ih (r := r) h; exact ⟨_ :: x, u, v, y, rfl, by simp [rounds]⟩
theorem Grown.one (s : Steps cfg z m y) : Grown [m] z y := by
  refine ⟨s.fixed_sub, s.shown, by cases s <;> rfl, s.shown_old, fun i h => ?_, fun f h => ?_, fun M t n h => ?_, fun i h => s.news.2.2 i (drawn_news m h)⟩
  · cases s <;> try exact List.mem_append_left _ h
    case ghost f q e _ _ =>
      dsimp only at h; split at h; swap; · exact List.mem_append_left _ h
      obtain ⟨u, k⟩ := Option.isSome_iff_exists.1 ‹_›
      obtain rfl := (Fact.told_is k).1; cases e
      simpa [showsOf, or_comm] using h
    case define => dsimp only at h; split at h; exacts [by simpa [showsOf, or_comm] using h, List.mem_append_left _ h]
    all_goals simpa [showsOf, or_comm] using h
  · cases s <;> try exact .inl h
    exact (List.mem_cons.1 h).symm.imp_right fun e => by subst e; exact ⟨_, _, .head _⟩
  · cases s <;> try exact .inl h
    case ghost e _ _ => exact .inl ((List.mem_cons.1 h).resolve_left fun k => by subst k; cases e)
    refine (List.mem_append.1 h).symm.imp_right fun k => ?_
    refine forall_drawFacts (P := fun f => f = .oneHot M t n → M ∈ drawn [_]) (fun q x f u e => ?_) (fun _ _ _ _ _ => nofun) _ k rfl
    have : M = q.1 := by subst e; revert u; cases q.2.2 <;> simp +contextual [Made.facts]
    exact List.mem_flatMap.2 ⟨_, .head _, this ▸ List.mem_map_of_mem x⟩
theorem Grown.trans {x} (h : Grown a z x) (k : Grown b x y) : Grown (a ++ b) z y where
  fixed _ u := k.fixed (h.fixed u)
  shown _ u := k.shown (h.shown u)
  now := by rw [k.now, h.now, rounds_append, add_assoc]
  old i u v := h.old i u (k.old i (List.map_subset _ h.fixed u) v)
  only i u := by
    rw [List.flatMap_append, ← List.append_assoc]
    exact List.mem_append.2 ((List.mem_append.1 (k.only u)).imp_left (h.only ·))
  oracles f u := (k.oracles f u).elim (fun v => (h.oracles f v).imp_right (.imp fun _ => .imp fun _ => List.mem_append_left _))
    fun v => .inr (v.imp fun _ => .imp fun _ => List.mem_append_right _)
  hot M t n u := drawn_append ▸ (k.hot M t n u).elim (fun v => (h.hot M t n v).imp_right (List.mem_append_left _)) fun v => .inr (List.mem_append_right _ v)
  new i u v := (List.mem_append.1 (drawn_append ▸ u)).elim (h.new i · v) (k.new i · (List.map_subset _ h.fixed v))
theorem grown (r : run cfg a z = some y) : Grown a z y ∧ (Tidy cfg z → Tidy cfg y) := by
  induction a generalizing z with
  | nil => cases r; exact ⟨⟨fun _ => id, fun _ => id, rfl, fun _ _ => id, fun _ => List.mem_append_left _, fun _ => .inl, fun _ _ _ => .inl, nofun⟩, id⟩
  | cons m a ih =>
    obtain ⟨x, s, r⟩ := Option.bind_eq_some_iff.1 r
    exact ⟨(Grown.one (step_cases s)).trans (ih r).1, fun t => (ih r).2 (t.steps (step_cases s))⟩
variable {R : Rig} (ok : R.Ok)
include ok
/-- Behind the moves comes nothing that shows or draws. -/
theorem Ok.tail : ∃ t, R.start.left = R.P.moves ++ t ∧ t.flatMap showsOf = [] ∧ rounds t = 0 ∧ drawn t = [] := let ⟨_, _, e⟩ := ok.left; ⟨_, e, rfl, rfl, rfl⟩
theorem Ok.whole : Grown R.start.left R.start.z R.fin ∧ Tidy R.cfg R.fin := (grown ok.ran).imp_right (· ok.tidy)
/-- The states round a move. -/
theorem Ok.at (e : R.P.moves = a ++ m :: b) : ∃ z y t, R.start.left = a ++ m :: t ∧ Grown a R.start.z z ∧ Tidy R.cfg z ∧ Steps R.cfg z m y ∧ Grown t y R.fin := by
  obtain ⟨t, l, -⟩ := ok.tail
  have r := ok.ran
  rw [e, List.append_assoc, List.cons_append] at l
  rw [l, run, List.foldlM_append] at r
  obtain ⟨z, u, r⟩ := Option.bind_eq_some_iff.1 r
  obtain ⟨y, s, r⟩ := Option.bind_eq_some_iff.1 r
  exact ⟨z, y, _, l, (grown u).1, (grown u).2 ok.tidy, step_cases s, (grown r).1⟩
end Readable.Direct.Rig
