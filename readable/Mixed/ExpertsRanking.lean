-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The constraints on picks and shares. -/
import Mixed.ExpertsPublic
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Readable.Model Readable.Bfloat Bfloat Readable.Mixed Function
open KL.Bf16.Mix (Experts)
open Nemotron (tok each)
variable [M : Mixed] {i : ℕ} {z : Spec.Dy} [Setting] [Booked] [S : Short] [Manifold] {name : String} {n : Normed.V}
local notation "Z" => M.frame
local notation "E" => several
attribute [local irreducible] Spec.Dy.val Tensor.summed.V
variable {x : Both} {hot seated first number before : Tensor.V}
abbrev poolBy : Var × Axes := (Experts.member E, pool)
abbrev seatBy : Var × Axes := (Experts.seat E, places)
abbrev turnDict' : Dict := [(Experts.lap, Mixed.turns.take 2), (Experts.turn, Mixed.turns.drop 2)]
theorem fields_are {D g} {w : Bf16.Words} {ys : List Tensor.V} {L} (h : List.Forall₂ (fun q a => ∀ f ∈ w.fields, f.2 = q →
    Titled x ⟨.long, w.layer, w.key ++ "/" ++ f.1⟩ g 0 a) L ys) (e : w.fields.map (·.2) = L) (p : Spells D w.ixs g) :
    List.Forall₂ (fun k a => Equals x D a ((w.field k).val x.W)) (w.fields.map (·.1)) ys := by
  subst e; rw [List.forall₂_map_left_iff] at h ⊢
  exact ((List.forall₂_and_left ..).2 ⟨fun _ => id, h⟩).imp fun f _ k => (k.2 f k.1 rfl).equals p
theorem forall₂_under {α β γ} {H : γ → Prop} {R : γ → α → β → Prop} {as bs} (h : ∀ x, H x → List.Forall₂ (R x) as bs) (n : as.length = bs.length) :
    List.Forall₂ (fun a b => ∀ x, H x → R x a b) as bs := List.forall₂_iff_get.2 ⟨n, fun _ u v x k => (h x k).get u v⟩
theorem place_is (a : Equals x [poolBy] number ((Spec.Dy.whole (datum "experts/number" [Experts.member E])).val x.W))
    (h : Equals x (poolBy :: pickDict) hot ((Experts.hot E batch i).val x.W)) : let seat := Tensor.summed.V (number * hot) pool
    Equals x pickDict seat ((Experts.place E batch i (Experts.pick E)).val x.W) ∧
    Equals x ((Experts.before E, [earlierPick]) :: pickDict) (Tensor.rename.V seat [pick] [earlierPick])
      ((Experts.place E batch i (Experts.before E)).val x.W) := by
  intro seat
  have s : Equals x pickDict seat ((Experts.place E batch i (Experts.pick E)).val x.W) := by
    unfold Experts.place; refine .along ?_; equals_at η e m; simp [Experts.hot]
  have off : ∀ a ∈ [pick], a ∉ [slot, card, span, Model.pos] := Names.disjoint _ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, not_or] at off
  refine ⟨s, (Equals.pull (D := (Experts.pick E, [earlierPick]) :: tokDict) (s.rename Names.bare Names.bare (by simp; rfl) ?_)
    (fun e => update e (Experts.pick E) (e (Experts.before E))) fun η e m => ⟨m.range, m.ok.update (m.ok (Experts.before E)), ?_⟩).congr fun η e m => ?_⟩
  · simp only [List.forall_mem_cons, map_newName (A := [_]) (by simpa using off.1), map_newName (A := [_]) (by simpa using off.2.1),
      map_newName (A := [_]) (by simpa using off.2.2.1), map_newName (A := [_]) (by simpa using off.2.2.2)]
    simp [newName]
  · have := m.same; simp only [List.forall_mem_cons] at this ⊢
    obtain ⟨a, -, b, c, d, f, -⟩ := this
    refine ⟨by simpa using a, ?_, ?_, ?_, ?_, nofun⟩ <;> rwa [update_of_ne fun c => by cases congrArg Var.name c]
  · simp [Experts.place, Experts.picks, Cell.plane, datum, tok, Batch.token, Batch.card, Batch.slot, Batch.span, Spec.pos, Experts.member, Experts.pick, Experts.before]
theorem live_is {w} {u : Spec.Dy} (a : Equals x [(Experts.pick E, [pick]), (Experts.turn, Mixed.turns.drop 2)] first ((Experts.first E).val x.W))
    (h : Equals x [(Experts.turn, Mixed.turns.drop 2)] w (u.val x.W)) :
    Equals x [(Experts.pick E, [pick])] (Tensor.summed.V (first * w) (Mixed.turns.drop 2)) ((Spec.Dy.sum Experts.turn (Experts.first E * u)).val x.W) := by
  refine .along ?_; equals_at η e m; valued
theorem ranking_are {live turned score share ones a b c edge total factor below above last lower spare higher y0 y1 y2 y3 : Tensor.V}
    (t : List.Forall₂ (fun k a => Equals x tokDict a (((Experts.rankWords batch i).field k).val x.W)) ((Experts.rankWords batch i).fields.map (·.1))
      [edge, total, factor, below, above, last, lower, spare, higher])
    (o : List.Forall₂ (fun k a => Equals x pickDict a (((Experts.pickWords E batch i).field k).val x.W)) ((Experts.pickWords E batch i).fields.map (·.1))
      [y0, y1, y2, y3])
    (h0 : Equals x (poolBy :: pickDict) hot ((Experts.hot E batch i).val x.W)) (h1 : Equals x [poolBy, seatBy] seated ((Experts.seated E).val x.W))
    (h2 : Equals x [(Experts.pick E, [pick])] live ((Experts.live E i).val x.W))
    (h3 : Equals x ((Experts.pick E, [pick]) :: turnDict') turned ((Experts.turned E).val x.W))
    (h4 : Equals x (seatBy :: tokDict) score ((Experts.scores E batch i).value.val x.W))
    (h5 : Equals x (turnDict' ++ tokDict) share ((Experts.shares batch i).value.val x.W))
    (h6 : Equals x [poolBy] number ((Spec.Dy.whole (datum "experts/number" [Experts.member E])).val x.W))
    (h7 : Equals x [(Experts.pick E, [pick]), (Experts.before E, [earlierPick])] before
      ((Spec.Dy.whole (datum "experts/before" [Experts.pick E, Experts.before E])).val x.W))
    (h8 : Equals x tokDict ones (((Experts.rankWords batch i).pick "rank/ones").val x.W))
    (ha : Equals x tokDict a ((Spec.Dy.sum (Experts.seat E) ((Experts.ranks E batch i).form rankEntry.zero * power (Experts.seat E))).val x.W))
    (hb : Equals x pickDict b ((Spec.Dy.sum (Experts.member E) (Experts.hot E batch i * power (Experts.member E))).val x.W))
    (hc : Equals x tokDict c ((Spec.Dy.sum (Experts.seat E) ((1 - (Experts.ranks E batch i).form (.plane 0) - (Experts.ranks E batch i).form rankEntry.zero) *
      power (Experts.seat E))).val x.W)) : let seat := Tensor.summed.V (number * hot) pool; let most := Readable.volume pool - 1
    List.Forall₂ (fun a (z : Spec.Dy) => Equals x pickDict a (z.val x.W)) [Tensor.summed.V hot pool - 1,
      seat - Tensor.summed.V (before * (Tensor.rename.V seat [pick] [earlierPick] + live)) [earlierPick] - y2, seat - most * (1 - live) - y3, ones - 1,
      lower + spare + 1 - last, a - lower - last * (1 + 2 * higher), Tensor.summed.V (b - two.V most * (1 - live)) [pick] - c - lower - last,
      y0 * two.V (-175) - Tensor.summed.V (hot * seated * score) (pool ++ places), total - Tensor.summed.V (live * y0) [pick] - two.V 109,
      factor * total + below - two.V 199, below + above + 1 - total, y1 * two.V (-133) - Tensor.summed.V (turned * share) Mixed.turns]
      (Experts.ranking E batch i).tail := by
  intro seat most
  obtain ⟨s0, s1⟩ := place_is h6 h0
  have big : ((most : ℕ) : ℤ) = M.sizes.pool - 1 := by have := pool_pos; simp only [most, volume_pool]; omega
  replace t : List.Forall₂ _ ["edge", "total", "factor", "under", "over", "last", "lower", "spare", "higher"] _ := t
  replace o : List.Forall₂ _ ["score", "share", "rise", "seat"] _ := o
  simp only [List.forall₂_cons] at t o; with_reducible casesm* _ ∧ _
  have u0 : Equals x pickDict (Tensor.summed.V hot pool) _ := h0.along
  have u1 : Equals x pickDict (Tensor.summed.V (before * (Tensor.rename.V seat [pick] [earlierPick] + live)) [earlierPick]) ((Spec.Dy.sum (Experts.before E)
      (datum "experts/before" [Experts.pick E, Experts.before E] * (Experts.place E batch i (Experts.before E) + Experts.live E i))).val x.W) := by
    refine .along ?_; equals_at η e m; valued
  have u2 : Equals x pickDict (most : Tensor.V) fun _ => (most : ℤ) := Is.natCast.equals
  have u3 : Equals x tokDict (Tensor.summed.V (b - two.V most * (1 - live)) [pick]) ((Spec.Dy.sum (Experts.pick E) (.sum (Experts.member E)
      (Experts.hot E batch i * power (Experts.member E)) - .two (M.sizes.pool - 1) * (1 - Experts.live E i))).val x.W) := by
    refine .along ?_; equals_at η e m; rw [big]; valued
  have u4 : Equals x pickDict (Tensor.summed.V (hot * seated * score) (pool ++ places)) ((Spec.Dy.sums [Experts.member E, Experts.seat E]
      (Experts.hot E batch i * Experts.seated E * (Experts.scores E batch i).value)).val x.W) := by
    refine .over [poolBy, seatBy] ?_; equals_at η e m; valued
  have u5 : Equals x tokDict (Tensor.summed.V (live * y0) [pick]) ((Spec.Dy.sum (Experts.pick E)
      (Experts.live E i * (Experts.pickWords E batch i).field "score")).val x.W) := by
    refine .along ?_; equals_at η e m; valued
  have u6 : Equals x pickDict (Tensor.summed.V (turned * share) Mixed.turns) ((Spec.Dy.sums [Experts.lap, Experts.turn]
      (Experts.turned E * (Experts.shares batch i).value)).val x.W) := by
    refine .over turnDict' ?_; equals_at η e m; valued
  simp only [Experts.ranking, List.tail_cons, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> equals_at η e m <;>
    simp only [Dy.val_sub, Dy.val_add, Dy.val_mul, Dy.val_one, Dy.val_two, Dy.val_whole, Dy.val_ofNat, Ex.val_num, Nat.cast_one, Nat.cast_ofNat, big] <;> rfl
end Readable.Direct.Dy
