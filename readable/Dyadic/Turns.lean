-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums on heads, turns, and what heads hear of the keys. -/
import Dyadic.Tiles
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Model Bfloat Readable.Model Readable.Bfloat Function
open Finset (range sum_congr mem_range)
open Bf16 (weights channel times long Frame turnedSum atKeys picks)
open Nemotron (tok each Axis.keyspan Axis.key)
theorem names_stay {A B C : Axes} (h : ∀ a ∈ C, a ∉ A) : C.map (newName A B) = C := by
  refine (List.map_congr_left fun a m => ?_).trans (List.map_id _)
  rw [newName, List.lookup_eq_none_iff.2 fun q u => by simpa using fun k : a = q.1 => h a m (k ▸ (List.of_mem_zip u).1)]; rfl
variable [Setting] [M : Bfloat] [S : Short] {x : Both} {D : Dict} {a b w : Tensor.V} {A : Axes} {i : ℕ} {key : String} {u v : Var}
  {f : Env → ℚ} {Y : Starts} {Q : Seating.V} {C : Tiles.V}
/-- One axis gets another name. -/
theorem Equals.renamed {p q : Axis} {s t} [Name p s] [Name q t] (h : Equals x ((v, [p]) :: D) a f) (far : p ∉ D.axes) (e :
    p.size = q.size) :
    Equals x ((v, [q]) :: D) (Tensor.rename.V a [p] [q]) f :=
  h.rename Names.bare Names.bare (by simpa) (List.forall_mem_cons.2 ⟨by simp [newName], fun y m => by
    rw [names_stay fun c k z => far (List.mem_flatMap.2 ⟨y, m, (List.mem_singleton.1 z : c = p) ▸ k⟩)]; exact .tail _ m⟩)
theorem spells_channel {ixs g} (h : (v, A) ∈ D) (p : (Bf16.pair, pairs) ∈ D) (s : (u, [side]) ∈ D) (r : Spells D ixs g) :
    Spells D (channel v u ++ ixs) ([A, coordinates] ++ g) := .one h (.two p s r)
theorem Equals.times {z : Spec.Dy} (h : Equals x streamDict a (z.val x.W)) (t : Titled x ⟨.long, i, key⟩ [A, coordinates,
    channels] 133 w)
    (V : Dict.Valid ((M.frame.d, channels) :: channelDict v A)) :
    Equals x (channelDict v A) (Tensor.summed.V (a * w) channels) ((times M.frame i z key (channel v)).val x.W) :=
  (((h.mono (by amid)).mul (t.equals (spells_channel (v := v) (u := Bf16.side) (by simp) (by simp) (by simp) (.one (.head _)
    .nil)))).sum _ V).congr
    fun _ _ _ => by rw [Bf16.times, Spec.Dy.val_sum]; simp only [Spec.Dy.val_mul]; rfl
def Unlisted (A : Axes) : Prop := ∀ v ∈ A, stem v.name ≠ stem "listed_span"
theorem Unlisted.of (A) {l} [n : Names A l] (h : stem "listed_span" ∉ l.map stem := by decide +kernel) : Unlisted A :=
  fun _ m e => h (n.sub.subset (e ▸ List.mem_map_of_mem m))
theorem Equals.byPosition (P : Placing Y Q) (h : Equals x ((batch.span, [span]) :: D) a f) (V : Dict.Valid ((batch.span,
    [span]) :: D))
    (n : Unlisted a.axes) (s : [(batch.card, [card]), (batch.slot, [slot])] ⊆ D) : Equals x ((batch.span, [span]) ::
      D) (Q.byPosition a)
      fun e => f (update e batch.span (e batch.span - batch.first Y (e batch.card) (e batch.slot) (e batch.span))) :=
  .of (P.byPosition h.has n) fun η e m => by
    have := h.2 _ _ ((m.mono (List.subset_cons_self ..)).cons V (ξ := seat Y η)
      (m.range.update ((Nat.sub_le ..).trans_lt (m.range span S.spans))) fun c k => update_of_ne (by simpa using k) ..)
    refine this.trans ?_
    rw [index_one, seat, update_self, firstSpan, m.one batch.span span, m.one batch.card card (.tail _ (s (by simp))),
      m.one batch.slot slot (.tail _ (s (by simp)))]
/-- A turn at the span j. -/
def spin (W : Spec.World) (i : ℕ) (key : String) (j : ℕ) (e : Env) : ℚ := (∑ s ∈ range 2, ∑ t ∈ range 2,
  W ⟨.long, i, key⟩ [32 * j + e Spec.pos, e Bf16.pair, s, t] * W ⟨.data, 0, "rotation"⟩ [s, e Bf16.side, e Bf16.other] :
    ℤ) / 2 ^ 133
abbrev spinDict : Dict := [(Spec.pos, [Model.pos]), (Bf16.pair, pairs), (Bf16.side, [side]), (Bf16.other, [other])]
variable [T : Spanned]
attribute [local instance] reached
theorem Titled.spin {n k} (t : Titled x ⟨.long, i, key⟩ [[axis "span" n, Model.pos], pairs, [trig], [Bfloat.half]] 133 w) (c :
    C.Is x)
    (p : 0 < n) (h : k = 2 ∨ k = 36) : Equals x ((⟨n - 1, k⟩, [axis "span" n]) :: spinDict)
      (Tensor.summed.V (w * C.rotation) [trig, Bfloat.half]) fun e => spin x.W i key (e ⟨n - 1, k⟩) e := by
  have : Stands ⟨n - 1, k⟩ [axis "span" n] k := ⟨rfl, (mul_one _).trans (Nat.sub_add_cancel p).symm⟩
  refine .congr (.sums [(Bf16.trig, [trig]), (Bf16.half, [Bfloat.half])] (z := .leaf _ _ 133 * .whole _)
    (.congr (.mul (t.equals (.two (A := [_]) (B := [_]) (v := ⟨n - 1, k⟩) (w := Spec.pos) (by simp) (by simp) (.one (v :=
      Bf16.pair) (by simp)
      (.one (.head _) (.one (.tail _ (.head _)) .nil))))) (c.rotation.2.equals.mono (by amid))) fun _ _ _ => by
      rw [Spec.Dy.val_mul, Spec.Dy.val_whole]) (by rcases h with rfl | rfl <;> exact Dict.valid _) (.refl _)) fun _ e _ => ?_
  rcases h with rfl | rfl <;> simp [Dy.spin, Spec.Dy.val_leaf, datum, Finset.sum_div, div_mul_eq_mul_div, Spec.pos]
theorem Equals.toSpans {n} {y : Atom.V} (h : Equals x ((⟨n - 1, 36⟩, [axis "span" n]) :: spinDict) a fun e =>
    spin x.W i key (e ⟨n - 1, 36⟩) e)
    (le : M.spans ≤ n) (s : Shows y ([span] ++ [axis "any" n]) fun η =>
      if index [axis "any" n] η = (List.range span.size).getD (index [span] η) 0 then 1 else 0) :
    Equals x ((batch.span, [span]) :: spinDict) (Tensor.summed.V (Tensor.rename.V a [axis "span" n] [axis "any" n] * y) [axis
      "any" n])
      fun e => spin x.W i key (e batch.span) e := by
  have p := S.spans
  have : Stands ⟨n - 1, 36⟩ [axis "any" n] 36 := ⟨rfl, (mul_one _).trans (Nat.sub_add_cancel (p.trans_le le)).symm⟩
  have := (Listed.names (D := spinDict))
  refine .congr (.sum ⟨n - 1, 36⟩ (.mul (.mono (h.renamed (Names.disjoint [_] _ (by decide +kernel) _ (.head _)) rfl) (by amid))
    (.shows s
    (g := fun e => if e ⟨n - 1, 36⟩ = e batch.span then 1 else 0) fun η e m => ?_)) (Dict.valid _)) fun η e m => ?_
  · have : e batch.span < span.size := m.one batch.span span ▸ m.range span p
    simp [m.one ⟨n - 1, 36⟩ (axis "any" n), m.one batch.span span, this, apply_ite]
  · have : e batch.span ≤ M.spans - 1 := m.ok _
    simp [spin, Batch.span, Spec.pos] at this ⊢; omega
theorem Equals.turned {plain} (P : Placing Y Q) (d : Public Y x.W) (n : Unlisted a.axes)
    (h : Equals x ((batch.span, [span]) :: spinDict) a fun e => spin x.W i key (e batch.span) e)
    (t : Titled x ⟨.long, i, plain⟩ (tokGroups ++ [A, coordinates]) 547 b) (V : Dict.Valid ((Bf16.other, [other]) ::
      channelDict v A)) :
    Equals x (channelDict v A) (Tensor.summed.V (Q.byPosition a * 1 * Tensor.rename.V b [side] [other]) [other])
      ((turnedSum batch i key plain v).val x.W) := by
  have far : side ∉ Dict.axes ((v, A) :: (Bf16.pair, pairs) :: tokDict) := (List.nodup_cons.1 ((List.Perm.flatMap_right _
    (List.perm_middle (l₁ := [_, _]))).nodup_iff.1 V.tail.nodup)).1
  have r := (t.equals (spells_tok (by amid) (spells_channel (v := v) (by simp) (by simp) (.head _) .nil))).renamed (v :=
    Bf16.other) (q := other) far rfl
  have s := (h.mono (E := _ :: (batch.card, [card]) :: (batch.slot, [slot]) :: spinDict) (by amid)).byPosition P (Dict.valid _)
    n (by amid)
  refine ((((s.mono (by amid)).mul .ofNat).mul (r.mono (by amid))).sum _ V).congr fun η e m => ?_
  rw [turnedSum, Spec.Dy.val_sum]; refine sum_congr rfl fun j k => ?_
  have o := m.ok.update (Nat.lt_succ_iff.1 (mem_range.1 k)); generalize update e _ j = e at o
  rw [Spec.Dy.val_mul, Nat.cast_one, mul_one]; congr 1
  rw [Spec.Dy.val, d.byPosition o (g := fun j => ∑ s ∈ range 2, ∑ t ∈ range 2,
    x.W ⟨.long, i, key⟩ [32 * j + e Spec.pos, e Bf16.pair, s, t] * x.W ⟨.data, 0, "rotation"⟩ [s, e Bf16.side, e Bf16.other])]
  · simp [spin, Batch.span, Spec.pos]
  · rintro _ (rfl | rfl) j <;> simp [Batch.span, Batch.own, Spec.pos, datum]
abbrev heardDict (p q : Axis) : Dict := [(Axis.keyspan batch, [p]), (Axis.key, [q]), (M.frame.head, Bfloat.heads), (Bf16.pair,
    pairs),
  (Bf16.side, [side]), (batch.card, [card]), (batch.slot, [slot])]
theorem Titled.heard {s : Bf16.Site} (t : Titled x ⟨.long, i, "sources/bit"⟩ [Bfloat.heads, [source]] 0 w)
    (h : Titled x (s.name "value") (tokGroups ++ [[source], coordinates]) s.entry.cell.valuePoint a) :
      Equals x (heardDict keySpan Model.key)
      (Tensor.rename.V (Tensor.summed.V (w * a) [source]) position [keySpan, Model.key]) ((atKeys M.frame batch i s).val x.W) :=
        by
  have : Stands (Axis.keyspan batch) [span] 4 := ⟨rfl, Stands.size (v := batch.span)⟩
  have : Stands Axis.key [Model.pos] 5 := ⟨rfl, rfl⟩
  have k {C : Axes} (s : C ⊆ card :: slot :: side :: (Bfloat.heads ++ pairs)) : C.map (newName position [keySpan, Model.key]) =
    C :=
    names_stay fun a m => Names.disjoint _ position (by decide +kernel) a (s m)
  have ne : Model.pos ≠ span := fun k => Names.disjoint [Model.pos] [span] (by decide +kernel) _ (.head _) (by simp [k])
  refine .congr (.rename (.sum (D := heardDict span Model.pos) M.frame.source (.mul (t.equals (.one (v := M.frame.head) (by simp)
    (.one (.head _) .nil))) (h.equals (.one (v := batch.card) (by simp) (.one (v := batch.slot) (by simp) (.two (A :=
      [span]) (B := [Model.pos])
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (spells_channel (u := Bf16.side) (.head _) (by simp) (by simp) .nil))))))
      (Dict.valid _))
    Names.bare Names.bare (by simp [position_eq]; exact ⟨rfl, rfl⟩) ?_) fun _ _ _ => ?_
  · simp only [List.forall_mem_cons]
    rw [k (C := [card]) (by simp), k (C := [slot]) (by simp), k (C := Bfloat.heads) (by amid), k (C := [side]) (by simp),
      k (C := pairs) (by amid)]
    simp [newName, position_eq, List.lookup_cons, beq_false_of_ne ne]
  · rw [atKeys, Spec.Dy.val_sum]; simp only [Spec.Dy.val_mul]; rfl
end Readable.Direct.Dy
