-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Outputs of requests that share slots. -/
import Direct.OutputWhole
import Direct.SharingTold
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Function
open Finset hiding card
section
variable [Setting] [M : Outline] {τ : ℕ → ℕ → ℕ → ℕ} {Y : Sharing.V} {x : Output.V} {θ : Tabs F} {o : Arrays} {a : F} {f : Place → F}
local notation "Q" => Sharing.seating.V Y
namespace Spanned
variable (x τ θ o) (ξ : Place)
def begins (i : ℕ) : F := o x.holder [M.cards * M.spans * (x.first + ξ x.slots) + (M.spans * ξ card + i)]
def readsSpan : F := begins x o ξ (if x.groups = [] then ξ span else τ (ξ card) (x.first + ξ x.slots) (ξ span))
/-- Output.Shared and Rowed, with τ for the first spans. -/
def SaidOver : Prop := ∀ p ∈ x.parts, ∀ η, InRange η → sumOn [card, x.slots] (fun ξ =>
  (if p.2.1 = 0 then sumOn (x.groups.headD [span]) else id) (fun ζ => readsSpan τ x o ζ * p.2.2.val θ ζ) ξ -
    (∑ i ∈ range M.spans, begins x o ξ i) * o p.1 ((x.groups.take p.2.1).map (index · ξ))) η = 0
def InRows : Prop := x.Good [card] ∧ span ≠ x.slots ∧ ∀ A ∈ x.groups.head?, A = position
end Spanned
open Spanned
variable (τ Y) in
structure Spanned : Prop where
  (some : 0 < M.spans) (cut : position = [span, Model.pos]) (le : ∀ a s j, τ a s j ≤ j)
  listed : ∀ a < M.cards, ∀ s < M.slots, ∀ j < M.spans, ∀ i < M.spans, Y.listed [flat.V spans [a, s, j], i] = if i = τ a s j then 1 else 0
theorem short_shared (h : Spanned τ Y) (G : Sendable Q x) (le : x.first + x.slots.size ≤ M.slots) (r : ReadsOnly f (· ∈ [card, x.slots, span])) :
    short Q x o a f = sumOn [card, x.slots] (fun ξ => (∑ i ∈ range M.spans, begins x o ξ i) * a - sumOn [span] (fun ζ => readsSpan τ x o ζ * f ζ) ξ) 0 := by
  obtain ⟨⟨n1, n2⟩, n3⟩ : (card ≠ x.slots ∧ card ≠ span) ∧ x.slots ≠ span := by simpa [Output.told.V, Sharing.seating.V] using G.told.1
  rw [sumOn_perm (.swap ..)]
  refine sum_congr rfl fun s m => (overAll_sizes (η := update 0 x.slots s) G.names.1 _).trans (sum_congr rfl fun c k => ?_)
  have m := mem_range.1 m; have k : c < M.cards := mem_range.1 k
  generalize e : update (update (0 : Place) x.slots s) card c = ξ
  have ec : ξ card = c := e ▸ update_self ..; have es : ξ x.slots = s := e ▸ (update_of_ne n1.symm ..).trans (update_self ..)
  have one : Readable.volume (Q).apart = M.spans := mul_one _
  have at' i (lt : i ∈ range M.spans) : f (indicesAt [[card], [x.slots, span]] [c, M.spans * s + i]) = f (update ξ span i) := by
    obtain ⟨u, v⟩ := placeAt_told G k m (i := i) (one ▸ mem_range.1 lt)
    have := index_inj (A := [x.slots, span]) (ξ := update ξ span i) placeAt_range (e ▸ ((InRange.zero.update m).update k).update (mem_range.1 lt))
      (by simpa using ⟨Nat.zero_lt_of_lt m, h.some⟩) (v.trans (by simp [index, n3, es, one]; exact .inl rfl))
    exact one ▸ r _ _ (List.forall_mem_cons.2 ⟨u.trans (by simp [n2, ec]), this⟩)
  have got t s c i told : (Q).received t s [c, i] told =
    if t then ∑ j ∈ range M.spans, Y.listed [flat.V spans [c, s, j], i] * told c j else told c i := rfl
  have fl c i : flat.V [card, span] [c, i] = M.spans * c + i := by simp [flat.V, digits.V, sizes]; exact .inl rfl
  simp only [one, show (Q).names = [card, span] from rfl, show Readable.volume [card, span] = M.cards * M.spans from congrArg _ (mul_one _),
    sumOn, List.map, got, fl, readsSpan, begins, update_self, update_of_ne n2, update_of_ne n3, ec, es, mul_sub, sum_sub_distrib,
    sum_mul, decide_eq_true_eq, ite_not, show span.size = M.spans from rfl]
  congr 1; split
  · exact sum_congr rfl fun i lt => congrArg _ (at' i lt)
  · simp only [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun j lt => ?_
    rw [sum_congr rfl fun i y => by rw [h.listed c k _ (by omega) j (mem_range.1 lt) i (mem_range.1 y)]]
    simp [(h.le ..).trans_lt (mem_range.1 lt)]; exact .inl (at' j lt)
theorem told_shared (h : Spanned τ Y) (G : Sendable Q x) (g : InRows x)
    (within : ∀ p ∈ x.parts, p.2.2.axes ⊆ [card, x.slots, span] ++ (x.groups.take (max p.2.1 1)).flatten) : x.Told Q θ o ↔ SaidOver τ x θ o := by
  obtain ⟨g, ne, rows⟩ := g; rw [h.cut] at rows
  have reads (p) (m : p ∈ x.parts) : ReadsOnly (p.2.2.val θ) (· ∈ [card, x.slots, span] ++ (x.groups.take (max p.2.1 1)).flatten) :=
    fun _ _ h => val_congr fun v k => h v (within p m k)
  have heard : ReadsOnly (readsSpan τ x o) (· ∈ [card, x.slots, span]) := fun _ _ h => by
    simp only [List.forall_mem_cons] at h; simp only [readsSpan, begins, h]
  have holds : ReadsOnly (fun ξ => ∑ i ∈ range M.spans, begins x o ξ i) (· ∈ [card, x.slots]) := fun _ _ h => by
    simp only [List.forall_mem_cons] at h; simp only [begins, h]
  have d := g.axes.1; have two := g.groups; have d' := G.axes.1
  obtain ⟨B, cut, whole, out, out'⟩ : ∃ B, (x.groups.headD []).diff [card, x.slots, span] = B ∧ x.groups.headD [span] = span :: B ∧
      (∀ v ∈ [card, x.slots, span], v ∉ B) ∧ ∀ v ∈ [card, x.slots, span], v ∉ x.groups[1]! := by
    generalize x.groups = l at *; obtain _ | ⟨A, l⟩ := l; · simp [default]
    obtain rfl := rows A rfl
    refine ⟨[Model.pos], ?_, rfl, ?_, ?_⟩ <;> cases l <;> simp [default] at d ⊢ <;> grind
  have value k w : ReadsOnly (x.value Q k w θ) (· ∈ [card, x.slots, span]) := by
    refine (ReadsOnly.sumOn (p := (· ∈ [card, x.slots, span] ++ x.groups.headD [])) (fun η ξ h => congrArg List.sum (List.map_congr_left fun p m =>
      congrArg _ ?_)) _).mono fun v ⟨a, b⟩ => (List.mem_append.1 a).elim id fun a => by_contra fun c => b (List.mem_diff_of_mem a c)
    have m := List.fst_mem_of_mem_zipIdx m; have r := reads _ m; have le := (g.parts _ m).2
    generalize p.1.2.1 = n, x.groups = l at *
    obtain _ | _ | n := n
    · exact r _ _ fun v k => h v (by cases l <;> simpa using k)
    · obtain _ | ⟨A, l⟩ := l; · cases le
      exact congrArg₂ (· * ·) (reads_onAxes _ _ fun v k => h v (List.mem_append_right _ k)) (r _ _ fun v k => h v (by simpa using k))
    · obtain _ | ⟨A, _ | ⟨B, _ | _⟩⟩ := l <;> try (simp at le two; done)
      refine congrArg₂ (· * ·) (reads_onAxes _ _ fun v k => h v (List.mem_append_right _ k))
        (((reads_onAxes.mono fun v k => ?_).mul r).sumOn _ _ _ fun v k => h v ?_)
      · simp at k; simp [k]
      · simp at k ⊢; tauto
  let miss (p : String × ℕ × Tensor.V) ξ := (if p.2.1 = 0 then sumOn (x.groups.headD [span]) else id) (fun ζ => readsSpan τ x o ζ * p.2.2.val θ ζ) ξ -
    (∑ i ∈ range M.spans, begins x o ξ i) * o p.1 ((x.groups.take p.2.1).map (index · ξ))
  let missed w (p : String × ℕ × Tensor.V) := let A := (x.groups.take p.2.1).flatten
    sumOn [card, x.slots] (fun ξ => 1 * sumOn A (fun ζ => onAxes w A ζ * miss p ζ) ξ) 0
  have nd n : ([card, x.slots] ++ (x.groups.take n).flatten).Nodup :=
    ((List.Perm.swap ..).nodup_iff.1 d).sublist ((List.take_sublist ..).flatten.append_left [card, x.slots])
  have gap k w : short Q x o (x.mine o k w) (x.value Q k w θ) = -1 * (x.parts.zipIdx.map fun p => k p.2 * missed w p.1).sum := by
    simp only [short_shared h G g.slots (value k w), missed, ← sumOn_smul (l := [card, x.slots])]
    rw [← sumOn_listSum, ← sumOn_smul]; refine sumOn_congr' fun ξ _ _ => ?_
    have part n f ζ : readsSpan τ x o ζ * weighedPart w x.groups[0]! x.groups[1]! f n ζ =
        weighedPart w x.groups[0]! x.groups[1]! (fun ζ => readsSpan τ x o ζ * f ζ) n ζ := by
      obtain _ | _ | n := n; exacts [rfl, mul_left_comm .., by
        simp only [weighedPart, mul_left_comm _ (readsSpan τ x o _), sumOn_mul (heard.mono out')]]
    rw [Output.V.value, show Output.told.V Q x = [card, x.slots, span] from rfl, cut]
    simp only [← sumOn_mul (heard.mono out), ← List.sum_map_mul_left, mul_left_comm _ (k _), part, Output.V.mine]
    rw [← sumOn_append, List.singleton_append, ← whole, sumOn_listSum, sub_eq_iff_eq_add, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun p m => ?_)
    rw [sumOn_smul, weighedPart_eq d' (g.parts _ (List.fst_mem_of_mem_zipIdx m)).2 two, weighedOwn_eq (take_nodup d') ξ,
      ← sumOn_mul (holds.mono fun v a b => (List.nodup_append.1 (nd p.1.2.1)).2.2 v a v b rfl)]
    simp only [miss, mul_sub, sumOn_sub, mul_left_comm (onAxes ..), ite_apply, id]; ring
  have each (p) (m : p ∈ x.parts) := weighed_zero (c := fun _ => 1) (f := miss p) (nd p.2.1)
    (fun v k => G.axes.2.2 v ((List.take_sublist ..).flatten.subset k)) (fun _ _ _ => rfl) fun η ξ h => by
      refine congrArg₂ (· - ·) ?_ (congrArg₂ _ (holds _ _ fun v k => h v (List.mem_append_left _ k)) (congrArg (o p.1)
        (List.map_congr_left fun A k => index_congr fun v c => h v (List.mem_append_right _ (List.mem_flatten.2 ⟨A, k, c⟩)))))
      have r := (heard.mono fun v => List.mem_append_left _).mul (reads p m); have le := (g.parts p m).2
      clear_value miss; generalize readsSpan τ x o = z, p.2.1 = n, x.groups = l at *
      obtain _ | n := n
      · refine r.sumOn _ _ _ fun v k => h v ?_
        cases l <;> simp at k whole ⊢ <;> grind
      · refine r _ _ fun v k => h v ?_
        obtain _ | ⟨A, l⟩ := l; · cases le
        obtain rfl : A = _ := whole; simp at k ⊢; tauto
  simp only [Output.V.Told, gap, neg_one_mul, neg_eq_zero]
  exact ⟨fun h p m => by simpa only [one_mul] using (each p m).1 fun w => each_zero (f := missed w) (h · w) p m,
    fun h k w => List.sum_eq_zero (List.forall_mem_map.2 fun p m => have m := List.fst_mem_of_mem_zipIdx m
      mul_eq_zero_of_right _ ((each _ m).2 (by simpa only [one_mul] using h _ m) w))⟩
theorem Spanned.hears (h : Spanned τ Y) : Hears Q InRows (SaidOver τ) := fun x own g fits => by
  obtain ⟨p, -, -, -, parts⟩ := of_decide_eq_true fits; obtain ⟨p, p'⟩ := of_decide_eq_true p
  have a := g.1.axes; have s : x.groups.flatten.Sublist (x.slots :: [card] ++ x.groups.flatten) := by simp
  have big v m := (of_decide_eq_true (List.all_eq_true.1 p' v m)).1
  have G : Sendable Q x := ⟨g.1.parts, g.1.groups, ⟨a.1.sublist s, fun v m => a.2.1 v (s.subset m), fun v m => a.2.2 v (s.subset m)⟩,
    ⟨p, List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, List.forall_mem_cons.2 ⟨a.2.1 _ (.head _), Names.bare (A := [span])⟩⟩, big⟩,
    ⟨Names.nodup [card, span], Names.bare (A := [card, span]), fun v m => big v (((List.Sublist.refl _).cons _).cons_cons _ |>.subset m)⟩,
    by rw [requests.V, mul_comm]; exact (Nat.mul_le_mul_right _ g.1.slots).trans_eq (Nat.div_one _).symm, fun t s names b => by
      obtain _ | @⟨c, _, _, _, b, _ | @⟨i, _, _, _, b', ⟨⟩⟩⟩ := b
      refine ⟨fun u v => if u = c then if t then Y.listed [flat.V spans [c, s, v], i] else if v = i then 1 else 0 else 0, fun _ => ?_⟩
      cases t <;> simp [Sharing.seating.V, show c < Outline.cards from b, show i < span.size from b']; rfl⟩
  exact ⟨G, fun _ _ => told_shared h G g fun q m v k => by
    simpa [Output.told.V, Sharing.seating.V, or_assoc] using List.all_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 parts q m)).1 v k⟩
end
theorem LaidOut.hears [Setting] [Outline] [S : Slotted] [Packing] {L Y} (h : LaidOut L Y) : Hears (Sharing.seating.V Y) (·.Rowed) (·.Shared L) :=
  Spanned.hears ⟨S.spans, position_eq, fun _ _ _ => Batch.first_le, h.listed⟩
end Readable.Direct
