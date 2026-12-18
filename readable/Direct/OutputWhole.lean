-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Outputs of requests that share no slot. -/
import Direct.Output
import Direct.OutputTrue
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Model Function
open Finset hiding card
variable [Setting] [M : Outline] {Q : Seating.V} {x : Output.V} {θ : Tabs F} {o : Arrays} {a : F} {f : Place → F}
/-- Requests have their slots to themselves, on one card or on all. -/
structure Seating.Whole (Q : Seating.V) : Prop where
  (apart : Q.apart = []) (parts : Q.parts = 1) (names : Q.names = [card] ∨ Q.names = [])
  received : ∀ t s names told, Q.received t s names told = if Q.names = [] then ∑ c ∈ range M.cards, told c 0 else told names[0]! 0
theorem whole_alone : Seating.Whole alone.V := ⟨rfl, rfl, .inl rfl, fun _ _ _ _ => rfl⟩
def _root_.Readable.Model.Output.V.hold (x : Output.V) (names : Axes) (own : Arrays) (ξ : Place) : F :=
  own x.holder [Readable.volume names * (x.first + ξ x.slots) + index names ξ]
theorem short_whole (G : Sendable Q x) (W : Seating.Whole Q) (r : ReadsOnly f (· ∈ [card, x.slots])) : short Q x o a f =
    sumOn (Q.names ++ [x.slots]) (fun ξ => x.hold Q.names o ξ * (a - sumOn ([card].diff Q.names) f ξ)) 0 := by
  have t := G.told; rw [Output.told.V, W.apart] at t
  have ne : card ≠ x.slots := by simpa using t.1
  have at' {c s ξ} (hc : c < M.cards) (hs : s < x.slots.size) (p : ξ card = c) (q : ξ x.slots = s) :
      f (indicesAt [[card], x.slots :: Q.apart] [c, Readable.volume Q.apart * s + 0]) = f ξ := by
    have := placeAt_told G (i := 0) hc hs (by simp [W.apart]); rw [W.apart] at this ⊢
    exact r _ _ (by simpa [p, q] using this)
  rw [sumOn_perm List.perm_append_comm]
  refine sum_congr rfl fun s m => (overAll_sizes G.names.1 _).trans (sumOn_congr (InRange.zero.update (mem_range.1 m)) fun ξ k e => ?_)
  have q : ξ x.slots = s := (e _ (by obtain n | n := W.names <;> simp [n, ne.symm])).trans (update_self ..)
  rw [Output.V.hold, q, flat_map', W.received]; congr 2
  obtain n | n := W.names <;> simp only [n]
  · exact (at' (k card (t.2.2 _ (by simp))) (mem_range.1 m) rfl q).trans (by simp [sumOn])
  · exact sum_congr rfl fun c p => at' (mem_range.1 p) (mem_range.1 m) (update_self ..) ((update_of_ne ne.symm ..).trans q)
theorem each_zero {α} {l : List α} {f : α → F} (h : ∀ k : ℕ → F, (l.zipIdx.map fun p => k p.2 * f p.1).sum = 0) : ∀ p ∈ l, f p = 0 := fun p m => by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
  have := (congrArg List.sum (List.mapIdx_eq_zipIdx_map (f := fun j p => (Pi.single i 1 : ℕ → F) j * f p))).trans (h _)
  rwa [List.mapIdx_eq_ofFn, List.sum_ofFn, sum_eq_single ⟨i, lt⟩ (by simp +contextual [Fin.ext_iff]) (by simp), Pi.single_eq_same, one_mul] at this
theorem sent_iff (G : Sendable Q x) (W : Seating.Whole Q) (g : x.Good Q.names) (rows : card ∈ Q.names ∨ ∀ A ∈ x.groups.head?, card ∈ A)
    (within : ∀ p ∈ x.parts, p.2.2.axes ⊆ Output.told.V Q x ++ (x.groups.take (max p.2.1 1)).flatten) : x.Told Q θ o ↔ x.True Q.names θ o := by
  have t := G.told; have e : Output.told.V Q x = [card, x.slots] := by rw [Output.told.V, W.apart]
  obtain ⟨d, -, apart⟩ := List.nodup_append.1 g.axes.1
  have reads (p) (m : p ∈ x.parts) : ReadsOnly (p.2.2.val θ) (· ∈ [card, x.slots] ++ (x.groups.take (max p.2.1 1)).flatten) :=
    fun _ _ h => val_congr fun v k => h v (e ▸ within p m k)
  have perm : ([card].diff Q.names ++ (x.groups.headD []).diff [card, x.slots]).Perm (x.groups.headD ([card].diff Q.names)) := by
    generalize x.groups = l at *; obtain _ | ⟨A, l⟩ := l; · simp
    have out (v) (m : v ∈ x.slots :: Q.names) : v ∉ A := fun k => apart v m v (by simp [k]) rfl
    have s := out _ (.head _)
    obtain n | n := W.names <;> simp only [n] at *
    · simp [List.erase_of_not_mem, out card (by simp), s]
    · simpa [List.erase_of_not_mem (mt List.mem_of_mem_erase s)] using (List.perm_cons_erase (by simpa using rows)).symm
  have value k w : ReadsOnly (x.value Q k w θ) (· ∈ [card, x.slots]) := by
    refine (ReadsOnly.sumOn (p := (· ∈ [card, x.slots] ++ x.groups.headD [])) (fun η ξ h => congrArg List.sum (List.map_congr_left fun p m => congrArg _ ?_)) _).mono
      fun v ⟨a, b⟩ => (List.mem_append.1 a).elim id fun a => by_contra fun c => b (List.mem_diff_of_mem a (e ▸ c))
    have m := List.fst_mem_of_mem_zipIdx m; have r := reads _ m; have le := (g.parts _ m).2; have two := g.groups
    generalize p.1.2.1 = n, x.groups = l at *
    obtain _ | _ | n := n
    · exact r _ _ fun v k => h v (by cases l <;> simpa using k)
    · obtain _ | ⟨A, l⟩ := l; · cases le
      exact congrArg₂ (· * ·) (reads_onAxes _ _ fun v k => h v (by simpa using .inr (.inr k))) (r _ _ fun v k => h v (by simpa using k))
    · obtain _ | ⟨A, _ | ⟨B, _ | _⟩⟩ := l <;> try (simp at le two; done)
      refine congrArg₂ (· * ·) (reads_onAxes _ _ fun v k => h v (by simpa using .inr (.inr k))) (((reads_onAxes.mono fun v k => ?_).mul r).sumOn _ _ _ fun v k => h v ?_)
      · simp at k; simp [k]
      · simp at k ⊢; tauto
  have gap k w := (short_whole (o := o) (a := x.mine o k w) G W (value k w)).trans <| .trans (by simp only [zero_add, add_zero]; rfl)
    (check_eq (l := x.parts.zipIdx) (k := (k ·.2)) (depth := (·.1.2.1)) (f := (·.1.2.2.val θ)) (o := (o ·.1.1)) (mask := 0) (sealed := fun _ => 0)
      G.axes.1 (fun p m => (g.parts _ (List.fst_mem_of_mem_zipIdx m)).2) g.groups (e ▸ perm))
  have each (p) (m : p ∈ x.parts) := weighed_zero (T := Q.names ++ [x.slots]) (A := (x.groups.take p.2.1).flatten) (c := x.hold Q.names o)
    (f := missing ([card].diff Q.names) x.groups p.2.1 (p.2.2.val θ) (o p.1))
    (((List.perm_append_comm.append_right _).nodup_iff.1 g.axes.1).sublist ((List.take_sublist ..).flatten.append_left _))
    (fun v k => G.axes.2.2 v ((List.take_sublist ..).flatten.subset k))
    (fun _ _ h => by rw [Output.V.hold, h _ (by simp), index_congr fun v k => h v (by simp [k])]; rfl) fun η ξ h => by
      refine congrArg₂ (· - ·) ?_ (congrArg (o p.1) (List.map_congr_left fun A k => index_congr fun v c => h v (List.mem_append_right _ (List.mem_flatten.2 ⟨A, k, c⟩))))
      have r := reads p m; have le := (g.parts p m).2; generalize p.2.1 = n, x.groups = l at *
      obtain _ | n := n
      · refine r.sumOn _ _ _ fun v k => h v ?_
        obtain c | c := W.names <;> cases l <;> simp [c] at k rows ⊢ <;> grind
      · refine r _ _ fun v k => h v ?_
        cases l <;> simp at k rows le ⊢; grind
  simp only [Output.V.Told, gap, sumOn_zero, sub_zero, mul_zero, zero_sub, neg_eq_zero]
  refine ⟨fun h p m => (each p m).1 fun w => ?_, fun h k w => List.sum_eq_zero (List.forall_mem_map.2 fun p m =>
    mul_eq_zero_of_right _ ((each _ (List.fst_mem_of_mem_zipIdx m)).2 (h _ (List.fst_mem_of_mem_zipIdx m)) w))⟩
  exact each_zero (f := fun p : String × ℕ × Tensor.V => missed w _ _ x.groups _ p.2.1 (p.2.2.val θ) (o p.1)) (h · w) p m
/-- Outputs in order can be sent, and T is what they tell. -/
def Hears (Q : Seating.V) (G : Output.V → Prop) (T : Output.V → Tabs F → Arrays → Prop) : Prop :=
  ∀ x own, G x → Output.fits.V Q x own → Sendable Q x ∧ ∀ θ o, x.Told Q θ o ↔ T x θ o
theorem Seating.Whole.hears (W : Seating.Whole Q) : Hears Q (·.Good Q.names) (·.True Q.names) := fun x own g fits => by
  obtain ⟨p, rows, -, -, parts⟩ := of_decide_eq_true fits; obtain ⟨p, p'⟩ := of_decide_eq_true p
  have sub {A} (s : A.Sublist (x.slots :: Q.names ++ x.groups.flatten)) : Proper A :=
    ⟨g.axes.1.sublist s, fun v m => g.axes.2.1 v (s.subset m), fun v m => g.axes.2.2 v (s.subset m)⟩
  have G : Sendable Q x := ⟨g.parts, g.groups, sub (by simp), ⟨p, by simpa [Output.told.V, W.apart, Bare] using ⟨⟨rfl, rfl⟩, g.axes.2.1 _ (.head _)⟩,
    fun v m => (of_decide_eq_true (List.all_eq_true.1 p' v m)).1⟩, sub ((List.sublist_append_left ..).cons _),
    by rw [requests.V, W.parts, Nat.div_one, mul_comm]; exact Nat.mul_le_mul_right _ g.slots, fun t s names b => by
      simp only [W.received, W.apart, volume_nil, sum_range_one]
      obtain n | n := W.names <;> rw [n] at b
      · obtain _ | ⟨b, ⟨⟩⟩ := b; rename_i c
        exact ⟨fun i _ => if i = c then 1 else 0, fun _ => by simp [n, show c < Outline.cards from b]⟩
      · cases b; exact ⟨1, fun _ => by simp [n]⟩⟩
  exact ⟨G, fun _ _ => sent_iff G W g (rows.imp_right fun h A e => by simpa [Option.mem_def.1 e] using h) fun q m v k => by
    simpa using List.all_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 parts q m)).1 v k⟩
end Readable.Direct
