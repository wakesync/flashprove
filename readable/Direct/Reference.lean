-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What prescribed tables have to be, given the weights and the hashed tables. -/
import Direct.Meeting
import Direct.Twins.Schedule
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open List Function Model
variable [Setting] {θ θ' : Tabs F} {η ξ : Place} {y : Ruled.V} {ys all : List Ruled.V} {honest : Bool} {i k first : ℕ}

def _root_.Readable.Ruled.V.tensors (y : Ruled.V) : List Tensor.V := y.rules ++ y.wholes.map fun x => (x.1 : Tensor.V)
def _root_.Readable.Ruled.V.reads (y : Ruled.V) : List ℕ := y.tensors.flatMap Tensor.reads.V
abbrev _root_.Readable.Ruled.V.hashed (y : Ruled.V) : Bool := y.toGrid.table.hashed
def _root_.Readable.Ruled.V.InPlace (y : Ruled.V) : Prop := ∀ a ∈ y.tensors, a.axes ⊆ Grid.axes.V y.toGrid
theorem _root_.Readable.Ruled.V.Good.tensors (G : y.Good) : ∀ a ∈ y.tensors, a.Fair := forall_mem_append.2 ⟨G.rules, forall_mem_map.2 G.wholes⟩
theorem _root_.Readable.Ruled.V.At.congr (h : y.At θ honest η) (G : y.Good) (p : y.InPlace) (e : ∀ i ∈ y.id :: y.reads, θ i = θ' i)
    (u : ∀ v ∈ Grid.axes.V y.toGrid, η v = ξ v) : y.At θ' honest ξ := by
  have a := at_congr u (e _ mem_cons_self)
  have b a (m : a ∈ y.tensors) : a.val θ η = a.val θ' ξ := ((G.tensors a m).val_congr fun v x => u v (p a m x)).trans
    ((G.tensors a m).val_reads fun i x => e i (mem_cons_of_mem _ (mem_flatMap.2 ⟨a, m, x⟩)))
  exact ⟨a ▸ h.1, a ▸ h.2, fun c m => b c (mem_append_left _ m) ▸ h.3 c m, fun q m => b _ (mem_append_right _ (mem_map_of_mem m)) ▸ h.4 q m⟩
theorem _root_.Readable.Ruled.V.Lit.congr (h : y.Lit θ honest η) (G : y.Good) (p : y.InPlace) (e : ∀ i ∈ y.id :: y.reads, θ i = θ' i)
    (u : ∀ v ∈ Grid.axes.V y.toGrid, η v = ξ v) : y.Lit θ' honest ξ := fun l => (h ((live_congr G.grid u).2 l)).congr G p e u
theorem _root_.Readable.Ruled.V.AtPlace.congr (h : y.AtPlace θ honest η) (G : y.Good) (p : y.InPlace) (e : ∀ i ∈ y.id :: y.reads, θ i = θ' i)
    (r : InRange η) (u : ∀ v ∈ Grid.axes.V y.toGrid, η v = ξ v) : y.AtPlace θ' honest ξ := fun ζ m =>
  (h (fun v => if v ∈ y.toGrid.slots ++ y.toGrid.lanes then ζ v else η v) ⟨fun v p => by dsimp only; split; exacts [m.1 v p, r v p],
    fun v n => if_neg n⟩).congr G p e fun v k => by split; exacts [rfl, (u v k).trans (m.2 v ‹_›).symm]
/-- At each live entry bits that meet the constraints of the place, if there are any. -/
def setting (y : Ruled.V) (θ : Tabs F) : List ℕ → F :=
  y.toGrid.fill fun η k c => y.toGrid.live η ∧ ∃ T, y.AtPlace (update θ y.id T) false η ∧ c = y.toGrid.at (update θ y.id T) η k
def settledTo (ys : List Ruled.V) (θ : Tabs F) : ℕ → Tabs F
  | 0 => θ
  | k + 1 => update (settledTo ys θ k) k ((ys.find? fun y => y.id = k ∧ !y.hashed).elim (θ k) (setting · (settledTo ys θ k)))
/-- **The reference**: θ with the settings of the prescribed tables, the oldest first. -/
def reference (ys : List Ruled.V) (θ : Tabs F) : Tabs F := fun i => settledTo ys θ (i + 1) i
theorem settled_eq : settledTo ys θ k i = if i < k then reference ys θ i else θ i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases e : i = k; · subst e; simp [reference]
    rw [settledTo, update_of_ne e, ih]; exact if_congr (by omega) rfl rfl
theorem reference_off (h : ∀ y ∈ ys, y.id = i → y.hashed) : reference ys θ i = θ i := by
  rw [reference, settledTo, update_self, find?_eq_none.2 (by simpa using h)]; rfl
theorem setting_congr (G : y.Good) (p : y.InPlace) (e : ∀ i ∈ y.reads, i ≠ y.id → θ i = θ' i) : setting y θ = setting y θ' := by
  have u T i (m : i ∈ y.id :: y.reads) : update θ y.id T i = update θ' y.id T i := by
    by_cases c : i = y.id <;> simp_all
  refine congrArg y.toGrid.fill (funext₃ fun η k c => propext (and_congr_right' <| exists_congr fun T => and_congr ⟨fun h ξ m => (h ξ m).congr G p (u T) fun _ _ => rfl,
    fun h ξ m => (h ξ m).congr G p (fun i m => (u T i m).symm) fun _ _ => rfl⟩ ?_))
  rw [at_congr (fun _ _ => rfl) (u T _ mem_cons_self)]
/-- The tables of all stages. -/
structure Tables (first : ℕ) (ys : List Ruled.V) : Prop where
  nodup : (ids ys).Nodup
  each : ∀ y ∈ ys, y.Good ∧ y.InPlace ∧ first ≤ y.id
/-- These read weights, hashed ones among them and older ones. -/
def Inward (first : ℕ) (all : List Ruled.V) : Prop := ∀ y ∈ all, ∀ i ∈ y.reads, i < first ∨ ∃ u ∈ all, u.id = i ∧ (u.hashed ∨ i ≤ y.id)
variable (T : Tables first ys)
include T
theorem Tables.low (h : i < first) : reference ys θ i = θ i := reference_off fun y m e => absurd (e ▸ (T.each y m).2.2) h.not_ge
theorem Tables.hashed (m : y ∈ ys) (h : y.hashed) : reference ys θ y.id = θ y.id :=
  reference_off fun z p e => inj_on_of_nodup_map T.nodup p m e ▸ h
variable (s : all ⊆ ys) (c : Inward first all) (m : y ∈ all)
include s c m
theorem Tables.prescribed (h : y.hashed = false) : reference ys θ y.id = setting y (reference ys θ) := by
  rw [reference, settledTo, update_self]
  cases e : ys.find? _ with
  | none => simpa [h] using find?_eq_none.1 e y (s m)
  | some z =>
    obtain rfl := inj_on_of_nodup_map T.nodup (mem_of_find?_eq_some e) (s m) (by have := find?_some e; exact (of_decide_eq_true this).1)
    rw [Option.elim_some]
    refine setting_congr (T.each z (s m)).1 (T.each z (s m)).2.1 fun i p ne => settled_eq.trans (ite_eq_left_iff.2 fun n => ?_)
    obtain lt | ⟨u, a, rfl, b⟩ := c z m i p
    exacts [(T.low lt).symm, (T.hashed (s a) (b.resolve_right (by omega))).symm]
theorem Tables.padded (h : y.hashed = false) : y.toGrid.Padded (reference ys θ) := fill_padded (T.each y (s m)).1.grid (T.prescribed s c m h)
theorem Tables.dark (h : y.hashed = false) : y.toGrid.Dark (reference ys θ) := fill_dark (T.each y (s m)).1.grid (T.prescribed s c m h)
/-- The reference of open tables is fixed by the weights and the hashed ones. -/
theorem Tables.fixed (low : ∀ i < first, θ i = θ' i) (e : ∀ u ∈ all, u.hashed → θ u.id = θ' u.id) : reference ys θ y.id = reference ys θ' y.id := by
  have hashed u (a : u ∈ all) (b : u.hashed) : reference ys θ u.id = reference ys θ' u.id := by rw [T.hashed (s a) b, T.hashed (s a) b, e u a b]
  induction k : y.id using Nat.strong_induction_on generalizing y with | _ k' ih =>
  subst k
  cases h : y.hashed; swap; · exact hashed y m h
  rw [T.prescribed s c m h, T.prescribed s c m h]
  refine setting_congr (T.each y (s m)).1 (T.each y (s m)).2.1 fun i p ne => ?_
  obtain lt | ⟨u, a, rfl, b | b⟩ := c y m i p
  exacts [by rw [T.low lt, T.low lt, low i lt], hashed u a b, ih _ (by omega) a rfl]
/-- Bits that meet the constraints beside the reference are the reference's. -/
theorem Tables.forced (h : y.hashed = false) (one : ∀ a b : Tabs F, (∀ i < first, a i = θ i) → (∀ i, i ≠ y.id → b i = a i) → y.AtPlace a false η →
      y.AtPlace b false η → ∀ j < y.toGrid.table.width, y.toGrid.at b η j = y.toGrid.at a η j) (r : InRange η) (lit : y.toGrid.live η)
    (e : ∀ i ∈ y.reads, i ≠ y.id → θ' i = reference ys θ i) (p : y.AtPlace θ' false η) :
    ∀ j < y.toGrid.table.width, y.toGrid.at θ' η j = y.toGrid.at (reference ys θ) η j := fun j lt => by
  obtain ⟨G, I, le⟩ := T.each y (s m)
  have q : y.AtPlace (update (reference ys θ) y.id (θ' y.id)) false η := p.congr G I (fun i a => by by_cases c : i = y.id <;> simp_all) r fun _ _ => rfl
  obtain ⟨ξ, r', u, -, Z, a, b⟩ := fill_at G.grid (T.prescribed s c m h) r lt ⟨lit, θ' y.id, q, rfl⟩
  rw [b, ← at_congr u rfl, at_congr (θ := θ') (θ' := update (reference ys θ) y.id (θ' y.id)) (fun _ _ => rfl) (by simp)]
  exact one _ _ (fun i x => (update_of_ne (by omega) ..).trans (T.low x)) (fun i n => by simp [n]) (a.congr G I (fun _ _ => rfl) r' fun v x => (u v x).symm) q j lt
omit T s c m
theorem HasWeights.congr [Booked] {r n l H R tabs W} (h : Entire r n l H R tabs) (w : HasWeights r θ W) (f : ∀ w ∈ r.weights, ∀ i ∈ w.reads, i < first)
    (e : ∀ i < first, θ' i = θ i) : HasWeights r θ' W := fun a m k g b => (w a m k g b).imp_right fun p η s => by
  rw [← p η s, val_atom, val_atom, (Atom.V.good_iff.1 (fair_atom.1 (h.start.2.2.1 a m).1).1).1.reads _ _ fun i c => e i (f a m i c)]

/-- **A copy is right**: entries that meet a prescribed table's constraints beside the reference are the reference's. -/
theorem Entire.forced [Booked] {r n l H R tabs x D Format} (h : Entire r n l H R tabs) (b : H x) (w : HasWeights r x.θ x.W)
    (f : ∀ w ∈ r.weights, ∀ i ∈ w.reads, i < first) (o : ∀ q ∈ tabs, q.One D Format) (d : KL.Spec.Based D x.W)
    (k : ∀ q ∈ D, q.1.kind ≠ .cell) (z : Format x.W.weights) (T : Tables first l.closings) (s : all ⊆ l.closings) (c : Inward first all)
    (m : y ∈ all) (u : y.hashed = false) (r : InRange η) (lit : y.toGrid.live η) (e : ∀ i ∈ y.reads, i ≠ y.id → θ i = reference l.closings x.θ i)
    (p : y.AtPlace θ false η) : ∀ j < y.toGrid.table.width, y.toGrid.at θ η j = y.toGrid.at (reference l.closings x.θ) η j :=
  T.forced s c m u (fun a _ low e p q => h.one (x := ⟨a, x.W, false, x.small⟩) (h.base x _ (fun _ _ => rfl) b) (w.congr h f low)
    o d k z (s m) u e r lit p q) r lit e p

variable [Outline]
/-- What the check of the order says of a stage x, given the hashed tables that are open ahead of it. -/
structure Ordered (first : ℕ) (hashed : List ℕ) (x : Planned.V) (later : List Planned.V) (staying : List Ruled.V) : Prop where
  sub : staying.Sublist (later.flatMap (·.closing))
  rooted : ((x.lasting ++ x.hashed).map (·.id) ++ hashed).Perm (ids ((x.closing ++ staying).filter (·.hashed)))
  reads : ∀ a ∈ x.due ++ x.outputs.flatMap (·.parts.map (·.2.2)), ∀ i ∈ Tensor.reads.V a, i < first ∨ i ∈ ids (x.closing ++ staying)
  closed : Inward first (x.closing ++ staying)
  closing : ∀ y ∈ x.closing, first ≤ y.id ∧ (y.toGrid.card = card ∧ y.InPlace) ∧ ∀ i ∈ y.reads, i < first ∨ i = y.id ∨ i ∈ ids staying
  next : inOrder first (((x.lasting ++ x.hashed).map (·.id) ++ hashed).removeAll (ids x.closing)) (later.map Planned.numbers.V)
theorem ordered_filter {hashed x later} (h : inOrder first hashed ((x :: later).map Planned.numbers.V)) : Ordered first hashed x later
    ((later.flatMap (·.closing)).filter (·.id ≤ ((x.lasting ++ x.hashed).map (·.id) ++ hashed ++ ids x.closing).foldl max 0)) := by
  have f : (later.map Planned.numbers.V).flatMap (·.2.1) = (later.flatMap (·.closing)).map reader.V := by simp [flatMap_map, map_flatMap, Planned.numbers.V]
  rw [map_cons, Planned.numbers.V, inOrder, f] at h
  simp only [filter_map, ← map_append, map_map, forall_mem_map, decide_eq_true_eq, isPerm_iff, forall_mem_flatMap] at h
  refine ⟨filter_sublist, h.1, h.2.1, fun y m i p => (h.2.2.1 y m i p).imp_right ?_, fun y m => ?_, h.2.2.2.2⟩
  · rintro ⟨_, a, b⟩; obtain ⟨u, c, rfl⟩ := mem_map.1 a; exact ⟨u, c, b⟩
  · refine (h.2.2.2.1 y m).imp_right (And.imp_left fun p => (of_decide_eq_true p).imp_right fun p a q v x => ?_)
    simpa using all_eq_true.1 (all_eq_true.1 p a q) v x
theorem ordered {hashed x later} (h : inOrder first hashed ((x :: later).map Planned.numbers.V)) : ∃ staying, Ordered first hashed x later staying :=
  ⟨_, ordered_filter h⟩
theorem Tables.of_order {hashed} {plans : List Planned.V} (h : inOrder first hashed (plans.map Planned.numbers.V))
    (n : (ids (plans.flatMap (·.closing))).Nodup) (G : ∀ y ∈ plans.flatMap (·.closing), y.Good) : Tables first (plans.flatMap (·.closing)) := by
  refine ⟨n, fun y m => ⟨G y m, ?_⟩⟩; clear n G
  induction plans generalizing hashed with
  | nil => cases m
  | cons x l ih => obtain ⟨_, o⟩ := ordered h; exact (mem_append.1 m).elim (fun m => ⟨(o.closing y m).2.1.2, (o.closing y m).1⟩) (ih o.next)
end Readable.Direct
