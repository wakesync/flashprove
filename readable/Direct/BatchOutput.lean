-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A private output on plain values: both sides of a reader's check under vectors w. -/
import Direct.BatchLuck
noncomputable section
namespace Readable.Direct
open KL Finset Function
variable {w w' : Vectors} {G : List Axes} {A B T : Axes} {a : Axis} {f : Place → F} {o : Values} {η : Place} {depth : ℕ}

def weighedPart (w : Vectors) (A B : Axes) (f : Place → F) : ℕ → Place → F
  | 0, ξ => f ξ
  | 1, ξ => onAxes w A ξ * f ξ
  | _, ξ => onAxes w A ξ * sumOn B (fun ζ => onAxes w B ζ * f ζ) ξ
def weighedOwn (w : Vectors) : List Axes → Values → F
  | [], o => o []
  | A :: G, o => sumOn A (fun ξ => onAxes w A ξ * weighedOwn w G fun rest => o (index A ξ :: rest)) 0
theorem weighedOwn_congr (h : ∀ a ∈ G.flatten, w a = w' a) : weighedOwn w G o = weighedOwn w' G o := by
  induction G generalizing o with
  | nil => rfl
  | cons A G ih =>
    simp only [List.flatten_cons, List.forall_mem_append] at h
    simp only [weighedOwn, ih h.2, onAxes_congr h.1]
theorem weighedPart_congr (a : ∀ a ∈ A, w a = w' a) (b : ∀ a ∈ B, w a = w' a) : weighedPart w A B f depth η = weighedPart w' A B f depth η := by
  obtain _ | _ | _ := depth <;> simp only [weighedPart, onAxes_congr a, onAxes_congr b]
theorem off (h : a ∉ A) (v) : ∀ b ∈ A, update w a v b = w b := fun _ m => update_of_ne (by rintro rfl; exact h m) ..
theorem Affine.times {g : Vectors → F} (d : (A ++ B).Nodup) (r : η a < a.size) (x : Affine a.size fun v => g (update w a v))
    (y : ∀ w w', (∀ b ∈ B, w b = w' b) → g w = g w') : Affine a.size fun v => Direct.onAxes (update w a v) A η * g (update w a v) := by
  obtain ⟨d, -, k⟩ := List.nodup_append.1 d
  by_cases m : a ∈ A
  · simp only [y _ w (off (fun n => k a m a n rfl) _)]; exact (onAxes d r).mul _
  · simp only [onAxes_congr (off m _), mul_comm (Direct.onAxes w A η)]; exact x.mul _
theorem Affine.weighedOwn (d : G.flatten.Nodup) (p : 0 < a.size) : Affine a.size fun v => weighedOwn (update w a v) G o := by
  induction G generalizing o with
  | nil => exact .const _
  | cons A G ih =>
    exact .sumOn (fun ξ r => times (g := (Direct.weighedOwn · G _)) d (r a p) (ih (List.nodup_append.1 d).2.1) fun _ _ => weighedOwn_congr) A .zero
theorem Affine.weighedPart (d : (A ++ B).Nodup) (p : 0 < a.size) (r : InRange η) :
    Affine a.size fun v => weighedPart (update w a v) A B f depth η := by
  obtain _ | _ | _ := depth
  · exact .const _
  · exact (onAxes (List.nodup_append.1 d).1 (r a p)).mul _
  · exact times (g := fun w => Direct.sumOn B (fun ζ => Direct.onAxes w B ζ * f ζ) η) d (r a p)
      (.sumOn (fun ξ s => (onAxes (List.nodup_append.1 d).2.1 (s a p)).mul _) B r) fun _ _ h => by simp only [onAxes_congr h]
theorem reads_onAxes : ReadsOnly (onAxes w A) (· ∈ A) := fun _ _ h => congrArg List.prod (List.map_congr_left fun a m => by rw [h a m])
/-- The own side as one sum. -/
theorem weighedOwn_eq (d : G.flatten.Nodup) (η) :
    weighedOwn w G o = sumOn G.flatten (fun ξ => onAxes w G.flatten ξ * o (G.map (index · ξ))) η := by
  induction G generalizing o η with
  | nil => simp [weighedOwn, sumOn, onAxes]
  | cons A G ih =>
    obtain ⟨-, d, k⟩ := List.nodup_append.1 d
    have r : ReadsOnly (fun ξ => onAxes w A ξ * weighedOwn w G fun rest => o (index A ξ :: rest)) (· ∈ A) := fun _ _ h => by
      simp only [reads_onAxes _ _ h, index_congr h]
    rw [weighedOwn, r.sumOn A 0 η (by simp), List.flatten_cons, sumOn_append]
    refine sumOn_congr' fun ξ _ _ => ?_
    rw [ih d ξ, ← sumOn_smul]
    refine sumOn_congr' fun ζ _ h => ?_
    have e : ∀ a ∈ A, ζ a = ξ a := fun a m => h a fun n => k a m a n rfl
    simp only [onAxes, List.map_append, List.prod_append, List.map_cons, index_congr e, mul_assoc]
    exact congrArg (· * _) (reads_onAxes _ _ e).symm
/-- The proved side, if rows aren't told apart. -/
theorem weighedPart_eq (d : G.flatten.Nodup) (le : depth ≤ G.length) (two : G.length ≤ 2) :
    sumOn (G.headD T) (weighedPart w G[0]! G[1]! f depth) η = sumOn (G.take depth).flatten
      (fun ξ => onAxes w (G.take depth).flatten ξ * (if depth = 0 then sumOn (G.headD T) f else f) ξ) η := by
  obtain _ | _ | _ | _ := depth
  · simp [sumOn, onAxes]; rfl
  · obtain _ | ⟨A, G⟩ := G <;> simp at le ⊢; rfl
  · obtain _ | ⟨A, _ | ⟨B, G⟩⟩ := G <;> simp at le ⊢
    rw [sumOn_append]; refine sumOn_congr' fun ξ _ _ => ?_
    rw [weighedPart, ← sumOn_smul]; swap; simp; swap; simp
    refine sumOn_congr' fun ζ _ h => ?_
    have e : ∀ a ∈ A, ζ a = ξ a := fun a m => h a fun n => (List.nodup_append.1 d).2.2 a m a (by simp [n]) rfl
    simp only [onAxes, List.map_append, List.prod_append, mul_assoc]
    exact congrArg (· * _) (reads_onAxes _ _ e).symm
  · omega
/-- A sum vanishes under all vectors just if its entries do. -/
theorem weighed_zero {c : Place → F} (d : (T ++ A).Nodup) (p : ∀ a ∈ A, 0 < a.size) (hc : ReadsOnly c (· ∈ T)) (hf : ReadsOnly f (· ∈ T ++ A)) :
    (∀ w, sumOn T (fun ξ => c ξ * sumOn A (fun ζ => onAxes w A ζ * f ζ) ξ) 0 = 0) ↔ ∀ η, InRange η → sumOn T (fun ξ => c ξ * f ξ) η = 0 := by
  obtain ⟨-, d, k⟩ := List.nodup_append.1 d
  have turn w : sumOn T (fun ξ => c ξ * sumOn A (fun ζ => onAxes w A ζ * f ζ) ξ) 0 =
      sumOn A (fun ζ => onAxes w A ζ * sumOn T (fun ξ => c ξ * f ξ) ζ) 0 := by
    have x := fun ξ => sumOn_mul (l := A) (f := fun ζ => onAxes w A ζ * f ζ) (η := ξ) (hc.mono fun a m n => k a m a n rfl)
    have y := fun ξ => sumOn_mul (l := T) (f := fun ζ => c ζ * f ζ) (η := ξ) ((reads_onAxes (w := w)).mono fun a m n => k a n a m rfl)
    simp only [← x, ← y]
    exact (sumOn_append.symm.trans (sumOn_perm List.perm_append_comm)).trans (sumOn_append.trans (by simp only [mul_left_comm]))
  simp only [turn]
  refine ⟨fun h η r => ?_, fun h w => (sumOn_congr .zero fun ξ r _ => by rw [h ξ r, mul_zero]).trans sumOn_zero⟩
  rw [← h _, sumOn_pick d fun a m => r a (p a m)]
  exact ((hc.mono fun a m => List.mem_append_left _ m).mul hf).sumOn T _ _ fun a m => by simp [(List.mem_append.1 m.1).resolve_left m.2]
theorem sumOn_sub {g : Place → F} : sumOn A (fun η => f η - g η) η = sumOn A f η - sumOn A g η := by
  rw [eq_sub_iff_add_eq, ← sumOn_add]; simp
/-- What is proved less what the reader has. -/
def missing (T : Axes) (G : List Axes) (depth : ℕ) (f : Place → F) (o : Values) (ξ : Place) : F :=
  (if depth = 0 then sumOn (G.headD T) f else f) ξ - o ((G.take depth).map (index · ξ))
def missed (w : Vectors) (N T : Axes) (G : List Axes) (hold : Place → F) (depth : ℕ) (f : Place → F) (o : Values) : F :=
  let A := (G.take depth).flatten; sumOn N (fun ξ => hold ξ * sumOn A (fun ζ => onAxes w A ζ * missing T G depth f o ζ) ξ) 0
theorem take_nodup (d : G.flatten.Nodup) : (G.take depth).flatten.Nodup := d.sublist (List.take_sublist ..).flatten
theorem Affine.missed {N hold} (d : G.flatten.Nodup) (p : 0 < a.size) : Affine a.size fun v => missed (update w a v) N T G hold depth f o :=
  .sumOn (fun ξ r => by
    simp only [mul_comm (hold ξ)]; exact (Affine.sumOn (fun ζ s => (onAxes (take_nodup d) (s a p)).mul _) _ r).mul _) N .zero
theorem missed_congr {N hold} (h : ∀ a ∈ G.flatten, w a = w' a) : missed w N T G hold depth f o = missed w' N T G hold depth f o := by
  simp only [missed, onAxes_congr fun a m => h a ((List.take_sublist ..).flatten.subset m)]
/-- **The reader's check**, if the message is the value under its masks. -/
theorem check_eq {α} {l : List α} {k : α → F} {depth : α → ℕ} {f : α → Place → F} {o : α → Values} {N hold mask sealed}
    (d : G.flatten.Nodup) (le : ∀ p ∈ l, depth p ≤ G.length) (two : G.length ≤ 2) (rows : (T ++ A).Perm (G.headD T)) :
    sumOn N (fun ξ => hold ξ * (mask + (l.map fun p => k p * weighedOwn w (G.take (depth p)) (o p)).sum - sumOn T (fun ζ =>
      sumOn A (fun ζ => (l.map fun p => k p * weighedPart w G[0]! G[1]! (f p) (depth p) ζ).sum) ζ + sealed ζ) ξ)) 0 =
    sumOn N (fun ξ => hold ξ * (mask - sumOn T sealed ξ)) 0 - (l.map fun p => k p * missed w N T G hold (depth p) (f p) (o p)).sum := by
  simp only [missed, ← sumOn_smul]
  rw [← sumOn_listSum, ← sumOn_sub]; refine sumOn_congr' fun ξ _ _ => ?_
  rw [sumOn_add, ← sumOn_append, sumOn_perm rows, sumOn_listSum]
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons, sumOn_smul, missing, mul_sub, sumOn_sub] at *
    rw [weighedPart_eq d le.1 two, weighedOwn_eq (take_nodup d) ξ]; linear_combination ih le.2
end Readable.Direct
