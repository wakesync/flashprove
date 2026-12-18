-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A constraint that fails still fails under the vectors that it is going to take. -/
import Direct.DescentAlike
import Direct.DescentHand
import Direct.DescentWholes
import Direct.DescentMove
noncomputable section
namespace Readable.Direct
open List Function
abbrev Origin := ℕ × ℕ × ℕ
def unflat : List ℕ → List Origin | a :: b :: c :: l => (a, b, c) :: unflat l | _ => []
theorem unflat_flat (os : List Origin) : unflat (os.flatMap fun | (a, b, c) => [a, b, c]) = os := by
  induction os with
  | nil => rfl
  | cons o os ih => simp [unflat, ih]
variable [Setting]
def keyOf (p : Axis × Origin) : ℕ × ℕ × ℕ := (p.2.2.1, p.1.size, p.2.2.2)
def coinsOf (L : List (Axis × Origin)) : List (ℕ × ℕ) := L.flatMap fun p => (Dim.rounds ⟨p.1.size, p.2.2.1⟩).map (p.2.1, ·)
variable (H : ℕ → Drawn) (L : List (Axis × Origin)) (R : (Axis → ℕ) → F)
/-- The sum of R under the weights that were drawn for these axes. -/
def contracted : (Axis → ℕ) → F := sumOn (L.map (·.1)) fun ξ => (L.map fun p => (H p.2.1 (keyOf p)).getD 0 (ξ p.1)).prod * R ξ
def Survives (n : ℕ) : Prop := (coinsOf L).Nodup → (∀ p ∈ L, p.2.1 < n → (H p.2.1 (keyOf p)).isSome) →
  ∃ η, InRange η ∧ contracted H (L.filter (·.2.1 < n)) R η ≠ 0
variable {H L R} {n : ℕ}
theorem Survives.start {η} (r : InRange η) (ne : R η ≠ 0) : Survives (fun _ _ => none) L R n := fun _ h => ⟨η, r, by
  rw [filter_eq_nil_iff.2 fun p m c => by simpa using h p m (by simpa using c)]; simpa [contracted, sumOn]⟩
variable (H L R n) in
def pending : {η // InRange η} → Values := fun η is =>
  contracted H (L.filter (·.2.1 < n)) R (assign η (((L.filter (·.2.1 = n)).map (·.1)).zip is))
theorem Survives.step {D : Drawn} (h : Survives H L R n) (once : (L.map (·.1)).Nodup) (pos : ∀ p ∈ L, 0 < p.1.size)
    (luck : D.Shows ((L.filter (·.2.1 = n)).map keyOf) (pending H L R n)) : Survives (update H n D) L R (n + 1) := fun apart all => by
  obtain ⟨B, hB⟩ : ∃ B, L.filter (·.2.1 = n) = B := ⟨_, rfl⟩
  have mem p : p ∈ B ↔ p ∈ L ∧ p.2.1 = n := by simp [← hB]
  obtain ⟨η, r, ne⟩ := h apart fun p m c => by simpa [c.ne] using all p m (by omega)
  have perm : (L.filter (·.2.1 < n + 1)).Perm (B ++ L.filter (·.2.1 < n)) := by
    refine (filter_append_perm (·.2.1 = n) _).symm.trans (.of_eq ?_)
    simp only [filter_filter, ← hB]; congr 2 <;> funext p <;> by_cases e : p.2.1 = n <;> simp [e] <;> omega
  have nd : ((B ++ L.filter (·.2.1 < n)).map (·.1)).Nodup := (perm.map _).nodup_iff.1 (once.sublist (filter_sublist.map _))
  rw [map_append, nodup_append] at nd
  have back (η ξ : Axis → ℕ) (e : ∀ v ∉ B.map (·.1), ξ v = η v) : assign η ((B.map (·.1)).zip ((B.map (·.1)).map ξ)) = ξ := funext fun v => by
    by_cases m : v ∈ B.map (·.1); · exact assign_zip_map m
    rw [e v m, assign, lookup_eq_none_iff.2 fun q c => by simpa using fun x : v = q.1 => m (x ▸ (of_mem_zip c).1)]; rfl
  have sz : (B.map keyOf).map (·.2.1) = sizes (B.map (·.1)) := by simp [sizes, keyOf]
  by_contra! zero
  rw [hB] at luck
  refine ne ((congrArg _ (back η η fun _ _ => rfl)).symm.trans ?_)
  refine Eq.trans ?_ (luck ?_ (B.map fun p => (D (keyOf p)).getD 0) ?_ (fun j => ?_) ⟨η, r⟩ ((B.map (·.1)).map η) ?_)
  · simp only [pending, hB]
  · have : (coinsOf B).Nodup := apart.sublist (hB ▸ filter_sublist.flatMap _)
    refine .of_map (n, ·) (cast (congrArg _ ?_) this)
    simp only [coinsOf, map_flatMap, flatMap_map]; exact flatMap_congr fun p m => by rw [((mem p).1 m).2]; rfl
  · simp only [map_map]; refine map_congr_left fun p m => ?_
    have := all p ((mem p).1 m).1 (by have := ((mem p).1 m).2; omega)
    rw [((mem p).1 m).2, update_self, Option.isSome_iff_exists] at this; obtain ⟨u, e⟩ := this; simp [e]
  · rw [sz, overAll_sizes (η := j) nd.1, ← zero j j.2, contracted, sumOn_perm (perm.map _), map_append, sumOn_append]
    refine sumOn_congr' fun ξ _ e => ?_
    simp only [pending, hB, back j ξ e, contracted, (perm.map _).prod_eq, map_append, prod_append, mul_assoc]
    rw [sumOn_mul (g := fun ξ => (B.map fun p => (update H n D p.2.1 (keyOf p)).getD 0 (ξ p.1)).prod) fun a b c => congrArg _ (map_congr_left fun p m => congrArg _ (c _ fun x => nd.2.2 _ (mem_map_of_mem m) _ x rfl))]
    congr 1
    · simp only [map_map, zipWith_map, zipWith_self]; exact congrArg _ (map_congr_left fun p m => by simp [((mem p).1 m).2])
    · congr 1; funext ζ; congr 2; exact map_congr_left fun p m => by rw [update_of_ne (by simpa using (of_decide_eq_true (mem_filter.1 m).2).ne)]
  · rw [sz, sizes, InBox, forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same]
    intro v m; obtain ⟨p, k, rfl⟩ := mem_map.1 m; exact r _ (pos p ((mem p).1 k).1)
/-- A vector of its own. -/
theorem shows_one {J} {m} {u : ℕ → F} {keys} {a : J → Values} (two : 1 < m)
    (h : (∀ j, ∑ i ∈ Finset.range m, u i * a j [i] = 0) → ∀ j, ∀ i < m, a j [i] = 0) :
    Drawn.Shows (fun k => if k = (0, m, 0) then some u else none) keys a := by
  have one {k x} (e : (if k = (0, m, 0) then some u else none) = some x) : k = (0, m, 0) ∧ u = x := by simpa using e
  rintro apart us e zero j is box
  match keys, us, e with
  | [], [], _ => cases box; simpa using zero j
  | [_], _ :: _ :: _, e | _ :: _ :: _, [_], e => simp at e
  | [k], [x], e =>
    obtain ⟨rfl, rfl⟩ := one (cons.inj e).1
    obtain _ | ⟨lt, ⟨⟩⟩ := box; exact h (by simpa using zero) j _ lt
  | k :: k' :: _, x :: x' :: _, e =>
    obtain ⟨rfl, -⟩ := one (cons.inj e).1; obtain ⟨rfl, -⟩ := one (cons.inj (cons.inj e).2).1
    have : 0 ∈ Dim.rounds ⟨m, 0⟩ := by simpa [Dim.rounds, log2] using Nat.clog_pos one_lt_two two
    exact ((nodup_append.1 apart).2.2 0 this 0 (mem_append_left _ this) rfl).elim
end Readable.Direct
