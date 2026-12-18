-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms that are read through a link. -/
import Direct.Twins.Copying
import Direct.TensorAlgebra
noncomputable section
open scoped Classical
namespace Readable
open Direct List TermOf
local notation "𝔽" => Direct.F
variable [Setting]
abbrev OnAxes (is : List ℕ) (A : Axes) : Prop := Forall₂ (· < ·) is (sizes A)
/-- The card and the place of an entry. -/
def Grid.V.seat (t : Grid.V) : Axes := t.card :: Grid.place.V t
def Grid.V.Awake (t : Grid.V) (x : List ℕ) : Prop := t.table.liveAt (flat.V t.j1 x.tail) = 1
section
variable (link : Atom.V) (t source : Grid.V) (σ : List ℕ → List ℕ)
/-- The link says that the seat x of the copy t holds the place σ x of the source. -/
structure Moves : Prop where
  good : link.Good
  axes : link.axes = t.seat ++ Grid.drawn.V source
  range : ∀ x, OnAxes x t.seat → OnAxes (σ x) (Grid.drawn.V source)
  val : ∀ θ x y, OnAxes x t.seat → OnAxes y (Grid.drawn.V source) → t.Awake x → link.val θ (x ++ y) = if y = σ x then 1 else 0
  same : t.card = source.card ∧ t.slots = source.slots ∧ t.lanes = source.lanes
  nodup : (Grid.axes.V t).Nodup
  bare : ∀ v ∈ Grid.axes.V t, 0 < v.size ∧ v.masks = []
  masks : Fitted (Grid.sized.V t) ∧ ∀ v ∈ Grid.sized.V t, v.masks ≠ [] → 1 < v.size ∧ v ∈ (Grid.sized.V t).take t.seat.length
  alive : ∀ η, InRange η → (Alive (Grid.sized.V t) η ↔ t.Awake (t.seat.map η)) ∧ (Alive (Grid.sized.V source) η ↔ t.Awake (t.seat.map η))
  shared : Grid.shared.V t = Grid.shared.V source
  width : source.table.width ≤ t.table.width
  chunk : t.table.J1 = source.table.J1 → ∀ η, InRange η → (Grid.drawn.V source).map η = σ (t.seat.map η) → index t.j1 η = index source.j1 η
/-- θ' is θ but for the source, which has the copy's entries at the place that x holds. -/
structure Seen (θ θ' : Tabs 𝔽) (x : List ℕ) : Prop where
  off : ∀ i ≠ source.table.id, θ i = θ' i
  bits : ∀ η, InRange η → t.seat.map η = x → (Grid.drawn.V source).map η = σ x → ∀ p < source.table.width,
    t.bit θ ((Grid.axes.V t).map η) p = source.bit θ' ((Grid.axes.V source).map η) p
/-- The variables 'place' are at the place that the seat holds. -/
structure Beside (place : Axes) (θ θ' : Tabs 𝔽) (η : Axis → ℕ) : Prop where
  (range : InRange η) (seen : Seen t source σ θ θ' (t.seat.map η)) (place : place.map η = σ (t.seat.map η))
  live : t.Awake (t.seat.map η)
structure Places (place : Axes) : Prop where
  (nodup : place.Nodup) (sizes : sizes place = sizes (Grid.drawn.V source)) (bare : Unmasked place) (apart : ∀ v ∈ place, v ∉ t.seat)
def Instead (place A B : Axes) : Prop := ∀ v, v ∈ B ↔ v ∈ t.seat ∨ v ∈ A ∧ v ∉ place
structure Copied (place : Axes) (a b : Atom.V) : Prop where
  (good : b.Good) (axes : Instead t place a.axes b.axes)
  val : ∀ θ θ' η, Beside t source σ place θ θ' η → b.val θ (b.axes.map η) = a.val θ' (a.axes.map η)
  dark : ∀ θ η, InRange η → ¬t.Awake (t.seat.map η) → b.val θ (b.axes.map η) = 0
structure Swapped (place : Axes) (f g : FactorV) : Prop where
  (good : Goods [g]) (vars : ∀ v ∉ t.seat, v ∉ place → (v ∈ g.2 ↔ v ∈ f.2))
  val : ∀ θ θ' η, Beside t source σ place θ θ' η → g.1.val θ (g.2.map η) = f.1.val θ' (f.2.map η)
/-- y, with the free variables B, is the copy of x with the free variables A. -/
def CopiedTerm (place A B : Axes) (x y : TermV) : Prop :=
  y.Good ∧ ∀ θ θ' η, Beside t source σ place θ θ' η → y.val θ B η = x.val θ' A η
end
variable {link a b : Atom.V} {t source : Grid.V} {σ : List ℕ → List ℕ} {place A B : Axes} {θ θ' : Tabs 𝔽} {η ξ : Axis → ℕ} {x : TermV}
  {fs gs : List FactorV}
theorem onAxes_map (r : InRange η) (p : ∀ v ∈ A, 0 < v.size) : OnAxes (A.map η) A := by
  simpa [OnAxes, sizes, forall₂_same] using fun v m => r v (p v m)
theorem Beside.congr (h : Beside t source σ place θ θ' η) (r : InRange ξ) (e : ∀ v, v ∈ t.seat ∨ v ∈ place → ξ v = η v) :
    Beside t source σ place θ θ' ξ := by
  have a : t.seat.map ξ = t.seat.map η := map_congr_left fun v m => e v (.inl m)
  exact ⟨r, a ▸ h.seen, a ▸ (map_congr_left fun v m => e v (.inr m)).trans h.place, a ▸ h.live⟩
theorem swapped_all (h : Forall₂ (Swapped t source σ place) fs gs) : (∀ g ∈ gs, Goods [g]) ∧
    (∀ v ∉ t.seat, v ∉ place → (v ∈ variablesOf.V gs ↔ v ∈ variablesOf.V fs)) ∧
    ∀ θ θ' η, Beside t source σ place θ θ' η → prodVal θ gs η = prodVal θ' fs η := by
  induction h with
  | nil => simp [prodVal_eq]
  | cons p _ ih =>
    refine ⟨forall_mem_cons.2 ⟨p.good, ih.1⟩, fun v a b => ?_, fun θ θ' η h => ?_⟩
    · have := ih.2.1 v a b; simp only [mem_variablesOf] at this ⊢; simp only [exists_mem_cons_iff, this, p.vars v a b]
    · have := ih.2.2 θ θ' η h; simp only [prodVal_eq] at this ⊢; simp only [map_cons, prod_cons, this, p.val θ θ' η h]
theorem good_of_all {c : ℚ} (d : (c.den : 𝔽) ≠ 0) (h : ∀ g ∈ gs, Goods [g]) : TermOf.Good (⟨c, gs⟩ : TermV) :=
  ⟨⟨d, fun g m => (h g m).vars g (by simp)⟩, fun g m => (h g m).atoms g (by simp)⟩
theorem goods_one (h : a.Good) (s : sizes A = sizes a.axes) (u : Unmasked A) : Goods [(a, A)] :=
  ⟨⟨by simp, by simpa using ⟨s, u⟩⟩, by simpa⟩
variable (M : Moves link t source σ)
include M
theorem Moves.seat : ∀ v ∈ t.seat, 0 < v.size ∧ v.masks = [] := fun v m => (Atom.V.good_iff.1 M.good).1.axes v (by simp [M.axes, m])
theorem Moves.stands : Places t source (Grid.drawn.V source) := by
  have f := (Atom.V.good_iff.1 M.good).1; have n := M.axes ▸ f.nodup
  exact ⟨n.of_append_right, rfl, fun v m => (f.axes v (by simp [M.axes, m])).2, fun v m k => disjoint_of_nodup_append n k m⟩
theorem Moves.pos (S : Places t source place) : ∀ v ∈ place, 0 < v.size := fun v m => by
  obtain ⟨w, k, e⟩ := mem_map.1 ((Perm.of_eq S.sizes).subset (mem_map_of_mem m))
  exact e ▸ ((Atom.V.good_iff.1 M.good).1.axes w (by simp [M.axes, k])).1
theorem Moves.goods (S : Places t source place) : Goods [(link, t.seat ++ place)] := goods_one M.good (by simpa [M.axes, sizes] using S.sizes)
  (forall_mem_append.2 ⟨fun v m => (M.seat v m).2, S.bare⟩)
theorem Moves.at (S : Places t source place) (h : Beside t source σ place θ θ' η) (r : InRange ξ) :
    link.val θ (t.seat.map η ++ place.map ξ) = if place.map ξ = place.map η then 1 else 0 := by
  rw [M.val _ _ _ (onAxes_map h.range fun v m => (M.seat v m).1) (by unfold OnAxes; rw [← S.sizes]; exact onAxes_map r (M.pos S)) h.live, h.place]
omit M in
theorem assign_zip_off {v l} (n : v ∉ A) : assign η (A.zip l) v = η v := by
  rw [assign, lookup_eq_none_iff.2 fun p k => bne_iff_ne.2 (ne_of_mem_of_not_mem (of_mem_zip k).1 n).symm]; rfl
omit M in
/-- The indices, with the source's place where the seat says. -/
def moved (σ : List ℕ → List ℕ) (source t : Grid.V) (η : Place) : Place := assign η ((Grid.drawn.V source).zip (σ (t.seat.map η)))
theorem Moves.moved (r : InRange η) : let ξ := moved σ source t η
    InRange ξ ∧ t.seat.map ξ = t.seat.map η ∧ (Grid.drawn.V source).map ξ = σ (t.seat.map ξ) := by
  intro ζ
  have a : t.seat.map ζ = t.seat.map η := map_congr_left fun v m => assign_zip_off fun k => M.stands.apart v k m
  obtain ⟨ξ, b, e⟩ := exists_place M.stands.nodup (M.range _ (onAxes_map r fun v m => (M.seat v m).1))
  have c v (m : v ∈ Grid.drawn.V source) : ζ v = ξ v := by rw [← assign_zip_map (η := η) (ξ := ξ) m, ← e]; rfl
  refine ⟨fun v p => ?_, a, a ▸ (map_congr_left c).trans e.symm⟩
  by_cases m : v ∈ Grid.drawn.V source; exacts [c v m ▸ b v p, (assign_zip_off m).trans_lt (r v p)]
/-- **The link fixes the place.** -/
theorem Moves.linked (S : Places t source place) (g : x.Good) (h : Forall₂ (Swapped t source σ place) x.factors gs)
    (I : Instead t place A B) (free : ∀ v ∈ vars.V x, v ∈ t.seat ∨ v ∈ place → v ∈ A) :
    CopiedTerm t source σ place A B x (linked.V link t place ⟨x.coef, gs⟩) := by
  obtain ⟨good, same, val⟩ := swapped_all h
  change CopiedTerm _ _ _ _ _ _ _ ⟨_, gs ++ if meets place (variablesOf.V gs) then [(link, t.seat ++ place)] else []⟩
  have gl := M.goods S
  refine ⟨good_of_all g.coef (forall_mem_append.2 ⟨good, by split <;> simp [gl]⟩), fun θ θ' η at' => ?_⟩
  let O := (vars.V x).removeAll A
  have out v : v ∈ O ↔ v ∈ vars.V x ∧ v ∉ A := by simp [O, removeAll]
  have once : O.Nodup := nodup_variablesOf.filter _
  have apart v (m : v ∈ t.seat ∨ v ∈ place) : v ∉ O := fun k => ((out v).1 k).2 (free v ((out v).1 k).1 m)
  have rest v (n : v ∉ place) : v ∈ O ↔ v ∈ variablesOf.V gs ∧ v ∉ B := by
    by_cases m : v ∈ t.seat
    · simp [apart v (.inl m), I v, m]
    · simp [out, same v m n, I v, m, n, vars.V]
  have right : sumOn O (fun ξ => x.coef * prodVal θ gs ξ) η = x.val θ' A η := by
    rw [val_eq]; exact sumOn_congr at'.range fun ξ r e => by rw [val θ θ' ξ (at'.congr r fun v m => e v (apart v m))]
  rw [← right]
  split
  · rw [val_eq_sumOn (A := place ++ O) at'.range ((nodup_append.2 ⟨S.nodup, once, fun v m w k e => apart v (.inr m) (e ▸ k)⟩).filter _) fun v _ => ?_,
      sumOn_append, sumOn_congr at'.range (g := fun ξ => if ∀ v ∈ place, ξ v = η v then sumOn O (fun ξ => x.coef * prodVal θ gs ξ) ξ else 0)
        fun ξ r e => ?_, sumOn_single S.nodup η fun v m => at'.range v (M.pos S v m)]
    · simp
    · rw [sumOn_congr r (g := fun ζ => (if ∀ v ∈ place, ξ v = η v then 1 else 0) * (x.coef * prodVal θ gs ζ)) fun ζ q u => ?_, sumOn_smul]
      · simp
      have a : t.seat.map ζ = t.seat.map η := map_congr_left fun v m => (u v (apart v (.inl m))).trans (e v fun k => S.apart v k m)
      have b : place.map ζ = place.map ξ := map_congr_left fun v m => u v (apart v (.inr m))
      simp only [prodVal_eq, map_append, prod_append, map_cons, map_nil, prod_cons, prod_nil, a, b]
      rw [M.at S at' r]
      simp only [map_inj_left]; ring
    · have : v ∈ vars.V (⟨x.coef, gs ++ [(link, t.seat ++ place)]⟩ : TermV) ↔ v ∈ variablesOf.V gs ∨ v ∈ t.seat ∨ v ∈ place := by
        simp [vars.V, mem_variablesOf, or_and_right, exists_or]
      rw [this]
      by_cases n : v ∈ place
      · simp [n, I v, S.apart v n]
      · have := I v; simp only [mem_append, n, rest v n]; tauto
  · rename_i none
    rw [append_nil, val_eq_sumOn (A := O) at'.range (once.filter _) fun v _ => ?_]
    by_cases n : v ∈ place
    · have : v ∉ variablesOf.V gs := fun k => none (any_eq_true.2 ⟨v, n, decide_eq_true k⟩)
      simp [apart v (.inr n), vars.V, this]
    · exact rest v n
end Readable
