-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A copy meets its constraints where its source would, with the copy's entries at the queried place. -/
import Direct.CopiesAtom
import Direct.Spot
noncomputable section
namespace Readable
open Direct List TermOf Function
local notation "𝔽" => Direct.F
variable [Setting] {link : Atom.V} {t : Grid.V} {σ : List ℕ → List ℕ} {θ θ' : Tabs 𝔽} {η : Place} {y z : Ruled.V} {honest : Bool}
theorem OnAxes.exists {x A} (h : OnAxes x A) (n : A.Nodup) : ∃ η, InRange η ∧ A.map η = x := by
  obtain ⟨η, r, e⟩ := exists_indices (gs := A.map ([·])) (is := x) (by simpa [← flatMap_def] using n)
    (by simpa [OnAxes, sizes, flip] using h.flip)
  exact ⟨η, r, by simpa [Function.comp_def] using e⟩
def CopiedRule (t source : Grid.V) (σ : List ℕ → List ℕ) (a b : Tensor.V) : Prop := ((∀ s ∈ b.terms, s.Good) ∧ b.axes.Nodup ∧ b.axes ⊆ Grid.axes.V t ∧
    t.seat ⊆ b.axes) ∧
  ∀ θ θ' η, Beside t source σ (Grid.drawn.V source) θ θ' η → b.val θ η = a.val θ' η
def CopiedWhole (t source : Grid.V) (σ : List ℕ → List ℕ) (a b : Atom.V × ℕ) : Prop :=
  (b.2 = a.2 ∧ b.1.reach = a.1.reach) ∧ b.1.axes ⊆ Grid.axes.V t ∧ Copied t source σ (Grid.drawn.V source) a.1 b.1
/-- z has the copies of y's constraints. -/
structure IsCopy (link : Atom.V) (σ : List ℕ → List ℕ) (y z : Ruled.V) : Prop where
  moves : Moves link z.toGrid y.toGrid σ
  rules : Forall₂ (CopiedRule z.toGrid y.toGrid σ) y.rules z.rules
  wholes : Forall₂ (CopiedWhole z.toGrid y.toGrid σ) y.wholes z.wholes
  exact : z.exact = []
theorem Moves.ruled (M : Moves link t y.toGrid σ) (G : y.Good) 
    (I : ∀ a ∈ y.rules ++ y.wholes.map fun q => (q.1 : Tensor.V), a.axes ⊆ Grid.axes.V y.toGrid) {copy} (C : Copier t y.toGrid σ copy) :
    Copies t y.toGrid σ (copyRules.V link t y copy) fun z => z.toGrid = t ∧ IsCopy link σ y z := by
  have own := M.own G.grid.axes.1
  have sub {A B} (h : Instead t (Grid.drawn.V y.toGrid) A B) (s : A ⊆ Grid.axes.V y.toGrid) : B ⊆ Grid.axes.V t :=
    fun v m => (own v).2 (((h v).1 m).imp_right (And.imp_left fun k => s k))
  refine (Copies.mapM (S := CopiedRule t y.toGrid σ) fun a m => ?_).bind fun rules p =>
    (Copies.mapM (S := CopiedWhole t y.toGrid σ) fun a m => ?_).bind fun wholes q => .pure ⟨rfl, M, p, q, rfl⟩
  · have g := G.rules a m; have s := I a (mem_append_left _ m); have u := g.axes.2.1.unmasked.bare
    have i := M.instead (place := Grid.drawn.V y.toGrid) (A := a.axes); rw [u] at i
    refine (Copies.mapM fun x k => M.copyTerm C M.stands (g.terms x k) i fun v a b => ?_).bind fun terms h => .pure ?_
    · obtain ⟨f, c, d⟩ := mem_variablesOf.1 a
      refine g.free x k f c v d (G.grid.axes.2.1 v ?_).1
      have := @shared_sub _ y.toGrid v; have := @diff_subset _ _ _ (Grid.place.V y.toGrid) (Grid.shared.V y.toGrid) v
      simp only [Grid.axes.V, Grid.drawn.V, M.shared, M.same.1, mem_append, mem_cons] at *; tauto
    refine ⟨⟨(sum_copied h).1, ?_, sub i s, fun v k => (i v).2 (.inl k)⟩, (sum_copied h).2⟩
    have n := M.nodup; rw [Grid.axes.V, append_assoc] at n
    rw [M.copiedAxes, u]
    refine nodup_append.2 ⟨n.of_append_left, g.axes.1.filter _, fun v a w b e => disjoint_of_nodup_append n a ?_⟩
    have := s (mem_filter.1 b).1; have := of_decide_eq_true (mem_filter.1 b).2
    have := @mem_diff_of_mem _ _ _ w (Grid.place.V y.toGrid) (Grid.shared.V y.toGrid)
    simp only [Grid.axes.V, Grid.drawn.V, M.shared, M.same, e, mem_append, mem_cons] at *; tauto
  · exact (C _ a.1 M.stands (((G.wholes a m).terms _ (.head _)).atoms _ (.head _))).bind fun b c => .need fun e =>
      .pure ⟨⟨rfl, of_decide_eq_true e⟩, sub c.axes (I _ (mem_append_right _ (mem_map_of_mem m))), c⟩
/-- The first planes of z's entry are bits that keep y's entry constraints. -/
def Ruled.V.narrowAt (z y : Ruled.V) (θ : Tabs 𝔽) (η : Place) : Prop := (∀ k < y.toGrid.table.width, Bit (z.toGrid.at θ η k)) ∧
  ∀ rule ∈ y.toGrid.table.rules, ruleAt rule y.toGrid.table.width (z.toGrid.at θ η) = 0
/-- What the descent shows of z. -/
def Ruled.V.Met (z : Ruled.V) (θ : Tabs 𝔽) (honest : Bool) (η : Place) : Prop :=
  (∀ a ∈ z.rules, a.val θ η = 0) ∧ ∀ q ∈ z.wholes, Small (2 ^ if honest then q.2 else q.1.bound) ((q.1 : Tensor.V).val θ η)
/-- Beside the other tables of θ, only ρ's entries meet y's constraints. -/
def Ruled.V.Forced (y : Ruled.V) (θ ρ : Tabs 𝔽) : Prop := ∀ T ξ, InRange ξ → y.toGrid.live ξ → y.AtPlace (update θ y.id T) false ξ →
  ∀ k < y.toGrid.table.width, y.toGrid.at (update θ y.id T) ξ k = y.toGrid.at ρ ξ k
namespace IsCopy
variable (C : IsCopy link σ y z) (G : y.Good) (r : InRange η) (l : z.toGrid.live η)
include C G
theorem off : ∀ v ∈ Grid.axes.V z.toGrid, moved σ y.toGrid z.toGrid η v = η v := fun v m => by
  have : v ∉ Grid.drawn.V y.toGrid := fun k => ((C.moves.own G.grid.axes.1 v).1 m).elim (C.moves.stands.apart v k) (·.2 k)
  exact assign_zip_off this
include r l
omit G in
theorem beside (s : Seen z.toGrid y.toGrid σ θ θ' (z.toGrid.seat.map η)) :
    Beside z.toGrid y.toGrid σ (Grid.drawn.V y.toGrid) θ θ' (moved σ y.toGrid z.toGrid η) :=
  let ⟨a, b, c⟩ := C.moves.moved r; ⟨a, b ▸ s, c, b ▸ (C.moves.alive η r).1.1 l⟩
omit G in
theorem live : y.toGrid.live (moved σ y.toGrid z.toGrid η) :=
  let ⟨a, b, _⟩ := C.moves.moved r; (C.moves.alive _ a).2.2 (b ▸ (C.moves.alive η r).1.1 l)
theorem bits (s : Seen z.toGrid y.toGrid σ θ θ' (z.toGrid.seat.map η)) :
    ∀ k < y.toGrid.table.width, z.toGrid.at θ η k = y.toGrid.at θ' (moved σ y.toGrid z.toGrid η) k := fun k lt => by
  rw [← at_congr (C.off G) rfl]; exact (C.moves.bits (C.beside r l s)).1 k lt
/-- **Transport.** -/
theorem at_iff (s : Seen z.toGrid y.toGrid σ θ θ' (z.toGrid.seat.map η)) : (z.narrowAt y θ η ∧ z.Met θ honest η) ↔ y.At θ' honest (moved σ y.toGrid z.toGrid η) := by
  have B := C.beside r l s; have b := C.bits G r l s
  have all {α} {R : α → α → Prop} {P Q : α → Prop} {l m} (h : Forall₂ R l m) (k : ∀ a b, R a b → (Q b ↔ P a)) : (∀ b ∈ m, Q b) ↔ ∀ a ∈ l, P a := by
    induction h with | nil => simp | cons p _ ih => simp only [forall_mem_cons, ih, k _ _ p]
  have form (f : Form) : f.at y.toGrid.table.width (z.toGrid.at θ η) = f.at y.toGrid.table.width (y.toGrid.at θ' (moved σ y.toGrid z.toGrid η)) :=
    congrArg (· + _) (Finset.sum_congr rfl fun k m => by rw [b k (Finset.mem_range.1 m)])
  have rules := all (Q := (·.val θ η = 0)) (P := (·.val θ' (moved σ y.toGrid z.toGrid η) = 0)) C.rules fun a b h => by
    rw [← h.2 _ _ _ B]; simp only [Tensor.V.val, sumVal_eq]
    rw [map_congr_left fun x _ => reads_val _ _ fun v m => C.off G v (h.1.2.2.1 m.2)]
  have wholes := all (Q := fun q => Small (2 ^ if honest then q.2 else q.1.bound) ((q.1 : Tensor.V).val θ η))
    (P := fun q => Small (2 ^ if honest then q.2 else q.1.bound) ((q.1 : Tensor.V).val θ' (moved σ y.toGrid z.toGrid η))) C.wholes fun a b h => by
    rw [val_atom, val_atom, h.1.1, Atom.V.bound, Atom.V.bound, h.1.2, ← h.2.2.val _ _ _ B, map_congr_left fun v m => C.off G v (h.2.1 m)]
  exact ⟨fun h => ⟨fun k lt => b k lt ▸ h.1.1 k lt, by simpa only [ruleAt, form] using h.1.2, rules.1 h.2.1, wholes.1 h.2.2⟩,
    fun h => ⟨⟨fun k lt => b k lt ▸ h.1 k lt, by simpa only [ruleAt, form] using h.2⟩, rules.2 h.3, wholes.2 h.4⟩⟩
omit r l in
theorem exists_seen (θ x) : ∃ T, Seen z.toGrid y.toGrid σ θ (update θ y.id T) x := by
  let P (ξ : Place) k c := ∃ ζ, z.toGrid.seat.map ζ = x ∧ (∀ v ∈ Grid.axes.V y.toGrid, ξ v = ζ v) ∧ c = z.toGrid.at θ ζ k
  refine ⟨y.toGrid.fill P, fun i n => (update_of_ne n ..).symm, fun ξ r a _ k lt => ?_⟩
  obtain ⟨_, -, u, ζ, b, c, d⟩ := fill_at G.grid (P := P) (update_self _ _ θ) r lt ⟨ξ, a, fun _ _ => rfl, rfl⟩
  exact (congrFun (at_congr (fun v m => ((C.moves.own G.grid.axes.1 v).1 m).elim (map_inj_left.1 (a.trans b.symm) v)
    fun m => (u v m.1).trans (c v m.1)) rfl) k).trans d.symm
/-- **Soundness**: if ρ has the only setting beside θ, the copy has its entries. -/
theorem forced {ρ} (one : y.Forced θ ρ) (h : ∀ ξ, InRange ξ → z.toGrid.live ξ → z.narrowAt y θ ξ ∧ z.Met θ false ξ) :
    ∀ k < y.toGrid.table.width, z.toGrid.at θ η k = y.toGrid.at ρ (moved σ y.toGrid z.toGrid η) k := fun k lt => by
  obtain ⟨T, s⟩ := C.exists_seen G θ (z.toGrid.seat.map η)
  rw [C.bits G r l s k lt, one T _ (C.beside r l s).range (C.live r l) (fun ξ m _ => ?_) k lt]
  let ζ v := if v ∈ y.toGrid.slots ++ y.toGrid.lanes then ξ v else η v
  have q : InRange ζ := fun v p => by unfold ζ; split; exacts [m.1 v p, r v p]
  have n := C.moves.nodup; rw [Grid.axes.V, append_assoc, C.moves.same.2.1, C.moves.same.2.2] at n
  have e : z.toGrid.seat.map ζ = z.toGrid.seat.map η := map_congr_left fun v a => if_neg (disjoint_of_nodup_append n a)
  have lit := (C.moves.alive ζ q).1.2 (e ▸ (C.moves.alive η r).1.1 l)
  have x : moved σ y.toGrid z.toGrid ζ = ξ := funext fun v => by
    by_cases c : v ∈ y.toGrid.slots ++ y.toGrid.lanes
    · rw [C.off G v (by rw [Grid.axes.V, append_assoc, C.moves.same.2.1, C.moves.same.2.2]; exact mem_append_right _ c)]; exact if_pos c
    · rw [m.2 v c, moved, moved, e, assign, assign, show ζ v = η v from if_neg c]
  exact x ▸ (C.at_iff G q lit (e ▸ s)).1 (h ζ q lit)
/-- **Completeness**: a true copy keeps its constraints. -/
theorem kept (h : ∀ ξ, InRange ξ → y.toGrid.live ξ → y.At θ honest ξ)
    (copy : ∀ ξ, InRange ξ → z.toGrid.live ξ → ∀ k < y.toGrid.table.width, z.toGrid.at θ ξ k = y.toGrid.at θ (moved σ y.toGrid z.toGrid ξ) k) :
    z.narrowAt y θ η ∧ z.Met θ honest η := by
  have s : Seen z.toGrid y.toGrid σ θ θ (z.toGrid.seat.map η) := ⟨fun _ _ => rfl, fun ξ q a b k lt => by
    have : moved σ y.toGrid z.toGrid ξ = ξ := funext fun v => by
      rw [moved, a, ← b]
      exact (em _).elim assign_zip_map assign_zip_off
    simpa only [this, Grid.V.at] using copy ξ q ((C.moves.alive ξ q).1.2 (a ▸ (C.moves.alive η r).1.1 l)) k lt⟩
  exact (C.at_iff G r l s).2 (h _ (C.beside r l s).range (C.live r l))
end IsCopy
end Readable
