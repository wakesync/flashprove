-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The states of a stage with houses are kept by steps between its steps, and without houses they are the usual ones. -/
import Mixed.Lodged
import Direct.RunStage
import Direct.StageBare
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand
variable [Setting] [Unclassed] {σ : Sides} {l : Lodging.V} {d : Descent.V} {γ γ' : Ghost} {w w' : All} {r : F} {x : Stage.V}
local notation "c" => cardCount
theorem _root_.Readable.Lodging.V.Keys.congr {μ μ' u s s'} (h : l.Keys σ μ u s) (k : ∀ key, s.Fixed key → s'.Fixed key ∧
    (Even key ∨ key ∈ (l.b :: l.s :: l.veiled.toList).map (·.key) → μ' key = μ key)) : l.Keys σ μ' u s' := by
  have own {x : SecretV} {shape v} (m : x ∈ l.b :: l.s :: l.veiled.toList) (a : x.Own s shape) (b : Boxed μ x v) : x.Own s' shape ∧ Boxed μ' x v :=
    ⟨a.imp_right (.imp_left fun f => (k _ f).1), by simpa only [Boxed, (k _ a.2.1).2 (.inr (List.mem_map_of_mem m))] using b⟩
  refine ⟨h.unhoused, fun e => (h.b e).imp fun _ a => ⟨a.1, own (.head _) a.2.1 a.2.2⟩, fun e => own (by simp) (h.sides e).1 (h.sides e).2, h.onU, ?_⟩
  have := h.veiled; revert this own; cases l.veiled; · exact fun _ => id
  rintro own ⟨a, b, ⟨e, f⟩, g⟩
  have : l.veil σ u μ' = l.veil σ u μ := by simp only [Lodging.V.veil, SecretV.at, (k _ f).2 (.inl e)]
  exact ⟨a, (own (by simp) b g).1, ⟨e, (k _ f).1⟩, this ▸ (own (by simp) b g).2⟩
theorem _root_.Readable.Lodging.V.Keys.keeps {μ μ' u s s'} (h : l.Keys σ μ u s) (k : Keeps μ s μ' s') : l.Keys σ μ' u s' :=
  h.congr fun key f => (k key f).imp_right fun e _ => e
theorem Refers.later {X} (h : Refers σ γ w X) (low : w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2) (ref : γ'.ref = γ.ref) (base : γ.base ⊆ γ'.base) : Refers σ γ' w' X := by
  rw [Refers, ref]; refine ⟨h.1, fun y m => ?_⟩
  obtain ⟨a, b, e⟩ := h.2 y m
  refine ⟨base a, low.refers b fun u => ?_, ?_⟩ <;> split at e
  exacts [e.2.2, by simp [e] at u, (if_pos ‹_›).mpr (e.imp_right (.imp_right fun v => (low.hashed _ v).1)), (if_neg ‹_›).mpr e]
theorem LodgedIn.later (h : LodgedIn σ l γ w) (fine : γ.Fine w) (k : γ.Later w γ' w') : LodgedIn σ l γ' w' := by
  obtain ⟨_, last⟩ := k.last; obtain ⟨before, copies, syndromes, -⟩ := k.riders; obtain ⟨-, ref, base, -⟩ := k.same
  refine ⟨before ▸ h.keys.keeps k.low.keeps, fun C m => ?_, h.once, h.apart.imp_right fun a y m => ?_⟩
  · obtain ⟨X, z, a, b, e⟩ := h.houses C m
    exact ⟨X, z, copies ▸ a, last ▸ { b with each := b.each.imp fun _ => .imp_right (.imp_right (.imp_left (.imp fun _ _ u => { u with }))) },
      e.later k.low ref base.ge⟩
  · rw [base, copies, syndromes]; exact (a y m).imp_right (.imp_left (·.trans_le k.low.count))
theorem Lodges.mono {n n'} (h : Lodges l x n) (le : n ≤ n') : Lodges l x n' :=
  { h with apart := h.apart.imp_right fun a y m => (a y m).imp_left (·.trans_le le) }
theorem Lodges.inner {n} (h : Lodges l x n) : x.decoded (γ.inner l) w = x.decoded γ w ∧ (x.Near (γ.inner l) w ↔ x.Near γ w) := by
  have : x.layout.laid (γ.inner l).ref = x.layout.laid γ.ref := by
    funext _ _ _ _ _; refine congrArg List.sum (List.map_congr_left (List.forall_mem_map.2 fun t m => ?_))
    have : (γ.inner l).ref t.slab.id = γ.ref t.slab.id := if_neg fun ⟨y, u, e⟩ => (h.apart.2 y u).2.2 t m e.symm
    simp only [Slab.entry, this]
  unfold Stage.V.decoded Stage.V.Near; rw [this]; exact ⟨rfl, .rfl⟩
theorem Ghost.Fine.inner (h : γ.Fine w) : (γ.inner l).Fine w := { h with
  onU := by have := h.onU; revert this; cases w.1.onU; exacts [id, .imp fun _ => .imp fun _ u => { u with }] }
theorem Housing.later (h : Housing σ l x γ w) (low : w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2) (same : γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base)
    (before : w'.1.before = w.1.before) : Housing σ l x γ' w' :=
  ⟨h.toLodges.mono low.count, before ▸ h.keys.keeps low.keeps, same.1 ▸ h.lodges, fun X m u => (h.refers X m u).later low same.2.1 same.2.2.ge⟩
theorem Within.laterIn {n} (h : Within x (γ.inner l) w) (g : Lodges l x n) (fine : γ.Fine w) (low : w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2)
    (same : γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base) :
    Within x (γ'.inner l) w' ∧ x.decoded γ' w' = x.decoded γ w ∧ (x.Near γ' w' ↔ x.Near γ w) := by
  simpa only [g.inner] using h.later (γ' := γ'.inner l) fine.inner low ⟨same.1, by simp only [Ghost.inner, same], same.2.2⟩
theorem BegunIn.later (h : BegunIn σ l x γ w) (fine : γ.Fine w) (k : γ.Later w γ' w') : BegunIn σ l x γ' w' := by
  have same := And.intro k.same.1 (And.intro k.same.2.1 k.same.2.2.1)
  obtain ⟨a, decoded, -⟩ := h.within.laterIn h.toLodges fine k.low same
  refine ⟨h.toHousing.later k.low same k.riders.1, a, decoded ▸ h.chain, ?_, h.printed⟩
  rw [k.same.1, k.same.2.2.2]; exact h.print.imp fun _ => .imp_right (·.later k.low.hashed)
theorem RootedIn.later {y} (h : RootedIn σ l x γ w y) (fine : γ.Fine w) (k : γ.Later w γ' w') (closed : w'.1.onU = none) : RootedIn σ l x γ' w' y := by
  have same := And.intro k.same.1 (And.intro k.same.2.1 k.same.2.2.1)
  obtain ⟨a, decoded, near⟩ := h.within.laterIn h.toLodges fine k.low same
  have box {G : SecretV} {v} (m : w.2.s.Fixed G.key) (b : Boxed γ.μ G v) : Boxed γ'.μ G v := by simpa only [Boxed, (k.low.keeps _ m).2] using b
  refine ⟨h.toHousing.later k.low same k.riders.1, a, ⟨closed, h.closed.2⟩, h.chain, h.owed, ?_, ?_, ?_⟩ <;> rw [decoded]
  · refine h.grams.imp fun t _ ⟨G, more, e, ⟨m, s, b⟩, u⟩ => ⟨G, more, e, ⟨(k.low.keeps _ m).1, s, box m b⟩, ?_⟩
    revert u; cases l.houses.find? _; exacts [id, .imp fun _ _ ⟨m, s, b⟩ => ⟨(k.low.keeps _ m).1, s, box m b⟩]
  · exact h.chained.imp fun _ _ ⟨m, s, b⟩ => ⟨(k.low.keeps _ m).1, s, box m b⟩
  · rw [near, k.same.2.2.2]; exact h.pays
theorem LodgedIn.grow (h : LodgedIn σ l γ w) {N : Set ℕ} (n : ∀ i ∈ N, w.2.s.count ≤ i) : LodgedIn σ l (γ.grow N) w := { h with
  houses C m := (h.houses C m).imp fun _ => .imp fun _ => .imp_right (.imp_right fun e => e.later .refl rfl Set.subset_union_left)
  apart := h.apart.imp_right fun a y m => ⟨(a y m).1.union fun u => (a y m).2.1.not_ge (n _ u), (a y m).2⟩ }
theorem inner_none (none : l.houses = []) : γ.inner l = γ := by simp [Ghost.inner, Lodging.V.Has, Lodging.V.all, none]
theorem returned_none (none : l.houses = []) (S : Stages.V) : l.returned S = S.copies.filter (·.source.isSome) := by simp [Lodging.V.returned, none]
theorem begunIn_iff (keys : l.Keys σ γ.μ w.1.before.u w.2.s) (none : l.houses = []) : BegunIn σ l x γ w ↔ Begun x γ w ∧ x.plain = .none := by
  have clean : x.CleanIn σ l γ.θ ↔ x.Clean γ.θ := by simp [Stage.V.CleanIn, none]
  have has i : ¬l.Has i := by simp [Lodging.V.Has, Lodging.V.all, none]
  exact ⟨fun h => ⟨⟨inner_none (γ := γ) none ▸ h.within, h.chain, by simpa only [clean] using h.print, by simpa only [has, or_false] using h.printed⟩, h.plain⟩,
    fun ⟨h, p⟩ => ⟨⟨⟨by simp [none], by simp [Lodging.V.all, none], p, by simp [none]⟩, keys, by simp [none], by simp [none]⟩,
      (inner_none none).symm ▸ h.toWithin, h.chain, by simpa only [clean] using h.print, fun f m y u => .inl (h.printed f m y u)⟩⟩
theorem isBy_iff {k : Copy.V} {q : Queries.V} {θ θ₀}
    (h : ∀ d ∈ k.queried, d.count = d.table.toTable.J1 * d.table.toTable.J2 * ceilDiv d.table.toTable.A q.g) : k.IsBy q θ θ₀ ↔ k.Is q θ θ₀ :=
  forall₂_congr fun d m => forall₄_congr fun _ a _ b => by
    rw [h d m, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.zero_lt_of_lt a) (Nat.zero_lt_of_lt b))]; rfl
theorem _root_.Readable.Copy.V.Of.isBy {k : Copy.V} {q : Queries.V} {tables stage θ θ₀} (h : k.Of tables q.g stage) : k.IsBy q θ θ₀ ↔ k.Is q θ θ₀ :=
  isBy_iff fun _ m => (Of.mem h m).2.2.1
end Readable.Direct
