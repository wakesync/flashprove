-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The last steps over G. -/
import Third.Switched
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct.Thd
open KL hiding State Third
open Finset Readable.Chain Thd.Chain Thd.Sumcheck
inherit_structureT Switch
twinT lastOfG
variable [Setting]
local notation "c" => Setting.parameters.cards
/-- The pool is a piece. -/
def _root_.Readable.Chain.Third.V.Pooled (G : Third.V) : Prop := ∃ id A, G.poolTable = pairsTable id "pool" A ∧ G.masks = c * (32 * A)
/-- What the masks mean. -/
def _root_.Readable.Chain.Third.V.ρ (G : Third.V) : Load Values := ((Table.asHashed.V G.poolTable).pool · G.masks)
def worthAll (l : List Switched.V) (w : ℕ → Gf) : Load := fun θ => (l.map (·.worth θ w)).sum
/-- What the switch needs, and the end of G's claim. -/
structure Ends (G : Third.V) (terms : List Switched.V) (x : Switch.V) (t : State) : Prop where
  (few : x.groups.length ≤ 2) (short : x.phi.Short ∧ ∀ y ∈ x.groups, y.2.Short)
  (tables : x.tables ⊆ Table.asHashed.V G.poolTable :: terms.map (·.table)) (worth : ∀ G' ρ, (t.park G').worth ρ = x.phi.at [])
theorem pool_sum {G : Third.V} {W : ArrV} (pooled : G.Pooled) (shape : W.shape = [G.masks]) (θ) : let t := G.poolTable
    ∑ card ∈ range c, ∑ j ∈ range t.A, ∑ k ∈ range 32, W.stored [32 * (t.A * card + j) + k] * (Table.asHashed.V t).pair θ card (32 * j + k) =
      ∑ i ∈ range G.masks, W [i] * G.ρ θ [i] := by
  obtain ⟨id, A, table, masks⟩ := pooled
  have : (Table.asHashed.V G.poolTable).pairs = A * 32 := by simp [table, hashed_piece, Hashed.pairs, Hashed.slices, mul_comm]
  rw [mul_comm 32] at masks; simp only [masks, sum_range_mul, show G.poolTable.A = A by rw [table]; rfl]
  refine sum_congr rfl fun card u => sum_congr rfl fun j v => sum_congr rfl fun k z => ?_
  rw [mem_range] at u v z
  have lt : 32 * j + k < A * 32 := by omega
  have all : A * 32 * card + (32 * j + k) < G.masks := by rw [masks]; nlinarith
  rw [show 32 * (A * card + j) + k = A * 32 * card + (32 * j + k) by ring, Third.V.ρ, Hashed.pool, if_pos (.cons all .nil), this]
  simp [ArrV.stored, clip, shape, tops, Nat.le_sub_one_of_lt all, Nat.mul_add_div lt.pos, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
theorem goes_lastOfG [Walk] [Judge] {Φ : Deck} {P w elements byBits} {onBit : ArrV} {r : Load} (pooled : Φ.G.Pooled) (ρ : Φ.ρ = Φ.G.ρ)
    (h : Φ.I P w fun θ => r θ + worthAll elements unitG θ + worthAll byBits (onBit [·]) θ) : go (lastOfG.V elements byBits onBit) w fun x w' =>
      Ends Φ.G (elements ++ byBits) x (Walk.s w') ∧ Φ.I P w' fun θ => r θ + x.worth θ - x.phi.at [] := by
  obtain ⟨fine, used, e⟩ := Φ.state h; obtain ⟨id, A, table, masks⟩ := pooled
  refine Walk.bind (Walk.pure (Walk.bind (Walk.get ?_))); rw [e]
  refine Walk.then (Φ.gains _ (wp_mono (wp_weightsOn fine) fun _ _ q => ⟨And.intro q.1 q.2.2.2, q.2.1⟩) h) fun W w ⟨⟨shape, val⟩, h⟩ =>
    Walk.bind (Walk.pure (Walk.then (Deck.gives (gives_switched rfl) h) fun y w ⟨⟨a, _, worth⟩, h⟩ => Walk.bind (Walk.pure
    (Walk.then (Φ.gains (Q := fun _ s => s.terms = 0) (fun _ => 0) (fun _ _ k => holds_ite fun z => k _ _ ⟨z, .refl (Φ.state h).1⟩) h) fun _ w ⟨gone, h⟩ =>
    Walk.bind (Walk.pure (Walk.bind (Walk.pure (Walk.then (Φ.gains (Q := fun y s => y = number s.known ∧ s.terms = 0) (fun _ => 0)
      (fun _ _ k => k _ _ ⟨⟨rfl, gone⟩, .refl (Φ.state h).1⟩) h) ?_))))))))
  rintro _ w ⟨⟨rfl, gone⟩, h⟩
  refine Walk.pure ⟨⟨le_rfl, ⟨stored_short, by simp [stored_short]⟩, by simp +contextual [Switch.V.tables, a, List.subset_def, or_imp],
    fun _ _ => by simp [Third.V.worth, State.park, gone, number, stored_at (a := ⟨[], _⟩) .nil]⟩, Deck.congr h fun θ => ?_⟩
  have unit n (u : n < 128) : (ArrV.stored ⟨[128], onFirst fun b => onNone (Gf.T ^ b - (if b = 127 then 1 else 0) * Gf.T ^ 127)⟩) [n] = unitG n :=
    (held_one _ u).trans (by unfold unitG; split_ifs <;> first | omega | simp [*])
  simp only [Switch.V.worth, onBitsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [onBits_group (w := unitG) fun n u b v => (stored_at (.cons u (.cons v .nil))).trans (congrArg₂ (· * ·) (unit n u) (unit b v)),
    onBits_group (w := (onBit [·])) fun n u b v => (stored_at (.cons u (.cons v .nil))).trans (congrArg (· * _) (unit n u))]
  have := ((worth θ unitG).trans (pool_sum ⟨id, A, table, masks⟩ shape θ)).trans (val _).symm
  replace this := this.trans (congrArg _ (funext fun l => ite_eq_left_iff.2 fun u => (if_neg u).symm))
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, this, ρ, worthAll, pow_one, Pi.zero_apply]
  ring
end Readable.Direct.Thd
