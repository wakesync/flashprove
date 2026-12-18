-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What an opening's sum-check leaves of riders. -/
import Floats.Rides
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
open Sumcheck
variable {k : List CoinV} {G : Ride → Prop}
def leftOf (x : Ride × Reduced.V) : Load := fun θ μ => x.2.owed x.1.summand fun _ => x.1.operand θ μ
/-- The weights are those at the point k. -/
def EndsAt (k : List CoinV) (x : Ride × Reduced.V) : Prop := let z := Summand.placed.V x.1.summand k.length
  ∀ a < z.dims.length, ∀ i < z.dims[a]!.size, Reduced.eq.V x.2 a i = z.weight (pointOf k) a i
theorem owing_alike {x y : Ride × Reduced.V} (a : x.1.Plain) (b : y.1.Plain) (u : EndsAt k x) (v : EndsAt k y) (some : Rider.frame.V x.1 ≠ [])
    (e : Rider.frame.V y.1 = Rider.frame.V x.1) (θ μ) : leftOf y θ μ = leftOf (x.1, { x.2 with coefs := y.2.coefs }) θ μ := by
  obtain ⟨⟨s, t | _⟩, r⟩ := x; swap; · exact (some rfl).elim
  obtain ⟨⟨s', t' | _⟩, r'⟩ := y; swap; · cases e
  obtain ⟨-, a₁, -, a⟩ := a; obtain ⟨a₂, a₃, a₄⟩ := a _ rfl; obtain ⟨-, b₁, -, b⟩ := b; obtain ⟨b₂, b₃, b₄⟩ := b _ rfl
  change [_, _, _, _, _] = [_, _, _, _, _] at e; simp only [List.cons.injEq] at e; dsimp only at *
  simp only [e, ← a₃] at b₃
  have same a (p : a < 6) i (q : i < s.dims[a]!.size) : Reduced.eq.V r' a i = Reduced.eq.V r a i := by
    have len : a < (Summand.placed.V s k.length).dims.length := by simpa [Summand.placed.V, a₂, a₃, stacked] using p
    have size : i < (Summand.placed.V s k.length).dims[a]!.size := by
      revert q; cases a <;> simp [Summand.placed.V, a₂, a₃, stacked]
    rw [u a len i size]; simp only [EndsAt, Summand.placed.V, a₂, b₂, b₃, if_true] at v len size ⊢
    rw [v a len i size]; simp only [Summand.V.weight, a₁, b₁]; rfl
  simp only [leftOf, Reduced.V.owed, a₄, b₄, Summand.V.under, Summand.V.sizes, b₃, Ride.operand, Slab.entry, Table.V.slab, e]
  simp only [List.length_singleton, sum_range_one, List.getElem!_cons_zero]
  refine congrArg₂ (· * ·) rfl (overAll_congr fun l m => congrArg _ ?_)
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, ⟨⟩⟩⟩⟩⟩⟩⟩ := m
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.zipWith_cons_cons, same _ (by decide) _ a,
    same _ (by decide) _ b, same _ (by decide) _ d, same _ (by decide) _ e, same _ (by decide) _ f, same _ (by decide) _ g]; rfl
theorem owing_joined (plain : ∀ y, G y → y.Plain) : ∀ l : List (Ride × Reduced.V), (∀ x ∈ l, G x.1 ∧ EndsAt k x) → let m := l.foldr joinRider.V []
    (∀ x ∈ m, G x.1 ∧ EndsAt k x) ∧ ∀ θ μ, (m.map (leftOf · θ μ)).sum = (l.map (leftOf · θ μ)).sum
  | [], _ => ⟨nofun, fun _ _ => rfl⟩
  | x :: l, h => by
    obtain ⟨a, b⟩ := owing_joined plain l fun y m => h y (.tail _ m)
    have p := h x (.head _)
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, ← b]; generalize l.foldr joinRider.V [] = m at *
    simp only [joinRider.V, List.partition_eq_filter_filter]
    refine ⟨List.forall_mem_cons.2 ⟨p, fun y u => a y (List.mem_of_mem_filter u)⟩, fun θ μ => ?_⟩
    rw [← ((List.filter_append_perm (fun y => Rider.frame.V x.1 ≠ [] ∧ Rider.frame.V y.1 = Rider.frame.V x.1) m).map _).sum_eq, List.map_append,
      List.sum_append, List.map_congr_left fun y u => let ⟨v, e⟩ := List.mem_filter.1 u; let ⟨e, e'⟩ := of_decide_eq_true e
        owing_alike (plain _ p.1) (plain _ (a y v).1) p.2 (a y v).2 e e' θ μ, ← add_assoc]
    refine congrArg₂ (· + ·) ?_ rfl
    simp [leftOf, Reduced.V.owed, (plain _ p.1).2.2.1, Reduced.coef.V, add_mul, ← List.sum_map_mul_right]
    rfl
variable [Judge] [Walk] {Φ : Vault} {d : Descent.V}
/-- **All riders**, if each is plain and its own rest takes what is left of it. -/
theorem adds_restAll {riders : List Ride} {left} (moved : Moved (riders.map (·.summand)) k left)
    (each : ∀ y ∈ riders, y.Plain ∧ ∀ r, Φ.Adds (Rider.rest.V y r) d (leftOf (y, r))) :
    Φ.Adds (restAll.V riders left) d fun θ μ => ((riders.zip left).map (leftOf · θ μ)).sum := fun P w r h => by
  obtain ⟨a, b⟩ := owing_joined (k := k) (fun y m => (each y m).1) (riders.zip left) fun x m => ⟨(List.of_mem_zip m).1, fun a p =>
    (((List.forall₂_iff_zip.1 (List.forall₂_map_left_iff.1 moved.left)).2 m).1.weights a p).2⟩
  simp only [← b] at h; unfold restAll.V; generalize (riders.zip left).foldr joinRider.V [] = m at *
  refine (Goes.forM (fun done d' w => d' = d ∧ Φ.I P w fun θ μ => r θ μ + (m.map (leftOf · θ μ)).sum - (done.map (leftOf · θ μ)).sum)
    ⟨rfl, Vault.congr h (by simp)⟩ ?_).mono fun _ _ _ q => ⟨q.1, trivial, Vault.congr q.2 (by simp)⟩
  rintro done y rest _ w e ⟨rfl, u⟩
  exact ((each _ (a y (by simp [e])).1).2 y.2 P w _ (Vault.congr u fun _ _ => sub_add_cancel ..)).mono fun _ _ _ q =>
    ⟨q.1, Vault.congr q.2.2 fun _ _ => by simp; ring⟩
end Readable.Direct
