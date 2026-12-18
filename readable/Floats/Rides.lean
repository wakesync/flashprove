-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims with advised weights, made at once or riding an opening. -/
import Floats.Vault
import Direct.StackMath
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
theorem sum_behind (s t u : Finset ℕ) (f : ℕ → ℕ → ℕ → F) : ∑ a ∈ s, ∑ b ∈ t, ∑ e ∈ u, f a b e = ∑ b ∈ t, ∑ e ∈ u, ∑ a ∈ s, f a b e :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
def onTable' (t : Table.V) (a : Values) (b : ℕ → ℕ → F) (θ : Tabs F) : F := overAll [c, t.J1, t.J2, Table.rows.V t] fun i =>
  ∑ p ∈ range t.A, ∑ lane ∈ range 32, a i * b p lane * t.slab.entry θ i[0]! i[1]! p i[2]! i[3]! lane
theorem onTable_read {t : Table.V} {a b θ} : overAll [c, t.J1, t.J2, Table.rows.V t] (fun i => a i * t.slab.read c b θ i) = onTable' t a b θ :=
  overAll_congr fun l m => by
    rw [show t.slab.read c b θ l = _ from clip_inside m]
    obtain _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨-, ⟨⟩⟩⟩⟩⟩ := m
    simp only [mul_sum, mul_assoc]; rfl
def onWeights' (w : Readable.Weighed) (onLimb : Option ArrV) (n m : ℕ) (a b : Values) (θ : Tabs F) : F :=
  ∑ card ∈ range c, ∑ i ∈ range n, ∑ j ∈ range m, a [card, i] * b [j] * limbed onLimb (θ w.commitment) w.part (m * (n * card + i) + j)
theorem sum_numbers (l : List Number) (μ) (f : ℕ → ℕ → F) : ∑ card ∈ range c, ∑ i ∈ range (8 * l.length), f card i * l[i / 8]?.elim 0 (·.at μ [card, i % 8]) =
    (l.zipIdx.map fun y => ∑ card ∈ range c, ∑ k ∈ range 8, f card (8 * y.2 + k) * y.1.at μ [card, k]).sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    simp only [List.length_append, List.length_singleton, mul_add, mul_one, sum_range_add, sum_add_distrib, List.zipIdx_append, List.map_append,
      List.sum_append, ← ih]
    congr 1
    · refine sum_congr rfl fun _ _ => sum_congr rfl fun i m => ?_; rw [List.getElem?_append_left (by have := mem_range.1 m; omega)]
    · simp only [List.zipIdx_singleton, List.map_singleton, List.sum_singleton, zero_add]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun i m => ?_
      have := mem_range.1 m; rw [show (8 * l.length + i) / 8 = l.length by omega, show (8 * l.length + i) % 8 = i by omega]; simp
variable {named : List Number} {ids : List ℕ}
section
variable [Judge] [Walk] {Φ : Vault} {d : Descent.V}
theorem adds_claimRows {w : Readable.Weighed} {a b : ArrV} {l n m} (takes : Φ.Takes d) (ha : a.shape = [c, n]) (hb : b.shape = [m]) :
    Φ.Adds (claimRows.V w.commitment w.part a b l) d fun θ _ => onWeights' w l n m a b θ := fun P u r h => by
  refine .bind (.get ?_)
  cases e : d.commitments[w.commitment]? with
  | none => exact .fail
  | some q => exact .lift (Walk.mono (takes _ q e _ _ _ _ _ _ _ _ _ ha hb h) fun _ _ k => ⟨rfl, trivial, Vault.congr k fun _ _ => add_zero _⟩)
theorem adds_rows {t m u a} (kind : m = lateRows.V t u ∨ ∃ p q, m = rowValues.V t p q ∧ u = (p · * q ·)) (opens : Φ.Opens t.id) :
    Φ.Adds (StateT.lift m >>= fun z => StateT.lift (fromP (V.claim z (fun y => overAll [c, t.J1, t.J2, Table.rows.V t] fun i => a i * y i) 1)))
      d fun θ _ => onTable' t a u θ := fun P _ r h =>
  .bind (.lift (Walk.mono (Φ.rows kind opens (Lin.overAll fun l => .left _ (.at l .id)) (Vault.congr h fun _ _ => by rw [onTable_read])) fun _ _ k =>
    .lift (Walk.mono k fun _ _ k => ⟨rfl, trivial, Vault.congr k fun _ _ => add_zero _⟩)))
theorem Vault.Turns.congr {β} {m : FV β} {x x' y Q} (h : Φ.Turns m d x y Q) (e : ∀ θ μ, x θ μ = x' θ μ) : Φ.Turns m d x' y Q := funext₂ e ▸ h
/-- m takes x into the claim, but for riders. -/
abbrev Vault.Rides (Φ : Vault) (named : List Number) (ids : List ℕ) (m : FV (List Ride)) (d : Descent.V) (x : Load) : Prop :=
  Φ.Turns m d x riding fun l => ∀ y ∈ l, y.Fine named ids
theorem rides_none {m x} (h : Φ.Adds m d x) : Φ.Rides named ids (m >>= fun _ => pure []) d x :=
  fun P w r k => (h P w r k).then fun _ _ _ q => .pure ⟨q.1, List.forall_mem_nil _, q.2.2⟩
theorem rides_one {y : Ride} (h : y.Fine named ids) : Φ.Rides named ids (pure [y]) d y.value :=
  fun _ _ _ k => .pure ⟨rfl, List.forall_mem_singleton.2 h, Vault.congr k fun _ _ => by simp [riding]⟩
theorem rides_all {α} {l : List α} {f} {x : α → Load} (h : ∀ a ∈ l, Φ.Rides named ids (f a) d (x a)) :
    Φ.Rides named ids (l.flatMapM f) d fun θ μ => (l.map (x · θ μ)).sum := by
  induction l with
  | nil => exact fun _ _ _ k => .pure ⟨rfl, List.forall_mem_nil _, k⟩
  | cons a l ih =>
    intro P w r k; rw [List.flatMapM_cons]
    refine (h a (.head _) P w (fun θ μ => r θ μ + (l.map (x · θ μ)).sum) (Vault.congr k fun _ _ => by simp; ring)).then ?_
    rintro u _ w ⟨rfl, p, k⟩
    exact (ih (fun b m => h b (.tail _ m)) P w (fun θ μ => r θ μ + riding u θ μ) (Vault.congr k fun _ _ => add_right_comm ..)).then fun _ _ _ q =>
      .pure ⟨q.1, List.forall_mem_append.2 ⟨p, q.2.1⟩, Vault.congr q.2.2 fun _ _ => by simp [riding, add_assoc]⟩
end
theorem fine_numbers {l : List Number} {a : Values} (sub : l ⊆ named) : let y : Ride := ⟨Summand.dense.V ⟨[c, 8 * l.length], a⟩ 1, .inr (.inr (.inl l))⟩
    y.Fine named ids ∧ ∀ θ μ, y.value θ μ = (l.zipIdx.map fun y => ∑ card ∈ range c, ∑ k ∈ range 8, a [card, 8 * y.2 + k] * y.1.at μ [card, k]).sum := by
  refine ⟨⟨⟨rfl, rfl, rfl, nofun⟩, fun θ μ μ' e => funext fun i => ite_congr rfl (fun u => ?_) fun _ => rfl, fun Φ d left _ old _ P w r h => ?_⟩, fun θ μ => ?_⟩
  · cases k : l[i[1]! / 8]?; exacts [rfl, e _ (List.mem_map_of_mem (sub (List.mem_of_getElem? k))) _ (.cons u (.cons (Nat.mod_lt _ (by decide)) .nil))]
  · let g (μ) (y : Number × ℕ) := ∑ card ∈ range c, ∑ k ∈ range 8,
      Reduced.coef.V left 0 * Reduced.eq.V left 0 card * Reduced.eq.V left 1 (8 * y.2 + k) * y.1.at μ [card, k]
    refine .bind (.liftPure (.mono (Goes.forM (fun done d' w => d' = d ∧ Φ.I P w fun θ μ => r θ μ + (l.zipIdx.map (g μ)).sum - (done.map (g μ)).sum)
      ⟨rfl, Vault.congr h fun θ μ => ?_⟩ ?_) fun _ _ _ q => ⟨q.1, trivial, Vault.congr q.2 fun _ _ => by simp⟩))
    · rw [← sum_numbers l μ fun card i => _ * Reduced.eq.V left 0 card * Reduced.eq.V left 1 i]
      simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, Summand.dense.V, stacked, List.range_succ, Ride.operand, mul_sum]
      exact sum_congr rfl fun _ m => .trans (sum_congr rfl fun _ _ => by ring) (if_pos (mem_range.1 m)).symm
    · rintro done y rest _ w e ⟨rfl, k⟩
      refine .lift (Walk.mono (Vault.claim (old _ (List.mem_map_of_mem (sub (List.fst_mem_of_mem_zipIdx (x := y) (by rw [e]; simp)))))
        (Lin.sum fun _ _ => .sum fun _ _ => .left _ (.at _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩)) (Vault.congr k fun θ μ => ?_)) fun _ _ q => ⟨rfl, q⟩)
      show _ + g μ y = _; simp; ring
  · rw [← sum_numbers l μ (a [·, ·])]
    simp [Ride.value, Summand.V.value, Summand.dense.V, stacked, List.range_succ, Ride.operand]
    exact sum_congr rfl fun _ m => if_pos (mem_range.1 m)
theorem fit_shared {U : SecretV} {a : Values} {n} (lin : U.entry = id) (shape : U.shape = [c * n]) :
    let y : Ride := ⟨Summand.dense.V ⟨[c, n], a⟩ 1, .inr (.inr (.inr U))⟩
    y.Fit [U] ids ∧ ∀ θ μ, y.value θ μ = ∑ card ∈ range c, ∑ i ∈ range n, a [card, i] * U.at μ 1 [n * card + i] := by
  have box {card i} (u : card ∈ range c) (v : i ∈ range n) : n * card + i < c * n := by rw [mem_range] at u v; nlinarith
  refine ⟨⟨⟨rfl, rfl, rfl, nofun⟩, fun θ μ μ' e => funext fun i => ite_congr rfl (e U (.head _) _) fun _ => rfl, fun Φ d left _ old _ P w r h => ?_⟩, fun θ μ => ?_⟩
  · refine .bind (.liftPure (.lift (Walk.mono (Vault.claim (old U (.head _)) (lin ▸ (Lin.sum fun _ _ => .sum fun _ _ => .left _ (.at _ .id) :))
      (Vault.congr h fun θ μ => ?_)) fun _ _ q => ⟨rfl, trivial, Vault.congr q fun _ _ => add_zero _⟩)))
    simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, Summand.dense.V, stacked, List.range_succ, Ride.operand, mul_sum, shape]
    exact sum_congr rfl fun _ u => sum_congr rfl fun _ v => by rw [if_pos (box u v)]; ring
  · simp [Ride.value, Summand.V.value, Summand.dense.V, stacked, List.range_succ, Ride.operand, shape]
    exact sum_congr rfl fun _ u => sum_congr rfl fun _ v => if_pos (box u v)
variable [Judge] [Walk] {Φ : Vault} {d : Descent.V}
theorem rides_table {t : Table.V} {a b rides} (m : t.id ∈ ids) (opens : Φ.Opens t.id) : Φ.Rides named ids (claimTable.V t a b rides) d
    fun θ _ => onTable' t (fun i => a (digits.V (i.zip [c, t.J1, t.J2, Table.rows.V t]))) (b <| 32 * · + ·) θ := fun P w r h => by
  refine .bind (.liftPure (.ite (fun _ => rides_one ⟨⟨rfl, rfl, rfl, by rintro _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩, fun _ _ _ _ => rfl, fun Φ d left _ _ opens P w r h => ?_⟩ P w r
    (Vault.congr h fun θ μ => ?_)) fun _ => bind_assoc (m := FV) .. ▸ rides_none (adds_rows (.inl rfl) opens) P w r h))
  · refine .bind (.liftPure (adds_rows (.inr ⟨_, _, rfl, rfl⟩) (opens _ m) P w r (Vault.congr h fun θ μ => ?_)))
    simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, stacked, List.range_succ, Ride.operand, mul_sum, onTable', sum_behind (range t.A)]
    iterate 6 refine sum_congr rfl fun _ _ => ?_
    ring
  · simp [Ride.value, Summand.V.value, stacked, List.range_succ, Ride.operand, onTable', sum_behind (range t.A)]
theorem rides_weights {x : Readable.Weighed} {a b : Values} {l n m rides} (takes : Φ.Takes d) :
    Φ.Rides named ids (claimWeights.V x ⟨[c, n], a⟩ ⟨[m], b⟩ l rides) d fun θ _ => onWeights' x l n m a b θ := fun P w r h => by
  refine .ite (fun _ => .bind (.liftPure (.bind (.liftPure (rides_one ⟨⟨rfl, rfl, rfl, by rintro _ ⟨⟩⟩, fun _ _ _ _ => rfl, fun Φ d left takes _ _ P w r h => ?_⟩
    P w r (Vault.congr h fun θ μ => ?_)))))) fun _ => rides_none (adds_claimRows takes rfl rfl) P w r h
  · refine .bind (.liftPure (adds_claimRows takes rfl rfl P w r (Vault.congr h fun θ μ => ?_)))
    simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, stacked, List.range_succ, Ride.operand, mul_sum, onWeights']
    iterate 3 refine sum_congr rfl fun _ _ => ?_
    ring
  · simp [Ride.value, Summand.V.value, stacked, List.range_succ, Ride.operand, onWeights']
    iterate 3 refine sum_congr rfl fun _ m => ?_; rw [mem_range] at m
    simp [*]
end Readable.Direct
