-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the closing and the advice need of the pages under them. The same statements serve soundness and completeness. -/
import Floats.CloseTwins
import Direct.Move
import Direct.FingerprintTests
noncomputable section
namespace Readable.Direct
open Finset Sumcheck
variable [Setting]
local notation "c" => cardCount
section
variable [Judge] [Walk]
/-- I P w r: the state w is in order if r is added to its claim, which then gives P. Luck is spent on θ and μ.
What is given holds for an honest prover, the meanings of old keys stay, and new row values are on tables that it opens. -/
structure Vault where
  (I : Prop → W → Load → Prop) (θ : Tabs F) (μ : Meanings) (Old Opens : ℕ → Prop) (Given : Load Prop → Prop)
  mono : ∀ {P P' w r}, I P w r → (Strictly → P → P') → I P' w r
  hence : ∀ {E E' : Load Prop}, Given E → (∀ θ μ, E θ μ → E' θ μ) → Given E'
  swap : ∀ {E P w} {r r' : Load}, Given E → (∀ θ μ, E θ μ → r' θ μ = r θ μ) → I P w r → I (E θ μ → P) w r'
  gains : ∀ {β P w} {r : Load} {m : V β} {Q : β → Prop} (δ : β → Meanings → F), (∀ s : State, s.Fine → wp m s fun b s' => Q b ∧ Gains s s' (δ b)) →
    (∀ b μ μ', (∀ k, Old k → μ k = μ' k) → δ b μ = δ b μ') → I P w r → go (fromP m) w fun b w' => Q b ∧ I P w' fun θ μ => r θ μ - δ b μ
  joins : ∀ {P w} {r R : Load}, Given (R · · = 0) → I P w r → go (fromP (V.coins 1 (degreeRisk 1))) w fun k w' =>
    I (P ∧ R θ μ = 0) w' fun θ μ => r θ μ + k.val 0 * R θ μ
  rows : ∀ {P w t m u f} {r : Load}, (m = lateRows.V t u ∨ ∃ p q, m = rowValues.V t p q ∧ u = (p · * q ·)) → Opens t.id → IsLinearMap F f →
    I P w (fun θ μ => r θ μ + f (t.slab.read c u θ)) → go m w fun z w' => go (fromP (V.claim z f 1)) w' fun _ w'' => I P w'' r
  get : ∀ {w Q}, (∀ S, Q S w) → go StateT.get w Q
  move : ∀ {P w ss} {r : Load} {y : ℕ → Operands}, (∀ s ∈ ss, s.veilsAll = false) → I P w (fun θ μ => r θ μ + valueAll ss (y · · θ)) →
    go (fromP (V.operands y)) w fun _ w₁ => go (fromO (move.V ss none false 1)) w₁ fun x w' =>
      Moved ss x.point x.left ∧ I P w' fun θ μ => r θ μ + owedAll ss (y · · θ) x.left
namespace Vault
variable (Φ : Vault)
def Takes (d : Descent.V) : Prop := ∀ k, ∀ q ∈ d.commitments k, ∀ part (a b : ArrV) (onLimb : Option ArrV) n m P w (r : Load),
  a.shape = [c, n] → b.shape = [m] → Φ.I P w (fun θ μ => r θ μ + ∑ card ∈ range c, ∑ i ∈ range n, ∑ j ∈ range m,
    a [card, i] * b [j] * limbed onLimb (θ k) part (m * (n * card + i) + j)) → go (fromO (takeRows.V q part a b onLimb)) w fun _ w' => Φ.I P w' r
/-- m takes x into the claim, and leaves y. -/
def Turns {β} (m : FV β) (d : Descent.V) (x : Load) (y : β → Load) (Q : β → Prop) : Prop := ∀ P w (r : Load),
  Φ.I P w (fun θ μ => r θ μ + x θ μ) → Goes m d w fun b d' w' => d' = d ∧ Q b ∧ Φ.I P w' fun θ μ => r θ μ + y b θ μ
abbrev Adds (m : FV Unit) (d : Descent.V) (x : Load) : Prop := Φ.Turns m d x 0 fun _ => True
variable {Φ} {P : Prop} {w : W} {r r' : Load}
theorem congr (h : Φ.I P w r) (e : ∀ θ μ, r' θ μ = r θ μ) : Φ.I P w r' := funext₂ e ▸ h
/-- Steps that gain nothing. -/
theorem idle {β} {m : V β} {Q : β → Prop} (step : ∀ s : State, s.Fine → wp m s fun b s' => Q b ∧ Gains s s' 0) (h : Φ.I P w r) :
    go (fromP m) w fun b w' => Q b ∧ Φ.I P w' r :=
  Walk.mono (Φ.gains (fun _ => 0) step (fun _ _ _ _ => rfl) h) fun _ _ => .imp_right (congr · fun _ _ => (sub_zero _).symm)
theorem known {x} (h : Φ.I P w fun θ μ => r θ μ + x) : go (fromP (V.addKnown x)) w fun _ w' => Φ.I P w' r :=
  Walk.mono (Φ.gains (Q := fun _ => True) (fun _ _ => x) (fun _ f => wp_mono (wp_addKnown f) fun _ _ g => ⟨trivial, g⟩) (fun _ _ _ _ => rfl) h)
    fun _ _ q => congr q.2 fun _ _ => (add_sub_cancel_right ..).symm
theorem claim {x : SecretV} {f} (old : Φ.Old x.key) (lin : IsLinearMap F fun y => f (x.entry y)) (h : Φ.I P w fun θ μ => r θ μ + f (x.at μ)) :
    go (fromP (V.claim x f 1)) w fun _ w' => Φ.I P w' r :=
  Walk.mono (Φ.gains (Q := fun _ => True) (fun _ μ => f (x.at μ)) (fun _ u => wp_mono (wp_claim u lin) fun _ _ g => ⟨trivial, g.1⟩)
    (fun _ _ _ e => by simp only [SecretV.at, e _ old]) h) fun _ _ q => congr q.2 fun _ _ => (add_sub_cancel_right ..).symm
end Vault
end
def Ride.value (y : Ride) : Load := fun θ μ => y.summand.value fun _ => y.operand θ μ
def riding (l : List Ride) : Load := fun θ μ => (l.map (·.value θ μ)).sum
def Ride.Plain (y : Ride) : Prop := y.summand.veilsAll = false ∧ y.summand.lanes = none ∧ y.summand.unknown.length = 1 ∧
  ∀ t, y.onto = .inl t → y.summand.byCard ∧
    y.summand.dims = stacked [c, t.J1, t.A, t.J2, Table.rows.V t, 32] ∧ y.summand.unknown = [(List.range 6, 1)]
/-- It has one operand, which reads tables and these secrets, and rest takes what a sum-check leaves. -/
structure Ride.Fit (y : Ride) (old : List SecretV) (tables : List ℕ) : Prop where
  plain : y.Plain
  reads : ∀ θ μ μ', (∀ x ∈ old, ∀ l, InBox l x.shape → x.at μ 1 l = x.at μ' 1 l) → y.operand θ μ = y.operand θ μ'
  rest : ∀ [Judge] [Walk] (Φ : Vault) d left, Φ.Takes d → (∀ x ∈ old, Φ.Old x.key) → (∀ i ∈ tables, Φ.Opens i) →
    Φ.Adds (Rider.rest.V y left) d fun θ μ => left.owed y.summand fun _ => y.operand θ μ
theorem Ride.Fit.mono {y : Ride} {a a' b b'} (h : y.Fit a b) (u : a ⊆ a') (v : b ⊆ b') : y.Fit a' b' := { h with
  reads θ μ μ' e := h.reads θ μ μ' fun x m => e x (u m), rest Φ d left t o p := h.rest Φ d left t (fun x m => o x (u m)) fun i m => p i (v m) }
abbrev Ride.Fine (y : Ride) (numbers : List Number) := y.Fit (numbers.map (Number.words.V · c))
theorem Ride.Fine.reads {y : Ride} {numbers ids} (h : y.Fine numbers ids) (θ μ μ')
    (e : ∀ x ∈ numbers, ∀ card < c, ∀ k < 8, x.at μ [card, k] = x.at μ' [card, k]) : y.operand θ μ = y.operand θ μ' :=
  Fit.reads h θ μ μ' (List.forall_mem_map.2 fun x m => by rintro _ (_ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩); exact e x m _ a _ b)
/-- The powers of X, with and without the coin κ. -/
def Powers (κ X : F) (p : LeafV × LeafV) : Prop := ∀ j < 81, p.1 [j] = κ * X ^ j ∧ p.2 [j] = X ^ j
end Readable.Direct
