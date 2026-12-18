-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the function of long requests declares is what its rules say. -/
import Chain.Paired
import Chain.Reach
import Chain.Turns
import Chain.TurnsP
import Floats.Computes
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Readable.Bfloat Readable.Chain Chain Readable.Model
variable [Setting] [M : Readable.Far]
variable (b : Branch) (met kept : Spec.World → Prop)
/-- With the weights of Θ, the plans are met just if the rules hold. -/
structure Realizes (numbers : List ℕ) (first : ℕ) (s : Sites.V) (steps late : List Step.V) (w g : Tensors) (Θ : Tabs F) : Prop where
  grids : Grids first s.all Θ
  bounded : (∀ x ∈ plansOf late, x.Met Θ false) → (pairsAt steps Θ).Tame ∧ (pairsAt steps Θ).Even
  sound : (∀ y ∈ s.all, ∃ x ∈ plansOf (steps ++ late), y ∈ x.sites) → (∀ x ∈ plansOf (steps ++ late), x.Met Θ false) → (pairsAt steps Θ).Tabled → Implied steps Θ →
    ServesIf met b w g (Said.All SaidAt (plansOf (steps ++ late)) Θ)
  honest : ∀ S a, S a → ServesIf kept b w g S → let plans := plansOf (steps ++ late); ∃ Θ', Tame Θ' ∧
    (∀ i ∉ numbers ++ ids (closings plans), Θ' i = Θ i) ∧ (∀ y ∈ closings plans, ∃ P, Θ' y.id = y.toGrid.fill P) ∧ (∀ x ∈ plans, x.Met Θ' true) ∧
    (∀ a ∈ s.named, a.carried → a.Short Θ') ∧ (Implied steps Θ' ∧ (pairsAt steps Θ').Tabled) ∧ ∀ a, S a → Said.All SaidAt plans Θ' a
/-- Behind the declarations of all weights, which lie under k, and the numbers of the implicit sums. -/
def Evaluates (m : List ℕ → XV (List Table.V × List Step.V × List Step.V)) : Prop := ∀ filed named r k n numbers,
  Filed filed ⟨[], #[], [], [], []⟩ r k → named ⊆ r.weights → numbers.length = layers → numbers.Nodup → (∀ i ∈ numbers, k ≤ i ∧ i < n) → k ≤ n →
  Gives (m numbers ⟨#[], [], [], [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩], [], [], [], named⟩ r) n fun y n' => let steps := y.1.1.2.1; let late := y.1.1.2.2
    let plans := plansOf (steps ++ late); Scheduled n plans y.1.2 y.2 n' ∧ Sizes ∧
    (∃ more, y.1.2.named = more ++ named ∧ ∀ a ∈ more, a.carried ∧ ¬a.kind matches .weight ..) ∧
    (∀ t ∈ plans.flatMap fun x => x.ahead ++ x.behind, t.paged = none) ∧ (∀ o ∈ outputs plans, SayableBy o) ∧
    ((pairing steps).map (·.2.1.number) = numbers ∧ (pairing late = [] ∧ outputs (plansOf late) = []) ∧ ∀ q ∈ pairing steps, q.2.1.Paired q.2.2) ∧
    ∀ w g Θ, Tame Θ → Stocks filed Θ w g → (∀ i ∈ numbers, ∃ v : Direct.Values, Θ i = (.lift <| v ·)) → b.Format (Bfloat.weightsIn w) →
      Realizes b met kept numbers n y.1.2 steps late (Bfloat.weightsIn w) (guardIn g) Θ
end Readable.Direct.Dy
