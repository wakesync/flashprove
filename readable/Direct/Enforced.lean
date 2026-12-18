-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Soundness of a list of steps, round by round. -/
import Direct.Tree
noncomputable section
namespace Readable.Direct
open KL Function FlashProve FlashProve.Compiler
/-- What a step that is neither a message nor a draw fixes. -/
def _root_.Readable.Step.value (σ : Leaves F) (ρ : Coins F) (picked : Values) : Step → Values
  | .query _ f M s i r => clip [s, r] fun l => σ f (placeOf (σ M) (i + 1) (l.headD 0) :: l.tail)
  | .define _ vs body => bodyVal σ ρ vs [] body
  | .ghost _ (.such _ shape _) => clip shape picked
  | .ghost _ g => g.val σ
  | _ => 0
variable (G : Ground prime) (K : Leaves F → Coins F → Prop)
/-- All leaves σ, of which those in D are fixed, lead to K but for the risks. Further leaves may be fixed ahead of each step, whose numbers are new. -/
def Enforced : List Step → List Toss → (now : ℕ) → (D : Set ℕ) → Leaves F → Coins F → Prop
  | [], _, _, D, σ, ρ => ∀ σ', D.EqOn σ' σ → K σ' ρ
  | .draw :: _, [], _, _, _, _ => True
  | .draw :: l, t :: ts, now, D, σ, ρ => ∀ D' ⊇ D, ∀ σ', D.EqOn σ' σ → let new := t.made.toList.map (·.1); new.Nodup → (∀ i ∈ new, i ∉ D') →
      Pr (t.runs.toList.map (·.1)) (fun raw => ¬ Enforced l ts (now + 1) (D' ∪ {i | i ∈ new}) (make G raw t.made.toList σ')
        (drawAt ρ now (coinsOf prime raw))) ≤ up t.risks.toList.sum
  | .send id shape :: l, ts, now, D, σ, ρ => ∀ D' ⊇ D, ∀ σ', D.EqOn σ' σ → id ∉ D' →
      ∀ bytes, Enforced l ts now (insert id D') (update σ' id (readAt (width id) shape bytes)) ρ
  | .commit id n rows _ :: l, ts, now, D, σ, ρ => ∀ D' ⊇ D, ∀ σ', D.EqOn σ' σ → id ∉ D' →
      ∀ word, Enforced l ts now (insert id D') (update σ' id (oracleAt (width id) n rows word)) ρ
  | x@(.query id ..) :: l, ts, now, D, σ, ρ | x@(.define id ..) :: l, ts, now, D, σ, ρ | x@(.ghost id _) :: l, ts, now, D, σ, ρ =>
      ∀ D' ⊇ D, ∀ σ', D.EqOn σ' σ → id ∉ D' → ∃ v, Enforced l ts now (insert id D') (update σ' id (x.value σ' ρ v)) ρ
end Readable.Direct
