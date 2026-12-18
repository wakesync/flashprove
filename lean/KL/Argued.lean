-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Argued.lean: what a schedule owes for the move trust, in the stead of a script. -/
import KL.Kernel
namespace KL
open Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
def Fact.cost : Fact → ℚ≥0 | .charge a b => a / b | _ => 0
def charged (watch : List Fact) : ℚ≥0 := (watch.map Fact.cost).sum
def Move.trusts : Move → Bool | .trust .. => true | _ => false
variable {p : ℕ} [Big p] (G : Ground p) (cfg : Config)
/-- What the kernel knows of the leaves, unless a draw erred. -/
structure Standing (z : State) (data σ : Leaves (ZMod p)) (ρ : Coins (ZMod p)) : Prop where
  based : cfg.book.Based G σ data
  holds : z.known.Holds G σ ρ z.now
  facts : ∀ f ∈ z.sure ++ z.lucky, f.Says G σ ρ
  clipped : ∀ q ∈ z.fixed, q.1 ∉ cfg.book.base → q.1 ∉ cfg.own → clip q.2 (σ q.1) = σ q.1
  units : ∀ k i, k.1 < z.now → ρ k i ≠ 0 ∧ ρ k i ≠ 1
/-- A ghost that has only a shape is the proof's to pick. -/
def Picks (σ : Leaves (ZMod p)) (ρ : Coins (ZMod p)) (f : Fact) (σ' : Leaves (ZMod p)) : Prop := σ' = act G σ ρ (.ghost f) ∨ ∃ id shape x, f = .shaped id shape ∧ σ' = update σ id (clip shape x)
/-- Each trusted step is right, but for the chances that the draws charge. -/
def Argued (data : Leaves (ZMod p)) (clients : List (Leaves (ZMod p))) : List Move → State → Leaves (ZMod p) → Coins (ZMod p) → Prop
  | [], _, _, _ => True
  | m :: ms, z, σ, ρ => ∀ z' ∈ step cfg z m, Standing G cfg z data σ ρ → match m with
    | .draw _ counts made watch => Pr counts (fun raw => ¬ Argued data clients ms z' (make G raw made σ) (drawAt ρ z.now (coinsOf p raw))) ≤ up (charged watch)
    | .send id shape => ∀ bytes, Argued data clients ms z' (update σ id (readAt (width id) shape bytes)) ρ
    | .commit id n rows => ∀ word, Argued data clients ms z' (update σ id (oracleAt (width id) n rows word)) ρ
    | .trust d P => (∀ mine ∈ clients, ∀ s ∈ z.sides[d]?, P.Holds G (withOwn cfg σ mine) ρ z.now → s.todo.Holds G (withOwn cfg σ mine) ρ z.now) ∧ Argued data clients ms z' σ ρ
    | .ghost f => ∃ σ', Picks G σ ρ f σ' ∧ Argued data clients ms z' σ' ρ
    | m => Argued data clients ms z' (act G σ ρ m) ρ
/-- On any ground, and at any data that meet the laws. -/
def Argues (ms : List Move) (z : State) : Prop := ∀ (p : ℕ) [Big p] (G : Ground p) data clients σ ρ,
  cfg.p = p → cfg.book.OneSetting G data → Certified G cfg.certs → Holders cfg clients → Argued G cfg data clients ms z σ ρ
noncomputable instance (ms z) : Decidable (Argues cfg ms z) := Classical.dec _
end KL
