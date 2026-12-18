-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Defs

/-! No further commitments, as the implementation's stocks. -/

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)

variable {S : Statements.Searches} (blank M : S.Secrets)

theorem no (j : Fin S.count) : False := (j.cast S.none).elim0
abbrev _root_.Proofs.Search.Files : Type := IndexKey × Bytes × Bytes
variable (S) in
def tagsAt (_ : Hash) (j : Fin S.count) : Bytes := (no j).elim
variable (S) in
def madeFor (_ : Hash) (j : Fin S.count) : KL.Paths.Indexed KL.Tag := (no j).elim
def shown (_ : Hash) (j : Fin S.count) (y : Star.Posted) : Commitment × Search.Files := (y.1, (no j).elim)

/-- The stocks, hidden from the kernel. -/
structure Stocks (S : Statements.Searches) where
  shelf : KL.Final.Shelf S.count
  lines : S.Secrets → ∀ j, (shelf.base j).Root
  same : ∀ M M' j, M j = M' j → lines M j = lines M' j
  good₀ : S.count ≤ 16 → KL.Final.Searches shelf.base
  good : ∀ u, S.count ≤ 16 → KL.Final.Searches (shelf.at u)
  ids : ∀ u j y ω, (shelf.at u j).id y ω = (shelf.base j).id y ω
  draws : ∀ M h, Coupled (fun f ω => f = fun j => shown (ruledHash h) j (((shelf.at (tagsAt S (ruledHash h)) j).release (lines M j) (ω j)).evaluate (ruledHash h)).1)
    ((S.prove M).run h) ((FlashProve.Compiler.Joint.stockDraws shelf.base).run (ruledHash h))

abbrev Stocks.found (B : Stocks S) (M : S.Secrets) (u : Fin S.count → Bytes) (h : Hash) (ω : ∀ j, (B.shelf.base j).Drawn × Salts) (j : Fin S.count) : Star.Posted :=
  (((B.shelf.at u j).release (B.lines M j) (ω j)).evaluate h).1

include blank in
theorem stocks_exist : Nonempty (Stocks S) := ⟨⟨(no · |>.elim), (no · |>.elim), (no · |>.elim)⟩, fun _ => (no · |>.elim), fun _ _ => (no · |>.elim),
  fun few => ⟨few, (no · |>.elim), (no · |>.elim), (no · |>.elim)⟩, fun _ few => ⟨few, (no · |>.elim), (no · |>.elim), (no · |>.elim)⟩, fun _ => (no · |>.elim), fun M h =>
  (Sites.inOrder_coupled (R := fun _ _ _ => True) (no · |>.elim)).mono fun _ _ _ _ _ => funext (no · |>.elim)⟩

theorem Stocks.posts (B : Stocks S) (M h) : Coupled (fun f p => f = fun j => shown (ruledHash h) j (p j)) ((S.prove M).run h)
    ((FlashProve.Compiler.Joint.posts (B.shelf.at (tagsAt S (ruledHash h))) (B.lines M)).run (ruledHash h)) := by
  have e : ∀ {n} {α β : Fin n → Type} (f : ∀ i, RandomizedOracleAlgorithm (α i)) (g : ∀ i, RandomizedOracleAlgorithm (β i)) (φ : ∀ i, α i → β i),
      (∀ i, (g i).run (ruledHash h) = ((f i).run (ruledHash h)).map (φ i)) →
      (RandomizedOracleAlgorithm.each g).run (ruledHash h) = ((RandomizedOracleAlgorithm.each f).run (ruledHash h)).map fun x i => φ i (x i) := by
    intro n; induction n with
    | zero => exact fun _ _ _ _ => (congrArg PMF.pure (Subsingleton.elim ..)).trans (PMF.pure_map ..).symm
    | succ n ih =>
      intro α β f g φ k
      simp only [RandomizedOracleAlgorithm.each, run_bind', run_done, k 0, ih (fun i => f i.succ) (fun i => g i.succ) (fun i => φ i.succ) fun i => k i.succ, PMF.bind_map, PMF.map_bind, PMF.pure_map]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg PMF.pure (funext (Fin.cases rfl fun _ => rfl))))
  let K := B.shelf.at (tagsAt S (ruledHash h))
  erw [e (fun j => FlashProve.Compiler.withSalts (K j).draw (K j).trees (K j).leaves 32) _ (fun j d => (((K j).release (B.lines M j) d).evaluate (ruledHash h)).1) fun j => by
    simp only [FlashProve.Compiler.Star.Stock.make, run_bind', Src.run_step, run_done, PMF.pure_bind, PMF.bind_bind]; rfl, ← PMF.map_id ((S.prove M).run h)]
  exact (B.draws M h).map fun _ _ _ _ k => k

def pastes (_ : Fin S.count → KL.Paths.Indexed KL.Tag) (_ : Fin S.count → Star.Posted) : VerifiableInference.DeterministicOracleAlgorithm (Fin S.count → Commitment × Search.Files) := pure (no · |>.elim)
theorem pastes_eq (posts h) : (pastes (madeFor S h) posts).evaluate h = fun j => shown h j (posts j) := funext (no · |>.elim)
theorem pastes_few (made posts) : (pastes (S := S) made posts).asExperimentStep.QueryBound (S.count * 2 ^ 46) := by generalize S.count * 2 ^ 46 = n; cases n <;> trivial

/-- Taking some results from one run and the others from a second is one run. -/
theorem each_mix (h) : ∀ {n} {α : Fin n → Type} (f : ∀ i, RandomizedOracleAlgorithm (α i)) (p : Fin n → Prop) [DecidablePred p] {β : Type} (F : (∀ i, α i) → PMF β),
    (((RandomizedOracleAlgorithm.each f).run h).bind fun a => ((RandomizedOracleAlgorithm.each f).run h).bind fun b => F fun i => if p i then a i else b i) =
      ((RandomizedOracleAlgorithm.each f).run h).bind F
  | 0, _, _, _, _, _, F => by
    simp only [RandomizedOracleAlgorithm.each, run_done, PMF.pure_bind]
    exact congrArg F (Subsingleton.elim ..)
  | n + 1, α, f, p, _, _, F => by
    have ih x := each_mix h (fun i => f i.succ) (fun i => p i.succ) fun r => F (Fin.cons x r)
    have e (a b : α 0) (r s) : (fun i => if p i then Fin.cons (α := α) a r i else Fin.cons (α := α) b s i) =
        Fin.cons (if p 0 then a else b) fun i => if p i.succ then r i else s i := funext (Fin.cases rfl fun _ => rfl)
    simp only [RandomizedOracleAlgorithm.each, run_bind', run_done, PMF.pure_bind, PMF.bind_bind, e]
    refine Eq.trans (congrArg _ (funext fun _ => PMF.bind_comm ..)) ?_
    simp only [ih]
    by_cases k : p 0 <;> simp only [k, ↓reduceIte, PMF.bind_const]

end Proofs.Joint
