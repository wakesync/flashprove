-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardSim.lean: the simulators with a safeguard. They know the programs, the views and the sizes of seeds; no secret, witness or plan. -/
import KL.GuardProver
import KL.HidesSim
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Guarded
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] (S : Guarded p)
/-- Leaves that fit the coins, the start, the seeds, the copies' columns, the definitions and the shared checks. -/
structure Fitting (view : View) {size : ℕ} (tosses : Tosses) (seen : Leaves (ZMod p)) (table : ℕ → ℕ → Bytes) (seeds : Tape p view.items.length size)
    (σ : Leaves (ZMod p)) : Prop where
  known : ∀ i ∈ S.begin.shown ++ drawn (S.online false), σ i = S.pub true tosses seen i
  columns : ∀ id f M s i r, .query id f M s i r ∈ S.online false → f ∈ S.begin.oracles → σ id = clip [s.top, r.top] fun l =>
    readLeaf [r.top] (table f (placeOf ((S.toss true tosses).leaves M) (i.top + 1) (l.headD 0))) l.tail
  items : ∀ (j : ℕ) (item : Item), view.items[j]? = some item →
    item.Fits (S.final false) (showings S.toGround (S.pub true tosses seen) view (S.online false)) σ (tapeLeaf seeds j)
  clipped : ∀ q ∈ (S.final false).fixed, q.1 ∈ (S.final false).shown → q.1 ∈ S.batch.book.base ∨ clip q.2 (σ q.1) = σ q.1
  defined : ∀ id params body, .define id params body ∈ S.online false → id ∈ (S.final false).shown → σ id = bodyVal σ (S.toss true tosses).coins params [] body
  ghosts : ∀ id g, .ghost (.is id g) ∈ S.online false → id ∈ (S.final false).shown → σ id = g.val σ
  checks : ∀ c ∈ (S.final false).checks, c.shared S.config → c.Holds σ (S.toss true tosses).coins (S.final false).now
  made : ∀ id how, .made id how ∈ view.solve → how.bare → σ id = how.val 0 0 σ (S.toss true tosses).coins
  domain : σ dom = domLeaf S.toGround
def fitted (view : View) {size : ℕ} (tosses : Tosses) (seen : Leaves (ZMod p)) (table : ℕ → ℕ → Bytes) (seeds : Tape p view.items.length size) : Leaves (ZMod p) :=
  visible (S.final false) (Classical.epsilon (S.Fitting view tosses seen table seeds))
/-- The places at which a batch reads a copy. -/
def openedOf (tosses : Tosses) (g : ℕ) : Finset ℕ := ((S.online false).flatMap fun
  | .query _ f M s i _ => if f = g then (List.range (s.top + 1)).map (placeOf ((S.toss true tosses).leaves M) (i.top + 1)) else [] | _ => []).toFinset
/-- **The simulator of a batch**, and that of both commitments. -/
def simulateBoth (view : View) (size : ℕ) (mode : S.Mode) (tosses : Tosses) (data : List (Bytes × Bytes)) (tables : List (ℕ → Bytes)) :
    PMF (Bytes × List (Iop.Move ℕ) × System.Outcome p) := (PMF.uniformOfFintype (Tape p view.items.length size)).map fun seeds =>
  let σ := S.fitted view tosses (S.seenBoth mode (data.getD 0 ([], [])).1 (data.getD 1 ([], [])).1) (fun f => tables.getD (if f = given then 0 else 1) fun _ => []) seeds
  ([0, 0], movesOf σ (S.online false), false, σ, (S.toss true tosses).coins)
def simulateStart (H : PairPlans) (coins : ℕ → Iop.SetupCoins) : PMF (List (Iop.Offline ℕ)) :=
  (S.model.simulateOnce H.viewOnce H.size (coins 0)).bind fun a => (S.safe.simulateOnce H.guard.viewOnce H.guard.size (coins 1)).map (a ++ ·)
end KL.Guarded
