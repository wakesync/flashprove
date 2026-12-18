-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Fill.lean: plans without moves that make an index, and their check. -/
import KL.FastView
namespace KL
/-- What a branch's batch may take as true of the second word beside the index's claims, and how a leaf is made that holds the safeguard and meets all of it. -/
structure Fill where
  knows : List Claim := []
  rows : ℕ := 0
  cues : List Cue := []
variable (S : Pair) (H : PairPlans) (F : List Fill)
def Fill.held (f : Fill) : List Claim := S.index.here.claims ++ f.knows
def Fill.passes (f : Fill) : Bool := let D : Draft := { f with }; let held := f.held S
  held.isEmpty || held.all (ids ·.terms ⊆ guardWts :: S.index.reads) && D.check S.config D true [] {} H.slots H.size { PairPlans.begin S true with left := [] } fun b =>
    b.made[f.rows]?.bind (·.shape) = some S.guard.shape ∧ b.holds false ⟨same f.rows guardWts [⟨S.bare.headD 0, 0⟩, ⟨S.bare.getD 1 0, 1⟩] :: held.map (.reid (reidBy [(guardWts, f.rows)])), []⟩
/-- The function's own rules of the second word. -/
def Pair.plain : List Props := S.guard.once.rules.map fun R => { R with claims := R.claims.filter (· ∉ S.index.carried) }
def PairPlans.filled : PairPlans := { H with promised := (List.range S.batch.rules.length).map fun d => (H.promised.getD d {}).add ⟨(F.getD d {}).held S, []⟩ }
/-- **The check**: each branch has a fill, and what the function owes doesn't read the string. -/
def PairPlans.fills : Bool := (∀ d < S.batch.rules.length, (F.getD d {}).passes S H) ∧ ∀ i ∈ S.index.made.map Prod.fst,
  (∀ d < S.batch.rules.length, i ∉ (H.owed S.toPrograms true d).ids) ∧ ∀ d < S.guard.once.rules.length, i ∉ (H.guard.owed { S.guard with once.rules := S.plain } false d).ids
end KL
