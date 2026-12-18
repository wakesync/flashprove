-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardTail.lean: with a safeguard, hopes fail rarely if the check matrices have their tails. -/
import KL.GuardComplete
import KL.TailOk
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

/-- The tails of the model's one-time proof and the batch, and those of the safeguard's one-time proof. -/
structure PairTails where
  tails : Tails
  guard : List (List Hope)
def PairTails.side (t : PairTails) (guard : Bool) : Tails := fun batch => if batch then [] else if guard then t.guard else t.tails false
def PairTails.count (t : PairTails) : ℚ≥0 := t.tails.count + (t.side true).count
/-- **The check**: every hope of a first attempt is that certified check sums fit, or that a tick is fair. -/
noncomputable def PairPlans.hopeful (S : Pair) (H : PairPlans) (certs : List TailCert) (t : PairTails) : Bool := (∀ b, (H.side S b).tailed (S.side b) certs (t.side b)) ∧
  ∀ d < S.batch.rules.length, let ts := (t.tails true).getD d []; let plan := H.plan true false d; let h := PairPlans.begin S false
    (∀ t ∈ ts, t.fresh certs h.ids) ∧ KL.tailed S.config (H.owed S.toPrograms true d) plan H.slots H.size ts plan.acts h

theorem Guarded.hazard_at {p : ℕ} [Big p] (S : Guarded p) [S.Fed] (H : PairPlans) (W : S.Witnesses) {certs : List TailCert} {tails : PairTails} (yes : S.passes) (plans : H.passes S.toPair) (ok : H.hopeful S.toPair certs tails)
    (one : S.Settled) (far : Tailed S.toGround certs) {x mode requests drawn a b} (hd : W.model.branch x.1 < S.batch.rules.length) (met : S.Met H W x mode requests) (tape) (true' : S.Indexed H x drawn a b) :
    (S.attemptBoth H W true mode x drawn tape (System.texts requests) a b false).dropped ≤ hazard H.slots H.size (tapeLeaf tape) ((tails.tails true).getD (W.model.branch x.1) []) := by
  obtain ⟨c, tr, -⟩ := both_core (W := W) (texts := System.texts requests) (rand := tapeLeaf tape) (mode := mode) yes false true'
  replace met := met.2.1
  obtain ⟨fin, e₀, -⟩ := final_of yes plans false hd
  obtain ⟨new, ok⟩ := (of_decide_eq_true ok).2 _ hd
  refine (CpEnds.dropped ((c.hoped (pre := []) (one.1.2 _) e₀ ok (fun t a u b => ((new t a).1 u b).2) (tr _ _ _)).mono ?_)).trans (hopes_rare ok far new)
  · rintro - σ' ρ' ⟨old, c', k⟩ good y hy
    refine k good ⟨nofun, fun P sub a => ?_, nofun⟩ y (Plan.cp_mem_hopes.1 hy)
    have a i hi e : False := nomatch (a i hi e).1
    exact (P.congr fun i hi => System.cp_beside_at (b := true) c'.sure.based (old _ (List.mem_append_left _ (Pair.low yes (by decide)).1)) (a i hi)).2 (met P sub a)
end KL
