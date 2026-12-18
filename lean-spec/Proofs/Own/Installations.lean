-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Below
import Proofs.Own.Sites

open scoped Proofs.Conditions

/-! The same for installations and rules. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace Proofs.Own
open Statements
attribute [local irreducible] drawSalts withWorkFallback drawShared

abbrev totalInstallation {n} (V : Installation n) : Installation n := { V with
  coServices := totalSites V.coServices
  judge j := { V.judge j with proverSetup c := totalJudge ((V.judge j).proverSetup c) } }

scoped instance {n} (V : Installation n) : (totalInstallation V).Total := ⟨inferInstanceAs (totalSites V.coServices).Total, fun _ _ => totalJudge_all _⟩

section
variable {n} {V : Installation n} (y : V.Secrets)

theorem installation_matrix (c) : (totalInstallation V).matrix (liftSites y.coServices) y.judge c = V.matrix y.coServices y.judge c := by
  funext i
  obtain i | j := i
  exacts [sites_matrix y.coServices c i, patchedJudge_matrix _ (y.witnesses c j)]

abbrev lift : (totalInstallation V).Secrets where
  coServices := liftSites y.coServices
  masters := y.masters
  judge := y.judge
  tied c i j g e := by rw [installation_matrix]; exact y.tied c i j g e
  witnesses _ _ := totalJudge_all _ _

theorem installation_limits : V.limits y = (totalInstallation V).limits (lift y) := by
  unfold Installation.limits
  rw [sites_limits]
  rfl

theorem installation_leak : V.leak y = (totalInstallation V).leak (lift y) := by
  funext ⟨⟨i, _⟩, _⟩
  cases i <;> rfl

theorem installation_serves (S M) : V.ServesBelow S y M = (totalInstallation V).ServesBelow S (lift y) M := by
  funext h v
  refine propext (and_congr_left' (forall_congr' fun i => ?_))
  cases i <;> rfl

/-- The service, from its parts. -/
def built (V : Installation n) (S : Searches) (draw : RandomizedAlgorithm (Fin n → RandomTape × Salts)) (searches : RandomizedAlgorithm (Fin S.count → Commitment × IndexKey × Bytes × Bytes))
    (Z : ∀ i, Service (V.server i).iop.interface.withRenewals)
    (A : ∀ i, (Fin n → RandomTape × Salts) → RandomizedAlgorithm (Commitment × ProofStrings × (Z (.inl i)).State))
    (B : ∀ j, (Fin n → RandomTape × Salts) → RandomizedAlgorithm (Commitment × ProofStrings × (Z (.inr j)).State))
    (prove : (∀ i, (Z (.inl i)).State) → RandomizedAlgorithm V.ties.Published) : Service (V.interface S) :=
  (Service.together Z do
    let shared ← draw
    let sites ← inOrder fun i => A i shared
    let judges ← inOrder fun j => B j shared
    pure (Sum.rec sites judges)).publishing fun state => do
      let ties ← prove fun i => state.1 (.inl i)
      pure (ties, ← searches)

omit y in
theorem built_congr {S draw searches Z Z' A A' B B' prove prove'} (z : Z = Z') (a : A ≍ A') (b : B ≍ B') (p : prove ≍ prove') :
    built V S draw searches Z A B prove = built V S draw searches Z' A' B' prove' := by
  subst z; cases a; cases b; cases p; rfl

abbrev takeOver (V : Installation n) (i format) (shared : Fin n → RandomTape × Salts) := withShared (V.offline i) format (shared ∘ (V.server i).commitmentOf)
def each (c i) := (V.provers y c i).renewingService (V.server i).bound (y.own i)
def siteStarts (c : Fin (V.coServices.last + 1)) (i : Fin V.coServices.count) (shared : Fin n → RandomTape × Salts) : RandomizedAlgorithm (Commitment × ProofStrings × Kept) :=
  (V.provers y c (.inl i)).startWith (y.own _) (takeOver V (.inl i) (V.coServices.member i).verifierDescription.format shared)
def judgeStarts (c : Fin (V.coServices.last + 1)) (j : Fin V.judges) (shared : Fin n → RandomTape × Salts) : RandomizedAlgorithm (Commitment × ProofStrings × Kept) :=
  (V.provers y c (.inr j)).startWith (y.own _) (takeOver V (.inr j) (V.judge j).judge.format shared)
def tiesProved (state : Fin V.coServices.count → Kept) := V.ties.prove y.masters fun i => ((state i).2.releases.1, (state i).2.ρ false)

theorem service_built (S c draw searches) :
    V.service S y c draw searches = built V S draw searches (each y c) (siteStarts y c) (judgeStarts y c) (tiesProved y) := rfl

omit y in
theorem built_total : built (totalInstallation V) = built V := rfl

theorem judge_same (c j) : let x := V.judgeLabelling j; let H' := ((totalJudge ((V.judge j).proverSetup c)).provers (V.judge j).batchLayout).under x
    Same ((((V.judge j).proverSetup c).provers (V.judge j).batchLayout).under x) H'.both H'.onlineProver (y.judge j) :=
  have k := patchedJudge_same (Proved.judgeWitnessesExist _ ((V.judge j).proverSetup c)).2.1.choose (y.witnesses c j) (V.judge j).batchLayout
  let P := (V.judge j).judge.iop; let Q := P.under (V.judgeLabelling j)
  same (funext₂ fun ρ ρ' => congrArg (fun c : Committer P.weights × Committer P.safeguard => (({ c.1 with }, { c.2 with }) : Committer Q.weights × Committer Q.safeguard)) (congrFun₂ k.committers ρ ρ')) k.online

theorem siteStarts_eq (c) : siteStarts y c = siteStarts (lift y) c := by
  funext i shared
  exact (congrFun (site_framed y.coServices c i (V.labelling i)).startWith.symm (takeOver V (.inl i) (V.coServices.member i).verifierDescription.format shared) :)

theorem judgeStarts_eq (c) : judgeStarts y c = judgeStarts (lift y) c := by
  funext j shared
  exact (congrFun (judge_same y c j).startWith.symm (takeOver V (.inr j) (V.judge j).judge.format shared) :)

theorem tiesProved_eq : tiesProved y = tiesProved (lift y) := by unfold tiesProved; rfl

theorem each_eq (c) : each y c = each (lift y) c := by
  funext i
  obtain i | j := i
  · exact (((site_framed y.coServices c i (V.labelling i)).renews (V.coServices.member i).bound).symm :)
  · exact (((judge_same y c j).renews (V.judge j).bound).symm :)

theorem installation_service (S c draw searches) : V.service S y c draw searches = (totalInstallation V).service S (lift y) c draw searches := by
  rw [service_built y, service_built (lift y), built_total]
  have a := heq_of_eq (siteStarts_eq y c); have b := heq_of_eq (judgeStarts_eq y c); have p := heq_of_eq (tiesProved_eq y)
  exact built_congr (V := V) (each_eq y c) a b p
end

abbrev totalRule {S} (R : InstallationRule S) : InstallationRule S := { R with pick x := totalInstallation (R.pick x) }

section
variable {S} {R : InstallationRule S} (y : R.Secrets)

abbrev liftRule : (totalRule R).Secrets where
  each x := lift (y.each x)
  collections := y.collections
  sameCollection := y.sameCollection
  same c x i g x' j g' := by simp only [installation_matrix]; exact y.same c x i g x' j g'

/-- The service of a rule, from those of its installations. -/
def picking (R : InstallationRule S) (collections : (Fin R.k → Commitment) → S.Secrets)
    (Z : ∀ x, (Fin R.n → RandomTape × Salts) → (Fin S.count → Commitment × IndexKey × Bytes × Bytes) → Service ((R.pick x).interface S)) : Service R.interface :=
  { State := Σ x shared searches,
      (Z x shared searches).State × List (Fin R.k → Commitment)
    start := do
      let shared ← inOrder fun _ =>
        drawShared (Finset.univ.sup fun x => (R.pick x).cells)
      let first ← S.prove (collections R.usual)
      let (_, trial, _) ← (Z R.usual shared first).start
      let x := R.values ⟨R.usual, trial⟩
      let anew ← S.prove (collections x)
      let searches j :=
        if .inr j ∈ Set.range R.named then first j else anew j
      let (C, published, state) ← (Z x shared searches).start
      pure (C, ⟨x, published⟩, ⟨x, shared, searches, state, []⟩)
    batch := fun ⟨x, a, b, state, turns⟩ ⟨y, mode⟩ requests =>
      if h : y = x then do
        let (file, package, state) ←
          (Z x a b).batch state (h ▸ mode) requests
        pure (file, package, ⟨x, a, b, state, turns ++ [y]⟩)
      else pure (none, fun _ => none, ⟨x, a, b, state, turns ++ [y]⟩)
    ask := fun ⟨x, a, b, state, turns⟩ turn what =>
      if turns[turn]? = some x then do
        let (evidence, state) ←
          (Z x a b).ask state ((turns.take turn).count x) what
        pure (evidence, ⟨x, a, b, state, turns⟩)
      else pure (none, ⟨x, a, b, state, turns⟩) }

theorem service_picking (keys) : R.service y keys = Service.drawn keys fun c => picking R y.collections fun x shared searches =>
    (R.pick x).service S (y.each x) (c.cast (R.choices x)) (pure shared) (pure searches) := rfl

omit y in
theorem picking_total : picking (totalRule R) = picking R := rfl

theorem rule_service (keys) : R.service y keys = (totalRule R).service (liftRule y) keys := by
  rw [service_picking y, service_picking (liftRule y), picking_total]
  exact congrArg (Service.drawn keys) (funext fun c => congrArg (picking R y.collections) (funext₃ fun x _ _ => installation_service (y.each x) ..))

theorem rule_serves : R.ServesBelow y = (totalRule R).ServesBelow (liftRule y) := by
  funext h v
  unfold InstallationRule.ServesBelow
  dsimp only
  rw [installation_serves (y.each v.published.1)]
  rfl
end

end Proofs.Own
