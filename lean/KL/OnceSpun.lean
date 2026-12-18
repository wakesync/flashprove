-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSpun.lean: the honest side behind a first step that makes the indexes of the one-time programs. After KL/FinalKeyedSealed. -/
import KL.FinalKeyedSealed
import KL.PathsOuterRecast
noncomputable section
namespace KL.Spun
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 KL.Paths
theorem onCopies {p} [Big p] {S : Spun p} {H W L first trees x} : Keyed.OnCopies (S.dressed H W first trees) (S.later H W L first trees) x :=
  ⟨fun _ _ _ _ _ _ => ⟨on_files rfl rfl rfl, fun _ _ => on_files rfl rfl rfl⟩, rfl, fun _ _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩
variable (S : Spun p128) {Z P : Type} (N : Z → Names S.Mode) (n : Z → ℕ) (frame : Z → Bytes) (some : S.Mode) (stamp : Z → Paths.Stamp S.Mode) (kept : Z → List ProofFiles → P)
abbrev behind := Sealing.behind (.refl _) ℕ (fun z => S.sealingAt (N z) (n z) (frame z)) (fun z => S.indexingAt (N z) (n z) (frame z) some) stamp kept
abbrev behindLinked := Sealing.behindLinked (.refl _) ℕ (fun z => S.sealingAt (N z) (n z) (frame z)) (fun z => S.indexingAt (N z) (n z) (frame z) some) stamp kept
variable {S} {H : PairPlans} {W W₀ : S.Witnesses} {L : PairLinks} {y : S.Secrets} (first first₀ : S.Mode × Tag) (trees : ℕ) {round all certs tails} (c : S.Vouched round all) (h : S.Planned H W₀ certs tails) (own : S.MeetsAt H W₀.admits W y) (F : S.Formed) (free : H.unkeyed)
  {step : RandomizedOracleAlgorithm Z} {A B : Z → Type} {modes : ∀ z, Modes (S.Mode × Tag) (A z) (B z) ℕ} {Y : ∀ z, Outer (modes z)} (bridge : ∀ hash, ∀ z ∈ (step.run hash).support, (Y z).Bridges (S.sealingAt (N z) (n z) (frame z)) (stamp z) hash)
  (calls : S.calls ≤ 2 ^ 48) (once : ∀ z cs files, ((stamp z).paste cs files).asExperimentStep.QueryBound (2 ^ 49)) {more} (few : step.QueryBound more)
include c F
include calls once in
theorem stampedAsks (z) : ((S.sealingAt (N z) (n z) (frame z)).stamped (S.indexingAt (N z) (n z) (frame z) some) (.refl _) ℕ (stamp z)).Asks (2 ^ 48 + 2 ^ 49) (5 * 2 ^ 47 + 4) := Sealing.stamped_asks (addsAt _ _ c F _ _ calls) (once z)
include h own free
include bridge in
theorem servesBehind (links : L.passes S.toPair H) (light : ∀ s, S.atLink.toPair.toils s 32) (budget turns queries bitChecks) :
    HoldsInEveryRun ((Service.after (I := Final.turnsAt (S.Mode × Tag)) step fun z => ((S.dressedTagged H W first trees (N z) (n z)).linkingService (S.laterTagged H W L first trees (N z) (n z)) y).within budget).recast (S.behindLinked N n frame some stamp kept))
      (Limits.withLinks ⟨W₀.admits, turns, queries, bitChecks⟩) fun hash v => SearchesFind hash → ∃ z ∈ (step.run hash).support, ∃ w : ServiceView (Final.keyedTurns S.Mode),
        (Y z).Serves (S.relation y.1) (S.IsRight · y.1.1 y.2.1) (fun _ => S.slots) hash budget ((S.named (N z)).Opens H (W₀.named _) y hash) w ∧ v = { w with published := kept z w.published } := by
  have each z := let ⟨c', p, o⟩ := readyTagged (N z) (n z) c h own F free
    (Own.servesInRuns (S := S.under (N z) (n z)) first trees c'.passes p.plans (PairLinks.passes_named _ _ links) (settled c') o p.meets.totals ⟨fun s => (c'.forces s).2.2, c'.blind⟩ p.sizes.2
      (fun b => Pair.toils_named (S := S.atLink.toPair) (N z).bound (N z).guardBound (light b)) budget turns queries bitChecks).both (Keyed.lies onCopies budget _)
  have k := Outer.holdsLinked (T := Spun.dressedTypes (S.tagged 0) H) (honest := fun z => S.dressedTagged H W₀ first trees (N z) (n z)) (later := fun z => S.laterTagged H W₀ L first trees (N z) (n z)) (x₀ := y) (Good := SearchesFind)
    (right' := (S.IsRight ·.1 y.1.1 y.2.1)) (Opens := fun z => (S.under (N z) (n z)).Opens H ((W₀.named _).tagged _) y) (X := fun z => S.sealingAt (N z) (n z) (frame z)) (N := fun z => S.indexingAt (N z) (n z) (frame z) some) (a := W₀.admits) (a' := (W₀.admits ·.1)) (named := .refl _)
    (relation := S.relation y.1) (right := (S.IsRight · y.1.1 y.2.1)) (slots := fun _ => S.slots) (kept := kept) (fun z => linkedTagged S H W₀ L first trees (N z) (n z)) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun z => (honestAt (N z) (n z) F (frame z) · _)) bridge (fun _ _ _ => id) each
  intro run hash view seen finds
  obtain ⟨z, u, w, ⟨one, m, a, b⟩, e⟩ := k run hash view seen finds
  exact ⟨z, u, w, ⟨one, m, ⟨a.1.imp fun _ a m => a (m, someTag), fun m => a.2 (m, someTag)⟩, b⟩, e⟩
include bridge in
theorem servesOnceBehind (L : PairLinks) (batches queries bitChecks) :
    HoldsInEveryRun ((Service.after (I := proofsOnly (S.Mode × Tag) (List ProofFiles) ℕ) step fun z => (S.dressedTagged H W first trees (N z) (n z)).service y).recast (S.behind N n frame some stamp kept)) ⟨W₀.admits, batches, queries, bitChecks⟩ fun hash v =>
      SearchesFind hash → ∃ z ∈ (step.run hash).support, ∃ w : ServiceView (Final.keyedBatches S.Mode),
        (Y z).ServesAlone (S.relation y.1) (S.IsRight · y.1.1 y.2.1) (fun _ => S.slots) hash ((S.named (N z)).Opens H (W₀.named _) y hash) w ∧ v = { w with published := kept z w.published } := by
  have k := Outer.holdsAlone (T := Spun.dressedTypes (S.tagged 0) H) (honest := fun z => S.dressedTagged H W first trees (N z) (n z)) (later := fun z => S.laterTagged H W L first trees (N z) (n z)) (x₀ := y) (Good := SearchesFind)
    (right' := (S.IsRight ·.1 y.1.1 y.2.1)) (Opens := fun z => (S.under (N z) (n z)).Opens H ((W₀.named _).tagged _) y) (X := fun z => S.sealingAt (N z) (n z) (frame z)) (N := fun z => S.indexingAt (N z) (n z) (frame z) some) (a := W₀.admits) (a' := (W₀.admits ·.1)) (named := .refl _)
    (relation := S.relation y.1) (right := (S.IsRight · y.1.1 y.2.1)) (slots := fun _ => S.slots) (kept := kept) (fun z => linkedTagged S H W L first trees (N z) (n z)) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun z => (honestAt (N z) (n z) F (frame z) · _)) bridge (fun _ _ _ => id)
    fun z => foundTagged first trees (N z) (n z) c h own F free batches queries bitChecks
  intro run hash view seen finds
  obtain ⟨z, u, w, ⟨one, m, a, b⟩, e⟩ := k run hash view seen finds
  exact ⟨z, u, w, ⟨one, m, ⟨a.1.imp fun _ a m => a (m, someTag), fun m => a.2 (m, someTag)⟩, b⟩, e⟩
include calls once few
theorem asksBehind (budget) : ((Service.after (I := Final.turnsAt (S.Mode × Tag)) step fun z => ((S.dressedTagged H W first trees (N z) (n z)).linkingService (S.laterTagged H W L first trees (N z) (n z)) y).within budget).recast (S.behindLinked N n frame some stamp kept)).AsksAtMost
    (more + S.toPair.sizes.start + (2 ^ 48 + 2 ^ 49)) (S.toPair.batchEffort + S.atLink.toPair.sizes.start + (5 * 2 ^ 47 + 4)) 0 :=
  Recast.asks (Recast.Asks.behind fun z => (stampedAsks N n frame some stamp c F calls once z).withLinks _) (.after few fun z => let ⟨c', p, _⟩ := readyTagged (N z) (n z) c h own F free
    asksWithLinks (S := S.under (N z) (n z)) first _ c'.passes (Pair.atLink_passes c'.passes (some_rule p.plans p.meets)) _ budget)
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
theorem hidesBehind {tails' ε} (links : L.passes S.toPair H) (hopes : (S.after H L).hopeful S.atLink.toPair certs tails') (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε) {budget : LinkBudget} (room : budget.links * L.opens ≤ H.spare) (turns queries bitChecks) :
    let trees := max S.forest S.atLink.forest; let R := S.behindLinked N n frame some stamp kept
    ZeroKnowledgeBy (R.simulator (ServiceSimulator.after (I := Final.turnsAt (S.Mode × Tag)) step fun z T => ((S.dressedTagged H W₀ first₀ trees (N z) (n z)).linkingSimulator (S.laterTagged H W₀ L first₀ trees (N z) (n z)) T).within budget))
      ((Service.after (I := Final.turnsAt (S.Mode × Tag)) step fun z => ((S.dressedTagged H W first trees (N z) (n z)).linkingService (S.laterTagged H W L first trees (N z) (n z)) y).within budget).recast R) (leakWithLinks (S.tells W y))
      (Limits.withLinks ⟨W₀.admits, turns, queries, bitChecks⟩) (S.linkError H ε budget turns (queries + turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + more)) := by
  intro trees R
  have k := Sealed.hides few fun z => linkedFrom first (N z) (n z) first₀ c h own F free links hopes rare room more turns (queries + turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49)) bitChecks
  exact Outer.hidesLinked (named := .refl _) (a := W₀.admits) (told := S.tells W y) (stampedAsks N n frame some stamp c F calls once) (fun _ _ _ => id) (fun _ _ _ => rfl) k
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
theorem hidesOnceBehind (batches queries bitChecks) : let R := S.behind N n frame some stamp kept
    ZeroKnowledgeBy (R.simulator (ServiceSimulator.after (I := proofsOnly (S.Mode × Tag) (List ProofFiles) ℕ) step fun z T => (S.dressedTagged H W₀ first₀ S.forest (N z) (n z)).simulator T))
      ((Service.after (I := proofsOnly (S.Mode × Tag) (List ProofFiles) ℕ) step fun z => (S.dressedTagged H W first S.forest (N z) (n z)).service y).recast R) (S.tells W y) ⟨W₀.admits, batches, queries, bitChecks⟩
      (S.leakError H (up tails.count) batches (queries + batches * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + more)) := by
  intro R
  have k := Sealed.hides few fun z => onceFrom first (N z) (n z) first₀ c h own F free more batches (queries + batches * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49)) bitChecks
  exact Outer.hidesAlone (named := .refl _) (a := W₀.admits) (told := S.tells W y) (stampedAsks N n frame some stamp c F calls once) (fun _ _ _ => id) (fun _ _ _ => rfl) k
end KL.Spun
