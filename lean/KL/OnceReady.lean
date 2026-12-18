-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceReady.lean: KL/OnceSpun for programs whose format isn't forced. -/
import KL.OnceSpun
import KL.FinalKeyedDrawn
noncomputable section
namespace KL.Spun
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 KL.Paths
variable (S : Spun p128) (H : PairPlans) (W W₀ : S.Witnesses) (y : S.Secrets) (certs : List TailCert) (tails : PairTails) (x : Names S.Mode) (n : ℕ)
/-- What the honest side asks of the programs under these bytes. -/
def ReadyAt : Prop := let A := S.under x n; (A.passes ∧ A.Settled ∧ A.Rights) ∧ A.Planned H ((W₀.named x).tagged n) certs tails ∧ A.MeetsAt H (W₀.admits ·.1) ((W.named x).tagged n) y
variable {S H W W₀ y certs tails x n} {L : PairLinks} (first : S.Mode × Tag) (trees : ℕ)
omit first trees in
theorem linkedPlain (first : S.Mode) (c : S.passes) (b : S.Settled) (h : S.Planned H W₀ certs tails) (own : S.MeetsAt H W₀.admits W y) {tails' ε} (links : L.passes S.toPair H) (hopes : (S.after H L).hopeful S.atLink.toPair certs tails')
    (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε) {budget : LinkBudget} (room : budget.links * L.opens ≤ H.spare) (n batches queries bitChecks) : let trees := max S.forest S.atLink.forest
    Sealed.FromTables n (fun T => ((S.dressed H W₀ first trees).linkingSimulator (S.later H W₀ L first trees) T).within budget) (((S.dressed H W first trees).linkingService (S.later H W L first trees) y).within budget) (leakWithLinks (S.tells W y))
      (Limits.withLinks ⟨W₀.admits, batches, queries, bitChecks⟩) (S.linkError H ε budget batches (queries + n)) := by
  intro trees
  obtain ⟨⟨u, e, ⟨k⟩⟩, form, form'⟩ := Band.linked first trees c h.sizes.1 h.plans links b (two_meets h own) h.hopes hopes h.overflow rare (below_left _ S.atLink.toPair.sizes) (below_right S.toPair.sizes _) (le_max_left _ _) (le_max_right _ _) budget.links
  have := Sealed.coreLinked (honest := (two W W₀ y).dressed H first trees) (later := (two W W₀ y).later H L first trees) (budget := budget) (x := (W, y)) (limits := ⟨W₀.admits, batches, queries, bitChecks⟩) u e form rfl rfl n k form' room
  exact this
namespace ReadyAt
section
variable (r : S.ReadyAt H W W₀ y certs tails x n)
include r
theorem found (batches queries bitChecks) : let A := S.under x n; HoldsInEveryRun ((A.dressed H ((W.named x).tagged n) first trees).service y) ⟨(W₀.admits ·.1), batches, queries, bitChecks⟩ fun h u => SearchesFind h →
    ∃ one ∈ u.published.head?, A.Opens H ((W₀.named x).tagged n) y h u.commitment one.safeguardCommitment ∧ ∀ i z, u.batches[i]? = some z → OnFiles u.published z.2.1.1 ∧
      ∃ bitCheck, KL.Passes (A.dressed H ((W.named x).tagged n) first trees) (A.later H ((W.named x).tagged n) L first trees) y (A.IsRight · y.1.1 y.2.1) h u.commitment one z bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck := by
  obtain ⟨⟨a, b, c⟩, k, o⟩ := r
  intro A; let V := (W.named x).tagged n
  refine Sealing.alone_serves (honest := A.dressed H V first trees) (A := fun r => r.2.Full 32) (C := fun _ r => r.2.Full 40) (fun _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) (fun _ _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) fun hash r finds full => ?_
  have at' mode := started (S := A) (W := V) first trees hash y mode r
  have d mode := (release_commitments (h := hash) (c := (A.dressed H V first trees).committers mode y r)).imp_right (· _ rfl)
  have one mode tape full' := Own.written_first (S := A) (L := L) first trees a k.plans b o k.meets.totals c k.sizes.2 hash finds mode r tape ⟨full, full'⟩
  have files mode q names := (prove_files (h := hash) _ ((A.dressed H V first trees).committers mode y r) q names 0).2.2
  have on mode tape texts names : OnFiles (((A.dressed H V first trees).release first y r).evaluate hash).2 (((A.dressed H V first trees).prove mode y r tape texts names).evaluate hash 0).1 := on_files rfl rfl rfl
  simp only [at'] at d files
  have start : ((A.dressed H V first trees).release first y r).evaluate hash = _ := evaluate_bind ..
  generalize DeterministicOracleAlgorithm.evaluate hash ((A.firstAt H first).release _) = made at d files start
  intro made'
  have e : made' = (made.1.commitment, [⟨made.1.weightsFile, made.1.namesFile 1, [], [], made.2.commitment, made.2.weightsFile, made.2.namesFile 1⟩]) := start
  refine ⟨_, congrArg (·.2.head?) e, ⟨⟨r, fun mode => (congrArg Prod.fst e).trans ((d mode).1.trans ?_)⟩, fun mode => ⟨(_, ⟨_, fun i => (full (4 + i.1, i.2)).trans (by simp [zeroSalts, littleEndian])⟩), (d mode).2⟩⟩, fun mode tape requests full' admits => ⟨?_, on ..⟩⟩
  · exact congrArg (fun s => ((A.firstAt H mode).model.commit A.index.pieces y.1 (A.model.tailOf _ r.1.1 0, s)).evaluate hash) (congrArg Subtype.val (dif_pos full : CodeToy.Argument.fill 32 r.2 = _)).symm
  · rw [e, (d mode).1]; exact one mode tape full' requests admits _ _ (files ..)
theorem aloneFrom (more m q a) : Sealed.FromTables (I := proofsOnly (S.Mode × Tag) (List ProofFiles) ℕ) more ((S.dressedTagged H W₀ first S.forest x n).simulator ·) ((S.dressedTagged H W first S.forest x n).service y)
    (fun batch => S.tells W y ⟨batch.mode.1, batch.members⟩) ⟨(W₀.admits ·.1), m, q, a⟩ (S.leakError H (up tails.count) m (q + more)) := by
  obtain ⟨⟨c, b, -⟩, h, own⟩ := r; let A := S.under x n
  obtain ⟨⟨u, e⟩, form⟩ := Band.laidHides (S := A) first c h.plans b (two_meets h own) h.hopes h.overflow le_rfl h.sizes.1 (sizes := A.toPair.sizes) ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ le_rfl
  have := Sealed.core (honest := (two ((W.named x).tagged n) ((W₀.named x).tagged n) y).dressed H first A.forest) (limits := ⟨_, m, q, a⟩) (x := (_, y)) u e form rfl rfl more
  exact this
theorem linkedFrom {tails' ε} (links : L.passes S.toPair H) (hopes : (S.after H L).hopeful S.atLink.toPair certs tails') (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε) {budget : LinkBudget} (room : budget.links * L.opens ≤ H.spare) (more turns queries bitChecks) :
    let trees := max S.forest S.atLink.forest
    Sealed.FromTables (I := Final.turnsAt (S.Mode × Tag)) more (fun T => ((S.dressedTagged H W₀ first trees x n).linkingSimulator (S.laterTagged H W₀ L first trees x n) T).within budget)
      (((S.dressedTagged H W first trees x n).linkingService (S.laterTagged H W L first trees x n) y).within budget) (leakWithLinks fun batch => S.tells W y ⟨batch.mode.1, batch.members⟩)
      (Limits.withLinks ⟨(W₀.admits ·.1), turns, queries, bitChecks⟩) (S.linkError H ε budget turns (queries + more)) :=
  linkedPlain (S := S.under x n) first r.1.1 r.1.2.1 r.2.1 r.2.2 (PairLinks.passes_named _ _ links) (hopes_named (x := x) hopes) rare room more turns queries bitChecks
end
variable {Z : Type} {N : Z → Names S.Mode} {frame : Bytes} {some : S.Mode} {stamp : Z → Paths.Stamp S.Mode} (r : ∀ z, S.ReadyAt H W W₀ y certs tails (N z) n) (F : S.Formed) {step : RandomizedOracleAlgorithm Z}
  {A B : Type} {modes : Modes (S.Mode × Tag) A B ℕ} {Y : Outer modes} (bridge : ∀ hash, ∀ z ∈ (step.run hash).support, Y.Bridges (S.sealingAt (N z) n frame) (stamp z) hash)
  {a b more} (adds : ∀ z, ((S.sealingAt (N z) n frame).stamped (S.indexingAt (N z) n frame some) (.refl _) ℕ (stamp z)).Asks a b) (few : step.QueryBound more)
include r
section
include F bridge
theorem serves (links : L.passes S.toPair H) (light : ∀ s, S.atLink.toPair.toils s 32) (budget turns queries bitChecks) :
    HoldsInEveryRun ((Service.after (I := Final.turnsAt (S.Mode × Tag)) step fun z => ((S.dressedTagged H W first trees (N z) n).linkingService (S.laterTagged H W L first trees (N z) n) y).within budget).recast (S.behindLinked N (fun _ => n) (fun _ => frame) some stamp fun _ => id))
      (Limits.withLinks ⟨W₀.admits, turns, queries, bitChecks⟩) fun hash v => SearchesFind hash → ∃ z, Y.Serves (S.relation y.1) (S.IsRight · y.1.1 y.2.1) (fun _ => S.slots) hash budget ((S.named (N z)).Opens H (W₀.named _) y hash) v := by
  have each z := let ⟨⟨a, b, c⟩, p, o⟩ := r z
    (Own.servesInRuns (S := S.under (N z) n) first trees a p.plans (PairLinks.passes_named _ _ links) b o p.meets.totals c p.sizes.2
      (fun b => Pair.toils_named (S := S.atLink.toPair) (N z).bound (N z).guardBound (light b)) budget turns queries bitChecks).both (Keyed.lies onCopies budget _)
  have k := Outer.holdsLinked (T := Spun.dressedTypes (S.tagged 0) H) (honest := fun z => S.dressedTagged H W₀ first trees (N z) n) (later := fun z => S.laterTagged H W₀ L first trees (N z) n) (x₀ := y) (Good := SearchesFind) (Y := fun _ => Y)
    (right' := (S.IsRight ·.1 y.1.1 y.2.1)) (Opens := fun z => (S.under (N z) n).Opens H ((W₀.named _).tagged _) y) (X := fun z => S.sealingAt (N z) n frame) (N := fun z => S.indexingAt (N z) n frame some) (a := W₀.admits) (a' := (W₀.admits ·.1)) (named := .refl _)
    (relation := S.relation y.1) (right := (S.IsRight · y.1.1 y.2.1)) (slots := fun _ => S.slots) (kept := fun _ => id) (fun z => linkedTagged S H W₀ L first trees (N z) n) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun z => (honestAt (N z) n F frame · _)) bridge (fun _ _ _ => id) each
  intro run hash view seen finds
  obtain ⟨z, -, w, ⟨one, m, a, b⟩, rfl⟩ := k run hash view seen finds
  exact ⟨z, one, m, ⟨a.1.imp fun _ a m => a (m, someTag), fun m => a.2 (m, someTag)⟩, b⟩
theorem servesAlone (L : PairLinks) (batches queries bitChecks) :
    HoldsInEveryRun ((Service.after (I := proofsOnly (S.Mode × Tag) (List ProofFiles) ℕ) step fun z => (S.dressedTagged H W first trees (N z) n).service y).recast (S.behind N (fun _ => n) (fun _ => frame) some stamp fun _ => id)) ⟨W₀.admits, batches, queries, bitChecks⟩ fun hash v =>
      SearchesFind hash → ∃ z, Y.ServesAlone (S.relation y.1) (S.IsRight · y.1.1 y.2.1) (fun _ => S.slots) hash ((S.named (N z)).Opens H (W₀.named _) y hash) v := by
  have k := Outer.holdsAlone (T := Spun.dressedTypes (S.tagged 0) H) (honest := fun z => S.dressedTagged H W first trees (N z) n) (later := fun z => S.laterTagged H W L first trees (N z) n) (x₀ := y) (Good := SearchesFind) (Y := fun _ => Y)
    (right' := (S.IsRight ·.1 y.1.1 y.2.1)) (Opens := fun z => (S.under (N z) n).Opens H ((W₀.named _).tagged _) y) (X := fun z => S.sealingAt (N z) n frame) (N := fun z => S.indexingAt (N z) n frame some) (a := W₀.admits) (a' := (W₀.admits ·.1)) (named := .refl _)
    (relation := S.relation y.1) (right := (S.IsRight · y.1.1 y.2.1)) (slots := fun _ => S.slots) (kept := fun _ => id) (fun z => linkedTagged S H W L first trees (N z) n) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun z => (honestAt (N z) n F frame · _)) bridge (fun _ _ _ => id)
    fun z => (r z).found first trees batches queries bitChecks
  intro run hash view seen finds
  obtain ⟨z, -, w, ⟨one, m, a, b⟩, rfl⟩ := k run hash view seen finds
  exact ⟨z, one, m, ⟨a.1.imp fun _ a m => a (m, someTag), fun m => a.2 (m, someTag)⟩, b⟩
end
include adds few
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
theorem hides {tails' ε} (links : L.passes S.toPair H) (hopes : (S.after H L).hopeful S.atLink.toPair certs tails') (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε) {budget : LinkBudget} (room : budget.links * L.opens ≤ H.spare) (turns queries bitChecks) :
    let trees := max S.forest S.atLink.forest; let R := S.behindLinked N (fun _ => n) (fun _ => frame) some stamp fun _ => id
    let s := (Service.after (I := Final.turnsAt (S.Mode × Tag)) step fun z => ((S.dressedTagged H W first trees (N z) n).linkingService (S.laterTagged H W L first trees (N z) n) y).within budget).recast R
    s.AsksAtMost (more + S.toPair.sizes.start + a) (S.toPair.batchEffort + S.atLink.toPair.sizes.start + b) 0 ∧
    ZeroKnowledgeBy (R.simulator (ServiceSimulator.after (I := Final.turnsAt (S.Mode × Tag)) step fun z T => ((S.dressedTagged H W₀ first trees (N z) n).linkingSimulator (S.laterTagged H W₀ L first trees (N z) n) T).within budget)) s (leakWithLinks (S.tells W y))
      (Limits.withLinks ⟨W₀.admits, turns, queries, bitChecks⟩) (S.linkError H ε budget turns (queries + turns * b + a + more)) :=
  ⟨Recast.asks (Recast.Asks.behind fun z => (adds z).withLinks _) (.after few fun z => let ⟨⟨c, _⟩, p, _⟩ := r z; asksWithLinks (S := S.under (N z) n) first _ c (Pair.atLink_passes c (some_rule p.plans p.meets)) _ budget),
    Outer.hidesLinked (named := .refl _) (a := W₀.admits) (told := S.tells W y) adds (fun _ _ _ => id) (fun _ _ _ => rfl) (Sealed.hides few fun z => (r z).linkedFrom first links hopes rare room more turns (queries + turns * b + a) bitChecks)⟩
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
theorem hidesAlone (batches queries bitChecks) : let R := S.behind N (fun _ => n) (fun _ => frame) some stamp fun _ => id
    ZeroKnowledgeBy (R.simulator (ServiceSimulator.after (I := proofsOnly (S.Mode × Tag) (List ProofFiles) ℕ) step fun z T => (S.dressedTagged H W₀ first S.forest (N z) n).simulator T))
      ((Service.after (I := proofsOnly (S.Mode × Tag) (List ProofFiles) ℕ) step fun z => (S.dressedTagged H W first S.forest (N z) n).service y).recast R) (S.tells W y) ⟨W₀.admits, batches, queries, bitChecks⟩
      (S.leakError H (up tails.count) batches (queries + batches * b + a + more)) :=
  Outer.hidesAlone (named := .refl _) (a := W₀.admits) (told := S.tells W y) adds (fun _ _ _ => id) (fun _ _ _ => rfl) (Sealed.hides few fun z => (r z).aloneFrom first more batches (queries + batches * b + a) bitChecks)
end ReadyAt
end KL.Spun
