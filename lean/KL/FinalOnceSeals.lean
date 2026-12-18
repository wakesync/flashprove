-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceSeals.lean: under all keys each batch shows the indexers' seals, and they may be published. After KL/FinalKeyedSeals and FinalKeyedOwnSeal. -/
import KL.FinalKeyedSeals
import KL.FinalKeyedOwnSeal
import KL.FinalOnceRooms
import KL.FinalOnceJudgeServe
noncomputable section
namespace KL.Paths.Indexing
open FlashProve FlashProve.Compiler VerifiableInference
variable {Mode Tag M R V Z : Type} {W S : Z → Type} {modes : ∀ x, Modes (Mode × Tag) (W x) (S x) V} (X : ∀ x, Sealing (modes x)) (N : Z → Indexing Mode Tag) (z : Z → Stamp Mode) (named : M ≃ Mode × Tag) (d : DeterministicOracleAlgorithm Z)
/-- Tag and packed seals that the indexers make for this mode. -/
def packed (hash : Hash) (mode : Mode) : Tag × Bytes := let x := d.evaluate (endRule.on hash); let own := (N x).own hash mode; (own.1, (z x).pack mode own.2)
theorem shownBehind (s : Z → Service (proofsOnly M (List ProofFiles) R)) (change limits) :
    HoldsInEveryRun ((((Service.after d.asExperimentStep s).recast (Sealing.behind named R X N z fun _ => id)).onRequests change).underRule endRule) limits fun hash view => ∀ y ∈ view.batches, y.2.1.1 = packed N z d hash y.1 := by
  have k := HoldsInEveryRun.onRequests (change := change) (admits := limits.admits) (Recast.holdsBehind (R := fun x => (X x).stamped (N x) named R (z x)) (back := fun m => (named m).1) (part := fun f x => (f.2.1, x.2)) (same := fun _ => rfl) (kept := fun _ => id) (first := d.asExperimentStep)
    (limits := { limits with admits _ _ := True }) (admits := fun _ _ => True) (G := fun _ _ _ => True) (fun _ _ _ _ _ => trivial) (fun _ => rfl) (fun _ _ _ _ _ => trivial) fun x => all (s x) _) fun _ _ _ => trivial
  suffices k' : HoldsInEveryRun (((Service.after d.asExperimentStep s).recast (Sealing.behind named R X N z fun _ => id)).onRequests change) limits fun h v => SearchesFind h → ∀ hash, endRule.on hash = h → ∀ y ∈ v.batches, y.2.1.1 = packed N z d hash y.1 from
    fun run h view seen => Compiler.Proof.underRule_of_found k' (fun _ _ _ => id) run h view seen h rfl
  intro run h v seen _ hash e y m
  obtain ⟨x, r, u, -, a⟩ := k run h v seen
  have ex : d.evaluate h = x := ((PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ r)).symm
  obtain ⟨w, -, b⟩ := List.mem_map.1 (show _ ∈ (((X x).stamped (N x) named R (z x)).view h u).batches by rw [← (congrArg ServiceView.batches a :)]; exact List.mem_map_of_mem m)
  rw [← (congrArg (·.2.1) b :), ← (congrArg (·.1) b :)]; subst e ex; simp only [Recast.shown, Sealing.stamped, Sealing.recast, packed, own, evaluate_bind, evaluate_pure]
theorem shownBehindLinked (s : Z → Service ((proofsOnly M (List ProofFiles) R).withLinks (List ProofFiles))) (change limits) :
    HoldsInEveryRun (((Service.after d.asExperimentStep s).recast (Sealing.behindLinked named R X N z fun _ => id)).onRequests change) limits fun h view => SearchesFind h →
      ∀ hash, endRule.on hash = h → ∀ y ∈ view.batches, ∀ file, y.2.1 = some (.inl file) → ∃ mode ∈ y.1, file.1 = packed N z d hash mode := by
  have k := HoldsInEveryRun.onRequests (change := change) (admits := limits.admits) (Recast.holdsBehind (R := fun x => ((X x).stamped (N x) named R (z x)).withLinks (List ProofFiles)) (back := Option.map fun m => (named m).1)
    (part := fun | some (.inl f) => fun x => (f.2.1, x.2) | _ => id) (same := fun _ => rfl) (kept := fun _ => id) (first := d.asExperimentStep) (limits := { limits with admits _ _ := True }) (admits := fun _ _ => True) (G := fun _ _ _ => True)
    (fun _ _ _ _ _ => trivial) (fun _ => funext fun | none | some (.inl _) | some (.inr _) => rfl) (fun _ _ _ _ _ => trivial) fun x => all (s x) _) fun _ _ _ => trivial
  intro run h v seen _ hash e y m file is
  obtain ⟨x, r, u, -, a⟩ := k run h v seen
  have ex : d.evaluate h = x := ((PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ r)).symm
  obtain ⟨⟨mode, f, l⟩, -, b⟩ := List.mem_map.1 (show _ ∈ ((((X x).stamped (N x) named R (z x)).withLinks _).view h u).batches by rw [← (congrArg ServiceView.batches a :)]; exact List.mem_map_of_mem m)
  have c := (congrArg (·.2.1) b).trans is
  rw [← (congrArg (·.1) b :)]; subst e ex
  rcases mode with _ | mode <;> rcases f with _ | f | f <;> simp only [Recast.shown, Recast.withLinks, Sealing.stamped, Sealing.recast, evaluate_bind, evaluate_pure] at c <;> cases c
  exact ⟨_, rfl, rfl⟩
end KL.Paths.Indexing
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal
/-- The batch's tag, and its seal with those of the one-time programs, as the indexers make them. -/
def Setup.ownSeals (setup : Setup) (hash : Hash) (places : setup.Places) : Tag × Bytes := let own := setup.indexing.own hash places
  (own.1, setup.outer.pack places own.2 (setup.outer.make.evaluate (endRule.on hash)))
def Rooms.ownSeals {kinds} (rooms : Rooms kinds) (hash : Hash) (places : rooms.Places) : Tag × Bytes := let own := rooms.indexing.own hash places
  (own.1, rooms.outer.pack places own.2 (rooms.outer.make.evaluate (endRule.on hash)))
/-- Tags and seals of the batches, and of the one-time programs. -/
def allSeals {Mode : Type} (N : Indexing Mode Tag) (make : DeterministicOracleAlgorithm Stamps) : DeterministicOracleAlgorithm ((Mode → Tag × Bytes) × (Bool → Tag × Bytes)) := do
  let own ← seals N; let made ← make; pure (own, fun guard => ((made guard).tag, (made guard).sealed))
namespace Once
namespace Proof
theorem made (setup : Setup) (a b) : (setup.sealingUnder { setup.own with oneTime := a, safeguardOneTime := b }).make = setup.sealing.make := by obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> rfl
end Proof
/-- **Tag and seals of each batch are the indexers'**, on one copy and with renewals. -/
theorem sealsAreTheIndexers [Lifetime] {setup : Setup} (provider : Provider setup) {safeguard weights} (routine : Routine setup provider.plans safeguard weights) :
    (HoldsInEveryRun (provider.onceService routine) provider.limits fun hash view => ∀ shown ∈ view.batches, shown.2.1.1 = setup.ownSeals hash shown.1) ∧
    ∀ budget, HoldsInEveryRun (provider.onceServiceWithLinks routine budget) provider.limitsWithLinks fun hash view => ∀ shown ∈ view.batches, ∀ file, shown.2.1 = some (.inl file) → ∃ places ∈ shown.1, file.1 = setup.ownSeals hash places := by
  have e : Indexing.packed (setup.indexingUnder <| setup.stamping.bytes ·) setup.stamping.stamp setup.outer.make = setup.ownSeals := funext₂ fun h m =>
    congrArg (fun f : setup.Places → DeterministicOracleAlgorithm (Paths.Indexed Tag) => let x := (f (Final.Proof.facts setup).2.1.some).evaluate (endRule.on h); (x.tag, setup.outer.pack m x.sealed (setup.outer.make.evaluate (endRule.on h)))) (Proof.made setup ..)
  rw [← e]
  exact ⟨Indexing.shownBehind (setup.sealingUnder <| setup.stamping.bytes ·) _ _ (.refl _) setup.outer.make _ _ provider.limits, fun budget =>
    have k := Indexing.shownBehindLinked (setup.sealingUnder <| setup.stamping.bytes ·) (setup.indexingUnder <| setup.stamping.bytes ·) setup.stamping.stamp (.refl _) setup.outer.make _ (setup.kernel.scores provider.firstClass weights).tag provider.limitsWithLinks
    fun run h view seen => Compiler.Proof.underRule_of_found (service := provider.onceRenewing routine budget) k (fun _ _ _ => id) run h view seen h rfl⟩
variable {setup : Setup} (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard weights} (routine : Routine setup provider.plans safeguard weights)
include formed samePlans
/-- **Statement 5 with all seals published**, for one setup. The adversary has 2^49 queries less. -/
theorem zeroKnowledge_sealsShown [Lifetime] :
    (let shown := Recast.telling (keyedBatches setup.Places) (allSeals setup.indexing setup.outer.make);
      ZeroKnowledgeBy (shown.simulator standIn.onceSimulator) (((provider.onceAlone routine).recast shown).underRule endRule) (provider.leakWithBits safeguard weights) { provider.limits with queries := 2 ^ 64 - 2 ^ 49 } (keyedHidingError setup)) ∧
    ∀ budget, provider.Renews budget → let shown := Recast.telling (keyedTurns setup.Places) (allSeals setup.indexing setup.outer.make)
      ZeroKnowledgeBy (shown.simulator (standIn.onceSimulatorWithLinks budget)) (((provider.onceRenewing routine budget).recast shown).underRule endRule) (provider.leakWithLinks safeguard weights)
        { provider.limitsWithLinks with queries := 2 ^ 64 - 2 ^ 49 } (keyedHidingErrorWithLinks setup) :=
  have own : (seals setup.indexing).asExperimentStep.QueryBound (2 ^ 48) := Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ ((Keyed.Proof.cheap formed.1).1 _)
  have few : (allSeals setup.indexing setup.outer.make).asExperimentStep.QueryBound (2 ^ 49) :=
    ManyProofsKit.qb_mono (by norm_num) (Ride.qb_bind (q := 2 ^ 42) (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (PublicFiles.cheap formed setup.accepted).1) _ _ own)
  ⟨fun run => ((Recast.telling_hides few (show _ ≤ 2 ^ 64 by norm_num) (Proof.hidesAlone formed provider standIn samePlans routine)).underRule endRule_rare run).imp_left (·.trans (Proof.aloneSmall provider le_rfl le_rfl (by norm_num))),
    fun _ renews run => ((Recast.telling_hides few (show _ ≤ 2 ^ 64 by norm_num) (Proof.hidesRenewing formed provider standIn samePlans routine renews)).underRule endRule_rare run).imp_left (·.trans (Proof.renewingSmall renews.2.2.1 (by norm_num)))⟩
/-- **Statements 4 and 5 with notes for the refused**, on one copy: beside the notes all is served as in statement 4, a note alone is rejected, and the adversary has 2^15 queries less. -/
theorem notesForTheRefused : let notes := refusing setup.Places; let service := ((provider.onceAlone routine).recast notes).underRule endRule
    (HoldsInEveryRun service provider.limits fun hash view => ∃ served, provider.OnceServed safeguard weights hash served ∧ view = notes.view (endRule.on hash) served) ∧
    (∀ hash commitment prompt output key sealed note, (setup.onceVerify commitment prompt output (key, sealed, { CodeToy.Argument.noFiles with client := note }, none, none)).evaluate hash = false) ∧
    ZeroKnowledgeBy (notes.simulator standIn.onceSimulator) service (provider.leakWithBits safeguard weights) { provider.limits with queries := 2 ^ 64 - 2 ^ 15 } (keyedHidingError setup) := by
  refine ⟨fun run h view seen => ?_, fun h c p o key sealed note => (evaluate_underRule ..).trans ((Klv.some_eq ..).trans ?_), fun run => ?_⟩
  · have k := Recast.holds (R := refusing setup.Places) (admits := provider.limits.admits) (G := fun _ _ => True) (fun _ _ _ => id) (fun _ _ _ _ => trivial) (Proof.servesAlone formed provider routine)
    refine Compiler.Proof.underRule_of_found (property := fun h v => ∀ hash, endRule.on hash = h → ∃ u, provider.OnceServed safeguard weights hash u ∧ v = (refusing setup.Places).view h u)
      (fun run h v seen finds hash e => let ⟨u, a, b⟩ := k run h v seen; ⟨u, a.1 finds hash e, b⟩) (fun _ _ log y hash e => ?_) run h view seen h rfl
    obtain ⟨u, a, rfl⟩ := y hash e; exact ⟨{ u with queryLog := log }, a, rfl⟩
  · rw [Outer.check, Check.at_bind]
    cases e : Check.at _ (setup.outer.batch ..); exacts [rfl, nomatch Outer.zero e]
  have few : provider.batchLimit ≤ 2 ^ 15 := min_le_right ..
  have k := Recast.hides (R := refusing setup.Places) (limits := { provider.limits with queries := 2 ^ 64 - 2 ^ 15 }) (admits := provider.limits.admits) (a := 0) (b := 1) (fun _ _ _ => id) (fun _ _ => rfl)
    ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩ fun run => Proof.hidesAlone formed provider standIn samePlans routine ⟨run.scheduler, run.adversary, run.batchCount, run.fits,
      fun c p => (run.bounded c p).mono (show 2 ^ 64 - 2 ^ 15 + provider.batchLimit * 1 + 0 ≤ 2 ^ 64 by omega) le_rfl, run.few⟩
  exact (k.underRule endRule_rare run).imp_left (·.trans (Proof.aloneSmall provider le_rfl le_rfl (by norm_num)))
end Once
namespace Rooms.Once
variable [Lifetime] {kinds : ℕ → Bool} {rooms : Rooms kinds} (provider : rooms.Provider) {safeguard weights} (routine : Rooms.Routine provider.toStaff safeguard weights) (picks : provider.PicksBy routine) (budget : LinkBudget)
include picks
/-- **The same for rooms**, at the room that ran. -/
theorem sealsAreTheIndexers :
    HoldsInEveryRun (provider.onceService routine budget) provider.limits fun hash view => ∀ shown ∈ (asRun view).batches, ∀ file, shown.2.1 = some (.inl file) → ∃ places ∈ shown.1, file.1 = rooms.ownSeals hash places := by
  have e : Indexing.packed (rooms.indexingUnder <| rooms.stamping.bytes ·) rooms.stamping.stamp rooms.outer.make = rooms.ownSeals := funext₂ fun h m => by
    have (a b) room : ((rooms.setup room).sealingUnder (Seal.at { rooms.own with oneTime := a, safeguardOneTime := b } room)).make = (rooms.setup room).sealing.make := by
      have k (s : Setup) (x y a b) : (s.sealingUnder { s.own with frame := x, safeguardFrame := y, oneTime := a, safeguardOneTime := b }).make = s.sealing.make := by obtain ⟨⟨_, _, _ | _⟩, _⟩ := s <;> rfl
      exact k ..
    simp only [Indexing.packed, ownSeals, Indexing.own, indexingUnder, indexing, stamping, stamped, Seal.stamped, this]; rfl
  let labels := Cards.Rooms.scores provider.troupe provider.firstClass weights
  let inner : Limits (Option rooms.Places) := Limits.withLinks ⟨(Rooms.Proof.adopting routine).troupe.Fits (weights, safeguard), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
  have k := Routing.holds (I := keyedTurns rooms.Places) (limits := { inner with admits m l := inner.admits m (l.map (labels.tag m)) }) (Keyed.Proof.keeps provider routine picks)
    (Indexing.shownBehindLinked (rooms.sealingUnder <| rooms.stamping.bytes ·) (rooms.indexingUnder <| rooms.stamping.bytes ·) rooms.stamping.stamp rooms.named rooms.outer.make (fun made => routine.bareUnder (rooms.stamping.bytes made) budget) labels.tag _)
  rw [e] at k
  exact fun run h view seen => Compiler.Proof.underRule_of_found (fun run h v seen finds => (k run h v seen).1 finds) (fun _ _ _ => id) run h view seen h rfl
/-- **Statement 5 with the seals of all rooms published.** -/
theorem zeroKnowledge_sealsShown (formed : rooms.FormedOnce) (other : rooms.Staff) (same : other.plans = provider.plans) (renews : provider.Renews budget) : let shown := Recast.telling rooms.keyedInterface (allSeals rooms.indexing rooms.outer.make)
    ZeroKnowledgeBy (shown.simulator (other.onceSimulator budget)) (((provider.onceRenewing routine budget).recast shown).underRule endRule) (provider.leak safeguard weights)
      { provider.limits with queries := 2 ^ 64 - 2 ^ 54 } (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) := by
  have own : (seals rooms.indexing).asExperimentStep.QueryBound (2 ^ 53) := by
    refine Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (ManyProofsKit.qb_mono ?_ (Ride.qb_mapM (fun room => (Final.Keyed.Proof.cheap (formed.1 room).1).1 _) _))
    have := rooms.few; rw [List.length_finRange]; show _ ≤ 2 ^ 53; omega
  have few : (allSeals rooms.indexing rooms.outer.make).asExperimentStep.QueryBound (2 ^ 54) :=
    ManyProofsKit.qb_mono (by norm_num) (Ride.qb_bind (q := 2 ^ 42) (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (cheap formed).1) _ _ own)
  exact fun run => ((Recast.telling_hides few (show _ ≤ 2 ^ 64 by norm_num) (Proof.hides formed provider routine picks renews other same)).underRule endRule_rare run).imp_left
    (·.trans (Final.Keyed.Proof.smallLinked renews.2.1 le_rfl (by omega) (.inr rfl)))
end Rooms.Once
end KL.Final
