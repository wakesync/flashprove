-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRequestPublished.lean: the statements of FlashProve 0.16.0 for the system that hands each client the revealed bits of its request. After KL/FinalOncePublished. -/
import KL.PublishedBitsProver
import KL.PublishedBitsKit
import KL.QuietBits
import KL.FinalBitsSealed
import KL.FinalPlans
noncomputable section
namespace KL.Final
open KL.Paths FlashProve FlashProve.Compiler VerifiableInference Bits
open scoped Classical
/-- The bits that the safeguard reveals on a request. A well-formed request has just one such value (Proof.oneVerdict). -/
def PublicFiles.bitsOf (files : PublicFiles) (weights : files.Weights) (safeguard : files.Safeguard) (prompt output : List Token) : ℕ := Classical.epsilon (files.IsVerdict weights safeguard prompt output)
/-- The definitions of 0.16.0 have one commitment and no bits in a request. So a proof brings the bits with their opening, and its files name the safeguard's commitment. -/
abbrev PublicFiles.ProofWithBits (files : PublicFiles) : Type := files.KeyedProof × ℕ × Bytes
def PublicFiles.verifyWithBits (files : PublicFiles) (commitment : Commitment) (prompt output : List Token) (proof : files.ProofWithBits) : DeterministicOracleAlgorithm Bool :=
  files.requestVerifier.verify (commitment, proof.1.2.2.1.safeguardCommitment) ⟨prompt, output, proof.2.1⟩ (proof.1, proof.2.2)
namespace Provider
variable {setup : Setup} (provider : Provider setup) (routines : provider.Routines)
def noProofWithBits (places : setup.Places) : setup.ProofWithBits := (noProof places, 0, [])
def openedAnew (weights : setup.Weights) (r : setup.kernel.Both provider.planned × Salts) (text : List Token × List Token) : RandomizedOracleAlgorithm (setup.KeyedProof × Bytes) :=
  setup.outer.anewOpened (T := Spun.dressedTypes (setup.kernel.tagged 0) provider.planned) (fun made => setup.sealingUnder (setup.stamped setup.own made)) (fun made => setup.indexingUnder (setup.stamped setup.own made)) setup.outer.stamp (.refl _) setup.outer.make
    (provider.stampedBy (routines weights).2.tables) (weights, (routines weights).1) r provider.somePlaces text
/-- A step: the prover finds the bits in the prompt's first word. -/
def bitsAhead : ArgumentSystem :=
  { provider.onceSystemBy routines with
    Proof := setup.ProofWithBits
    prove weights r prompt output := ((provider.openedAnew routines weights r (prompt.tail, output)).underRule endRule).bind fun made => .done (made.1, prompt.headD 0, made.2)
    verify := setup.verifyWithBits }
/-- **The system with bits**: the defined prover, which also hands out the bits and their opening, and the verifier of requests. -/
def requestSystemBy : ArgumentSystem :=
  { provider.bitsAhead routines with
    prove weights r prompt output := if setup.allows prompt ∧ setup.ValidOutput weights prompt output then
      (provider.bitsAhead routines).prove weights r (setup.bitsOf weights (routines weights).1 prompt output :: prompt) output else pure (noProofWithBits provider.somePlaces)
    verify := setup.verifyWithBits }
def bitsAheadSimulator (formed : setup.Formed) (places : setup.Places) := (setup.outer.counter someTag places).simulator (provider.opensBelow formed setup.stamping fun _ => id).simulator
  (toldBits (servedSlots <| some ·) ([], []) none) fun x => toldBits (servedSlots <| some ·) ([true], [0]) (some (x.1.headD 0))
end Provider
end KL.Final
namespace KL.Published
open KL.Klv KL.Final FlashProve0160 FlashProve0160.Bridge FlashProve0160.AtEveryRequest
open scoped ENNReal Classical
variable {setup : Final.Setup} (scoreClass : ℕ) (head : List Token)
def requestBy (provider : Provider setup) (routines : provider.Routines) : ArgumentSystem :=
  toPublished (behind (provider.requestSystemBy routines) (scoreClass :: head) fun weights tokens => setup.nextToken weights (head ++ tokens))
variable (setup) in
/-- Our set of requests: well formed, at a score and temperature that the files list. It doesn't read the weights. -/
def CanServeListed (weights : setup.Weights) (prompt output : List Token) : Prop := setup.allows (scoreClass :: head ++ prompt) ∧ CanServe setup scoreClass head weights prompt output
/-- As KeyedSmall‡; the error of 0.16.0 is kept for fewer proofs. -/
def SmallWithBits (provider : Provider setup) (error : ℕ → ℕ → ℝ≥0∞) : Prop := ∀ asked replies, asked ≤ finalVerifierQueries → replies ≤ provider.batchLimit →
  error asked replies ≤ keyedHidingError setup ∧ (replies ≤ (if tier setup.schedules.pair = 2 ^ 48 then 860 else 800) → error asked replies ≤ finalZeroKnowledgeError)
namespace Proof
section
open FlashProve FlashProve.Compiler VerifiableInference CommitAndProve Paths Bits
theorem opened_hides {Mode Tag G Q Z W S : Type} {T : ServiceTypes} {Tape : T.Mode → Type} {protocol : Z → T.Mode → Protocol T.Weights G ℕ} {modes : Modes (Mode × Tag) W S ℕ} {Y : Outer modes} {W' S' : Z → Type} {modes' : ∀ x, Modes (Mode × Tag) (W' x) (S' x) ℕ}
    {X : ∀ x, Sealing (modes' x)} {N : Z → Indexing Mode Tag} {z : Z → Paths.Stamp Mode} {named : T.Mode ≃ Mode × Tag} {first : DeterministicOracleAlgorithm Z} {honest : ∀ x, T.Weights → Compiler.Honest (protocol x) Q Tape ℕ} {secrets : T.Weights → Q}
    {mode rule blank V ζ told next sample commit prove verify claim} {B : CommitAndProve.Simulator 256 Unit _ _ (Y.Proof × ℕ × Bytes)} : let A : VerifiableInference.ArgumentSystem := ⟨T.Weights, Unit, told, T.Randomness, Y.Proof × ℕ × Bytes, next, sample, commit, prove, verify⟩
    (∀ w h y, sample.run h = (honest y w).sample.run (rule.on h) ∧ ∀ r, (commit w r).evaluate h = (((honest y w).release (honest y w).first (secrets w) r).evaluate (rule.on h)).1) →
    (∀ w r p o, claim w p o → (prove w r p o = ((Y.anewOpened X N z named first (honest · w) (secrets w) r mode (p.tail, o)).underRule rule).bind fun π => .done (π.1, p.headD 0, π.2)) ∧ ∀ h y tag, let m := named.symm (mode, tag)
      ((honest y w).relation (secrets w) m p.tail o ∧ 0 < (protocol y m).slots) ∧ ∀ tape, (honest y w).slot tape 0 = 0 ∧ (((honest y w).prove m (secrets w) r tape [(p.tail, o)] fun _ => littleEndian 32 0).evaluate h 0).1.weights.head? = some 0) →
    let D w := (Y.counter blank mode).argument (Ix := T.Weights) ((Outer.served X N z named first honest secrets rule w).withBits () openingAt seatOf) V
    ((∀ w E, E.IsValid (A.asRelation claim) w → PrivacyFor (A.asRelation claim) (D w) B ζ w E) → HasStrongIndexPrivacyWith (A.asRelation claim) A.asArgument B ζ) ∧
    ∀ w p o, claim w p o → ∀ h, ∀ r ∈ (sample.run h).support, ∀ π ∈ ((prove w r p o).run h).support, ∃ key ∈ (((D w).C w).run h).support, key.1 = (commit w r).evaluate h ∧ π ∈ (((D w).P key.2 (p, o) ()).run h).support := by
  intro A a b D
  have proves w r (x : List ℕ × List ℕ) h (v : claim w x.1 x.2) : (prove w r x.1 x.2).run h = ((D w).P (Outer.keyAt X N z named first honest secrets rule (rule.on h) w r) x ()).run h :=
    (congrArg (·.run h) (b w r _ _ v).1).trans ((Ride.run_map ..).trans (Outer.anew_opened w r x h ((b w r _ _ v).2 _)))
  refine ⟨fun k => rekeyed (A := byIndex D V) (fun h key => ⟨key.1, Outer.keyAt X N z named first honest secrets rule (rule.on h) key.1 key.2⟩) (fun w h => ?_) (fun w h key m y _ v => ?_) fun w E v => ByIndex.privacy (k w E v), fun w p o v h r m π m' => ?_⟩
  · refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Outer.start_opened w w h)).trans ?_)
    erw [run_commit A w h, (a w h _).1, PMF.map_comp, PMF.bind_map]; exact congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure (Prod.ext ((a w h _).2 r).symm rfl))
  · erw [run_commit A w h] at m; obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact (run_prove A w r y h).trans (proves w r y h v)
  exact ⟨_, Outer.start_opened w w h ▸ (PMF.mem_support_map_iff ..).2 ⟨r, (a w h _).1 ▸ m, rfl⟩, ((a w h _).2 r).symm, proves w r (p, o) h v ▸ m'⟩
variable {setup : Final.Setup} (formed : setup.FormedOnce) (provider : Provider setup) (routines : provider.Routines)
open Final.Proof Final.Keyed.Proof
abbrev HoldsAhead (w : setup.Weights) (p o : List ℕ) : Prop := setup.Holds w (routines w).1 ⟨p.tail, o, p.headD 0⟩
theorem bitsOf_holds {w s p o} (fit : setup.WellFormed p o) : setup.IsVerdict w s p o (setup.bitsOf w s p o) := Classical.epsilon_spec (oneVerdict setup w s fit).exists
theorem admitted {p o} (fit : setup.WellFormed p o) : provider.tables.admits provider.somePlaces [⟨0, p, o⟩] ∧ 0 < setup.schedules.slots :=
  ⟨(provider.admits ..).2 (provider.takesAnyOne _ _ fit), by have := provider.takesAnyOne _ _ fit; obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> exact this.1⟩
theorem openedBoth (V) {ζ B} : let A := provider.bitsAhead routines
    let D w := (setup.outer.counter someTag provider.somePlaces).argument (Ix := setup.Weights) ((((provider.bareBehind setup.stamping (routines w).2).recast (Setup.addingBehind setup.stamping fun _ => id)).underRule endRule).withBits () openingAt seatOf) V
    ((∀ w E, E.IsValid (A.asRelation (HoldsAhead provider routines)) w → PrivacyFor (A.asRelation (HoldsAhead provider routines)) (D w) B ζ w E) → HasStrongIndexPrivacyWith (A.asRelation (HoldsAhead provider routines)) A.asArgument B ζ) ∧
    ∀ w p o, HoldsAhead provider routines w p o → ∀ h, ∀ r ∈ (A.sampleCommitmentRandomness.run h).support, ∀ π ∈ ((A.prove w r p o).run h).support,
      ∃ key ∈ (((D w).C w).run h).support, key.1 = (A.commit w r).evaluate h ∧ π ∈ (((D w).P key.2 (p, o) ()).run h).support :=
  opened_hides (T := Spun.dressedTypes (setup.kernel.tagged 0) provider.planned) (Y := setup.outer) (first := setup.outer.make) (honest := fun made w => provider.stampedBy (routines w).2.tables made)
    (fun w h y => ⟨samplesOnce provider routines w h y, fun r => commitsOnce provider routines w h r y⟩)
    fun _ r _ _ v => ⟨rfl, fun _ _ _ => ⟨⟨(relation_iff ..).2 v.2.1, (admitted provider v.2.1.1).2⟩, fun _ => ⟨rfl, files_mark.1 fun _ _ _ _ => rfl⟩⟩⟩
abbrev priced (q n : ℕ) : ℝ≥0∞ := setup.kernel.leakError provider.planned (up provider.plans.tails.count) n (q + n * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + 2 ^ 42) + 1 / 2 ^ 250 + VerifiableInference.openingPrice q n (2 ^ 24)
include formed
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesWithBits (standIn : Provider setup) (same : standIn.plans = provider.plans) : HasStrongIndexPrivacyWith ((provider.bitsAhead routines).asRelation (HoldsAhead provider routines)) (provider.bitsAhead routines).asArgument
    (standIn.bitsAheadSimulator formed.1 provider.somePlaces) (priced provider) := (openedBoth provider routines fun _ _ _ => .pure false).1 fun w E valid q U n few => by
  have c := PublicFiles.cheap formed setup.accepted
  have zk := (Final.Once.Proof.addedBehind (step := setup.stamping) formed.1 provider standIn same (routines w).2 (fun _ => id) c.1 c.2 n q n).underRule endRule_rare
  have turns N := fun v x (_ : Unit) (lt : (CommitAndProve.View.sessions v).length < N) (_ : E v = some (x, ())) => Counter.inTurns_first (D := setup.outer.counter someTag provider.somePlaces) (budget := fun _ => ⟨0, N⟩) rfl (fun _ => le_rfl) _ x lt
  have order (l : List (ClientRequest × Bool)) : ((l.zipIdx.filter (·.1.2)).map (·.2)).Pairwise (· ≤ ·) := List.pairwise_map.2 ((List.pairwise_map.1 (by rw [List.zipIdx_map_snd]; exact List.pairwise_le_range' ..)).filter _)
  refine (Counter.privacyFor (D := setup.outer.counter someTag provider.somePlaces) (R := (provider.bitsAhead routines).asRelation (HoldsAhead provider routines)) (i := w) (Z := E) (V := fun _ _ _ => .pure false) (budget := fun _ => ⟨0, n⟩)
    (ζ := fun q' n' => if q' = q ∧ n' = n then priced provider q n else 1) (atLink := ([], [])) (atBatch := fun _ => ([true], [0])) (blank := none) (leak := setup.kernel.tells provider.tables (w, (routines w).1)) (limits := ⟨provider.tables.admits, n, q, n⟩) (bits := fun x => some (x.1.headD 0)) (standIn.opensBelow formed.1 setup.stamping fun _ => id)
    (((Service.EvenFrom.after (fun _ => evenAlone _ _ _) _).recast _ fun _ _ => ⟨rfl, rfl⟩).underRule _) (fun _ => rfl)
    (fun b _ m => (PMF.mem_support_pure_iff ..).1 m ▸ order _) le_rfl zk (fun _ => ⟨⟨rfl, rfl⟩, nofun⟩)
    (fun v x _ e => ?_) (fun N => ⟨fun _ => N, turns N⟩) (fun q' n' => ?_) q U n few).imp_left (·.trans_eq (if_pos ⟨rfl, rfl⟩))
  · obtain ⟨-, fit, right⟩ := valid _ _ _ e
    obtain ⟨ok, lt⟩ := admitted provider fit.1
    refine ⟨rfl, ⟨ok, _, congrArg (fun bit => PMF.pure (([bit], [0]), _)) (decide_eq_true ((relation_iff setup w ..).2 fit)), ?_⟩, nofun⟩
    rintro _ (_ | ⟨_, ⟨⟩⟩)
    exact (List.getElem?_map.trans (congrArg _ (List.getElem?_range lt))).trans (congrArg some ((provider.verdicts ..).trans
      ((oneVerdict setup w _ fit.1).unique ((shownRight provider w _ _ _ (provider.takesAnyOne _ _ fit.1) _ lt).2 fit) right)))
  · split; swap; · exact .inl rfl
    obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; exact .inr ⟨⟨by simp [Outer.counter], le_rfl⟩, turns _, le_rfl⟩
attribute [local irreducible] PublicFiles.outer in
theorem yesWithBits {w p o} (listed : setup.allows p) (valid : setup.ValidOutput w p o) : VerifiableInference.Proof.Yes (provider.requestSystemBy routines) w p o := fun h r a π m => by
  let b := setup.bitsOf w (routines w).1 p o; have right : setup.IsVerdict w (routines w).1 p o b := bitsOf_holds valid.1
  rw [show (provider.requestSystemBy routines).prove w r p o = _ from if_pos ⟨listed, valid⟩] at m
  obtain ⟨key, u, e, v⟩ := (openedBoth (B := provider.bitsAheadSimulator formed.1 provider.somePlaces) (ζ := 0) provider routines fun _ _ _ => .pure false).2 w (b :: p) o ⟨listed, valid, right⟩ h r a π m
  let step := setup.stamping
  have k := Spun.servesOnceBehind (Y := fun _ => setup.outer) (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (facts setup).2.1.some step.stamp (fun _ => id) (provider.somePlaces, someTag) setup.kernel.forest (checked setup.accepted).1 (plannedAll provider).1
    (ownMeets provider (routines w).2) formed.1 (plansFree provider) (Final.Once.Proof.bridged formed) (provider.plans.links setup.schedules.pair) 1 0 1
  have k' := Compiler.Proof.underRule_of_found (property := fun h v => setup.outer.ServesAlone (setup.kernel.relation w) (setup.kernel.IsRight · w.1 (routines w).1.1) (fun _ => setup.schedules.slots) h (fun _ _ => True) v)
    (fun run h v seen finds => by obtain ⟨z, -, y, ⟨first, m, -, s⟩, rfl⟩ := k run h v seen finds; exact ⟨first, m, trivial, s⟩) fun _ _ _ => id
  obtain ⟨view, file, own, part, shown, serves, -, last, asked, e', rfl⟩ := Counter.ranWithBits (D := setup.outer.counter someTag provider.somePlaces) k' le_rfl (x := (b :: p, o)) rfl Nat.one_pos (admitted provider valid.1).1 nofun key u π v
  have yes := Outer.handedAlone (blank := someTag) (allows := fun _ => setup.allows) (request := ⟨0, p, o⟩) (bits := b) ((relation_iff ..).2 valid) (fun _ y => (oneVerdict setup w _ valid.1).unique ((right_iff ..).1 y) right) listed serves last asked
  have same := ((Outer.verify_iff ..).1 yes).1.2
  refine (evaluate_underRule ..).trans ((Outer.verifier_iff ..).2 ?_)
  erw [← e, e']; exact Eq.mp (congrArg (fun c => Check.at _ (Outer.verifyRequest _ _ (_, c) _ _ _) = _) same.symm) yes
omit formed in
theorem onlyOnYes {h c p o π} (yes : (setup.verifyWithBits c p o π).evaluate h = true) : (setup.onceVerify c p o π.1).evaluate h = true :=
  (evaluate_underRule ..).trans ((some_eq ..).trans (congrArg Option.isSome ((Outer.verify_iff ..).1 ((Outer.verifier_iff ..).1 ((evaluate_underRule ..).symm.trans yes))).2.1))
attribute [local irreducible] VerifiableInference.SoundForWith VerifiableInference.BindsWith PublicFiles.outer in
theorem soundWithBits : VerifiableInference.SoundForWith (provider.requestSystemBy routines) setup.extractor setup.ValidOutput keyedError ∧ VerifiableInference.BindsWith (provider.requestSystemBy routines) setup.extractor keyedError :=
  ⟨sound_richer (A := provider.onceSystemBy routines) (P := setup.ProofWithBits) (verify := setup.verifyWithBits) (·.1) (soundOnce formed provider routines).1 fun _ _ _ _ _ => onlyOnYes, binds_richer (A := provider.onceSystemBy routines) (P := setup.ProofWithBits) (soundOnce formed provider routines).2⟩
open Credit in
theorem budgetWithBits (words model) : VerifiableInference.AtEveryRequest.WithinBudget (behind (provider.requestSystemBy routines) words model) (onceBudget setup) := by
  let S := setup.kernel; obtain ⟨start, effort⟩ := efforts provider; have c := (Final.Proof.checked setup.accepted).1
  have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have n := S.index.length_pieces
  have calls : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ 2 ^ 48 := (Final.Proof.checked setup.accepted).2.1
  have commits w r : ((provider.requestSystemBy routines).commit w r).asExperimentStep.QueryBound (3 * 2 ^ 48 + 0) := by
    show (((S.model.scheme.dress S.spun.model).salted.commit S.spun.randomString w (provider.forOnce r)).underRule endRule).asExperimentStep.QueryBound _
    exact FewAlg.queryBound ((Credit.commit _ LeafRule.noConfusion ..).few
      (few_le (few_commit _ (small_salted (S.model.sizes (Guarded.sides c.passes).1).1) rfl (Nat.zero_le _) ..) (show 41 * S.code.n + 46 + S.index.pieces.length ≤ _ by omega)))
  have one g : Paid (S.makeOne setup.onceFrame g) 0 Any := by
    unfold Guarded.makeOne; split; swap; · trivial
    exact seq (tree fun _ _ => by rw [column_length (formed.2.1.1 g ‹_›).positive.2.2.2]; omega).1 fun _ _ => seq (seq (chained ..) fun _ _ => cell ..) fun _ _ => seq (seq (hashed (Credit.other _)) fun _ _ => hashed (Credit.other _)) fun _ _ => trivial
  have make : Paid setup.outer.make 0 Any ∧ FewAlg setup.outer.make (2 ^ 42) Any := ⟨seq (one false) fun _ _ => seq (one true) fun _ _ => trivial, formed.2.1.few_make _⟩
  have proves w r p o : ((provider.requestSystemBy routines).prove w r p o).QueryBound (11 * 2 ^ 48 + 16 * tier setup.schedules.pair) := by
    by_cases v : setup.allows p ∧ setup.ValidOutput w p o
    · let B y := setup.stamped setup.own y; let A y : Spun _ := S.named (setup.names (B y)); have F y : (A y).Formed := Spun.formedNamed _ formed.1; have d y : (A y).Vouched _ _ := c.renamed ..
      have k y := provesFewer (S := S.under (setup.names (B y)) (B y).batch.length) (H := provider.planned) (W := ((routines w).2.tables.named _).tagged _) (provider.somePlaces, someTag) S.forest (d y).passes (w, (routines w).1) r
      rw [show (provider.requestSystemBy routines).prove w r p o = _ from if_pos v]
      dsimp only [Provider.bitsAhead]
      refine ManyProofsKit.qb_mono (Nat.add_zero _).le (ManyProofsKit.qb_bind (m := 11 * 2 ^ 48 + 16 * tier setup.schedules.pair) (n := 0) ?_ fun _ => ?_); swap; · exact trivial
      refine ManyProofsKit.qb_mono ?_ (Outer.anewOpened_asks (T := Spun.dressedTypes (setup.kernel.tagged 0) provider.planned) (a := setup.schedules.pair.sizes.start) (b := 2 ^ 48) (c := setup.schedules.pair.batchEffort) (d := 2 * S.calls + 4 + 2 ^ 47 + (setup.schedules.pair.batchEffort + 2 ^ 42)) (f := S.index.pieces.length + 2 * (2 ^ 45 + 100) + (setup.schedules.pair.sizes.start + 2 ^ 42)) make (fun y => (k y).1) (fun y => ⟨seq (Credit.strung _) fun _ _ => seq (tree fun _ _ => by rw [column_length (Guarded.Formed.positive (F y)).2.2.2]; omega).1 fun _ _ =>
        seq (seq (chained ..) fun _ _ => cell ..) fun _ _ => seq (seq (hashed (Credit.other _)) fun _ _ => hashed (Credit.other _)) fun _ _ => trivial, (Guarded.Formed.few_indexer (F y) _ _).mono (fun _ => id) (show S.index.pieces.length + _ + _ ≤ _ by omega)⟩)
        (fun _ _ _ => PasteToll.once_ruled formed.2.1 c.passes ..) (fun y => (k y).2.1) (fun y => (k y).2.2) fun y _ _ _ => PasteToll.paste_ruled (F y) (d y) ..)
      have : S.calls = S.queries + S.guard.queries + 2 * S.index.counts.sum := rfl
      omega
    · exact (congrArg (RandomizedOracleAlgorithm.QueryBound · _) (if_neg v)).mpr trivial
  exact ⟨0, _, _, by unfold onceBudget; omega, Credit.quiet (withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _), commits, fun w r p o => proves w r _ o⟩
end
set_option exponentiation.threshold 600 in
theorem leak_withBits {b q a : ℕ} (asked : a ≤ 2 ^ 64) : let error most := closedError (1 / 2 ^ 180) (2 ^ 24) most b q + 1 / 2 ^ 250 + VerifiableInference.openingPrice a b (2 ^ 24)
    (b ≤ 2 ^ 15 → q ≤ 2 ^ 64 + 2 ^ 15 * (5 * 2 ^ 47 + 4) + 2 ^ 50 → error (2 ^ 48) ≤ 1 / 2 ^ 147 ∧ error (2 ^ 51) ≤ 1 / 2 ^ 146) ∧
    (b ≤ 860 → q ≤ 2 ^ 64 + 860 * (5 * 2 ^ 47 + 4) + 2 ^ 50 → error (2 ^ 48) ≤ finalZeroKnowledgeError) ∧ (b ≤ 800 → q ≤ 2 ^ 64 + 800 * (5 * 2 ^ 47 + 4) + 2 ^ 50 → error (2 ^ 51) ≤ finalZeroKnowledgeError) := by
  refine ⟨fun few le => ⟨?_, ?_⟩, fun few le => ?_, fun few le => ?_⟩
  all_goals
  simp only [closedError, finalZeroKnowledgeError, VerifiableInference.openingPrice]
  grw [few, le, asked]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
theorem smallWithBits (provider : Provider setup) : SmallWithBits provider (priced provider) := fun q n (asked : q ≤ 2 ^ 64) few => by
  obtain ⟨u, v⟩ := le_min_iff.1 few
  have k := leak_withBits (b := n) (q := q + n * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + 2 ^ 42) asked
  have e := add_le_add_left (add_le_add_left (((Final.Proof.offered provider).1 n u 0 0).2 (q + n * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + 2 ^ 42)) (1 / 2 ^ 250)) (VerifiableInference.openingPrice q n (2 ^ 24))
  refine ⟨e.trans ?_, fun le => e.trans ?_⟩ <;> [unfold keyedHidingError; revert le] <;> unfold tier <;> split
  · rw [if_pos rfl]; exact (k.1 v (by omega)).1
  · rw [if_neg (by norm_num)]; exact (k.1 v (by omega)).2
  · rw [if_pos rfl]; exact fun le => k.2.1 le (by omega)
  · rw [if_neg (by norm_num)]; exact fun le => k.2.2 le (by omega)
variable (provider : Provider setup) (routines : provider.Routines)
theorem refusesWithBits {w p o} (no : ¬(setup.allows p ∧ setup.ValidOutput w p o)) (r h) : ((provider.requestSystemBy routines).prove w r p o).run h = PMF.pure (Provider.noProofWithBits provider.somePlaces) :=
  congrArg (VerifiableInference.RandomizedOracleAlgorithm.run h) (if_neg no)
theorem toldAtEveryRequest (formed : setup.FormedOnce) (standIn : Provider setup) (same : standIn.plans = provider.plans) (words model) :
    VerifiableInference.ZeroKnowledgeWhereBy (behind (provider.requestSystemBy routines) words model) (givenBits (Provider.noProofWithBits provider.somePlaces) words (standIn.bitsAheadSimulator formed.1 provider.somePlaces)) (fun _ => True)
      (fun w x => if setup.allows (words ++ x.1) ∧ setup.ValidOutput w (words ++ x.1) x.2 then some (setup.bitsOf w (routines w).1 (words ++ x.1) x.2) else none) (priced standIn) := by
  have k := everyRequestWithBits (A := provider.bitsAhead routines) (words := words) (model := model) (empty := Provider.noProofWithBits provider.somePlaces) (prove := (provider.requestSystemBy routines).prove) (verify := setup.verifyWithBits)
    (told := fun w x => if setup.allows (words ++ x.1) ∧ setup.ValidOutput w (words ++ x.1) x.2 then some (setup.bitsOf w (routines w).1 (words ++ x.1) x.2) else none) (hidesWithBits formed provider routines standIn same)
    (fun w x b m => by obtain ⟨y, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m; exact ⟨y.1, y.2, bitsOf_holds y.2.1⟩)
    fun h w r x => by split; exacts [congrArg (VerifiableInference.RandomizedOracleAlgorithm.run h) (if_pos ‹_›), refusesWithBits provider routines ‹_› r h]
  rwa [show priced provider = priced standIn by unfold priced Provider.planned; rw [same]] at k
omit provider routines in
theorem allows_cool {c} {seed rest : List ℕ} (eight : seed.length = 8) (listed : setup.allows [c]) : setup.allows (c :: (seed ++ [0] ++ rest)) := by
  simp only [PublicFiles.allows, Papers.allows] at listed ⊢; simpa [eight] using listed
theorem listedBy (exact : scoreClass % 7 = 0) (w a b) : setup.allows (scoreClass :: head ++ a) ∧ setup.ValidOutput w (scoreClass :: head ++ a) b ↔ CanServeListed setup scoreClass head w a b ∧ (requestBy scoreClass head provider routines).IsModelOutput w a b :=
  (and_congr_right' (validBy scoreClass head exact provider routines w a b)).trans and_assoc.symm
end Proof
attribute [local irreducible] PublicFiles.outer
variable (formed : setup.FormedOnce) (exact : scoreClass % 7 = 0)
include formed exact
/-- **All in one with bits**, for every key. One simulator serves all providers, safeguards and routines on one file of plans. It is told whether a request is refused and, if it is served, its bits. -/
theorem finalStatementWithBits (standIn : Provider setup) (places : setup.Places) : ∃ error, SmallWithBits standIn error ∧ ∃ simulator : AtEveryRequest.Simulator Unit (Option ℕ) setup.ProofWithBits,
    ∀ provider : Provider setup, standIn.plans = provider.plans → provider.somePlaces = places → ∀ routines, let S := requestBy scoreClass head provider routines; let Can := CanServeListed setup scoreClass head
      Sound S finalSoundnessError ∧ CompleteOn S Can finalCompletenessError ∧
      HidesBy S simulator (fun weights request => if Refused S Can weights request then none else some (setup.bitsOf weights (routines weights).1 (scoreClass :: head ++ request.1) request.2)) error ∧
      SoundAndBinding S finalBindingError ∧ HandsOutNoProof S (Refused S Can) (· = Provider.noProofWithBits places) ∧
      (∀ hash commitment prompt output, S.accepts hash commitment prompt output (Provider.noProofWithBits places) = false) ∧ WithinBudget S (onceBudget setup) := by
  refine ⟨_, Proof.smallWithBits standIn, Proof.reading (toldSimulatorEquiv _ _ _ (givenBits (Provider.noProofWithBits places) (scoreClass :: head) (standIn.bitsAheadSimulator formed.1 places))) id, ?_⟩
  rintro provider same rfl routines
  have v := Proof.listedBy scoreClass head provider routines exact
  obtain ⟨sound, binds⟩ := Proof.soundWithBits formed provider routines
  have old := Keyed.Proof.published ((behind_sound (A := provider.requestSystemBy routines) (words := scoreClass :: head) (model := fun weights tokens => setup.nextToken weights (head ++ tokens)) sound
    fun w p o y => ((Proof.validBy scoreClass head exact provider routines w p o).1 y).2).2 binds)
  refine ⟨old.1, fun w p o a b => ?_, Proof.named _ ?_, old.2, ?_, fun h c p o => ?_, (withinBudget_iff ..).1 (Proof.budgetWithBits formed provider routines _ _)⟩
  · exact le_trans ((completeOn_iff (behind (provider.requestSystemBy routines) (scoreClass :: head) fun weights tokens => setup.nextToken weights (head ++ tokens)) (CanServeListed setup scoreClass head) 0).1
      (VerifiableInference.Proof.completeOn_zero fun w p o a b => let y := (v w p o).2 ⟨a, b⟩; Proof.yesBehind (Proof.yesWithBits formed provider routines y.1 y.2)) w p o a b) zero_le
  · refine Eq.mp (congrArg (VerifiableInference.ZeroKnowledgeWhereBy _ _ _ · _) (funext₂ fun w r => ?_)) (Proof.toldAtEveryRequest provider routines formed standIn same (scoreClass :: head) _)
    split; exacts [(if_neg (· ((v ..).1 ‹_›))).symm, (if_pos fun y => ‹¬_› ((v ..).2 y)).symm]
  · exact (handsOutNoProof_iff ..).1 fun w r x h _ no made => (PMF.mem_support_pure_iff ..).1 (Proof.refusesWithBits provider routines (fun y => no ((v w x.1 x.2).1 y)) r h ▸ (PMF.mem_support_iff ..).2 made)
  · exact (evaluate_deterministicTo ..).trans (Bool.eq_false_iff.2 fun y => Bool.eq_false_iff.1 (Proof.noYes ..) (Proof.onlyOnYes y))
theorem Proof.guessed (standIn : Provider setup) (places : setup.Places) (guess : List ℕ → List ℕ → ℕ) : ∃ simulator : Simulator Unit setup.ProofWithBits, ∀ provider : Provider setup, standIn.plans = provider.plans → provider.somePlaces = places → ∀ routines,
    (∀ w p o v, setup.IsVerdict w (routines w).1 p o v → v = guess p o) → ∀ domain, ZeroKnowledgeOnBy (requestBy scoreClass head provider routines) simulator domain (Proof.priced standIn) := by
  refine ⟨simulatorEquiv _ _ (guessing (givenBits (Provider.noProofWithBits places) (scoreClass :: head) (standIn.bitsAheadSimulator formed.1 places))
    fun x => if setup.allows (scoreClass :: head ++ x.1) ∧ setup.WellFormed (scoreClass :: head ++ x.1) x.2 then some (guess (scoreClass :: head ++ x.1) x.2) else none), ?_⟩
  rintro provider same rfl routines right _
  refine (zeroKnowledgeOnBy_iff (behind (provider.requestSystemBy routines) (scoreClass :: head) fun weights tokens => setup.nextToken weights (head ++ tokens)) ..).1
    (untold (Proof.toldAtEveryRequest provider routines formed standIn same _ _) fun w p o _ own => if_ctx_congr ?_ (fun y => congrArg some (right _ _ _ _ (Proof.bitsOf_holds y.2))) fun _ => rfl)
  exact and_congr_right' ⟨(·.1), fun fit => (Proof.validBy scoreClass head exact provider routines w p o).2 ⟨fit, own⟩⟩
/-- **4 as published**, where the revealed bits read the text and public patterns alone: one simulator, which is told nothing, for all providers, safeguards, routines and sets of requests. -/
theorem oneSimulator_publicPatterns (plain : setup.plain) (standIn : Provider setup) (places : setup.Places) : ∃ error, SmallWithBits standIn error ∧ ∃ simulator : Simulator Unit setup.ProofWithBits,
    ∀ provider : Provider setup, standIn.plans = provider.plans → provider.somePlaces = places → ∀ routines domain, ZeroKnowledgeOnBy (requestBy scoreClass head provider routines) simulator domain error :=
  let ⟨x, k⟩ := Proof.guessed scoreClass head formed exact standIn places setup.publicBits
  ⟨_, Proof.smallWithBits standIn, x, fun provider same here routines => k provider same here routines fun _ _ _ _ => PublicFiles.bits_ofText plain⟩
/-- **With secret patterns** the simulator reads the safeguard, which must not follow the weights. So the weights are hidden, and of the patterns nothing is said here. -/
theorem oneSimulator_secretPatterns (quiet : setup.quiet) (safeguard : setup.Safeguard) (standIn : Provider setup) (places : setup.Places) : ∃ error, SmallWithBits standIn error ∧ ∃ simulator : Simulator Unit setup.ProofWithBits,
    ∀ provider : Provider setup, standIn.plans = provider.plans → provider.somePlaces = places → ∀ routines, (∀ weights, (routines weights).1 = safeguard) → ∀ domain, ZeroKnowledgeOnBy (requestBy scoreClass head provider routines) simulator domain error :=
  let ⟨x, k⟩ := Proof.guessed scoreClass head formed exact standIn places (setup.patternBits safeguard)
  ⟨_, Proof.smallWithBits standIn, x, fun provider same here routines fixed => k provider same here routines fun w _ _ _ v => fixed w ▸ PublicFiles.bits_ofPatterns quiet v⟩
theorem Proof.oneBitTold (standIn : Provider setup) (places : setup.Places) (guess : List ℕ → List ℕ → ℕ) : ∃ simulator : AtEveryRequest.Simulator Unit Outcome setup.ProofWithBits, ∀ provider : Provider setup, standIn.plans = provider.plans → provider.somePlaces = places → ∀ routines,
    (∀ w p o v, setup.IsVerdict w (routines w).1 p o v → v = guess p o) → let S := requestBy scoreClass head provider routines
      HidesBy S simulator (fun weights request => if Refused S (CanServeListed setup scoreClass head) weights request then Outcome.refused else .served) (Proof.priced standIn) := by
  refine ⟨Proof.reading (toldSimulatorEquiv _ _ _ (working (givenBits (Provider.noProofWithBits places) (scoreClass :: head) (standIn.bitsAheadSimulator formed.1 places))
    fun x (told : Outcome) => if told = .served then some (guess (scoreClass :: head ++ x.1) x.2) else none)) id, ?_⟩
  rintro provider same rfl routines right
  refine Proof.named _ (toldLess (Proof.toldAtEveryRequest provider routines formed standIn same (scoreClass :: head) _) fun w r => ?_)
  have v := Proof.listedBy scoreClass head provider routines exact w r.1 r.2
  split
  · rename_i y; exact ((if_pos (if_neg (· (v.1 y)))).trans (congrArg some (right _ _ _ _ (Proof.bitsOf_holds y.2.1)).symm)).symm
  · rename_i n; rw [id, if_pos (show Refused .. from fun y => n (v.2 y)), if_neg nofun]
/-- **At every request such a simulator is told one bit**, served or refused, as in finalStatementOneBit; the other parts are those of finalStatementWithBits. -/
theorem oneBitAtEveryRequest (standIn : Provider setup) (places : setup.Places) :
    let Hides (Fits : ∀ provider : Provider setup, provider.Routines → Prop) := ∃ error, SmallWithBits standIn error ∧ ∃ simulator : AtEveryRequest.Simulator Unit Outcome setup.ProofWithBits,
      ∀ provider : Provider setup, standIn.plans = provider.plans → provider.somePlaces = places → ∀ routines, Fits provider routines → let S := requestBy scoreClass head provider routines
        HidesBy S simulator (fun weights request => if Refused S (CanServeListed setup scoreClass head) weights request then Outcome.refused else .served) error
    (setup.plain → Hides fun _ _ => True) ∧ (setup.quiet → ∀ safeguard, Hides fun _ routines => ∀ weights, (routines weights).1 = safeguard) :=
  ⟨fun plain => let ⟨x, k⟩ := Proof.oneBitTold scoreClass head formed exact standIn places setup.publicBits
      ⟨_, Proof.smallWithBits standIn, x, fun provider same here routines _ => k provider same here routines fun _ _ _ _ => PublicFiles.bits_ofText plain⟩,
    fun quiet safeguard => let ⟨x, k⟩ := Proof.oneBitTold scoreClass head formed exact standIn places (setup.patternBits safeguard)
      ⟨_, Proof.smallWithBits standIn, x, fun provider same here routines fixed => k provider same here routines fun w _ _ _ v => fixed w ▸ PublicFiles.bits_ofPatterns quiet v⟩⟩
/-- **4 in the definition of 0.16.0**, at our numbers. -/
theorem zeroKnowledgeOnCanServe_withBits (provider : Provider setup) (routines : provider.Routines) (quiet : setup.plain ∨ setup.quiet ∧ ∃ safeguard, ∀ weights, (routines weights).1 = safeguard) :
    ∃ error, SmallWithBits provider error ∧ ZeroKnowledgeOn (requestBy scoreClass head provider routines) (CanServeListed setup scoreClass head) error :=
  quiet.elim (fun y => let ⟨e, a, x, c⟩ := oneSimulator_publicPatterns scoreClass head formed exact y provider provider.somePlaces; ⟨e, a, x, c provider rfl rfl routines _⟩)
    fun ⟨y, s, z⟩ => let ⟨e, a, x, c⟩ := oneSimulator_secretPatterns scoreClass head formed exact y s provider provider.somePlaces; ⟨e, a, x, c provider rfl rfl routines z _⟩
/-- **Zero knowledge at every request**, in the form of 0.16.0 that tells the simulator a value: here the refusal or the bits. -/
theorem zeroKnowledgeAtEveryRequest_withBits (provider : Provider setup) (routines) : let S := requestBy scoreClass head provider routines
    let told weights request := if Refused S (CanServeListed setup scoreClass head) weights request then none else some (setup.bitsOf weights (routines weights).1 (scoreClass :: head ++ request.1) request.2)
    ZeroKnowledgeBelowWhere S (fun _ => True) told finalVerifierQueries provider.batchLimit (keyedHidingError setup) ∧
    ZeroKnowledgeBelowWhere S (fun _ => True) told finalVerifierQueries (min provider.batchLimit (if tier setup.schedules.pair = 2 ^ 48 then 860 else 800)) finalZeroKnowledgeError := by
  intro S told
  obtain ⟨e, a, x, b⟩ := finalStatementWithBits scoreClass head formed exact provider provider.somePlaces
  have k := (hidesBy_isTheirs S told e).2 ⟨x, (b provider rfl rfl routines).2.2.1⟩
  exact ⟨⟨e, fun q n u v => (a q n u v).1, k⟩, e, fun q n u v => (a q n u (le_min_iff.1 v).1).2 (le_min_iff.1 v).2, k⟩
/-- **1 and 2 for any prover**, at any places and links. They say nothing of the bits, as the proof names the safeguard's commitment; KL.Final.OnRequests.soundness does. -/
theorem asPublished_withBits (prover : setup.KeyedProver) (prove) : let S := toPublished (behind { setup.onceSystem prover with Proof := setup.ProofWithBits, prove, verify := setup.verifyWithBits } [scoreClass] setup.nextToken)
    Sound S finalSoundnessError ∧ SoundAndBinding S finalBindingError :=
  have k := Final.Once.soundness setup formed prover
  Keyed.Proof.published ((behind_sound (words := [scoreClass]) (model := setup.nextToken) (sound_richer (verify := setup.verifyWithBits) (·.1) k.1 fun _ _ _ _ _ => Proof.onlyOnYes)
    fun w p o v i hi => (validOutput_atExactClass _ _ _ exact p o).1 v i hi).2 (binds_richer k.2))
omit formed in
attribute [local irreducible] Rooms.outer in
/-- The same for a set of length keys. -/
theorem asPublished_withBits_forRooms {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (prover : rooms.KeyedProver) (prove) :
    let verify commitment prompt output (proof : rooms.KeyedProof × ℕ × FlashProve.Compiler.Bytes) := rooms.requestVerifier.verify (commitment, proof.1.2.2.1.safeguardCommitment) ⟨prompt, output, proof.2.1⟩ (proof.1, proof.2.2)
    let S := toPublished (behind { rooms.onceSystem prover with Proof := _, prove, verify } [scoreClass] rooms.nextToken)
    Sound S finalSoundnessError ∧ SoundAndBinding S finalBindingError := by
  intro verify
  have k := Rooms.Once.soundness rooms formed prover
  refine Keyed.Proof.published ((behind_sound (words := [scoreClass]) (model := rooms.nextToken) (sound_richer (verify := verify) (·.1) k.1 fun _ _ _ _ _ yes => ?_)
    fun w p o ⟨⟨j, fit⟩, v⟩ i hi => (congrFun (Rooms.Proof.agree 0 j w).1 _).trans ((validOutput_atExactClass _ _ _ exact p o).1 (v j fit) i hi)).2 (binds_richer k.2))
  open VerifiableInference Paths in exact (evaluate_underRule ..).trans ((some_eq ..).trans (congrArg Option.isSome ((Outer.verify_iff ..).1 ((Outer.verifier_iff ..).1 ((evaluate_underRule ..).symm.trans yes))).2.1))
omit exact
/-- **At every score**, the simulator is told the bits of a request that is valid at a listed score, and that others get no proof. -/
theorem oneSimulator_toldTheBits (standIn : Provider setup) (places : setup.Places) : ∃ error, SmallWithBits standIn error ∧ ∃ simulator : AtEveryRequest.Simulator Unit (Option ℕ) setup.ProofWithBits,
    ∀ provider : Provider setup, standIn.plans = provider.plans → provider.somePlaces = places → ∀ routines, HidesBy (requestBy scoreClass head provider routines) simulator (fun weights request => let prompt := scoreClass :: head ++ request.1
      if setup.allows prompt ∧ setup.ValidOutput weights prompt request.2 then some (setup.bitsOf weights (routines weights).1 prompt request.2) else none) error := by
  refine ⟨_, Proof.smallWithBits standIn, Proof.reading (toldSimulatorEquiv _ _ _ (givenBits (Provider.noProofWithBits places) (scoreClass :: head) (standIn.bitsAheadSimulator formed.1 places))) id, ?_⟩
  rintro provider same rfl routines
  exact Proof.named _ (Proof.toldAtEveryRequest provider routines formed standIn same (scoreClass :: head) _)
/-- **1 and 2 at a score** fail here too: at class 20, which bounds nothing, if the files list it. -/
theorem notSoundAtAScore_withBits (provider : Provider setup) (routines) (seed : List Token) (eight : seed.length = 8) (words : ∀ word ∈ seed, word < 2 ^ 32) (listed : setup.allows [20])
    (room : setup.schedules.terms.added + 3 ≤ setup.schedules.terms.upTo (min (Single.rows setup.schedules setup.layout) 1024)) : ∀ scored ∈ [requestBy 20 (seed ++ [0]) provider routines, requestBy 20 [] provider routines],
    (∀ error, Sound scored error → 1 / 2 ≤ error (onceBudget setup)) ∧ ¬Sound scored finalSoundnessError ∧ ¬SoundAndBinding scored finalBindingError := by
  obtain ⟨w⟩ := (provider_served provider).2.1
  obtain ⟨start, fit⟩ := Proof.formed room; have two := (Final.Proof.facts setup).2.2.2.2.1.1
  have yes (b) (h : b < 2) : VerifiableInference.Proof.Yes (provider.requestSystemBy routines) w (20 :: (seed ++ [0] ++ [start, 0])) [b] :=
    Proof.yesWithBits formed provider routines (w := w) (Proof.allows_cool eight listed) (validOutput_atClassTwenty setup w _ _ (fit 20 (by decide) seed eight words 0 (by omega) b (h.trans_le two)))
  have budget := Proof.budgetWithBits formed provider routines
  have few : onceBudget setup ≤ 2 ^ 95 := le_trans (b := 2 ^ 56) (onceBudget_lt (setup := setup)).1.le (Nat.pow_le_pow_right two_pos (by decide))
  generalize onceBudget setup = queries at budget few ⊢
  have small : finalBindingError queries < 1 / 2 := binding_small few
  have all (front model p) (e : front ++ p = 20 :: (seed ++ [0] ++ [start, 0])) (error) (h : Sound (toPublished (behind (provider.requestSystemBy routines) front model)) error) : 1 / 2 ≤ error queries :=
    half_le_behind (A := provider.requestSystemBy routines) (words := front) (model := model) (w := w) h (budget front model) zero_ne_one e (yes 0 (by decide)) (yes 1 (by decide))
  intro scored m
  suffices a : _ from ⟨a, fun h => ((sound_le_binding _).trans_lt small).not_ge (a _ h), fun ⟨e, h⟩ => small.not_ge (a _ ⟨e, fun a b c d q => (h a b c d q).1⟩)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  obtain rfl | rfl := m <;> exact all _ _ _ rfl
omit formed
/-- If the score is listed, then at all weights each token stands in a prompt that is served. -/
theorem someAreServed_withBits (provider : Provider setup) (routines) (seed : List Token) (eight : seed.length = 8) (words : ∀ word ∈ seed, word < 2 ^ 32) (listed : setup.allows [scoreClass]) (isClass : scoreClass < 42)
    (room : setup.schedules.terms.added + 3 ≤ setup.schedules.terms.upTo (min (Single.rows setup.schedules setup.layout) 1024)) (weights : setup.Weights) (token) (known : token < setup.schedules.terms.vocabulary) :
    ∃ request : Request, token ∈ request.1 ∧ ¬Refused (requestBy scoreClass (seed ++ [0]) provider routines) (CanServeListed setup scoreClass (seed ++ [0])) weights request :=
  let ⟨start, fit⟩ := Proof.formed room; let ⟨t, e, lt⟩ := Proof.next weights ((seed ++ [0]) ++ [start, token])
  ⟨([start, token], [t]), by simp, (· ⟨⟨Proof.allows_cool eight listed, fit _ isClass _ eight words _ known _ (lt setup.listed.2.2.2)⟩, one_token e⟩)⟩
/-- **What klq prints** behind «revealed bits read» decides the two tests. -/
theorem plansChecker_tellsWhatBitsRead {pin texts statement tokens} (read : setup.Read pin texts statement tokens) {plans veil report}
    (runs : Klp.checks setup.certificates setup.oneTimeNames setup.batchNames plans veil statement tokens pin texts = some report) :
    (report.reads = "the text alone" → setup.plain) ∧ (report.reads ≠ "the weights or other proofs" → setup.quiet) := by
  simp only [Klp.checks, Main.pinned, if_pos read.pinned, read.read.1, read.read.2] at runs
  obtain ⟨F, m, rfl⟩ := Option.map_eq_some_iff.1 runs
  obtain rfl : F = setup.further := by
    have k := read.stated; unfold Klp.settings at m; split_ifs at m k; · exact (Option.some.inj m).symm.trans k.symm
    obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 m; exact u.symm.trans k.2.symm
  have k := @PublicFiles.quiet_of_plain setup
  simp only [Klp.report, PublicFiles.plain, PublicFiles.quiet] at k ⊢
  revert k; cases setup.further; · simp
  simp only [Option.elim, Option.any_some, Says.Further.reach]
  split_ifs <;> simp_all
end KL.Published
