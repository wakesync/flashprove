-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardWork.lean: completeness for the bit check where searches find, and the bit-checked service under the rule on proofs of work.
The texts of FaceProof/CompileCompleteWhereFound and IopAcceptsWhereFound over KL/WorkFiles. -/
import KL.WorkRule
set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped Classical ENNReal
namespace FlashProve.Compiler
attribute [-simp] evaluate_hash
section
variable {Weights Safeguard Verdict : Type} (h : Hash) {protocol : Protocol Weights Safeguard Verdict} {committers : protocol.Committers} {prover : protocol.Prover}
theorem Protocol.BatchFound.bitCheck (finds : SearchesFind h) {property : protocol.Outcome → Prop} (accepts : protocol.BatchFound committers prover property)
    (guarded : protocol.safeguard.isSome) (few : protocol.slots ≤ 2 ^ 32) (lengths : ∀ slot < protocol.slots,
      (prover.seat slot).verdictSalt.length = 32 ∧ (prover.seat slot).verdictMasks.length = protocol.verdictMaskLength)
    (name : ℕ → Bytes) (any : ℕ) :
    let files := (protocol.prove committers prover name).evaluate h
    ∃ outcome, property outcome ∧ Check.at h (protocol.bitCheck
      ((protocol.model.commit protocol.randomString committers.model.secret committers.model.randomness).evaluate h,
        (files any).1.safeguardCommitment) { (files any).1 with client := [] } ((List.range protocol.slots).map fun slot => (files slot).2)) =
      (List.range protocol.slots).mapM fun slot => (protocol.verdict outcome slot (prover.seat slot).verdictMasks).map (slot, ·) := by
  obtain ⟨files, root, outcome, path, holds, checked, slots⟩ := accepts.prove h finds name
  obtain ⟨client, made⟩ := (slots any).1
  refine ⟨outcome, holds, ?_⟩
  simp only [made, Protocol.bitCheck, Check.at_bind, checked, Option.bind_some, Check.at_mapM, List.mapM_map]
  generalize hf : (fun slot : ℕ => Check.at h _) = f
  obtain ⟨same, first⟩ := mapM_pairsWhereFound (f := f) (g := fun slot => protocol.verdict outcome slot (prover.seat slot).verdictMasks)
    (l := List.range protocol.slots) fun slot m => by
      have lt := List.mem_range.1 m
      obtain ⟨made, leads⟩ := (slots slot).2 lt
      obtain ⟨a, b, -⟩ := length_sealsWhereFound h (prover := prover) name slot
      generalize hs : sealsWhereFound h protocol prover name slot = seals at made leads a b
      obtain ⟨request, named, verdict⟩ := seals
      simp only [sealsWhereFound, Protocol.seals, evaluate_bind, evaluate_pure, Prod.mk.injEq, guarded, reduceIte] at hs
      obtain ⟨-, -, rfl⟩ := hs
      have other : (request ++ named).length = 64 := by simp [a, b]
      simp only [← hf, Function.comp, made, Reading.at_whole, Reading.at_bind, Option.bind_some, Reading.at_liftM,
        Reading.at_read_append h (length_of_littleEndian 4 slot), Reading.at_read_append h other,
        Reading.at_read_append h (lengths slot lt).1, Reading.at_read_append h (lengths slot lt).2,
        number_littleEndian (lt_of_lt_of_le lt few), leads]
      cases protocol.verdict outcome slot (prover.seat slot).verdictMasks <;> rfl
  rw [← same]
  cases e : (List.range protocol.slots).mapM f with
  | none => rfl
  | some pairs => simp [first pairs e]
end
namespace Proof
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Protocols T Safeguard Verdict}
  {provers : Provers family Secrets Tape} (nextToken : T.Mode → T.Weights → List Token → Option Token) {claims : ServiceClaims T}
  {other : OtherFiles family Tape} {provider : T.Provider} {weights : T.Weights}
theorem family_bitsReadFound (bitChecking : BitChecking provers other)
    (complete : provers.CompleteFound claims provider weights (bitChecking.Reads claims provider weights)) :
    let service := Protocols.compileBitChecked family provers nextToken claims other bitChecking
    bitChecking.Fits claims provider (service.service provider weights) →
    HoldsInEveryRun (service.service provider weights) claims.limits fun hash view => SearchesFind hash →
      ServesBitsAt service.toBitCheckedProofSystem (fun mode => (family.protocol mode).slots) provider weights hash (view.onRequests (claims.claimed (claims.claimChoice provider) weights)) := by
  intro service fits run hash view mem finds
  obtain ⟨randomness, bitChecks, commitment, ⟨published, shownFiles⟩, batches, parts⟩ := kept provers nextToken claims other provider weights run hash view mem
  have answers := fits.answers run hash view mem
  rw [publish_commitment] at commitment
  have guard := (Option.some_get bitChecking.hasSafeguard).symm
  obtain ⟨copy, rest, copies, second⟩ := publish_safeguard (provers.offline (provers.secrets provider weights) randomness) hash fits.copies _ guard
  rw [copies] at shownFiles
  replace second := ((congrArg bitChecking.safeguardCommitment shownFiles).trans (fits.published published copy rest)).trans second
  refine ⟨fun _ => ⟨_, second.trans (by rw [bitChecking.holds])⟩, fun index mode file packages found => ?_⟩
  obtain ⟨⟨mode, file, shown⟩, place, ⟨⟩⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans found)
  obtain ⟨bitCheck, kept, made⟩ := forall₂_at batches place
  obtain ⟨sent, tape, names, admitted, rfl, -, each⟩ := provedFound complete made
  let held := provers.committers mode (provers.secrets provider weights) randomness
  obtain ⟨own, mine, sameGuard⟩ : ∃ (own : Committed (family.protocol mode).Name Safeguard) (mine : (family.protocol mode).safeguard = some own),
      own.commit (family.protocol mode).randomString (held.safeguard own mine).secret (held.safeguard own mine).randomness = _ := safeguard_congr (family.shared mode) (provers.shared mode (provers.secrets provider weights) randomness) _ guard
  have first : ((family.protocol mode).model.commit (family.protocol mode).randomString held.model.secret held.model.randomness).evaluate hash =
      view.commitment := by
    have same := commit_congr (family.shared mode) (provers.shared mode (provers.secrets provider weights) randomness)
    rw [(provers.holds provider weights randomness).1, (provers.holds provider weights randomness).2] at same
    exact (congrArg (DeterministicOracleAlgorithm.evaluate hash) same).trans commitment.symm
  let files := filesOf provers claims provider weights hash randomness mode sent tape names
  have inFiles (slot : ℕ) : (files slot).1.safeguardCommitment = bitChecking.safeguardCommitment view.published :=
    (Protocol.prove_safeguardCommitment (committers := held) hash names slot own mine).trans
      ((congrArg (DeterministicOracleAlgorithm.evaluate hash) sameGuard).trans second.symm)
  have back (files : ProofFiles) : (family.protocol mode).files (family.proof mode (other.asProof files)) = files :=
    (other.readBack mode files).trans (if_pos bitChecking.hasSafeguard)
  have seated : ∀ request package, (request, package) ∈ shown.map (fun own => (claims.claimed (claims.claimChoice provider) weights mode own.1, own.2)) →
      claims.relation mode weights request.prompt request.output → ∃ slot < (family.protocol mode).slots,
        let prover := provers.strategy mode (provers.secrets provider weights) randomness tape (texts claims provider weights mode sent)
        T.proof package = other.asProof (files slot).1 ∧ (prover.seat slot).prompt = request.prompt ∧ (prover.seat slot).output = request.output ∧
          (family.protocol mode).SlotFound (provers.committers mode (provers.secrets provider weights) randomness) prover slot := by
    intro request package listed yes
    obtain ⟨sentAs, among, ⟨⟩⟩ := List.mem_map.1 listed
    obtain ⟨slot, low, given, is⟩ := each sentAs among
    obtain ⟨written, rest⟩ := (if_pos yes).mp is
    exact ⟨slot, low, written ▸ other.written .., rest⟩
  intro bitCheck Proved
  refine ⟨fun request package proved => ?_, fun part asked => ?_⟩
  · obtain ⟨slot, -, proof, prompt, output, accepts⟩ := seated request package proved.1 proved.2
    have yes := accepts.checkClient hash finds names
    simp only [prompt, output] at yes
    show DeterministicOracleAlgorithm.evaluate hash ((compileBitCheck (family.protocol mode) false).check _ _ _ (family.proof mode (T.proof package))) = true
    simp only [compileBitCheck, evaluate_bind, evaluate_pure, proof, back, inFiles, show (view.onRequests _).commitment = _ from first.symm]
    exact decide_eq_true ⟨congrArg Option.isSome yes, rfl⟩
  · obtain ⟨held, answered⟩ := Option.isSome_iff_exists.1 (answers index (List.getElem?_eq_some_iff.1 place).1 part asked)
    obtain ⟨part, rfl, inPart⟩ := Option.bind_eq_some_iff.1 answered
    obtain ⟨given, bitCheck', kept', rfl⟩ := parts _ asked part rfl
    obtain rfl := Option.mem_unique kept kept'
    have back' := bitChecking.readBack given { (files 0).1 with client := [] } ((List.range (family.protocol mode).slots).map fun slot => (files slot).2)
    obtain ⟨_, found, -⟩ := Option.map_eq_some_iff.1 (back'.symm.trans inPart)
    rw [found] at back'
    refine ⟨_, _, back', ?_⟩
    have batch := (complete mode sent admitted randomness tape).1
    obtain ⟨-, _, lengths, -⟩ := batch.checkBatch hash finds [] []
    obtain ⟨outcome, right, read⟩ := batch.bitCheck hash finds (Option.isSome_of_eq_some mine) (fits.slots mode).2 (fun slot low => (lengths slot low).1) names 0
    have reads (slot : ℕ) (low : slot < (family.protocol mode).slots) := Final.Proof.lookup_of_mapM (fun slot low => (right slot low).2) low
    rw [← read] at reads
    intro readings
    have same (slot : ℕ) : readings slot = (Check.at hash ((family.protocol mode).bitCheck (view.commitment, bitChecking.safeguardCommitment view.published)
        { (files 0).1 with client := [] } ((List.range (family.protocol mode).slots).map fun slot => (files slot).2))).bind (·.lookup slot) := by
      show DeterministicOracleAlgorithm.evaluate hash ((compileBitCheck (family.protocol mode) false).read _ _ _) slot = _
      simp only [compileBitCheck, evaluate_bind, evaluate_pure]
      rfl
    rw [← first, ← inFiles 0] at same
    refine ⟨fun slot low => ?_, fun request package proved => ?_⟩
    · obtain ⟨_, e, -⟩ := reads slot low
      exact Option.isSome_of_eq_some ((same slot).trans e)
    obtain ⟨slot, low, proof, prompt, output, accepts⟩ := seated request package proved.1 proved.2
    have inProof : (family.protocol mode).files (family.proof mode (T.proof package)) = (files slot).1 := proof ▸ back _
    refine ⟨(congrArg (fun files : ProofFiles => { files with client := [] }) inProof).trans (files_shared _ _ names hash slot), ?_⟩
    have number : bitCheck.slot (T.proof package) = slot :=
      (congrArg (fun files : ProofFiles => Compiler.number ((files.client.drop 1).take 4)) inProof).trans (files_slot _ _ names hash accepts.2.1)
    obtain ⟨reading, e, verdict⟩ := reads slot low
    rw [prompt, output] at verdict
    exact ⟨reading, (congrArg readings number).trans ((same slot).trans e), verdict proved.2⟩

end Proof
end FlashProve.Compiler

namespace FlashProve.Iop.Proof
open Compiler
theorem bitsReadFound {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
    {layout : FamilyLayout T.Mode family.Name T.Proof} (provers : Provers family Secrets Tape) (draws : Draws T Tape) (nextToken) (claims : ServiceClaims T)
    (other : OtherFiles (laidOut family layout provers draws) Tape) (provider) (bitChecking : BitChecking (provers.laidOut family layout draws) other) {weights}
    (complete : provers.Complete claims provider weights (Reads claims weights fun mode weights => bitChecking.IsRight mode weights (bitChecking.safeguard provider)))
    (fit : provers.FitFound layout) :
    let service := compileBitChecked family layout provers draws nextToken claims other bitChecking
    bitChecking.Fits claims provider (service.service provider weights) →
    HoldsInEveryRun (service.service provider weights) claims.limits fun hash view => SearchesFind hash →
      service.ServesBits provider weights hash (view.onRequests (claims.claimed (claims.claimChoice provider) weights)) :=
  fun fits run hash view seen finds => by
    have found := (Compiler.Proof.family_bitsReadFound nextToken bitChecking
      (found_laidOut provers draws claims provider complete fit fun mode _ _ tape _ _ reads slot low =>
        ⟨⟨(draws.batchSalts mode tape).2 (1, slot, 0) |>.trans (by simp [zeroSalts, littleEndian]), (reads slot low).1⟩, (reads slot low).2⟩) fits run hash view seen finds).both
      fun mode => (fits.slots mode).1
    exact ⟨fun _ => Family.secondCommitment provers draws nextToken claims other provider bitChecking fits run hash view seen, found.1.2⟩
end FlashProve.Iop.Proof

namespace KL
open FlashProve FlashProve.Compiler
/-- All honest parties and the bit check read the hash function through endRule. -/
@[reducible] def ruledBitCheck (S : BitCheckedProofService) : BitCheckedProofService :=
  { ruled S.toProofService, S with
    commitSafeguard := fun mode secret randomness => (S.commitSafeguard mode secret randomness).underRule endRule
    check := fun mode light commitments prompt output proof => (S.check mode light commitments prompt output proof).underRule endRule
    read := fun mode commitments shared evidence => (S.read mode commitments shared evidence).underRule endRule }
def ruledExtractors {S : BitCheckedProofService} (e : S.Extractors) : (ruledBitCheck S).Extractors := ⟨e.1, e.2⟩
def ruledSimulators {S : BitCheckedProofService} (e : S.Simulators) : (ruledBitCheck S).Simulators := ⟨e.1, e.2⟩
theorem anyAccepts_ruled {rule : HashRule} {α : Type} (f : α → DeterministicOracleAlgorithm Bool) (h : Hash) :
    ∀ l : List α, (anyAccepts (l.map fun a => (f a).underRule rule)).evaluate h = (anyAccepts (l.map f)).evaluate (rule.on h)
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, anyAccepts, through_evaluate_bind, evaluate_underRule]
    split
    exacts [rfl, anyAccepts_ruled f h l]
/-- Clients are served and bit checks answered in every run, and each shows only its leak. -/
structure Serves (S : BitCheckedProofService) (simulators : S.Simulators) (ζ : ℝ≥0∞) : Prop where
  complete : ∀ provider weights, HoldsInEveryRun (S.service provider weights) S.limits
    fun hash view => S.ServesClients provider weights hash (view.onRequests (S.claimed (S.claimChoice provider) weights))
  hidesFromClients : ∀ provider weights, ZeroKnowledgeBy (simulators.forClients (S.toClients (S.announcement provider))) ((S.service provider weights).showing S.posted)
    (S.clientLeak (S.claimChoice provider) weights) { S.limits with parts := 0 } ζ
  completeForBits : ∀ provider weights, HoldsInEveryRun (S.service provider weights) S.limits
    fun hash view => S.ServesBits provider weights hash (view.onRequests (S.claimed (S.claimChoice provider) weights))
  hidesWithBits : ∀ provider weights, ZeroKnowledgeBy (simulators.forBits (S.announcement provider)) (S.service provider weights) (S.leakWithBits provider weights) S.limits ζ
/-- The same where searches find. -/
structure ServesFound (S : BitCheckedProofService) (simulators : S.Simulators) (ζ : ℝ≥0∞) : Prop where
  complete : ∀ provider weights, HoldsInEveryRun (S.service provider weights) S.limits fun hash view => SearchesFind hash →
    S.ServesClients provider weights hash (view.onRequests (S.claimed (S.claimChoice provider) weights))
  hides : ∀ provider weights, ZeroKnowledgeBy (simulators.forClients (S.toClients (S.announcement provider))) ((S.service provider weights).showing S.posted)
    (S.clientLeak (S.claimChoice provider) weights) { S.limits with parts := 0 } ζ
  complete' : ∀ provider weights, HoldsInEveryRun (S.service provider weights) S.limits fun hash view => SearchesFind hash →
    S.ServesBits provider weights hash (view.onRequests (S.claimed (S.claimChoice provider) weights))
  hides' : ∀ provider weights, ZeroKnowledgeBy (simulators.forBits (S.announcement provider)) (S.service provider weights) (S.leakWithBits provider weights) S.limits ζ
theorem ServesFound.ruled {S : BitCheckedProofService} {simulators : S.Simulators} {ζ} (h : ServesFound S simulators ζ) :
    Serves (ruledBitCheck S) (ruledSimulators simulators) (ζ + 1 / 2 ^ 250) where
  complete provider weights run hash view seen := by
    have := Compiler.Proof.underRule_of_found (h.complete provider weights) (fun _ _ _ => id) run hash view seen
    simpa only [ProofSystem.ServesClients, evaluate_underRule] using this
  hidesFromClients provider weights := by
    have e : ((S.service provider weights).underRule endRule).showing S.posted = ((S.service provider weights).showing S.posted).underRule endRule := by
      simp only [Service.showing, Service.underRule, underRule_bind]; rfl
    exact e ▸ (h.hides provider weights).underRule endRule_rare
  completeForBits provider weights run hash view seen := by
    have := Compiler.Proof.underRule_of_found (h.complete' provider weights) (fun _ _ _ => id) run hash view seen
    simp only [BitCheckedProofSystem.ServesBits, BitCheckedProofSystem.bitCheck, evaluate_underRule] at this ⊢
    exact this
  hidesWithBits provider weights := (h.hides' provider weights).underRule endRule_rare
theorem bitChecked_ruled {S : BitCheckedProofService} {extractors : S.Extractors} {simulators : S.Simulators} {ε ζ} (sound : S.IsSoundWith extractors ε)
    (serves : Serves (ruledBitCheck S) (ruledSimulators simulators) ζ) :
    (ruledBitCheck S).IsSecureWith (ruledExtractors extractors) (ruledSimulators simulators) (fun q => ε q + 1 / 2 ^ 250) ζ :=
  { serves with
    claimsAVariant := sound.claimsAVariant
    sound := fun provider mode => (sound.sound provider mode).underRule endRule_rare
    soundAtEachVariant := fun provider mode => soundAtEach_ruled endRule_rare (sound.soundAtEachVariant provider mode)
    binds := fun provider mode => (sound.binds provider mode).underRule endRule_rare
    bindsSafeguard := fun provider mode => (sound.bindsSafeguard provider mode).underRule endRule_rare
    verdictsSound := fun mode light cq pq St com hc prover hp => (endRule_rare.prob (fun h e => by
      simp only [bind, through_run_bind, through_run_step, BitCheckedProofSystem.bitCheck, BitCheck.trying, anyAccepts_ruled, evaluate_underRule, e]
      rfl) _).trans
        (add_le_add (sound.verdictsSound mode light cq pq St com hc prover hp) le_rfl)
    rightAtEachVariant := sound.rightAtEachVariant }
end KL
