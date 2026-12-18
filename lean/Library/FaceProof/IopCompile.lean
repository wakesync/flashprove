-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopCompile.lean: the compiler's theorems on a family of interactive oracle proofs, from those on a layout and on a family of protocols.
-/
import Face.IopCompileComplete
import Face.Final.FurtherIop
import Face.Final.FurtherCompile

set_option autoImplicit false
noncomputable section
open VerifiableInference

namespace FlashProve.Iop.Proof.Family
open Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
  {layout : FamilyLayout T.Mode family.Name T.Proof} (provers : Provers family Secrets Tape) (draws : Draws T Tape)
  (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles (laidOut family layout provers draws) Tape) (provider : T.Provider) {mode : T.Mode} {errors : Errors}
  {bounds : Compiler.Errors} {queries : ℕ}

theorem scheme_of (family : Iop.Family T.Mode T.Weights Safeguard Verdict) (layout : FamilyLayout T.Mode family.Name T.Proof) (part)
    (mem : part ∈ (family.safeguard.map (·.dress layout.safeguard)).map Committed.salted) :
    ∃ scheme ∈ family.safeguard, part = (scheme.dress layout.safeguard).salted := by
  cases e : family.safeguard <;> rw [e] at mem <;> cases mem
  exact ⟨_, rfl, rfl⟩

theorem safeguardExtractor_eq (layout : FamilyLayout T.Mode family.Name T.Proof) {scheme} (mem : scheme ∈ family.safeguard) :
    family.safeguardExtractor layout = (scheme.dress layout.safeguard).salted.extractor scheme.extract := by
  funext commitment log
  rw [Iop.Family.safeguardExtractor, Option.mem_def.1 mem]
  rfl

theorem opened_full (family : Iop.Family T.Mode T.Weights Safeguard Verdict) (layout : FamilyLayout T.Mode family.Name T.Proof) (held : family.offline.Committers)
    (salts : FullSalts 32) (part mem) (has : family.safeguard.isSome) : let own := saltedIfAny (fun index => salts.val (4 + index.1, index.2)) _ (dressedIfAny layout.safeguard _ held.safeguard) part mem
    ∃ drawn : (family.safeguard.get has).Randomness × FullSalts 32, part.commit layout.randomString own.secret own.randomness =
      ((family.safeguard.get has).dress layout.safeguard).salted.commit layout.randomString own.secret (drawn.1, drawn.2) := by
  obtain ⟨_, held⟩ := held
  dsimp only at held mem ⊢
  revert held mem has
  generalize family.safeguard = optional
  rintro mem has held
  cases optional with
  | none => cases has
  | some scheme =>
    cases mem
    exact ⟨((held scheme rfl).randomness, ⟨fun index => salts.val (4 + index.1, index.2), fun index => (salts.2 _).trans (by simp [zeroSalts, littleEndian])⟩), rfl⟩

theorem secondCommitment (bitChecking : BitChecking (provers.laidOut family layout draws) other) {weights} :
    let service := compileBitChecked family layout provers draws nextToken claims other bitChecking
    bitChecking.Fits claims provider (service.service provider weights) → HoldsInEveryRun (service.service provider weights) claims.limits fun hash view =>
      ∃ drawn, bitChecking.safeguardCommitment view.published = (service.commitSafeguard mode (bitChecking.safeguard provider) drawn).evaluate hash := by
  intro service fits run hash view seen
  obtain ⟨drawn, _, -, ⟨published, shown⟩, -⟩ := Compiler.Proof.kept (provers.laidOut family layout draws) nextToken claims other provider weights run hash view seen
  have guard := (Option.some_get bitChecking.hasSafeguard).symm
  obtain ⟨copy, rest, copies, second⟩ := Compiler.Proof.publish_safeguard
    ((provers.laidOut family layout draws).offline ((provers.laidOut family layout draws).secrets provider weights) drawn) hash fits.copies _ guard
  rw [copies] at shown
  obtain ⟨full, same⟩ := opened_full family layout (provers.committers (provers.secrets provider weights) drawn) (draws.salts drawn) _ guard
    (Option.isSome_map.symm.trans (Option.isSome_map.symm.trans bitChecking.hasSafeguard))
  refine ⟨full, ((congrArg bitChecking.safeguardCommitment shown).trans (fits.published published copy rest)).trans (second.trans ?_)⟩
  rw [← bitChecking.holds provider weights drawn _ guard]
  exact congrArg (DeterministicOracleAlgorithm.evaluate hash) same

theorem sound {claim} (sound : (family.at mode).RoundByRound ((family.at mode).replyGoal claim) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds)
    (few : ∀ commitment prompt output proof,
      ((compile family layout provers draws nextToken claims other).verify mode commitment prompt output proof).asExperimentStep.QueryBound queries) :
    SoundForWith ((compile family layout provers draws nextToken claims other).system provider mode) (family.extractor layout) claim (bounds.compiled queries) :=
  let ⟨_, compiled, _⟩ := laidOutRoundByRound sound regular
  Protocols.compile_sound (provers.laidOut family layout draws) nextToken claims other provider compiled few

theorem soundAtEach {claim} (sound : (family.at mode).RoundByRound ((family.at mode).replyGoal claim) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds)
    (few : ∀ commitment prompt output proof,
      ((compile family layout provers draws nextToken claims other).verify mode commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : (family.at mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAtEachWith ((compile family layout provers draws nextToken claims other).system provider mode) (family.extractor layout) claim variants
      (bounds.compiled (queries + n * 35)) :=
  let ⟨_, compiled, _⟩ := laidOutRoundByRound sound regular
  Protocols.compile_soundAtEach (provers.laidOut family layout draws) nextToken claims other provider compiled few small variants n fewVariants

theorem binds (decodes : family.model.Decodes) (regular : (family.model.word.2.tree layout.model.word).Regular)
    (few : ∀ weights drawn, ((family.model.dress layout.model).salted.commit layout.randomString weights drawn).asExperimentStep.QueryBound queries) :
    BindsWith ((compile family layout provers draws nextToken claims other).system provider mode) (family.extractor layout) fun q => Compiler.collisionError (q + queries) :=
  Protocols.compile_binds (provers.laidOut family layout draws) nextToken claims other provider
    (laidOutOpens (iop := family.offline) (layout := offlineLayout family layout) decodes regular) few

theorem bindsSafeguard (bitChecking : BitChecking (provers.laidOut family layout draws) other)
    (each : ∀ scheme ∈ family.safeguard, scheme.Decodes ∧ (scheme.word.2.tree layout.safeguard.word).Regular ∧
      ∀ secret drawn, ((scheme.dress layout.safeguard).salted.commit layout.randomString secret drawn).asExperimentStep.QueryBound queries) :
    Binds ((compileBitChecked family layout provers draws nextToken claims other bitChecking).commitSafeguard mode) (family.safeguardExtractor layout)
      fun q => Compiler.collisionError (q + queries) :=
  by
  have mem := Option.get_mem (show family.safeguard.isSome from Option.isSome_map.symm.trans (Option.isSome_map.symm.trans bitChecking.hasSafeguard))
  rw [safeguardExtractor_eq layout mem]
  have all := Compiler.Proof.binds_reading (fun drawn : _ × FullSalts 32 => (drawn.1, drawn.2.val))
    (iopCompilerBinds (each _ mem).1 (each _ mem).2.1 (each _ mem).2.2)
  dsimp only [compileBitChecked]
  exact all

theorem verdicts (bitChecking : BitChecking (provers.laidOut family layout draws) other) {textOnly IsRight}
    (sound : (family.at mode).RoundByRound ((family.at mode).verdictGoal textOnly IsRight) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds)
    (few : ∀ commitments prompt output proof, ((compileBitChecked family layout provers draws nextToken claims other bitChecking).check mode textOnly
      commitments prompt output proof).asExperimentStep.QueryBound queries)
    (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    (right : ∀ weights safeguard prompt output verdict, ∀ variant ∈ variants prompt,
      IsRight weights safeguard variant output verdict → IsRight weights safeguard prompt output verdict) :
    VerdictsSound (((compileBitChecked family layout provers draws nextToken claims other bitChecking).bitCheck mode textOnly).trying variants)
      (family.extractor layout) (family.safeguardExtractor layout) IsRight (bounds.compiled (queries + n * 35 + 34)) :=
  by
  obtain ⟨_, compiled, _⟩ := laidOutRoundByRound sound regular
  have part := Option.get_mem bitChecking.hasSafeguard
  obtain ⟨scheme, mem, same⟩ := scheme_of family layout _ part
  have all := Protocols.compile_verdicts (provers.laidOut family layout draws) nextToken claims other bitChecking compiled few variants n fewVariants right _ part
  rw [same, show (family.at mode).extractSafeguard = scheme.extract from funext fun sampled => congrArg (fun found : Option (Scheme family.Name Safeguard) => found.bind (·.extract sampled)) mem] at all
  rwa [safeguardExtractor_eq layout mem]

end FlashProve.Iop.Proof.Family
