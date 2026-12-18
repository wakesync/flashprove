-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ChargedOnce/Iop.lean: a regular layout keeps round-by-round soundness of a whole family, at the credited errors; many proofs at named modes, each unlike file charged once, on a family of interactive oracle proofs.
-/
import Face.IopChargedOnce
import FaceProof.ChargedOnce.OneMode
import FaceProof.AdaptiveEachOne
import FaceProof.PostingTree
import FaceProof.NoiseGumbel

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal Classical

namespace FlashProve.Iop.Proof.Once
open Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Iop.Family T.Mode T.Weights Safeguard Verdict}
  {layout : FamilyLayout T.Mode family.Name T.Proof} {errors : FamilyErrors T.Mode} {round string : ℝ≥0∞} {charge : FileKind → ℝ≥0∞} {fields : ℕ}

theorem linkSound {Name Secret : Type} [DecidableEq Name] {scheme : Scheme Name Secret} {one : SchemeLayout Name} {own} (regular : scheme.Regular one round own)
    {Good : List Bytes → Prop} {tied : List Bytes → Option Secret → Bytes × Bytes → Oracle → Prop} (ties : ∀ string, Good string → scheme.Ties string own (tied string)) :
    (scheme.dress one).salted.LinkSound ⟨one.linkLabel, scheme.rounds one true⟩ round Good scheme.Separates (one.credit own false) (one.credit own true)
      fun string anchor => tied string (scheme.extract anchor) :=
  ⟨⟨fun string => if good : Good string then (Ties.dress regular (ties string good)).choose else fun _ => True, fun string good => by
    simp only [dif_pos good]; exact (Ties.dress regular (ties string good)).choose_spec⟩, regular.rounds true⟩

/-- The record of the family in its layout. -/
def laidOutModes {goal} (sound : family.RoundByRound goal errors) (regular : family.Regular layout errors round string charge fields) :
    (family.modes layout).RoundByRound family.model.extract family.offline.extractSafeguard goal round string charge where
  Good := sound.Good
  Fixes := sound.Fixes
  FixesSafeguard := sound.FixesSafeguard
  Separates := family.model.Separates
  SeparatesSafeguard := family.safeguard.elim (fun _ _ => True) (·.Separates)
  modelErrors := layout.model.credit errors.model false
  linkErrors := layout.model.credit errors.model true
  safeguardErrors := layout.safeguard.credit errors.safeguard false
  safeguardLinkErrors := layout.safeguard.credit errors.safeguard true
  batchErrors mode options := ((layout.batch mode).online options).credit (errors.online mode options)
  string := (chance_distinct regular.pieces.2.1 regular.pieces.1 _).trans_le (sound.string.trans regular.string)
  sample := ⟨fun a k => (sound.sample.1 a k).trans regular.sample.1, fun part mem => by
    obtain ⟨s, e, rfl⟩ := Family.scheme_of family layout part mem
    rw [Option.mem_def.1 e]
    exact fun a k => (sound.sample.2 s e a k).trans regular.sample.1⟩
  model := letI := family.names
    linkSound (tied := fun string decoded data copy => ∃ weights ∈ decoded, sound.Fixes string data copy weights) regular.model sound.model
  safeguard part mem := by
    letI := family.names
    obtain ⟨s, e, rfl⟩ := Family.scheme_of family layout part mem
    have other : family.offline.extractSafeguard = s.extract := funext fun sampled =>
      congrArg (fun found : Option (Scheme family.Name Safeguard) => found.bind (·.extract sampled)) e
    simp only [other, Option.mem_def.1 e, Option.elim]
    exact linkSound (tied := fun string decoded data copy => sound.FixesSafeguard string data copy decoded) (regular.safeguard s e) fun string good => sound.safeguard string good s e
  batch mode string good options data data' copy copy' slots h h' := by
    letI := family.names
    refine (enforcesDressed (regular.online mode options).1).2 ?_
    have := sound.online mode string good options data data' copy copy' slots h fun s e => h' (s.dress layout.safeguard).salted (by simp [Option.mem_def.1 e])
    cases e : family.safeguard <;> simp [e] at this ⊢ <;> exact this
  sums := regular.sums

theorem laidOutModes_regular {goal} (sound : family.RoundByRound goal errors) (regular : family.Regular layout errors round string charge fields) :
    (laidOutModes sound regular).Regular fields where
  model := regular.model.rounds false
  safeguard part mem := by
    obtain ⟨s, e, rfl⟩ := Family.scheme_of family layout part mem
    exact (regular.safeguard s e).rounds false
  sample := regular.sample.2
  batch mode _ options _ _ := (regular.online mode options).2 _ _ _
  seals := by
    letI := family.names
    obtain ⟨find, few, each⟩ := regular.seals
    exact ⟨find, few, fun mode options => (each mode options).imp fun _ h => ⟨fun string data data' oracles =>
      (enforcesDressed (errors := []) (regular.online mode options).1).2 (h.1 string data data' oracles), h.2⟩⟩
  words := regular.words
  label := regular.label
  labels mode := by
    have := regular.labels mode
    cases e : family.safeguard <;> simp [e] at this ⊢ <;> exact this
  apart := regular.apart
  pieces := regular.pieces.2.2

variable (provers : Provers family Secrets Tape) (draws : Draws T Tape) (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles (laidOut family layout provers draws) Tape) (provider : T.Provider) (someMode : T.Mode) {claim : T.Mode → T.Weights → List Token → List Token → Prop}
  (sound : family.RoundByRound (fun mode => (family.at mode).replyGoal (claim mode)) errors) (regular : family.Regular layout errors round string charge fields)
  (small : ∀ mode, (family.batch mode).slots ≤ 2 ^ 32) {naming : ModeNaming T.Mode} {variants : List Token → List (List Token)} {queries n : ℕ} (keeps : naming.Keeps variants n)
include sound regular small keeps

theorem linked (few : ∀ mode commitment prompt output proof, ((family.linked layout mode).check false commitment prompt output proof).run.asExperimentStep.QueryBound queries) :
    SoundAdaptiveByKinds (withLinks ((compile family layout provers draws nextToken claims other).atNamedMode provider someMode naming) ((family.modes layout).verifyLinked naming))
      (family.extractor layout) (naming.claim claim) variants ((family.modes layout).handed naming) (chargedOnceError round string charge fields (queries + n * 35)) :=
  SoundAdaptiveByKinds.move (A := (family.modes layout).compileLinked naming (fun _ _ => none) (draws.sample.bind fun drawn => .done (provers.randomness drawn, draws.salts drawn))
      fun _ _ _ _ => .done (other.noProof, none, none)) id id (fun _ => id) (fun _ => (List.map_id _).symm) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ w _ x y => ⟨w, x, y⟩)
    (fun _ _ _ x m => ⟨x, m, rfl⟩) (Compiler.Proof.Once.linked (modes := family.modes layout) (laidOutModes_regular sound regular) small keeps few _ _ _)

end FlashProve.Iop.Proof.Once
