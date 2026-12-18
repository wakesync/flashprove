-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/IopLayoutProver.lean: the provers of an interactive oracle proof in a layout, and what the compiler needs of them for completeness and zero knowledge.
Limits: the provers of links stand in Face/IopLinks. Sizes (Honest.Small, Honest.Within) are premises on the provers in their layouts, with empty salts (Honest.dress).
-/
import Face.IopLayout
import Face.IopHides

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Iop
open VerifiableInference Compiler

variable {Name α Secret Weights Safeguard Verdict : Type}

/-! ## 1. The provers -/

/-- The bit says whether every search so far found its number; the attempt is kept only then. Salts are left empty. -/
def Prover.dress (layout : Layout) : Prover Name α → ℕ → ℕ → ℕ → Bool → Strategy Name (α × Bool)
  | .done result kept, _, _, _, found => .done (result, kept && found)
  | .message bytes next, i, j, k, found => .message bytes (next.dress layout i j k found)
  | .oracle name size symbols next, i, j, k, found =>
    .oracle name (size.tree (layout.tree i)) (fun place => ([], symbols place)) (next.dress layout (i + 1) j k found)
  | .toss count next, i, j, k, found =>
    let toss now : Strategy Name (α × Bool) :=
      let rest coins := (next coins).dress layout i (j + 1) k (found && now)
      (layout.cells j).elim (.coins count rest) fun cell => .draw ((List.range count).map cell) rest
    if layout.work j = 0 then toss true else .work (layout.work j) toss
  | .answer names places next, i, j, k, found => .answer names places (layout.marked k) (next.dress layout i j (k + 1) found)

def Scheme.Prover.dress {scheme : Scheme Name Secret} (prover : scheme.Prover) (layout : SchemeLayout Name) : (scheme.dress layout).Prover where
  secret := prover.secret
  randomness := prover.randomness
  copy string copy place := ([], prover.copy string copy place)
  attempts string _ point second := ([0, second.toUInt8],
    .answer [layout.sealName] [0] false ((prover.attempt string second point).dress (layout.proof false second) 0 0 0 true))

variable {iop : Protocol Weights Safeguard Verdict} (layout : ProtocolLayout iop.Name)

def dressedIfAny (layout : SchemeLayout Name) : (old : Option (Scheme Name Secret)) → (∀ scheme, old = some scheme → scheme.Prover) →
    ∀ part, old.map (·.dress layout) = some part → part.Prover
  | some old, provers, _, rfl => (provers old rfl).dress layout

def Protocol.Committers.dress (committers : iop.Committers) : (iop.dress layout).Committers :=
  ⟨committers.model.dress layout.model, dressedIfAny layout.safeguard _ committers.safeguard⟩

def Protocol.Prover.dress (prover : iop.Prover) : (iop.dress layout).Prover where
  copy := prover.copy
  free := littleEndian 32 0
  seat slot := let entry := prover.entry slot; ⟨entry.prompt, entry.output, [], entry.masks, [], entry.replyMask, [], entry.verdictMasks, []⟩
  attempts string data data' second := let (options, attempt) := prover.attempt string data data' second
    (options, attempt.dress (layout.online options) 0 0 0 true)

/-- Tables of salts of the right lengths. -/
def _root_.FlashProve.Compiler.Salts.Full (salts : Salts) (first : ℕ) : Prop := ∀ index, (salts index).length = (zeroSalts first index).length

/-! ## 3. The honest side of a family -/

variable {T : ServiceTypes} {family : T.Mode → Protocol T.Weights Safeguard Verdict} {Secrets Report : Type} {Tape : T.Mode → Type}
  (honest : Honest family Secrets Tape Report) (layouts : ∀ mode, ProtocolLayout (family mode).Name)

/-- Programs that draw the provers' random choices. -/
structure Honest.Draws where
  sample : RandomizedOracleAlgorithm T.Randomness
  tape : ∀ mode, RandomizedOracleAlgorithm (Tape mode)
  laws : lawOf sample = honest.sample ∧ ∀ mode, lawOf (tape mode) = honest.tape mode

variable (draws : honest.Draws)

def Honest.dress : Compiler.Honest (fun mode => (family mode).dress (layouts mode)) Secrets Tape Report :=
  { honest with
    committers := fun mode secrets randomness => (honest.committers mode secrets randomness).dress (layouts mode)
    strategy := fun mode secrets randomness tape requests => (honest.prover mode secrets randomness tape requests).dress (layouts mode)
    sample := draws.sample
    seededTape := draws.tape }

/-- **The compiled honest side**, with tables of salts for so many trees and leaves. -/
abbrev Honest.laidOut (trees leaves : ℕ) := (honest.dress layouts draws).ofUnsalted trees leaves

/-- No oracle is sent or opened under the name. -/
def Prover.Avoids (name : Name) : Prover Name α → Prop
  | .done _ _ => True
  | .message _ next => next.Avoids name
  | .oracle own _ _ next => own ≠ name ∧ next.Avoids name
  | .toss _ next => ∀ coins, (next coins).Avoids name
  | .answer names _ next => name ∉ names ∧ next.Avoids name

/-- For zero knowledge: the names of coins are distinct, and the seals' names are the compiler's own. -/
structure Honest.Apart : Prop where
  pieces : ∀ mode, (layouts mode).randomString.length = (family mode).stringLength ∧ (layouts mode).randomString.Nodup
  cells : ∀ mode, ((layouts mode).model.proof false false).Distinct ∧ ((layouts mode).safeguard.proof false false).Distinct ∧
    ∀ options, ((layouts mode).online options).Distinct
  names : ∀ mode, (layouts mode).model.sealName ≠ (family mode).model.word.1 ∧
    ∀ scheme ∈ (family mode).safeguard, (layouts mode).safeguard.sealName ≠ scheme.word.1
  seals : ∀ mode secrets string coins randomness, ∀ entry ∈ (honest.held mode secrets string coins randomness).zipIdx,
    entry.1.attempt.Avoids (if entry.2 = 0 then (layouts mode).model else (layouts mode).safeguard).sealName

/-- A part of a leaf without salt, by the numbers of the oracle, the symbol and the part. -/
def Play.part (play : Play Name α) (layout : Layout) : ℕ × ℕ × ℕ → Option Bytes := fun (oracle, place, part) => do
  let (_, size, symbols) ← play.sent[oracle]?
  let count ← match (layout.tree oracle).1 with | .salted _ _ => none | .whole => some 1 | .parts count => some count
  guard (place < size.symbols ∧ part < count)
  pure (((symbols place).drop (size.symbolLength / count * part)).take (size.symbolLength / count))

def Play.Opens (play : Play Name α) (position : ℕ × ℕ × ℕ) : Prop :=
  ∃ word ∈ play.sent[position.1]?, ∃ names places found, .answer names places found ∈ play.moves ∧ word.1 ∈ names ∧ position.2.1 ∈ places

/-- For zero knowledge: the parts of leaves without salt cannot be guessed, even by a party that knows words and copies in full. -/
structure Honest.LeavesUnguessable (admits : T.Mode → List ClientRequest → Prop) (guess : ℝ≥0∞) : Prop where
  offline : ∀ secrets string coins, honest.Starts secrets string →
    let part (randomness : T.Randomness) : ℕ × ℕ × ℕ × ℕ → Option Bytes := fun (i, position) =>
      ((honest.held honest.first secrets string coins randomness)[i]?).bind fun held => (held.play (coins i).2).part
        ((if i = 0 then (layouts honest.first).model else (layouts honest.first).safeguard).proof false false) position
    Unguessable honest.sample (honest.KeptOffline honest.first secrets string coins) (honest.offline honest.first secrets string coins) part
      (fun randomness (i, position) => ∃ held ∈ (honest.held honest.first secrets string coins randomness)[i]?, (held.play (coins i).2).Opens position) guess
  online : ∀ before tosses, honest.Runs before admits →
    Unguessable (honest.tape _) (fun tape => (honest.play before tape tosses).kept) (honest.view before · tosses)
      (fun tape => (honest.play before tape tosses).part ((layouts before.batch.mode).online (honest.attempt before tape).1))
      (fun tape => (honest.play before tape tosses).Opens) guess

end FlashProve.Iop
