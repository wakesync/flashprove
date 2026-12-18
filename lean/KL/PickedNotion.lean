-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedNotion.lean: binding and soundness of KL/KeyedNotion.lean where the adversary picks spec and parameters after queries to the oracle; after Chiesa and Yogev (2024), 32.4.2 and 32.4.3. Definitions only.
The inputs fix relation and secrets without the oracle. What step 2 hashes, it hashes by the oracle; all later steps may read these digests.
It differs from the book: the extractor gives the committed secrets from the queries up to the commitments, those of step 2 and the indexer among them, and reads neither proof nor later queries; it asks no query and draws no coin, and no running time is stated; sizes aren't bounded apart, the indexer refuses what is too large. The other limits of KL/KeyedNotion hold. -/
import KL.KeyedNotion
noncomputable section
set_option autoImplicit false
open scoped ENNReal
namespace CommitAndProve.Preprocessing

/-- An algorithm with at most so many queries. -/
abbrev Within (lam queries : ℕ) (α : Type) : Type := {step : OracleAlgorithm lam α // step.QueryBound queries}

/-- For each input its digests, and an argument under them. -/
structure Family (lam : ℕ) {Input : Type} (Key Model Safeguards Request : Input → Type) where
  Digests : Input → Type
  digests : ∀ input, OracleAlgorithm lam (Digests input)
  argument : ∀ input, Digests input → Argument lam (Key input) (Model input) (Safeguards input) (Request input)

namespace Family
variable {lam : ℕ} {Input : Type} {Key Model Safeguards Request Shown : Input → Type} (F : Family lam Key Model Safeguards Request)
  (R : ∀ input, Relation (Key input) (Model input) (Safeguards input) (Request input) (Shown input))

abbrev Extractor : Type := ∀ input digests, Preprocessing.Extractor (F.argument input digests)

/-- Helper. The adversary picks an input, the digests are made and the indexer runs. The rest gets the trace of all three, if there are keys. -/
def afterPick {Rest : Input → Type} {α : Type} (picker : OracleAlgorithm lam (Σ input, Rest input))
    (rest : ∀ input digests, Rest input → (F.argument input digests).Keys → Trace lam → OracleAlgorithm lam α) : OracleAlgorithm lam (Option α) := do
  let (picked, first) ← picker.withTrace
  let (digests, second) ← (F.digests picked.1).withTrace
  (F.argument picked.1 digests).withKeysAndTrace fun keys third => rest picked.1 digests picked.2 keys (first ++ second ++ third)

/-- A cheating provider picks the input with tI queries. It sees digests and keys, and gives up or names both commitments with tC queries; then it gives an answer with tP queries. -/
abbrev Cheater (Answer : ∀ input, F.Digests input → Type) (tI tC tP : ℕ) : Type :=
  Within lam tI (Σ input, ∀ digests, let A := F.argument input digests; A.Keys → Option (Within lam tC (A.Commitment × A.Commitment × Within lam tP (Answer input digests))))

/-- Helper. With chance at most ε (tI + tC) tP the judge says yes to an answer that is wrong for the values extracted from all queries up to the commitments. -/
def CheatsAtMost (E : F.Extractor) {Answer : ∀ input, F.Digests input → Type}
    (judge : ∀ input digests, let A := F.argument input digests; A.Keys → A.Commitment → A.Commitment → Answer input digests → OracleAlgorithm lam Bool)
    (Wrong : ∀ input digests, Option (Model input) → Option (Safeguards input) → Answer input digests → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (tI tC tP : ℕ) (cheater : F.Cheater Answer tI tC tP),
    Pr (F.afterPick cheater.1 fun input digests next keys first => (next digests keys).elim (pure False) fun committer => do
        let ((cm, cm', prover), trace) ← committer.1.withTrace
        let answer ← prover.1
        let yes ← judge input digests keys cm cm' answer
        pure (yes = true ∧ Wrong input digests ((E input digests).model keys.1.1 cm (first ++ trace)) ((E input digests).safeguards keys.1.2 cm' (first ++ trace)) answer))
      (fun _ => {some True}) ≤ ε (tI + tC) tP

/-- **Binding**, at an input of the provider's choice. The clauses are those of Preprocessing.Binding. -/
structure Binding (E : F.Extractor) (ε : ℕ → ℕ → ℝ≥0∞) : Prop where
  modelIsMember : F.CheatsAtMost E (fun input digests keys cm _ π => (F.argument input digests).verifyModel keys.1.1 cm π) (fun _ _ model _ _ => model = none) ε
  safeguardsAreMember : F.CheatsAtMost E (fun input digests keys _ cm' π => (F.argument input digests).verifySafeguards keys.1.2 cm' π) (fun _ _ _ safeguards _ => safeguards = none) ε
  oneModel : F.CheatsAtMost E (fun input digests keys cm _ (x : _ × _) => (F.argument input digests).opensModel keys.1.1 cm x.1 x.2) (fun _ _ model _ x => model ≠ some x.1) ε
  oneSafeguards : F.CheatsAtMost E (fun input digests keys _ cm' (x : _ × _) => (F.argument input digests).opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ _ _ safeguards x => safeguards ≠ some x.1) ε

/-- **Soundness**, at an input of the provider's choice: if both commit proofs and the proof pass, the request is right, in the relation of that input, for the extracted model and safeguards. -/
def Soundness (E : F.Extractor) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  F.CheatsAtMost E (fun input digests => (F.argument input digests).acceptsAll) (fun input _ model safeguards x => ¬∃ m ∈ model, ∃ s ∈ safeguards, (R input).holds x.1 m s x.2.2.1) ε

/-- The same family with links. -/
def linked (L : ∀ input digests, Linking (F.argument input digests)) : Family lam Key Model Safeguards fun input => Option (Request input) :=
  ⟨F.Digests, F.digests, fun input digests => (L input digests).argument⟩
end Family

/-- Steps 1 and 2, where step 2 hashes: public parameters from the inputs alone, and their digests from the oracle. -/
structure HashedScheme (lam : ℕ) (C : Claims) extends Family lam C.Key C.Model C.Safeguards C.Request where
  derive : C.Spec → C.Par → C.PublicParameters
  linking : ∀ pp digests, Linking (argument pp digests)
  (requests links turns : C.Par → ℕ)

namespace HashedScheme
variable {lam : ℕ} {C : Claims} (X : HashedScheme lam C)
abbrev at' (input : C.Spec × C.Par) : C.PublicParameters := X.derive input.1 input.2
/-- The family over the two inputs. -/
def onInputs : Family lam (C.Key <| X.at' ·) (C.Model <| X.at' ·) (C.Safeguards <| X.at' ·) (C.Request <| X.at' ·) :=
  ⟨(X.Digests <| X.at' ·), (X.digests <| X.at' ·), (X.argument <| X.at' ·)⟩
/-- Step 2 draws no coins, and the admitted inputs get keys. -/
def GivesKeys (Admits : C.Spec → C.Par → Prop) : Prop := ∀ spec par f, let pp := X.derive spec par
  ∃ digests, (X.digests pp).run f = .pure digests ∧ (Admits spec par → PrCoins f (X.argument pp digests).index {none} = 0 ∧ Nonempty (C.Key pp) ∧ 0 < X.requests par)
/-- **Binding and soundness with spec and parameters picked after queries**, for the seven steps and with links. -/
structure IsSound (E : X.toFamily.Extractor) (β ε : ℕ → ℕ → ℝ≥0∞) : Prop where
  binding : X.onInputs.Binding (E <| X.at' ·) β
  soundness : X.onInputs.Soundness (C.relation <| X.at' ·) (E <| X.at' ·) ε
  linked : (X.onInputs.linked (X.linking <| X.at' ·)).Soundness (fun input => (C.relation (X.at' input)).withLinks) (fun _ digests => (X.linking _ digests).extractor (E _ digests)) ε
end HashedScheme

/-- A scheme of KL/KeyedNotion hashes nothing in step 2. -/
def Scheme.WithLinks.hashed {lam : ℕ} {C : Claims} (X : Scheme.WithLinks lam C) : HashedScheme lam C :=
  { X with Digests _ := Unit, digests _ := .pure (), argument pp _ := X.argument pp, linking pp _ := X.linking pp }
end CommitAndProve.Preprocessing
