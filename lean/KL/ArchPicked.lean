-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchPicked.lean: the properties of KL/ArchNotion where the adversary picks spec and protocol parameters after queries to the oracle, and for completeness and zero knowledge also model and constraints; after Chiesa and Yogev (2024), 32.4. Definitions only.
The inputs fix relation and data without the oracle. What step 2 hashes, it hashes by the oracle; all later steps may read these digests. The extractor asks no query, draws no coin, and reads one trace.
In both worlds of zero knowledge the oracle is uniform up to the commitments, and digests and keys are honest; from then on the simulator answers new queries. It reads all earlier queries, where the book's asks the oracle and names the answers that it sets.
No running time is stated. The other limits of KL/ArchNotion hold. -/
import KL.ArchNotion
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture

/-- An algorithm with at most so many queries. -/
abbrev Within (lam queries : ℕ) (α : Type) : Type := {step : OracleAlgorithm lam α // step.QueryBound queries}

section
variable {lam blocks : ℕ} {Key Request Shown : Type} {Data : Part blocks → Type} (R : Relation Key Data Request Shown) (A : Argument lam Key Data Request)
/-- The second pick: model and constraints, a verifier with so many queries, an environment that is fair to these data, and a test on the view. -/
structure Choice (queries : ℕ) where
  data : ∀ part, Data part
  watcher : A.Watcher
  environment : A.Environment
  test : Set A.View
  few : ∀ start, (watcher start).QueryBound queries
  fair : Fair R A data environment
variable {R A} {queries : ℕ} (choice : Choice R A queries) (keys : A.Keys)
/-- The argument whose indexer has run. -/
def Argument.under : Argument lam Key Data Request := { A with index := .pure (some keys) }
def Choice.real : OracleAlgorithm lam (Option A.View) := realExp (A.under keys) choice.data choice.watcher choice.environment
/-- The simulator's keys aren't read, and a query that was answered keeps its first answer. -/
def Simulator.after (S : Simulator A Shown) (asked : Trace lam) : Simulator A Shown where
  State := Trace lam × S.State
  start := S.start.map (Option.map fun started => ((keys, started.1.2), asked, started.2))
  answer st q := (S.answer st.2 q).map fun out => let r := (st.1.lookup q).getD out.1; (r, st.1 ++ [(q, r)], out.2)
  prove st x shown := (S.prove st.2 x shown).map fun out => (out.1, st.1, out.2)
def Choice.ideal (S : Trace lam → Simulator A Shown) (asked : Trace lam) : PMF (Option A.View) := idealExp R A ((S asked).after keys asked) choice.data choice.watcher choice.environment
end

/-- For each input its digests, and an argument under them. -/
structure Family (lam : ℕ) {Input : Type} {blocks : Input → ℕ} (Key : Input → Type) (Data : ∀ input, Part (blocks input) → Type) (Request : Input → Type) where
  Digests : Input → Type
  digests : ∀ input, OracleAlgorithm lam (Digests input)
  argument : ∀ input, Digests input → Argument lam (Key input) (Data input) (Request input)

namespace Family
variable {lam : ℕ} {Input : Type} {blocks : Input → ℕ} {Key Request Shown : Input → Type} {Data : ∀ input, Part (blocks input) → Type} (F : Family lam Key Data Request)
  (R : ∀ input, Relation (Key input) (Data input) (Request input) (Shown input)) (budget : ∀ input, Budget (Key input) (Request input))
abbrev Extractor : Type := ∀ input digests, Architecture.Extractor (F.argument input digests)
/-- It gets input, digests and all queries up to the commitments; neither model nor constraints, but the queries of the secrets' pick. -/
abbrev Simulator (Shown : Input → Type) : Type 1 := ∀ input digests, Trace lam → Architecture.Simulator (F.argument input digests) (Shown input)

/-- Helper. The adversary picks an input, the digests are made and the indexer runs. The rest gets the trace of all three, if there are keys. -/
def afterPick {Rest : Input → Type} {α : Type} (picker : OracleAlgorithm lam (Σ input, Rest input))
    (rest : ∀ input digests, Rest input → (F.argument input digests).Keys → Trace lam → OracleAlgorithm lam α) : OracleAlgorithm lam (Option α) := do
  let (picked, first) ← picker.withTrace
  let (digests, second) ← (F.digests picked.1).withTrace
  (F.argument picked.1 digests).withKeys fun keys third => rest picked.1 digests picked.2 keys (first ++ second ++ third)

/-- A cheating provider picks the input with tI queries. It sees digests and keys, and gives up or names all commitments with tC queries; then it gives an answer with tP queries. -/
abbrev Cheater (Answer : ∀ input, F.Digests input → Type) (tI tC tP : ℕ) : Type :=
  Within lam tI (Σ input, ∀ digests, let A := F.argument input digests; A.Keys → Option (Within lam tC ((Part (blocks input) → A.Commitment) × Within lam tP (Answer input digests))))
/-- Helper. With chance at most ε (tI + tC) tP the judge says yes to an answer that is wrong for the values extracted from all queries up to the commitments. -/
def CheatsAtMost (E : F.Extractor) {Answer : ∀ input, F.Digests input → Type}
    (judge : ∀ input digests, let A := F.argument input digests; A.Keys → (Part (blocks input) → A.Commitment) → Answer input digests → OracleAlgorithm lam Bool)
    (Wrong : ∀ input digests, (∀ part, Option (Data input part)) → Answer input digests → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (tI tC tP : ℕ) (cheater : F.Cheater Answer tI tC tP),
    Pr (F.afterPick cheater.1 fun input digests next keys first => (next digests keys).elim (pure False) fun committer => do
        let ((cm, prover), trace) ← committer.1.withTrace
        let answer ← prover.1
        let yes ← judge input digests keys cm answer
        pure (yes = true ∧ Wrong input digests (fun part => E input digests part (keys.1 part) (cm part) (first ++ trace)) answer))
      (fun _ => {some True}) ≤ ε (tI + tC) tP

/-- **Binding**, for the model, and for a block that the provider names with its answer. -/
structure Binding (E : F.Extractor) (ε : ℕ → ℕ → ℝ≥0∞) : Prop where
  modelIsMember : F.CheatsAtMost E (fun input digests keys cm π => let A := F.argument input digests; A.verifyCommit none (A.name none (keys.1 none)) (cm none) π) (fun _ _ found _ => found none = none) ε
  blockIsMember : F.CheatsAtMost E (fun input digests keys cm (x : Fin _ × _) => let A := F.argument input digests; A.verifyCommit (some x.1) (A.name _ (keys.1 _)) (cm (some x.1)) x.2) (fun _ _ found x => found (some x.1) = none) ε
  oneModel : F.CheatsAtMost E (fun input digests keys cm (x : _ × _) => (F.argument input digests).opens none (keys.1 none) (cm none) x.1 x.2) (fun _ _ found x => found none ≠ some x.1) ε
  oneBlock : F.CheatsAtMost E (fun input digests keys cm (x : Σ b, Data input (some b) × (F.argument input digests).Coins (some b)) => (F.argument input digests).opens (some x.1) (keys.1 _) (cm (some x.1)) x.2.1 x.2.2)
    (fun _ _ found x => found (some x.1) ≠ some x.2.1) ε
/-- **Soundness**: if all commit proofs and the proof pass, the request holds, in the relation of the picked input, for the extracted model and constraints. -/
def Soundness (E : F.Extractor) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  F.CheatsAtMost E (fun input digests keys cm (x : Key input × _ × _ × _) => (F.argument input digests).accepts (keys.2 x.1).2 cm x.2.1 x.2.2.1 x.2.2.2)
    (fun input _ found x => ¬∃ data, (∀ part, found part = some (data part)) ∧ (R input).holds x.1 data x.2.2.1) ε

/-- It picks the input with tI queries. It sees digests and keys, and gives up or makes its second pick with tW queries; then it watches with tV queries. -/
abbrev Picker (tI tW tV : ℕ) : Type :=
  Within lam tI (Σ input, ∀ digests, let A := F.argument input digests; A.Keys → Option (Within lam tW (Choice (R input) A tV)))
variable {F R} in
/-- Helper. The mean of a value after both picks, over oracle and coins. It counts as 0 if there are no keys or the picker gives up. -/
def mean {tI tW tV : ℕ} (picker : F.Picker R tI tW tV)
    (value : ∀ input digests, let A := F.argument input digests; A.Keys → Choice (R input) A tV → Trace lam → Oracle lam → ℝ≥0∞) : ℝ≥0∞ :=
  let picked := F.afterPick picker.1 fun input digests next keys first => (next digests keys).elim (pure 0) fun second => do
    let (choice, trace) ← second.1.withTrace
    pure (value input digests keys choice (first ++ trace))
  ∫⁻ f, ∑' out, picked.run f (some out) * out f ∂U lam
/-- **Completeness**: the picked data are opened, and the provider proves within the budget and declines past it. -/
def Completeness (α : ℝ≥0∞) : Prop := ∀ (tI tW tV : ℕ) (picker : F.Picker R tI tW tV),
  mean picker (fun _ _ keys choice _ f => PrCoins f (openExp (.under keys) choice.data) {some false}) ≤ α ∧
  mean picker (fun input _ keys choice _ f => PrCoins f (choice.real keys) {out | ∃ v ∈ out, ¬ServedOrDeclined _ (budget input) f v}) ≤ α
/-- **Zero knowledge**: the test passes as often in both worlds, up to ζ at the number of all the adversary's queries. -/
def ZeroKnowledge (S : F.Simulator Shown) (ζ : ℕ → ℝ≥0∞) : Prop := ∀ (tI tW tV : ℕ) (picker : F.Picker R tI tW tV),
  let real := mean picker fun _ _ keys choice _ f => PrCoins f (choice.real keys) (some '' choice.test)
  let ideal := mean picker fun input digests keys choice asked _ => prob (choice.ideal keys (S input digests) asked) (some '' choice.test)
  real ≤ ideal + ζ (tI + tW + tV) ∧ ideal ≤ real + ζ (tI + tW + tV)
end Family

/-- A scheme with links whose step 2 hashes, with extractor and simulators: public parameters from the inputs alone, and their digests from the oracle. -/
structure Hashed (lam : ℕ) (C : Claims) extends Family lam C.Key C.Data C.Request where
  derive : C.Spec → C.Par → C.PublicParameters
  Group : C.PublicParameters → Type
  group : ∀ pp, C.Key pp → Group pp
  links : ∀ pp digests, Links (argument pp digests) (Group pp)
  (requests most : ∀ pp, Group pp → ℕ)
  turns : C.PublicParameters → ℕ
  extractor : ∀ pp digests, Extractor (argument pp digests)
  simulator : ∀ pp digests, Trace lam → Simulator (argument pp digests) (C.Shown pp)
  linkedSimulator : ∀ pp digests, Trace lam → Simulator ((links pp digests).argument (group pp)) (Option (C.Shown pp))

namespace Hashed
variable {lam : ℕ} {C : Claims} (X : Hashed lam C)
abbrev at' (input : C.Spec × C.Par) : C.PublicParameters := X.derive input.1 input.2
/-- The family over the two inputs, without links and with them. -/
def onInputs : Family lam (C.Key <| X.at' ·) (C.Data <| X.at' ·) (C.Request <| X.at' ·) := ⟨(X.Digests <| X.at' ·), (X.digests <| X.at' ·), (X.argument <| X.at' ·)⟩
def linked : Family lam (C.Key <| X.at' ·) (C.Data <| X.at' ·) (Option <| C.Request <| X.at' ·) := ⟨(X.Digests <| X.at' ·), (X.digests <| X.at' ·), fun _ digests => (X.links _ digests).argument (X.group _)⟩
/-- **Binding and soundness with spec and parameters picked after queries**, without links and with them. -/
def IsSound (β ε : ℕ → ℕ → ℝ≥0∞) : Prop := let R input := C.relation (X.at' input); let E input := X.extractor (X.at' input)
  (X.onInputs.Binding E β ∧ X.onInputs.Soundness R E ε) ∧ X.linked.Binding E β ∧ X.linked.Soundness (R · |>.withLinks) E ε
/-- **Completeness and zero knowledge with model and constraints picked after queries too**, without links and with them. -/
def ServesAndHides (α : ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop := let R input := C.relation (X.at' input)
  let core input := let pp := X.at' input; byGroup (X.group pp) (X.turns pp) fun g => upTo (X.requests pp g)
  let linked input := let pp := X.at' input; byGroup (X.group pp) (X.turns pp) fun g => renewing (X.most pp g) (X.requests pp g)
  (X.onInputs.Completeness R core α ∧ X.onInputs.ZeroKnowledge R (X.simulator <| X.at' ·) ζ) ∧ X.linked.Completeness (R · |>.withLinks) linked α ∧ X.linked.ZeroKnowledge (R · |>.withLinks) (X.linkedSimulator <| X.at' ·) ζ
/-- **The primitive**, with all picks after queries. Verifier keys name the commit keys, and step 2 draws no coins; the admitted inputs get keys, and each group may serve a request. -/
structure IsSecure (Admits : C.Spec → C.Par → Prop) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  keys : ∀ pp digests, (X.argument pp digests).NamesCommitKeys ∧ ((X.links pp digests).argument (X.group pp)).NamesCommitKeys
  givesKeys : ∀ spec par f, let pp := X.derive spec par; ∃ digests, (X.digests pp).run f = .pure digests ∧
    (Admits spec par → PrCoins f (X.argument pp digests).index {none} = 0 ∧ (Nonempty (C.Key pp) ∧ (X.group pp).Surjective) ∧ 0 < X.turns pp ∧ ∀ g, 0 < X.requests pp g)
  isSound : X.IsSound β ε
  servesAndHides : X.ServesAndHides α ζ
end Hashed
end CommitAndProve.Architecture
