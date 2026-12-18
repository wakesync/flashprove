-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedHides.lean: completeness and zero knowledge of KL/KeyedNotion.lean where the adversary picks spec and parameters, and after the keys model and safeguards, with queries to the oracle before each pick; after Chiesa and Yogev (2024), 32.4.1 and 32.4.7. Definitions only.
In both worlds the oracle is uniform up to the commitments, and digests and keys are honest. From then on the simulator answers new queries.
Weaker than 32.4.7 in two points: the simulator reads all queries, where the book's asks the oracle and names the answers that it sets; and no running time is stated. The other limits of KL/KeyedNotion hold. -/
import KL.PickedNotion
noncomputable section
set_option autoImplicit false
open scoped ENNReal
namespace CommitAndProve.Preprocessing
section
variable {lam : ℕ} {Key Model Safeguards Request Shown : Type}
variable (R : Relation Key Model Safeguards Request Shown) (A : Argument lam Key Model Safeguards Request) (budget : Budget Key Request)
/-- The second pick: secrets, a verifier with so many queries, an environment that is fair to these secrets, and a test on the view. -/
structure Choice (queries : ℕ) where
  model : Model
  safeguards : Safeguards
  watcher : A.Watcher
  environment : A.Environment
  test : Set A.View
  few : ∀ start, (watcher start).QueryBound queries
  fair : Fair R A budget model safeguards environment
variable {R A budget} {queries : ℕ} (choice : Choice R A budget queries) (keys : A.Keys)
/-- The argument whose indexer has run. -/
def Argument.under : Argument lam Key Model Safeguards Request := { A with index := .pure (some keys) }
def Choice.real : OracleAlgorithm lam (Option A.View) := realExp (A.under keys) choice.model choice.safeguards choice.watcher choice.environment
/-- The simulator's keys aren't read, and a query that was answered keeps its first answer. -/
def Simulator.after (S : Simulator A Shown) (asked : Trace lam) : Simulator A Shown where
  State := Trace lam × S.State
  start := S.start.map (Option.map fun started => ((keys, started.1.2), asked, started.2))
  answer st q := (S.answer st.2 q).map fun out => let r := (st.1.lookup q).getD out.1; (r, st.1 ++ [(q, r)], out.2)
  prove st x shown := (S.prove st.2 x shown).map fun out => (out.1, st.1, out.2)
def Choice.ideal (S : Trace lam → Simulator A Shown) (asked : Trace lam) : PMF (Option A.View) :=
  idealExp R A ((S asked).after keys asked) choice.model choice.safeguards choice.watcher choice.environment
end

namespace Family
variable {lam : ℕ} {Input : Type} {Key Model Safeguards Request Shown : Input → Type} (F : Family lam Key Model Safeguards Request)
  (R : ∀ input, Relation (Key input) (Model input) (Safeguards input) (Request input) (Shown input)) (budget : ∀ input, Budget (Key input) (Request input))
/-- It picks the input with tI queries. It sees digests and keys, and gives up or makes its second pick with tW queries; then it watches with tV queries. -/
abbrev Picker (tI tW tV : ℕ) : Type :=
  Within lam tI (Σ input, ∀ digests, let A := F.argument input digests; A.Keys → Option (Within lam tW (Choice (R input) A (budget input) tV)))
variable {F R budget} in
/-- Helper. The mean of a value after both picks, over oracle and coins. It counts as 0 if there are no keys or the picker gives up. -/
def mean {tI tW tV : ℕ} (picker : F.Picker R budget tI tW tV)
    (value : ∀ input digests, let A := F.argument input digests; A.Keys → Choice (R input) A (budget input) tV → Trace lam → Oracle lam → ℝ≥0∞) : ℝ≥0∞ :=
  let picked := F.afterPick picker.1 fun input digests next keys first => (next digests keys).elim (pure 0) fun second => do
    let (choice, trace) ← second.1.withTrace
    pure (value input digests keys choice (first ++ trace))
  ∫⁻ f, ∑' out, picked.run f (some out) * out f ∂U lam
/-- **Completeness**: the picked secrets are opened, and all requests are served. -/
def Completeness (α : ℝ≥0∞) : Prop := ∀ (tI tW tV : ℕ) (picker : F.Picker R budget tI tW tV),
  mean picker (fun _ _ keys choice _ f => PrCoins f (openExp (.under keys) choice.model choice.safeguards) {some false}) ≤ α ∧
  mean picker (fun input digests keys choice _ f => PrCoins f (choice.real keys) {out | ∃ v ∈ out, ¬Served (F.argument input digests) f v}) ≤ α
/-- It gets input, digests and all queries up to the commitments; neither model nor safeguards, but the queries of their pick. -/
abbrev Simulator (Shown : Input → Type) : Type 1 := ∀ input digests, Trace lam → Preprocessing.Simulator (F.argument input digests) (Shown input)
/-- **Zero knowledge**: the test passes as often in both worlds, up to ζ at the number of all the adversary's queries. -/
def ZeroKnowledge (S : F.Simulator Shown) (ζ : ℕ → ℝ≥0∞) : Prop := ∀ (tI tW tV : ℕ) (picker : F.Picker R budget tI tW tV),
  let real := mean picker fun _ _ keys choice _ f => PrCoins f (choice.real keys) (some '' choice.test)
  let ideal := mean picker fun input digests keys choice asked _ => prob (choice.ideal keys (S input digests) asked) (some '' choice.test)
  real ≤ ideal + ζ (tI + tW + tV) ∧ ideal ≤ real + ζ (tI + tW + tV)
end Family

namespace HashedScheme
variable {lam : ℕ} {C : Claims} (X : HashedScheme lam C) (S : ∀ pp digests, Trace lam → (X.linking pp digests).Simulator (C.Shown pp))
/-- **Completeness and zero knowledge with inputs and secrets picked after queries**, for the seven steps and with links. -/
def ServesAndHides (α : ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop :=
  let R input := C.relation (X.at' input); let L := X.onInputs.linked (X.linking <| X.at' ·)
  let core input := upTo (X.requests input.2); let linked input := renewing (X.links input.2) (X.requests input.2) (X.turns input.2)
  (X.onInputs.Completeness R core α ∧ X.onInputs.ZeroKnowledge R core (fun _ digests asked => (S _ digests asked).toSimulator) ζ) ∧
  L.Completeness (R · |>.withLinks) linked α ∧ L.ZeroKnowledge (R · |>.withLinks) linked (fun _ digests asked => (S _ digests asked).linked) ζ
/-- **The primitive**, with all picks after queries. -/
structure IsSecure (Admits : C.Spec → C.Par → Prop) (E : X.toFamily.Extractor) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  givesKeys : X.GivesKeys Admits
  isSound : X.IsSound E β ε
  servesAndHides : X.ServesAndHides S α ζ
end HashedScheme
end CommitAndProve.Preprocessing
