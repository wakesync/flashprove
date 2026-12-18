-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGCount.lean: the provider keeps the count. It notes what it has served under all keys, and declines a request or a link that is past the budget. Beside KL/KeyedNotion.
Limits. Those of KL/KeyedNotion, but that any number of requests may be asked. They must still be right and taken by their keys; what the provider does with others isn't stated.
A declined request isn't counted, and shows that it was declined, which follows from the earlier requests. The count lives in one unbroken run: no restored or copied state, no failed tries.
The provider is a definition, to which no program is tied. The verifier counts nothing. -/
import KL.KeyedCore
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {lam : ℕ} {Key Model Safeguards Request Shown : Type}
variable (R : Relation Key Model Safeguards Request Shown) (A : Argument lam Key Model Safeguards Request) (budget : Budget Key Request)

variable {A} in
/-- Each prover key also holds its name. -/
def Argument.Keys.withNames (keys : A.Keys) : (A.ModelKey × A.SafeguardsKey) × (Key → (Key × A.ProverKey) × A.VerifierKey) := (keys.1, fun key => ((key, (keys.2 key).1), (keys.2 key).2))
/-- **The provider that counts.** The same steps; the state also holds what was served, under all keys. No proof means declined, and no verifier accepts that. -/
def Argument.counting : Argument lam Key Model Safeguards Request :=
  { A with
    ProverKey := Key × A.ProverKey
    Proof := Option A.Proof
    State := List (Key × Request) × A.State
    index := A.index.bind fun keys => .pure (keys.map Argument.Keys.withNames)
    commitSafeguards := fun ck st safeguards => (A.commitSafeguards ck st safeguards).bind fun out => .pure (out.1, out.2.1, [], out.2.2)
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove := fun pk st request => if budget st.1 (pk.1, request) then (A.prove pk.2 st.2 request).bind fun out => .pure (some out.1, st.1 ++ [(pk.1, request)], out.2) else .pure (none, st)
    verify := fun vk cm cm' request proof => proof.elim (.pure false) (A.verify vk cm cm' request) }
variable {A} in
/-- The same extractor. -/
def Extractor.counting (E : Extractor A) : Extractor (A.counting budget) := ⟨E.model, E.safeguards⟩
variable {A} in
/-- The same simulator, which counts as the provider does. -/
def Simulator.counting (S : Simulator A Shown) : Simulator (A.counting budget) Shown where
  State := List (Key × Request) × S.State
  start := S.start.map (Option.map fun started => ((started.1.1.withNames, started.1.2), [], started.2))
  answer st q := (S.answer st.2 q).map fun out => (out.1, st.1, out.2)
  prove st x shown := if budget st.1 x then (S.prove st.2 x shown).map fun out => (some out.1, st.1 ++ [x], out.2) else .pure (none, st)

/-- The sessions that got a proof. -/
def proved {X Proof : Type} (sessions : List (X × Option Proof)) : List (X × Proof) := sessions.filterMap fun session => session.2.map (session.1, ·)
/-- Both commit proofs pass. A request that the budget allows after those proved so far gets a proof that passes under its key; any other is declined. -/
def ServedOrDeclined (f : Oracle lam) (v : (A.counting budget).View) : Prop :=
  let (keys, (cm, π), (cm', π')) := v.ivk
  (Passes f (A.verifyModel keys.1.1 cm π) ∧ Passes f (A.verifySafeguards keys.1.2 cm' π')) ∧
  ∀ earlier session, earlier ++ [session] <+: v.sessions →
    if budget ((proved earlier).map (·.1)) session.1 then ∃ proof ∈ session.2, Passes f (A.verify (keys.2 session.1.1).2 cm cm' session.1.2 proof) else session.2 = none
/-- No bound on what is asked. -/
def anyNumber : Budget Key Request := fun _ _ => True
/-- **The primitive with a provider that counts.** The environment asks any number of right requests under keys that take them. -/
structure IsCountingArgument (E : Extractor A) (S : Simulator A Shown) (α : ℝ≥0∞) (β ε : ℕ → ℕ → ℝ≥0∞) (ζ : ℕ → ℝ≥0∞) : Prop where
  opens : ∀ model safeguards, Pr (openExp (A.counting budget) model safeguards) (fun _ => {some false}) ≤ α
  serves : ∀ model safeguards (V : (A.counting budget).Watcher) Z, Fair R (A.counting budget) anyNumber model safeguards Z →
    ∀ f, PrCoins f (realExp (A.counting budget) model safeguards V Z) {out | ∃ v ∈ out, ¬ServedOrDeclined A budget f v} ≤ α
  binding : Binding (A.counting budget) (E.counting budget) β
  soundness : Soundness R (A.counting budget) (E.counting budget) ε
  zeroKnowledge : ZeroKnowledge R (A.counting budget) anyNumber (S.counting budget) ζ
end CommitAndProve.Preprocessing
