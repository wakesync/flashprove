-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Batches
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {D : Type}

/-! **Instructions to a bound-enforcing batch prover.** An _instruction_ is one of the following.

- It is a proving step, which is a renewal step, or a batch step with a batch layout and a number, its _batch number_.
- It is a _disclosure instruction_, which discloses a request. It also has the position of a proving step, counted from $0$, a batch layout and a slot. -/
abbrev BatchInstruction (P : HolographicProtocol) : Type :=
  Option (P.BatchLayout × ℕ) ⊕ ℕ × P.BatchLayout × ℕ × ProofRequest

/-! **Correctly scored requests to prove.** A request to prove is _correctly scored_ for a model class on tensors (`SpecOnTensors`) and tensors $W$ and $G$ if it satisfies the decoding rules for $W$ (`SpecOnTensors.MeetsScore`), and the number that holds its safeguard bits is the safeguard number for $W$ and $G$ (`SpecOnTensors.bits`). -/
def SpecOnTensors.IsCorrectlyScored (s : SpecOnTensors) (W G : Tensors)
    (r : ProofRequest) :
    Prop :=
  s.HasScore W r ∧ r.bits = s.bits W G r

/-! **The bound-enforcing batch prover.** The data of a batch prover (`KeyedIOP.batchProver`) and a number $t$ give the following prover with a state, the _bound-enforcing batch prover_ for $t$ proving steps. Its instances are instructions (`BatchInstruction`), and there is no further witness. Let $Z$ be the batch prover for these data, but with one link proof and one batch in place of the chosen proof bound. The secrets of the bound-enforcing batch prover are secrets of $Z$ with a list of requests for each batch number. It starts as $Z$ does, and keeps a _step log_ with one entry for each proving step so far.
A proving step is _refused_ unless the chosen proof bound admits it after the earlier ones that weren't refused (`ChosenProofBound.Admits`). In this case the step log gets a refusal, and the prover returns nothing. Otherwise the following happens.

1. The batch prover $Z$ responds to the proving step. For a batch step, it proves the requests of the batch number, and its step response covers all slots (`StepAnswer`).
2. The step log gets the batch layout, if any, the proof-string tuple, and the client string and the opening of each slot.
3. The prover returns the proof-string tuple and the three salted commitments of each slot (`HolographicProtocol.proveBatch`). Two are read off the opening, and the third is computed from it as in the check (`HolographicProtocol.readOpening`), under the proof-of-work fallback (`withWorkFallback`).
A disclosure instruction is answered from the step log, with the proof-string tuple of its proving step, and the client string and the opening of its slot. The prover returns nothing if the step log has a refusal or no entry for this proving step. The request and the batch layout of the instruction aren't read.
- A proving step is admitted if fewer than $t$ came before, refused ones included, and $Z$ admits it as a first proving step that discloses no request. Here a batch step has the requests of its batch number.
- A disclosure instruction is admitted if it refers to an earlier batch step with the same batch layout, refused or not, and $Z$ admits this batch step, with the requests of its batch number, as a first proving step that discloses the request at the slot. -/
def KeyedIOP.boundEnforcingProver (I : KeyedIOP D)
    (IsValid : Tensors → Tensors → ProofRequest → Prop)
    (H : HonestProvers I.iop) (bound : ChosenProofBound)
    (secrets : Set I.iop.Secrets) (t : ℕ) :
    StatefulProver I.iop.Keys Publication
      (BatchInstruction I.iop) (Option (StepAnswer × Bytes)) :=
  let P := I.iop
  let Z := I.batchProver IsValid H ⟨1, 1⟩ secrets
  { Secrets := secrets × (ℕ → List ProofRequest)
    Witness := Unit
    State := (ℕ → List ProofRequest) × H.Memory ×
      List (Option (Option P.BatchLayout × StepAnswer))
    start := fun keys (x, named) => do
      let (published, memory) ← Z.start keys x
      pure (published, named, memory, [])
    prove := fun keys (named, memory, log) instruction _ =>
      match instruction with
      | .inl step =>
        let layout := step.map fun (p, _) => p
        if bound.Admits (log.reduceOption.map fun (done, _) => done) layout
        then do
          let all p := (List.range (P.maxBatchSize p)).map
            (·, (⟨[], [], 0, 0⟩ : ProofRequest))    -- only slots are read
          let ((strings, own), memory) ← Z.prove keys memory
            (layout.map fun p => (p, all p))
            (step.elim [] fun (_, name) => named name :)
          let salted ← withWorkFallback <| own.mapM fun (_, opening) => do
            pure ((opening.drop 4).take 64 ++ (← hash (tagged 24
              ((opening.drop 68).take (32 + layout.elim 0 P.maskLength)))))
          pure (some ((strings, []), salted.flatten),
            named, memory, log ++ [some (layout, strings, own)])
        else pure (none, named, memory, log ++ [none])
      | .inr (n, _, slot, _) =>
        let logged := log[n]?.join.map fun (_, strings, own) =>
          ((strings, own[slot]?.toList), [])
        pure (logged, named, memory, log)
    Admits := fun (x, named) earlier instruction _ =>
      let steps := earlier.filterMap Sum.getLeft?
      match instruction with
      | .inl step => steps.length < t ∧
        Z.Admits x [] (step.map fun (p, _) => (p, []))
          (step.elim [] fun (_, name) => named name :)
      | .inr (n, p, slot, r) => ∃ name, steps[n]? = some (some (p, name)) ∧
        Z.Admits x [] (some (p, [(slot, r)])) (named name) }

/-! **Passing instructions.** Take an IOP, a chosen proof bound, secrets, a hash function, keys and a published value. The instructions (`BatchInstruction`) of a list, each with a response or none, _pass_ if the following holds.
A proving step is answered if and only if the chosen proof bound admits it after the earlier ones that were answered (`ChosenProofBound.Admits`). A disclosure instruction refers to a proving step of the list. It is answered if and only if this proving step is, and then with the same proof-string tuple (`ProofStrings`).
Read each answered instruction as a proving step of a batch prover with its step response, without the salted commitments. Here a proving step discloses no request, and a disclosure instruction is a batch step that discloses its request alone. Change the IOP so that each batch layout allows all prompts. Then the disclosed proofs pass (`HolographicProtocol.DisclosedPass`) in the view with these proving steps and the published value. -/
def HolographicProtocol.InstructionsPass (P : HolographicProtocol)
    (bound : ChosenProofBound) (secrets : P.Secrets) (hash : Hash)
    (keys : P.Keys) (published : Publication)
    (instructions : List (BatchInstruction P × Option (StepAnswer × Bytes))) :
        Prop :=
  let steps := instructions.filterMap fun (instruction, answer) =>
    instruction.getLeft?.map (·, answer.map fun (a, _) => a.strings)
  (∀ i step strings, steps[i]? = some (step, strings) →
    (strings.isSome ↔ bound.Admits
      (((steps.take i).filter fun (_, answer) => answer.isSome).map
        fun (done, _) => done) step)) ∧
  (∀ i disclosed answer, (.inr (i, disclosed), answer) ∈ instructions →
    steps[i]?.map (fun (_, strings) => strings) =
      some (answer.map fun (a, _) => a.strings)) ∧
  let disclosed : List (DisclosedStep P × StepAnswer) :=
      instructions.filterMap fun
    | (_, none) => none
    | (.inl step, some (a, _)) => some (step.map fun (p, _) => (p, []), a)
    | (.inr (_, p, slot, r), some (a, _)) => some (some (p, [(slot, r)]), a)
  { P with Allows _ _ := True }.DisclosedPass secrets hash keys.commitKeys
    keys.indexKey { key := published, proofs := disclosed }

end Statements
