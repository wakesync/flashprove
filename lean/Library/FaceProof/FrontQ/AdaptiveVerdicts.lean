-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FrontQ/AdaptiveVerdicts.lean: one program checks the batch once, the client's rest at each variant and every slot's file,
and its value gives all decisions and readings.
-/
import FaceProof.FrontQ.AdaptiveMany

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Weights Safeguard Verdict : Type}

theorem option_mapM_id {α β : Type} (g : α → Option β) : ∀ l : List α, (l.map g).mapM (m := Option) id = l.mapM g
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.mapM_cons, List.mapM_cons, option_mapM_id g l]; rfl

theorem mem_of_mapM {α β : Type} {g : α → Option β} : ∀ {l : List α} {vs : List β}, l.mapM g = some vs → vs.length = l.length ∧ ∀ v ∈ vs, ∃ a ∈ l, g a = some v
  | [], vs, e => by cases e; exact ⟨rfl, fun _ m => nomatch m⟩
  | a :: l, vs, e => by
    rw [List.mapM_cons] at e
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ws, hw, e⟩ := Option.bind_eq_some_iff.1 e
    obtain rfl : v :: ws = vs := Option.some.inj e
    obtain ⟨len, each⟩ := mem_of_mapM hw
    refine ⟨by rw [List.length_cons, List.length_cons, len], fun x m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨a, List.mem_cons_self, hv⟩
    · obtain ⟨b, mb, eb⟩ := each x m
      exact ⟨b, List.mem_cons_of_mem _ mb, eb⟩

theorem at_mapM {α β : Type} {h : Hash} (f : α → Check β) : ∀ l : List α, Check.at h (l.mapM f) = l.mapM fun a => Check.at h (f a)
  | [] => by rw [List.mapM_nil, List.mapM_nil]; exact Check.at_pure _ _
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons, Check.at_bind]
    refine congrArg _ (funext fun v => ?_)
    rw [Check.at_bind, at_mapM f l]
    refine congrArg _ (funext fun vs => ?_)
    exact Check.at_pure _ _

variable {protocol : Protocol Weights Safeguard Verdict}

/-- What the bit check's files say together. -/
def Protocol.together (protocol : Protocol Weights Safeguard Verdict) (reads : List (Option (ℕ × Verdict))) : Option (List (ℕ × Verdict)) :=
  (reads.mapM id).bind fun verdicts => if (verdicts.map (·.1)).Perm (List.range protocol.slots) then some verdicts else none

/-- The batch once, the client's rest at each prompt, then every file of the evidence, if it has one for each slot. -/
def Protocol.eachThenAll (protocol : Protocol Weights Safeguard Verdict) (textOnly : Bool) (c : Commitment) (prompts : List (List Token)) (output : List Token) (files : ProofFiles)
    (evidence : List Bytes) : DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × Verdict))) :=
  (protocol.checkBatch (c, files.safeguardCommitment) files (none, none)).run >>= fun
    | none => pure ([], [])
    | some batch => (prompts.mapM fun prompt =>
        (protocol.clientRest textOnly prompt output files batch).run >>= fun r => pure (prompt, r.isSome)) >>= fun checked =>
          (if evidence.length = protocol.slots then evidence.mapM fun file => (protocol.slotRead batch file).run else pure []) >>= fun reads => pure (checked, reads)

theorem eachThenAll_evaluate (h : Hash) (textOnly : Bool) (c : Commitment) (prompts : List (List Token)) (output : List Token) (files : ProofFiles) (evidence : List Bytes) :
    (protocol.eachThenAll textOnly c prompts output files evidence).evaluate h =
      match Check.at h (protocol.checkBatch (c, files.safeguardCommitment) files (none, none)) with
      | none => ([], [])
      | some batch => (prompts.map fun prompt => (prompt, (Check.at h (protocol.clientRest textOnly prompt output files batch)).isSome),
          if evidence.length = protocol.slots then evidence.map fun file => Check.at h (protocol.slotRead batch file) else []) := by
  unfold Protocol.eachThenAll Check.at
  rw [evaluate_bind]
  rcases DeterministicOracleAlgorithm.evaluate h (protocol.checkBatch (c, files.safeguardCommitment) files (none, none)).run with _ | batch
  · rfl
  · by_cases z : evidence.length = protocol.slots
    · simp only [if_pos z, evaluate_mapM, evaluate_bind, evaluate_pure]
    · simp only [if_neg z, evaluate_mapM, evaluate_bind, evaluate_pure]

theorem eachThenAll_asks (h : Hash) (textOnly : Bool) (c : Commitment) (prompts : List (List Token)) (output : List Token) (files : ProofFiles) (evidence : List Bytes) :
    asks h (protocol.eachThenAll textOnly c prompts output files evidence) =
      asks h (protocol.checkBatch (c, files.safeguardCommitment) files (none, none)).run ++
      match Check.at h (protocol.checkBatch (c, files.safeguardCommitment) files (none, none)) with
      | none => []
      | some batch => (prompts.flatMap fun prompt => asks h (protocol.clientRest textOnly prompt output files batch).run) ++
          if evidence.length = protocol.slots then evidence.flatMap fun file => asks h (protocol.slotRead batch file).run else [] := by
  unfold Protocol.eachThenAll Check.at
  rw [asks_bind]
  congr 1
  rcases DeterministicOracleAlgorithm.evaluate h (protocol.checkBatch (c, files.safeguardCommitment) files (none, none)).run with _ | batch
  · rfl
  · by_cases z : evidence.length = protocol.slots
    · simp only [if_pos z, asks_mapM, asks_bind, asks_pure, List.append_nil]
    · simp only [if_neg z, asks_mapM, asks_bind, asks_pure, List.append_nil]

/-- The value gives the bit check's readings. -/
theorem read_all {h : Hash} {cc : Commitment × Commitment} {files : ProofFiles} {evidence : List Bytes} {slot : ℕ} :
    (Check.at h (protocol.bitCheck cc files evidence)).bind (·.lookup slot) =
      ((match Check.at h (protocol.checkBatch cc files (none, none)) with
        | none => protocol.together []
        | some batch => protocol.together (if evidence.length = protocol.slots then evidence.map fun file => Check.at h (protocol.slotRead batch file) else [])).bind (·.lookup slot)) := by
  have nil : (protocol.together []).bind (·.lookup slot) = none := by
    unfold Protocol.together
    rw [List.mapM_nil]
    show (if _ then some [] else none : Option (List (ℕ × Verdict))).bind _ = none
    split <;> rfl
  rw [bitCheck_split, Check.at_bind]
  rcases Check.at h (protocol.checkBatch cc files (none, none)) with _ | batch
  · exact nil.symm
  · rw [Option.bind_some, Check.at_bind, at_mapM]
    dsimp only
    by_cases z : evidence.length = protocol.slots
    · rw [if_pos z]
      unfold Protocol.together
      rw [option_mapM_id]
      rcases evidence.mapM fun file => Check.at h (protocol.slotRead batch file) with _ | verdicts
      · rfl
      · rw [Option.bind_some, Option.bind_some, Check.at_bind, Check.at_guard]
        split
        · rw [Option.bind_some, Check.at_pure]
        · rfl
    · rw [if_neg z, nil]
      rcases e : evidence.mapM fun file => Check.at h (protocol.slotRead batch file) with _ | verdicts
      · rfl
      · rw [Option.bind_some, Check.at_bind, Check.at_guard, if_neg fun p => z ?_]
        · rfl
        · have := p.length_eq
          rw [List.length_map, List.length_range, (mem_of_mapM e).1] at this
          exact this

end FlashProve.Compiler
