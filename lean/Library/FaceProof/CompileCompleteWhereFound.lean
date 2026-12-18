-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/CompileCompleteWhereFound.lean: the compiled service is complete at the hash functions at which searches find, and under the rule of Face/WorkEnd at all, if the honest provers are complete where searches find.
The texts of FaceProof/ProverGeneral and CompileComplete over the attempts of Face/CompileCompleteWhereFound.
-/
import Face.CompileCompleteWhereFound
import FaceProof.CompileComplete

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped Classical

namespace FlashProve.Compiler

attribute [-simp] evaluate_hash

section rounds
variable {Name α β : Type} [DecidableEq Name] (h : Hash)

theorem length_chainState (state : Bytes) (label : String) (data : Bytes) : ((chain state label data).evaluate h).state.length = 32 := by
  simp only [chain, evaluate_bind, evaluate_pure, length_hash]

theorem length_flushState {transcript : Transcript} (long : transcript.state.length = 32) : (transcript.flush.evaluate h).state.length = 32 := by
  unfold Transcript.flush; split
  exacts [long, length_chainState ..]

theorem length_absorbState (transcript : Transcript) (label : String) (data : Bytes) : ((transcript.absorb label data).evaluate h).state.length = 32 := by
  simp only [Transcript.absorb, evaluate_bind]; exact length_chainState ..

/-- Where searches find, the noted strategy writes the same file and keeps its bit. -/
theorem Strategy.run_noting (finds : SearchesFind h) (strategy : Strategy Name β) : ∀ (found : Bool) (transcript : Transcript) trees file, transcript.state.length = 32 →
    ((strategy.noting found).run transcript trees file).evaluate h =
      (((strategy.run transcript trees file).evaluate h).1, ((strategy.run transcript trees file).evaluate h).2, found) := by
  induction strategy with
  | done result => intros; rfl
  | message bytes next ih => intro found transcript trees file long; exact ih _ _ _ _ long
  | oracle name shape leaves next ih =>
    intro found transcript trees file long
    simp only [Strategy.noting, Strategy.run, evaluate_bind]; exact ih _ _ _ _ (length_absorbState ..)
  | coins count next ih =>
    intro found transcript trees file long
    simp only [Strategy.noting, Strategy.run, evaluate_bind]; exact ih _ _ _ _ _ (length_flushState h long)
  | draw cells next ih =>
    intro found transcript trees file long
    simp only [Strategy.noting, Strategy.run, evaluate_bind]; exact ih _ _ _ _ _ (length_absorbState ..)
  | answer names places marked next ih =>
    intro found transcript trees file long
    simp only [Strategy.noting, Strategy.run, evaluate_bind]
    refine ih _ _ _ _ ?_
    cases marked
    exacts [length_flushState h long, length_absorbState ..]
  | work bits next ih =>
    intro found transcript trees file long
    simp only [Strategy.noting, Strategy.run, evaluate_bind]
    have same : (found && (((search bits (transcript.flush.evaluate h).state (2 ^ (bits + 9)) 0).evaluate h).isSome || decide (32 < bits))) = found := by
      by_cases few : bits ≤ 32
      · rw [finds bits few _ (length_flushState h long), Bool.true_or, Bool.and_true]
      · rw [decide_eq_true (Nat.not_le.1 few), Bool.or_true, Bool.and_true]
    rw [same]
    exact ih _ _ _ _ _ (length_absorbState ..)

/-- The attempt that is kept is read from the start. -/
theorem Attempts.AcceptedWhereFound.write (finds : SearchesFind h) {attempts : Attempts Name β} {rounds : Bytes → Rounds Name α}
    {oracles : List (Name × TreeShape × Leaves)} {agree : Bytes → β → α → Prop} (accepted : attempts.AcceptedWhereFound rounds oracles agree)
    (label : String) (statement : Bytes → Bytes) (rest : Bytes) :
    let written := (attempts.write true label statement (treesOf h oracles)).evaluate h
    written.1.length = 2 ∧ ∃ outcome, agree written.1 written.2.2.1 outcome ∧
      Reading.at h ((rounds written.1).start label (statement written.1) (rootsOf h oracles)) (written.2.1 ++ rest) =
        some (outcome, rest) := by
  have one (second : Bool) := (accepted second).2.run h
    ((chain (littleEndian 32 0) label (statement (attempts second).1)).evaluate h) rest
  simp only [Strategy.run_noting h finds _ _ _ _ _ (length_chainState ..)] at one
  simp only [Attempts.write, evaluate_bind, evaluate_pure, Rounds.start, Reading.at_bind, Reading.at_liftM,
    Option.bind_some, true_and]
  split
  · simp only [evaluate_bind, evaluate_pure]
    exact ⟨(accepted true).1, (one true).resolve_left (by simp)⟩
  · rename_i kept
    exact ⟨(accepted false).1, (one false).resolve_left fun dropped => kept (dropped.resolve_left (by simp)).2⟩

theorem searchesFind_of {g : Hash} (finds : Finds (HashCore.Game.fn g)) : SearchesFind g := fun bits few state long => by
  have test (c : ℕ) : number ((hash (tagged 44 (state ++ littleEndian 8 c))).evaluate g) = (HashCore.Game.fn g (testIn (HashCore.Dig.ofBytes state) c)).toNat := by
    rw [testIn, bytes_ofBytes long, evaluate_hash]; rw [number_eq, HashCore.Dig.bytes, HashCore.ofLE_le]; exact Nat.mod_eq_of_lt (by simpa using BitVec.isLt _)
  have none : ∀ tries first, (search bits state tries first).evaluate g = none →
      ∀ i < tries, number ((hash (tagged 44 (state ++ littleEndian 8 (first + i)))).evaluate g) % 2 ^ bits ≠ 0 := by
    intro tries
    induction tries with
    | zero => exact fun _ _ _ lt => nomatch lt
    | succ tries ih =>
      intro first e i lt
      rw [search, evaluate_bind] at e
      split at e
      · cases e
      · next q =>
        cases i with
        | zero => exact q
        | succ i => have := ih _ e i (by omega); rwa [show first + 1 + i = first + (i + 1) by omega] at this
  refine Option.isSome_iff_ne_none.2 fun e => ?_
  rcases Nat.eq_zero_or_pos bits with rfl | some
  · exact none _ _ e 0 (by norm_num) (Nat.mod_one _)
  · exact finds bits some few (HashCore.Dig.ofBytes state) fun c lt => by have := none _ _ e c lt; rwa [Nat.zero_add, test] at this

/-- Under the rule every search finds. -/
theorem searchesFind_on : SearchesFind (endRule.on h) := searchesFind_of (finds_on h)
end rounds

section files
variable {Weights Safeguard Verdict : Type} (h : Hash) {protocol : Protocol Weights Safeguard Verdict} {committers : protocol.Committers} {prover : protocol.Prover}

/-- The seals of a slot. -/
def sealsWhereFound (protocol : Protocol Weights Safeguard Verdict) (prover : protocol.Prover) (name : ℕ → Bytes) (slot : ℕ) :=
  (protocol.seals (prover.seat slot) (name slot)).evaluate h

theorem length_sealsWhereFound (name : ℕ → Bytes) (slot : ℕ) : let seals := sealsWhereFound h protocol prover name slot
    seals.1.length = 32 ∧ seals.2.1.length = 32 ∧ seals.2.2.length = 32 := by
  simp only [sealsWhereFound, Protocol.seals, evaluate_bind, evaluate_pure, length_hash, true_and]
  split <;> simp

theorem mapM_pairsWhereFound {γ : Type} {f : ℕ → Option (ℕ × γ)} {g : ℕ → Option γ} : ∀ {l : List ℕ}, (∀ a ∈ l, f a = (g a).map (a, ·)) →
    l.mapM f = (l.mapM fun a => (g a).map (a, ·)) ∧ ∀ pairs, l.mapM f = some pairs → pairs.map (·.1) = l
  | [], _ => ⟨rfl, fun _ e => by cases e; rfl⟩
  | a :: l, e => by
    obtain ⟨same, first⟩ := mapM_pairsWhereFound (l := l) fun b m => e b (List.mem_cons_of_mem _ m)
    rw [List.mapM_cons, List.mapM_cons, e a List.mem_cons_self, ← same]
    refine ⟨rfl, fun pairs e => ?_⟩
    cases hg : g a <;> cases hl : l.mapM f <;> simp [hg, hl] at e
    subst e; simp [first _ hl]

end files

namespace Proof
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Protocols T Safeguard Verdict}
  (provers : Provers family Secrets Tape) (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles family Tape) (provider : T.Provider)

variable {provers claims other provider} {weights : T.Weights}

/-- ServesBits with the number of slots by mode. -/
def ServesBitsAt (S : BitCheckedProofSystem) (slots : S.Mode → ℕ) (provider : S.Provider) (weights : S.Weights) (hash : Hash)
    (view : ServiceView (S.interface (S.announcement provider))) : Prop :=
  let commitments := (view.commitment, S.safeguardCommitment view.published)
  (∀ mode, ∃ randomness, commitments.2 = (S.commitSafeguard mode (S.safeguard provider) randomness).evaluate hash) ∧
  ∀ index mode file packages, view.batches[index]? = some (mode, file, packages) →
    let bitCheck := S.bitCheck mode (light := false)
    let Proved request package := (request, package) ∈ packages ∧ S.relation mode weights request.prompt request.output
    (∀ request package, Proved request package →
      (bitCheck.check commitments request.prompt request.output (S.proof package)).evaluate hash = true) ∧
    ∀ part, (index, S.bitCheckAsk, part) ∈ view.parts → ∃ shared evidence, part.bind S.bitCheckIn = some (shared, evidence) ∧
      let readings := (bitCheck.read commitments shared evidence).evaluate hash
      (∀ slot < slots mode, (readings slot).isSome) ∧
      ∀ request package, Proved request package → bitCheck.shared (S.proof package) = shared ∧
        ∃ reading ∈ readings (bitCheck.slot (S.proof package)),
          S.IsRight mode weights (S.safeguard provider) request.prompt request.output reading

theorem ServesBitsAt.both {S : BitCheckedProofSystem} {slots provider weights hash view} (at' : ServesBitsAt S slots provider weights hash view) (le : ∀ mode, S.slots ≤ slots mode) :
    S.ServesBits provider weights hash view ∧ S.ReadsSlots slots provider hash view := by
  refine ⟨⟨at'.1, fun index mode file packages found => ⟨(at'.2 index mode file packages found).1, fun part asked => ?_⟩⟩, fun index mode file packages found part asked shared evidence e => ?_⟩
  · obtain ⟨shared, evidence, e, a, b⟩ := (at'.2 index mode file packages found).2 part asked
    exact ⟨shared, evidence, e, fun slot low => a slot (low.trans_le (le mode)), b⟩
  · obtain ⟨shared', evidence', e', a, -⟩ := (at'.2 index mode file packages found).2 part asked
    cases e.symm.trans e'
    exact a

omit provers claims other provider weights in
theorem underRule_of_found {I : Interface} {service : Service I} {limits} {property : Hash → ServiceView I → Prop}
    (holds : HoldsInEveryRun service limits fun hash view => SearchesFind hash → property hash view) (blind : ∀ hash view log, property hash view → property hash { view with queryLog := log }) :
    HoldsInEveryRun (service.underRule endRule) limits fun hash => property (endRule.on hash) :=
  HoldsInRunsAt.underRule (G := SearchesFind) (fun run hash finds view mem => holds run hash view mem finds) searchesFind_on blind

end Proof
end FlashProve.Compiler
