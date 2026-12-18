-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
VerifiableInference/ManyProofs.lean

From soundness for one proof to soundness for several proofs under one commitment
(VerifiableInference/SoundnessBindingAndZeroKnowledgeVariants.lean), and back, for every argument system.
`SoundForWith.manyProofs`: if the verifier makes at most `verifierQueries` queries on every input,
soundness for a claim with the bound ε gives soundness for a list of proofs with the same extractor
and the bound ε (queries + proofCount · verifierQueries). `Sound.manyProofs`: the same for `Sound`.
`SoundForManyProofsWith.oneProof`, `SoundManyProofs.sound`: back, at `proofCount` = 1.
Limits. The list is sent at once: the prover sees no decision of the verifier before it sends the
list. Entries after the first `proofCount` are not checked. One commitment in each run. `proofCount`
times the verifier's bound is added to the adversary's queries.
The statements are FlashProve 0.16.0's (lean/VerifiableInference/ManyProofs.lean); the proof is that
file's with ZKCP/ManyOfOneLists.lean's step, written here directly on RandomizedOracleAlgorithm, so no
ZKCP file is imported. The file is about no particular argument system.
-/
import VerifiableInference.SoundnessBindingAndZeroKnowledgeVariants

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory

namespace VerifiableInference

namespace ManyProofsKit

variable {α β γ : Type}

theorem bind_done (r : α) (f : α → RandomizedOracleAlgorithm β) : (RandomizedOracleAlgorithm.done r).bind f = f r := rfl

theorem bind_assoc (a : RandomizedOracleAlgorithm α) (f : α → RandomizedOracleAlgorithm β) (g : β → RandomizedOracleAlgorithm γ) :
    (a.bind f).bind g = a.bind fun x => (f x).bind g := by
  induction a with
  | done r => rfl
  | query i nx ih =>
    show RandomizedOracleAlgorithm.query i (fun d => ((nx d).bind f).bind g) = RandomizedOracleAlgorithm.query i fun d => (nx d).bind fun x => (f x).bind g
    exact congrArg _ (funext ih)
  | sample b nx ih =>
    show RandomizedOracleAlgorithm.sample b (fun d => ((nx d).bind f).bind g) = RandomizedOracleAlgorithm.sample b fun d => (nx d).bind fun x => (f x).bind g
    exact congrArg _ (funext ih)

theorem run_bind (h : Hash) (a : RandomizedOracleAlgorithm α) (f : α → RandomizedOracleAlgorithm β) :
    (a.bind f).run h = (a.run h).bind fun x => (f x).run h := by
  induction a with
  | done r =>
    show (f r).run h = (PMF.pure r).bind _
    rw [PMF.pure_bind]
  | query i nx ih => exact ih (h i)
  | sample b nx ih =>
    show (PMF.uniformOfFintype (Fin (b + 1))).bind (fun d => ((nx d).bind f).run h) =
      ((PMF.uniformOfFintype (Fin (b + 1))).bind fun d => (nx d).run h).bind _
    rw [PMF.bind_bind]
    exact congrArg _ (funext ih)

theorem run_done (h : Hash) (r : α) : (RandomizedOracleAlgorithm.done r).run h = PMF.pure r := rfl

theorem run_step (h : Hash) (d : DeterministicOracleAlgorithm α) : d.asExperimentStep.run h = PMF.pure (d.evaluate h) := by
  induction d with
  | done r => rfl
  | query i nx ih => exact ih (h i)

theorem qb_mono {a : RandomizedOracleAlgorithm α} {m n : ℕ} (hmn : m ≤ n) (q : a.QueryBound m) : a.QueryBound n := by
  induction a generalizing m n with
  | done r => trivial
  | query i nx ih =>
    cases m with
    | zero => exact absurd q id
    | succ m =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact fun d => ih d (by omega) (q d)
  | sample b nx ih => exact fun d => ih d hmn (q d)

theorem qb_bind {a : RandomizedOracleAlgorithm α} {f : α → RandomizedOracleAlgorithm β} {m n : ℕ} (q : a.QueryBound m)
    (hf : ∀ r, (f r).QueryBound n) : (a.bind f).QueryBound (m + n) := by
  induction a generalizing m with
  | done r => exact qb_mono (by omega) (hf r)
  | query i nx ih =>
    cases m with
    | zero => exact absurd q id
    | succ m =>
      have e : m + 1 + n = (m + n) + 1 := by omega
      rw [e]
      exact fun d => ih d (q d)
  | sample b nx ih => exact fun d => ih d (q d)

theorem qb_log {a : RandomizedOracleAlgorithm α} {m : ℕ} (q : a.QueryBound m) : a.withQueryLog.QueryBound m := by
  induction a generalizing m with
  | done r => trivial
  | query i nx ih =>
    cases m with
    | zero => exact absurd q id
    | succ m => exact fun d => qb_mono (by omega) (qb_bind (n := 0) (ih d (q d)) fun _ => trivial)
  | sample b nx ih => exact fun d => ih d (q d)

theorem log_map (a : RandomizedOracleAlgorithm α) (f : α → β) :
    (a.bind fun x => .done (f x)).withQueryLog = a.withQueryLog.bind fun o => .done (f o.1, o.2) := by
  induction a with
  | done r => rfl
  | query i nx ih =>
    show RandomizedOracleAlgorithm.query i (fun d => ((nx d).bind fun x => .done (f x)).withQueryLog.bind fun rest => .done (rest.1, (i, d) :: rest.2)) =
      RandomizedOracleAlgorithm.query i fun d => ((nx d).withQueryLog.bind fun rest => .done (rest.1, (i, d) :: rest.2)).bind fun o => .done (f o.1, o.2)
    refine congrArg _ (funext fun d => ?_)
    rw [ih d, bind_assoc, bind_assoc]
    rfl
  | sample b nx ih =>
    show RandomizedOracleAlgorithm.sample b (fun d => ((nx d).bind fun x => .done (f x)).withQueryLog) =
      RandomizedOracleAlgorithm.sample b fun d => (nx d).withQueryLog.bind fun o => .done (f o.1, o.2)
    exact congrArg _ (funext ih)

theorem log_log (a : RandomizedOracleAlgorithm α) :
    a.withQueryLog.withQueryLog = a.withQueryLog.bind fun o => .done (o, o.2) := by
  induction a with
  | done r => rfl
  | query i nx ih =>
    show RandomizedOracleAlgorithm.query i (fun d => ((nx d).withQueryLog.bind fun rest => .done (rest.1, (i, d) :: rest.2)).withQueryLog.bind
        fun rest => .done (rest.1, (i, d) :: rest.2)) =
      RandomizedOracleAlgorithm.query i fun d => ((nx d).withQueryLog.bind fun rest => .done (rest.1, (i, d) :: rest.2)).bind fun o => .done (o, o.2)
    refine congrArg _ (funext fun d => ?_)
    rw [log_map (nx d).withQueryLog (fun rest => (rest.1, (i, d) :: rest.2)), ih d, bind_assoc, bind_assoc, bind_assoc]
    rfl
  | sample b nx ih =>
    show RandomizedOracleAlgorithm.sample b (fun d => (nx d).withQueryLog.withQueryLog) =
      RandomizedOracleAlgorithm.sample b fun d => (nx d).withQueryLog.bind fun o => .done (o, o.2)
    exact congrArg _ (funext ih)

theorem ep_bind_le {p : PMF α} {f : α → PMF β} {g : α → PMF γ} {E : Set β} {E' : Set γ} (h : ∀ x, eventProbability (f x) E ≤ eventProbability (g x) E') :
    eventProbability (p.bind f) E ≤ eventProbability (p.bind g) E' := by
  unfold eventProbability at h ⊢
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (h x) _

theorem ep_pure_le {a : α} {b : β} {E : Set α} {E' : Set β} (h : a ∈ E → b ∈ E') : eventProbability (PMF.pure a) E ≤ eventProbability (PMF.pure b) E' := by
  unfold eventProbability
  rw [PMF.toOuterMeasure_pure_apply, PMF.toOuterMeasure_pure_apply]
  by_cases ha : a ∈ E
  · rw [if_pos ha, if_pos (h ha)]
  · rw [if_neg ha]
    exact zero_le

theorem ep_pure_zero {a : α} {E : Set α} (h : a ∉ E) : eventProbability (PMF.pure a) E = 0 := by
  unfold eventProbability
  rw [PMF.toOuterMeasure_pure_apply, if_neg h]

theorem ep_bind_zero {p : PMF α} {f : α → PMF β} {E : Set β} (h : ∀ x, eventProbability (f x) E = 0) :
    eventProbability (p.bind f) E = 0 := by
  unfold eventProbability at h ⊢
  rw [PMF.toOuterMeasure_bind_apply]
  simp [h]

/-- Runs the test on every element of a list and returns the bits paired with the elements. -/
def runList {K E : Type} (T : K → E → RandomizedOracleAlgorithm Bool) (k : K) : List E → RandomizedOracleAlgorithm (List (Bool × E))
  | [] => .done []
  | e :: rest => (T k e).bind fun b => (runList T k rest).bind fun bs => .done ((b, e) :: bs)

theorem qb_runList {K E : Type} (T : K → E → RandomizedOracleAlgorithm Bool) {tV : ℕ} (hq : ∀ k a, (T k a).QueryBound tV) (k : K) :
    ∀ l : List E, (runList T k l).QueryBound (l.length * tV)
  | [] => trivial
  | e :: rest => by
    have h := qb_bind (hq k e) (f := fun b => (runList T k rest).bind fun bs => .done ((b, e) :: bs)) (n := rest.length * tV + 0)
      fun b => qb_bind (qb_runList T hq k rest) fun _ => trivial
    refine qb_mono ?_ h
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem run_runList {K E : Type} (T : K → E → RandomizedOracleAlgorithm Bool) (h : Hash) (val : K → E → Bool)
    (hval : ∀ k a, (T k a).run h = PMF.pure (val k a)) (k : K) :
    ∀ l : List E, (runList T k l).run h = PMF.pure (l.map fun e => (val k e, e))
  | [] => rfl
  | e :: rest => by
    show ((T k e).bind fun b => (runList T k rest).bind fun bs => .done ((b, e) :: bs)).run h = _
    rw [run_bind, hval, PMF.pure_bind, run_bind, run_runList T h val hval k rest, PMF.pure_bind]
    rfl

open Classical in
/-- The first element whose bit is true and for which g is false; a0 if there is none. A classical
case distinction: the game's adversaries are arbitrary trees, bounded only in their queries. -/
noncomputable def pick {E : Type} (g : E → Prop) (a0 : E) (rs : List (Bool × E)) : E :=
  ((rs.find? fun e => e.1 && decide (¬ g e.2)).map Prod.snd).getD a0

theorem pick_spec {E : Type} (p : E → Bool) (g : E → Prop) (a0 : E) (l : List E) {a : E}
    (ha : a ∈ l) (hp : p a = true) (hg : ¬ g a) :
    p (pick g a0 (l.map fun e => (p e, e))) = true ∧ ¬ g (pick g a0 (l.map fun e => (p e, e))) := by
  classical
  unfold pick
  generalize hf : List.find? _ (l.map fun e => (p e, e)) = o
  cases o with
  | none =>
    have h0 := List.find?_eq_none.1 hf (p a, a) (List.mem_map.2 ⟨a, ha, rfl⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h0
    exact absurd hg (h0 hp)
  | some r =>
    have h1 := List.find?_some hf
    obtain ⟨e', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1

end ManyProofsKit

open ManyProofsKit

/-- Under a hash function, `verifyEach` returns with probability 1 the entries' prompts and output
tokens, each with the verifier's decision under that hash function. -/
theorem run_verifyEach (system : ArgumentSystem) (hash : Hash) (commitment : Commitment) :
    ∀ sent : List (List Token × List Token × system.Proof),
      (system.verifyEach commitment sent).run hash = PMF.pure (sent.map fun entry =>
        (entry.1, entry.2.1, (system.verify commitment entry.1 entry.2.1 entry.2.2).evaluate hash))
  | [] => rfl
  | (prompt, output, proof) :: rest => by
    show ((system.verify commitment prompt output proof).asExperimentStep.bind fun accepted =>
      (system.verifyEach commitment rest).bind fun others =>
        RandomizedOracleAlgorithm.done ((prompt, output, accepted) :: others)).run hash = _
    rw [run_bind, run_step, PMF.pure_bind, run_bind, run_verifyEach system hash commitment rest, PMF.pure_bind]
    rfl

/-- From one proof to many, for every argument system, extractor and claim. If soundness for the
claim holds with the bound ε, and the verifier makes at most `verifierQueries` queries to the hash
function on every input, then soundness for a list of proofs holds with the same extractor and the
bound ε (queries + proofCount · verifierQueries); ε has no factor in front.
A prover for one proof runs the prover for many, runs the verifier on the first `proofCount` entries,
and returns the first accepted entry for which the claim fails at the extractor's result; the
committer hands it the extractor's result in its state. -/
theorem SoundForWith.manyProofs (system : ArgumentSystem)
    (extractor : Commitment → QueryLog → Option system.Weights)
    (claim : system.Weights → List Token → List Token → Prop) (ε : ℕ → ℝ≥0∞)
    (sound : SoundForWith system extractor claim ε) (verifierQueries : ℕ)
    (verifierBound : ∀ commitment prompt output proof,
      (system.verify commitment prompt output proof).asExperimentStep.QueryBound verifierQueries) :
    SoundForManyProofsWith system extractor claim fun queries proofCount =>
      ε (queries + proofCount * verifierQueries) := by
  intro tC tP N State committer hC prover hP
  show Prob _ _ ≤ ε (tC + tP + N * verifierQueries)
  by_cases hProof : Nonempty system.Proof
  · obtain ⟨proof₀⟩ := hProof
    let T : Commitment → (List Token × List Token × system.Proof) → RandomizedOracleAlgorithm Bool :=
      fun k e => (system.verify k e.1 e.2.1 e.2.2).asExperimentStep
    let Good : Option system.Weights → (List Token × List Token × system.Proof) → Prop :=
      fun x e => ∃ weights, x = some weights ∧ claim weights e.1 e.2.1
    let hh : (Commitment × State) × QueryLog → Commitment × (State × Commitment × Option system.Weights) :=
      fun o => (o.1.1, (o.1.2, o.1.1, extractor o.1.1 o.2))
    let Ct' : RandomizedOracleAlgorithm (Commitment × (State × Commitment × Option system.Weights)) :=
      committer.withQueryLog.bind fun o => .done (hh o)
    let Pv' : State × Commitment × Option system.Weights → RandomizedOracleAlgorithm (List Token × List Token × system.Proof) :=
      fun s => (prover s.1).bind fun l => (runList T s.2.1 (l.take N)).bind fun rs => .done (pick (Good s.2.2) ([], [], proof₀) rs)
    have hC' : Ct'.QueryBound tC := qb_mono (by omega) (qb_bind (n := 0) (qb_log hC) fun _ => trivial)
    have hP' : ∀ s, (Pv' s).QueryBound (tP + N * verifierQueries) := fun s =>
      qb_bind (hP s.1) fun l => qb_mono (by
        have := Nat.mul_le_mul_right verifierQueries (List.length_take_le N l)
        omega) (qb_bind (n := 0) (qb_runList T (fun k a => verifierBound k a.1 a.2.1 a.2.2) s.2.1 (l.take N)) fun _ => trivial)
    have key := sound tC (tP + N * verifierQueries) _ Ct' hC' Pv' hP'
    refine le_trans ?_ (key.trans_eq (congrArg ε (Nat.add_assoc tC tP (N * verifierQueries)).symm))
    have eC : Ct'.withQueryLog = committer.withQueryLog.bind fun o => .done (hh o, o.2) := by
      show (committer.withQueryLog.bind fun o => .done (hh o)).withQueryLog = _
      rw [log_map, log_log, bind_assoc]
      rfl
    unfold Prob
    refine lintegral_mono fun hash => ?_
    show eventProbability ((committer.withQueryLog.bind fun c => (prover c.1.2).bind fun sent =>
          (system.verifyEach c.1.1 (sent.take N)).bind fun checked =>
            RandomizedOracleAlgorithm.done (extractor c.1.1 c.2, checked)).run hash) _ ≤
      eventProbability ((Ct'.withQueryLog.bind fun c => (Pv' c.1.2).bind fun y =>
          (system.verify c.1.1 y.1 y.2.1 y.2.2).asExperimentStep.bind fun accepted =>
            RandomizedOracleAlgorithm.done (extractor c.1.1 c.2, y.1, y.2.1, accepted)).run hash) _
    rw [eC, bind_assoc, run_bind, run_bind]
    refine ep_bind_le fun c => ?_
    show eventProbability (((prover c.1.2).bind fun sent => _).run hash) _ ≤
      eventProbability ((((prover c.1.2).bind fun l => (runList T c.1.1 (l.take N)).bind fun rs =>
          RandomizedOracleAlgorithm.done (pick (Good (extractor c.1.1 c.2)) ([], [], proof₀) rs)).bind fun y =>
        (system.verify c.1.1 y.1 y.2.1 y.2.2).asExperimentStep.bind fun accepted =>
          RandomizedOracleAlgorithm.done (extractor c.1.1 c.2, y.1, y.2.1, accepted)).run hash) _
    rw [bind_assoc, run_bind, run_bind]
    refine ep_bind_le fun l => ?_
    rw [run_bind, run_verifyEach, PMF.pure_bind, run_done, bind_assoc, run_bind,
      run_runList T hash (fun k e => (system.verify k e.1 e.2.1 e.2.2).evaluate hash) (fun k a => run_step hash _), PMF.pure_bind]
    show eventProbability _ _ ≤ eventProbability (((system.verify c.1.1 _ _ _).asExperimentStep.bind fun accepted =>
      RandomizedOracleAlgorithm.done (extractor c.1.1 c.2, _, _, accepted)).run hash) _
    rw [run_bind, run_step, PMF.pure_bind, run_done]
    refine ep_pure_le ?_
    rintro ⟨prompt, output, hMem, hBad⟩
    obtain ⟨entry, hEntry, hEq⟩ := List.mem_map.1 hMem
    obtain ⟨rfl, hEq'⟩ := Prod.mk.inj hEq
    obtain ⟨rfl, hAcc⟩ := Prod.mk.inj hEq'
    exact pick_spec (fun e => (system.verify c.1.1 e.1 e.2.1 e.2.2).evaluate hash) (Good (extractor c.1.1 c.2)) ([], [], proof₀)
      (l.take N) hEntry hAcc hBad
  · -- No proof exists: every list is empty, and the event has probability 0.
    refine le_trans (le_of_eq ?_) (zero_le)
    unfold Prob
    have h0 : ∀ hash : Hash, eventProbability (((do
            let ((commitment, state), queryLog) ← committer.withQueryLog
            let sent ← prover state
            let checked ← system.verifyEach commitment (sent.take N)
            pure (extractor commitment queryLog, checked)) : RandomizedOracleAlgorithm _).run hash)
          {(extracted, checked) | ∃ prompt output, (prompt, output, true) ∈ checked ∧
            ¬ ∃ weights, extracted = some weights ∧ claim weights prompt output} = 0 := by
      intro hash
      show eventProbability ((committer.withQueryLog.bind fun c => (prover c.1.2).bind fun sent =>
          (system.verifyEach c.1.1 (sent.take N)).bind fun checked =>
            RandomizedOracleAlgorithm.done (extractor c.1.1 c.2, checked)).run hash) _ = 0
      rw [run_bind]
      refine ep_bind_zero fun c => ?_
      rw [run_bind]
      refine ep_bind_zero fun sent => ?_
      rw [run_bind, run_verifyEach, PMF.pure_bind, run_done]
      refine ep_pure_zero ?_
      rintro ⟨prompt, output, hMem, -⟩
      obtain ⟨entry, -, -⟩ := List.mem_map.1 hMem
      exact hProof ⟨entry.2.2⟩
    simp only [h0]
    simp

/-- Soundness for a list of proofs gives soundness for one proof, with the same extractor and the
bound at `proofCount` = 1: a prover for one proof is a prover that sends a list of one entry. -/
theorem SoundForManyProofsWith.oneProof (system : ArgumentSystem)
    (extractor : Commitment → QueryLog → Option system.Weights)
    (claim : system.Weights → List Token → List Token → Prop) (ε : ℕ → ℕ → ℝ≥0∞)
    (sound : SoundForManyProofsWith system extractor claim ε) :
    SoundForWith system extractor claim fun queries => ε queries 1 := by
  intro tC tP State committer hC prover hP
  refine le_trans ?_ (sound tC tP 1 State committer hC
    (fun state => (prover state).bind fun entry => .done [entry])
    fun state => qb_mono (by omega) (qb_bind (n := 0) (hP state) fun _ => trivial))
  unfold Prob
  refine lintegral_mono fun hash => ?_
  show eventProbability ((committer.withQueryLog.bind fun c => (prover c.1.2).bind fun y =>
        (system.verify c.1.1 y.1 y.2.1 y.2.2).asExperimentStep.bind fun accepted =>
          RandomizedOracleAlgorithm.done (extractor c.1.1 c.2, y.1, y.2.1, accepted)).run hash) _ ≤
    eventProbability ((committer.withQueryLog.bind fun c =>
        ((prover c.1.2).bind fun entry => RandomizedOracleAlgorithm.done [entry]).bind fun sent =>
        (system.verifyEach c.1.1 (sent.take 1)).bind fun checked =>
          RandomizedOracleAlgorithm.done (extractor c.1.1 c.2, checked)).run hash) _
  rw [run_bind, run_bind]
  refine ep_bind_le fun c => ?_
  rw [bind_assoc, run_bind, run_bind]
  refine ep_bind_le fun y => ?_
  rw [run_bind, run_step, PMF.pure_bind, run_done]
  show eventProbability _ _ ≤ eventProbability (((system.verifyEach c.1.1 ([y].take 1)).bind fun checked =>
    RandomizedOracleAlgorithm.done (extractor c.1.1 c.2, checked)).run hash) _
  rw [run_bind, run_verifyEach, PMF.pure_bind, run_done]
  refine ep_pure_le ?_
  rintro ⟨h1, h2⟩
  refine ⟨y.1, y.2.1, ?_, h2⟩
  show (y.1, y.2.1, true) ∈ [(y.1, y.2.1, (system.verify c.1.1 y.1 y.2.1 y.2.2).evaluate hash)]
  rw [h1]
  exact List.mem_singleton.2 rfl

/-- `Sound`, and a bound `verifierQueries` on the verifier's queries, give `SoundManyProofs` with
the bound ε (queries + proofCount · verifierQueries). -/
theorem Sound.manyProofs (system : ArgumentSystem) (ε : ℕ → ℝ≥0∞) (sound : Sound system ε)
    (verifierQueries : ℕ)
    (verifierBound : ∀ commitment prompt output proof,
      (system.verify commitment prompt output proof).asExperimentStep.QueryBound verifierQueries) :
    SoundManyProofs system fun queries proofCount =>
      ε (queries + proofCount * verifierQueries) := by
  obtain ⟨extractor, soundWith⟩ := sound
  exact ⟨extractor, SoundForWith.manyProofs system extractor system.IsModelOutput ε soundWith
    verifierQueries verifierBound⟩

/-- `SoundManyProofs` gives `Sound`, with the bound at `proofCount` = 1. -/
theorem SoundManyProofs.sound (system : ArgumentSystem) (ε : ℕ → ℕ → ℝ≥0∞)
    (sound : SoundManyProofs system ε) : Sound system fun queries => ε queries 1 := by
  obtain ⟨extractor, soundWith⟩ := sound
  exact ⟨extractor, SoundForManyProofsWith.oneProof system extractor system.IsModelOutput ε soundWith⟩

end VerifiableInference
