-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSchemeSound.lean: soundness of the argument with an indexer, from one game after the indexer. After KL/KeyedSound. -/
import KL.PathsScheme
import KL.PathsAfter
noncomputable section
namespace KL.Keyed.Proof.Sound
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (OracleAlgorithm Trace prob PrCoins Pr)
open CommitAndProve.Preprocessing (Argument CheatsAtMost)
open scoped ENNReal Classical
variable {C St Answer : Type}
theorem bound_map {α β : Type} (f : α → β) : ∀ (a : OracleAlgorithm 256 α) (t : ℕ), a.QueryBound t → (a.bind fun x => .pure (f x)).QueryBound t
  | .pure _, _, _ => trivial
  | .query _ _, 0, b => b.elim
  | .query _ k, t + 1, b => fun r => bound_map f (k r) t (b r)
  | .sample _ k, t, b => fun r => bound_map f (k r) t (b r)
end KL.Keyed.Proof.Sound
namespace KL.Paths.Sealing
open FlashProve FlashProve.Compiler VerifiableInference AnyFiles
variable {Mode Tag W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (X : Sealing modes)
/-- The checks of batch and client, and then what the files of some slots read. -/
def all (cs : Commitment × Commitment) (prompt output : List Token) (proof : X.Proof) (evidence : List Bytes) : Check (List (Option (ℕ × ℕ))) :=
  X.batch cs proof >>= fun found => asClient _ false prompt output proof.2.2.1.client found >>= fun _ => liftM ((evidence.take (modes.at proof.1).slots).mapM fun file => ((modes.at proof.1).slotRead found file).run)
/-- One-time files pass and nothing is extracted, or a request passes and is wrong. -/
def Wrong (part : Committed modes.Name S) (e : Commitment → QueryLog → Option W) (e' : Commitment → QueryLog → Option S) (Valid : Mode → W → List Token → List Token → Prop) (IsVerdict : Mode → W → S → List Token → List Token → ℕ → Prop)
    (h : Hash) (c : Commitment × Commitment) (log : QueryLog) : (Option Bytes × Option Bytes) ⊕ List Token × List Token × X.Proof × List Bytes → Prop
  | .inl (a, b) => (Check.at h (perhaps modes.model modes.randomString c.1 a) = some () ∧ Check.at h (perhaps part modes.randomString c.2 b) = some ()) ∧ ¬((a.isSome → (e c.1 log).isSome) ∧ (b.isSome → (e' c.2 log).isSome))
  | .inr (p, o, π, y) => π.2.2.1.safeguardCommitment = c.2 ∧ ∃ found ∈ Check.at h (X.all c p o π y), ¬∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log,
      Valid π.1.1 w p o ∧ ∀ v, some (number ((π.2.2.1.client.drop 1).take 4), v) ∈ found → IsVerdict π.1.1 w g p o v
end KL.Paths.Sealing
namespace KL.Keyed.Indexed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing (Argument Linking Relation CheatsAtMost)
open scoped ENNReal Classical
open Keyed.Proof.Sound
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {X : Sealing (paired modes place)} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
  {provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag)}
namespace Proof
theorem withTrace_bind {α β : Type} (a : OracleAlgorithm 256 α) (f : α → OracleAlgorithm 256 β) :
    (a.bind f).withTrace = a.withTrace.bind fun x => (f x.1).withTrace.bind fun y => .pure (y.1, x.2 ++ y.2) := by
  have unit {γ : Type} (c : OracleAlgorithm 256 γ) : c.bind .pure = c := by induction c <;> simp only [OracleAlgorithm.bind, *]
  induction a with
  | pure x => exact (unit _).symm
  | query q k ih => simp only [OracleAlgorithm.bind, OracleAlgorithm.withTrace, ih, CommitAndProve.Preprocessing.Proof.bind_assoc, List.cons_append]
  | sample n k ih => simp only [OracleAlgorithm.bind, OracleAlgorithm.withTrace, ih]
theorem traced {α : Type} (hash) : ∀ (a : OracleAlgorithm 256 α) x, x ∈ (a.withTrace.run hash).support → x.1 ∈ (a.run hash).support
  | .pure _, _, m => by cases (PMF.mem_support_pure_iff ..).1 m; exact (PMF.mem_support_pure_iff ..).2 rfl
  | .query q k, x, m => by
    rw [OracleAlgorithm.withTrace, OracleAlgorithm.run, CommitAndProve.run_bind] at m
    obtain ⟨y, a, b⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 b; exact traced hash (k _) y a
  | .sample n k, x, m => by
    obtain ⟨r, a, b⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (PMF.mem_support_bind_iff ..).2 ⟨r, a, traced hash _ x b⟩
theorem run_reading {α : Type} (rule hash) (step : DeterministicOracleAlgorithm α) : (reading rule step).run hash = PMF.pure (step.evaluate (rule.on hash)) := by
  rw [reading, RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, evaluate_underRule]
/-- The indexer runs first. -/
theorem cheats_of {Model Safeguards Request Held Answer : Type} {A : Argument 256 Key Model Safeguards Request} {step : DeterministicOracleAlgorithm Held} {keys : Held → A.Keys}
    (index : A.index = (reading endRule step).bind fun made => .pure (some (keys made)))
    {judge : A.Keys → A.Commitment → A.Commitment → Answer → OracleAlgorithm 256 Bool} {tells : Hash → Held → A.Commitment → A.Commitment → Answer → Bool}
    (judged : ∀ hash made cm cm' x, (judge (keys made) cm cm' x).run hash = PMF.pure (tells hash made cm cm' x))
    {E : CommitAndProve.Preprocessing.Extractor A} {Wrong : Option Model → Option Safeguards → Answer → Prop} {ε : ℕ → ℕ → ℝ≥0∞}
    (small : ∀ (a b : ℕ) (St : Type) (committer : Held → OracleAlgorithm 256 (A.Commitment × A.Commitment × Held × St)) (prover : Held × St → OracleAlgorithm 256 Answer),
      (∀ made, (committer made).QueryBound a) → (∀ c, (prover c).QueryBound b) → ∫⁻ hash, prob (stages hash ((reading endRule step).bind committer) fun c => prover c.2.2) {z | let made := z.1.1.2.2.1; made = step.evaluate (endRule.on hash) ∧
        tells hash made z.1.1.1 z.1.1.2.1 z.2 = true ∧ Wrong (E.model (keys made).1.1 z.1.1.1 z.1.2) (E.safeguards (keys made).1.2 z.1.1.2.1 z.1.2) z.2} ∂uniformRandomOracle ≤ ε a b) :
    CheatsAtMost A E judge Wrong ε := fun a b St committer prover bound bound' => by
  refine le_trans (MeasureTheory.lintegral_mono fun hash => ?_) (small a b St (fun made => (committer (keys made)).bind fun c => .pure (c.1, c.2.1, made, c.2.2)) (fun c => prover c.2)
    (fun _ => bound_map _ _ _ (bound _)) fun _ => bound' _)
  simp only [PrCoins, Argument.withKeysAndTrace, index, stages, withTrace_bind, OracleAlgorithm.withTrace, List.append_nil, OracleAlgorithm.bind, CommitAndProve.bind_eq, CommitAndProve.pure_eq, CommitAndProve.run_bind, judged,
    OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, prob, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases m : x ∈ ((reading endRule step).withTrace.run hash).support; swap; · rw [(PMF.apply_eq_zero_iff ..).2 m]; simp
  have e := traced hash _ x m; rw [run_reading, PMF.mem_support_pure_iff] at e
  simp [e]
variable {hash : Hash} {model safeguard : Sealed × Bytes} {link : Option Link}
/-- Beside commit proofs, a link and a seal that pass, the full check of the batch is that on the heads in use. -/
theorem batch_eq (has : modes.safeguard = some part)
    (once : Check.at hash (checkOnce modes.model modes.randomString 0 model.1 model.2) = some () ∧ Check.at hash (checkOnce part modes.randomString 0 safeguard.1 safeguard.2) = some ())
    (linked : ∀ l ∈ link, Check.at hash (checkOnce (modes.model.via modes.modelLink) modes.randomString 1 (model.1.1, l.1.1) l.2.1) = some () ∧
      Check.at hash (checkOnce (part.via modes.safeguardLink) modes.randomString 1 (safeguard.1.1, l.1.2) l.2.2) = some ())
    {mode sealed} (taken : Check.at hash (X.take mode sealed) = some ()) (proof : Keyed.Proof) (client) :
    let q := (onHeads part (model.1.1, link.elim model.1.2 (·.1.1)) (safeguard.1.1, link.elim safeguard.1.2 (·.1.2)) proof).evaluate hash
    Check.at hash (X.batch (model.1.1, safeguard.1.1) (mode, sealed, { whole model safeguard proof with client }, linkFiles link)) = Check.at hash ((X.key mode sealed).batch (model.1.1, safeguard.1.1) q.1 q.2) := by
  obtain ⟨⟨w, k⟩, a, a'⟩ := Keyed.Proof.resolved (later := link.map fun l => (l.1.1, l.2.1)) once.1 fun _ m => by
    obtain ⟨l, m', rfl⟩ := Option.map_eq_some_iff.1 m; exact (linked l m').1
  obtain ⟨⟨w', k'⟩, b, b'⟩ := Keyed.Proof.resolved (later := link.map fun l => (l.1.2, l.2.2)) once.2 fun _ m => by
    obtain ⟨l, m', rfl⟩ := Option.map_eq_some_iff.1 m; exact (linked l m').2
  simp only [Option.map_map, Function.comp_def, Option.elim_map] at a a' b b'
  simp only [Sealing.batch, Sealing.front, taken, Protocol.resolve, Check.at_bind, Check.at_liftM, Option.bind_some, whole, linkFiles, has, a, b, Check.at_pure, Key.batch, at_map, batchBy, Paths.front, a', b',
    onHeads, evaluate_bind, evaluate_pure]
/-- What step 7 on heads says. -/
theorem request_iff {mode sealed scoreClass} {model safeguard : Sealed} {request : Request} {proof : Keyed.Proof} :
    Check.at hash (checkRequest X part Fits mode sealed scoreClass model safeguard request proof) = some () ↔ let q := (onHeads part model safeguard proof).evaluate hash
      Fits (place mode) (scoreClass :: request.words) request.reply ∧ ∃ found, Check.at hash ((X.key mode sealed).batch (model.1, safeguard.1) q.1 q.2) = some found ∧
      Check.at hash (asClient _ false (scoreClass :: request.words) request.reply proof.client found) = some () ∧
      ∀ bits ∈ request.bits, ∃ verdicts, Check.at hash ((modes.at (place mode)).readSome proof.evidence found) = some verdicts ∧ verdicts.lookup (number ((proof.client.drop 1).take 4)) = some bits := by
  unfold checkRequest
  rcases request.bits with _ | bits <;>
    simp only [Check.at_bind, Check.at_guard, Check.at_liftM, Check.at_pure, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.mem_def, reduceCtorEq,
      Option.some.injEq, and_true, forall_eq', IsEmpty.forall_iff, implies_true]
  · exact ⟨fun ⟨_, x, y, z, _, u⟩ => ⟨x, y, z, u⟩, fun ⟨x, y, z, u⟩ => ⟨(), x, y, z, (), u⟩⟩
  · exact ⟨fun ⟨_, x, y, z, _, u⟩ => ⟨x, y, z, u⟩, fun ⟨x, y, z, u⟩ => ⟨(), x, y, z, (), u⟩⟩
variable (X part Fits) in
def lastStep (hash : Hash) (vk : (Mode × ℕ) × Tag × Bytes) (model safeguard : Sealed) : Option Request → Link ⊕ (Option Link × Keyed.Proof) → Bool
  | none, .inl link => (Check.at hash (checkLink (part := part) model safeguard link)).isSome
  | some request, .inr (none, proof) => (Check.at hash (checkRequest X part Fits (vk.1.1, vk.2.1) vk.2.2 vk.1.2 model safeguard request proof)).isSome
  | some request, .inr (some link, proof) => (Check.at hash (checkLink (part := part) model safeguard link)).isSome &&
      (Check.at hash (checkRequest X part Fits (vk.1.1, vk.2.1) vk.2.2 vk.1.2 (model.1, link.1.1) (safeguard.1, link.1.2) request proof)).isSome
  | _, _ => false
theorem run_verify (hash : Hash) (vk) (model safeguard : Sealed) : ∀ request proof,
    ((linking X part Fits provider key index).argument.verify (((), ()), vk) model safeguard request proof).run hash = PMF.pure (lastStep X part Fits (endRule.on hash) vk model safeguard request proof)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ => rfl
  | some _, .inl _ => rfl
theorem lastStep_iff {vk} {model safeguard : Sealed} {request link proof} : lastStep X part Fits hash vk model safeguard (some request) (.inr (link, proof)) = true ↔
    (∀ l ∈ link, Check.at hash (checkOnce (modes.model.via modes.modelLink) modes.randomString 1 (model.1, l.1.1) l.2.1) = some () ∧
      Check.at hash (checkOnce (part.via modes.safeguardLink) modes.randomString 1 (safeguard.1, l.1.2) l.2.2) = some ()) ∧
    Check.at hash (checkRequest X part Fits (vk.1.1, vk.2.1) vk.2.2 vk.1.2 (model.1, link.elim model.2 (·.1.1)) (safeguard.1, link.elim safeguard.2 (·.1.2)) request proof) = some () := by
  cases link
  · exact isSome_unit.trans ⟨fun k => ⟨nofun, k⟩, And.right⟩
  · simp only [lastStep, Bool.and_eq_true, isSome_unit, checkLink, Check.at_bind, Option.bind_eq_some_iff, Option.mem_def, Option.some.injEq, forall_eq', Option.elim_some]
    exact and_congr_left' ⟨fun ⟨_, k⟩ => k, fun k => ⟨(), k⟩⟩
variable (X part Fits provider key index) in
def keys (rule) (made : Key → Paths.Indexed Tag) : (argumentBy X part Fits provider key index rule).Keys := (((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed))
end Proof
end KL.Keyed.Indexed
