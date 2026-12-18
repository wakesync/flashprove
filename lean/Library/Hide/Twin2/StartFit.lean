-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartFit.lean: the start's file at the maker with fresh salts, from its draws; and the chance that it misfits the table or isn't dark.
-/
import Hide.Twin2.StartMisfit
import Hide.Twin2.CountsAt

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- The draws of the start: labels, randomness, salts. -/
def startDraws (S : Finset At) (keys : List HeldKey) : PMF ((At → Digest) × T.Randomness × Salts2) :=
  (labLaw S).bind fun ω => (lawOf honest.sample).bind fun r => (saltsLaw keys).map fun σ => (ω, r, σ)

variable (S : Finset At) (S' : T.Mode → Finset Bd) (v : BitString → Option Digest) (ok : (At → Digest) → List (Held (protocol honest.first).Name) → Prop)
  (secrets : Secrets) (string : List Bytes) (side : Side protocol Report) (keys : List HeldKey)

/-- What is held at the draws. -/
def heldOfDraws (u : (At → Digest) × T.Randomness × Salts2) : Holds' honest := saltBoth honest keys u.2.2 (heldOf honest secrets string u.1 u.2.1)

/-- The file at the draws and the hashes of the public files. -/
def fileOfDraws (u : (At → Digest) × T.Randomness × Salts2) (hashes : Bytes × Bytes) := startFiledV honest string u.1 (heldOfDraws honest secrets string keys u) hashes

/-- **The start's file from its draws.** -/
theorem fileO_start (t : Table) : fileO t (makerS honest S S' v ok secrets string side keys).start =
    (both (startDraws honest S keys) (runL ((preOf (protocol honest.first)).withValues v) t)).map fun z =>
      let file := fileOfDraws honest secrets string keys z.1 z.2.1
      if ok z.1.1 (heldOfDraws honest secrets string keys z.1).1 then
        some ((⟨(file.result.1, file.result.2.1, z.1, file.result.2.2), file.now, file.shut, file.again⟩ :
          Filed (Commitment × List ProofFiles × (makerS honest S S' v ok secrets string side keys).Kept)), z.2.2) else none := by
  simp only [fileO, makerS, obind, both, startDraws, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  refine congrArg _ (funext fun ω => congrArg _ (funext fun r => congrArg _ (funext fun σ => ?_)))
  simp only [Function.comp_def, mapFile, fileV, PMF.pure_map, PMF.pure_bind, heldOfDraws, fileOfDraws]
  split_ifs with h
  · simp only [Option.map_some, Option.elim_some]
    rw [show ∀ (p : DeterministicOracleAlgorithm (Bytes × Bytes)) f g, DeterministicOracleAlgorithm.bind (p >>= f) g = p >>= fun a => (f a).bind g from fun p f g => DOA.bind_assoc f g p]
    erw [runL_map]
    rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun z => (if_pos h).symm)
  · simp only [Option.map_none, Option.elim_none]
    rw [PMF.map_comp, ← PMF.map_const (runL ((preOf (protocol honest.first)).withValues v) t)]
    exact congrArg (PMF.map · _) (funext fun z => (if_neg h).symm)

/-- **The start misfits** with at most a bound that holds at all hashes that a hash function gives and at every table of at most m inputs. -/
theorem start_misfit_of (t : Table) {m : ℕ} {B : ℝ≥0∞} (sparse : ∀ z, runL ((preOf (protocol honest.first)).withValues v) t z ≠ 0 → Sparse m z.2.1)
    (each : ∀ (h : Hash) (mid : Table), Sparse m mid → eventProbability (startDraws honest S keys)
      {u | let file := fileOfDraws honest secrets string keys u ((preOf (protocol honest.first)).evaluate h)
        ok u.1 (heldOfDraws honest secrets string keys u).1 ∧ ¬ (Fits (file.now ++ file.shut) mid ∧ ∀ e ∈ file.now ++ file.shut, Quiet4 e.1)} ≤ B) :
    eventProbability (fileO t (makerS honest S S' v ok secrets string side keys).start)
      {o | ∃ r, o = some r ∧ ¬ (Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf [])) ∧ r.1.Dark (HasUse [6, 23, 24, 26]))} ≤ B := by
  rw [fileO_start, event_map]
  refine (event_support _ (F := {z | (Sparse m z.2.2.1 ∧ ∃ h, z.2.1 = (preOf (protocol honest.first)).evaluate h) ∧
    let file := fileOfDraws honest secrets string keys z.1 z.2.1
    ok z.1.1 (heldOfDraws honest secrets string keys z.1).1 ∧ ¬ (Fits (file.now ++ file.shut) z.2.2.1 ∧ ∀ e ∈ file.now ++ file.shut, Quiet4 e.1)}) fun z nz h => ?_).trans
    (both_le fun y => ?_)
  · obtain ⟨r, e, bad⟩ := h
    have run := (both_pos nz).2
    refine ⟨⟨sparse _ run, _, (runL_evaluate _ t z.2 run (asHash z.2.2.1) fun x d q => by simp only [asHash, q, Option.getD_some]).trans (evaluate_withValues v _ _)⟩, ?_⟩
    by_cases o : ok z.1.1 (heldOfDraws honest secrets string keys z.1).1
    · simp only [if_pos o] at e
      obtain rfl := Option.some.inj e
      refine ⟨o, fun good => bad ⟨?_, fun e me => good.2 e (List.mem_append_right _ me)⟩⟩
      rw [layer_nil]
      exact good.1
    · simp only [if_neg o] at e
      cases e
  · by_cases c : Sparse m y.2.1 ∧ ∃ h, y.1 = (preOf (protocol honest.first)).evaluate h
    · obtain ⟨sp, h, q⟩ := c
      refine (event_support _ fun u _ hu => ?_).trans (each h y.2.1 sp)
      have := hu.2
      simp only [q] at this
      exact this
    · exact (event_support _ (F := ∅) fun u _ hu => (c hu.1).elim).trans (by simp [eventProbability])

theorem skip_bound {α : Type} (v : BitString → Option Digest) : ∀ {p : DeterministicOracleAlgorithm α} {n : ℕ}, p.asExperimentStep.QueryBound n →
    (p.withValues v).asExperimentStep.QueryBound n
  | .done _, _, _ => trivial
  | .query _ _, 0, h => h.elim
  | .query x next, n + 1, h => by
    simp only [DeterministicOracleAlgorithm.withValues]
    cases v x with
    | some d => exact bound_succ (skip_bound v (h d))
    | none => exact fun d => skip_bound v (h d)

/-- After the start's questions at public inputs the table holds at most so many more inputs as the release may ask, less the pieces of the string. -/
theorem pre_sparse {n k : ℕ} {t : Table} (sparse : Sparse n t) (bound : (preOf (protocol honest.first)).asExperimentStep.QueryBound k) :
    ∀ z, runL ((preOf (protocol honest.first)).withValues v) t z ≠ 0 → Sparse (n + k) z.2.1 := by
  intro z nz
  obtain ⟨l, len, all⟩ := sparse
  have few := runL_length _ k t z (skip_bound v bound) nz
  refine ⟨l ++ z.2.2, by rw [List.length_append]; omega, fun x ne => ?_⟩
  rcases (runL_ne _ t z nz x).1 ne with h | h
  exacts [List.mem_append_left _ (all x h), List.mem_append_right _ h]

end FlashProve.Compiler.Twin2
