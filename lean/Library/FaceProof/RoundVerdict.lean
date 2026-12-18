-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundVerdict.lean: lemmas on reading the slots and files of a bit check, for a protocol that is round-by-round sound for verdicts.
-/
import FaceProof.CompilerQueries
import FaceProof.RoundSound

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors}

/-- The bit check's reading of one file. -/
def Protocol.slotRead (protocol : Protocol Weights Safeguard Verdict) (batch : Bytes × protocol.Outcome) (file : Bytes) :
    Check (ℕ × Verdict) :=
  Reading.whole file do
    let slot ← read 4
    let otherSeals ← read 64
    let salt ← read 32
    let masks ← read protocol.verdictMaskLength
    let verdictSeal ← hash (tagged 24 (salt ++ masks))
    checkPaths protocol.slots batch.1 [(number slot, ← hash (tagged 22 (otherSeals ++ verdictSeal)))]
    match protocol.verdict batch.2 (number slot) masks with
    | some verdict => pure (number slot, verdict)
    | none => failure

theorem bitCheck_split (cc files evidence kept) : protocol.bitCheck cc files evidence kept = protocol.checkBatch cc files kept >>= fun batch =>
    evidence.mapM (protocol.slotRead batch) >>= fun verdicts =>
      guard ((verdicts.map (·.1)).Perm (List.range protocol.slots)) >>= fun _ => pure verdicts := rfl

theorem slot_read {h : Hash} {root : Bytes} {outcome : protocol.Outcome} {file : Bytes} {slot : ℕ} {v : Verdict} {qs : List Bytes}
    (run : Check.Does h (protocol.slotRead (root, outcome) file) (slot, v) qs) :
    slot = number (file.take 4) ∧ ∀ X H, Good X H → Logged h H qs → Silent qs ∧ ∀ {Fits} n e,
      SealedAt protocol.prompts Fits protocol.slots n H (Dig.ofBytes root) slot e → protocol.verdict outcome slot e.verdictMasks = some v := by
  unfold Protocol.slotRead at run
  rw [Reading.does_whole] at run
  rw [Reading.read_bind] at run
  obtain ⟨place, _, lslot, rfl, run⟩ := run
  rw [List.take_left' lslot]
  rw [Reading.read_bind] at run
  obtain ⟨others, _, lo, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨salt, _, ls, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨masks, _, -, -, run⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨_, _, q3, _, paths, run, rfl⟩ := run
  split at run
  swap
  · exact (Reading.does_failure.1 run).elim
  next told =>
  rw [Reading.does_pure] at run
  obtain ⟨e, -, rfl⟩ := run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  refine ⟨rfl, fun X H good logged => ?_⟩
  simp only [asks_hash, evaluate_hash, logged_append, logged_cons, logged_nil, and_true, List.append_nil] at logged paths ⊢
  obtain ⟨l24, l22, l3⟩ := logged
  obtain ⟨quiet, path⟩ := checkPaths_down good paths l3 (by simp) (by simp [Dig.length_bytes])
  obtain ⟨-, path⟩ := path _ List.mem_cons_self
  rw [ofBytes_hash] at path
  refine ⟨by simp [quiet, use_tagged], ?_⟩
  rintro _ n e ⟨-, -, -, d, y, -, -, -, down', leaf, -, -, same⟩
  obtain rfl := Option.some.inj (path.symm.trans down')
  obtain rfl := Option.some.inj ((good.pre l22).symm.trans leaf)
  rwa [same, ← List.append_nil (Dig.bytes _), tagged_digAt 22 _ _ _ lo (Dig.length_bytes _), ofBytes_hash,
    behind_eq good (by omega) l24 ls]

open Counted in
theorem few_slotRead (batch file) : Few (protocol.slotRead batch file) (2 + Nat.clog 2 protocol.slots) Any := by
  refine few_whole ?_
  iterate 4 refine step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
  iterate 2 refine step (liftR (few_hash _)) (fun _ _ => ?_) (by omega)
  refine step (few_paths _ _ _) (fun _ _ => ?_) (by simp)
  split
  · exact done trivial
  · exact failR

/-- The file that gives the reading at a slot. -/
def fileFor (evidence : List Bytes) (slot : ℕ) : Bytes := (evidence.find? fun file => number (file.take 4) = slot).getD []

theorem read_fileFor {h : Hash} {batch : Bytes × protocol.Outcome} : ∀ {evidence : List Bytes} {verdicts},
    Check.at h (evidence.mapM (protocol.slotRead batch)) = some verdicts → (∀ e ∈ verdicts, e.1 < 2 ^ 32) ∧
      ∀ slot v, verdicts.lookup slot = some v → Check.at h (protocol.slotRead batch (fileFor evidence slot)) = some (slot, v)
  | [], _, e => by cases e; simp
  | file :: rest, _, e => by
    simp only [List.mapM_cons, Check.at_bind, Check.at_pure, Option.bind_eq_some_iff] at e
    obtain ⟨⟨s, u⟩, e1, more, e2, e⟩ := e
    cases e
    obtain ⟨small, ih⟩ := read_fileFor e2
    obtain rfl := (slot_read (Check.does_of_at e1)).1
    refine ⟨List.forall_mem_cons.2 ⟨(ofLE_lt _).trans_le ((Nat.pow_le_pow_right (by omega) (List.length_take_le 4 file)).trans
      (by norm_num)), small⟩, fun slot v q => ?_⟩
    rw [fileFor, List.find?_cons]
    by_cases z : number (file.take 4) = slot
    · subst z
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at q
      simpa [← q] using e1
    · rw [List.lookup_cons, beq_false_of_ne (Ne.symm z)] at q
      rw [decide_eq_false z]
      exact ih slot v q

theorem read_bitCheck {h : Hash} {cc files evidence kept slot v}
    (e : (Check.at h (protocol.bitCheck cc files evidence kept)).bind (·.lookup slot) = some v) :
    protocol.slots ≤ 2 ^ 32 ∧ ∃ batch, Check.at h (protocol.checkBatch cc files kept) = some batch ∧
      Check.at h (protocol.slotRead batch (fileFor evidence slot)) = some (slot, v) := by
  simp only [bitCheck_split, Check.at_bind, Check.at_pure, Check.at_guard, Option.bind_eq_some_iff] at e
  obtain ⟨_, ⟨batch, e1, verdicts, e2, _, e3, e4⟩, e5⟩ := e
  cases e4
  obtain ⟨small, found⟩ := read_fileFor e2
  refine ⟨Nat.le_of_not_lt fun big => ?_, batch, e1, found _ _ e5⟩
  split at e3
  · next p =>
    obtain ⟨x, m, q⟩ := List.mem_map.1 (p.symm.subset (List.mem_range.2 big))
    exact absurd (small x m) (by omega)
  · cases e3

theorem bound_swap {α β γ : Type} {f : α → DeterministicOracleAlgorithm β} {g : α → DeterministicOracleAlgorithm γ} {k : ℕ}
    (more : ∀ a n, (f a).asExperimentStep.QueryBound n → (g a).asExperimentStep.QueryBound (n + k)) :
    ∀ (x : DeterministicOracleAlgorithm α) n, (x >>= f).asExperimentStep.QueryBound n → (x >>= g).asExperimentStep.QueryBound (n + k)
  | .done a, n, b => more a n b
  | .query _ _, 0, b => b.elim
  | .query _ next, n + 1, b => by
    rw [add_right_comm]
    exact fun d => bound_swap more (next d) n (b d)

end FlashProve.Compiler
