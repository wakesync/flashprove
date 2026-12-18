-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ChargedOnce/Rest.lean: what the proof of a batch at a mode shows and costs behind the checks of the two secrets; what an accepted check shows with nothing left out.
-/
import FaceProof.ChargedOnce.Family

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler.Modes.RoundByRound.Regular
open VerifiableInference HashCore HashCore.Game

variable {Mode Weights Safeguard Verdict : Type} {modes : Modes Mode Weights Safeguard Verdict} {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard}
  {goal : ∀ mode, (modes.at mode).Goal} {round string : ℝ≥0∞} {charge : FileKind → ℝ≥0∞} {fields : ℕ} {h : Hash} {H : Log}
  {S : modes.RoundByRound extract extract' goal round string charge} (K : S.Regular fields)

/-- What an accepted batch at the mode shows in the log H. -/
def Shows (mode : Mode) (H : Log) (c c' : Commitment) (root : Bytes) (outcome : (modes.batch mode).Outcome) : Prop :=
  ∃ weights found options, modes.model.Under H c extract (some weights) ∧ (∀ part ∈ modes.safeguard, part.Under H c' extract' found) ∧
    (modes.batch mode).maskLength outcome = K.maskLength mode options ∧ ∀ slot < (modes.batch mode).slots, ∀ e,
      SealedAt (modes.batch mode).prompts (modes.Passes mode) (modes.batch mode).slots (K.maskLength mode options) H (Dig.ofBytes root) slot e → goal mode weights found outcome slot e

variable (good : Game.Good K.places H) (mode : Mode) {c c' : Commitment} {model guard : Link modes.Name}

theorem guard_form {tied} (k2 : ∀ part ∈ modes.safeguard, LinkForm K.family h H part tied c' guard)
    (k0 : modes.safeguard = none → guard = { statement := List.replicate 96 0, roots := [], data := ([], []) }) : ∃ (head names : Dig),
      (∃ a : Bytes, a.length = 32 ∧ guard.statement = a ++ head.bytes ++ names.bytes) ∧
      guard.data = (modes.safeguard.elim ([], []) fun _ => dataAt H head names) ∧ (∀ e ∈ guard.roots, e.2.1.Regular) ∧
      oraclesAt H guard.roots = (modes.safeguard.toList.map fun part => (part.copy.1, modes.safeguard.elim [] fun part => part.namedAt H names)) ∧
      ∃ anchor, (∀ part ∈ modes.safeguard, part.Under H c' extract' (extract' anchor)) ∧
        (K.family.Clean (short (fn h)) H → modes.safeguard.isSome → tied anchor guard.data (modes.safeguard.elim [] fun part => part.namedAt H names)) := by
  cases es : modes.safeguard with
  | none =>
    obtain rfl := k0 es
    exact ⟨0, 0, ⟨List.replicate 32 0, rfl, (by decide +kernel : List.replicate 96 (0 : UInt8) =
      List.replicate 32 0 ++ Dig.bytes 0 ++ Dig.bytes 0)⟩, rfl, by simp, rfl, [], by simp, by simp⟩
  | some part =>
    obtain ⟨head, names, root, y, e1, e2, e3, e4, my, uy, e5⟩ := k2 part es
    exact ⟨head, names, ⟨_, length_littleEndian _ _, e1⟩, e3, by simpa [e2] using (K.safeguard part es).2.1,
      by simp [e2, oraclesAt, e4], _, fun _ q => Option.some.inj q ▸ ⟨y, my, uy, rfl⟩, fun nb _ => e5 nb⟩

include good

/-- **What the batch's own proof costs**, refused or accepted. -/
theorem rest_costs (bad : ¬ K.family.Clean (short (fn h)) H) (a₀ : (modes.batch mode).Outcome) {tied tied'} (k1 : LinkForm K.family h H modes.model tied c model)
    (k2 : ∀ part ∈ modes.safeguard, LinkForm K.family h H part tied' c' guard)
    (k0 : modes.safeguard = none → guard = { statement := List.replicate 96 0, roots := [], data := ([], []) }) (file : Bytes) :
    Check.Costs h H (K.family.weight (short (fn h)) H) ((modes.at mode).batchRest (stringAt (short (fn h)) modes.randomString) file model guard) (charge .online) := by
  obtain ⟨head, names, copy, y, e1, e2, e3, e4, -⟩ := k1
  obtain ⟨head', names', ⟨a, la, g1⟩, g3, g2, g4, -⟩ := K.guard_form k2 k0
  unfold Protocol.batchRest
  refine Check.costs_whole (Reading.costs_read fun options _ lo _ => Reading.costs_read fun root _ ls _ => Reading.costs_read fun free _ lf _ => ?_)
  refine Reading.costs_silent (fun _ => K.family.weight_silent _ H) (silent_fileHashes _) fun _ => ?_
  refine Reading.costs_last ?_ fun _ _ _ => Reading.costs_pure
  have eo : oraclesAt H (model.roots ++ guard.roots) = (modes.model.copy.1, modes.model.namedAt H names) ::
      modes.safeguard.toList.map fun part => (part.copy.1, modes.safeguard.elim [] fun part => part.namedAt H names') := by
    rw [← g4, e2, ← e4]; rfl
  refine (K.family.start_costs good bad a₀ (errors := S.batchErrors mode options) (claim := (K.batchAt mode (stringAt (short (fn h)) modes.randomString) H options head names (Dig.ofBytes root) head' names').claim)
    (by rw [e2]; exact List.forall_mem_append.2 ⟨by simpa using K.model.2.1, g2⟩) (K.batch _ _ _ _ _) fun d L s => ?_).mono ((S.sums options).2.2.2.2 mode)
  rw [K.batch_start good mode (fileHashes_length modes.model) (length_littleEndian _ _) la lo ls lf (by rw [e1, g1]; rfl) s, eo, e3, g3]
  rfl

variable (of : Of (fn h) H) (fine : S.Good (stringAt (short (fn h)) modes.randomString)) (nb : K.family.Clean (short (fn h)) H)
include of fine nb

/-- **What the batch's own proof shows.** -/
theorem rest_shows (k1 : LinkForm K.family h H modes.model (S.tied (stringAt (short (fn h)) modes.randomString)) c model)
    (k2 : ∀ part ∈ modes.safeguard, LinkForm K.family h H part (S.tied' (stringAt (short (fn h)) modes.randomString)) c' guard)
    (k0 : modes.safeguard = none → guard = { statement := List.replicate 96 0, roots := [], data := ([], []) }) {file root : Bytes} {outcome qs}
    (run : Check.Does h ((modes.at mode).batchRest (stringAt (short (fn h)) modes.randomString) file model guard) (root, outcome) qs) (logged : Logged h H qs) :
    K.Shows mode H c c' root outcome := by
  unfold Protocol.batchRest at run
  rw [Reading.does_whole, Reading.read_bind] at run
  obtain ⟨options, _, lo, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨slots, _, ls, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨free, file, lf, -, run⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  simp only [] at run
  rw [Reading.does_bind] at run
  obtain ⟨found, _, q3, _, r3, run, rfl⟩ := run
  rw [Reading.does_pure] at run
  obtain ⟨e, rfl, rfl⟩ := run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  simp only [logged_append] at logged
  obtain ⟨head, names, copy, y, e1, e2, e3, e4, my, uy, e5⟩ := k1
  obtain ⟨head', names', ⟨a, la, g1⟩, g3, g2, g4, anchor, g6, g5⟩ := K.guard_form k2 k0
  have eo : oraclesAt H (model.roots ++ guard.roots) = (modes.model.copy.1, modes.model.namedAt H names) ::
      modes.safeguard.toList.map fun part => (part.copy.1, modes.safeguard.elim [] fun part => part.namedAt H names') := by
    rw [← g4, e2, ← e4]; rfl
  obtain ⟨-, sound⟩ := K.family.start_sound good of (errors := S.batchErrors mode options) (claim := (K.batchAt mode (stringAt (short (fn h)) modes.randomString) H options head names (Dig.ofBytes root) head' names').claim) r3 logged.2.1
    (by rw [e2]; exact List.forall_mem_append.2 ⟨by simpa using K.model.2.1, g2⟩) (K.batch _ _ _ _ _) fun d L s => by
      rw [K.batch_start good mode (fileHashes_length modes.model) (length_littleEndian _ _) la lo ls lf (by rw [e1, g1]; rfl) s, eo, e3, g3]
      rfl
  obtain ⟨w, ew, fw⟩ := e5 nb
  have g5 := g5 nb
  rw [eo, e3, g3] at sound
  rw [e3] at fw
  rw [g3] at g5
  obtain ⟨m, all⟩ := sound nb (enforces_and _ _ _ ((K.seals.choose_spec.2 mode options).choose_spec.1 _ _ _ _)
    (S.batch mode _ fine options _ _ _ _ _ (oracleAt_holds _ _ _) fun part es => by
      rw [show modes.safeguard = some part from es]; exact oracleAt_holds _ _ _))
  refine ⟨w, _, options, ⟨y, my, uy, ew⟩, g6, m, fun slot lt e se => ?_⟩
  have := all w _ fw g5 slot lt
  rwa [se.eq] at this

/-- **An accepted batch with links or without, nothing left out.** -/
theorem linked_shows {files links root outcome qs} (run : Check.Does h ((modes.at mode).linkedBatch (modes.linked mode).links (c, c') files links) (root, outcome) qs)
    (logged : Logged h H qs) : K.Shows mode H c c' root outcome := by
  unfold Protocol.linkedBatch Protocol.resolve Protocol.checkBatch at run
  simp only [bind_assoc, pure_bind] at run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [K.string_eq, Check.does_bind] at run
  obtain ⟨⟨f, k⟩, a, _, ra, run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨⟨g, k'⟩, b, _, rb, run, rfl⟩ := run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [K.string_eq, Check.does_bind] at run
  obtain ⟨model, a', _, ra', run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨guard, b', q, rb', run, rfl⟩ := run
  simp only [logged_append] at logged
  obtain ⟨-, l1, l2, -, l3, l4, l5⟩ := logged
  refine K.rest_shows good mode of fine nb ((K.sided mode).form good of (S.own fine) (S.ties fine) ra l1 ra' l3) (fun part es => ?_) (fun es => ?_) run l5
  · rw [show modes.safeguard = some part from es] at rb rb'
    exact (K.sided' mode es).form good of (S.own' es fine) (S.ties' es fine) rb l2 rb' l4
  · rw [es] at rb'
    exact (Check.does_pure.1 rb').1

/-- **The same for the check that takes no link.** -/
theorem plain_shows {files root outcome qs} (run : Check.Does h ((modes.at mode).checkBatch (c, c') files (none, none)) (root, outcome) qs)
    (logged : Logged h H qs) : K.Shows mode H c c' root outcome := by
  unfold Protocol.checkBatch at run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [K.string_eq, Check.does_bind] at run
  obtain ⟨model, a', _, ra', run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨guard, b', q, rb', run, rfl⟩ := run
  simp only [logged_append] at logged
  obtain ⟨-, l3, l4, l5⟩ := logged
  simp only [] at rb'
  refine K.rest_shows good mode of fine nb ((K.sided mode).formVia good of (S.own fine) (S.ties fine) (asked := false) (setup := []) (Check.does_pure.2 ⟨rfl, rfl⟩) logged_nil ra' l3)
    (fun part es => ?_) (fun es => ?_) run l5
  · rw [show modes.safeguard = some part from es] at rb'
    exact (K.sided' mode es).formVia good of (S.own' es fine) (S.ties' es fine) (asked := false) (setup := []) (Check.does_pure.2 ⟨rfl, rfl⟩) logged_nil rb' l4
  · rw [es] at rb'
    exact (Check.does_pure.1 rb').1

end FlashProve.Compiler.Modes.RoundByRound.Regular
