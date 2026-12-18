-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartAbortL.lean: the start of the salted maker in lives aborts or misfits as rarely as the start without links: but for what it keeps, it is the same file.
-/
import Hide.Twin2.LinkValue

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

theorem misfit_mapFile {α β : Type} (κ : α → β) (law : FileLaw α) (t : Table) (programmed : BitString → Prop) (first : Entries) :
    eventProbability (fileO t (mapFile κ law)) (Misfit programmed first) = eventProbability (fileO t law) (Misfit programmed first) := by
  have e : fileO t (mapFile κ law) = (fileO t law).map (Option.map fun r => ((⟨κ r.1.result, r.1.now, r.1.shut, r.1.again⟩ : Filed β), r.2)) := by
    simp only [fileO, mapFile, obind, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => simp only [Function.comp, Option.map_none, Option.elim_none, PMF.pure_map]
    | some program =>
      simp only [Function.comp, Option.map_some, Option.elim_some]
      erw [runL_map]
      rw [PMF.map_comp, PMF.map_comp]
      rfl
  rw [e, event_map]
  refine congrArg _ (Set.ext fun o => ?_)
  cases o with
  | none => exact ⟨fun ⟨_, q, _⟩ => (nomatch q), fun ⟨_, q, _⟩ => nomatch q⟩
  | some r => exact ⟨fun ⟨_, q, bad⟩ => ⟨r, rfl, by cases q; exact bad⟩, fun ⟨_, q, bad⟩ => ⟨_, rfl, by cases q; exact bad⟩⟩

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape} {links : ℕ}
  {secrets : Secrets} {string : List Bytes} {keys : List HeldKey}

/-- But for their results the two starts are one law. -/
theorem startSL_eq (v S S' S'' side side') : mapFile (fun _ => ()) (makerSL honest later links v secrets string S S' side keys).start =
    mapFile (fun _ => ()) (makerS honest S S'' v (startOk honest) secrets string side' keys).start := by
  simp only [makerSL, makerS, mapFile, PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun ω => congrArg _ (funext fun r => congrArg _ (funext fun σ => congrArg PMF.pure ?_)))
  simp only [fileV]
  by_cases o : startOk honest ω (saltBoth honest keys σ (heldOf honest secrets string ω r)).1
  · rw [if_pos o]
    erw [if_pos o]
    simp only [Option.map_some]
    refine congrArg some ?_
    refine ((DOA.bind_assoc _ _ _).trans (DOA.bind_assoc _ _ _)).trans (Eq.trans ?_ ((DOA.bind_assoc _ _ _).trans (DOA.bind_assoc _ _ _)).symm)
    rfl
  · rw [if_neg o]
    erw [if_neg o]
    rfl

/-- **The start's abort in lives**: at most the abort and the start's error. -/
theorem start_abortL {leak admits bounds sizes} (hides : honest.Hides leak admits bounds) (form : honest.Form admits sizes) (starts : honest.Starts secrets string)
    (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) (nodup : keys.Nodup) (covers : Covers keys (protocol honest.first).model.copies sizes.oracles)
    (values : List (BitString × Digest)) (S' side) {verdictOf} {drafter : Drafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report verdictOf} (slotsOf slots) {rowsOf}
    (rows : RowsOf drafter (HasUse [6, 23, 24, 26]) (makerSL honest later links unasked secrets string (box (startBound sizes (protocol honest.first).model.copies)) S' side keys) rowsOf) :
    (markedI drafter (HasUse [6, 23, 24, 26]) (makerSL honest later links unasked secrets string (box (startBound sizes (protocol honest.first).model.copies)) S' side keys)
      (fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input) slotsOf slots).start none ≤
      hides.abort string + startError bounds.guess sizes (protocol honest.first).model.copies (values.length + sizes.start) := by
  let side' : Side protocol Report := ⟨fun _ => [], fun _ _ => PMF.pure default, fun _ _ _ => True⟩
  have same := startSL_eq (honest := honest) (later := later) (links := links) (secrets := secrets) (string := string) (keys := keys) unasked
    (box (startBound sizes (protocol honest.first).model.copies)) S' (fun _ => draftAddrs sizes) side side'
  refine (marked_start_le rows).trans ?_
  rw [← mapFile_none fun _ => (), ← misfit_mapFile fun _ => (), same, mapFile_none, misfit_mapFile]
  refine le_trans (add_le_add (start_cut_salted hides form starts _ _ unasked side' nodup
    (fun i two k lt j lt' => mem_box ⟨by unfold startBound; omega, by unfold startBound; omega, by unfold startBound; omega⟩)
    fun i two k lt j lt' => mem_box ⟨by unfold startBound; omega, by unfold startBound; omega, by unfold startBound; omega⟩) le_rfl) ?_
  rw [add_assoc]
  exact add_le_add le_rfl (start_small form starts side' hides nodup covers drawn values)

end FlashProve.Compiler.Twin2
