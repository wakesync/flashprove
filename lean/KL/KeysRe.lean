-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysRe.lean: KL/LinkRe for commitments that hold the same, with no mark. -/
import KL.LinkRe
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

variable {T : ServiceTypes} {Sg V Secrets Report R : Type} {Q : T.Mode → Protocol T.Weights Sg V} {Tape : T.Mode → Type} (B : Honest Q Secrets Tape Report)
  (a : ∀ mode, Committed (Q mode).Name T.Weights × Option (Committed (Q mode).Name Sg))
  (sample : RandomizedOracleAlgorithm R) (c : ∀ mode, Secrets → R → (upon a mode).Committers) (φ : R → T.Randomness)
def keepHeld {N : Type} (held : Held N) : Held N := held
def keepOffline {N : Type} (one : Offline N) : Offline N := one
variable {B a sample c φ} (law : (lawOf sample).map φ = lawOf B.sample)
  (held : ∀ mode s string coins r, (relink B a sample c φ).held mode s string coins r = (B.held mode s string coins (φ r)).map keepHeld)
  (copies : ∀ mode, (a mode).1.copies = (Q mode).model.copies)
include held
theorem plain_offline (mode s string coins r) : (relink B a sample c φ).offline mode s string coins r = (B.offline mode s string coins (φ r)).map keepOffline := by
  unfold Honest.offline
  erw [held, List.zipIdx_map, List.map_map, List.map_map]; rfl
theorem plain_kept (mode s string coins r) : (relink B a sample c φ).KeptOffline mode s string coins r ↔ B.KeptOffline mode s string coins (φ r) := by
  unfold Honest.KeptOffline
  erw [held, List.zipIdx_map, List.forall_mem_map]; rfl
theorem plain_attempts (b tape) : (relink B a sample c φ).attempts b tape = B.attempts (backOf φ b) tape := by
  unfold Honest.attempts
  erw [plain_offline held, List.map_map]; rfl
theorem plain_copies (b tape) : (relink B a sample c φ).copies b tape = B.copies (backOf φ b) tape := by
  unfold Honest.copies
  erw [held, List.map_map]; rfl
theorem plain_play (b tape tosses) : (relink B a sample c φ).play b tape tosses = B.play (backOf φ b) tape tosses := by
  unfold Honest.play Honest.attempt
  erw [plain_attempts held, plain_copies held]
theorem plain_view (b tape tosses) : (relink B a sample c φ).view b tape tosses = B.view (backOf φ b) tape tosses := by
  unfold Honest.view Honest.attempt
  erw [plain_play held, plain_attempts held]; rfl
include law
theorem plain_runs {b admits} (h : (relink B a sample c φ).Runs b admits) : B.Runs (backOf φ b) admits :=
  ⟨h.1, h.2.1, support_push law h.2.2.1, (plain_kept held ..).1 h.2.2.2⟩
omit held law in
theorem cut_keep {N : Type} (places : ℕ → ℕ → Finset ℕ) (l : List (Offline N)) :
    ((l.map keepOffline).zipIdx.map fun (one, i) => one.at (places i)) = (l.zipIdx.map fun (one, i) => one.at (places i)).map keepOffline := by
  rw [List.zipIdx_map, List.map_map, List.map_map]; rfl

include copies in
theorem plain_hides {leak admits bounds} (h : B.Hides leak admits bounds) (guards : ∀ mode, (a mode).2.isSome → (Q mode).safeguard.isSome) : ∃ h' : (relink B a sample c φ).Hides leak admits bounds, h'.abort = h.abort := ⟨{
  offline string coins := (h.offline string coins).map (List.map keepOffline)
  places := h.places
  online := h.online
  abort := h.abort
  few := h.few
  rare := h.rare
  commitments s string coins places starts few := by
    intro cut
    have := Iop.Proof.dominated_map (List.map keepOffline) (dominated_push law (h.commitments s string coins places starts few)) (fun _ => (plain_kept held ..).1)
      (view' := cut ∘ (relink B a sample c φ).offline B.first s string coins) fun r => (congrArg cut (plain_offline held ..)).trans (cut_keep ..)
    refine cast (congrArg _ ?_) this
    exact (PMF.map_comp ..).trans (.trans (congrArg (PMF.map · _) (funext (cut_keep places)).symm) (PMF.map_comp _ _ cut).symm)
  batch b tosses run := by
    have := h.batch _ tosses (plain_runs law held run)
    intro shown
    have same : shown = _ := (congrArg (fun l : List (Offline (Q b.batch.mode).Name) => l.zipIdx.map fun (one, i) => one.at fun _ => h.places b.batch.mode b.string tosses i)
      (plain_offline held ..)).trans (cut_keep (fun i _ => h.places b.batch.mode b.string tosses i) _)
    have data copy : shown.map (·.data copy) = _ := (congrArg (List.map (·.data copy)) same).trans (List.map_map ..)
    have table copy : shown.map (·.table copy) = _ := (congrArg (List.map (·.table copy)) same).trans (List.map_map ..)
    simp only [data, table, plain_play held, plain_view held]
    erw [copies]
    exact this
  masks b tosses run valid tape mem kept := by
    rw [plain_play held] at kept ⊢
    exact (h.masks _ tosses (plain_runs law held run) valid tape mem kept).imp_right fun x y => x (guards _ y)
  abortOffline s string coins starts := by
    refine le_trans (le_of_eq ?_) (h.abortOffline s string coins starts)
    rw [← mean_push law]
    refine tsum_congr fun r => congrArg (_ * List.sum ·) ?_
    erw [held, List.map_map]; rfl
  abortOnline b run := by
    unfold Honest.attempt
    simp only [plain_attempts held]
    exact h.abortOnline _ (plain_runs law held run)
  leavesOffline s string coins starts := by
    refine Iop.Proof.unguessable_of (List.map keepOffline) (unguessable_push law (h.leavesOffline s string coins starts)) (fun _ => (plain_kept held ..).1)
      (plain_offline held _ _ _ _) (fun r => funext fun (i, position) => ?_) fun r _ (i, position) => ?_ <;> dsimp only [comp] <;>
      erw [held, List.getElem?_map, Option.map_map]
    exacts [rfl, id]
  leavesOnline b tosses run := by
    simp only [plain_play held, plain_view held]
    exact h.leavesOnline _ tosses (plain_runs law held run) }, rfl⟩

omit held law in
theorem keep_resalts {N : Type} {replace : Bytes → Held N → Held N} (r : Held.Resalts replace) (salt x) : keepHeld (replace salt x) = replace salt (keepHeld x) := rfl
omit held law in
theorem modify_keep {N : Type} {replace : Bytes → Held N → Held N} (r : Held.Resalts replace) (salt i) (l : List (Held N)) :
    (l.modify i (replace salt)).map keepHeld = (l.map keepHeld).modify i (replace salt) := by
  induction l generalizing i with
  | nil => simp
  | cons x rest ih => cases i <;> simp [keep_resalts r, ih]

include copies in
theorem plain_form {admits sizes} (f : B.Form admits sizes) (free : sample.QueryBound 0)
    (one : ∀ mode s r, (⟨(upon a mode).commitments, (c mode s r).model, (c mode s r).safeguard⟩ : Σ protocol : Protocol T.Weights Sg V, protocol.Committers) =
      ⟨(upon a B.first).commitments, (c B.first s r).model, (c B.first s r).safeguard⟩)
    (release : ∀ s r, ((relink B a sample c φ).release B.first s r).asExperimentStep.QueryBound sizes.start) : (relink B a sample c φ).Form admits sizes where
  draws := ⟨free, f.draws.2⟩
  oneRelease := one
  slots := f.slots
  offline s string coins starts r mem := ⟨release s r, by
    erw [held, List.forall_mem_map]
    intro x hx
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (f.offline s string coins starts _ (support_push law mem)).2 x hx
    exact ⟨a1, a2, a3, a4, a5.trans (copies _).symm, a6⟩⟩
  online b run tape mem := by
    rw [plain_attempts held, plain_copies held]
    exact f.online _ (plain_runs law held run) tape mem
  saltsOffline s string coins i replace r := by
    have := freshIn_push law (f.saltsOffline s string coins i replace r) (fun x => (x.1.map keepHeld, fun mode tape requests => carry a (x.2 mode tape requests)))
      (replace' := fun salt both => (both.1.modify i (replace salt), both.2)) (by intro salt v; exact Prod.ext (modify_keep r ..) rfl)
    have e (x) : ((relink B a sample c φ).held B.first s string coins x).map Held.trim = ((B.held B.first s string coins (φ x)).map Held.trim).map keepHeld := by
      erw [held, List.map_map, List.map_map]; rfl
    simp only [← e] at this
    exact this
  saltsOnline mode s r requests n replace h := by
    cases h with
    | seat slot lt _ change mem =>
      have := f.saltsOnline mode s (φ r) requests _ _ (.seat (protocol := Q mode) slot lt _ change mem)
      exact freshIn_push (PMF.map_id _) this (Prod.map (carry a) id) fun _ _ => rfl
    | proof oracle place =>
      have := f.saltsOnline mode s (φ r) requests _ _ (.proof oracle place)
      exact freshIn_push (PMF.map_id _) this (Prod.map (carry a) id) fun _ _ => rfl
end KL
