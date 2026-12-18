-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedPlain.lean: on files without a seal the programs for sealed files are the plain ones. -/
import KL.FinalKeyedEntry
namespace KL.Final
open KL.Klv KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
theorem Proof.rootless [SlotsRead] {log} : (∀ o : Option (Kept × _), (∀ q ∈ o, q.1.papers.root = []) → onSealed log o = onOpened log o) ∧ ∀ o : Option Thin, (∀ t ∈ o, t.papers.root = []) → onSealedHeld log o = onHeld log o := by
  refine ⟨fun o h => congrArg (onOpened log) ?_, fun o h => congrArg (onHeld log) ?_⟩
  · obtain _ | ⟨k, _ | x⟩ := o; rfl; rfl
    simp only [Option.map_some, Papers.rooted, h _ rfl, List.append_nil]
  · obtain _ | t := o; rfl
    simp only [Option.map_some, Papers.rooted, h _ rfl, List.append_nil]
attribute [local irreducible] keepOn onKept Klv.opened unheld Entry.noteOf Entry.label Entry.checked blake readKept readThin writeThin writeKept in
/-- **Behind one's own keep and hold, without a seal**, the steps of klv pair are those of keptAndHeld_eq_executableVerifier. It refuses such files if they have an index. -/
theorem keptWithoutSeal_isPlain [SlotsRead] {pin texts certificates oneTimeNames batchNames statement tokens build kept}
    (keeps : Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept) (log commitment safeguardCommitment shared links) :
    (∀ given file, L (blake false file) ≠ L (blake false kept) ∨ file = kept → let opened := Entry.opening given log commitment safeguardCommitment shared links build (blake false kept) file; onSealed log opened = onOpened log opened) ∧
    ∀ givenAtHold logAtHold, ∀ held ∈ Entry.holding givenAtHold logAtHold commitment safeguardCommitment shared links build (blake false kept) kept, ∀ given ids file, L (blake false file) ≠ L (blake false held) ∨ file = held →
      let read := Entry.held given (Prod.fst ids) (Prod.snd ids) build (blake false held) file; onSealedHeld log read = onHeld log read := by
  obtain ⟨path, -, -, R, ready, r, -⟩ := Proof.kept_ready keeps
  have none : (keptOf path.schedules R).papers.root = [] := by
    have := grants_rootless _ (Keyed.Proof.granting path (Option.isSome_iff_exists.2 ⟨_, ready⟩))
    unfold Papers.root; erw [this]
  have opens given log q (m : q ∈ Entry.opening given log commitment safeguardCommitment shared links build (blake false kept) kept) : q.1 = keptOf path.schedules R := by
    unfold Entry.opening Klv.opened at m; rw [if_pos rfl, r] at m; split at m <;> cases m; rfl
  refine ⟨fun given file e => Proof.rootless.1 _ fun q m => ?_, fun g l held m given ids file e => Proof.rootless.2 _ fun t u => ?_⟩
  · obtain e | rfl := e; swap; · exact opens _ _ q m ▸ none
    unfold Entry.opening Klv.opened at m; rw [if_neg e] at m; split at m <;> cases m
  simp only [Entry.holding, hold, Option.mem_def, Option.filter_eq_some_iff, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at m
  obtain ⟨⟨q, a, heads, -, b, w⟩, -⟩ := m; rw [w] at b
  unfold Entry.held unheld at u; split at u; swap; · cases u
  obtain e | rfl := e; · rw [if_neg e] at u; cases u
  rw [if_pos rfl, b] at u; obtain ⟨⟨⟩, -⟩ := Option.filter_eq_some_iff.1 u
  rw [opens _ _ q a, ← none]; simp only [Papers.root, Kept.thin, Papers.only]
  erw [Klv.lookup_filter (f := fun i => decide (i ∈ _)) (decide_eq_true (List.mem_append_left _ (List.mem_append_left _ (.head _))))]; rfl
/-- **The test for a seal lets a file pass as it is, or all is refused.** So each answer of klv pair and klv judge on a file is the one that the theorems on that file speak of, or no to all. -/
theorem shut_passesOrRefuses [SlotsRead] (log) : (∀ opened, onSealed log (shut opened) = onSealed log opened ∧ (∀ file ∈ opened, ¬file.1.papers.open) ∨ onSealed log (shut opened) = fun _ _ clients _ => Entry.no clients) ∧
    ∀ read, onSealedHeld log (shutHeld read) = onSealedHeld log read ∧ (∀ file ∈ read, ¬file.papers.open) ∨ onSealedHeld log (shutHeld read) = fun _ _ clients _ => Entry.no clients := by
  refine ⟨fun o => ?_, fun o => ?_⟩ <;> obtain _ | q := o
  · exact .inr rfl
  · by_cases h : q.1.papers.open; exacts [.inr (by rw [shut, Option.filter_some, if_neg (by simp [h])]; rfl), .inl ⟨by rw [shut, Option.filter_some, if_pos (by simp [h])], by rintro _ ⟨⟩; exact h⟩]
  · exact .inr rfl
  · by_cases h : q.papers.open; exacts [.inr (by rw [shutHeld, Option.filter_some, if_neg (by simp [h])]; rfl), .inl ⟨by rw [shutHeld, Option.filter_some, if_pos (by simp [h])], by rintro _ ⟨⟩; exact h⟩]
theorem Proof.open_thin (k : Kept) (c c' heads) : (k.fused.thin c c' heads).papers.open = k.papers.open := by
  refine decide_eq_decide.2 ?_
  simp only [Papers.root, Kept.thin, Papers.only]
  erw [Klv.lookup_filter (f := fun i => decide (i ∈ _)) (decide_eq_true (List.mem_append_left _ (List.mem_append_left _ (.head _)))),
    Klv.lookup_filter (f := fun i => decide (i ∈ _)) (decide_eq_true (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))))]; rfl
attribute [local irreducible] Entry.noteOf Entry.fits blake readKept readThin writeThin Kept.heads Kept.fused Kept.thin in
/-- A file and what is held of it wait for a seal alike. -/
theorem Proof.open_held {given log c c' f links build digest file held k} (r : readKept file = some k) (m : held ∈ Entry.holding given log c c' f links build digest file) {given' ids t}
    (u : t ∈ Entry.held given' (Prod.fst ids) (Prod.snd ids) build (blake false held) held) : t.papers.open = k.papers.open := by
  simp only [Entry.holding, hold, Entry.opening, Klv.opened, r, Option.mem_def, Option.filter_eq_some_iff, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Option.map_eq_some_iff] at m
  obtain ⟨⟨q, ⟨-, _, ⟨-, rfl⟩, rfl⟩, heads, -, b, w⟩, -⟩ := m; rw [w] at b
  simp only [Entry.held, unheld, b, if_true, Option.mem_def, Option.ite_none_right_eq_some, Option.filter_eq_some_iff, Option.some.injEq] at u
  obtain ⟨-, rfl, -⟩ := u; exact Proof.open_thin ..
attribute [local irreducible] Entry.noteOf Entry.fits blake readKept Kept.heads Entry.keep Entry.sealing Entry.holding Entry.held in
/-- **Programs with an index need their seal.** Their kept and held files are refused without it, and pass the test with it. -/
theorem indexNeedsSeal [SlotsRead] {pin texts certificates oneTimeNames batchNames statement tokens build kept}
    (keeps : Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept) (log commitment safeguardCommitment shared links) :
    let opened given file := Entry.opening given log commitment safeguardCommitment shared links build (blake false file) file
    let read given ids file := Entry.held given (Prod.fst ids) (Prod.snd ids) build (blake false file) file
    let holding given log file := Entry.holding given log commitment safeguardCommitment shared links build (blake false file) file
    (∀ schedules safe, papers texts = .ok (schedules, safe) → (schedules.part.data.lookup indexZ).isSome →
      (∀ given, shut (opened given kept) = none) ∧ ∀ atHold logAtHold, ∀ held ∈ holding atHold logAtHold kept, ∀ given ids, shutHeld (read given ids held) = none) ∧
    ∀ sealed, ∀ out ∈ Entry.sealing build (blake false kept) kept sealed,
      (∀ given, shut (opened given out) = opened given out) ∧ ∀ atHold logAtHold, ∀ held ∈ holding atHold logAtHold out, ∀ given ids, shutHeld (read given ids held) = read given ids held := by
  obtain ⟨path, source, -, R, ready, r, -⟩ := Proof.kept_ready keeps
  intro opened read holding
  have opens {given file k} (r : readKept file = some k) q (m : q ∈ opened given file) : q.1 = k := by
    simp only [opened, Entry.opening, Klv.opened, r, if_true] at m; split at m <;> cases m; rfl
  refine ⟨fun T safe e z => ?_, fun sealed out m => ?_⟩
  · obtain ⟨rfl, -⟩ : path.schedules = T ∧ _ := by simpa using source.read.1.symm.trans e
    have waits : path.schedules.open := by
      have := grants_rootless _ (Keyed.Proof.granting path (Option.isSome_iff_exists.2 ⟨_, ready⟩))
      exact decide_eq_true ⟨by unfold Papers.root; rw [this], z⟩
    refine ⟨fun given => ?_, fun _ _ held m given ids => ?_⟩ <;> refine Option.filter_eq_none_iff.2 fun q u => ?_
    · rw [opens r q u]; erw [waits]; decide
    · rw [Proof.open_held r m u]; erw [waits]; decide
  obtain ⟨-, k, a, k', s, back, -⟩ := Entry.sealing_some m
  obtain rfl : keptOf path.schedules R = k := Option.some.inj (r.symm.trans a)
  obtain ⟨_, _, _, -, -, -, -, e⟩ := sealed_some s
  have done : k'.papers.open = false := by rw [e]; rfl
  have same {α} {p : α → Bool} (o : Option α) (h : ∀ x ∈ o, p x) : o.filter p = o := by cases o; exacts [rfl, if_pos (h _ rfl)]
  exact ⟨fun given => same _ fun q u => by rw [opens back q u, done]; rfl, fun _ _ held m given ids => same _ fun q u => by rw [Proof.open_held back m u, done]; rfl⟩
end KL.Final
