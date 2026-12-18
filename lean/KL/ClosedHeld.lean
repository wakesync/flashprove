-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ClosedHeld.lean: seal, hold, commit and pair on any file that holds the programs. -/
import KL.ClosedRun
import KL.FinalOnceCommit
namespace KL.Final.OnRequests
open Klv Hash Paths FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
variable {K build first sealed out}
attribute [local irreducible] blake Entry.sealsPass readKept readThin writeThin Entry.noteOf Entry.fits Entry.sealingAll onSealed onSealedHeld in
theorem sealed_calls (r : readKept first = some K) (seals : Entry.sealingAll build (blake false first) first sealed = some out) (given log c c' f links proof places) :
    let said := if Entry.fits given build (Entry.noteOf out) then Entry.verifyClosed K sealed log c c' { f with batch := proof } places links else noToAll
    verifyKept log (Entry.opening given log c c' f links build (blake false out) out) proof places = said ∧
    ∀ given' log', ∀ held ∈ Entry.holding given' log' c c' f links build (blake false out) out, verifyHeld log (Entry.held given c c' build (blake false held) held) proof places = said := by
  obtain ⟨-, _, a, k, s, back, yes, -⟩ := Entry.sealingAll_some seals; cases r.symm.trans a
  have opens given : Entry.opening given log c c' f links build (blake false out) out = if Entry.fits given build (Entry.noteOf out) then some (k, k.heads log c c' f links (k.papers.lists.isEmpty ∧ links = (none, none))) else none := by
    unfold Entry.opening Klv.opened; rw [if_pos rfl, back]; rfl
  have run : Entry.verifyClosed K sealed log c c' { f with batch := proof } places links = verifyKept log (some (k, k.heads log c c' f links (k.papers.lists.isEmpty ∧ links = (none, none)))) proof places := by
    unfold Entry.verifyClosed; rw [show _ = some k from s, Option.filter_some, if_pos yes]; rfl
  rw [run]
  refine ⟨by rw [opens]; split; exacts [rfl, funext₂ fun _ _ => verdicts_none ..], fun given' log' held m => ?_⟩
  rw [Final.Proof.quiet _ log' log] at m
  obtain ⟨m, note⟩ := Option.filter_eq_some_iff.1 m; replace note := of_decide_eq_true note
  rw [opens] at m; split at m; swap; · cases m
  simp only [hold, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at m
  obtain ⟨heads, g, t, w⟩ := m; rw [w] at t
  simp only [Entry.held, note]; unfold unheld; rw [if_pos rfl, t, Option.filter_some, g]; erw [if_pos (decide_eq_true rfl)]
  split; swap; · exact funext₂ fun _ _ => verdicts_none ..
  have ⟨_, _, s₁, _, ⟨u, _⟩, su, ⟨v, _⟩, sv, e⟩ := all_some s
  simp only [Kept.sealed, Option.mem_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at s₁
  obtain ⟨_, -, -, _, -, _, -, rfl⟩ := s₁
  have shut' {h h' : Half} {A B l x} (s : h.sealed A l x = some (h', B)) : ¬h'.open := fun o => by
    obtain ⟨a, b⟩ := of_decide_eq_true o; obtain ⟨_, _, _, rfl⟩ := half_shape s; obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
    cases (congrArg Half.root (half_sealed (h := h) b s).2.2.2).symm.trans a
  have done : k.papers.open = false := by rw [e]; rfl
  have done' : k.papers.openOnce = false := by rw [e]; exact decide_eq_false (not_or.2 ⟨shut' su, shut' sv⟩)
  have thin : (k.fused.thin c c' heads).papers.open = false := (Final.Proof.open_thin ..).trans done
  rw [verifyHeld_eq, verifyKept_eq, show shutAll (some (k, some heads)) = some (k, some heads) by simp [shutAll, shut, done, done'], shutHeld, Option.filter_some, thin, if_pos Bool.not_false, @Final.Proof.held_sealed ⟨false⟩]; rfl
attribute [local irreducible] blake readKept Entry.noteOf Entry.fits Kept.heads Entry.holding Entry.held in
theorem open_refused (r : readKept first = some K) (waits : K.papers.open) (given log c c' f links) : shut (Entry.opening given log c c' f links build (blake false first) first) = none ∧
    ∀ held ∈ Entry.holding none log c c' f links build (blake false first) first, shutHeld (Entry.held given c c' build (blake false held) held) = none := by
  refine ⟨Option.filter_eq_none_iff.2 fun q m => ?_, fun held m => Option.filter_eq_none_iff.2 fun q u => by rw [Final.Proof.open_held (ids := (c, c')) r m u, waits]; decide⟩
  simp only [Entry.opening, Klv.opened, r, if_true] at m; split at m <;> cases m; dsimp only; rw [waits]; decide
variable {setup : Setup} {R} (ready : setup.ahead () = some R)
theorem waits (z : (setup.schedules.part.data.lookup indexZ).isSome) : (keptOf setup.schedules R).papers.open :=
  have := grants_rootless _ (Keyed.Proof.granting setup.toPublicFiles setup.accepted)
  show setup.schedules.open from decide_eq_true ⟨by unfold Papers.root; rw [this], z⟩
include ready
attribute [local irreducible] blake Kept.commit in
theorem committed {k guard log commitment file} (s : (keptOf setup.schedules R).sealedAll (L sealed) = some k) (took : (k.commit guard log commitment file).isSome) (places : setup.Places) :
    let K := setup.outer.once places (L sealed); let _ := setup.tagged.names
    (Check.at (endRule.on blake2b) (bif guard then Once.lone K.2 setup.safeguardPart setup.tagged.randomString commitment (L file) else Once.lone K.1 setup.tagged.model setup.tagged.randomString commitment (L file))).isSome := by
  rw [Final.Proof.ahead_eq] at ready
  have c := commit_all (M := setup.meaning) (inp := fun _ _ => none) setup.schedules.describe [] 1 #[] (before_ok ready).1 s log commitment file
  obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> cases guard <;> first | exact (congrArg Option.isSome c.1).trans took | exact (congrArg Option.isSome c.2).trans took
end KL.Final.OnRequests
