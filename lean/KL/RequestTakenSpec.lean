-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestTakenSpec.lean: a lemma in the older game of a service (KL/FinalOlder). klv pair asks spec= with a batch; the kept text changes no answer. After KL/RequestTaken. -/
import KL.RequestTaken
namespace KL.Final.OnRequests
open KL.Klv KL.Hash KL.Main FlashProve
variable {pin texts certificates oneTimeNames batchNames text tokens build kept sealed out}
  (keeps : Entry.keep pin texts certificates oneTimeNames batchNames text tokens build = some kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out)
include keeps seals
attribute [local irreducible] Entry.noteOf Entry.checked Entry.label opened hold unheld blake in
/-- **A call with the kept text** reads what a call without a text reads. -/
theorem keptText_readsAlike (log c c' shared links) : Entry.opening text log c c' shared links build (blake false out) out = Entry.opening none log c c' shared links build (blake false out) out ∧
    Entry.holding text log c c' shared links build (blake false out) out = Entry.holding none log c c' shared links build (blake false out) out ∧
    ∀ held ∈ Entry.holding none log c c' shared links build (blake false out) out, ∀ digest, Entry.held text c c' build digest held = Entry.held none c c' build digest held := by
  have fit : Entry.fits text build (Entry.noteOf out) = Entry.fits none build (Entry.noteOf out) := by simp only [Entry.fits, (Once.sealed_namesTheStatement keeps seals).1, true_or, or_true]
  have one : Entry.opening text log c c' shared links build (blake false out) out = Entry.opening none log c c' shared links build (blake false out) out := by rw [Entry.opening, Entry.opening, fit]
  refine ⟨one, by rw [Entry.holding, Entry.holding, one], fun held m digest => ?_⟩
  rw [Entry.held, Entry.held, show Entry.noteOf held 3 = Entry.noteOf out from of_decide_eq_true (Option.filter_eq_some_iff.1 m).2, fit]
attribute [local irreducible] Entry.opening Entry.holding Entry.held verifyKept verifyHeld blake in
/-- **So the yes of pairSaysYes is that of the call with spec=**, on the sealed file and on what is held of it. -/
theorem yes_withTheKeptText {log c c' shared links batch bytes asked veiled said}
    (yes : verifyKept log (Entry.opening none log c c' shared links build (blake false out) out) batch bytes asked veiled = said ∧
      ∀ held ∈ Entry.holding none log c c' shared links build (blake false out) out, verifyHeld log (Entry.held none c c' build (blake false held) held) batch bytes asked veiled = said) :
    verifyKept log (Entry.opening text log c c' shared links build (blake false out) out) batch bytes asked veiled = said ∧
      ∀ given ∈ [text, none], ∀ held ∈ Entry.holding given log c c' shared links build (blake false out) out, verifyHeld log (Entry.held text c c' build (blake false held) held) batch bytes asked veiled = said := by
  obtain ⟨a, b, k⟩ := keptText_readsAlike keeps seals log c c' shared links
  refine ⟨by rw [a]; exact yes.1, fun given m held h => ?_⟩
  replace h : held ∈ Entry.holding none log c c' shared links build (blake false out) out := by rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; exacts [by rwa [b] at h, h]
  rw [k held h]; exact yes.2 held h
end KL.Final.OnRequests
