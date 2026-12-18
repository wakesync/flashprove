-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeepOne.lean: certificates, names and the tokenizer's bytes don't shape a kept file. -/
import KL.Entry
namespace KL.Entry
open KL.Klv KL.Main
theorem before_one {T r t p p' f f' R R'} (a : before T r t p f = some R) (b : before T r t p' f' = some R') : R = R' :=
  Option.some.inj ((before_ok a).1.symm.trans (before_ok b).1)
theorem keepOn_one {w rd T o o' a a'} (h : keepOn w rd T o = some a) (h' : keepOn w rd T o' = some a') (e : ∀ R ∈ o, ∀ R' ∈ o', R = R') : a = a' := by
  simp only [keepOn, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h h'
  obtain ⟨R, m, -, rfl⟩ := h; obtain ⟨R', m', -, rfl⟩ := h'
  rw [e R m R' m']
theorem papers_one {p p' o o' b b' text k k' head T L a a'} (h : keepPapers p o b text k head T L = some a) (h' : keepPapers p' o' b' text k' head T L = some a') : a = a' := by
  unfold keepPapers at h h'
  dsimp only at h h'
  by_cases s : stated text T L
  · rw [if_pos s] at h h'
    unfold keepThin at h h'
    refine keepOn_one h h' fun R m R' m' => ?_
    by_cases z : T.lists = []
    · rw [if_pos z] at m m'; exact before_one m m'
    · rw [if_neg z] at m m'; exact before_one m m'
  · rw [if_neg s] at h h'
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q', -, h'⟩ := Option.bind_eq_some_iff.1 h'
    unfold Says.Further.keep at h h'
    exact keepOn_one h h' fun R m R' m' => before_one m m'
/-- **Two yeses on one pin, spec and build write the same bytes.** -/
theorem keep_one {pin src p p' o o' b b' text k k' build a a'} (h : keep pin src p o b text k build = some a) (h' : keep pin src p' o' b' text k' build = some a') : a = a' := by
  replace h := (Option.filter_eq_some_iff.1 h).1; replace h' := (Option.filter_eq_some_iff.1 h').1
  unfold pinned at h h'
  generalize pinOf src = d at h h'; generalize papers src = x at h h'
  split at h; swap; · cases h
  rw [if_pos ‹_›] at h'
  rcases x with _ | ⟨T, _ | _⟩; cases h; cases h
  exact papers_one (Option.ite_none_right_eq_some.1 h).2 (Option.ite_none_right_eq_some.1 h').2
end KL.Entry
