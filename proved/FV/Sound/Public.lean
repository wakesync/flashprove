-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Public.lean is sound. -/
import FV.Lower.Public
import KL.KlvOk
namespace FV.Low.Public
open KL KL.Klv
variable {ν : Values}

theorem spelled_is {shape places x} (h : spelled shape places = some x) : x.Is ν (Act.seen (.picks shape places)) := by
  obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  funext l
  simp only [Act.seen, Run.Rep.val, Run.inB_iff, clip, apply_ite Word.toZ, Act.toZ0, Act.toZ1]
  refine ite_congr rfl (fun hl => ?_) fun _ => rfl
  rw [Array.getD_eq_getD_getElem? (xs := Array.map ..), Array.getElem?_map, Array.getElem?_range, if_pos (flat_lt hl)]
  simp only [Option.map_some, Option.getD_some, Run.unflat_flat hl, apply_ite (Int.cast (R := Z)), Int.cast_one, Int.cast_zero]

theorem leaf_is {D : Data} {part : KL.Part} {i d x} (datum : D.lookup i = some d) (h : leaf ((part.data.lookup i).getD []) d = some x) : x.Is ν (D.leaves part i) := by
  simp only [Data.leaves, Data.rep, datum]
  generalize (part.data.lookup i).getD [] = shape at h
  unfold leaf at h; split at h
  · cases h; funext l
    rename_i entries
    simp only [Act.seen, Run.Rep.val, Run.inB_iff, clip, apply_ite Word.toZ, Act.toZ0, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases entries[flat shape l]? <;> simp [Act.toZ0, Word.toZ_int]
  · split_ifs at h; swap; exact spelled_is h
    cases h; funext l
    simp only [Act.seen, Run.Rep.val, Run.inB_iff, clip, apply_ite Word.toZ, Act.toZ0, Act.toZ1]
    refine ite_congr rfl (fun hl => ?_) fun _ => rfl
    rcases hl with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
    simp [flat, volume]
  · exact spelled_is h
  · cases h

theorem added_holds {T : Papers} {k : Known} {σ ρ} (h : k.Holds ν σ ρ) (same : ∀ i, Lasts T i → σ i = T.data.leaves T.part i) : (added T k).Holds ν σ ρ := by
  refine List.foldrRecOn (motive := (Known.Holds · ν σ ρ)) _ _ h fun k h q _ => ?_
  split; swap; exact h
  obtain ⟨lasts, e⟩ := Option.ite_none_right_eq_some.1 ‹leafOf T q.1 = _›
  obtain ⟨d, datum, e⟩ := Option.bind_eq_some_iff.1 e
  exact h.add (same _ lasts ▸ leaf_is datum e)
end FV.Low.Public
