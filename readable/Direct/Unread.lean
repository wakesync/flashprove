-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- No one-time rule reads the last gains: the test in parts, so that sizes of norms aren't computed. -/
import Proofs.Family.Loose
import KL.Lineup
open KL KL.Spec
namespace Readable.Unread
variable {p : Nm → Bool}
theorem only_all {l : List Rules} (h : ∀ R ∈ l, R.only p) : (Rules.all l).only p := by
  simp only [Rules.only, Rules.all, Bool.and_eq_true, List.all_flatMap, List.all_eq_true] at h ⊢
  exact ⟨⟨fun R m => (h R m).1.1, fun R m => (h R m).1.2⟩, fun R m => (h R m).2⟩
theorem room_only {n vs k a} (u : p n) (v : a.names.all p) : (room n vs k a).only p := by
  have t (l : List ℕ) : (Ex.total (l.map fun k => .num (128 ^ k) * .leaf n (.num k :: Nemotron.each vs))).names.all p := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact (Bool.and_eq_true _ _).mpr ⟨u, ih⟩
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_true _).trans (List.all_append.trans ((Bool.and_eq_true _ _).mpr ⟨v, t _⟩)), rfl⟩, (Bool.and_true _).trans u⟩
variable (X : Bf16.Whole)
theorem norm_only {i key} (u : ∀ k, p ⟨.cell, i, k⟩) (v : p ⟨.weight, i, key⟩) : (X.normOnce i key).only p := by
  have a : (List.replicate 4 ⟨.weight, i, key⟩).all p := by simp [v]
  exact only_all (List.forall_mem_cons.2 ⟨room_only (u _) a, List.forall_mem_singleton.2 (room_only (u _) a)⟩)
abbrev other (n : Nm) : Bool := n ≠ ⟨.weight, 0, "last/gain"⟩
/-- All but the norms' rules, and the data. -/
abbrev Rest : Prop := (∀ i < X.Z.layers, ∀ R : Rules, R ∈ [{ zero := [.sum X.Z.source (Bf16.Whole.counted i "sources" (Nemotron.each [X.Z.head, X.Z.source]) 0) - 1] },
    { zero := if X.Z.bound then X.hearing i ++ X.pins i else [] }, if X.fixed i then X.Z.turnRules i else {}] → R.only other) ∧
  X.vocabularyOnce.only other ∧ X.strictOnce.only other ∧ ∀ q ∈ X.onceData, q.1 ≠ ⟨.weight, 0, "last/gain"⟩
theorem once_only (h : Rest X) : X.once.only other := by
  refine only_all ?_
  simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range]
  exact ⟨h.2.1, fun i l => only_all (List.forall_mem_cons.2 ⟨norm_only _ (by simp) (by simp), List.forall_mem_cons.2 ⟨norm_only _ (by simp) (by simp), h.1 i l⟩⟩),
    norm_only _ (by simp) (by simp), h.2.2.1, nofun⟩
theorem among_gain (i l) : X.among i ("last/gain", l) = { layer := i, key := "last/gain", ixs := l } := by
  rw [Bf16.Whole.among, if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp)]
theorem gain_mem : { layer := 0, key := "last/gain", ixs := Nemotron.each [X.Z.d] } ∈ X.sets :=
  among_gain X .. ▸ List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ (.tail _ (.head _))))
theorem gain_has {q} (m : q ∈ X.sets) (k : q.key = "last/gain") : q.has 0 ∧ q.has 1 := by
  have key i q : (X.among i q).key = q.1 := by unfold Bf16.Whole.among; split_ifs <;> rfl
  have has i l w : Among.has { layer := i, key := "last/gain", ixs := l } w = Among.has { layer := 0, key := "", ixs := [] } w := rfl
  obtain ⟨i, ⟨a, l⟩, rfl⟩ : ∃ i y, X.among i y = q := by
    simp only [Bf16.Whole.sets, List.mem_append, List.mem_flatMap, List.mem_map] at m
    obtain ⟨i, -, y, -, e⟩ | ⟨y, -, e⟩ := m; exacts [⟨_, _, e⟩, ⟨_, _, e⟩]
  obtain rfl : a = _ := (key ..).symm.trans k
  rw [among_gain, has, has]; decide +kernel
theorem whole (h : Rest X) : Proofs.Multiples.unread X.sets X.once X.onceData "last/gain" :=
  decide_eq_true ⟨once_only X h, h.2.2.2, fun _ m => have ⟨m, k⟩ := List.mem_filter.1 m; gain_has X m (of_decide_eq_true k).2, _, List.mem_filter.2 ⟨gain_mem X, by simp⟩, rfl⟩
theorem mixed (C : Bf16.Mix.Core) (h : Rest X) (a : C.once.only other) (b : ∀ q ∈ C.sets, ¬(q.layer = 0 ∧ q.key = "last/gain")) :
    Proofs.Multiples.unread (C.present X ++ C.sets) (.all [C.kept X, C.once]) X.onceData "last/gain" := by
  have o := once_only X h
  refine decide_eq_true ⟨only_all (List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 a⟩), h.2.2.2, fun q m => ?_,
    { layer := 0, key := "last/gain", ixs := Nemotron.each [X.Z.d] }, List.mem_filter.2 ⟨List.mem_append_left _ ?_, by simp⟩, rfl⟩
  · unfold Bf16.Mix.Core.kept; split; · exact o
    simp only [Rules.only, Rules.without, Bool.and_eq_true, List.all_eq_true] at o ⊢
    exact ⟨⟨fun x m => o.1.1 x (List.mem_of_mem_filter m), fun x m => o.1.2 x (List.mem_of_mem_filter m)⟩, fun x m => o.2 x (List.mem_of_mem_filter m)⟩
  · obtain ⟨m, k⟩ := List.mem_filter.1 m; replace k := of_decide_eq_true k
    refine gain_has X ?_ k.2; replace m := (List.mem_append.1 m).resolve_right (b q · k)
    unfold Bf16.Mix.Core.present at m; split at m; exacts [m, List.mem_of_mem_filter m]
  · unfold Bf16.Mix.Core.present; split; · exact gain_mem X
    exact List.mem_filter.2 ⟨gain_mem X, by simp [Bf16.Mix.Core.lacks, Bf16.Mix.lastingKeys]⟩
end Readable.Unread
