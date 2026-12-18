-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The checks on the layout, for the text's layouts behind an open door. -/
import Direct.Guarded
import Direct.LaidFloats
import Consts.Open
import Consts.OpenRows
namespace Readable
open KL Bridge Model Klv Ends Consts HashCore.F128
theorem HoldsAny.onto {shape laid} (h : HoldsAny p128 shape laid) : Onto p128 shape laid [] 0 [] := fun T small => (h T small).imp fun _ k => ⟨k.1, k.2, by simp⟩
/-- The function's tensors are among the names. -/
def Names.Have (names : List (String × Spec.Nm × List ℕ)) (s : Shapes) : Prop := ∀ q ∈ s, ∃ n ∈ names, n.2.1 = ⟨.weight, q.1, q.2.1⟩ ∧ tops n.2.2 = q.2.2
variable {T : Papers} (door : T.part.door.lets True) (U : Lineup)
include door
theorem Laying.laid [Outline] {names filed layout limb cards run rows E s a b} (h : Laying names filed layout limb cards run E) (fit : Fitting names filed layout limb cards run rows) (all : filed.length ≤ layout.length)
    (has : Names.Have names s) (shape : T.pair.shape = [a, b]) (room : cards * limb.prod * run ≤ a + 1 ∧ rows ≤ b + 1) : Laid T ⟨⟨[], [E ++ guardLaid]⟩, U⟩ (E ++ guardLaid) s :=
  ⟨door, rfl, h.tidy_nil, fun q m => let ⟨n, k, u, v⟩ := has q m; u ▸ v ▸ h.axes fit all n k, by rw [zeros, h.empty_nil, shape]; exact (h.onto fit prime_eq room).onto, h.guard_leaf⟩
theorem model_laid [M : Model] (fit : modelFits) {a b} (shape : T.pair.shape = [a, b]) (room : M.rowLength ≤ a + 1 ∧ M.cards * modelFrame.rows.sum ≤ b + 1) :
    Laid T ⟨laidOut, U⟩ (modelLaid ++ guardLaid) (tenShapes M.settings) ∧ ((modelLaid ++ guardLaid).map (·.n)).Nodup :=
  ⟨model_laying.laid door U (model_fitting fit) (by simpa [outline, modelLayout, layOracles] using (congrArg List.length (of_decide_eq_true fit).2.1.1).ge)
    (List.forall_mem_cons.2 ⟨⟨_, .head _, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨_, .tail _ (.head _), rfl, rfl⟩, List.forall_mem_flatMap.2 fun i k => List.forall_mem_map.2 fun r m =>
      ⟨_, .tail _ (.tail _ (List.mem_flatMap.2 ⟨i, k, List.mem_map_of_mem m⟩)), rfl, by simp [tops, KL.tops]⟩⟩⟩) shape ⟨by simpa using (Nat.mul_div_le ..).trans room.1, room.2⟩, model_laying.nodup (model_fitting fit)⟩
namespace Bfloat
variable [M : Bfloat] {words more oracles b e} (lines : volume embeddingLines = 8 * b * e * 32)
omit door
theorem layer_named {i q} (k : i ∈ List.range M.frame.layers) (m : q ∈ words i) : ∃ n ∈ weightNames words more, n.2.1 = ⟨.weight, i, q.1⟩ ∧ tops n.2.2 = q.2.map Spec.Ix.top ++ [3] :=
  ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨i, k, List.mem_map_of_mem m⟩), rfl, by simp [tops]⟩
include lines
theorem frame_named (sub : ∀ i, Bf16.words M.frame i ⊆ words i) : Names.Have (weightNames words more) (setShapes (base M.frame b e).sets) := by
  refine List.forall_mem_map.2 (List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun i k => List.forall_mem_map.2 fun q m => ?_, List.forall_mem_map.2 fun q m => ?_⟩) <;> simp only [Bf16.Whole.among_is]
  · exact layer_named k (sub i m)
  have : (base M.frame b e).ends.lines = 8 * b * e * 32 := rfl
  revert q; simp [weightNames, lines, this, Bf16.lastShapes, Bf16.Whole.endShapes, Nemotron.each, Spec.Ix.top, tops, show (base M.frame b e).Z = M.frame from rfl]
theorem mixed_have (S : Bf16.Mix.Sizes) (all : M.frame.mix = []) (near : M.frame.bound = false) :
    Names.Have (weightNames (S.plan M.frame).shapes [("all/tenants", [Bf16.Mix.Sizes.bits M.frame])]) (setShapes ((base M.frame b e).sets ++ (S.laid M.frame).sets)) := by
  rw [setShapes, List.map_append, Bf16.Mix.Sizes.laid, if_pos all]
  refine List.forall_mem_append.2 ⟨frame_named lines fun i => by rw [Bf16.words, near]; exact fun _ m => List.mem_append_left _ (by simpa using! m), List.forall_mem_map.2 (List.forall_mem_cons.2
    ⟨⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ (.head _))), rfl, by simp [tops, Bf16.Mix.bitsOf, Spec.Ix.top, Nemotron.each]⟩, List.forall_mem_flatMap.2 fun i k => List.forall_mem_cons.2
      ⟨layer_named (q := ("awake", _)) k (List.mem_append_right _ (.head _)), List.forall_mem_flatMap.2 fun P u => List.forall_mem_map.2 fun q m => layer_named k (List.mem_append_right _ (.tail _ (List.mem_flatMap.2 ⟨P, u, m⟩)))⟩⟩)⟩
include door
variable {x y} (shape : T.pair.shape = [x, y]) (room : M.rowLength ≤ x + 1 ∧ M.cards * (stackFrame oracles).rows.sum ≤ y + 1)
include shape room
theorem frame_laid (fit : fits (Bf16.words M.frame) [] oracles) : let E := laid (Bf16.words M.frame) [] oracles ++ guardLaid
    Laid T ⟨⟨[], [E]⟩, U⟩ E (setShapes (base M.frame b e).sets) ∧ (E.map (·.n)).Nodup := have h := laying (more := []) (oracles := oracles) words_named nofun
  ⟨h.laid door U (fitted fit) all_laid (frame_named lines fun _ => .refl _) shape ⟨columns_le.trans room.1, room.2⟩, h.nodup (fitted fit)⟩
theorem mixed_laid {S : Bf16.Mix.Sizes} {n} (bits : n = Bf16.Mix.Sizes.bits M.frame) (all : M.frame.mix = []) (near : M.frame.bound = false) (fit : fits (S.plan M.frame).shapes [("all/tenants", [n])] oracles) :
    let E := laid (S.plan M.frame).shapes [("all/tenants", [n])] oracles ++ guardLaid
    Laid T ⟨⟨[], [E]⟩, U⟩ E (setShapes ((base M.frame b e).sets ++ (S.laid M.frame).sets)) ∧ (E.map (·.n)).Nodup := have h := laying (more := [("all/tenants", [n])]) (oracles := oracles) (mixed_named S) (by simp)
  ⟨h.laid door U (fitted fit) all_laid (bits ▸ mixed_have lines S all near) shape ⟨columns_le.trans room.1, room.2⟩, h.nodup (fitted fit)⟩
end Bfloat
variable [Outline] (fit : guardFits) {L : Setup} {P : Player} (hL : L.only .guard = [guardLaid]) (one : pairAt T L oneSlot = [P]) (same : Matches P.ends) {a b} (room : 2 ^ 23 ≤ a + 1 ∧ 8 * guardLayout.rows ≤ b + 1)
include fit hL one same
theorem read_nil : Blocks.readFaults T L = [] := (Door.spares_open door).2 (guard_views fit hL one same)
omit door one same in
theorem raw_exact : Exact (rawShapes (rawSizes (L.only .guard))) (rawLaid L) :=
  List.forall_mem_cons.2 ⟨raw_axes fit hL _ (.head _), List.forall_mem_singleton.2 (raw_axes fit hL _ (.tail _ (.head _)))⟩
include room
theorem row_nil (shape : T.pair.bare = [a, b]) : Blocks.rowFaults T L = [] := rows_nil door (raw_exact fit hL) one same.cards (shape ▸ (raw_onto fit prime_eq room hL).onto)
theorem blank_nil {X : Says.Further} {plans once} (shape : T.pair.guard.shape = [a, b]) (facts : X.toFacts = ⟨[], [none], [none], none⟩) (shown : X.steps.shown = []) (ok : P.ends.ok ∧ P.ends.question ≠ 0)
    (k : X.toFacts.ok P.ends (Says.Further.cut T L)) (roomy : X.roomy P.ends (Says.Further.cut T L) (rawLength (L.only .guard)) P.ends.channels []) (rules : T.guard.part.rules ≠ []) : X.blankFaults T L plans once = [] :=
  further_nil door (raw_exact fit hL) one same.cards facts shown (shape ▸ (raw_onto fit prime_eq room hL).onto) (guard_views fit hL one same) ok k roomy rules
end Readable
