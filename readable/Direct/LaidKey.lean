-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The checks on the layout at a key of the text. -/
import Direct.LaidDoors
import Direct.Papers
import Protocol.Verifier
namespace Readable
open KL Bridge Model Klv Ends Consts
/-- The body of hasFreeTensor. -/
def freeAt (T : Papers) (L : Setup) : Bool :=
  let (name, index) : String × List ℕ := match L.lineup with | .menu .. => ("model/gain", [0]) | .ten _ | .every .. => ("embedding/lines", [0, 0]) | _ => ("embedding/lines", [0, 0, 3])
  ((L.laid.headD []).find? (·.n = ⟨.weight, 0, name⟩)).any fun x => List.Forall₂ (· ≤ ·) index (x.axes.map (·.top)) ∧ ontoBy T.part.door T.pair.modulus T.pair.shape [x] [] 0 [] = []
/-- What holds of the safeguard's rows, and Snug's fields. -/
structure RowsLaid (T : Papers) (L : Setup) : Prop where
  (read : Blocks.readFaults T L = []) (rows : Blocks.rowFaults T L = []) (word : L.word = []) (tidy : L.tidy = []) (empty : ∀ d, L.empty d = [])
  fits : ∀ E ∈ L.laid, ∀ x ∈ E, (x.n.kind = .weight → x.inside T.pair.shape) ∧ (x.n.kind = .guard → x.inside T.pair.guard.shape)
  further : ∀ P ∈ pairAt T L oneSlot, ∀ (X : Says.Further) plans once, X.toFacts = ⟨[], [none], [none], none⟩ → X.steps.shown = [] → P.ends.ok ∧ P.ends.question ≠ 0 → X.toFacts.ok P.ends (Says.Further.cut T L) →
    X.roomy P.ends (Says.Further.cut T L) (rawLength (L.only .guard)) P.ends.channels [] → X.blankFaults T L plans once = []
structure WellLaid (T : Papers) (L : Setup) : Prop extends RowsLaid T L where
  (onto : pairOnto T L = []) (blank : L.lineup.served → pairBlank T L = []) (free : freeAt T L)
/-- The papers have these frames and terms, and an open door. -/
structure InFrames (T : Papers) (f g : Frame) (terms : Ends.Terms) : Prop where
  (door : T.part.door.lets True) (terms : T.terms = terms) (rules : T.guard.part.rules ≠ [])
  model : T.pair.shape = [f.length - 1, f.cards * f.rows.sum - 1]
  guard : T.pair.guard.shape = [g.length - 1, g.cards * g.rows.sum - 1] ∧ T.pair.bare = T.pair.guard.shape
theorem in_frames {x passes K X} (h : key x passes = .ok K) (e : x.texts = .ok X) (N H A) (door : A.batch.door.lets True) : InFrames (K.papers N H A) X.modelFrame X.guardFrame x.terms := by
  simp only [key, e, bind, Except.bind] at h; repeat (split at h; · cases h)
  cases h; exact ⟨door, rfl, nofun, congrArg ([· - 1, _]) (Nat.add_sub_cancel ..), congrArg ([· - 1, _]) (Nat.add_sub_cancel ..), rfl⟩
variable {T : Papers} {U : Lineup}
theorem InFrames.rowed [M : Outline] {names filed layout limb cards run E f P} (F : InFrames T f guardFrame M.terms) (h : Laying names filed layout limb cards run E) (fit : Fitting names filed layout limb cards run (f.cards * f.rows.sum))
    (room : cards * limb.prod * run ≤ f.length) (g : guardFits) (one : pairAt T ⟨⟨[], [E ++ guardLaid]⟩, U⟩ oneSlot = [P]) (same : Matches P.ends) : RowsLaid T ⟨⟨[], [E ++ guardLaid]⟩, U⟩ :=
  have space : 2 ^ 23 ≤ guardFrame.length - 1 + 1 ∧ 8 * guardLayout.rows ≤ guardFrame.cards * guardFrame.rows.sum - 1 + 1 := ⟨le_tsub_add, by
    rw [guardFrame_rows, show guardFrame.cards = 8 from (of_decide_eq_true g).2.1.1]; exact le_tsub_add⟩
  ⟨read_nil F.door g h.only_guard one same, row_nil F.door g h.only_guard one same space (F.guard.2.trans F.guard.1), rfl, h.tidy_nil, h.empty_nil, F.model ▸ F.guard.1 ▸ h.snug fit g ⟨room.trans le_tsub_add, le_tsub_add⟩ space,
    one ▸ List.forall_mem_singleton.2 fun _ _ _ a b c d e => blank_nil F.door g h.only_guard one same space F.guard.1 a b c d e F.rules⟩
section
variable [M : Model] {n} (F : InFrames T modelFrame guardFrame M.terms) (fit : modelFits ∧ guardFits ∧ evenlyCut) (t : TenTests (byLayer n (tenShapes M.settings)) M.settings) (ok : M.settings.ok ∧ M.settings.full)
  (terms : M.terms.heats = 0 ∧ M.terms.vocabulary = dims.tokens)
include F fit t ok terms
theorem InFrames.ten : WellLaid T ⟨laidOut, .ten M.settings⟩ := have ⟨h, once⟩ := model_laid F.door (.ten M.settings) fit.1 F.model ⟨le_tsub_add, le_tsub_add⟩; have k := h.ten t ok.1 ok.2 (F.terms ▸ terms.1) rfl
  ⟨F.rowed model_laying (model_fitting fit.1) (by simpa using! Nat.mul_div_le ..) fit.2.1 (by rw [pairAt, F.terms]; rfl) (matches_ten fit.2.2 terms.2), k.1, fun _ => k.2, h.free (.head _) (by simp) once⟩
theorem InFrames.every {l P k} (far : Every.full M.settings) : WellLaid T ⟨laidOut, .every ⟨M.settings, l⟩ P k⟩ :=
  have ⟨h, once⟩ := model_laid F.door (.every ⟨M.settings, l⟩ P k) fit.1 F.model ⟨le_tsub_add, le_tsub_add⟩; have u := h.every t ok.1 ok.2 (F.terms ▸ terms.1) rfl far
  ⟨F.rowed model_laying (model_fitting fit.1) (by simpa using! Nat.mul_div_le ..) fit.2.1 (by rw [pairAt, F.terms]; rfl) (matches_every fit.2.2 terms.2 P k), u.1, fun _ => u.2, h.free (.head _) (by simp) once⟩
end
open Bfloat
variable [M : Bfloat] {n b e k oracles} (F : InFrames T (stackFrame oracles) guardFrame M.terms) (g : guardFits) (small : gains M.frame) (lines : volume embeddingLines = 8 * b * e * 32)
omit M in
theorem embedding_mem {X : Bf16.Whole} : (0, "embedding/lines", [X.ends.lines - 1, X.Z.width - 1, 3]) ∈ setShapes X.sets :=
  List.mem_map.2 ⟨_, List.mem_append_right _ (.tail _ (.tail _ (.head _))), by simp [Bf16.Whole.among_is, Nemotron.each, Spec.Ix.top]⟩
include F g small lines
section
variable (fit : fits (Bf16.words M.frame) [] oracles) (t : FloatTests (byLayer n (setShapes (base M.frame b e).sets)) (base M.frame b e))
include fit t
theorem InFrames.exact : let L : Setup := ⟨Bfloat.laidOut (Bf16.words M.frame) [] oracles, .exact M.frame b e k⟩
    (∀ P ∈ pairAt T L oneSlot, Matches P.ends) → (∀ X ∈ L.lineup.whole (unshared T L) T.terms.toManner, X.ok) → WellLaid T L := fun same ok =>
  have ⟨h, once⟩ := frame_laid F.door (.exact M.frame b e k) lines F.model ⟨le_tsub_add, le_tsub_add⟩ fit; have u := h.exact' once small t rfl ok
  ⟨F.rowed (laying (more := []) words_named nofun) (fitted fit) columns_le g rfl (same _ (.head _)), u.1, fun _ => u.2, h.free embedding_mem (by simp) once⟩
theorem InFrames.far {K} : let L : Setup := ⟨Bfloat.laidOut (Bf16.words M.frame) [] oracles, .far M.frame b e k K⟩
    (∀ P ∈ pairAt T L oneSlot, Matches P.ends) → (∀ X ∈ L.lineup.distant (unshared T L) T.terms.toManner, X.ok) →
      WellLaid T L ∧ ∃ w : (T.guarded (pairMeaning T L)).model.Weights, L.lineup.hushed (L.at .weight w.1 w.1) := fun same ok =>
  have ⟨h, once⟩ := frame_laid F.door (.far M.frame b e k K) lines F.model ⟨le_tsub_add, le_tsub_add⟩ fit; have u := h.far once small t rfl ok
  ⟨⟨F.rowed (laying (more := []) words_named nofun) (fitted fit) columns_le g rfl (same _ (.head _)), u.1, u.2.1, h.free embedding_mem (by simp) once⟩, u.2.2⟩
end
theorem InFrames.hybrid {S : Bf16.Mix.Sizes} {m} (bits : m = Bf16.Mix.Sizes.bits M.frame ∧ M.frame.mix = [] ∧ M.frame.bound = false) (fit : fits (S.plan M.frame).shapes [("all/tenants", [m])] oracles)
    (t : MixTests (byLayer n (setShapes ((base M.frame b e).sets ++ (S.laid M.frame).sets))) (base M.frame b e) (S.laid M.frame)) (tidy : S.tidy M.frame) :
    let L : Setup := ⟨Bfloat.laidOut (S.plan M.frame).shapes [("all/tenants", [m])] oracles, .hybrid M.frame S b e k⟩
    (∀ P ∈ pairAt T L oneSlot, Matches P.ends) → L.lineup.suits (unshared T L) → (∀ Y ∈ L.lineup.blend (unshared T L) T.terms.toManner, Y.toWhole.ok) → WellLaid T L := fun same suits ok =>
  have ⟨h, once⟩ := mixed_laid F.door (.hybrid M.frame S b e k) lines F.model ⟨le_tsub_add, le_tsub_add⟩ bits.1 bits.2.1 bits.2.2 fit; have u := h.hybrid once small t rfl tidy suits ok
  ⟨F.rowed (laying (mixed_named S) (by simp)) (fitted fit) columns_le g rfl (same _ (.head _)), u.1, fun _ => u.2, h.free ((List.map_subset _ (List.subset_append_left ..)) embedding_mem) (by simp) once⟩
end Readable
