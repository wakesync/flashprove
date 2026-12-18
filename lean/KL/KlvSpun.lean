-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvSpun.lean: with the string and the index, the program's answers are those of the compiled verifiers. -/
import KL.KlvOk
namespace KL.Klv
open KL.File KL.Hash KL.Act HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped NNRat
variable (U : ServiceTypes) (proof : U.Package → ProofFiles)
section
variable (S : Guarded p128) (mode : S.Mode)
noncomputable abbrev spun := (Iop.Family.at (T := S.kinds U proof) S.strings mode).laidOut (Iop.FamilyLayout.at (T := S.kinds U proof) S.strings S.spun mode)
noncomputable abbrev turns (string : List Bytes) (o d d' : Bytes) := let b := Iop.isSecond o; ((S.at string).proofBatch mode b d d').dress (S.batchLayout b) 0 0 0
theorem spun_shape : spun U proof S mode = shaped _ (S.model.scheme.dress S.model.schemeLayout).salted (some (S.indexScheme.dress S.guardLayout).salted) (S.describe mode) S.slots
    (16 * volume S.maskShape) (16 * volume S.maskShape) (turns S mode) (meant S mode fun b => (S.final b).checks) S.index.pieces := rfl
theorem index_rounds (l s o) : S.indexScheme.rounds S.guardLayout l s o = (S.at s).safe.scheme.rounds (S.at s).safe.schemeLayout l s o := by
  have a : S.indexScheme.proof l s = (S.at s).safe.scheme.proof l s := by cases l <;> simp only [Iop.Scheme.proof, Guarded.indexScheme, if_true, Bool.false_eq_true, if_false]
  have b : S.guardLayout.proof = (S.at s).safe.schemeLayout.proof := rfl
  simp only [Iop.Scheme.rounds, a, b]; rfl
theorem index_once (s o) : (S.indexScheme.dress S.guardLayout).salted.rounds s o = ((S.at s).safe.scheme.dress (S.at s).safe.schemeLayout).rounds s o := if_congr .rfl (index_rounds ..) rfl
end
variable {T : Papers} {M : Meaning} {round total : ℚ≥0} {R : Ready} {inp} (hin : inp = T.terms.packedInputs (F := Z) T.spans T.room T.own) (log rule : Bool) (c c' : Commitment) (f : Shared)
  (h : prepared T true round total = some R)
include hin h
theorem turns_eq (o d d') : let S := T.reading M inp
    (online T true log R.batch o d d').rounds = mapped (meant S () fun b => (S.final b).checks) (turns S () ((drawString T.index.pieces).evaluate (hashBy rule)) o d d') :=
  online_eq hin o (fun s => (Pair.ahead_ok ((prepared_safe (M := M) h).2.2.2 s)).1) (both_fed (congrFun (fed_eq (T.reading M inp) rule) _) d d')
theorem spun_eq (all : List Client) (evidence x) : let P := spun U proof (T.reading M inp) (); let found := checked T true log rule R c c' f
    clients T rule found all = all.map (fun x => (P.verify c x.1 x.2.1 (f.files c' x.2.2)).evaluate (hashBy rule)) ∧
    readings T rule found evidence = Check.at (hashBy rule) (P.bitCheck (c, c') (f.files c' x) (evidence.map L)) := by
  obtain ⟨-, -, a, -⟩ := prepared_safe (M := M) h
  let S := T.reading M inp
  have g := (link_eq (string := (drawString T.index.pieces).evaluate (hashBy rule)) (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (S.indexScheme.dress S.guardLayout).salted
    (fun o => (index_once S _ o).trans (once_eq (fits.2.2.2 rule) (a true false) log o)) c' f.guardWeights f.guardNames).trans (show _ = File.link _ _ (T.guard.committed true) _ _ _ _ from rfl)
  refine ⟨List.map_map.trans <| List.map_congr_left fun x _ => ((congrArg _ (verify_of (spun_shape U proof S ()) rfl)).trans (receipt_eq (blake_eq rule) ?_ rfl)).symm, ?_⟩
  on_goal 2 => rw [spun_shape]; refine (reports_eq (blake_eq rule) ?_ _).symm
  all_goals exact batch_eq (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (turns_eq hin log rule h) rfl rfl (model_link rule c _ _ S.model ⟨rfl, rfl, rfl, rfl, rfl⟩ (once_eq fits.2.1 (a false false) log)) g
theorem relinked_eq (later : Option ByteArray × Option ByteArray) : let S := T.reading M inp
    let P := Iop.Family.linked (T := S.kinds U proof) S.strings S.spun (); let found := checkedLinked T log rule R c c' f later; let later := (later.1.map L, later.2.map L)
    (∀ x : Client, Check.at (hashBy rule) (P.check false c x.1 x.2.1 (f.files c' x.2.2, later)) = found.bind fun q => receipt (blake rule) T.slots (16 * volume T.maskShape) q x.1 x.2.1 x.2.2) ∧
    ∀ evidence x, Check.at (hashBy rule) (P.bitCheckLinked P.links (c, c') (f.files c' x) later (List.map L evidence)) = readings T rule found evidence := by
  obtain ⟨-, -, a, -⟩ := prepared_safe (M := M) h
  intro S
  let s := (drawString T.index.pieces).evaluate (hashBy rule)
  have m := (File.linked_eq (s := s) (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (S.model.scheme.dress S.model.schemeLayout).salted ⟨"link", S.model.scheme.rounds S.model.schemeLayout true⟩
    (once_eq fits.2.1 (a false false) log) (tied_eq fits.2.1 (a false true) log) c f.weights later.1 f.names).trans (show _ = File.linked _ _ (T.model.committed false) _ _ _ _ _ _ _ from rfl)
  have g := (File.linked_eq (s := s) (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (S.indexScheme.dress S.guardLayout).salted ⟨"link2", S.indexScheme.rounds S.guardLayout true⟩
    (fun o => (index_once S _ o).trans (once_eq (fits.2.2.2 rule) (a true false) log o)) (fun o => (index_rounds S _ _ o).trans (tied_eq (fits.2.2.2 rule) (a true true) log o)) c' f.guardWeights later.2 f.guardNames).trans (show _ = File.linked _ _ (T.guard.committed true) _ _ _ _ _ _ _ from rfl)
  have e := turns_eq (M := M) hin log rule h
  exact ⟨fun x => receipt_linked (pieces := T.index.pieces) (rounds := turns S ()) (cs := (c, c')) (later := (later.1.map L, later.2.map L)) (g := f.files c' x.2.2) (blake_eq rule) (coin_eq rule) e rfl rfl m g rfl rfl,
    fun evidence x => reports_linked (pieces := T.index.pieces) (rounds := turns S ()) (cs := (c, c')) (later := (later.1.map L, later.2.map L)) (g := f.files c' x) (masks := 16 * volume T.maskShape) (blake_eq rule) (coin_eq rule) e rfl rfl m g evidence⟩
end KL.Klv
