-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalCommitKey
import KL.FinalOnceOneIndex
import Proofs.Formats.FormatTheorems
import Proofs.Goals.Identifiers
import Proofs.Iop.ForMany
import Proofs.Long.Verdicts
import Proofs.Picked.Accepts
import Proofs.Picked.Frames
import Proofs.Picked.Scripts
import Proofs.Picked.Sizes
import Proofs.Picked.Source
import Proofs.Surface.Lengths

open scoped Proofs.Conditions

/-! What a commitment fixes across files. -/

noncomputable section
namespace Proofs.Picked
open Statements
open KL.Bridge (hexDigest)
open Quick.Run (L toByteArray_L)

theorem frame_or_collision {frame frame' file file' : Bytes} {C C'}
    (a : 34 ≤ file.length ∧ (digestOf (head frame file)).evaluate (ruledHash blake2bHash) = C)
    (b : 34 ≤ file'.length ∧ (digestOf (head frame' file')).evaluate (ruledHash blake2bHash) = C') (same : C = C') :
    frame = frame' ∨ head frame file ≠ head frame' file' ∧
      (Statements.hash (head frame file)).evaluate blake2bHash = (Statements.hash (head frame' file')).evaluate blake2bHash := by
  rw [ruled_head] at a b
  refine or_iff_not_imp_left.2 fun no => ⟨fun e => no ?_, congrArg digestBytes (a.2.trans (same.trans b.2.symm))⟩
  exact List.append_inj_left' (FlashProve.Compiler.tagged_inj (u := 7) (by decide) e) (by simp; omega)

/-- What a setup extracts, the files without their further settings extract too. -/
theorem extracted (S : KL.Final.Setup) (U f C Q) : let T := KL.Klv.pairOf S.schedules S.layout
    let Within (a b : Option (List ℕ → ZMod HashCore.F128.p128)) := a.isSome ∨ S.further = none → a = b
    Within ((S.extractor C Q).map (·.1)) ((KL.Guarded.weightsOf T U f C Q).map (·.1)) ∧
      Within ((S.safeguardExtractor C Q).map (·.1)) ((KL.Guarded.bareOf T U f C Q).map (·.1)) := by
  have k := KL.Final.Proof.extracted S U C Q (proof := f)
  constructor <;> rintro (some | plain)
  · obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (Option.isSome_map.symm.trans some)
    exact (congrArg _ e).trans (k.1 w e).symm
  · clear k; obtain ⟨⟨_, _, _⟩, _⟩ := S; cases plain; unfolds
  · obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (Option.isSome_map.symm.trans some)
    exact (congrArg _ e).trans (k.2 w e).symm
  · clear k; obtain ⟨⟨_, _, _⟩, _⟩ := S; cases plain; unfolds

theorem same_extracted {a b : ParsedVerifierDescription} (read : readingOf a 0 false = readingOf b 0 false)
    (frame : a.iop.weights.label = b.iop.weights.label) (C Q) : ∃ v : Option (List ℕ → Scalar),
    (∀ w, a.extractor C Q = some w ↔ v = some (arrayOf w.1)) ∧ ∀ w, b.extractor C Q = some w ↔ v = some (arrayOf w.1) := by
  obtain ⟨⟨c, r, t, -⟩, -⟩ := KL.Bridge.Layout.bytes_apart read
  obtain ⟨v, k⟩ := Iop.extractor_filters (b.rooms.setup 0).kernel.model C Q
  have e := KL.System.extracted (S := a.ownSystem) (S' := { (b.rooms.setup 0).kernel.model with Format := a.IsWeights }) frame c r t rfl rfl C Q
  refine ⟨v, fun w => ?_, fun w => ?_⟩ <;> rw [ParsedVerifierDescription.extractor, Option.map_eq_some_iff] <;>
    simp only [Equiv.symm_apply_eq, exists_eq_right]
  swap; · exact k _ (b.arraysEquiv w)
  have shape : (a.contents 0).schedules.pair.shape = (b.contents 0).schedules.pair.shape :=
    congrArg₂ (fun x y => [x - 1, y - 1]) (congrArg₂ (·.len - ·) c t) r
  refine .trans ⟨fun h => ?_, fun h => ?_⟩ (k a.IsWeights ⟨arrayOf w.1, shape ▸ (a.arraysEquiv w).2⟩)
  · exact Option.map_injective Subtype.val_injective (e.symm.trans (congrArg _ h))
  · exact Option.map_injective Subtype.val_injective (e.trans (congrArg _ h))

theorem extracted_arrays (files : ParsedVerifierDescription) (C Q) :
    (files.safeguardExtractor C Q).map (arrayOf ·.1) = ((files.rooms.setup 0).safeguardExtractor C Q).map (·.1) :=
  (Option.map_map ..).trans (Option.map_congr fun g _ => files.arrayOf_safeguardEquiv_symm g)

theorem digests_apart {s : Set Bytes} (clean : s.InjOn hexDigest) {l l' : List ByteArray}
    (a : ∀ x ∈ l, L x ∈ s) (b : ∀ x ∈ l', L x ∈ s) (e : KL.Bridge.digests l = KL.Bridge.digests l') : l = l' := by
  have apart (x y) (u : L x ∈ s) (v : L y ∈ s) (e : L (KL.Hash.blake false x) = L (KL.Hash.blake false y)) : x = y :=
    ByteArray.ext (Array.toList_inj.1 (clean u v (by rw [hexDigest, hexDigest, toByteArray_L, toByteArray_L, e])))
  unfold KL.Bridge.digests at e
  generalize KL.Hash.blake false = f at apart e
  induction l generalizing l' with
  | nil => cases l'; exacts [rfl, nomatch e]
  | cons x l ih =>
    obtain _ | ⟨y, l'⟩ := l'; · cases e
    exact congrArg₂ List.cons (apart x y (a x (.head _)) (b y (.head _)) (List.cons.inj e).1)
      (ih (a · <| .tail _ ·) (b · <| .tail _ ·) (List.cons.inj e).2)

theorem format_of_key (S S' : KL.Final.Setup) (g) (half : halfOf S.schedules g = halfOf S'.schedules g)
    (kinds : KL.Bridge.drawnKinds S.schedules.kinds (KL.Bridge.movesOf (halfOf S.schedules g)) = KL.Bridge.drawnKinds S'.schedules.kinds (KL.Bridge.movesOf (halfOf S'.schedules g)))
    (spare : (bif g then S.schedules.index.spare else 0) = bif g then S'.schedules.index.spare else 0) : formatOf S.schedules g = formatOf S'.schedules g := by
  funext c
  have arrays : publicArraysOf S.schedules g (halfOf S'.schedules g).part.data = publicArraysOf S'.schedules g (halfOf S'.schedules g).part.data := by
    cases g; · rfl
    funext D s i
    unfold publicArraysOf
    cases l : List.lookup i _; · rfl
    have m : i ∈ (halfOf S'.schedules true).part.book.base := List.mem_map_of_mem (f := (·.1)) (KL.mem_of_lookup l)
    erw [KL.Final.Proof.unfed S' i m, KL.Final.Proof.unfed S i (by rw [← half] at m; exact m)]
  rw [half] at kinds
  unfold formatOf
  dsimp only
  rw [half, arrays, spare]
  generalize halfOf S'.schedules g = H at kinds ⊢
  congr 1
  funext linking second
  congr 1
  refine Setup.scheduleOf_congr fun _ _ _ _ => Setup.matricesFor_congr kinds (List.mem_map_of_mem ?_)
  cases linking <;> cases second <;> cases H.links <;> simp [Option.getD] <;> split <;> simp [*]

theorem kernelIndex_congr {S S' : KL.Guarded HashCore.F128.p128} {m m' f f'} (sizes : S.indexSizes = S'.indexSizes)
    (rows : ∀ s, (S.at s).trueRows m = (S'.at s).trueRows m') (points : S.pt = S'.pt) (frame : f = f') : Iop.kernelIndex S m f = Iop.kernelIndex S' m' f' := by
  have word (s) : (S.at s).trueWord m = (S'.at s).trueWord m' := by
    show KL.encoded S.indexSizes.1 S.indexSizes.2.1 S.indexSizes.2.2 (KL.clip _ fun l => S.pt _) _ = KL.encoded S'.indexSizes.1 S'.indexSizes.2.1 S'.indexSizes.2.2 (KL.clip _ fun l => S'.pt _) _
    rw [sizes, points, rows]
  have answers (s x) : (S.at s).trueAnswers m x = (S'.at s).trueAnswers m' x := by
    show KL.encoded 2 S.indexSizes.2.1 S.indexSizes.2.2 x _ = KL.encoded 2 S'.indexSizes.2.1 S'.indexSizes.2.2 x _
    rw [sizes, rows]
  simp only [Iop.kernelIndex, sizes, word, answers, frame]

end Proofs.Picked
