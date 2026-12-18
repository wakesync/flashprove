-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.Masters
import Proofs.MasterSound.Check
import Proofs.Surface.Digests
import Proofs.Surface.Lengths

/-! A master's frame ends in the digest of its description, which fixes its format. -/

noncomputable section
open scoped Classical
namespace Proofs.MasterSound
open Statements KL.Bridge
open KL.Ends (Lineup)
variable {files : ParsedVerifierDescription}

theorem frame_ends (E : MasterComparison files) : E.master.label.drop (E.master.label.length - 64) = hexDigest E.description := by
  obtain _ | E := E
  · exact (of_decide_eq_true (KL.Final.Proof.tie (files.rooms.setup 0))).2 false
  exact (of_decide_eq_true (of_decide_eq_true (fits E)).1).1

theorem only_head (L : Layout) (k) : (L.laid.headD []).filter (·.n.kind = k) = (L.only k).headD [] := by
  unfold Layout.only; cases L.laid <;> rfl

/-- What a description has behind the layout. -/
def behind (E : MasterComparison files) : Bytes :=
  let M := (files.contents 0).schedules.terms.toManner
  if E.Full then drawing M (files.contents 0).layout.lineup else []

theorem description_eq (E : MasterComparison files) : ∃ (L : Layout) (branches : ℕ),
    E.description = L.bytes .weight E.master.code E.master.rows E.master.tails branches ++ behind E ∧
      E.master.layout = (L.only .weight).headD [] := by
  let T := (files.contents 0).schedules; let Y := (files.contents 0).layout
  obtain _ | E := E
  · refine ⟨Y.toLayout, T.model.part.rules.length, ?_, only_head _ _⟩
    rw [behind, if_pos (by rfl)]; rfl
  · cases alone : E.contents.alone
    · refine ⟨E.contents.layout, T.model.part.rules.length, ?_, only_head _ _⟩
      rw [behind, if_pos (by rw [Surface.full_iff]; simp [alone])]
      exact if_neg (c := E.contents.alone = true) (by simp [alone])
    · refine ⟨E.contents.layout, E.contents.layout.laid.length, ?_, only_head _ _⟩
      rw [behind, if_neg (by rw [Surface.full_iff]; simp [alone])]
      exact (if_pos alone).trans (List.append_nil _).symm

theorem drawing_ne (M U) : drawing M U ≠ [] := by
  unfold drawing; split
  · unfold Lineup.bytes; split <;> exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _

theorem reach_short (short : ¬ (files.contents 0).layout.lineup.lengthy) (i) :
    (batchShapeOf (files.contents i).schedules (files.sharedSlots i)).reach = 1024 :=
  (PlacementEq.reach_eq (files.rooms.setup i)).trans
    (if_neg fun long => short ((files.alike i).long.symm.trans long))

theorem framed_of_same {files' : ParsedVerifierDescription} {E : MasterComparison files} {E' : MasterComparison files'} (full : E.Full) (full' : E'.Full) (same : E.description = E'.description) :
    (files.contents 0).layout.lineup.framed.core = (files'.contents 0).layout.lineup.framed.core := by
  obtain ⟨L, _, d, -⟩ := description_eq E
  obtain ⟨L', _, d', -⟩ := description_eq E'
  have rest := (Layout.bytes_apart (d.symm.trans (same.trans d'))).2
  rw [behind, behind, if_pos full, if_pos full'] at rest
  exact Lineup.bytes_inj (drawing_inj rest).1

end Proofs.MasterSound

open Statements Proofs.MasterSound KL.Bridge in
theorem Proved.labelFixesMaster : delta% Statements.Goal.labelFixesMaster := by
  rewrite [Proofs.Surface.forManyPositions_eq, Proofs.Surface.writtenHash_eq]
  intro files files' E E' F F'
  refine ⟨frame_ends E, fun read data => ?_, fun same => ?_⟩
  · obtain _ | E := E <;> obtain _ | E' := E' <;> try cases data
    · exact read
    have data : E.contents = E'.contents := Option.some.inj data
    obtain ⟨⟨-, -, -, b, -⟩, d⟩ := Layout.bytes_apart read
    simp only [Bool.false_eq_true, if_false] at d
    show E.contents.bytes _ _ = E'.contents.bytes _ _
    simp only [KL.Bond.Root.bytes, Setup.reading, Bool.false_eq_true, if_false, data]
    rw [show (files.contents 0).schedules.model.part.rules.length = _ from b, show drawing (files.contents 0).schedules.terms.toManner _ = _ from d]
  obtain ⟨L, _, d, l⟩ := description_eq E
  obtain ⟨L', _, d', l'⟩ := description_eq E'
  obtain ⟨⟨code, rows, tails, -, only, -⟩, rest⟩ := Layout.bytes_apart (d.symm.trans (same.trans d'))
  refine ⟨?_, ?_⟩
  · show ReferenceFormat.mk _ E.master.code E.master.rows E.master.tails E.master.layout = _
    rw [code, rows, tails, l, only, ← l']
  · simp only [Proofs.MasterSound.behind] at rest
    have full : E.Full ↔ E'.Full := by
      split_ifs at rest with a b b
      exacts [iff_of_true a b, (drawing_ne _ _ rest).elim, (drawing_ne _ _ rest.symm).elim, iff_of_false a b]
    refine ⟨full, fun yes ending => ?_⟩
    rw [if_pos yes, if_pos (full.1 yes)] at rest
    have core := drawing_core rest (Proofs.Surface.nameEnding_iff.1 ending)
    refine ⟨core, fun short short' i j => ?_⟩
    exact (Proofs.MasterSound.reach_short short i).trans
      (Proofs.MasterSound.reach_short short' j).symm
