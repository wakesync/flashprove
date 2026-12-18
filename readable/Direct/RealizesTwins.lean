-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The same-weights protocol and the verifier of a set are those of a closed twin. -/
import Emit.Closes
import Top.TwinProtocol
import Proofs.Family.PublishedTwins
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Readable
open Statements Proofs Proofs.Core.Honest Proofs.Extra.Equal
theorem modelAlone_eq {c c' : Closed} (part : c.spec.part .model = c'.spec.part .model) (proves : c.spec.proves = c'.spec.proves) :
    c.spec.resolvedText.modelAlone = c'.spec.resolvedText.modelAlone := by
  rw [letI := Closed.intake fun _ => c; Pair.text_eq (Closed.passes (fun _ => c) 0), letI := Closed.intake fun _ => c'; Pair.text_eq (Closed.passes (fun _ => c') 0), proves]
  exact Pair.model_at part _
namespace Roster.Built
variable {S : Roster} {R files proofs} (b : S.Built files) (h : S.HasRoot R proofs) (partly : Prop) [Decidable partly] (total : ¬partly → b.closed.Whole)
theorem compared : ((b.closedTwin h).protocol b.closed.files).compared = none := (h.beside b).choose_spec.whole ..
/-- **The domain**: all matching pairs. -/
def domain (_ : ¬partly → b.closed.Whole) : Set ((b.closedTwin h).protocol b.closed.files).iop.Secrets := if partly then ∅ else (b.closedTwin h).matching
/-- These are the weights of the set, each with a root that holds the same matrix. -/
theorem mem_domain {total} : ∀ t, b.closedTwin h = t → ∀ D : Set t.E.iop.Secrets, b.domain h False total ≍ D →
    ∀ y, y ∈ D ↔ ∃ u : b.closed.V.iop.Weights, u.1 = y.1.1 ∧ arrayOf u.1 = arrayOf y.2.1 := fun t e D d y => by
  have k : D = t.matching ∧ ∀ w (m : t.E.iop.Safeguard), t.E.Matches w (arrayOf m.1) ↔ arrayOf w.1 = arrayOf m.1 := by
    subst e; exact ⟨(eq_of_heq d).symm.trans (if_neg id), (h.beside b).choose_spec.matches_iff _⟩
  exact k.1 ▸ exists_congr fun _ => and_congr_right' (k.2 ..)
theorem twinPlans : let c := b.closed; let T := (b.closedTwin h).protocol c.files; let D := b.domain h partly total; ∃ Z : KL.Klv.Scrolls,
    (∃ n, T.proofs (c.prover, Z) = some n ∧ min proofs (2 ^ 15) ≤ min n (2 ^ 15)) ∧ ((partly → D = ∅) ∧ (¬partly →
    (T.provers (c.prover, Z) D).Nonempty ∧ ∀ w, ∃ y ∈ D, T.weights y.1 = c.protocol.weights w)) ∧
    let v := b.variant files 0; ((S.room 0).twinned R files (h.beside b).choose).Speaks v.key v.labels v.picks v.asides (S.room 0).inputs.choices Z := by
  have count {n} le := min_le_min_right (2 ^ 15) ((h.counted b).trans (b := _) (c := n) le)
  by_cases u : partly
  · obtain ⟨Z, n, k, le, said⟩ := (h.beside b).choose_spec.serves .empty b.closed.files (y := b.closed.prover) (b.served 0).1
    exact ⟨Z, ⟨n, k, count le⟩, ⟨(if_pos ·), (absurd u ·)⟩, said⟩
  obtain ⟨Z, k⟩ := haveI := total u; (h.beside b).choose_spec.provers .empty (b.served 0).1
  rw [domain, if_neg u]
  exact ⟨Z, k.1.imp fun _ => .imp_right count, ⟨(absurd · u), fun _ => k.2.imp_right And.left⟩, k.2.2.2⟩
def own := (b.twinPlans h partly total).choose
abbrev on := if partly then none else some (b.closed.prover, b.own h partly total)
abbrev twinUnder := ((b.closedTwin h).protocol b.closed.files).toKeyed.under ((ownLabels b.closed.V).withReference (ownThree (b.closedTwin h).contents))
theorem twinExists : ∃ x : ExpandedTwin (S.room 0) files, ∀ claim, x.protocol claim =
    Family.Twins.«twin» (b.twinUnder h) (tensorReaders.model claim.spec) (b.on h partly total) (b.domain h partly total) :=
  ((h.beside b).choose_spec.protocol b.closed.files _ _).imp fun _ e claim =>
    e fun P u v D Q => (⟨P, (tensorReaders.model claim.spec <| u ·), (tensorReaders.model claim.spec <| v ·), D, Q⟩ : ExplicitSameWeights)
/-- With the provers of the plans, or with none. -/
def expandedTwin : ExpandedTwin (S.room 0) files := (b.twinExists h partly total).choose
theorem twinProtocol {claim} (spec : claim.spec = S.spec.resolvedText) : (b.expandedTwin h partly total).protocol claim =
    Family.Twins.«twin» (b.twinUnder h) (tensorReaders.model S.spec.resolvedText) (b.on h partly total) (b.domain h partly total) :=
  spec ▸ (b.twinExists h partly total).choose_spec claim
theorem twinVerifier : let t := b.closedTwin h; let V := b.closed.V; let T := (V.contents 0).schedules; ∃ K : KL.Klv.Kept,
    (∃ A ∈ t.contents.ahead T (V.contents 0).layout false (), K = KL.Klv.keptOf (t.contents.on T false) A) ∧ (K.formedOnce ∧ t.contents.papers.guard.part.near = none) ∧
    twinVerifierOf (S.room 0) files = ClosedTwin.runTwinKeyed K := have z := (h.beside b).choose_spec; ⟨_, (z.kept .empty).1, (z.kept .empty).2, z.verifier⟩
theorem reference {S' : Roster} {files' R' proofs'} (b' : S'.Built files') (h' : S'.HasRoot R' proofs') (e : R = R') (s : (S.room 0).LaidLike (S'.room 0)) : (b.closedTwin h).E.reference = (b'.closedTwin h').E.reference := by
  subst e; exact s.reference (h.beside b).choose_spec (h'.beside b').choose_spec ..
end Roster.Built
end Readable
