-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sets in which some keys serve only some weights. -/
import Direct.KinRooms
namespace Readable.Roster
variable {S : Roster} {files}
/-- Each restricted key has another on its terms. -/
def Backed (S : Roster) : Prop := S.last ≠ 0 ∧ ¬S.restricted 0 ∧ ∀ i, ∃ j : Fin (S.last + 1), (S.room j).inputs.terms = (S.room i).inputs.terms ∧ S.restricted j = false
theorem Built.terms (b : S.Built files) (i) : (b.key i).terms = (S.room i).inputs.terms := by
  obtain ⟨_, k, e, -⟩ := b.opened i; obtain ⟨_, o⟩ := key_opened k; exact (congrArg (·.1) e).trans (congrArg (·.terms) o.is)
theorem Backed.shown (h : S.Backed) (b : S.Built files) : let c := b.closed
    c.V.last ≠ 0 ∧ Statements.ParsedProverDescription.ShownPartly (V := c.V) (Statements.withCommonTape <| c.prover.programs ·) S.restricted :=
  ⟨h.1, b.serves.partly ⟨h.2.1, fun i => (h.2.2 i).imp fun j => .imp_left fun e => (b.terms j).trans (e.trans (b.terms i).symm)⟩ fun i => by
    simp [Built.closed, Built.papered, Suite.papered]⟩
end Readable.Roster
