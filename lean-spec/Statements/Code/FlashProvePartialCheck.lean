-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveChecks
import Statements.Code.PartialProving
set_option autoImplicit false
namespace Statements

/-! **What the extended check shows.** As `ParsedProverDescription.Shown`, with restricted length variants, each of which has an unrestricted one on its terms. -/
def ParsedProverDescription.ShownPartly {V : ParsedVerifierDescription}
    (X : ParsedProverDescription V) (isPartial : ℕ → Bool) : Prop :=
  let T i := (V.contents i).schedules
  let L := (V.contents 0).layout
  V.rooms.Planned X (isPartial ·) ∧ KL.Klv.honestLinks (T 0) (X 0) ∧
    0 < (X 0).spare (T 0).pair / KL.Klv.Scrolls.reads (T 0).pair ∧
    (∀ i, KL.Klp.roomy (T i) (V.contents i).layout) ∧
    (∀ i, (X i).signed (T i).pair) ∧
    (L.lineup matches .menu .. ∨ KL.Bridge.pairOnto (T 0) L = []) ∧
    ∀ i, ∃ j : Fin (V.last + 1),
      (T j).terms = (T i).terms ∧ isPartial j = false

/-! **The extended prover check of FlashProve.** This program tests that the summaries of all length variants, each marked as restricted or unrestricted, agree and fit (`RawVerifierDescription.summary`). It returns the numbers in the first summary, with at most $2^{15}$ links. -/
def flashProveExtendedProverCheck [intake : KL.Final.Intake] :
    ExtendedProverCheck flashProveChecker :=
  fun description data isPartial => bif intake.door.lets True then
    let X i := withCommonTape (data.programs i)
    (description.parsed.filter fun _ => intake.door.lets
      (∀ V : ParsedVerifierDescription, (V.last = description.last ∧
        ∀ i, (description.raw i).ReadAs (V.variant (.ofNat _ i))) →
        ParsedProverDescription.ShownPartly (V := V) (X ·) isPartial)).map
      fun F =>
        let S := (F 0).schedules.pair
        ⟨(X 0).serves S,
          min ((X 0).spare S / KL.Klv.Scrolls.reads S) (2 ^ 15)⟩
    else
    (((List.finRange (description.last + 1)).mapM fun i =>
      (description.raw i).summary (data.programs i) (isPartial i)).filter
      fun summaries => KL.Klp.Rooms.alike summaries &&
        KL.Klp.Rooms.fit summaries).bind
      fun summaries => summaries.head?.map fun first =>
        ⟨first.serves, min first.links (2 ^ 15)⟩

end Statements
