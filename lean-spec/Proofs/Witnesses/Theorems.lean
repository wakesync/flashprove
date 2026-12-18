-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Existence.Tables
import Proofs.Formats.Planned
import Proofs.Goals.Provider
import Proofs.Long.Verdicts

open scoped Proofs.Conditions

namespace Proofs.Witnesses
open Statements

theorem safeguard_exists (s : KL.Final.Setup) {X most}
    (ok : KL.Cards.Rooms.passing s.schedules s.certificates s.layout s.oneTimeNames s.batchNames X most s.shared false (s.further.map (·.1))) :
    Nonempty s.Safeguard := by
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨F, _⟩, shared⟩, yes, listed⟩ := s
  · obtain ⟨W, -⟩ := (KL.Final.Rooms.Proof.total _ (.inl fun x m => absurd m (Option.not_mem_none x)) ok).2.1
    exact ⟨W.blank⟩
  replace ok := (of_decide_eq_true ok).2
  cases shared
  · exact (F.serves _ _ _ _ _ _ _ yes ok).2.2.1
  · exact (F.serves_shared _ _ _ _ _ _ _ yes ok).1.2.1

/-- `witnessesExist`. -/
theorem witnessesExist_of {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] {files : ParsedVerifierDescription scope} [files.Faithful] (O : files.OutputsAgree) (V : files.VerdictsAgree)
    {contents : Fin (files.last + 1) → KL.Klv.Scrolls}
    (accepted : (files.last = 0 ∧ (files.rooms.setup 0).Planned (contents 0)) ∨ files.rooms.Planned contents fun _ => false) :
    Nonempty files.iop.Safeguard ∧ (files.FixNothing → Nonempty files.iop.Weights) ∧
      (Nonempty files.iop.Weights → ∃ plans : ProverSetup files, plans.description = contents) := by
  refine ⟨.map files.safeguardEquiv.symm ?_, fun u => (Existence.plans_exist O V (.inl u) accepted fun _ => []).1.map Prod.fst,
    fun w => (Existence.plans_exist O V (.inr w) accepted fun _ => []).2.imp fun _ => And.left⟩
  obtain ⟨-, planned⟩ | planned := accepted
  · exact ((KL.Final.nothingIsEmpty (files.rooms.setup 0)).2.2.2.2.2 _ planned).1
  obtain ⟨last, each⟩ := KL.Final.Rooms.Proof.sizes planned
  exact safeguard_exists (files.rooms.setup 0) (each 0).2

end Proofs.Witnesses

theorem Proved.witnessesExist : delta% Statements.Goal.witnessesExist :=
  fun files _ ok => have := Proofs.Formats.faithful_of_planned ok
    ⟨trivial,
      Proofs.Witnesses.witnessesExist_of files.outputsAgree files.verdictsAgree ok⟩
