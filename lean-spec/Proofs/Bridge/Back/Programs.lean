-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGamesTwins
import Proofs.Bridge.Names
import Proofs.Bridge.Unlogged
import Proofs.Bridge.Stated.Programs
import Proofs.Bridge.Stated.Core
import Proofs.Extra.CallsFiles
import Proofs.Stated.PublishedGamesSlots
/-! The earlier statement on cache files follows from those of the page. -/
open scoped Classical
namespace Statements
open Surface Proofs.Calls
attribute [local irreducible] Statements.explicitSlotVerifier Statements.explicitVerifier KL.Klv.verifyHeld KL.Klv.verifyKept fileDigest concreteHash KL.Entry.holding KL.Entry.held KL.Entry.noteOf KL.Entry.sealingAll firstFile KL.Hash.blake Statements.publishedProtocols HolographicProtocol.decision HolographicProtocol.slotDecision in
theorem Back.cachedVerifierAcceptsNoMore (k : New.verifierProgramDecidesAsExplicit) (each : New.explicitVerifiersDecideAsCompiled) : Stated.cachedVerifierAcceptsNoMore := fun files keys n i => by
  obtain ⟨n, rfl⟩ := ProtocolName.old_onto n
  obtain ⟨read, -, k⟩ := k files n i
  obtain ⟨layoutOf, -, each⟩ := Bridge.both_old _root_.Bridge.unlogged each files n
  refine ⟨(read keys).1, (read keys).2.1, (read keys).2.2, fun written given layout C π requests bySlot ⟨build, t, t', log, log', first, m, sealed, s, w, yes⟩ => ?_⟩
  refine or_iff_not_imp_right.2 fun apart => ?_
  have k := ((k build).2 keys sealed.toList ⟨first, m, Option.map_eq_some_iff.2 ⟨_, s, rfl⟩⟩ log' t').1 layout C π.safeguardCommitment π.new
    (requests.map fun (r, slotString, opening) => ⟨(r.score :: r.prompt, r.output, slotString.toByteArray), r.bits, opening.toByteArray⟩) bySlot true written C π.safeguardCommitment
    ⟨π.batch, π.slotString, .inl (.inl ⟨⟨log, t⟩, Option.map_eq_some_iff.2 ⟨_, by dsimp only; rw [forth]; exact w, back _⟩⟩)⟩ given
    fun z => by_contra fun ne => apart ⟨Ne.symm ne, by unfold concreteHash at z; exact z.symm⟩
  replace k := yes.symm.trans k
  have each a b := each false i layout (read keys).1 C (ProofStrings.new { π with weights.key := (read keys).2.1, safeguard.key := (read keys).2.2 } |>.old π.safeguardCommitment) a b
  rw [Bridge.unslotted]
  refine (each ..).trans ?_
  split at k
  · obtain ⟨a, b⟩ := Prod.mk.inj k
    replace b := b.trans (congrArg Prod.snd (each [] bySlot))
    refine Prod.ext (List.eq_replicate_iff.2 ⟨List.length_map _, List.forall_mem_map.2 fun x m => ?_⟩) (b.symm.trans List.map_const')
    rw [List.map_map] at a
    obtain ⟨y, u, v⟩ := of_decide_eq_true (List.map_inj_left.1 a x m).symm
    obtain rfl : x = y := by obtain ⟨_, _, _⟩ := x; simpa [verifierProgram, back] using u
    exact List.singleton_inj.1 (congrArg Prod.fst ((each [x] []).symm.trans v))
  · obtain ⟨a, b⟩ := Prod.mk.inj k
    cases requests; swap; · cases a
    cases bySlot; swap; · cases b
    rfl
end Statements
