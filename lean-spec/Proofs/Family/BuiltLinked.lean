-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.ClosedTwins
import Proofs.Family.Expand
import Proofs.Family.Linked

/-! The linked provers of the published protocols. -/
noncomputable section
set_option maxRecDepth 20000
namespace Proofs
open Statements
/-- Linked provers, moved along equal IOPs. -/
def Linked.moved {n} {P T P' T' : Fin (n + 1) → HolographicProtocol} (a : P = P') (b : T = T') (f : Set ((∀ i, (P' i).Secrets) × (T' 0).Safeguard) → Set (LinkedProvers P' T')) :
    Set ((∀ i, (P i).Secrets) × (T 0).Safeguard) → Set (LinkedProvers P T) := a ▸ b ▸ f
namespace RealizedTwins
variable [Aux] {r : Realized} (s : RealizedTwins r) (n : PublishedSameWeights)
def seated : Seated := ⟨r.closed n.claim.served, s.twin n, s.own n, let ⟨⟨_, k, _⟩, _⟩ := s.plans n; (Option.ite_none_right_eq_some.1 k).1, n.claim.served.family.restricted⟩
theorem iop_eq : ((publishedProtocols Aux.files).protocol n.claim.served).iop = (s.seated n).iop := by rw [r.protocol]; exact (congrArg (·.iop) (r.closed n.claim.served).separated_eq :)
theorem comparison_eq : (sameWeightsProtocols Aux.files n).iop = (s.seated n).comparison := congrArg (·.iop) (s.protocol n)
def linked {last} (name : Fin (last + 1) → PublishedSameWeights) (number : Fin (last + 1) → ForBoth ℕ) :=
  Linked.moved (funext (s.iop_eq <| name ·)) (funext (s.comparison_eq <| name ·)) (Linked.provers (s.seated <| name ·) number)
end RealizedTwins
def linkedAt (files : AuxiliaryFiles) {last} := letI : Aux := ⟨files⟩; realizedTwins.linked (last := last)
end Proofs
