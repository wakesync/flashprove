-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The provers of several protocols as those of closed descriptions. -/
import Proofs.Closed.Protocol
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Readable
open Statements Proofs Proofs.Core.Honest
variable {ι : Type} (closed : ι → Closed) {iop : ι → HolographicProtocol} (is : ∀ n, iop n = (closed n).separated.iop) {last : ℕ} (n : Fin (last + 1) → ι)
abbrev jointAt := let all k := closed (n (.ofNat _ k))
  fun secrets => {J : JointProvers fun i : Fin (last + 1) => ((@Statements.translate (Closed.intake all) ((all i).files i)).under (ownLabels (all i).V)).iop |
    ∃ J₀ ∈ @jointProvers (Closed.intake all) last (fun i => ((all i).files i, (all i).prover)) secrets, J = { J₀ with provers i := (J₀.provers i).under (ownLabels (all i).V) }}
/-- The provers of protocols that run on one commitment. -/
def jointOf : Set (∀ i, (iop (n i)).Secrets) → Set (JointProvers fun i => iop (n i)) := let all k := closed (n (.ofNat _ k))
  cast (congrArg (fun P : Fin (last + 1) → HolographicProtocol => Set (∀ i, (P i).Secrets) → Set (JointProvers P)) (funext fun i => show (KeyedIOP.under (@Statements.translate (Closed.intake all) ((all i).files i)) (ownLabels (all i).V)).iop = _ by
    rw [Closed.keyed all i, is]; simp only [all, Fin.ofNat_val_eq_self]; rfl)) (jointAt closed n)
theorem jointOf_heq : jointOf closed is n ≍ jointAt closed n := cast_heq ..
end Readable
