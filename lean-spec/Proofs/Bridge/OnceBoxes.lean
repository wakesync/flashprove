-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Core
import Proofs.Family.BatchTwins
import Proofs.Family.BatchHides
import Proofs.Family.Published
import Proofs.Extra.EqualCosts
/-! The provers of the boxes: the draw makes no query, and the safeguard's commit step makes few. -/
noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
open Statements Statements.Bridge Proofs Proofs.Keys Proofs.Family Proofs.Core Proofs.Front Proofs.Pair Proofs.Extra.Equal Proofs.Core.Honest Proofs.MasterSound
theorem Statements.Bridge.once_of {P : HolographicProtocol} {H : HonestProvers P} {n} (tape : H.sampleTape.QueryBound 0)
    (r : ∀ x ρ, Releases P.safeguard false (H.safeguardCommitter x ρ none) n) (small : n + P.randomString.length ≤ 2 ^ 50) : Once H :=
  ⟨tape, fun x ρ _ _ => bound_mono (costs_release (r x ρ) (by omega)).bound (by omega), fun x ρ _ =>
    bound_mono (Costs.bound (n := 2 ^ 51) (Q := fun _ => True) (Costs.step (costs_string P) (by omega) fun _ _ _ _ => (costs_release (r x ρ) (by omega)).mono (by omega))) (by norm_num)⟩
theorem Statements.Bridge.once_plain [KL.Final.Intake] (pp : Proving) : ∀ x ∈ pp.translated.provers pp.proverDescription .univ, Once x.1 := by
  obtain ⟨V, chosen, -⟩ := Core.reads pp.toSeparatedParameters
  rw [show pp.translated = _ from chosen.interpret _]
  rintro _ ⟨s, d, rfl⟩
  have start := (modest_plans s.accepted (first := fun _ => false) 0).start false nofun
  refine once_of (fun _ _ => trivial) (fun _ _ => Framing.releases_reframed (releases_files V true ..)) ?_
  erw [string_length (V.rooms.setup 0).toPublicFiles V.toConstrainedModel]
  exact le_trans (Nat.add_le_add_right (Nat.le_add_left ..) _) (start.trans (by norm_num))
theorem Bridge.drawn : Drawn := fun files => letI : Aux := ⟨files⟩; fun n => realized.net (φ := fun P => ∀ x ∈ P.provers, Once x.provers) n (fun _ m => m.elim) <|
  realized.checked (φ := fun P => ∀ x ∈ P.provers, Once x.provers) n (fun pp _ _ => once_plain pp) fun _ _ _ _ _ _ _ m => m.elim
theorem Bridge.drawnTwins : ∀ files n, ∀ x ∈ (Statements.sameWeightsProtocols files n).provers, Once x.provers := fun files n => by
  letI : Aux := ⟨files⟩
  by_cases e : n.claim.served.Expands; swap
  · erw [realizedTwins.rejects n e]; exact fun _ m => m.elim
  erw [realizedTwins.protocol n]
  by_cases r : n.claim.served ∈ Published.restricted <;> [rw [if_pos r]; rw [if_neg r]]
  · exact fun _ m => m.elim
  generalize realizedTwins.twin n = t, realizedTwins.domain n = domain
  rintro _ ⟨_, ⟨held, setup, passes, weights, σ, σ', -, -, rfl⟩, rfl⟩
  have start := (MasterRuns.modest_joint ⟨t.E, _, _, passes⟩).start false nofun
  refine once_of (fun _ _ => trivial) (n := halfWork t.E.joint.schedules.guard false) (fun _ _ => Framing.releases_reframed (releases_format (T := t.E.joint.schedules) (MasterSound.passes t.E) true (fun _ => True)
    (fun I m => nomatch (safeguard_both t.E (meaning t.E)).1.noIndex.symm.trans m) false ..)) ?_
  erw [show (t.E.iop.under t.labels).randomString.length = _ from string_length t.E.joint ⟨(realized.closed n.claim.served).V.model, ⊤, ⊤⟩]
  exact le_trans (Nat.add_le_add_right (Nat.le_add_left ..) _) (start.trans (by norm_num))
