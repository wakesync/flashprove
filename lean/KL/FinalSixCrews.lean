-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSixCrews.lean: all secrets of kits under one root have a crew. -/
import KL.FinalSixSeats
noncomputable section
namespace KL.Final
/-- **All secrets have a crew**, if kits on one safeguard's master are alike and each batch is proved where it is asked. -/
theorem Grove.crewsForAll_exist {T : Keyed.Tree} (common : T.beside.Common) (asked : T.toGrove.ring.AsAsked) : Nonempty (CrewsForAll T) := ⟨fun secrets => Nonempty.some (by
  obtain ⟨g, same, tables, tied⟩ := common.tied asked secrets.1 fun j => secrets.2.1 (T.keeper j)
  have shared : T.toGrove.ring.Shared (fun i => ((T.site i).provider.taking (tables i)).toStaff) (Beside.secrets g secrets.1) := fun i => ⟨rfl, fun s =>
    ((tied i).2 s).trans (congrArg (fun j => ((tables j).1.1.load s (Beside.secrets g secrets.1 j)).2.1) (T.owned i).symm)⟩
  obtain ⟨o, y, ⟨r⟩, e⟩ := Ring.servedAt T.alone.1 asked shared secrets.1.1 fun i j => (secrets.1.2 i).trans (secrets.1.2 j).symm
  exact ⟨⟨⟨o, y, fun i => congrArg (·.1) (e i), r⟩, fun kit => (congrArg (·.2) (e kit)).trans (Subtype.ext ((same kit).trans (secrets.2.2 kit).symm))⟩⟩)⟩
end KL.Final
