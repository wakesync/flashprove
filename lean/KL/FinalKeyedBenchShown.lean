-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedBenchShown.lean: statement 5 under keys for kits and judges in one view, where a client's files are shown later. -/
import KL.FinalKeyedBench
import KL.FinalKeyedSealedLater
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference
open scoped ENNReal Classical
local notation "Batch" => VerifiableInference.Batch
namespace Seat
/-- With the batch: room and places. -/
def picked (s : Seat) (x : s.Secrets) (batch : Batch (Option s.Places)) : Option s.Places := s.route x batch.mode (batch.members.map (·.1))
/-- With a bit check: the verdicts. -/
def verdictsIn : (s : Seat) → s.Secrets → Batch (Option s.Places) → Option (List ℕ)
  | kit s, x, batch | sealed s _, x, batch => s.provider.verdictsIn x.2 x.1 batch
  | judge j .., x, batch => batch.mode.map fun _ => (List.range j.schedules.slots).map (j.verdicts x.1 x.2 (System.texts (batch.members.map (·.1))))
/-- With a client's files: its score, or the judge's bit. -/
def ownIn : (s : Seat) → s.Secrets → Batch (Option s.Places) → ClientRequest → Option ℕ × Bool
  | kit s, x, batch | sealed s _, x, batch => fun member => let score := s.provider.scoreIn x.2 x.1 batch member; (score, score.isSome)
  | judge j .., _, _ => fun member => (none, j.Asked member)
theorem told [Lifetime] (s : Seat) (x : s.Secrets) (b : Batch (Option s.Places)) (a : s.admits b.mode (b.members.map (·.1))) : let m := s.picked x b; let c := b.members.map (s.ownIn x b ·.1)
    b.members.length ≤ 2 ^ 32 ∧ s.leak x (everyone b) = PMF.pure ((m, c.map (·.1), m.map fun _ => (c.map (·.2), List.range (c.map (·.2)).length)), s.verdictsIn x b) := by
  obtain s | ⟨s, y⟩ | ⟨j, P, n, r⟩ := s
  iterate 2 exact (Afterwards.told s.provider x.2 x.1 b a).imp_right (·.trans (by simp only [ownIn, List.map_map]; rfl))
  obtain ⟨_ | m, l⟩ := b
  · cases List.map_eq_nil_iff.1 a; exact ⟨Nat.zero_le _, PMF.pure_map ..⟩
  exact ⟨((List.length_map _).symm.trans_le a).trans (Says.Judging.checked j.accepted).2.2.le, (congrArg (PMF.map _) (PMF.pure_map ..)).trans ((PMF.pure_map ..).trans (congrArg PMF.pure (by
    simp [everyone, VerifiableInference.Batch.corrupted, Judge.Provider.told, ownIn, picked, route, verdictsIn, List.zipIdx_map, List.filter_map, Function.comp_def, List.range_eq_range']
    exact List.ext_getElem (by simp) (by simp))))⟩
theorem few (s : Seat) (T) (room) : ((s.tagged T).room room).slots ≤ 2 ^ 26 := (((steady s T).1.1.one.small.2 room).1.1.2 :).trans (by norm_num)
end Seat
end KL.Final
