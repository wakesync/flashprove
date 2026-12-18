-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeSharedOnto.lean: the format is what the one-time rules say, also when requests share slots. -/
import KL.BridgeKlvOnto
import KL.BridgeShared
namespace KL.Bridge
open _root_.KL.Even Spec Ends Klv
variable (T : Papers) (L : Setup)
theorem packed_format (ok : (packedBatch T).broad) (fit : L.lineup.ok (packedBatch T)) (near : L.lineup.spread = false) (shares : ∀ S ∈ pairAt T L (packedBatch T), S.ends.shares) (s : L.lineup.served)
    (fits : ∀ q ∈ honestyAt T L (packedBatch T), q.1.fits q.2.toHonest q.2.most) : Formed T L := fun S m => by
  rw [pair, ← honesty_fst] at m
  rcases List.mem_append.1 m with m | m <;> obtain ⟨q, y, rfl⟩ := List.mem_map.1 m
  · have no : L.lineup.late (unshared T L) T.terms.toManner = none := by by_contra n; obtain ⟨_, n⟩ := Option.ne_none_iff_exists'.1 n; simp [honesty_nil T L n] at y
    obtain ⟨⟨S, H⟩, x, rfl⟩ := List.mem_map.1 y
    have m : (S.at (packedBatch T) T.terms.toManner, H) ∈ honestyAt T L (packedBatch T) := List.mem_map.2 ⟨_, x, rfl⟩
    have j := (List.of_mem_zip x).1
    obtain ⟨r, t⟩ := honesty_total T L s _ m; have o := shares _ (model_mem T L j)
    have a := (Lineup.agrees S j).packs o (Lineup.packs ok fit S j) (Lineup.limited _ (fun _ => ⟨ok, fit⟩) nofun S j)
    have b := (Lineup.agrees S j).packsTotal o (fits _ m) (Lineup.packs ok fit S j) (t _ ok fit rfl) ⟨r.worked, Lineup.gauged ok fit S j⟩ (Lineup.limited _ (fun _ => ⟨ok, fit⟩) nofun S j)
    exact ⟨fun _ ⟨W, B, e, h⟩ _ => e ▸ a.format W B h, fun w g => ⟨by simp [setsOf, no], .inr (b.once w ⟨r.valid w g.1, g⟩)⟩⟩
  replace y := Option.mem_toList.1 y; rw [setsOf, y]
  obtain ⟨W, -, rfl⟩ | ⟨W, -, rfl⟩ := Lineup.late_near y near <;>
  exact ⟨fun _ a b => ⟨b, a⟩, fun _ f => ⟨f.1, .inl f.2⟩⟩
theorem shared_format {P once batch} (c : sharedFaults T L once batch = []) (c' : sharedBack T L P once batch = []) : Formed T L := by
  obtain ⟨⟨-, ok, -, -, z, -⟩, -⟩ := packed_facts T L c
  obtain ⟨s, -, fits⟩ := of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c').1).1).1)
  exact packed_format T L ok (Lineup.suits_ok z.1 (.inr rfl)) z.near (fun S m => (z.2.1 S m).2.2) s fits
end KL.Bridge
