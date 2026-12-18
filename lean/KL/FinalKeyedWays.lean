-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedWays.lean: seats under keys with the end tokens and picks of other providers. After KL/FinalOwnHallSeats. -/
import KL.FinalKeyedBench
import KL.FinalOwnHallSeats
noncomputable section
namespace KL.Final.Seat
open KL.Klv KL.Bridge KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference
theorem farFromTagged (s : Seat) (T : s.Tables) {a d} {m : s.Tagged} {d'} (k : s.Apart a) : a ++ d ≠ ((s.tagged T).room m.1).describe m.2 ++ d' := by
  have far (s : PublicFiles) (m) : s.schedules.describe <+: s.kernel.describe m := by obtain ⟨_, _, _ | _⟩ := s; exacts [List.prefix_rfl, List.prefix_append ..]
  have ne {u v t n} (k : Unrelated a u) (p : u <+: v) (e : u.length ≤ n) : a ++ d ≠ v.take n ++ t ++ v.drop n ++ d' := by
    obtain ⟨r, e⟩ : u <+: v.take n := List.prefix_take_iff.2 ⟨p, e⟩
    rw [← e]; simp only [List.append_assoc]; exact k.ne _ _
  obtain s | ⟨s, y⟩ | ⟨j, P, b, r⟩ := s; exacts [ne (k m.1) (far (s.rooms.setup m.1) m.2.1) le_rfl, ne (k m.1) (far (s.rooms.sealed y m.1) _) le_rfl, ne k List.prefix_rfl le_rfl]
namespace Ways
def KeyedServed : {s : Seat} → {T : s.Tables} → s.Ways T → type_of% s.KeyedServed
  | kit s, _, o => (kit (s.runBy o.1)).KeyedServed | sealed s b, _, o => (sealed (s.runBy o.1) b).KeyedServed | judge j P b r, _, _ => (judge j P b r).KeyedServed
end Ways
end KL.Final.Seat
