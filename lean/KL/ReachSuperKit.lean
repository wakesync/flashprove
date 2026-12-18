-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachSuperKit.lean: the rows of a request on the slots that hold its chunks. -/
import KL.ReachSum
import KL.HybridKit
namespace KL.Reach
open Finset Function Spec Deal
open Nemotron (Has row)
open Super (Row)
open Super.Hybrid (Shape Source Carries)
variable [Deal]
/-- The rows of a slot that lie under row n of its request. -/
def seats (a s n : ℕ) : ℕ := min 8192 (n - 8192 * chunk a s)
/-- The source's tensors hold the rows of request ρ under n. -/
def Carried [Shape] (S : Source) (W : World) (ρ n : ℕ) (r : ℕ → Row) : Prop := ∀ a ≤ 7, ∀ s ≤ 1, request a = ρ → Carries S room W a s (seats a s n) fun j => r (time a s j)
/-- The same for all requests and rows. -/
def Allover [Shape] (S : Source) (W : World) (r : ℕ → ℕ → Row) : Prop := ∀ ρ, Carried S W ρ (2 ^ 17) (r ρ)
variable {a s n ρ j : ℕ} {e : Env} {W : World}
theorem seats_lt : j < seats a s n ↔ j < 8192 ∧ time a s j < n := by unfold seats time; omega
theorem seats_all (ok : Deal.ok) : seats a s (2 ^ 17) = 8192 := by have := chunk_lt (a := a) (s := s) ok; unfold seats; omega
theorem has_seats (ha : a ≤ 7) (hs : s ≤ 1) : Has room a s (seats a s n) := ⟨ha, hs, min_le_left ..⟩
theorem At.inside (h : At ρ n e) : Nemotron.In room (e room.card) (e room.slot) (seats (e room.card) (e room.slot) n) e := ⟨h.ok, rfl, rfl, seats_lt.2 ⟨(place h.ok).2.2, h.row⟩⟩
theorem at_of (h : Nemotron.In room a s (seats a s n) e) : At (request a) n e ∧ clock e = time a s (row room e) :=
  have c : clock e = time a s (row room e) := by rw [clock, h.card, h.slot]
  ⟨⟨h.ok, by rw [h.card], c ▸ (seats_lt.1 h.row).2⟩, c⟩
theorem at_all (ok : Deal.ok) (he : Ok e) : At (request (e room.card)) (2 ^ 17) e := ⟨he, rfl, (clock_lt ok he).1.trans_le (clock_lt ok he).2⟩
theorem Carried.at [Shape] {S r} (h : Carried S W ρ n r) (he : At ρ n e) : Carries S room W (e room.card) (e room.slot) (seats (e room.card) (e room.slot) n) fun j => r (time (e room.card) (e room.slot) j) :=
  h _ (place he.ok).1 _ (place he.ok).2.1 he.request
/-- As the token-wise fills ask for it. -/
theorem Allover.seat [Shape] {S r} (ok : Deal.ok) (h : Allover S W r) (e : Env) (he : Ok e) : Carries S room W (e room.card) (e room.slot) (32 * room.spans) fun j => r (request (e room.card)) (time (e room.card) (e room.slot) j) := by
  have := (h _).at (at_all ok he); rwa [seats_all ok] at this
end KL.Reach
