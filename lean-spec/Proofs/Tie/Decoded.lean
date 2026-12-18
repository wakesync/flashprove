-- Copyright 2026 Anthropic PBC. Cf. Mathlib (Copyright (c) 2020 Kim Morrison; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Tie.Record

/-! Requests and bits of the claims are those on the implementation's wire. -/

namespace Proofs.Tie
open Statements KL

theorem digits_eq (b : ℕ) : ∀ l : List ℕ, Nat.ofDigits b l = l.foldr (fun word rest => word + b * rest) 0
  | [] => rfl
  | a :: l => by rw [Nat.ofDigits_cons, List.foldr_cons, digits_eq b l]

theorem decoded_eq (r : ProofRequest) : r.decoded = .ofWire (KL.Ends.request (r.score :: r.prompt) r.output) := by
  have e : r.prompt.length + 1 - 10 = (r.prompt.drop 9).length := by rw [List.length_drop]; omega
  simp only [ProofRequest.decoded, request, Eval.Request.ofWire, Ends.request, List.length_cons, List.drop_succ_cons, List.headD_cons, List.tail_cons, e, List.take_left', List.drop_left', digits_eq]

theorem number_eq : ∀ l : List Bool, Nat.ofDigits 2 (l.map (·.toNat)) = Says.number l
  | [] => rfl
  | a :: l => by rw [List.map_cons, Nat.ofDigits_cons, number_eq l]; cases a <;> simp [Says.number]

theorem bits_eq (blocks R r) : bitsAsNumber blocks R r = Eval.wire blocks R r := number_eq _

end Proofs.Tie
