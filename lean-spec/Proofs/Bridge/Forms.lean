-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Names
/-! A slimmed protocol has the relation, valid requests and batches of the protocol. -/
set_option autoImplicit false
namespace Statements.Bridge
variable {claim : ProtocolClaim} (P : ExplicitProtocol claim)

theorem represents_eq : P.slim.Represents = P.Represents := rfl
theorem supports_one (key r) : P.slim.argument.Supports key [some r] ↔ P.batchArgument.Serves key [some r] := Iff.rfl
abbrev texts (l : List ClientRequest) : List (List Token × List Token) := l.map fun r => (r.prompt, r.output)
abbrev clients (l : List (List Token × List Token)) : List ClientRequest := l.map fun x => ⟨x.1, x.2, 0⟩
theorem texts_clients (l) : texts (clients l) = l := by simp [texts, clients, Function.comp_def]
/-- HasRoomFor, with requests decoded as the proofs do. -/
theorem room_decoded {B} (q : BatchLayout B) (l) : q.HasRoomFor l ↔ l.length ≤ B.usableSlots ∧ ∀ i prompt output, l[i]? = some (prompt, output) →
    let r := request (0 :: prompt) output
    if B.track = 1 then B.WellFormedFor r else B.WellFormedFor r → q.start (i + (r.text.length + B.question - 1) / 32) = i := by
  have e (x y : List Token) : B.WellFormedFor (request (0 :: x) y) = (x.getD 8 0 ≤ 320 ∧ 9 < x.length ∧ y ≠ [] ∧ (x.drop 9 ++ y).length ≤ B.longestIn B.positions ∧
      (∀ token ∈ x.drop 9 ++ y, token < B.tokens) ∧ ∀ token ∈ B.firstToken, (x.drop 9 ++ y).head? = some token) := by
    refine propext (and_congr .rfl (and_congr (show 0 < x.length + 1 - 10 ↔ _ by omega) (and_congr_left' ?_)))
    show x.length + 1 - 10 < (x.drop 9 ++ y).length ↔ _
    rw [List.length_append, List.length_drop, ← List.length_pos_iff]; omega
  simp only [e]; rfl
theorem room_iff {B} (q : BatchLayout B) (l : List ClientRequest) : q.HasRoomFor (texts l) ↔ q.Admits l := by
  rw [room_decoded]; unfold BatchLayout.Admits
  refine and_congr (by rw [List.length_map]) (forall_congr' fun i => ?_)
  rw [List.getElem?_map]; cases l[i]? <;> simp
theorem room_iff' {B} (q : BatchLayout B) (l) : q.HasRoomFor l ↔ q.Admits (clients l) := by rw [← room_iff, texts_clients]
theorem forms_slim {shapes} (h : P.FormsBatches shapes) : P.slim.FormsBatches shapes := by
  obtain ⟨a, ⟨place, b, c, d⟩, e⟩ := h
  refine ⟨a, ⟨place, b, fun p => (c p).imp_right fun ⟨_, e⟩ => congrArg Prod.snd e, fun p => ⟨(d p).1, fun l => ((d p).2 _).trans (and_congr (room_iff' ..).symm ?_)⟩⟩, fun i lt => ⟨(e i lt).1, (e i lt).2.imp fun q k l few ok => (room_iff' ..).2 (k _ (by rwa [List.length_map]) fun j r m => ?_)⟩⟩
  · exact ⟨fun k x y m => k ⟨x, y, 0⟩ (List.mem_map.2 ⟨_, m, rfl⟩), fun k r m => by obtain ⟨⟨x, y⟩, u, rfl⟩ := List.mem_map.1 m; exact k x y u⟩
  · rw [List.getElem?_map] at m; obtain ⟨⟨x, y⟩, u, rfl⟩ := Option.map_eq_some_iff.1 m; exact ok j x y u
/-- Back, for protocols that don't read nonces, which the page's type has dropped. -/
theorem forms_old {shapes} (blind : ∀ p l, P.iop.Admitted p l ↔ P.iop.Admitted p (clients (texts l))) (h : P.slim.FormsBatches shapes) : P.FormsBatches shapes := by
  obtain ⟨a, ⟨place, b, c, d⟩, e⟩ := h
  refine ⟨a, ⟨place, b, fun p => (c p).imp_right fun e => ⟨_, Prod.ext rfl e⟩, fun p => ⟨(d p).1, fun l => (blind ..).trans (((d p).2 (texts l)).trans (and_congr (room_iff ..) ?_))⟩⟩, fun i lt => ⟨(e i lt).1, (e i lt).2.imp fun q k l few ok => (room_iff ..).1 (k _ (by rwa [List.length_map]) fun j x y m => ?_)⟩⟩
  · exact ⟨fun k r m => k _ _ (List.mem_map_of_mem m), fun k x y m => by obtain ⟨r, u, ⟨⟩⟩ := List.mem_map.1 m; exact k r u⟩
  · rw [List.getElem?_map] at m; obtain ⟨r, u, ⟨⟩⟩ := Option.map_eq_some_iff.1 m; exact ok j r u
theorem forms_at {s shapes} (e : s = claim.spec) (h : P.FormsBatches shapes) : P.slim.FormsBatches shapes := forms_slim P h
theorem represents_at {s} (e : s = claim.spec) : P.slim.Represents = P.Represents := by subst e; rfl
theorem forms_old_at {s shapes} (e : s = claim.spec) (blind : ∀ p l, P.iop.Admitted p l ↔ P.iop.Admitted p (clients (texts l))) (h : P.slim.FormsBatches shapes) : P.FormsBatches shapes :=
  forms_old P blind h
end Statements.Bridge
