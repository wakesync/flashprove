-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- sections.rs reads what Low.pack wrote. -/
import FV.Gen.Funs
import FV.Proof.Numbers
open Aeneas Aeneas.Std Result Tie fv FV.ByteIo FV.Numbers
open FV.Low.Encode (digits)
open Quick.Run (L L_append L_toByteArray L_length)
namespace FV.Machine

def packed (parts : List ByteArray) : List UInt8 := parts.flatMap fun p => digits p.size ++ L p

theorem L_pack {parts file} (h : Low.pack parts = .ok file) : L file = packed parts := by
  cases h
  induction parts using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p ih => rw [List.foldl_append, List.foldl_cons, List.foldl_nil, L_append, L_append, ih, L_toByteArray]; simp [packed]

/-- The length of a section is read. -/
theorem length_spec {s : Slice U8} {pos parts} (h : rest s pos = packed parts) :
    numbers.number s pos ⦃ n next => ∃ p l, parts = p :: l ∧ n.val = (L p).length ∧ rest s next = L p ++ packed l ⦄ok :=
  ospec_mono number_parse fun ⟨n, next⟩ (e : parse 0 _ = _) => by
    rw [h] at e
    rcases parts with _ | ⟨p, l⟩; cases e
    rw [packed, List.flatMap_cons, List.append_assoc, parse_digits, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨p, l, rfl, by rw [L_length, e.1], e.2.symm⟩

theorem skip_spec {s : Slice U8} {parts} (h : bytes s.val = packed parts) (k : Usize) : sections.skip s k ⦃ pos => rest s pos = packed (parts.drop k.val) ⦄ok := by
  refine for_inv (fun i pos => rest s pos = packed (parts.drop i)) h ?_
  intro i pos _ most here
  unfold sections.skip_loop.body
  for_next lt
  · ob length_spec here => ⟨n, first⟩ ⟨p, l, parted, length, there⟩
    ob o_add _ _ => next e
    oend
    refine ⟨lt, ‹_›, rfl, ?_⟩
    rw [← List.tail_drop, parted, rest, show next.val = first.val + n.val by scalar_tac, ← List.drop_drop, ← rest, there, length, List.drop_left]; rfl
  · oend; rwa [show i.val = k.val by scalar_tac] at here

theorem section_spec {parts file} (packed : Low.pack parts = .ok file) {s : Slice U8} (same : ByteIo.bytes s.val = L file) (k : Usize) :
    sections.section s k ⦃ r => ∃ part, parts[k.val]? = some part ∧ ByteIo.bytes r.val = L part ⦄ok := by
  unfold sections.section
  ob skip_spec (same.trans (L_pack packed)) k => pos here
  ob length_spec here => ⟨n, first⟩ ⟨p, l, parted, length, there⟩
  ob o_add _ _ => last e
  refine ospec_mono (o_srange' _ _) fun r ⟨_, _, h⟩ => ⟨p, by rw [← List.head?_drop, parted]; rfl, ?_⟩
  rw [h, bytes_take, bytes_drop, ← rest, there, List.take_left' (by scalar_tac)]
end FV.Machine
