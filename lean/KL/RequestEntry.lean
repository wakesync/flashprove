-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestEntry.lean: what klv pair and judge do with requests and their revealed bits, and the exit code (policy: KL/JudgeTie). -/
import KL.RequestKlv
import KL.OnceEntry
import KL.JudgeEntry
import KL.EntryMore
namespace KL.Entry
open KL.Klv KL.Main KL.Hash KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- The client's request with the prover's line of its number. -/
def asked (sent : List Sent) (o : Own) : Asked := let s := sent.find? (·.number = o.number); ⟨client sent o, s.elim 0 (·.bits), s.elim .empty (·.opening)⟩
theorem asked_text {T : Papers} {sent o} (allowed : T.allows (asked sent o).client.1) : (request (asked sent o).client.1 (asked sent o).client.2.1).text = o.prompt ++ o.reply := by
  obtain ⟨a, b | ⟨c, -, b⟩⟩ := client_own sent o <;> simp only [asked, a, b] at allowed ⊢
  · simp [Papers.allows] at allowed
  · have : o.words.length = 8 := by simp [Own.words]
    simp [request, List.drop_append, this]
/-- **klv pair on texts**: on the file that keep, and seal if there is an index, make of them. -/
def verifyFile (build : String) (text : Option String) (log : Bool) (c c' : Commitment) (f : Shared) (layout : Option ByteArray) (later : Option ByteArray × Option ByteArray) (file : Option ByteArray) : List Asked → List Veiled → Verdicts :=
  verifyKept log (file.bind fun b => opening text log c c' f later build (blake false b) b) f.batch layout
section
variable (all : List Asked) (veiled : List Veiled)
/-- What klv pair prints on a held file, given by its digest, so that two calls on one batch can be paired. -/
def filesDigest (held batch : ByteArray) (places : Option ByteArray) : ByteArray := blake false (held ++ blake false batch ++ places.elim .empty (blake false))
def AllYes (s : Verdicts) : Prop := s = (all.map fun _ => true, veiled.map fun _ => true) ∧ (all.length ≠ 0 ∨ veiled.length ≠ 0)
instance (s) : Decidable (AllYes all veiled s) := by unfold AllYes; infer_instance
/-- **The exit code.** With requests that are given by their commitments it isn't 0. -/
def exit (own : List Own) (s : Verdicts) : UInt32 := if AllYes all veiled s then if (own.length = all.length ∧ veiled.length = 0) ∧ (seenAll (all.map (·.client)) own s.1).all (Reading.reply · |>.2) then 0 else 2 else 1
theorem refused_no : ¬AllYes all veiled (noToAll all veiled) := fun ⟨a, b⟩ => by cases all <;> cases veiled <;> simp [noToAll] at a b
end
theorem exit_zero {sent own veiled s} (h : exit (List.map (asked sent) own) veiled own s = 0) : AllYes (own.map (asked sent)) veiled s ∧ ∀ o ∈ own, (Reading.reply (seen o (client sent o) true)).2 := by
  unfold exit at h; split_ifs at h with y p; rotate_left; cases h; cases h
  refine ⟨y, fun o m => List.all_eq_true.1 p.2 _ ?_⟩
  rw [seenAll, y.1, List.map_map, List.map_map, List.zip_map', ← List.map_id own, List.map_map, List.zip_map', List.map_map]
  exact List.mem_map_of_mem m
namespace Judge
variable (Z : Terms) (n : ℕ) (start : Option ℕ)
/-- The judge's request for a text, with a line of the prover's. -/
def askedOf (text : List ℕ) (s : Sent) : Asked := ⟨((asking Z n start text).1, (asking Z n start text).2, s.receipt), s.bits, s.opening⟩
/-- A batch of the judge's: its verifier, and lines under the numbers of the client's requests. -/
abbrev Batch := (List Asked → List Veiled → Verdicts) × List Sent
/-- The places in the client's list that a batch serves, with the bit if the request passes. -/
def heard (own : List Own) (b : Batch) : List (ℕ × Option Bool) :=
  let mine := own.zipIdx.filterMap fun x => (b.2.find? (·.number = x.1.number)).map fun s => (x.2, askedOf Z n start (x.1.prompt ++ x.1.reply) s)
  if mine.isEmpty then [] else (mine.zip (b.1 (mine.map (·.2)) []).1).map fun x => (x.1.1, if x.2 then some (x.1.2.bits.testBit 0) else none)
/-- **klv judge**: the bit of each request. It is a hit without a proof just if the judge has no room; a text under 2 tokens gets none. -/
def verify (batches : List Batch) (own : List Own) : List (Option Bool) := let said := batches.flatMap (heard Z n start own)
  own.zipIdx.map fun x => let text := x.1.prompt ++ x.1.reply
    if 2 ≤ text.length then if Room Z n start text then (said.lookup x.2).join else some true else none
variable {Z n start}
/-- A bit rests on one request of one batch. -/
theorem verify_some {batches own o bit} (yes : (o, some bit) ∈ List.zip own (verify Z n start batches own)) : let text := o.prompt ++ o.reply
    2 ≤ text.length ∧ (¬Room Z n start text ∧ bit = true ∨ Room Z n start text ∧ ∃ b ∈ batches, ∃ s ∈ b.2, ∃ all, (askedOf Z n start text s, true) ∈ List.zip all (b.1 all []).1 ∧ bit = s.bits.testBit 0) := by
  obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 yes
  obtain ⟨at', e⟩ := List.getElem?_zip_eq_some.1 e
  rw [verify, List.getElem?_map, List.getElem?_zipIdx, at', Option.map_some, Option.map_some, Option.some.injEq, Nat.zero_add] at e
  obtain ⟨two, e⟩ := Option.ite_none_right_eq_some.1 e; refine ⟨two, ?_⟩
  split at e <;> rename_i room; swap; · exact .inl ⟨room, (Option.some.inj e).symm⟩
  obtain ⟨_, _, l, -⟩ := List.lookup_eq_some_iff.1 (Option.join_eq_some_iff.1 e)
  obtain ⟨b, m, k⟩ := List.mem_flatMap.1 (l ▸ List.mem_append_right _ (.head _))
  unfold heard at k; dsimp only at k; split at k; · cases k
  obtain ⟨⟨⟨j, x⟩, y⟩, u, k⟩ := List.mem_map.1 k; obtain ⟨rfl, z⟩ := Prod.mk.inj k
  obtain ⟨rfl, k⟩ : y = true ∧ _ := Option.ite_none_right_eq_some.1 z
  obtain ⟨⟨o', j'⟩, w, z⟩ := List.mem_filterMap.1 (List.of_mem_zip u).1
  obtain ⟨s, i, z⟩ := Option.map_eq_some_iff.1 z; obtain ⟨rfl, rfl⟩ := Prod.mk.inj z
  obtain rfl : o' = o := Option.some.inj ((List.mem_zipIdx_iff_getElem?.1 w).symm.trans at')
  exact .inr ⟨room, b, m, s, List.mem_of_find?_eq_some i, _, List.zip_map_left ▸ List.mem_map_of_mem (f := Prod.map Prod.snd id) u, (Option.some.inj k).symm⟩
end Judge
end KL.Entry
