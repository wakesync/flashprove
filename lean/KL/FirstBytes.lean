-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FirstBytes.lean: the bytes that each proof hashes first end in a digest of its program's files, so no program can be picked after its coins. -/
import KL.IndexNamed
import KL.KlvPin
namespace KL.Bridge
open Klv Main _root_.KL.Run
def drawnKinds (kinds : Kinds) (programs : List (List Move)) : List (ℕ × Option MatKind × Option MatKind) :=
  ((programs.flatMap (·.flatMap fun | .draw _ _ made _ => made.filterMap (fun | (_, _, .matrix kind ..) => some kind | _ => none) | _ => [])).eraseDups).map fun k => (k, kinds.lookup k, kinds.lookup (k % 2 ^ 24))
/-- The files of the weights' one-time proof and link, of the safeguard's, and of the batch. -/
def rolesOf : ℕ → List String
  | 0 => ["once", "once2", "link", "link2"].flatMap fun k => [k, k ++ ".tie"]
  | 1 => ["gonce", "gonce2", "glink", "glink2"].flatMap fun k => [k, k ++ ".tie"]
  | _ => ["batch", "batch.ends", "batch.guard", "batch.index", "again"]
/-- The tapes that a program reads, leaf by leaf. -/
def tapesIn (D : Data) : List ByteArray := D.filterMap fun q => match q.2 with | .digit a .. => some a | _ => none
/-- Which files are there, their digests, the kinds of matrices that the programs draw, the tapes, and what a batch names besides. -/
def firstBytes (src : Sources) (part : ℕ) (kinds : Kinds) (programs : List (List Move)) (tapes : List ByteArray) (keyed : List (List UInt8)) (each := tapes.eraseDups) : List UInt8 := let files := (rolesOf part).map src
  code ((files.map (·.isSome), digests files.reduceOption), drawnKinds kinds programs, (tapes.map each.idxOf, keyed), digests each)
def movesOf (h : Half) : List (List Move) := (h.ties.1 :: h.ties.2.toList ++ h.links.elim [] fun l => l.1 :: l.2.toList).map (·.moves)
def programsOf (T : Papers) : ℕ → List (List Move) | 0 => movesOf T.model | 1 => movesOf T.guard | _ => T.moves.1 :: T.moves.2.toList
def hashedFirst (T : Papers) : ℕ → List UInt8 | 0 => T.model.bound | 1 => T.guard.bound | _ => T.describe
/-- A batch names its statement and its index's frame, a one-time program its index's frame if it has one. -/
def keyedAt (T : Papers) : ℕ → List (List UInt8) | 0 => [T.model.indexFrame].filter (· ≠ []) | 1 => [T.guard.indexFrame].filter (· ≠ []) | _ => [T.states, T.indexFrame]
def tapesAt (T : Papers) : ℕ → List ByteArray | 0 => tapesIn T.model.data | 1 => tapesIn T.guard.data | _ => tapesIn T.data
def tiedAt (src : Sources) (T : Papers) (part : ℕ) (tapes := tapesAt T part) : Bool := let x := hashedFirst T part; let each := tapes.eraseDups
  each.length ≤ 25 ∧ x.drop (x.length - 64) = hexDigest (firstBytes src part T.kinds (programsOf T part) tapes (keyedAt T part) each)
def copyCodes (src : Sources) : Option Code × Option Code := ((src "batch").bind fun a => (begun (ℕ × Code) a).toOption.map (·.2), (src "batch.guard").bind (begun Code · |>.toOption))
/-- **The check.** The first bytes have fixed lengths, so that they part from what follows in one way, and the batch's files name the codes of the copies. -/
def firstTied (src : Sources) (T : Papers) : Bool := (List.range 3).all (tiedAt src T ·) &&
  decide ((List.range 3).map (hashedFirst T · |>.length) = [192, 192, 128] ∧ copyCodes src = (some (T.pair.codeAt true), some (T.pair.guard.codeAt true)))
theorem keyed_once {T T' : Papers} (guard : Bool) (e : keyedAt T guard.toNat = keyedAt T' guard.toNat) : (if guard then T.guard else T.model).indexFrame = (if guard then T'.guard else T'.model).indexFrame := by
  have k {a b : List UInt8} (e : [a].filter (· ≠ []) = [b].filter (· ≠ [])) : a = b := by cases a <;> cases b <;> simp_all
  cases guard <;> exact k e
theorem present_inj {α} {l l' : List (Option α)} (e : l.map (·.isSome) = l'.map (·.isSome)) (k : l.reduceOption = l'.reduceOption) : l = l' := by
  induction l generalizing l' with
  | nil => cases l'; exacts [rfl, nomatch e]
  | cons u l ih =>
    rcases l' with _ | ⟨v, l'⟩; · cases e
    obtain ⟨h, e'⟩ := List.cons.inj e
    cases u <;> cases v
    · exact congrArg _ (ih e' (by simpa using k))
    · cases h
    · cases h
    · simp only [List.reduceOption_cons_of_some, List.cons.injEq] at k; rw [k.1, ih e' k.2]
instance : LawfulBEq ByteArray := { eq_of_beq h := ByteArray.ext (eq_of_beq h), rfl := beq_self_eq_true (ByteArray.data _) }
theorem places_inj {l l' : List ByteArray} (e : l.map l.eraseDups.idxOf = l'.map l'.eraseDups.idxOf) (k : l.eraseDups = l'.eraseDups) : l = l' := by
  have back (l : List ByteArray) : (l.map l.eraseDups.idxOf).map (l.eraseDups[·]?) = l.map some := by
    rw [List.map_map]; exact List.map_congr_left fun x m => List.getElem?_idxOf (List.mem_eraseDups.2 m)
  exact List.map_injective_iff.2 (Option.some_injective _) (by rw [← back, ← back, e, k])
/-- **7c.** The first bytes of a proof fix its program's files, kinds of matrices and tapes, and a batch's statement and index frame, short of a collision. -/
theorem first_fixed {src src' T T'} (a : firstTied src T) (b : firstTied src' T') {part} (lt : part < 3) (same : hashedFirst T part = hashedFirst T' part) :
    let x := firstBytes src part T.kinds (programsOf T part) (tapesAt T part) (keyedAt T part); let y := firstBytes src' part T'.kinds (programsOf T' part) (tapesAt T' part) (keyedAt T' part)
    let apart (f g) := digests f = digests g → f = g
    (hexDigest x = hexDigest y → x = y) → apart ((rolesOf part).map src).reduceOption ((rolesOf part).map src').reduceOption → apart (tapesAt T part).eraseDups (tapesAt T' part).eraseDups →
    (∀ r ∈ rolesOf part, src r = src' r) ∧ drawnKinds T.kinds (programsOf T part) = drawnKinds T'.kinds (programsOf T' part) ∧ tapesAt T part = tapesAt T' part ∧ keyedAt T part = keyedAt T' part := by
  intro x y _ whole files tapes
  simp only [firstTied, tiedAt, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.and_eq_true] at a b
  have e := code_inj (whole ((a.1 part lt).2.symm.trans (same ▸ (b.1 part lt).2)))
  simp only [Prod.mk.injEq] at e
  exact ⟨List.map_inj_left.1 (present_inj e.1.1 (files e.1.2)), e.2.1, places_inj e.2.2.1.1 (tapes e.2.2.2), e.2.2.1.2⟩
end KL.Bridge
