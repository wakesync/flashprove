-- Copyright 2026 Anthropic PBC. Cf. Batteries (Copyright (c) 2023 Bulhwi Cha; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Batteries.Data.String.Lemmas
import Proofs.Picked.Notes

/-! A result that is stored at one version is stored at all plain versions. -/

namespace Proofs.Core.Versions
open KL.Klv hiding fits checked
open KL.Entry Proofs.Picked
open FlashProve.Compiler (littleEndian)
open Quick.Run (L)

/-- The pieces between commas with a space, after the part m of the first piece. -/
def pieces : List Char → List Char → List (List Char)
  | m, c :: d :: r => if c = ',' ∧ d = ' ' then m :: pieces [] r else pieces (m ++ [c]) (d :: r)
  | m, r => [m ++ r]

open String in
theorem aux_eq (l m r acc) : splitOnAux (ofList (l ++ m ++ r)) ", " ⟨utf8Len l⟩ ⟨utf8Len (l ++ m)⟩ 0 acc = acc.reverse ++ (pieces m r).map ofList := by
  have stop (l m acc j) : splitOnAux (ofList (l ++ m ++ [])) ", " ⟨utf8Len l⟩ ⟨utf8Len (l ++ m)⟩ j acc = acc.reverse ++ [ofList m] := by
    rw [splitOnAux, if_pos ((atEnd_of_valid _ _).2 rfl), utf8Len_append, extract_of_valid, List.reverse_cons]
  have move (l : List Char) (c r) : Pos.Raw.next (ofList (l ++ c :: r)) ⟨utf8Len l⟩ = ⟨utf8Len (l ++ [c])⟩ := by rw [next_of_valid]; simp
  have first (l m c r acc) : splitOnAux (ofList (l ++ m ++ c :: r)) ", " ⟨utf8Len l⟩ ⟨utf8Len (l ++ m)⟩ 0 acc =
      splitOnAux (ofList (l ++ (m ++ [c]) ++ r)) ", " ⟨utf8Len l⟩ ⟨utf8Len (l ++ (m ++ [c]))⟩ (if c = ',' then ⟨1⟩ else 0) acc := by
    rw [splitOnAux, if_neg (by rw [atEnd_of_valid]; nofun), get_of_valid, show Pos.Raw.get ", " 0 = ',' by decide, show ∀ p : Pos.Raw, p.unoffsetBy 0 = p from fun _ => rfl]
    simp only [move, List.headD_cons, beq_iff_eq, show Pos.Raw.next ", " 0 = ⟨1⟩ by decide, show Pos.Raw.atEnd ", " ⟨1⟩ = false by decide]
    split <;> simp only [List.append_assoc, List.singleton_append, Bool.false_eq_true, if_false]
  fun_induction pieces m r generalizing l acc with
  | case1 m c d r h ih =>
    obtain ⟨rfl, rfl⟩ := h
    rw [first, if_pos rfl, splitOnAux, if_neg (by rw [atEnd_of_valid]; nofun), get_of_valid, List.headD_cons, if_pos (by decide)]
    simp only [move, show Pos.Raw.next ", " ⟨1⟩ = ⟨2⟩ by decide, show Pos.Raw.atEnd ", " ⟨2⟩ = true by decide, if_true]
    have := ih (l ++ (m ++ [',']) ++ [' ']) (ofList m :: acc)
    have e := extract_of_valid l m (',' :: ' ' :: r)
    have p : (⟨utf8Len (l ++ (m ++ [',']) ++ [' '])⟩ : Pos.Raw).unoffsetBy ⟨2⟩ = ⟨utf8Len l + utf8Len m⟩ := by
      simp [Pos.Raw.unoffsetBy, show Char.utf8Size ',' = 1 by decide, show Char.utf8Size ' ' = 1 by decide]; omega
    rw [p]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.reverse_cons, List.map_cons] at this e ⊢
    rw [e, this]
  | case2 m c d r h ih =>
    rw [first, ← ih l acc]; split; swap; · rfl
    subst c
    have p : (⟨utf8Len (l ++ (m ++ [',']))⟩ : Pos.Raw).unoffsetBy ⟨1⟩ = ⟨utf8Len (l ++ m)⟩ := by
      simp [Pos.Raw.unoffsetBy, show Char.utf8Size ',' = 1 by decide]
    have := move (l ++ m) ',' (d :: r)
    rw [splitOnAux, if_neg (by rw [atEnd_of_valid]; nofun), get_of_valid, if_neg (by simpa [show Pos.Raw.get ", " ⟨1⟩ = ' ' by decide] using h), p]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
    rw [this]
  | case3 m r h =>
    obtain _ | ⟨c, _ | _⟩ := r
    · simpa using stop l m acc 0
    · rw [first, stop]; rfl
    · exact (h _ _ _ rfl).elim

theorem split_eq (s : String) : s.splitOn ", " = (pieces [] s.toList).map .ofList := by
  have := aux_eq [] [] s.toList []
  rw [String.splitOn, if_neg (by decide)]; simpa using this

theorem split_append (a b : String) : (a ++ ", " ++ b).splitOn ", " = a.splitOn ", " ++ b.splitOn ", " := by
  have this (m x r) : pieces m (x ++ ',' :: ' ' :: r) = pieces m x ++ pieces [] r := by
    fun_induction pieces m x with
    | case1 m c d x h ih => simp [pieces, h, ih]
    | case2 m c d x h ih => rw [← ih]; simp only [List.cons_append]; rw [pieces, if_neg h]
    | case3 m x h =>
      obtain _ | ⟨c, _ | _⟩ := x
      · simp [pieces]
      · simp [pieces]
      · exact (h _ _ _ rfl).elim
  simp [split_eq, this]

theorem split_plain {a : String} (plain : ¬ [',', ' '] <:+: a.toList) : a.splitOn ", " = [a] := by
  have (m x) (plain : ¬ [',', ' '] <:+: x) : pieces m x = [m ++ x] := by
    fun_induction pieces m x with
    | case1 m c d x h ih => exact absurd ⟨[], x, by simp [h]⟩ plain
    | case2 m c d x h ih => simp [ih fun k => plain (k.trans (List.suffix_cons ..).isInfix)]
    | case3 => rfl
  simp [split_eq, this _ _ plain]

theorem split_pos (a : String) : 0 < (a.splitOn ", ").length := by
  have this (m x) : 0 < (pieces m x).length := by fun_induction pieces m x <;> simp [*]
  simp [split_eq, this]

/-- Where the note begins. -/
def stop (a : ByteArray) : ℕ := ((cutUp a 35 0).getLastD (0, 0)).2

theorem size_eq (a : ByteArray) : (L a).length = a.size := rfl
theorem L_extract (a : ByteArray) (i j) : L (a.extract i j) = ((L a).drop i).take (j - i) := by simp [L, List.extract_eq_take_drop]
theorem L_inj {a b : ByteArray} (h : L a = L b) : a = b := ByteArray.ext (Array.toList_inj.1 h)
theorem L_append (a b : ByteArray) : L (a ++ b) = L a ++ L b := by simp [L]

theorem cuts_alike (w x y : ByteArray) (n) : ∀ o z, ((cutUp (w ++ x) n o).getLastD (z, o)).2 ≤ w.size →
    o ≤ w.size ∧ cutUp (w ++ y) n o = cutUp (w ++ x) n o ∧ ∀ q ∈ cutUp (w ++ x) n o, (w ++ y).extract q.1 q.2 = (w ++ x).extract q.1 q.2 := by
  induction n with
  | zero => exact fun _ _ h => ⟨h, rfl, nofun⟩
  | succ n ih =>
    intro o z h
    rw [cutUp, List.getLastD_cons] at h
    obtain ⟨le, same, each⟩ := ih _ _ h
    have part (u : ByteArray) (i j) (le : j ≤ w.size) : ((L (w ++ u)).drop i).take (j - i) = ((L w).drop i).take (j - i) := by
      rw [L_append, List.drop_append, List.take_append_of_le_length (by rw [List.length_drop, size_eq]; omega)]
    have read (u : ByteArray) : (Quick.Run.rd8 (w ++ u) o).toNat = HashCore.ofLE (((L w).drop o).take (o + 8 - o)) := by
      rw [← part u _ _ (by omega), Quick.Run.rd8_toNat, Nat.add_sub_cancel_left, Quick.Run.ofLE_take]
    have e := (read y).trans (read x).symm
    refine ⟨by omega, by rw [cutUp, cutUp, e, same], ?_⟩
    rw [cutUp, List.forall_mem_cons]
    exact ⟨L_inj (by rw [L_extract, L_extract, part _ _ _ le, part _ _ _ le]), each⟩

theorem tail_eq (a : ByteArray) (o) : L (a.extract o a.size) = (L a).drop o := by rw [L_extract, List.take_of_length_le (by rw [List.length_drop, size_eq])]

theorem note_bytes {a : ByteArray} (some : noteOf a ≠ "") : L (noteOf a).toUTF8 = (L a).drop (stop a) := by
  rw [← tail_eq]; unfold noteOf String.fromUTF8? at some ⊢; unfold stop
  split at some; swap; · exact absurd rfl some
  rw [dif_pos ‹_›]; rfl

/-- If the parts end where they were written, any other note may follow. -/
theorem other_note {w x : ByteArray} (h : stop (w ++ x) = w.size) (note : String) : readKept (w ++ note.toUTF8) = readKept (w ++ x) ∧ noteOf (w ++ note.toUTF8) = note := by
  obtain ⟨-, same, each⟩ := cuts_alike w x note.toUTF8 35 0 0 h.le
  constructor
  · unfold readKept; rw [same]
    generalize cutUp (w ++ x) 35 0 = c at each
    obtain _ | ⟨p, l⟩ := c; · rfl
    dsimp only
    rw [each p (.head _), List.map_congr_left fun q m => each q (.tail _ (List.mem_of_mem_drop m)),
      List.map_congr_left (l := l.take 10) fun q m => by rw [each q (.tail _ (List.mem_of_mem_take m))]]
  · unfold stop at h
    rw [noteOf, same, h, ByteArray.extract_append_eq_right rfl ByteArray.size_append, String.fromUTF8?, dif_pos (show note.toUTF8.IsValidUTF8 from note.isValidUTF8)]; rfl

theorem stop_of_note {w : ByteArray} {note : String} (h : noteOf (w ++ note.toUTF8) = note) (some : note ≠ "") : stop (w ++ note.toUTF8) = w.size := by
  have := congrArg List.length (note_bytes (h.trans_ne some))
  rw [h, List.length_drop, size_eq, size_eq, ByteArray.size_append] at this
  have pos : note.toUTF8.size ≠ 0 := fun z => some (String.utf8ByteSize_eq_zero_iff.1 z)
  omega

theorem cut_parts {a : ByteArray} (small : a.size < 2 ^ 64) (n) : ∀ (parts front rest), n ≤ List.length parts → L a = front ++ (laidOut parts ++ rest) →
    (cutUp a n front.length).map (fun q => a.extract q.1 q.2) = parts.take n := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    rintro (_ | ⟨p, parts⟩) front rest few e; · cases few
    have one : _ + 8 + _ = _ := cut_end small 1 _ _ _ 0 (by simp) e
    have eight : (littleEndian 8 p.size).length = 8 := by simp [littleEndian]
    have cons (l) : laidOut (p :: l) = littleEndian 8 p.size ++ L p ++ laidOut l := rfl
    rw [cutUp, one, List.map_cons, ih parts _ rest (Nat.le_of_succ_le_succ few) (by rw [e]; simp [cons, laidOut]), List.take_succ_cons]
    refine congrArg (· :: _) (L_inj ?_)
    rw [L_extract, e, cons parts, ← List.drop_drop, List.drop_left, List.append_assoc, List.append_assoc, List.drop_left' eight, List.take_left' (by simp [laidOut, eight]; omega)]

def tapesOf (T : Papers) : List ByteArray := (T.data ++ T.model.data ++ T.guard.data).filterMap fun q => match q.2 with | .digit a .. => some a | _ => none

theorem written (k : Kept) : ∃ first, List.length first = 11 ∧ L (writeKept k) = laidOut (first ++ (tapesOf k.papers).eraseDups.rightpad 24 .empty) := by
  unfold writeKept
  extract_lets T tapes parts
  refine ⟨_, ?_, ((fold_eq parts _).trans (List.nil_append _)).trans (congrArg laidOut (List.map_append.trans (congrArg _ ?_)))⟩
  · simp
  · rw [List.map_map]; exact List.map_id _

theorem tapes_read {a k} (h : readKept a = some k) : ∀ t ∈ tapesOf k.papers, t = .empty ∨ t ∈ ((cutUp a 35 0).map fun q => a.extract q.1 q.2).drop 11 := by
  unfold readKept at h
  generalize cutUp a 35 0 = c at h ⊢
  obtain _ | ⟨p, l⟩ := c; · cases h
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨T, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  intro t m
  obtain ⟨q, m, e⟩ := List.mem_filterMap.1 m
  simp only [Papers.onFiles, ← List.map_append, List.mem_map] at m
  obtain ⟨⟨_, _ | _ | _⟩, -, rfl⟩ := m <;> cases e
  rw [List.map_cons, List.drop_succ_cons, ← List.map_drop, List.getD_eq_getElem?_getD]
  generalize List.map _ _ = l; generalize UInt8.toNat _ = i
  cases e : l[i]?; exacts [.inl rfl, .inr (List.mem_of_getElem? e)]

theorem distinct : ∀ l : List ByteArray, l.eraseDups.Nodup
  | [] => .nil
  | a :: l => by
    have := List.length_filter_le (fun b => !b == a) l
    rw [List.eraseDups_cons]; exact List.nodup_cons.2 ⟨by simp, distinct _⟩
termination_by l => l.length

/-- In a short file that reads back, and whose note begins with a letter, the parts end where they were written. -/
theorem stop_of_small {k : Kept} {x : ByteArray} (small : (writeKept k ++ x).size < 2 ^ 64) (back : readKept (writeKept k ++ x) = some k)
    {rest} (named : noteOf (writeKept k ++ x) = "b" ++ rest) : stop (writeKept k ++ x) = (writeKept k).size := by
  obtain ⟨first, eleven, e⟩ := written k
  have read := tapes_read back
  have distinct : (tapesOf k.papers).eraseDups.Nodup := distinct _
  simp only [← List.mem_eraseDups (l := tapesOf _)] at read
  generalize writeKept k = w at *; generalize (tapesOf k.papers).eraseDups = tapes at *
  have all : L (w ++ x) = [] ++ (laidOut _ ++ L x) := (L_append ..).trans (congrArg (· ++ L x) e)
  have many : 35 ≤ (first ++ tapes.rightpad 24 .empty).length := by simp only [List.length_append, List.length_rightpad]; omega
  have last : stop (w ++ x) = (laidOut _).length := cut_end small 35 _ [] _ 0 many all
  obtain few | more := Nat.lt_or_ge 24 tapes.length |>.symm
  · rw [last, List.take_of_length_le (by simp only [List.length_append, List.length_rightpad]; omega), ← e, size_eq]
  exfalso
  rw [show cutUp (w ++ x) 35 0 = cutUp _ _ ([] : List UInt8).length from rfl, cut_parts small 35 _ [] _ many all] at read
  obtain ⟨l, t, r, len, rfl⟩ : ∃ l t r, List.length l = 24 ∧ tapes = l ++ t :: r := ⟨tapes.take 24, tapes[24], tapes.drop 25, by simp; omega, by simp⟩
  have pad : (l ++ t :: r).rightpad 24 .empty = l ++ t :: r := by simp [List.rightpad, len]
  have cut : (first ++ (l ++ t :: r)).take 35 = first ++ l := by rw [← List.append_assoc, List.take_left' (by simp [eleven, len])]
  rw [pad] at all read last; rw [cut] at read last; rw [List.drop_left' eleven] at read
  obtain rfl | m := read t (by simp); swap; · exact (List.nodup_append.1 distinct).2.2 _ m _ (.head _) rfl
  have := note_bytes (a := w ++ x) (named.trans_ne (by simp))
  rw [named, last, all, ← List.append_assoc first, show laidOut (_ ++ _ :: r) = laidOut _ ++ laidOut _ from List.flatMap_append, List.nil_append, List.append_assoc (laidOut _), List.drop_left,
    show ("b" ++ rest).toUTF8 = "b".toUTF8 ++ rest.toUTF8 from String.toByteArray_append, L_append, show L "b".toUTF8 = [98] by decide] at this
  cases (List.cons.inj this).1

attribute [local irreducible] writeKept readKept noteOf settings inBits KL.Hash.blake stated further listed hashed Kept.sealedAll sealsPass KL.Main.papers KL.Main.pinOf KL.Bridge.laidBy String.splitOn

theorem plain (a : String) : toString a = a := rfl

theorem papers_form {proofs once batch text tokens head T laid a} (h : keepPapers proofs once batch text tokens head T laid = some a) : ∃ k, ∃ tail : String,
    a = writeKept k ++ (head ++ tail).toUTF8 ∧ readKept a = some k ∧ ∀ head' : String, let a' := writeKept k ++ (head' ++ tail).toUTF8
      readKept a' = some k → keepPapers proofs once batch text tokens head' T laid = some a' := by
  have out {mid T' o} (h : keepOn (noted (head ++ mid)) readKept T' o = some a) : ∃ k, ∃ tail : String,
      a = writeKept k ++ (head ++ tail).toUTF8 ∧ readKept a = some k ∧ ∀ head' : String, let a' := writeKept k ++ (head' ++ tail).toUTF8
        readKept a' = some k → keepOn (noted (head' ++ mid)) readKept T' o = some a' := by
    obtain ⟨R, rfl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨tail, e⟩ : ∃ tail, ∀ n, noted (n ++ mid) (keptOf T' R) = writeKept (keptOf T' R) ++ (n ++ tail).toUTF8 :=
      ⟨_, fun n => by simp only [noted, plain, String.append_assoc, String.empty_append]; rfl⟩
    exact ⟨_, tail, e _, r, fun n r => by rw [keepOn, Option.bind_some]; dsimp only; rw [e, if_pos r]⟩
  unfold keepPapers at h ⊢
  simp only [plain, String.append_assoc, String.empty_append, String.append_empty] at h ⊢
  split at h <;> rename_i c
  · simp only [if_pos c]; exact out h
  · obtain ⟨q, m, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [if_neg c, m, Option.bind_some]; exact out h

theorem no_comma {a : String} (h : ',' ∉ a.toList) : a.splitOn ", " = [a] := split_plain fun k => h (k.subset (.head _))

theorem hex_plain (b) : ',' ∉ (KL.Main.hex b).toList := by
  have digit : ∀ x : UInt8, ',' ≠ (x >>> 4).toNat.digitChar ∧ ',' ≠ (x &&& 15).toNat.digitChar := by decide +kernel
  unfold KL.Main.hex
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, String.toList_push, List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨ih, (digit x).1⟩, (digit x).2⟩

theorem label_plain (text) : ',' ∉ (label text).toList := by
  have digit : ∀ x : UInt8, (KL.Bridge.nibble (x >>> 4)).toChar ≠ ',' ∧ (KL.Bridge.nibble (x &&& 15)).toChar ≠ ',' := by decide +kernel
  cases text; · simp [label]
  simp only [label, KL.Says.digest, KL.Bridge.hexDigest, KL.Bridge.hex, String.toList_append, String.toList_ofList, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  rintro (k | ⟨_, ⟨x, -, rfl | rfl⟩, k⟩); exacts [by simp at k, (digit x).1 k, (digit x).2 k]

theorem digits (n : ℕ) : ¬ (toString n).contains ", " := fun k => by
  have m : ',' ∈ Nat.toDigits 10 n := by simpa using (String.contains_string_iff.1 k).subset (show ',' ∈ _ by simp)
  exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) m) (by decide)

attribute [local irreducible] KL.Main.hex label keepPapers

theorem stored_at {pin src proofs once batch text tokens v sealed} (h : (keptSealedAll v pin src proofs once batch text tokens fun _ => sealed).isSome)
    (small : ∀ a ∈ keep pin src proofs once batch text tokens v, a.size < 2 ^ 64) {v' : String} (free : ¬ v'.contains ", ") :
    (keptSealedAll v' pin src proofs once batch text tokens fun _ => sealed).isSome := by
  obtain ⟨b, h⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨a, keeps, seals⟩ := Option.bind_eq_some_iff.1 h
  replace small := small a keeps
  have fit (v n : String) : fits none v n ↔ ∃ rest, n = "build " ++ v ++ "," ++ rest := by
    simp only [fits, or_true, and_true, decide_eq_true_eq, plain, String.startsWith_string_iff]
    exact ⟨fun ⟨t, e⟩ => ⟨.ofList t, String.toList_inj.1 (by rw [← e, String.toList_append (t := .ofList t), String.toList_ofList])⟩, fun ⟨t, e⟩ => ⟨t.toList, by rw [e, ← String.toList_append]⟩⟩
  let note (v tail : String) := "build " ++ v ++ ", " ++ ("pin " ++ KL.Main.hex (L pin) ++ ", " ++ (label text ++ ", " ++ tail))
  obtain ⟨k, tail, rfl, back, anew⟩ : ∃ k tail, a = writeKept k ++ (note v tail).toUTF8 ∧ readKept a = some k ∧ let a' := writeKept k ++ (note v' tail).toUTF8
      (readKept a' = some k → checked (noteOf a') = label text → keep pin src proofs once batch text tokens v' = some a') := by
    have form (v tail : String) : s!"build {v}, pin {KL.Main.hex (L pin)}, {label text}, line-up " ++ tail = note v ("line-up " ++ tail) := by
      simp only [note, plain, show ", pin " = ", " ++ "pin " by decide, show ", line-up " = ", " ++ "line-up " by decide, String.append_assoc]
    unfold KL.Entry.keep KL.Main.pinned at keeps ⊢
    replace keeps := (Option.filter_eq_some_iff.1 keeps).1
    obtain ⟨p, keeps⟩ := Option.ite_none_right_eq_some.1 keeps
    generalize KL.Main.papers src = x at keeps ⊢
    rcases x with _ | ⟨T, _ | _⟩; cases keeps; cases keeps
    obtain ⟨z, keeps⟩ := Option.ite_none_right_eq_some.1 keeps
    obtain ⟨k, tail, e, r, other⟩ := papers_form keeps
    refine ⟨k, _, form .. ▸ e, r, fun r c => Option.filter_eq_some_iff.2 ⟨?_, decide_eq_true c⟩⟩
    rw [← form] at r ⊢
    exact (if_pos p).trans ((if_pos z).trans (other _ r))
  simp only [sealingAll, told_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at seals
  obtain ⟨_, ⟨⟨named, -⟩, r⟩, k', s, pass, ⟨back', said, -, -, named'⟩, -⟩ := seals
  cases back.symm.trans r
  obtain ⟨rest, named⟩ := (fit ..).1 named
  obtain ⟨one, two⟩ := other_note (stop_of_small small back (named.trans (by rw [show "build " = "b" ++ "uild " by decide]; simp only [String.append_assoc]; rfl))) (note v' tail)
  obtain ⟨one', two'⟩ := other_note (stop_of_note said fun z => by obtain ⟨_, e⟩ := (fit ..).1 named'; simpa using congrArg String.toList (z.symm.trans e)) (onceNote (note v' tail) k')
  have first : ("build " ++ v').splitOn ", " = ["build " ++ v'] := split_plain fun k => free (String.contains_string_iff.2 (by
    simpa [List.infix_cons_iff, List.cons_prefix_cons] using k))
  obtain ⟨x, l, last⟩ := List.exists_cons_of_length_pos (split_pos tail)
  have parts : (note v' tail).splitOn ", " = ("build " ++ v') :: ("pin " ++ KL.Main.hex (L pin)) :: label text :: x :: l := by
    simp only [note, split_append, first, no_comma (label_plain _), last]
    rw [no_comma (by simp [hex_plain])]; rfl
  obtain ⟨more, longer⟩ : ∃ more, onceNote (note v' tail) k' = note v' tail ++ ", " ++ more := by
    generalize note v' tail = n
    exact ⟨_, by simp only [onceNote, sealedNote, plain, show ", oindex " = ", " ++ "oindex " by decide, String.append_assoc, String.empty_append]; rfl⟩
  have fits' (more) : fits none v' (note v' tail ++ more) := (fit ..).2 ⟨_, by simp only [note, show ", " = "," ++ " " by decide, String.append_assoc]; rfl⟩
  rw [keptSealedAll, anew (one.trans back) (by rw [two, checked, parts]; rfl), Option.bind_some]
  simp only [sealingAll, two, told_eq]
  rw [if_pos ⟨by simpa using fits' "", trivial⟩, one, back, Option.bind_some, s, Option.bind_some, if_pos pass, if_pos ⟨one'.trans back', two',
    by rw [checked, checked, longer, split_append, parts]; rfl, by rw [farOf, farOf, longer, split_append, parts]; rfl, by rw [longer, String.append_assoc]; exact fits' _⟩]
  rfl

end Proofs.Core.Versions
