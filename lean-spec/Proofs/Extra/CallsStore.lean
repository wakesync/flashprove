-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.VerifierCallWithSlots
import KL.FinalOnceHonest
import KL.FinalOnceTaken
import Proofs.Core.Bridge
import Proofs.Core.Versions

/-! For a description that passes its check, both files are written. -/

namespace Proofs.Calls.Store
open KL.Klv hiding fits checked plain
open KL.Entry Proofs.Picked Proofs.Core.Versions
open Quick.Run (L)

theorem pieces_head (m r) : ∃ x l, pieces m r = (m ++ x) :: l := by
  fun_induction pieces m r with
  | case1 m c d r h ih => exact ⟨[], _, by rw [List.append_nil]⟩
  | case2 m c d r h ih => obtain ⟨x, l, e⟩ := ih; exact ⟨c :: x, l, by simpa using e⟩
  | case3 m r h => exact ⟨r, [], rfl⟩

theorem pieces_plain (p : List Char) (plain : ',' ∉ p) (m r) : pieces m (p ++ r) = pieces (m ++ p) r := by
  induction p generalizing m with
  | nil => simp
  | cons c p ih =>
    rw [show m ++ c :: p = m ++ [c] ++ p by simp, ← ih fun k => plain (.tail _ k), List.cons_append]
    obtain _ | ⟨d, t⟩ := p ++ r
    · simp [pieces]
    · rw [pieces, if_neg fun k : c = ',' ∧ d = ' ' => plain (k.1 ▸ .head _)]

theorem split_head {p s : String} (plain : ',' ∉ p.toList) (pre : p.toList <+: s.toList) : ∃ x l, s.splitOn ", " = x :: l ∧ p.toList <+: x.toList := by
  obtain ⟨r, e⟩ := pre
  obtain ⟨x, l, k⟩ := pieces_head p.toList r
  exact ⟨_, _, by rw [split_eq, ← e, pieces_plain _ plain, List.nil_append, k, List.map_cons], x, by simp⟩

theorem first_piece {v : String} (free : ¬ v.contains ", ") : ("build " ++ v).splitOn ", " = ["build " ++ v] := split_plain fun k => free (String.contains_string_iff.2 (by
  simpa [List.infix_cons_iff, List.cons_prefix_cons] using k))


theorem name_starts (U : KL.Ends.Lineup) (rest) : ∃ p ∈ ["line-up m", "line-up t", "line-up e", "line-up h", "line-up far "],
    p.toList <+: "line-up ".toList ++ (U.name.toList ++ ' ' :: rest) ∧ (U.afar ↔ p = "line-up far ") := by
  cases U
  case menu P D => exact ⟨"line-up m", by simp, by unfold KL.Ends.Lineup.name; dsimp only; split <;> simp, by simp [KL.Ends.Lineup.afar]⟩
  case ten => exact ⟨"line-up t", by simp, by simp [KL.Ends.Lineup.name], by simp [KL.Ends.Lineup.afar]⟩
  case far => exact ⟨"line-up far ", by simp, by simp [KL.Ends.Lineup.name, plain], by simp [KL.Ends.Lineup.afar]⟩
  case hybrid => exact ⟨"line-up h", by simp, by simp [KL.Ends.Lineup.name, plain], by simp [KL.Ends.Lineup.afar]⟩
  all_goals exact ⟨"line-up e", by simp, by simp [KL.Ends.Lineup.name, plain], by simp [KL.Ends.Lineup.afar]⟩

theorem far_piece (T laid more) : ∃ x l, ("line-up " ++ (settings T laid ++ more)).splitOn ", " = x :: l ∧
    (if x.startsWith "line-up " ∧ x ≠ "line-up none" then some (x.startsWith "line-up far ") else none) = some laid.lineup.afar := by
  obtain ⟨rest, e⟩ := settings_eq T laid more
  obtain ⟨p, m, pre, far⟩ := name_starts laid.lineup _
  rw [← e, ← String.toList_append] at pre
  generalize laid.lineup.afar = z at far
  obtain ⟨x, l, k, t, u⟩ := split_head (by revert m; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl | rfl) <;> simp) pre
  refine ⟨x, l, k, ?_⟩
  rw [Option.ite_none_right_eq_some, Option.some.injEq, Bool.eq_iff_iff (b := z), far]
  simp only [ne_eq, ← String.toList_inj, String.startsWith_string_iff, ← u]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  obtain rfl | rfl | rfl | rfl | rfl := m <;> simp

attribute [local irreducible] writeKept readKept noteOf settings inBits KL.Hash.blake stated further listed hashed Kept.sealedAll sealsPass KL.Main.papers KL.Main.pinOf KL.Bridge.laidBy String.splitOn

theorem papers_form {proofs once batch text tokens head T laid a} (h : keepPapers proofs once batch text tokens head T laid = some a) : ∃ k, ∃ more : String,
    a = writeKept k ++ (head ++ (settings T laid ++ more)).toUTF8 ∧ readKept a = some k ∧ ∀ head' : String, let a' := writeKept k ++ (head' ++ (settings T laid ++ more)).toUTF8
      readKept a' = some k → keepPapers proofs once batch text tokens head' T laid = some a' := by
  have out {s mid T' o} (h : keepOn (noted (head ++ (s ++ mid))) readKept T' o = some a) : ∃ k, ∃ tail : String,
      a = writeKept k ++ (head ++ (s ++ tail)).toUTF8 ∧ readKept a = some k ∧ ∀ head' : String, let a' := writeKept k ++ (head' ++ (s ++ tail)).toUTF8
        readKept a' = some k → keepOn (noted (head' ++ (s ++ mid))) readKept T' o = some a' := by
    obtain ⟨R, rfl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨tail, e⟩ : ∃ tail, ∀ n, noted (n ++ (s ++ mid)) (keptOf T' R) = writeKept (keptOf T' R) ++ (n ++ (s ++ tail)).toUTF8 :=
      ⟨_, fun n => by simp only [noted, plain, String.append_assoc, String.empty_append]; rfl⟩
    exact ⟨_, tail, e _, r, fun n r => by rw [keepOn, Option.bind_some]; dsimp only; rw [e, if_pos r]⟩
  unfold keepPapers at h ⊢
  simp only [plain, String.append_assoc, String.empty_append, String.append_empty] at h ⊢
  split at h <;> rename_i c
  · simp only [if_pos c]; exact out h
  · obtain ⟨q, m, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [if_neg c, m, Option.bind_some]; exact out h

attribute [local irreducible] KL.Main.hex label keepPapers

theorem named_at {pin src proofs once batch text tokens v sealed} (h : (keptSealedAll v pin src proofs once batch text tokens fun _ => sealed).isSome)
    (small : ∀ a ∈ keep pin src proofs once batch text tokens v, a.size < 2 ^ 64) {v' : String} (free : ¬ v'.contains ", ") :
    ∃ a ∈ keepNamed pin src proofs once batch text tokens v', ∃ r, noteOf a = "build " ++ v' ++ ", " ++ r := by
  obtain ⟨b, h⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨a, keeps, seals⟩ := Option.bind_eq_some_iff.1 h
  replace small := small a keeps
  let note (v tail : String) := "build " ++ v ++ ", " ++ ("pin " ++ KL.Main.hex (L pin) ++ ", " ++ (label text ++ ", " ++ tail))
  obtain ⟨k, T, more, rfl, back, anew⟩ : ∃ k T more, let tail := "line-up " ++ (settings T (KL.Bridge.laidBy (KL.Main.laidOf src)) ++ more)
      a = writeKept k ++ (note v tail).toUTF8 ∧ readKept a = some k ∧ let a' := writeKept k ++ (note v' tail).toUTF8
      (readKept a' = some k → checked (noteOf a') = label text → keep pin src proofs once batch text tokens v' = some a') := by
    have form (v tail : String) : s!"build {v}, pin {KL.Main.hex (L pin)}, {label text}, line-up " ++ tail = note v ("line-up " ++ tail) := by
      simp only [note, plain, show ", pin " = ", " ++ "pin " by decide, show ", line-up " = ", " ++ "line-up " by decide, String.append_assoc]
    unfold keep KL.Main.pinned at keeps ⊢
    replace keeps := (Option.filter_eq_some_iff.1 keeps).1
    obtain ⟨p, keeps⟩ := Option.ite_none_right_eq_some.1 keeps
    generalize KL.Main.papers src = x at keeps ⊢
    rcases x with _ | ⟨T, _ | _⟩; cases keeps; cases keeps
    obtain ⟨z, keeps⟩ := Option.ite_none_right_eq_some.1 keeps
    obtain ⟨k, tail, e, r, other⟩ := papers_form keeps
    refine ⟨k, T, tail, form .. ▸ e, r, fun r c => Option.filter_eq_some_iff.2 ⟨?_, decide_eq_true c⟩⟩
    rw [← form] at r ⊢
    exact (if_pos p).trans ((if_pos z).trans (other _ r))
  obtain ⟨x, l, last, far⟩ := far_piece T (KL.Bridge.laidBy (KL.Main.laidOf src)) more
  generalize "line-up " ++ (settings T (KL.Bridge.laidBy (KL.Main.laidOf src)) ++ more) = tail at *
  simp only [sealingAll, told_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at seals
  obtain ⟨_, ⟨⟨named, -⟩, -⟩, -⟩ := seals
  obtain ⟨t, named⟩ := String.startsWith_string_iff.1 (of_decide_eq_true named).1
  obtain ⟨one, two⟩ := other_note (stop_of_small small back (rest := "uild " ++ v ++ "," ++ .ofList t) (String.toList_inj.1 (by rw [← named]; simp [plain]))) (note v' tail)
  have parts : (note v' tail).splitOn ", " = ("build " ++ v') :: ("pin " ++ KL.Main.hex (L pin)) :: label text :: x :: l := by
    simp only [note, split_append, first_piece free, no_comma (label_plain _), last]
    rw [no_comma (by simp [hex_plain])]; rfl
  refine ⟨_, Option.filter_eq_some_iff.2 ⟨anew (one.trans back) (by rw [two, checked, parts]; rfl), decide_eq_true ?_⟩, _, two⟩
  rw [two, farOf, parts, farIn_eq]; exact far

open KL in
attribute [local irreducible] KL.Entry.sealingAll KL.Klv.Kept.sealed in
/-- A file that was sealed once has the form that seals ask. -/
theorem sealable_of {S : KL.Final.Setup} {version kept other out} (keeps : S.KeptAs version kept) (seals : Entry.sealingAll version (Hash.blake false kept) kept other = some out) : Entry.sealableAll kept := by
  obtain ⟨R, ready, r⟩ := Final.Once.Proof.read keeps
  obtain ⟨-, k, a, k', s, -⟩ := Entry.sealingAll_some seals
  obtain rfl : keptOf S.schedules R = k := Option.some.inj (r.symm.trans a)
  obtain ⟨-, k₁, s₁, u, x, sx, y, sy, -⟩ := all_some s
  have any := Final.Once.Proof.sealed_any [] (Option.isSome_of_mem s₁)
  obtain ⟨_, _, _, -, -, ⟨-, -, z, -⟩, -, rfl⟩ := sealed_some s₁
  have fit {h : Half} {A link stamp x} (s : h.sealed A link stamp = some x) (near : h.part.near.isSome) : h.fit A := by
    unfold Half.sealed at s; split at s
    · rename_i e; rw [e] at near; cases near
    exact (Option.ite_none_right_eq_some.1 s).1.1
  have o : (keptOf S.schedules R).papers.open := by
    have := grants_rootless _ (Final.Keyed.Proof.granting S S.accepted)
    exact decide_eq_true ⟨by show S.schedules.root = []; unfold Papers.root; rw [this], Option.isSome_of_eq_some z⟩
  have f : (keptOf S.schedules R).formedOnce := decide_eq_true ⟨u, fit sx, fit sy⟩
  simp [Entry.sealableAll, r, told_eq, any, o, f]

open Statements in
attribute [local irreducible] keep keepNamed sealingAll sealableAll in
theorem both {raw : RawVerifierDescription} {v} (h : (raw.cached v).isSome)
    (small : ∀ a ∈ keep raw.pin raw.texts raw.certificates raw.oneTimeNames raw.batchNames raw.statement raw.tokens v, a.size < 2 ^ 64) {v' : String} (free : ¬ v'.contains ", ") :
    ∃ a, (keepNamed raw.pin raw.texts raw.certificates raw.oneTimeNames raw.batchNames raw.statement raw.tokens v').filter sealableAll = some a ∧
      ∃ b, sealingAll v' (KL.Hash.blake false a) a raw.indexCommitments = some b := by
  obtain ⟨a, named, r, note⟩ := named_at h small free
  obtain ⟨b, stored⟩ := Option.isSome_iff_exists.1 (stored_at h small free)
  obtain ⟨S, read, -⟩ := setup_of_stored (raw := raw) stored
  have keeps := (keepNamed_eq named).1
  rw [keptSealedAll, keeps, Option.bind_some] at stored
  have kept : S.KeptAs v' a := ⟨_, _, _, _, read.1, by rw [show S.certificates = _ from read.2.1, show S.oneTimeNames = _ from read.2.2.1, show S.batchNames = _ from read.2.2.2.1]; exact keeps⟩
  exact ⟨a, Option.filter_eq_some_iff.2 ⟨named, sealable_of kept stored⟩, b, stored⟩

end Proofs.Calls.Store
