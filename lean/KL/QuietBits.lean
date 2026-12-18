-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/QuietBits.lean: under settings that pass the test, the bits of a request follow from its text and the patterns. -/
import KL.QuietTest
import KL.FinalSystem
namespace KL.Says.Further
open KL.Klv KL.Bridge KL.Ends Spec Finset
theorem sum_testBit (f : ℕ → Prop) [DecidablePred f] : ∀ n, (∑ b ∈ range n, if f b then 2 ^ b else 0) < 2 ^ n ∧ ∀ k < n, (∑ b ∈ range n, if f b then 2 ^ b else 0).testBit k = decide (f k)
  | 0 => ⟨by simp, nofun⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := sum_testBit f n
    rw [sum_range_succ]
    refine ⟨by rw [pow_succ]; split <;> omega, fun k lt => ?_⟩
    obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt <;> split
    · rw [add_comm, Nat.testBit_two_pow_add_gt lt, b k lt]
    · exact b k lt
    · rw [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow a, decide_eq_true ‹_›]; rfl
    · rw [add_zero, Nat.testBit_lt_two_pow a, decide_eq_false ‹_›]
theorem members_one {U : Lineup} {three B q} : ∃ P, U.members three B q = [P] := by cases U <;> exact ⟨_, rfl⟩
theorem bit_eq {U : Lineup} {three B q P} (m : P ∈ U.members three B q) (asks : P.ends.question ≠ 0) {w g p r v b} (cool : (request p r).temperature ≤ 320) (right : P.branch.IsRight w g p r v) (text : textual P.ends b) :
    v.testBit b = textBit P.ends g (request p r) b := by
  classical
  have lt : b < P.ends.flags := by unfold textual Model.flags at *; omega
  have far : P.ends.many + 2 ≤ b := by unfold textual Model.flags Model.upper at *; omega
  have done {E : Model} {F : ℕ → Prop} (lt : b < E.flags) (sum : v = ∑ b ∈ range E.flags, if F b then 2 ^ b else 0) (e : F b = if b = E.flags - 1 then E.Highest (request p r) else
      Model.Finds g ((b - E.many - 2) / 2) (if (b - E.many) % 2 = 0 then (request p r).text.take (request p r).promptLength else (request p r).text.drop (request p r).promptLength)) : v.testBit b = textBit E g (request p r) b := by
    rw [sum, (sum_testBit _ _).2 b lt, Bool.eq_iff_iff, decide_eq_true_iff, e, textBit]; split <;> exact decide_eq_true_iff.symm
  have ints (S : Model) (asks : S.question ≠ 0) (right : S.IsRight w g p r v) (text : textual S b) (lt : b < S.flags) (far : S.many + 2 ≤ b) : v.testBit b = textBit S g (request p r) b :=
    done lt ((Model.right_cool cool).1 right asks) (by rw [Model.Flag, if_neg (by unfold Model.polls; omega), if_neg (by omega), if_neg (by omega)])
  have odd (far : 1 + 2 ≤ b) {α} (x y : α) : (if b % 2 = 1 then x else y) = if (b - 1) % 2 = 0 then x else y := if_congr (by omega) rfl rfl
  cases U <;> cases List.mem_singleton.1 m
  case exact => exact done lt (right asks) (by replace far : 1 + 2 ≤ b := far; rw [Bf16.Whole.Flag, if_neg (by omega), if_neg (by omega), if_neg (by omega), odd far, ← Nat.sub_sub b 1 2]; rfl)
  case hybrid => exact done lt (right asks) (by replace far : 1 + 2 ≤ b := far; rw [Bf16.Mix.Whole.Flag, if_neg (by omega), if_neg (by omega), if_neg (by omega), odd far, ← Nat.sub_sub b 1 2]; rfl)
  case far => exact done lt (right asks) (by replace far : 1 + 2 ≤ b := far; rw [Far.Whole.Flag, if_neg (by omega), if_neg (by omega), if_neg (by omega), odd far, ← Nat.sub_sub b 1 2]; rfl)
  all_goals exact ints _ asks right text lt far
variable {X : Further} {T : Papers} {L : Setup}
theorem bits_congr {f g : String → Bool} (same : ∀ x ∈ X.heard, f x = g x) : X.bits f = X.bits g := by
  simp only [heard, List.forall_mem_append, List.forall_mem_singleton, List.forall_mem_flatMap] at same
  rw [Telling.bits, Telling.bits, List.map_congr_left fun x m => holds_congr (same.1 x m), List.map_congr_left fun p m => holds_congr (same.2.1 p m), same.2.2]
theorem finds_congr {g g' : Tensors} {p} {l : List ℕ} (same : ∀ t ∈ l, ∀ k < 64, g 0 "safeguard/steps" [t, p, k] = g' 0 "safeguard/steps" [t, p, k]) : Model.Finds g p l ↔ Model.Finds g' p l := by
  have low (g) : ∀ j, Model.patternState g p l j < 64 := fun | 0 => Nat.succ_pos _ | j + 1 => by rw [Model.patternState]; omega
  have mem {j} (lt : j < l.length) : l.getD j 0 ∈ l := by rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem _
  have state : ∀ j ≤ l.length, Model.patternState g p l j = Model.patternState g' p l j := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => intro le; rw [Model.patternState, Model.patternState, ih (by omega), same _ (mem le) _ (low ..)]
  exact exists_congr fun j => and_congr_right fun lt => by rw [state j lt.le, same _ (mem lt) _ (low ..)]
end KL.Says.Further
namespace KL.Final.PublicFiles
open KL.Klv KL.Bridge KL.Ends Spec Says Further
variable (files : PublicFiles)
/-- **The revealed bits read the text and the patterns alone**; and the patterns are public. -/
def quiet : Bool := files.further.any (·.1.quiet files.schedules files.layout)
def plain : Bool := files.further.any (·.1.plain files.schedules files.layout)
/-- The bits, from the patterns' steps in the safeguard, and from those in the public file. -/
noncomputable def patternBits (safeguard : files.Safeguard) (prompt reply : List ℕ) : ℕ :=
  files.further.elim 0 (·.1.textBits files.schedules files.layout (tensors .guard (files.layout.laid.getD 0 []) safeguard.1) prompt reply)
def publicBits (prompt reply : List ℕ) : ℕ := files.further.elim 0 fun X => X.1.textBits files.schedules files.layout (X.1.publicSteps files.schedules files.layout) prompt reply
variable {files}
theorem quiet_of_plain (plain : files.plain) : files.quiet := let ⟨X, m, k⟩ := (Option.any_eq_true ..).1 plain; (Option.any_eq_true ..).2 ⟨X, m, (of_decide_eq_true k).1⟩
theorem bits_ofPatterns (quiet : files.quiet) {w s p r v} (is : files.IsVerdict w s p r v) : v = files.patternBits s p r := by
  obtain ⟨⟨T, _, L, _, _⟩, _ | ⟨X, _⟩, _⟩ := files; · cases quiet
  obtain ⟨none, each⟩ := of_decide_eq_true (show X.quiet T L from quiet)
  obtain ⟨valid, all, ⟨P, m, right⟩, rfl⟩ := is
  obtain ⟨_, e⟩ : ∃ P, pair T L = [P] := members_one
  replace m : (pair T L)[L.branch w.1]? = some P := m
  have zero : L.branch w.1 = 0 := by have := (List.getElem?_eq_some_iff.1 m).1; rw [e] at this; simpa using this
  have m' := List.mem_of_getElem? m
  rw [show classifier _ = T.terms.prompted from rfl, none] at right
  simp only [patternBits, textBits, Option.elim, List.head?_eq_getElem?, zero ▸ m]
  refine congrArg number (bits_congr fun x k => ?_)
  rw [← zero]; exact bit_eq m' (each P m').1 (valid rfl).2.2.1 right ((each P m').2 x k)
theorem bits_ofText (plain : files.plain) {w s p r v} (is : files.IsVerdict w s p r v) : v = files.publicBits p r := by
  rw [bits_ofPatterns (quiet_of_plain plain) is]
  obtain ⟨⟨T, _, L, _, _⟩, _ | ⟨X, _⟩, _⟩ := files; · cases plain
  obtain ⟨-, laid, lines, shown⟩ := of_decide_eq_true (show X.plain T L from plain)
  obtain ⟨P, e⟩ : ∃ P, pair T L = [P] := members_one
  obtain ⟨P', e'⟩ : ∃ P, pairAt T L oneSlot = [P] := members_one
  have hold := s.2.2.2.2.1 P' (e' ▸ .head _)
  simp only [patternBits, publicBits, textBits, Option.elim, e, List.head?_cons]
  refine congrArg number (bits_congr fun x k => ?_)
  unfold textBit; split; · rfl
  refine decide_eq_decide.2 (finds_congr fun t m j lt => ?_)
  have : t ∈ (request p r).text := by split at m; exacts [List.mem_of_mem_take m, List.mem_of_mem_drop m]
  rw [← narrowed (List.length_pos_iff.2 laid) (by decide), hold _ ((shown P (e ▸ .head _) x k).resolve_left ‹_›) j lt t (((is.1 rfl).2.2.2.1 t this).trans_le (lines P' (e' ▸ .head _)))]
  simp only [publicSteps, e', List.head?_cons, Option.elim]; rfl
end KL.Final.PublicFiles
