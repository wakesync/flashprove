-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cutting strings, on lists of characters. -/
import Consts.Str
import Consts.Digest.Unfolded
open KL.Dsl String.Slice Pattern Pattern.Model
namespace Consts.Digest
def erased (mark l : List Char) : List Char := let x := cutAt mark 0 l; x.1 ++ x.2.flatten
theorem cut_skip {mark} : ∀ (a t : List Char), cutAt mark a.length (a ++ t) = cutAt mark 0 t
  | [], _ => rfl
  | _ :: a, t => cut_skip a t
theorem erased_from {pat : String} (some : pat ≠ "") {s : String.Slice} {p : s.Pos} {l} (h : IsValidSearchFrom pat p l) {f : String → SearchStep s → String}
    (x : ∀ a u v, f a (.matched u v) = a) (y : ∀ a u v k, f a (.rejected u v) = a ++ (s.slice u v k).copy) :
    ∀ a, (l.foldl f a).toList = a.toList ++ erased pat.toList (s.sliceFrom p).copy.toList := by
  induction h with
  | endPos => simp [erased, cutAt]
  | matched m _ ih =>
    obtain ⟨_, t, b, c⟩ := ForwardSliceSearcher.isLongestMatchAt_iff_splits.1 (ForwardStringSearcher.isLongestMatchAt_iff_isLongestMatchAt_toSlice.1 m)
    intro a; rw [List.foldl_cons, x, ih, b.copy_sliceFrom_eq, c.copy_sliceFrom_eq, String.toList_append, String.copy_toSlice]
    obtain ⟨d, r, e⟩ := List.exists_cons_of_ne_nil (show pat.toList ≠ [] by simpa)
    simp [e, erased, cutAt, cut_skip]
  | @mismatched _ u v lt no _ ih =>
    intro a; rw [List.foldl_cons, y _ _ _ (Std.le_of_lt lt), ih, String.toList_append, List.append_assoc]; congr 1
    generalize Std.le_of_lt lt = le; clear lt
    induction u using Pos.next_induction with
    | endPos => obtain rfl := Std.le_antisymm le (Pos.le_endPos _); simp
    | next u ne ih =>
      obtain lt | rfl := Std.le_iff_lt_or_eq.1 le; swap; · simp
      have z := u.splits_next_right ne
      have : ¬pat.toList <+: u.get ne :: (s.sliceFrom (u.next ne)).copy.toList := fun ⟨t, e⟩ => no u (Std.le_refl _) lt (ForwardStringSearcher.matchesAt_iff_toSlice.2
        (ForwardSliceSearcher.matchesAt_iff_splits.2 ⟨_, .ofList t, by convert z using 1; exact String.toList_inj.1 (by simpa using e)⟩))
      rw [copy_slice_eq_append_of_lt lt, z.copy_sliceFrom_eq, String.toList_append, List.append_assoc, ih (fun q b => no q (Std.le_trans (Std.le_of_lt (by simp)) b))]
      simp [erased, cutAt, this]
theorem replace_eq (s : String) {pat : String} (some : pat ≠ "") : s.replace pat "" = .ofList (erased pat.toList s.toList) := by
  refine String.toList_inj.1 ?_; unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList, erased_from some ((ForwardStringSearcher.lawfulToForwardSearcherModel some).1 _) (by simp; rfl) fun a u v k => by simp [String.Slice.slice!, k]]; simp
def splitStep := unfolded% String.splitOnAux String.splitOnAux
noncomputable def split := (unfolded% String.splitOn String.splitOnAux) (Nat.rec String.splitOnAux (fun _ => splitStep) 400)
@[swift] theorem split_eq : @String.splitOn = @split := by
  have : ∀ n : ℕ, String.splitOnAux = Nat.rec String.splitOnAux (fun _ => splitStep) n := Nat.rec rfl fun n ih => .trans (by funext s t b i j r; exact String.splitOnAux.eq_def ..) (congrArg splitStep ih)
  rw [split, ← this]; rfl
def readInt (s : String) : Option ℤ := let l := s.toList; let n : ℤ := if l.head? = some '-' then -Nat.ofDigitChars 10 l.tail 0 else Nat.ofDigitChars 10 l 0
  if s = n.repr then some n else s.toInt?
@[swift] theorem readInt_eq : @String.toInt? = @readInt := funext fun s => by
  unfold readInt; extract_lets l n; split; exacts [(congrArg _ ‹_›).trans (Int.toInt?_repr n), rfl]
end Consts.Digest
