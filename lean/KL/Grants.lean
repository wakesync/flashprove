-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Grants.lean: the check of the facts that a batch is granted: facts of the leaves that the string makes. -/
import KL.KlvStrings
import KL.KindPlanes
import KL.PublicFacts
namespace KL.Klv
open HashCore.F128 FlashProve.Compiler
/-- The closed list of matrices (plan/fixed.txt): S, A, k and c of each dealing, and the hashed sums. -/
def ladder : List (List ℕ) := [[2097152, 143, 9, 228, 8, 416, 8, 416, 11], [2646016, 227, 9, 288, 9, 288, 8, 536, 11], [2646016, 249, 9, 132, 9, 132, 8, 240, 10], [4194304, 143, 9, 228, 9, 228, 9, 228, 11],
  [4448256, 256, 10, 124, 9, 212, 9, 212, 10], [5292032, 125, 9, 132, 9, 132, 8, 240, 10], [7479296, 167, 10, 196, 10, 196, 10, 196, 10], [8388608, 149, 10, 220, 10, 220, 10, 220, 10],
  [8888320, 141, 10, 232, 10, 232, 10, 232, 10], [9420800, 123, 10, 268, 10, 268, 10, 268, 11], [11870208, 101, 10, 324, 10, 324, 10, 324, 11], [13320192, 211, 10, 156, 10, 156, 10, 156, 9],
  [15843328, 175, 10, 188, 10, 188, 10, 188, 9], [16777216, 149, 10, 220, 10, 220, 10, 220, 10], [17776640, 141, 10, 232, 10, 232, 10, 232, 10], [19955712, 117, 10, 280, 10, 280, 10, 280, 11],
  [21143552, 231, 10, 284, 10, 284, 10, 284, 10], [21151744, 111, 10, 268, 11, 148, 10, 268, 10], [22396928, 199, 10, 328, 10, 328, 10, 328, 11], [23732224, 191, 10, 344, 10, 344, 10, 344, 11],
  [25149440, 97, 10, 292, 11, 168, 11, 168, 10], [26632192, 191, 10, 344, 10, 344, 10, 344, 10], [26640384, 91, 10, 324, 11, 180, 11, 180, 10], [28229632, 87, 10, 344, 11, 188, 11, 188, 10],
  [33554432, 143, 10, 460, 10, 460, 10, 460, 11], [37666816, 241, 10, 488, 11, 272, 11, 272, 10], [44793856, 211, 10, 624, 10, 624, 10, 624, 11], [53264384, 95, 10, 688, 10, 688, 10, 688, 11],
  [67108864, 149, 10, 884, 10, 884, 10, 884, 11]]
variable (T : Papers)
/-- Nobody picks the strings of a matrix whose distance counts. -/
def closed : Bool := T.index.far.all fun f => (T.index.risk T.pair.config f).any (· ≤ 1012 / 1000 / 2 ^ 129) && match T.index.made.lookup (f.ids.headD 0) with
  | some (label, .matrix kind ..) => (T.kinds.find kind).any fun k => let name := k.slots :: k.range :: k.dealings.flatMap fun q => [q.1, q.2]
      k.skip = 0 ∧ k.tries = 8 ∧ T.index.labels[label]?.any (·.1 = name.flatMap (littleEndian 4)) ∧
      ∃ l ∈ ladder, k.shape.sides ≤ 2 ∧ l.dropLast = name ∧ (match f with | .part _ _ _ v _ => v | _ => 16) ∈ [16, l.getLastD 0]
  | _ => false
/-- The points, the errors and 0 have their shapes, and no sum names a branch. -/
abbrev shaped (x : ℕ × Code) : Prop := [indexZ, indexErrors, indexNought].map (T.part.data.lookup ·) = [some [1], some [x.2.n - 1, x.1 - 1], some [x.2.len - 1, x.1 - 1]] ∧ T.index.picks = []
/-- No file gives these leaves an entry, the function doesn't read what a key fills, and the facts on it name one code. -/
def blank : Bool := (∀ i ∈ [indexErrors, indexNought, indexZ, indexWord, indexRows, indexAns, indexColumns], T.data.lookup i = none ∧ i ∉ T.lists.map (·.1) ∧ i ∉ T.index.made.map (·.1)) ∧ T.pair.unkeyed ∧ (indexZ ∈ T.part.book.base → T.index.words ≠ [] ∧ T.index.reads = []) ∧
  ∀ x ∈ T.index.words, (∀ q ∈ T.index.words, q = x) ∧ 0 < x.1 ∧ x.2.johnson ∧ x.2.skip = 0 ∧ errSample (2 * x.1) x.2 ≤ 1 / 2 ^ 140 ∧ shaped T x
def granting : Bool := T.index.granted.all (fun f => T.part.door.or (∀ G : Ground p128, G.gen = T.kinds.gen p128 → ∀ raw data, f.Says G (make G raw T.index.made data) 0) (T.kinds.grants T.index.made f) || Public.grants f) && blank T
/-- The safeguard's one-time side reads no leaf that the string makes. -/
def unfed : Bool := ∀ i ∈ T.guard.part.book.base, i ∉ T.index.made.map (·.1)
def grants : Bool := (told "closed list" ((some ()).filter fun _ => closed T)).isSome && (granting T && unfed T)
theorem grants_unfed (h : grants T) : ∀ i ∈ T.guard.part.book.base, i ∉ T.index.made.map (·.1) := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).2
theorem grants_blank (h : grants T) : (∀ i ∈ [indexErrors, indexNought, indexZ, indexWord, indexRows, indexAns, indexColumns], T.data.lookup i = none ∧ i ∉ T.lists.map (·.1) ∧ i ∉ T.index.made.map (·.1)) ∧ T.pair.unkeyed :=
  (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1).2).imp_right And.left
/-- The granted facts speak of one code, whose sample seldom fails. -/
theorem grants_words (h : grants T) : ∀ x ∈ T.index.words, (∀ q ∈ T.index.words, q = x) ∧ 0 < x.1 ∧ x.2.johnson ∧ x.2.skip = 0 ∧ errSample (2 * x.1) x.2 ≤ 1 / 2 ^ 140 ∧ shaped T x :=
  (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1).2).2.2.2
/-- Texts with points have these facts, and carry claims on the safeguard's rows alone. -/
theorem grants_keyed (h : grants T) (k : indexZ ∈ T.part.book.base) : T.index.words ≠ [] ∧ T.index.reads = [] :=
  (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1).2).2.2.1 k
theorem grants_rootless (h : grants T) : T.data.lookup indexWord = none := ((grants_blank T h).1 _ (by decide)).1
/-- These data are 0 where the texts give none. -/
def Blank (data : Leaves (ZMod p128)) : Prop := grants T → ∀ i ∈ [indexErrors, indexNought, indexZ, indexWord, indexRows, indexAns, indexColumns], data i = 0
theorem leaves_none {D : Data} {i} (h : D.lookup i = none) (part) : D.leaves part i = 0 := funext fun l => by simp [Data.leaves, Data.rep, h, Act.seen, Run.Rep.val, Act.toZ0]
theorem blank_plain (part) : Blank T (T.data.leaves part) := fun b i m => leaves_none ((grants_blank T b).1 i m).1 _
theorem blank_under (b part) : Blank T ((T.under b).data.leaves part) := fun k i m => leaves_none (by
  have (g : ℕ × Bool × Array ℕ → Datum) : (T.lists.map fun q => (q.1, g q)).lookup i = none :=
    List.lookup_eq_none_iff.2 (List.forall_mem_map.2 fun q u => by simpa using fun e : i = q.1 => ((grants_blank T k).1 i m).2.1 (e ▸ List.mem_map_of_mem u))
  simp only [Papers.under, List.lookup_append, this, ((grants_blank T k).1 i m).1]; rfl) _
theorem grants_ok (h : grants T) {G : Ground p128} (gen : G.gen = T.kinds.gen p128) (raw data) (none : Blank T data) : ∀ f ∈ T.index.granted, f.Says G (make G raw T.index.made data) 0 := fun f m =>
  (Bool.or_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1).1 f m)).elim (Door.or_ok · (fun k _ gen raw data => Run.Kinds.grants_ok gen raw data k) G gen raw data) fun a =>
    have z i u := (make_old ((grants_blank T h).1 i u).2.2).trans (none h i u)
    Public.holds_plain a (z _ (by decide)) (z _ (by decide))
end KL.Klv
