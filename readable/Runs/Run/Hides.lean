-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The test of hiding, with searches among few entries. -/
import Run.Keys
noncomputable section
namespace Readable.Kernel
open List
variable {β : Type}
def oddPlace (k d : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight k d) 2) 1
def halved (key : β → ℕ) (d : ℕ) (b : Bool) : List β → List β :=
  List.rec [] fun q _ r => cond (oddPlace (key q) d) (cond b (q :: r) r) (cond b r (q :: r))
/-- The entries whose keys have the low bits of a. The kernel keeps the lists on the way. -/
def nearby (key : β → ℕ) (a d : ℕ) : List β → List β :=
  Nat.rec reverse (fun d r l => cond (oddPlace a d) (r (halved key d true l)) (r (halved key d false l))) d
theorem nearby_eq (key : β → ℕ) (a d) : ∃ g, (∀ q, key q = a → g q) ∧ ∀ l, nearby key a d l = l.reverse.filter g := by
  have h d b l : halved key d b l = l.filter fun q => oddPlace (key q) d == b := by
    induction l with | nil => rfl | cons q _ ih => rw [filter_cons, ← ih]; show cond _ _ _ = _; cases oddPlace (key q) d <;> cases b <;> rfl
  induction d with
  | zero => exact ⟨fun _ => true, fun _ _ => rfl, fun l => (filter_true _).symm⟩
  | succ d ih =>
    obtain ⟨g, u, v⟩ := ih
    refine ⟨fun q => g q && oddPlace (key q) d == oddPlace a d, fun q e => by simp [u q e, e], fun l => ?_⟩
    show cond _ (nearby ..) (nearby ..) = _; cases oddPlace a d <;> simp only [cond, v, h, ← filter_reverse, filter_filter]
theorem nearby_filter (key : β → ℕ) (a d l) : (nearby key a d l).filter (key · = a) = l.reverse.filter (key · = a) := by
  obtain ⟨g, u, v⟩ := nearby_eq key a d; rw [v, filter_filter]; exact filter_congr fun q _ => by simpa using u q
theorem nearby_lookup (a d) (l : List (ℕ × β)) : (nearby Prod.fst a d l).lookup a = l.reverse.lookup a := by
  have k (l : List (ℕ × β)) : l.lookup a = ((l.filter (·.1 = a)).head?).map (·.2) := by
    induction l with | nil => rfl | cons x _ ih => by_cases e : x.1 = a <;> simp [lookup, e, ih, Ne.symm, beq_false_of_ne]
  rw [k, k, nearby_filter]
theorem nearby_mem (a d) (l : List ℕ) : a ∈ nearby id a d l ↔ a ∈ l := by simpa using congrArg (a ∈ ·) (nearby_filter id a d l)
/-- All lists are newest first. -/
def narrowed (y : Shown) (id f : ℕ) : Shown :=
  ⟨nearby (·.2.1) id 12 y.answers, nearby (·.2.1) id 12 y.opened, nearby (·.1) f 12 y.oracles, nearby (·.1) id 14 y.points.reverse, y.revealed⟩
def fitsNear (y : Shown) (rows : ℕ) (q : Step × ℕ × Covered) : Bool :=
  (narrowed y q.2.1 (match q.2.2 with | .answers f _ => f | _ => 0)).fits rows q
theorem fitsNear_eq (y : Shown) (rows q) :
    fitsNear y rows q = Shown.fits ⟨y.answers.reverse, y.opened.reverse, y.oracles.reverse, y.points, y.revealed⟩ rows q := by
  obtain ⟨s, i, c⟩ := q
  cases s <;> cases c <;> try rfl
  all_goals
    refine decide_eq_decide.2 (and_congr_right ?_); rintro rfl
    simp only [Shown.message, Shown.oracle, narrowed, nearby_lookup, reverse_reverse, nearby_filter fun q : ℕ × ℕ × ℕ => q.2.1]
variable (P : Program) (places : ℕ)
def spoken := P.record.said.filter (·.speaks)
def shown := shownBy P.record.said P.record.covers P.record.points P.revealed
/-- The test of a batch in six parts. Four of them share the messages. -/
def hidesPart : ℕ → Bool
  | 4 => let covers := P.record.covers; let y := shown P
    ((spoken P).length = covers.length ∧ covers.length ≤ 2 ^ 22 ∧ (covers.filterMap fun | (_, .late q) => some q | _ => none).dedup.length ≤ 2 ^ 12) ∧
    (∀ q ∈ y.opened, KL.width q.1 = 16) ∧ y.answers.filter (·.2.1 = KL.copy) = [] ∧ ((y.opened.filter (·.2.1 = KL.given)).map (·.2.2)).sum ≤ places
  | 5 => P.record.ahead.all fun | .send id _ | .query id .. => id ∉ nearby _root_.id id 2 P.revealed | _ => true
  | j => ((spoken P).zip P.record.covers).all fun q => q.2.1 / 1024 % 4 = j → fitsNear (shown P) 0 q
theorem hides_of (h : ∀ j < 6, hidesPart P places j) : P.hides [] 0 places := by
  obtain ⟨a, b⟩ := of_decide_eq_true (h 4 (by decide)); have c := h 5 (by decide)
  have d : ((spoken P).zip P.record.covers).all (fitsNear (shown P) 0) := all_eq_true.2 fun q m => by
    have := h (q.2.1 / 1024 % 4) (by omega); unfold hidesPart at this; split at this; iterate 2 omega
    exact of_decide_eq_true (all_eq_true.1 this q m) rfl
  simp only [hidesPart, nearby_mem, funext (fitsNear_eq _ _), shown, shownBy, spoken, zip] at a b c d; refine decide_eq_true ?_
  simp only [shownBy, filter_reverse, length_reverse, filterMap_reverse, (reverse_perm _).dedup.length_eq, zip, ← reverse_zipWith a.1,
    all_reverse, mem_reverse, map_reverse, sum_reverse, reverse_eq_nil_iff]
  exact ⟨a, d, b.1, b.2.1, b.2.2, c⟩
def otherTest (x T most places first) (P : Five) := keyTest x T most places first ({ P.1 with record := {} }, P.2)
def batchTest (j) (P : Five) := hidesPart P.1 places j
/-- The batch's record is tested apart. -/
theorem Keyed.apart {x T p} (h : Keyed x T p) {most places first} (t : Passes (otherTest x T most places first) p)
    (n) (is : n = padStartOf T.modelFrame.randomness) (u : ∀ j < 6, Passes (batchTest n j) p) (passes) :
    ∃ K, key x passes = .ok K ∧ K.tested x most places first := h.tested (fun P e =>
  have ⟨⟨a, b, c⟩, d⟩ := of_decide_eq_true (t P e); have b := of_decide_eq_true b
  decide_eq_true ⟨⟨a, decide_eq_true ⟨b.1, b.2.1, hides_of _ _ (by subst is; exact (u · · P e))⟩, c⟩, d⟩) passes
set_option Elab.async false in set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``batchTest, ``otherTest]
end Readable.Kernel
