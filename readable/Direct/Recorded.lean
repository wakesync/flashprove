-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The record of a run is that of its steps. -/
import Protocol.ForProofs.Veils
import Direct.FinishTidy
import Direct.TidySteps
import Direct.HonestPathStep
import Direct.Played
namespace Readable
open KL List
structure Recorded (r : Record) (steps : List Step) (ts : List Toss) (covers : List (ℕ × Covered)) : Prop where
  said : r.said.reverse = steps.filter (·.loud)
  covers : r.covers.reverse = covers
  points : ∀ q ∈ r.points, ∃ a s b, steps.filter (·.loud) = a ++ .send q.1 s :: b ∧ q.2 ∈ madeBy ts (draws a)
def Program.Recorded (P : Program) : Prop := Readable.Recorded P.record P.steps P.tosses P.covers.toList
theorem Recorded.like {r l l' ts ts' covers} (h : Recorded r l ts covers) (a : l'.filter (·.loud) = l.filter (·.loud)) (b : ∀ n, madeBy ts n ⊆ madeBy ts' n) :
    Recorded r l' ts' covers := ⟨a ▸ h.said, h.covers, fun q m => let ⟨x, s, y, e, k⟩ := h.points q m; ⟨x, s, y, a ▸ e, b _ k⟩⟩
theorem loud_bare : ∀ l : List Step, (l.map Step.bare).filter (·.loud) = l.filter (·.loud)
  | [] => rfl
  | x :: l => by cases x <;> first | exact loud_bare l | exact congrArg (_ :: ·) (loud_bare l)
theorem Program.Alike.loud {P Q : Program} (h : P.Alike Q) : Q.steps.filter (·.loud) = P.steps.filter (·.loud) := by rw [← loud_bare, h.steps, loud_bare]
theorem finish_loud {s s' P} (run : finish s = .ok P s') : P.steps.filter (·.loud) = s.steps.toList.filter (·.loud) ∧
    (∀ n, madeBy s.tosses.toList n ⊆ madeBy P.tosses n) ∧ P.record = s.record ∧ P.covers = s.covers ∧ P.revealed = s.revealed := by
  obtain ⟨-, -, fed, orders, -, o, rfl⟩ := finish_ok run
  refine ⟨(o.alike.loud.trans Transcript.alike.loud).trans ?_, fun n => ((o.alike.made.perm n).trans (Transcript.alike.made.perm n)).symm.subset, rfl, rfl, rfl⟩
  simp only [Transcript.raw, filter_append]
  rw [filter_eq_nil_iff.2 (forall_mem_map.2 fun _ _ h => Bool.noConfusion h), append_nil, ← filter_append, take_append_drop]
namespace Direct
variable [Setting]
structure Script.Noted (c : Script) (seen : Seen → Prop) : Prop extends Recorded c.record c.steps.toList c.tosses.toList c.covers.toList where
  tossed : Readable.draws c.loud = c.tosses.size ∧ ∀ k n, seen (.coin k n) → k.1 < c.tosses.size
  made : ∀ q ∈ c.record.made.toList ++ c.record.primes, q ∈ Readable.madeBy c.tosses.toList c.tosses.size
  ahead : ∀ q ∈ c.delegated, q.1 ≤ c.steps.size ∧ c.record.ahead.reverse = c.ahead q.1
variable {c : Script} {seen : Seen → Prop} {ω : World}
theorem Script.Noted.see (k : c.Noted ω.seen) {new p} (h : ∀ q n, .coin q n ∈ new → q.1 < c.tosses.size := by simp) : c.Noted (ω.and new p).seen :=
  { k with tossed := k.tossed.imp_right fun a q n m => m.elim (a q n) (h q n) }
theorem Script.Noted.shows (k : c.Noted ω.seen) {id x sealed} : c.Noted (ω.shows id x sealed).seen := k.see (by cases sealed <;> simp)
theorem Script.Noted.emit (k : c.Noted seen) (x : Step) {ts : Array Toss} {counts} (g : Readable.Grows c.tosses.toList ts.toList) (n : ts.size = c.tosses.size + Readable.draws [x]) :
    Noted { c.emit x with tosses := ts, counts } seen := by
  have e : (c.steps.push x).toList.filter (·.loud) = c.loud ++ [x].filter (·.loud) := by simp [loud]
  have r : (c.record.after x).said.reverse = c.record.said.reverse ++ [x].filter (·.loud) ∧ { c.record.after x with said := [] } = { c.record with said := [] } ∧
      Readable.draws ([x].filter (·.loud)) = Readable.draws [x] := by cases x <;> simp [Record.after, Step.loud, filter_cons, Readable.draws, Step.isDraw]
  simp only [Record.mk.injEq, true_and] at r
  obtain ⟨r₁, ⟨r₂, r₃, r₄, r₅, r₇, -⟩, r₆⟩ := r
  refine ⟨⟨r₁.trans (k.said ▸ e.symm), r₃ ▸ k.covers, fun q m => ?_⟩, ⟨?_, fun q _ m => (k.tossed.2 q _ m).trans_le (n ▸ Nat.le_add_right ..)⟩,
    fun q m => g.made 0 (n ▸ Nat.le_add_right ..) (k.made q (r₄ ▸ r₇ ▸ m)), fun q m => ?_⟩
  · obtain ⟨a, s, b, u, v⟩ := k.points q (r₅ ▸ m)
    exact ⟨a, s, b ++ _, e.trans (by rw [loud, u]; simp; rfl), g.made 0 le_rfl v⟩
  · exact (congrArg Readable.draws e).trans (by rw [n, ← k.tossed.1, ← r₆]; exact countP_append ..)
  · obtain ⟨a, b⟩ := k.ahead q m
    exact ⟨a.trans (by simp [Script.emit]), (congrArg reverse r₂).trans (b.trans (by simp [Script.ahead, Script.emit, take_append_of_le_length, a]))⟩
theorem Script.Noted.toss (k : c.Noted seen) {r f leaves counts} (h : ∀ t : Toss, t.counts <+: (f t).counts ∧ t.made.toList ⊆ (f t).made.toList) :
    Noted { c with tosses := c.tosses.modify r f, leaves, counts } seen :=
  have g : Readable.Grows c.tosses.toList (c.tosses.modify r f).toList := Array.toList_modify ▸ .modify h
  ⟨k.like rfl fun _ => g.made 0 le_rfl, ⟨k.tossed.1.trans (by simp), by simpa using k.tossed.2⟩, fun q m => g.made 0 (by simp) (k.made q m), k.ahead⟩
theorem Plays.noted {last result t} (h : Plays last result c ω t) (k : c.Noted ω.seen) : last.Noted ⊥ := by
  have cover {c : Script} {seen id x} (k : c.Noted seen) (h : (x matches .answers .. | .late _) → ∃ a s, c.loud = a ++ [.send id s]) : (c.cover id x).Noted seen :=
    { k with
      covers := by simp [Script.cover, Record.cover, k.covers]
      points := forall_mem_append.2 ⟨fun q m => by
        cases x <;> try cases m
        all_goals
          obtain ⟨a, s, e⟩ := h rfl; obtain ⟨y, u, rfl⟩ := mem_map.1 m
          exact ⟨a, s, [], e, by simpa [Script.cover, ← k.tossed.1, e, Readable.draws, Step.isDraw] using k.made y (by simp_all)⟩, k.points⟩ }
  have emit {c : Script} {seen leaves counts} (k : c.Noted seen) (x) (n : Readable.draws [x] = 0 := by rfl) : (Script.emit { c with leaves, counts } x).Noted seen :=
    Script.Noted.emit (c := { c with leaves, counts }) { k with } x .refl (by rw [n]; rfl)
  induction h
  case accept => exact { k with tossed := ⟨k.tossed.1, nofun⟩ }
  case send ih => exact ih 0 (cover (emit k _) fun _ => ⟨_, _, by simp [Script.loud, Script.emit, Step.loud, filter_cons]; exact ⟨rfl, rfl⟩⟩).shows
  case commit ih => exact ih 0 (cover (emit k _) fun h => Bool.noConfusion h).see
  case query ih => exact ih 0 (emit k _).shows
  case pick ih => exact ih 0 (emit k _).see
  case define ih | ghost ih => exact ih (emit k _).shows
  case draw ih => exact ih (k.emit .draw (Array.toList_push ▸ .push) (Array.size_push ..))
  case strings some _ _ _ _ ih => 
    apply ih 0; refine .see (by apply k.toss; exact fun t => ⟨by simp [Toss.counts], fun _ => id⟩) ?_
    rintro _ _ (_ | ⟨_, ⟨⟩⟩); simpa [Script.run] using Array.size_pos_iff.2 some
  case made c _ _ q how _ _ s _ _ _ _ ih =>
    have lt := k.tossed.2 _ _ s
    have j := k.toss (r := q.1) (f := fun t => { t with made := t.made.push (c.next, q.2, how) }) (leaves := 0) (counts := {}) fun t => ⟨prefix_rfl, by simp⟩
    apply ih; refine .see ?_ (by simp); refine ⟨⟨j.said, j.covers, j.points⟩, j.tossed, ?_, j.ahead⟩
    intro y u
    obtain rfl | u : y = (c.next, how) ∨ y ∈ c.record.primes := by simp only [Record.make] at u; split at u <;> simp_all
    swap; · exact j.made y (mem_append_right _ u)
    exact mem_madeBy (d := 0).2 ⟨q.1, by simpa using lt, _, by simp [Array.getElem?_modify, lt]; rfl, q.2, by simp⟩
  case index none le quiet _ _ _ ih =>
    have := Script.quiet_loud quiet
    apply ih 0 0; refine .see ?_ (by simp)
    exact ⟨k.like (l' := []) this.symm fun _ => Subset.refl _, ⟨(this ▸ k.tossed.1 :), fun _ _ m => (le.2.1 _ m).elim⟩, k.made, fun _ m => nomatch none.2.2.2.2.symm.trans m⟩
  case handOver ih => apply ih 0; apply Script.Noted.shows; exact (⟨⟨k.said, k.covers, k.points⟩, k.tossed, k.made, by
    rintro _ ⟨⟩; exact ⟨le_rfl, k.said.trans (by simp [Script.ahead, Script.named, take_of_length_le])⟩⟩)
  case reveal ih | listed ih | drawn ih => apply ih 0; apply Script.Noted.shows; exact ⟨k.1, k.2, k.3, k.4⟩
  case tie ih => exact ih k.see
  case any ih => exact ih k
  all_goals rename_i ih; exact ih { k with }
variable {α β : Type} [Sem α β] {m : P α} {v : V β} {choices a s s' X} (h : den .bare m v) (run : m (opening choices) = .ok a s) (clean : s.clean)
include h run clean
theorem noted : s.script.Noted ⊥ := (played (out := fun _ => []) h run (fun _ _ _ => .nil) (run_clean h run clean)).noted ⟨⟨rfl, rfl, nofun⟩, ⟨rfl, nofun⟩, nofun, nofun⟩
/-- **The record of a finished program.** -/
theorem recorded (done : finish s = .ok X s') : X.Recorded := by
  obtain ⟨a, b, c, d, -⟩ := finish_loud done
  rw [Program.Recorded, c, d]; exact (noted h run clean).like a b
/-- Nothing ahead of the delegation point waits for the last checks. -/
theorem unrevealed (done : finish s = .ok X s') {tie rows places} {Y : Program} (same : Y.record = X.record ∧ Y.revealed = X.revealed) (test : Y.hides tie rows places) :
    ∀ q ∈ s.script.delegated, ∀ i ∈ (s.script.ahead q.1).filterMap Step.told, i ∉ s.script.revealed := fun q m i u => by
  obtain ⟨-, -, c, -, d⟩ := finish_loud done
  obtain ⟨x, v, w⟩ := mem_filterMap.1 u
  have := all_eq_true.1 (of_decide_eq_true test).2.2.2.2.2 x (same.1 ▸ c ▸ mem_reverse.1 (((noted h run clean).ahead q m).2 ▸ v :))
  rw [same.2, d] at this
  cases x <;> cases w <;> exact of_decide_eq_true this
end Direct
end Readable
