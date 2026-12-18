-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalPlaced.lean: in a class tables of angles are rotations and losses by distance are windows. -/
import KL.FinalShapes
import KL.FinalExit
import KL.MenuTurnsNear
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Spec
/-- At each position under rows the pair is 0, or it is within 4/5 of one amplitude, from 512, times the turn by the position times one angle. -/
def IsRotation (rows : ℕ) (table : ℕ → ℤ × ℤ) : Prop :=
  (∀ t < rows, table t = 0) ∨ ∃ amplitude angle : ℝ, 512 ≤ amplitude ∧ ∀ t < rows, ‖((table t).1 + (table t).2 * Complex.I : ℂ) - amplitude * Complex.exp (t * angle * Complex.I)‖ ≤ 4 / 5
/-- **Positions in a class.** All weights have their tables of angles and of distances in the families of KL/MenuTurns, where an amplitude and a turn fix every entry of a pair and a length fixes a layer's losses.
So each pair is a rotation, and a layer of the family wide sees all earlier keys, or those of a window of at least the line-up's length. Angles, amplitudes, lengths and which layers turn are the weights'. Position also acts by the first row's keys, by Mamba, and by the tables' rounding.
The class far has no model of the family wide. Its angles count from a chunk's start, and position also acts by the chunks and their factor on queries. -/
theorem positionsOfAClass (setup : Setup) {depth dial} (isClass : setup.layout.lineup = .menu depth dial) (fixed : depth.fixed) (weights : setup.Weights) :
    let tensors := weights.tensors; let rows := 32 * depth.reach.spans
    @Menu.Placed depth.reach depth tensors ∧ (∀ pair < 64, (depth.ints → IsRotation rows fun t => (tensors 0 "words/cos" [t, pair], tensors 0 "words/sin" [t, pair])) ∧
      (depth.broad → ∀ table < 2, ∀ parity < 2, IsRotation rows fun t => (tensors 0 "wide/words/cos" [t, table, parity, pair], tensors 0 "wide/words/sin" [t, table, parity, pair]))) ∧ @Menu.Windowed depth tensors := by
  obtain ⟨b, m, f⟩ := (Proof.inFormat weights).1.1
  obtain rfl : b = ((@Menu.lined depth dial oneSlot).at (unshared setup.schedules setup.layout) setup.schedules.terms.toManner).player.branch := by
    simpa [pair, pairAt, Setup.members, isClass, Lineup.members, Lineup.models, Lineup.pick, Lineup.whole, Lineup.late, Lineup.distant, Lineup.blend] using List.mem_of_getElem? m
  have c := (Cards.aloof_of _ _ isClass (List.append_eq_nil_iff.1 setup.listed.2.2.1).1).1
  have p : @Menu.Placed depth.reach depth weights.tensors ∧ @Menu.Windowed depth weights.tensors := by
    cases far : depth.far
    · have c := (of_decide_eq_true (Menu.fulfilled.near c far)).1; exact ⟨Menu.line_placed c fixed (Menu.format_is ▸ f.1.1), Menu.line_windowed c fixed (Menu.format_is ▸ f.1.1)⟩
    have q := Menu.far_placed (Menu.fulfilled.far c far).1 fixed (w := weights.tensors) (Menu.format_is ▸ f.1.1)
    exact ⟨q.1, fun _ up => absurd (q.2.symm.trans up) zero_ne_one⟩
  have few : 32 * depth.reach.spans ≤ 8192 := by rcases depth.reach.is with p | p <;> omega
  exact ⟨p.1, fun x hx => ⟨fun u => (p.1.1 u x hx).near few, fun u a ha y hy => (p.1.2.1 u a ha y hy x hx).near few⟩, p.2⟩
theorem Proof.classSuits [Intake] {setup : Setup} {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {depth dial} (isClass : setup.layout.lineup = .menu depth dial) : @Says.Menu.fits setup.schedules setup.layout dial depth := by
  have s : Says.Menu.suits setup.schedules setup.layout := by
    have r := read.stated; split_ifs at r with y
    · refine (of_decide_eq_true y).2.elim (fun a => ?_) fun a => (Bool.and_eq_true_iff.1 a).2
      have := (of_decide_eq_true (of_decide_eq_true a).2.1).2.2; rw [isClass] at this; cases this
    obtain ⟨⟨X, a⟩, e⟩ := Option.ne_none_iff_exists'.1 r.1; obtain ⟨⟨⟩, -, -, b⟩ := Entry.further_some (r.2.symm.trans e)
    unfold Says.Further.takes at b; rw [isClass] at b; exact (of_decide_eq_true b).2.1
  rwa [Says.Menu.suits, isClass] at s
/-- If a class with the family ints or wide passes and its frame has at most 24 picks (T), its tables are held so, with a least window of 1,024. -/
theorem positionsUnderAText [Intake] {setup : Setup} {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {depth dial} (isClass : setup.layout.lineup = .menu depth dial)
    (picks : ∀ bound ∈ (Says.Menu.stated setup.schedules setup.layout).frame, bound.name = "T" → bound.high ≤ 24) (some : depth.ints ∨ depth.broad) : depth.fixed ∧ 1024 ≤ @Menu.shortest depth.reach depth := by
  have few : depth.picks.2 ≤ 24 := by
    refine picks ⟨"T", 1, depth.picks.2⟩ ?_ rfl
    rw [Says.Menu.stated, isClass]
    exact List.mem_map_of_mem (a := ("T", depth.picks.2)) (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have k := (of_decide_eq_true (Proof.classSuits read isClass)).2.2.2.1.2 few some
  exact ⟨decide_eq_true (by omega), by unfold Menu.shortest; rcases depth.reach.is with p | p <;> omega⟩
end KL.Final
