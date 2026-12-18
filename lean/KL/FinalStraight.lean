-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalStraight.lean: under public integers, lines are near linear in their inputs. -/
import KL.FinalFar
import KL.FinalShapes
import KL.TenStraight
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Spec
/-- **No line hides much in its code's strays.** Under a statement on public integers, short or long, each line of q, k, v, gate, up and the head that reads features has sums which are linear in the input, on any input,
but for Coding.stray a column over half the input's range: 13.75 under the code two and 25.4 under three, twice that in the head. A level channel of the stream still acts as a bias. Of lines that read no features (a finer v, narrow gate and up, o and down) nothing is said. -/
theorem linesAreStraight {setup : Setup} {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {settings : Ten.Settings} (integers : setup.layout.lineup.core = .ten settings) (weights : setup.Weights) (layer) (within : layer ≤ settings.layers.size) :
    ∀ matrix ∈ Ten.coded settings layer, ∀ line, List.Forall₂ (· ≤ ·) line (tops matrix.2.1) → Ten.Straight matrix.2.2.1 (if layer = 0 then 2 else 1 : ℕ) (Ten.lineAt settings weights.tensors layer matrix.1 line) := by
  have f := (of_decide_eq_true (Proof.suits read fun _ _ m => by rw [m] at integers; cases integers)).2.2
  obtain ⟨b, m, F⟩ := (Proof.inFormat weights).1.1; replace m := List.mem_of_getElem? m
  have every {base Z M} (h : Says.everyOk base Z M) : Z.ok := let ⟨_, _, g⟩ := (Option.any_eq_true ..).1 h; (of_decide_eq_true g).1.1
  cases e : setup.layout.lineup <;> rw [e] at integers <;> cases integers <;> rw [e, Says.fits] at f
  · obtain rfl : b = ((Model.ofTen settings).at (unshared setup.schedules setup.layout) setup.schedules.terms.toManner).player.branch := by
      simpa [pair, pairAt, Setup.members, e, Lineup.members, Lineup.models, Lineup.pick, Lineup.whole, Lineup.late, Lineup.distant, Lineup.blend] using m
    refine Ten.straight ?_ F.1 within
    dsimp only at f; split_ifs at f <;> replace f := of_decide_eq_true f; exacts [every f.2.2, f.2.1]
  rename_i Z P n
  obtain rfl : b = ((Model.ofEvery Z.1 P n).at (unshared setup.schedules setup.layout) setup.schedules.terms.toManner).player.branch := by
    simpa [pair, pairAt, Setup.members, e, Lineup.members, Lineup.models, Lineup.pick, Lineup.whole, Lineup.late, Lineup.distant, Lineup.blend] using m
  exact Ten.straight (every (of_decide_eq_true f).2.2) F.1 within
end KL.Final
