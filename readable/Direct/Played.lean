-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A whole run of the text plays its twin. -/
import Direct.Adequate
import Direct.Acted
import Protocol.Program
noncomputable section
namespace Readable.Direct
open KL
variable [Setting] {α β : Type} [Sem α β] {m : P α} {v : V β} {choices : Choices} {a : α} {s : Transcript} {result : List ℕ} {out : β → List Values}
def State.start : State := ⟨0, 0, 0, none, false, [], 0⟩
def opening (choices : Choices) : Transcript := { Setting.parameters with choices }
theorem Means.start : Means .bare (opening choices) .start := by
  refine ⟨⟨rfl, nofun⟩, rfl, by simp [opening, World.bare, classed], rfl, fun _ => rfl, ⟨rfl, nofun, rfl, rfl⟩, ⟨le_rfl, rfl, fun _ _ => rfl⟩, ⟨rfl, le_rfl, rfl, ?_⟩,
    by simp [opening, Transcript.script, Script.Opened, Script.Picked], by simp [opening], fun _ _ a _ => a, ⟨[], .nil, rfl⟩,
    fun k => ⟨[], .nil, fun _ => rfl⟩, by simp [opening], by simp [opening], by simp [opening], by simp [opening],
    fun x y a b => ⟨fun i m => (a.1 i m).trans (b.1 i m).symm, nofun⟩, by simp [opening], nofun⟩
  exact (zero_mul _).trans_le zero_le
/-- The results that a names have the values out. -/
def NamesResult (a : α) (result : List ℕ) (out : β → List Values) : Prop :=
  ∀ ω b, den ω a b → List.Forall₂ (fun i x => ω.Holds i x ∨ den ω (Picked.mk i) (some x)) result (out b)
def V.tree (v : V β) (out : β → List Values) : Tree := v (fun b _ => .accept (out b)) .start
theorem played (h : den .bare m v) (run : m (opening choices) = .ok a s) (names : NamesResult a result out) (clean : s.script.Clean)
    (held : Tame result := by nofun) : Plays s.script result (opening choices).script .bare (v.tree out) :=
  (h _ le_rfl _ _ _ _ _ _ _ .start run fun _ _ _ _ d _ => .accept (names _ _ d)).plays clean held
/-- What holds of all states holds of the last. -/
theorem means_last (h : den .bare m v) (run : m (opening choices) = .ok a s) : ∃ ω b st, den ω a b ∧ Means ω s st := by
  by_contra! no
  have := (h _ le_rfl _ _ _ _ (fun _ _ => .fail) { s.script with steps := #[], delegated := some (1, ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 0, none⟩) } [] .start run
    fun _ _ _ _ d e => absurd e (no _ _ _ d)).later nofun
  exact absurd (this.placed _ rfl) (by simp)
theorem run_clean (h : den .bare m v) (run : m (opening choices) = .ok a s) (clean : s.clean) : s.script.Clean := by
  obtain ⟨_, _, _, -, means⟩ := means_last h run
  exact ⟨fun on => List.all_eq_true.1 ((Bool.or_eq_true_iff.1 clean).resolve_left (by simpa [means.parameters])), nofun⟩
/-- **Soundness of a run, ahead of finish.** -/
theorem enforced (h : den .bare m v) (run : m (opening choices) = .ok a s) (names : NamesResult a result out) (clean : s.script.Clean ∧ Tame result) {goal T inputs D σ ρ}
    (sound : (v.tree out).Sound goal) (right : Right s.script T inputs) (start : Public s.script D σ) :
    Enforced Setting.ground (Reached s.script result goal) (s.script.lines inputs) T 0 D σ ρ :=
  (played h run names clean.1 clean.2).enforced right ⟨rfl, rfl, rfl, rfl⟩ sound start
end Readable.Direct
