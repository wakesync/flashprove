-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commit proof of a class is sound, if its text is. -/
import Direct.BlindJoin
import Direct.Once
noncomputable section
namespace Readable.Direct
open KL KL.Klv
/-- As ProvesOnce, where the words are W of the matrix. -/
def ProvesClass (x : Text) (f : Frame) (W : Values → Values) (R : Values → Prop) : Prop := (x.parameters.owns = 0 ∧ x.parameters.advice = false) ∧ ∃ m, x.run = m >>= Tie.finish ∧
  ∀ [Setting] direct, Setting.parameters = { x.parameters with direct } → Starts f 1 → (x.parameters.delegates → indexZ ∈ Setting.shown) → ∃ v, den .bare m v ∧
    (f.Parted 1 → Setting.start wordsNumber = W f.matrix → (x.parameters.delegates → NearIndex) → wp v .start fun t _ => Tied t (f.oracle 1 0) ∧ R f.matrix)
theorem ProvesClass.enforces {K : Key} {N : Labels} {A x f W R} (h : ProvesClass x f W R) (worded : K.weights.commit.Worded K.weights.start) (t : K.blinded.Tidy) :
    let C := K.blinded.side false; let P := C.program false; let T := (K.blinded.thin N A).pair.side false
    Expands x N.files K.weights.commit → Framed C f → ∃ p future, (p.owns = 0 ∧ p.Plain) ∧ ∀ [S : Setting] G, P.Begun (K.blinded.onceGiven N p future false false) (T.cfg false) (T.start false) G →
      P.Enforces [P.result.1, P.result.2, Readable.copyRows] fun out _ => C.Ties (S.start wts) out[0]! out[1]! out[2]! ∧ R (S.start wts) := by
  obtain ⟨p, _⟩ := x; obtain ⟨owns, m, rfl, h⟩ := h
  intro C P T ⟨⟨direct, choices, run, law⟩, kinds, index⟩ ⟨rows, columns, tails, skip, n, pos⟩
  refine ⟨{ p with direct, share := 0 }, Text.future ⟨{ p with direct }, m >>= Tie.finish⟩ choices, owns.imp_right (congrArg (·, 0)), fun {S} G b => ?_⟩
  obtain ⟨e, future, shown, words, files, -⟩ := b.given
  have off {i} (u : i < 2 ^ 44) : i ∉ C.commit.shapes.map (·.1) := fun k => by
    obtain ⟨q, a, rfl⟩ := List.mem_map.1 (List.map_map ▸ k :); exact u.not_ge ((t.each false false).1.listed.2 q a).1
  have code : (f.oracle 1 0).code.decoded = C.code C.symbols := by
    simp [Frame.oracle, Code.decoded, Code.tested, Code.johnson, Committed.code, codeOf, add_comm, *]
  obtain ⟨⟨outside, secret⟩, -⟩ := Key.once_begun b (off (by decide))
  have same : Setting.start wts = f.matrix := secret.trans (funext fun i => by
    unfold C at *; simp only [Committed.word]; rw [← code, rows, tails]
    refine ite_eq_left_iff.2 fun no => Eq.symm (if_neg fun k => no ?_)
    obtain _ | ⟨c, i⟩ := i <;> obtain _ | ⟨a, k⟩ := k; · cases k
    exact .cons (by simp only [List.headD] at a; omega) k)
  have starts : Starts f 1 := ⟨by simp [words, Key.onceGiven, ← rows, ← n, C, KL.given], by simp [shown, Key.onceGiven, givenAns, givenZ]⟩
  have z (d : p.delegates) : indexZ ∈ S.shown := by
    obtain ⟨q, u, -⟩ := Option.map_eq_some_iff.1 (Option.map_map .. ▸ index d :); simp [shown, Key.onceGiven, show (C.program false).index = _ from u, C]
  have parted : f.Parted 1 := by rw [Frame.Parted, code]; unfold C at *; simp only [Committed.word, rows] at outside; exact outside
  refine worded.enforces (share := p.share) (w := W f.matrix) (by unfold Given.Old Key.onceGiven; dsimp only; cases Program.index _ <;> simp [Numbered, wordsNumber, indexZ, givenAns, givenZ]) b
    (fun i m => worded.blind.roots i (by simp [Menu.read] at m ⊢; tauto)) ?_
  let S' := S.withWords p.share (W f.matrix)
  replace e : S'.parameters = { p with direct } := congrArg ({ · with share := p.share }) e
  obtain ⟨v, means, sound⟩ := h direct e (starts.imp_right fun k i m => (k i m).imp_left .inr) (.inr <| z ·)
  rw [show { p with direct } = Setting.parameters from e.symm] at run
  refine Text.enforced (out := fun b => [b.points, b.answers, b.rows.getD 0]) run (fun _ _ => by constructor <;> first | rfl | exact List.Subset.refl _)
    (by constructor <;> first | rfl | exact List.Subset.refl _) means ?_ (fun y => by simp [e, Parameters.lazy, show p.advice = _ from owns.2] at y) (sound parted (Function.update_self ..) (fun d => ?_) _ _ ?_)
    worded.tidy (by unfold Start.worded Committed.start; cases K.weights.commit.index <;> (dsimp only [Option.toList, List.map]; decide)) (future.trans (by rw [e]; rfl)) (absurd kinds) (@b.rows :) (by rw [e]; exact files ▸ law)
  · rintro a Q is ω b ⟨-, z, ans, d, -⟩
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 d.1
    rw [show P.result = (a.points.id, a.answers.id) from congrArg (·.result) is]; exact .cons (.inl ⟨z.1.2.1.2.1, z.1.2.2⟩) (.cons (.inl ⟨ans.2.1.2.1, ans.2.2⟩) (.cons (.inr (by simpa [u] using d.2)) .nil))
  · obtain ⟨y, u, c⟩ := Option.map_eq_some_iff.1 (index d)
    refine fun _ => c ▸ Key.once_near (S := S) b (off (by decide)) u ⟨c ▸ by decide +kernel, c ▸ rfl, ?_⟩
    obtain ⟨q, k, rfl⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨-, -, ⟨_, _, _, last⟩, -⟩ := (t.each false false).1.index q k
    simp [indexSizes, last]
  · rintro b _ ⟨⟨y, u, tied⟩, r⟩
    refine if_pos ⟨fun i hi => ?_, same ▸ r⟩
    beta_reduce; rw [same, columns, tails, skip, add_comm f.length, Option.mem_def.1 u]; exact tied i (hi.trans_eq rows)
end Readable.Direct
