-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The provers of links and twins. -/
import Direct.HonestLink
import Direct.HonestJoin
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL
variable {P : Program} {X : Given} {Q : Play} {first : List (ℕ × Covered)} {wit : Leaves F → Leaves F → Prop} {whom : Leaves F → Hid → Leaves F → Prop}
  {notes : List (List ℕ)} {f : Frame} {n : ℕ} (pos : f.cards * f.rows.sum ≠ 0) (sizes : X.parameters.cards = f.cards ∧ X.parameters.folds = 2)
theorem starts [Setting] (o : X.Frames) {word} (small : word < 2 ^ 33) (h : (word, f.n, f.cards * f.rows.sum) ∈ X.words ∧ [word + 1, word + 2] ⊆ X.shown) :
    Starts f word := ⟨o.2.2.2.1.ge h.1, fun _ m => ⟨o.2.2.1.ge (h.2 m), by simp at m; omega⟩⟩
include pos sizes
theorem link_sized [Setting] (o : X.Frames) : 0 < cardCount ∧ Setting.parameters.folds ∈ [1, 2] := by
  rw [cardCount, o.1, sizes.1, sizes.2]; exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul pos), by simp⟩
theorem proves_link (given : (1, f.n, f.cards * f.rows.sum) ∈ X.words ∧ [2, 3] ⊆ X.shown) (answered : (givenAns, .answers KL.given givenZ) ∈ first)
    (kept : Q.kept = [f.kept KL.given f.randomness wts, { f with n }.kept KL.copy f.randomness wts]) :
    ProvesText P X Q first (.start Q.keptAt) wit whom (.link f) (proveLink (f.stack 1 1) f.oracles) notes := fun o => by
  refine ⟨_, _, _, den_app (den_app proveLink.den (den_stack (starts o (by decide) given))) (den_app Frame.oracles.den (den_refl ..)), ⟨.link f, rfl⟩, fun _ => hp_some fun h p => ?_⟩
  let _ := (aimAt Q whom notes Setting.start).judge
  have fresh : (firstLedger Q first (.start Q.keptAt) wit Setting.start).Fresh := Ledger.fresh_start (by simp +contextual [kept, Frame.kept, keptRows])
  have m : f.kept 1 f.randomness wts ∈ Q.keptAt 1 ∧ { f with n }.kept KL.copy f.randomness wts ∈ Q.keptAt KL.copy := by rw [Play.keptAt, Play.keptAt, kept]; exact ⟨rfl, rfl⟩
  refine hp_bind (hp_of (wp_keptStack fresh m.1 le_rfl fun h p => p.2 (f.kept 1 _ wts) (by rw [kept]; exact .head _) _ _ answered) ?_)
  rintro z _ ⟨rfl, stands, -, id, rows, t, code⟩
  obtain ⟨sure, holds⟩ := sure_start (stack := #[]) (s := .start) fresh ⟨h, p⟩ ⟨rfl, rfl, rfl⟩ (link_sized pos sizes o) (by simp) (o := ⟨_, _, _, _, _, _, _, _, _, _, _, _, {}, _, _, _, _⟩) rfl
  exact hp_run' (hp_link sure (fun h D μ u _ => holds h D μ u) (stands.2 (rows ▸ pos)).1 (fresh.copies (by rw [id, rows, code]; exact m.1) (rows ▸ pos)
    (by rw [code]) (by rw [code]; exact Nat.sub_le ..) (by rw [rows, code]; exact m.2)) rfl)
theorem proves_twin {C : KL.Code} (code : C.len = f.randomness + f.length ∧ C.skip = padStartOf f.randomness) (owns : X.parameters.owns = 9 ∧ [ownNumber 9, mask] ⊆ Q.own)
    (given : ((1, f.copy.n, f.cards * f.rows.sum) ∈ X.words ∧ [2, 3] ⊆ X.shown) ∧ (8, n, f.cards * f.rows.sum) ∈ X.words ∧ [9, 10] ⊆ X.shown)
    (kept : Q.kept = [f.copy.kept KL.given 0 givenVal, { f with n }.kept guardWord 0 guardVal]) (zero : ∀ τ h a, whom τ h a → a (ownNumber 9) [] = 0 ∧ a mask [] = 0)
    (right : ∀ τ w, wit τ w → let rows := f.cards * f.rows.sum
      clip [1, rows - 1] (τ givenAns) = answersF C rows (τ givenZ) (w givenVal) ∧ clip [1, rows - 1] (τ guardAns) = answersF C rows (τ guardZ) (w guardVal) ∧
      ∀ i < f.length, ∀ row < rows, w givenVal [f.randomness + i, row] = w guardVal [f.randomness + i, row]) :
    ProvesText P X Q first (.start Q.keptAt) wit whom (.twin f n) (proveTwin (f.copy.stack 1 1) ({ f with n }.stack 8 1) f.oracles) notes := fun o => by
  refine ⟨_, _, _, den_app (den_app (den_app proveTwin.den (den_stack (starts o (by decide) given.1))) (den_stack (starts (f := { f with n }) o (by decide) given.2)))
    (den_app Frame.oracles.den (den_refl ..)), ⟨.twin f n, rfl⟩, fun _ => hp_some fun h p => ?_⟩
  let _ := (aimAt Q whom notes Setting.start).judge
  have fresh : (firstLedger Q first (.start Q.keptAt) wit Setting.start).Fresh := Ledger.fresh_start (by simp +contextual [kept, Frame.kept, keptRows])
  have m : f.copy.kept 1 0 givenVal ∈ Q.keptAt 1 ∧ { f with n }.kept 8 0 guardVal ∈ Q.keptAt 8 := by rw [Play.keptAt, Play.keptAt, kept]; exact ⟨rfl, rfl⟩
  have answers id n source := code.1 ▸ code.2 ▸ kept_answers (id := id) (n := n) (source := source) C pos
  refine hp_bind (hp_checkOwn ?_ (hp_bind (hp_checkOwn ?_ (hp_bind (hp_of (wp_keptStack fresh m.1 (Nat.zero_le _) fun h p => (right _ _ p.1).1.trans (answers ..).symm) ?_)))))
  iterate 2
    rintro h - mine ⟨a, u, v⟩; rw [o.1, owns.1]; rintro _ _ ⟨⟩
    first | exact (congrFun (v 9 (owns.2 (.head _))) _).trans (zero _ _ _ u).1 | exact (congrFun (v 0 (owns.2 (.tail _ (.head _)))) _).trans (zero _ _ _ u).2
  rintro x _ ⟨rfl, stands, -, id, rows, t, cx⟩
  refine hp_bind (hp_of (wp_keptStack fresh m.2 (Nat.zero_le _) fun h p => (right _ _ p.1).2.1.trans (answers ..).symm) ?_)
  rintro y _ ⟨rfl, stands', -, id', rows', t', cy⟩
  obtain ⟨sure, holds⟩ := sure_start (stack := #[]) (s := .start) fresh ⟨h, p⟩ ⟨rfl, rfl, rfl⟩ (link_sized pos sizes o) (by simp) (o := ⟨_, _, _, _, _, _, _, _, _, _, _, _, {}, _, _, _, _⟩) rfl
  have kx := (stands.2 (rows ▸ pos)).1; have ky := (stands'.2 (rows' ▸ pos)).1
  refine hp_run' (hp_twin sure (fun h D μ u _ => holds h D μ u) kx ky ⟨by rw [cx, cy]; rfl, rows'.trans rows.symm⟩ fun h D μ u i a row b => ?_)
  rw [kx.known.2.1.value u, ky.known.2.1.value u, id, id', (fresh.rows _ _ m.1).1, (fresh.rows _ _ m.2).1, cx, cy]; rw [cx] at a; rw [rows] at b
  simp [Rows.value, Frame.kept, keptRows, Frame.copy, clip, (right _ _ u.path.1).2.2 i a row b]
end Readable.Direct
