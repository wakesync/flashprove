-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Luck for many readers at once. -/
import Direct.BatchOutput
import Direct.Logic
import Direct.Quiet
noncomputable section
namespace Readable.Direct
open KL Finset Function
variable [Setting] {s : State} {H α : Type} {N : ℕ} {all : List H}
section
variable [Judge]
omit [Setting] in
theorem Gives.wp {m : V α} {Q C} (h : Gives m s.count Q) (g : ∀ a n, s.count ≤ n → Q a n → C a { s with count := n }) : wp m s C := by
  intro goal k go
  have q := h s k rfl; change Judge.holds goal (m k s); generalize m k s = t at q
  induction q with
  | leaf p => obtain ⟨a, n, le, p, rfl⟩ := p; exact go _ _ (g a n le p)
  | fail => exact Judge.fail
  | any _ ih => exact Judge.any ih
  | given _ ih => exact Judge.given ih
/-- For each reader, values that vanish at the coins vanish at all vectors. -/
def Catches (all : List H) (N : ℕ) : Prop := ∀ n s (P : H → Vectors → (ℕ → F) → F), (∀ h j, Affine n (P h j)) →
  wp (V.coins n (degreeRisk N)) s fun k s' => (∃ u o, s' = s.at u o) ∧ k.size = n ∧ ∀ h ∈ all, (∀ j, P h j k = 0) → ∀ j v, P h j v = 0
theorem catches_none : Catches ([] : List H) N := fun _ _ _ _ => wp_coins_all fun _ u o e _ => ⟨⟨u, o, rfl⟩, e, nofun⟩
variable (c : Catches all N) {P : H → Vectors → F} {T : H → Prop}
/-- The vectors on these axes are fixed. -/
def CaughtBy (all : List H) (P : H → Vectors → F) (T : H → Prop) (done : Axes) (w : Vectors) : Prop :=
  ∀ h ∈ all, (∀ w', (∀ a ∈ done, w' a = w a) → P h w' = 0) → T h
include c
theorem wp_vectors {A done : Axes} {w} (d : (done ++ A).Nodup) (affine : ∀ h w, ∀ a ∈ A, Affine a.size fun v => P h (update w a v))
    (start : CaughtBy all P T done w) : wp (A.mapM fun a => V.coins a.size (degreeRisk N)) s fun ks s' => (∃ u o, s' = s.at u o) ∧
      ∃ w', (∀ a ∈ done, w' a = w a) ∧ ks.map CoinV.entry = A.map w' ∧ CaughtBy all P T (done ++ A) w' := by
  refine wp_mapM (fun B ks s' => (∃ u o, s' = s.at u o) ∧
    ∃ w', (∀ a ∈ done, w' a = w a) ∧ ks.map CoinV.entry = B.map w' ∧ CaughtBy all P T (done ++ B) w') ⟨⟨_, _, rfl⟩, w, by simpa using start⟩ ?_
  rintro B a rest ks _ rfl ⟨⟨u, o, rfl⟩, y, same, e, caught⟩
  have new : a ∉ done ++ B := fun m => (List.nodup_append.1 (List.append_assoc .. ▸ d)).2.2 a m a (by simp) rfl
  let fix (j : Vectors) : Vectors := fun b => if b ∈ done ++ B then y b else j b
  refine wp_mono (c _ _ (fun h j v => P h (update (fix j) a v)) fun h j => affine h _ a (by simp)) ?_
  rintro k _ ⟨⟨u, o, rfl⟩, -, luck⟩
  refine ⟨⟨u, o, rfl⟩, update y a k.entry, fun b m => (off new _ b (by simp [m])).trans (same b m), ?_, fun h m z => caught h m fun j x => ?_⟩
  · simp only [List.map_append, e, List.map_singleton, update_self]
    exact congrArg (· ++ _) (List.map_congr_left fun b m => (off new _ b (by simp [m])).symm)
  · have : fix j = j := funext fun b => by simp only [fix]; split; exacts [(x b ‹_›).symm, rfl]
    rw [← update_eq_self a j, ← luck h m (fun i => z _ fun b n => ?_) j (j a), this]
    by_cases e : b = a
    · simp [e]
    · simp only [update_of_ne e, fix]; exact if_pos (by simpa [e] using n)
theorem wp_groups {G : List Axes} (d : G.flatten.Nodup) (affine : ∀ h w, ∀ a ∈ G.flatten, Affine a.size fun v => P h (update w a v))
    (start : ∀ h ∈ all, (∀ w, P h w = 0) → T h) : wp (G.mapM (·.mapM fun a => V.coins a.size (degreeRisk N))) s fun ks s' =>
      (∃ u o, s' = s.at u o) ∧ ∃ w, ks.map (List.map CoinV.entry) = G.map (·.map w) ∧ CaughtBy all P T G.flatten w := by
  refine wp_mapM (fun B ks s' => (∃ u o, s' = s.at u o) ∧ ∃ w, ks.map (List.map CoinV.entry) = B.map (List.map w) ∧ CaughtBy all P T B.flatten w)
    ⟨⟨_, _, rfl⟩, 0, rfl, fun h m z => start h m fun w => z w nofun⟩ ?_
  rintro B A rest ks _ rfl ⟨⟨u, o, rfl⟩, y, e, caught⟩
  refine wp_mono (wp_vectors c (d.sublist (by simp)) (fun h w a m => affine h w a (by simp [m])) caught) ?_
  rintro k _ ⟨⟨u, o, rfl⟩, w, same, f, caught⟩
  refine ⟨⟨u, o, rfl⟩, w, ?_, by simpa using caught⟩
  simp only [List.map_append, e, List.map_singleton, f]
  exact congrArg (· ++ _) (List.map_congr_left fun C m => List.map_congr_left fun b n => (same b (List.mem_flatten.2 ⟨C, m, n⟩)).symm)
end
theorem catches (few : all.length ≤ N) : Catches all N := fun n s P affine => by
  choose c a e using affine
  refine wp_coins (fun x => ∀ h ∈ all, (∀ j, P h j (CoinV.entry { size := n, raw := x }) = 0) → ∀ j v, P h j v = 0) (fun le => ?_)
    fun x u o y => ⟨⟨u, o, rfl⟩, rfl, y⟩
  refine (Pr_mono ?_).trans ((Pr_list all _ (fun _ => degreeRisk 1) fun h _ => luck_linear (c h) (a h) le).trans (up_mono ?_))
  · intro raw x; by_contra! y
    refine x fun h m z j v => ?_
    have := y h m (by simpa only [e] using z) j
    rw [e, this.1, zero_add]; exact sum_eq_zero fun i m => by rw [this.2 i (mem_range.1 m), mul_zero]
  · simp only [List.map_const', List.sum_replicate, degreeRisk, nsmul_eq_mul, Nat.cast_one, mul_one]
    rw [← mul_div_assoc, mul_comm]; gcongr
end Readable.Direct
