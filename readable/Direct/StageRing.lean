-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ring's test of whole tensors, and the layout of a stage. -/
import Direct.StageRingAt
import Direct.Sheet
import Direct.Batching
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset Direct.Ring
variable [Setting] {μ : Meanings} {o : Oracles.V} {s s' : State} {ys : List Whole}
theorem key_after {μ' o' sheet} (h : o.Later μ s μ' o' s') (m : ∃ y, y ∈ o.sheets[sheet.number]?) :
    key o' sheet = key o sheet ∧ ∃ y, y ∈ o'.sheets[sheet.number]? := by
  obtain ⟨y, m⟩ := m; obtain ⟨y', m', e, -⟩ := h.sheets _ y m
  exact ⟨by simp only [key, getElem!_def, Option.mem_def.1 m, Option.mem_def.1 m', e], y', m'⟩
theorem owes_back {δ} (g : Gains s s' δ) (h : o.Owes μ s') : o.Owes μ s := ⟨h.1, h.2, fun z m f => h.3 z m (g.keeps _ f)⟩
theorem spec_addSums {sheet shape most} : Spec (Sheet.addSums.V sheet shape most) μ o s 0 0 fun Z μ' o' _ => μ' = μ ∧ Z.Picks ∧
    Z.key = key o sheet ∧ Z.shape = cardCount :: shape ∧ ⟨sheet, Z, most.size + 1, none⟩ ∈ o'.bounded ∧ o.bounded ⊆ o'.bounded := fun r fine => by
  unfold Sheet.addSums.V
  wp_use spec_add r fine
  rintro Z ⟨o1, s1⟩ ⟨_, l1, f1, ⟨rfl, quiet, picks, even, named, kz, shape, -⟩, h1⟩
  wp_step; refine wp_ghost ?_
  wp_use spec_bound picks.linear even named r f1
  rintro _ ⟨o2, s2⟩ ⟨_, l2, f2, ⟨rfl, -, b⟩, h2⟩
  exact wp_pure ⟨_, later_trans l1 l2, f2, ⟨rfl, picks, kz, shape, b ▸ by simp [← quiet.2.2.2.1]⟩, fun h => h1 (h2 h).1⟩
theorem small_of_holds {sheet Z w} (h : Bounded.V.Holds μ ⟨sheet, Z, w + 1, none⟩) {l} (m : List.Forall₂ (· < ·) l Z.shape) :
    Small (2 ^ w) (Z.at μ 1 l) := let ⟨n, a, b, e⟩ := h l m; ⟨n, a, by simp only [pow_succ, Nat.add_sub_cancel] at b; omega, e⟩
theorem shuffle (a b r d l : F) : a + b + r + (d + l) = a + d + b + (r + l) := by ring
theorem wp_onParts {R : List ℕ} (a : F) (X : ℕ → ℕ → F) : wp ((sumsOf ys R).mapM fun q => (StateT.lift (coinArray.V [q.1] false) : StateT Oracles.V V _)) (o, s)
    fun ws p => (∃ u v, p = (o, s.at u v)) ∧ OnParts ys R ws ∧ (a + ∑ n ∈ range R.length, ∑ p ∈ range (parts ys R[n]!), ws[n]! [p] * X n p = 0 →
      a = 0 ∧ ∀ n < R.length, ∀ p < parts ys R[n]!, X n p = 0) := by
  induction R generalizing a X s with
  | nil => exact wp_pure ⟨⟨_, _, rfl⟩, .nil, by simp⟩
  | cons ρ R ih =>
    rw [sumsOf, List.map_cons, List.mapM_cons]
    refine wp_bind (wp_lift (wp_coinArray (J := Unit) (fun _ => a) (fun _ => X 0) fun w _ _ shape luck =>
      wp_then (ih (a + ∑ p ∈ range (parts ys ρ), w [p] * X 0 p) fun n => X (n + 1)) ?_))
    rintro ws _ ⟨⟨_, _, rfl⟩, on, back⟩
    refine wp_pure ⟨⟨_, _, rfl⟩, .cons shape on, fun h => ?_⟩
    obtain ⟨x, y⟩ := back (by rw [← h, List.length_cons, sum_range_succ', add_assoc, add_comm (Finset.sum ..)]; rfl)
    exact (luck (fun _ => x) ()).imp_right fun z => fun | 0, _ => z | n + 1, lt => y n (Nat.lt_of_succ_lt_succ lt)
theorem spec_ringUnder (top) (y : (i card run row column : ℕ) → F) : Spec (ringUnder.V top ys) μ o s 0 (fun b _ => left ys y b)
    (fun b _ _ _ => b.2.1.length = ys.length) fun _ _ => Each ys y cardCount fun i => Small (2 ^ ys[i]!.reach) := fun r fine => by
  unfold ringUnder.V
  wp_step
  obtain ⟨nodup, all, R, e⟩ := reaches_ok (top := top) (ys := ys)
  rw [e] at nodup all; rw [show (top :: ys.map (·.reach)).eraseDups = _ from e]; clear e
  refine wp_ringSums fun short => ?_
  refine wp_bind (wp_lift (wp_require fun e => ?_))
  replace e : parts ys top = 1 := of_decide_eq_true e
  simp only [(runs_eq all).1, runs_sum]; rw [(runs_eq all).2.1, (runs_eq all).2.2]
  wp_step; refine wp_work fun u op => ?_
  refine wp_bind (wp_pools y all short fun raw luck => ?_)
  have g0 := (Gains.refl fine.state.1).to_at u op
  obtain ⟨f0, l0⟩ := fine_gains fine g0
  wp_use spec_newSheet r f0
  rintro sheet ⟨o1, s1⟩ ⟨μ, l1, f1, ⟨rfl, -, y1, m1, -⟩, h1⟩
  rw [sumsOf, ← List.map_prod_left_eq_zip, List.mapM_map]
  refine wp_then (wp_mapM (fun l Zs p => o1.Later μ s1 μ p.1 p.2 ∧ p.1.Fine μ p.2 ∧ (p.1.Holds μ p.2 (r + 0) → o1.Holds μ s1 (r + 0)) ∧ List.Forall₂ (fun ρ Z =>
    Z.Picks ∧ Z.key = key o1 sheet ∧ Z.shape = [cardCount, 27 * parts ys ρ, 32] ∧ ⟨sheet, Z, (most ys ρ).size + 1, none⟩ ∈ p.1.bounded) l Zs)
    ⟨later_refl, f1, id, .nil⟩ fun _ ρ _ _ ⟨o', s'⟩ _ ⟨l, f, h, old⟩ => wp_bind (wp_lift (wp_ghost (wp_mono (spec_addSums r f) ?_)))) ?_
  · rintro Z _ ⟨_, l', f', ⟨rfl, picks, kz, shape, bounded, sub⟩, h'⟩
    exact ⟨later_trans l l', f', fun x => h (h' x).1, List.rel_append (old.imp fun _ _ q => ⟨q.1, q.2.1, q.2.2.1, sub q.2.2.2⟩)
      (.cons ⟨picks, kz.trans (key_after l ⟨_, m1⟩).1, shape, bounded⟩ .nil)⟩
  rintro Zs ⟨o2, s2⟩ ⟨l2, f2, h2, each⟩
  wp_use spec_commit r f2
  rintro _ ⟨o3, s3⟩ ⟨μ', l3, f3, ⟨quiet, fixed⟩, h3⟩
  rw [(key_after l2 ⟨_, m1⟩).1] at fixed
  wp_step; refine wp_work fun _ _ => ?_
  let D (n : ℕ) := gap ys y raw (top :: R)[n]! (Zs[n]!.at μ' 1)
  let J := {q : ℕ × ℕ // q.1 < (top :: R).length ∧ q.2 < parts ys (top :: R)[q.1]!}
  let E (j : J × Fin cardCount) := D j.1.1.1 j.1.1.2 j.2
  wp_step; refine wp_coins (fun x => (∀ j, ∑ h ∈ range 864, Made.points.val Setting.ground.gen x [0] ^ h * E j h = 0) →
    ∀ j, ∀ h < 864, E j h = 0) (fun _ => point_luck Setting.ground.gen E) fun x _ _ point => ?_
  wp_step; refine wp_made fun x _ hx _ _ => ?_
  wp_step; refine wp_newWork ?_
  let G n p card := ∑ h ∈ range 864, x [0] ^ h * D n p card h; let a := s3.worth μ' + o3.worth μ' + r
  wp_step; refine wp_batch (J := J) (fun j => if j.1.1 = 0 then a else 0) (fun j => G j.1.1 j.1.2) fun k _ _ _ batch => ?_
  let X n p := ∑ card ∈ range cardCount, k card * G n p card
  refine wp_then (wp_onParts (R := R) (a + X 0 0) fun n => X (n + 1)) ?_
  rintro ws _ ⟨⟨_, _, rfl⟩, on, back⟩
  have at' n (lt : n < (top :: R).length) := (List.forall₂_iff_get.1 each).2 n lt (each.length_eq ▸ lt)
  wp_use wp_ringAt nodup all (.cons (e ▸ rfl : one.shape = _) on) ((f3.state.1.at _ _).at _ _) each.length_eq.symm
    (fun Z m => let ⟨n, lt, e⟩ := List.getElem_of_mem m; e ▸ (at' n (each.length_eq ▸ lt)).1.linear) x k raw
  rintro _ s4 ⟨u, v, w, δ, rfl, g, eq⟩
  obtain ⟨f4, l4⟩ := fine_gains f3 g.at.at
  refine wp_pure ⟨μ', later_trans l0 (later_trans l1 (later_trans l2 (later_trans l3 l4))), f4, by simp [starts, padded_length], fun h => ?_⟩
  have owes := owes_back g.at.at h.2
  obtain ⟨first, rest⟩ := back (by
    have := h.1; rw [g.worth] at this; refine .trans ?_ ((shuffle _ _ _ _ _).trans this)
    erw [eq μ' y]; rw [List.length_cons, sum_range_succ', add_assoc, add_comm (X 0 0)]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, e, sum_range_one, Ring.one, onFirst, onNone, one_mul]; rfl)
  replace batch := batch fun
    | ⟨(0, p), _, lt⟩ => by obtain rfl : p = 0 := Nat.lt_one_iff.1 (e ▸ lt); exact first
    | ⟨(n + 1, p), b, lt⟩ => (zero_add _).trans (rest n (Nat.lt_of_succ_lt_succ b) p lt)
  have before := (h1 (h2 (h3 ⟨by simpa [a] using (batch ⟨(0, 0), Nat.succ_pos _, parts_pos _⟩).1, owes⟩).1)).1
  refine ⟨⟨before.1, owes_back g0 before.2⟩, luck fun ⟨⟨card, ρ, p⟩, hc, m, hp⟩ t ht => ?_⟩
  obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem m; obtain ⟨-, kz, shape, bounded⟩ := at' n lt
  have := point (fun j => hx ▸ (batch j.1).2 j.2 j.2.2) ⟨⟨(n, p), lt, by rwa [getElem!_pos _ n lt]⟩, card, hc⟩ t ht
  simp only [E, D, gap, getElem!_pos (top :: R) n lt, getElem!_pos Zs n (each.length_eq ▸ lt)] at this
  rw [sub_eq_zero.1 this]
  exact small_of_holds (owes.bounded _ (by rw [show o3.bounded = _ from quiet.2.2.2.1]; exact bounded) (kz ▸ fixed :)) (shape ▸ .cons hc (.cons (by
    simp only [List.get_eq_getElem] at hp ⊢; omega) (.cons (by omega) .nil)))
/-- **The ring**: all entries are whole. -/
theorem spec_ringTest (y : (i card run row column : ℕ) → F) : Spec (ringTest.V ys) μ o s 0 (fun b _ => left ys y b)
    (fun b _ _ _ => b.2.1.length = ys.length) fun _ _ => Each ys y cardCount fun i => Small (2 ^ ys[i]!.reach) := fun r fine =>
  wp_mono (spec_ringUnder (ys := lowered _ ys) _ y r fine) fun _ _ ⟨μ', a, b, d, e⟩ => ⟨μ', a, b, d.trans (List.length_map _), fun k =>
    (e (by beta_reduce; rwa [left_lowered])).imp_right fun q i hi _ c _ t _ j _ l => (each_lowered.1 q i hi _ c _ t _ j _ l).mono
      (pow_le_pow_right₀ one_le_two (by rw [lowered_at hi]; exact min_le_left ..))⟩
end Readable.Direct
