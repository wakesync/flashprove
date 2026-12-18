-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 6 of a stage: the steps that draw and weigh the samples. -/
import Direct.Twins.Fold
import Direct.Batching
import Direct.StageHalfSums
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical NNRat
namespace Readable.Direct
open KL Finset
variable [Setting] {s : State} {L : Layout} {C : Checks F} {e : ℕ} {R : Wide F} {Y : ℕ → ℕ → ℕ → Sums F}

theorem eqAtV_plain : ∀ (r : List CoinV) (i), eqAtV r i = KL.eqF (r[·]!.val 0) r.length i
  | [], _ => rfl
  | k :: r, i => by
    rw [eqAtV_cons, eqAtV_plain r, List.length_cons, KL.eqF, KL.eqF, prod_range_succ', mul_comm]
    simp [lineWeights, pow_succ', Nat.div_div_eq_div_mul]
theorem eqF_congr {z z' : ℕ → F} {g} (h : ∀ b < g, z b = z' b) (i) : KL.eqF z g i = KL.eqF z' g i :=
  prod_congr rfl fun b m => by rw [h b (mem_range.1 m)]
theorem sum_mapIdx_at {α} [Inhabited α] (l : List α) (f : ℕ → α → F) : (l.mapIdx f).sum = ∑ i ∈ range l.length, f i l[i]! := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp [List.mapIdx_cons, ih, sum_range_succ', add_comm]

/-- The last toss serves on. -/
def State.Open (s : State) : Prop := (s.unread.any (Setting.parameters.work ≤ ·) && (false || !s.opened)) = true
theorem pays_open {n risk c} (h : ∀ x u o, (s.at u o).Open → c x { size := n, raw := x } (s.at u o)) : Pays (V.coins n risk) s n risk c :=
  fun g k f u a => by
    have new := wp_newWork (s := s) (n := Setting.parameters.work) (Q := fun _ => (Tree.Sound g <| V.strings n risk k ·))
      (pays_strings (fun x _ _ => h x _ _ (by simp [State.Open, State.at])) g k f u a)
    refine wp_bind (wp_choice fun _ => wp_ite (fun _ g' k' a' => ?_) fun _ => new) g (fun _ => V.strings n risk k) fun _ _ => id
    show Judge.holds _ (ite ..); split
    exacts [a' _ _ (pays_strings (fun x _ _ => h x _ _ ‹_›) g k f u a), new _ _ a']
theorem draws_singles {β risk ms} : ∀ (l : List ℕ) {g : List CoinV → V β} {R}, (∀ xs : List (ℕ → ℕ), xs.length = l.length →
      Draws (g (xs.map fun x => { size := 1, raw := x })) s ms fun y => R (xs.foldr Raw.cons y)) →
    Draws ((l.mapM fun _ => V.strings 1 risk) >>= g) s (.replicate l.length 1 ++ ms) R
  | [], _, _, h => h [] rfl
  | _ :: l, g, _, h => by
    rw [List.mapM_cons, bind_assoc]
    refine draws_cons (draws_strings_all fun x => ?_)
    rw [bind_assoc]; exact draws_singles l fun xs m => h (x 0 :: xs) (by simp [m])
theorem draws_point {β n ms} {g : List CoinV → V β} {R} (on : s.Open) (h : ∀ xs : List (ℕ → ℕ), xs.length = n →
      Draws (g (xs.map fun x => { size := 1, raw := x })) s ms fun y => R (xs.foldr Raw.cons y)) :
    Draws (V.point n true >>= g) s (.replicate n 1 ++ ms) R := by
  rw [V.point, if_pos rfl, bind_assoc]
  exact draws_skip (draws_work on fun _ => by simpa using draws_singles (.range n) (by simpa using h))
theorem foldr_cons (y : Raw) : ∀ (xs : List (ℕ → ℕ)) (l), xs.foldr Raw.cons y l = if h : l < xs.length then xs[l] else y (l - xs.length)
  | [], _ => by simp
  | _ :: _, 0 => by simp [Raw.cons]
  | _ :: xs, l + 1 => by simpa [Raw.cons] using foldr_cons y xs l
theorem cons_succ (x y l) : Raw.cons x y (1 + l) = y l := by rw [add_comm]; rfl
theorem sum_ranged (n) (f : ℕ → F) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl

/-- The coins are those of the samples. -/
structure Samples.Drew (S : Samples F) (k : ℕ) (c : CoinV) (z ρ : List CoinV) : Prop where
  c : c.entry = S.c
  z : z.length = S.count * S.g ∧ ∀ j < S.count, ∀ b < S.g, z[S.g * j + b]!.val 0 = S.w j b
  ρ : ∀ j < S.count, ∀ a < k, ρ[k * j + a]!.val 0 = S.w j (S.g + a)
theorem wp_drawSamples (S : Samples F) (covers : S.Covers C) (rows : 0 < L.rows) (few : e ≤ 2 ^ 20) (count : S.count = 5 + L.w + 6) :
    wp (drawSamples.V L.rows S.count S.g (5 + L.w)) s fun q s' => (∃ u o, s' = s.at u o) ∧ ∃ raw,
      (S.at (5 + L.w) raw).Drawn C L e R Y ∧ (S.at (5 + L.w) raw).Drew (5 + L.w) q.1 q.2.1 q.2.2 := by
  refine wp_bind (wp_require fun small => ?_)
  obtain ⟨a, b, c⟩ := of_decide_eq_true small
  have luck := (S.drawn_luck (R := R) (Y := Y) covers rows (few.trans_lt (by decide +kernel)) (le_trans (b := 2 ^ 21 + 17 * 41)
    (add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))) (by norm_num))).trans (up_mono (count ▸ samples_risk a b few))
  rw [mul_add, List.replicate_add, ← List.append_nil (List.replicate (S.count * (5 + L.w)) 1)] at luck
  refine wp_joint _ luck (pays_open fun x u o on => draws_point on fun zs hz => draws_point on fun ρs hρ => draws_pure fun y E =>
    ⟨⟨u, o, rfl⟩, _, E, funext fun i => congrArg (coinOf prime <| x ·) (if_neg (c := 2 * L.rows = 1) (by omega)), ⟨(List.length_map _).trans hz, fun j hj b hb => ?_⟩, fun j hj b hb => ?_⟩)
  · have : S.g * j + b < zs.length := hz ▸ Run.below hj hb
    simp [Samples.at, sampleRun, show b < S.g from hb, this, coinsOf, add_assoc, cons_succ, foldr_cons]
  · have : (5 + L.w) * j + b < ρs.length := hρ ▸ Run.below hj hb
    generalize 5 + L.w = k at *
    simp [Samples.at, sampleRun, this, coinsOf, add_assoc, cons_succ, foldr_cons, hz]

variable [Judge] {S : Samples F}
theorem wp_lambdaAt {x : TwoRows.V} {c w r} (rows : Arr.size.V x.a = L.rows) (a : S.a = (x.a [·])) (b : S.b = (x.b [·])) (hc : c.entry = S.c)
    (hw : ∀ j < 4, w [j] = KL.eqF r 2 j) :
    wp (lambdaAt.V x c w) s fun y s' => s' = s ∧ y.shape = [L.rows] ∧ ∀ i < L.rows, y [i] = S.lambda L r i := by
  unfold lambdaAt.V; rw [rows]
  refine wp_pure ⟨rfl, rfl, fun i m => ?_⟩
  have two : ∀ h < 2, h ≤ 1 := by omega
  simp [m, Samples.lambda, Samples.corner, sum_range_succ, hw, a, b, hc, clip_cons_le, sub_eq_add_neg]
theorem wp_weighSamples {k c z ρ} (drew : S.Drew k c z ρ) (g : S.g = log2 S.held) :
    wp (weighSamples.V S.count S.held k z ρ) s fun q s' => s' = s ∧ q.1.shape = [S.count, S.held] ∧ q.2.length = k ∧ ∀ j < S.count,
      (∀ o < S.held, q.1 [j, o] = KL.eqF (S.w j) S.g o) ∧ ∀ a < k, q.2[a]! [j] = S.w j (S.g + a) := by
  refine wp_then (wp_mapM_each (· = s) (fun j (w : ArrV) => ∀ o < S.held, w [o] = KL.eqF (S.w j) S.g o) rfl ?_) ?_
  · rintro j hj _ rfl
    replace hj := List.mem_range.1 hj
    have : S.g * j + S.g ≤ z.length := by rw [drew.z.1, ← mul_add_one, mul_comm]; gcongr; omega
    refine wp_eqArray_if fun w _ is => ⟨fun o m => ?_, rfl⟩
    rw [is o m]; split
    · rw [g, ‹S.held = 1›]; rfl
    rw [eqAtV_plain, ← g, List.length_take, List.length_drop, min_eq_left (by omega)]
    exact eqF_congr (fun b m => by rw [← drew.z.2 j hj b m]; simp [m]) _
  rintro ws _ ⟨all, rfl⟩
  refine wp_bind (wp_define_clip fun W shape is => wp_then (wp_mapM_each (· = _) (fun a (y : LeafV) => ∀ j < S.count, y [j] = S.w j (S.g + a)) rfl ?_) ?_)
  · rintro a ha _ rfl
    refine wp_pure ⟨fun j m => ?_, rfl⟩
    simp [m, sum_ranged, drew.ρ j m a (List.mem_range.1 ha), -List.getElem!_eq_getElem?_getD]
  rintro ps _ ⟨all', rfl⟩
  have at' {β} [Inhabited β] {P : ℕ → β → Prop} {n l i} (h : List.Forall₂ P (.range n) l) (m : i < n) : P i l[i]! := by
    have := h.length_eq; rw [List.length_range] at this
    simpa [← this, m] using h.get (i := i) (by simpa) (by omega)
  refine wp_pure ⟨rfl, shape, by simpa using all'.length_eq.symm, fun j m => ⟨fun o m' => ?_, fun a m' => at' all' m' j m⟩⟩
  rw [← at' all m o m']; simp [is, m, m', sum_mapIdx_at, ← all.length_eq]

/-- What the prover says of sample j at the point of the fold. -/
def _root_.Readable.OneRow.V.claimed (y : OneRow.V) (lanes : Outcome.V) (μ : Meanings) (j : ℕ) : F :=
  ∑ i ∈ range 4, y.onCorner [i] * (y.sent [4 * j + i] - y.masks.at μ 1 [j, i]) + ∑ a ∈ range y.points.length,
    (lanes.point[a]!.val 0 - y.points[a]! [j]) * (lanes.messages[a]! [2 + j] - y.pads.at μ 1 [a, j])
/-- P is what is known of the coins. -/
theorem wp_minusSamples {y lanes} (fine : s.Fine) (masks : Lin y.masks.entry) (pads : Lin y.pads.entry) {P : CoinV → Prop}
    (coins : wp (V.coins y.weights.shape.head! (degreeRisk 1)) s fun k s' => P k ∧ ∃ u o, s' = s.at u o) :
    wp (minusSamples.V y lanes) s fun k s' => P k ∧
      Gains s s' fun μ => -∑ j ∈ range y.weights.shape.head!, k j * y.claimed lanes μ j := by
  refine wp_then coins ?_
  rintro k _ ⟨p, u, o, rfl⟩
  refine wp_then (wp_addKnown (fine.at u o)) fun _ _ a => wp_then (wp_claim a.fine (by linear)) fun _ _ b =>
    wp_then (wp_forGains _ b.1.fine fun i _ _ f => wp_then (wp_addKnown f) fun _ _ a => wp_then (wp_claim a.fine (by linear)) fun _ _ b =>
      wp_pure ⟨rfl, a.trans b.1⟩) fun _ _ c => wp_pure ⟨p, ((a.trans b.1).trans c).at.congr fun μ => ?_⟩
  simp only [OneRow.V.claimed, sum_ranged, Pi.add_apply, mul_add, mul_sum, neg_add, ← sum_neg_distrib, ← sum_add_distrib,
    sum_comm (s := range y.points.length)]
  refine sum_congr rfl fun _ _ => congrArg₂ _ ?_ ?_ <;> exact sum_congr rfl fun _ _ => by ring
end Readable.Direct
