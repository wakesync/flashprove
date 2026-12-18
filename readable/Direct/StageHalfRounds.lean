-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 6 of a stage: the sum-checks over corners and over lanes and cards. -/
import Direct.StageHalfSteps
import Direct.Sumcheck
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical NNRat
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] {s : State} {L : Layout} {C : Checks F} {e : ℕ} {R : Wide F} {Y : ℕ → ℕ → ℕ → Sums F} {S : Samples F}
  {all : List (Layout.Left F)} {X : Wide F} {val : ℕ → ℕ → F} {m : SecretV}
variable (C L e R Y val) in
def Samples.Chain (S : Samples F) (x : Rounds F) : Prop := ∀ i (h : i < x.length), S.Lucky C L e R Y val (x.take i) x[i]
def slopesOf (slope : ℕ → LeafV → ℕ → F) (l : List (LeafV × CoinV)) : Rounds F := l.mapIdx fun a q => (q.2.val 0, slope a q.1)
theorem eqOn_plain (ρ : ℕ → F) (first n i) : eqOn ρ first n i = KL.eqF (fun b => ρ (first + b)) n i := rfl
theorem pointOf_at {r : List CoinV} {a} (h : a < r.length) : pointOf r a = r[a]!.val 0 := by simp [pointOf, h]

variable (fine : s.Fine) (linear : Lin m.entry) (few : e < 4974) (μ : Meanings) (rider : F)
include fine linear few
theorem wp_halfRounds {g : Degrees} {ss bits further} (within : ∀ x ∈ ss, x.Within g.rounds) (plain : ∀ x ∈ ss, ¬ Summand.masked.V x)
    (G : (ℕ → F) → F) (low : Low g.rounds g.at' G) {x} (chain : S.Chain L C e R Y val x) (short : x.length + g.rounds ≤ 5 + L.w + 2) (slope) :
    wp (sumcheck.V g ss m bits further lineRisk) s fun out s' => Ended g ss further out ∧ (∃ δ, Gains s s' δ) ∧
      S.Chain L C e R Y val (x ++ slopesOf slope (out.messages.zip out.point)) ∧
      (s'.worth μ + rider + (∏ a ∈ range g.rounds, pointOf out.point a)⁻¹ * G (pointOf out.point) = 0 →
        s.worth μ + rider + ∑ v ∈ range (2 ^ g.rounds), G (bitsAt v) = 0) := by
  have none : {n ∈ range ss.length | Summand.masked.V ss[n]!} = ∅ := filter_eq_empty_iff.2 fun n hn => plain _ (by simp [mem_range.1 hn])
  refine wp_mono (wp_sumcheck fine (by simpa using linear) within μ rider G 0 (by simpa only [paddedAt, none, sum_empty, add_zero])
    (L := fun l h t => S.Lucky C L e R Y val (x ++ slopesOf slope l) (t, slope l.length h)) fun l h lt =>
      (S.round_luck val _ (by simp [slopesOf]; omega) _).trans (up_mono ((le_of_eq (by simp [errLine, degreeRisk])).trans
        (degreeRisk_mono (a := e + 1) few)))) fun out s' ⟨ended, had, _, ⟨_, _, _, gains⟩, back⟩ => ⟨ended, ⟨_, gains⟩, fun i h => ?_, ?_⟩
  · obtain lt | ⟨a, rfl⟩ := (lt_or_ge i x.length).imp_right Nat.exists_eq_add_of_le
    · rw [List.take_append_of_le_length lt.le, List.getElem_append_left lt]; exact chain i lt
    simp only [slopesOf, List.length_append, List.length_mapIdx, List.length_zip, add_lt_add_iff_left, lt_min_iff] at h
    convert had a h.2 using 1
    · rw [List.take_length_add_append]; congr 1; apply List.ext_getElem <;> simp [slopesOf]
    · simp [slopesOf, pointOf, h, h.1.le, h.2.le]
  · simpa only [paddedAt, none, sum_empty, add_zero] using! back

omit fine linear few in
theorem overCorners_eq : ∃ ss, overCorners.V m = (sumcheck.V ⟨2, 3, 3, 3⟩ ss m Setting.parameters.lanesWork 0 lineRisk >>= fun out => pure out.left) ∧
    (∀ x ∈ ss, x.Within 2) ∧ (∀ x ∈ ss, ¬ Summand.masked.V x) ∧ ∀ out, Ended ⟨2, 3, 3, 3⟩ ss 0 out → ∃ x y a b h h' v, let r := pointOf [a, b]
      out = ⟨[a, b], [x, y], [h, h'], v⟩ ∧ (∀ j < 4, x.weights.head! [j] = KL.eqF r 2 j) ∧ ∀ (L : Layout) all X (S : Samples F),
        (∏ a ∈ range 2, r a)⁻¹ * L.atCorners all X S ([2⁻¹ ^ 2, -2⁻¹ ^ 2].getD · 0) ([2⁻¹, 2⁻¹].getD · 0) r =
        Reduced.coef.V x 0 * L.Q all X (S.lambda L r) (S.lambda L r) + Reduced.coef.V y 0 * L.l all X (S.lambda L r) := by
  have half : (2⁻¹ : F) = (fraction 1 2 : ℤ) := inv_eq_of_mul_eq_one_right (by decide +kernel)
  have quarter : ((fraction 1 4 : ℤ) : F) = (fraction 1 2 : ℤ) ^ 2 := by decide +kernel
  have dims : stacked [4] = [⟨4, 0⟩] := rfl
  have two : log2 4 = 2 := by decide
  refine ⟨_, rfl, by simp [Summand.V.Within, Summand.bound.V, dims, Dim.rounds, two], by simp [Summand.masked.V], ?_⟩
  rintro ⟨r, l, hs, _⟩ ⟨⟨len, -⟩, shapes, _ | @⟨_, x, _, _, hx, _ | @⟨_, y, _, _, hy, _ | _⟩⟩⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 len
  obtain ⟨_, _, rfl⟩ := List.length_eq_two.1 (show hs.length = 2 by simpa using congrArg List.length shapes)
  refine ⟨x, y, a, b, _, _, _, rfl, fun j m => ?_, fun L all X S => ?_⟩
  · have := (hx.weights 0 (by simp [dims])).2 j (by simpa [dims])
    obtain ⟨w, e⟩ := List.length_eq_one_iff.1 hx.length
    simpa [e, dims, Summand.V.weight, Summand.V.eq, two, eqOn_plain] using this
  · rw [Reduced.coef.V, Reduced.coef.V, hx.plain (by simp [Summand.masked.V]), hy.plain (by simp [Summand.masked.V]), half]
    generalize pointOf [a, b] = ρ
    simp [Layout.atCorners, Summand.V.factor, Summand.V.under, Summand.V.sizes, Summand.V.eq, Summand.alongNodes.V, Summand.bound.V, dims,
      Dim.rounds, two, eqOn_plain, quarter, sum_range_succ, clip_cons_le, prod_filter, prod_range_succ]
    ring
omit fine linear few in
theorem corners_low (s s') : Low 2 (Degrees.at' ⟨2, 3, 3, 3⟩) (L.atCorners all X S s s') := fun a _ r => by
  rw [show Degrees.at' _ a = 3 by simp [Degrees.at']]; exact Layout.corners_shallow S s s' r a
omit fine linear few in
theorem two_halves : 2 * (2⁻¹ : F) = 1 := mul_inv_cancel₀ (by decide +kernel)
theorem wp_overCorners : wp (overCorners.V m) s fun left s' => ∃ (x y : Reduced.V) (r : ℕ → F), left = [x, y] ∧ (∃ δ, Gains s s' δ) ∧
    (∀ j < 4, x.weights.head! [j] = KL.eqF r 2 j) ∧ S.Chain L C e R Y val [(r 0, 0), (r 1, 0)] ∧
    (s'.worth μ + rider + (Reduced.coef.V x 0 * L.Q all X (S.lambda L r) (S.lambda L r) + Reduced.coef.V y 0 * L.l all X (S.lambda L r)) = 0 →
      s.worth μ + rider + (L.Q all X S.a S.b + L.l all X S.a) = 0) := by
  obtain ⟨ss, eq, within, plain, left⟩ := overCorners_eq (m := m)
  rw [eq, ← Layout.corners_sum S two_halves]
  refine wp_then (wp_halfRounds fine linear few μ rider within plain _ (corners_low (L := L) (all := all) (X := X) (S := S)
    ([2⁻¹ ^ 2, -2⁻¹ ^ 2].getD · 0) ([2⁻¹, 2⁻¹].getD · 0)) (show S.Chain L C e R Y val [] from nofun) (by simp) 0)
    fun out s' ⟨ended, gains, chain, back⟩ => wp_pure ?_
  obtain ⟨x, y, a, b, _, _, _, rfl, weights, coefs⟩ := left _ ended
  exact ⟨x, y, _, rfl, gains, weights, chain, fun z => back (coefs .. ▸ z)⟩

/-- The weights that the rounds on lanes and cards leave. -/
structure BoundAt (L : Layout) (ρ : ℕ → F) (x : Reduced.V) : Prop where
  onCard : x.weights[2]!.shape = [L.half] ∧ ∀ card < L.half, x.weights[2]! [card] = KL.eqF (fun i => ρ (5 + i)) L.w card
  onLane : ∀ high < 4, ∀ low < 8, Reduced.eq.V x 0 high * Reduced.eq.V x 1 low = onLanes ρ (8 * high + low)
  points : ∃ high low rest, x.points = [high, low, rest] ∧ ∀ lane < 32, eqAtV (low ++ high) lane = onLanes ρ lane
omit fine linear few in
theorem laneRounds_eq {y : OneRow.V} (k : y.points.length = 5 + L.w) : ∃ ss, let n := y.weights.shape.head!
    laneRounds.V y L.half m = sumcheck.V ⟨5 + L.w, 2, 2, 2⟩ ss m Setting.parameters.lanesWork n lineRisk ∧ (∀ x ∈ ss, x.Within (5 + L.w)) ∧
    (∀ x ∈ ss, ¬ Summand.masked.V x) ∧ ∀ out, Ended ⟨5 + L.w, 2, 2, 2⟩ ss n out → (out.point.length = 5 + L.w ∧ out.messages.length = 5 + L.w) ∧
      BoundAt L (pointOf out.point) out.left.head! ∧ Reduced.coef.V out.left.head! 0 = (∏ a ∈ range (5 + L.w), pointOf out.point a)⁻¹ := by
  have a : log2 4 = 2 := by decide
  have b : log2 8 = 3 := by decide
  have c : log2 L.half = L.w := log2_pow _
  unfold laneRounds.V; rw [k]
  refine ⟨_, rfl, by simp [Summand.V.Within, Summand.bound.V, Dim.rounds, a, b, c]; omega, by simp [Summand.masked.V], ?_⟩
  rintro ⟨r, l, hs, _⟩ ⟨⟨len, -⟩, shapes, _ | @⟨_, x, _, _, hx, _ | _⟩⟩
  dsimp only at len
  refine ⟨⟨len, by simpa using congrArg List.length shapes⟩, ⟨?_, fun high u low v => ?_, _, _, _, hx.points, fun lane u => ?_⟩, ?_⟩
  · simpa [Summand.V.weight, Summand.V.eq, c, eqOn_plain] using hx.weights 2 (by simp)
  · rw [List.head!_cons, Reduced.eq.V, Reduced.eq.V, (hx.weights 0 (by simp)).2 _ u, (hx.weights 1 (by simp)).2 _ v, onLanes,
      (Run.split_at v).1, (Run.split_at v).2]
    simp [Summand.V.weight, Summand.V.eq, a, b, eqOn_plain]
  · have three : (Dim.point.V ⟨8, 2⟩ r).length = 3 := by simp [Dim.point.V, b]; omega
    have := eqAtV_append (r := Dim.point.V ⟨8, 2⟩ r) (r' := Dim.point.V ⟨4, 0⟩ r) (low := lane % 8) (lane / 8) (by rw [three]; omega)
    rw [three, show 2 ^ 3 = 8 from rfl, Nat.div_add_mod] at this
    rw [this, eqAtV_point (by simp [Dim.rounds, b]; omega), eqAtV_point (by simp [Dim.rounds, a]; omega), onLanes, mul_comm]
    simp [a, b, eqOn_plain]
  · rw [List.head!_cons, Reduced.coef.V, hx.plain (by simp [Summand.masked.V]), Summand.V.factor, filter_eq_empty_iff.2, len]
    · simp
    · simp [Summand.bound.V, Dim.rounds, a, b, c]; omega
omit fine linear few in
theorem lanes_low (ofQ ofL lambda) : Low (5 + L.w) (Degrees.at' ⟨5 + L.w, 2, 2, 2⟩) (L.atLanes all X ofQ ofL lambda) := fun a _ r => by
  rw [show Degrees.at' _ a = 2 by simp [Degrees.at']]; exact Layout.lanes_shallow ofQ ofL lambda r a
theorem wp_laneRounds {y : OneRow.V} (k : y.points.length = 5 + L.w) {x} (chain : S.Chain L C e R Y val x) (two : x.length = 2) (slope ofQ ofL lambda) :
    wp (laneRounds.V y L.half m) s fun out s' => let ρ := pointOf out.point
      (out.point.length = 5 + L.w ∧ out.messages.length = 5 + L.w) ∧ BoundAt L ρ out.left.head! ∧ (∃ δ, Gains s s' δ) ∧
      S.Chain L C e R Y val (x ++ slopesOf slope (out.messages.zip out.point)) ∧
      (s'.worth μ + rider + Reduced.coef.V out.left.head! 0 * L.atLanes all X ofQ ofL lambda ρ = 0 →
        s.worth μ + rider + (ofQ * L.Q all X lambda lambda + ofL * L.l all X lambda) = 0) := by
  obtain ⟨ss, eq, within, plain, left⟩ := laneRounds_eq (m := m) k
  rw [eq, ← Layout.lanes_sum]
  exact wp_mono (wp_halfRounds fine linear few μ rider within plain _ (lanes_low (L := L) (all := all) (X := X) ofQ ofL lambda) chain
    (by simp [two, add_comm]) slope) fun out s' ⟨ended, gains, chain, back⟩ => let ⟨a, b, c⟩ := left _ ended; ⟨a, b, gains, chain, c ▸ back⟩
end Readable.Direct
