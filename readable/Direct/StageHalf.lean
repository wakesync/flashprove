-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 6 of a stage: u has the folded syndromes and samples, and so is the fold of the decoded matrix. -/
import Direct.StageHalfRounds
import Direct.Twins.Syndromes
import Direct.IndexStage
import Direct.StageMatrix
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical NNRat
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] {s : State} {L : Layout} {C : Checks F} {e : ℕ} {R X : Wide F} {Y : ℕ → ℕ → ℕ → Sums F} {S : Samples F}
  {all : List (Layout.Left F)} {A : Matrix} {y : OneRow.V} {out : Outcome.V} {μ : Meanings} {f : Folded.V} {r : ℕ → F}
theorem Layout.onRows_congr {α} [AddCommMonoid α] [Module F α] {a a' : ℕ → F} (h : ∀ i < L.rows, a i = a' i) (X : ℕ → ℕ → ℕ → α) :
    L.onRows a X = L.onRows a' X := funext₂ fun _ _ => sum_congr rfl fun i m => by rw [h i (mem_range.1 m)]
theorem Layout.lanes_congr {α} [AddCommMonoid α] {b b' c c' : ℕ → F} (hb : ∀ i < L.half, b i = b' i) (hc : ∀ i < 32, c i = c' i)
    (g : F → ℕ → ℕ → α) : ∑ i ∈ range L.half, ∑ j ∈ range 32, g (b i * c j) i j = ∑ i ∈ range L.half, ∑ j ∈ range 32, g (b' i * c' j) i j :=
  sum_congr rfl fun i m => sum_congr rfl fun j n => by rw [hb i (mem_range.1 m), hc j (mem_range.1 n)]

/-- What the verifier holds of the samples, and of the point r on the corners. -/
structure Told (L : Layout) (A : Matrix) (y : OneRow.V) (S : Samples F) (r : ℕ → F) : Prop where
  held : S.held = A.heldRoom A.committed ∧ S.heldAt = A.heldAt A.committed
  shapes : y.lambda.shape = [L.rows] ∧ y.weights.shape = [S.count, S.held] ∧ y.points.length = 5 + L.w
  lambda : ∀ i < L.rows, y.lambda [i] = S.lambda L r i
  samples : ∀ j < S.count, (∀ o < S.held, y.weights [j, o] = KL.eqF (S.w j) S.g o) ∧ ∀ a < 5 + L.w, y.points[a]! [j] = S.w j (S.g + a)
  onCorner : ∀ j < 4, y.onCorner [j] = KL.eqF r 2 j
def _root_.Readable.OneRow.V.atCorner (y : OneRow.V) (μ : Meanings) (j i : ℕ) : F := y.sent [4 * j + i] - y.masks.at μ 1 [j, i]
def _root_.Readable.OneRow.V.slope (y : OneRow.V) (μ : Meanings) (a : ℕ) (h : LeafV) (j : ℕ) : F := h [2 + j] - y.pads.at μ 1 [a, j]
/-- Sample j of numbers on the syndromes. -/
def _root_.Readable.OneRow.V.take (y : OneRow.V) (A : Matrix) (j : ℕ) (x : Sums F) : F :=
  ∑ n ∈ range (A.heldRoom A.committed), y.weights [j, n] * (A.heldAt A.committed n).elim 0 x
variable (L C e R X Y all A y out μ) in
/-- **What step 6 has shown** of the weights on rows, cards and lanes. -/
structure Bound (onCard onLane : ℕ → F) : Prop where
  total : ∑ i ∈ range L.half, onCard i = 1 ∧ ∑ i ∈ range 32, onLane i = 1
  left : L.atLanes all X y.ofQ y.ofL (y.lambda [·]) (pointOf out.point) =
    L.folded all y.ofQ y.ofL onCard onLane (L.fold (y.lambda [·]) onCard onLane X)
  decodes : C.Far L C.committed (2 * e) → C.Far L 16 (3 * e) → ∀ u, let x := C.of L u (∑ i ∈ range L.rows, y.lambda [i])
    (C.Under C.committed fun o => x o = L.fold (y.lambda [·]) onCard onLane Y o) →
    (∀ j < y.weights.shape.head!, y.take A j x = y.claimed out μ j) → (L.But e fun s i => u s i = L.fold (y.lambda [·]) onCard onLane R s i) →
    C.Near L e R Y ∧ ∀ s < L.sides, ∀ i < L.numbers, u s i = L.fold (y.lambda [·]) onCard onLane (C.decoded L e R Y) s i
theorem Told.bound (h : Told L A y S r) (rows : 0 < L.rows) (drawn : S.Drawn C L e R Y) (long : out.point.length = 5 + L.w ∧ out.messages.length = 5 + L.w)
    (chain : S.Chain L C e R Y (y.atCorner μ) ([(r 0, 0), (r 1, 0)] ++ slopesOf (y.slope μ) (out.messages.zip out.point))) {onCard onLane : ℕ → F}
    (a : ∀ i < L.half, onCard i = KL.eqF (fun i => pointOf out.point (5 + i)) L.w i) (b : ∀ i < 32, onLane i = onLanes (pointOf out.point) i) :
    Bound L C e R X Y all A y out μ onCard onLane := by
  refine ⟨⟨(sum_congr rfl fun i m => a i (mem_range.1 m)).trans (sum_eqF ..), (sum_congr rfl fun i m => b i (mem_range.1 m)).trans
    (Samples.sum_onLanes _)⟩, ?_, fun near far u => ?_⟩
  · simp only [Layout.atLanes, Layout.folded, Layout.fold]
    rw [Layout.lanes_congr a b fun w i j => w • L.onRows _ X i j, Layout.lanes_congr a b fun w i j => w * L.linear all i j _]
  let ρ : ℕ → F := ((List.map (·.1) ([(r 0, 0), (r 1, 0)] ++ slopesOf (y.slope μ) (out.messages.zip out.point) : Rounds F)).getD · 0)
  have later i : ρ (2 + i) = pointOf out.point i := by
    rw [add_comm, pointOf]; refine congrArg (List.getD · i 0) (List.ext_getElem ?_ ?_) <;> simp [slopesOf, long]
  have first i (m : i < L.rows) : y.lambda [i] = S.lambda L ρ i := by simp [h.lambda i m, Samples.lambda, KL.eqF, prod_range_succ, ρ]
  have fold {α} [AddCommMonoid α] [Module F α] (Z : ℕ → ℕ → ℕ → α) : L.fold (y.lambda [·]) onCard onLane Z = S.fold L ρ Z := by
    simp only [Samples.fold, show ∀ i, 7 + i = 2 + (5 + i) by omega, later, Layout.fold, Layout.onRows_congr first]
    exact Layout.lanes_congr a b fun w i j => w • L.onRows _ Z i j
  simp only [fold, h.shapes, List.head!_cons]
  refine fun sums samples => S.decoded_folds rows (by simp [slopesOf, long]) drawn chain near far rfl
    (sum_congr rfl fun i m => first i (mem_range.1 m)) sums fun j m => Eq.trans ?_ ((samples j m).trans (congrArg₂ (· + ·) ?_ ?_))
  · rw [OneRow.V.take, ← h.held.1, ← h.held.2]; exact sum_congr rfl fun o n => by rw [(h.samples j m).1 o (mem_range.1 n)]
  · exact sum_congr rfl fun i n => by rw [h.onCorner i (mem_range.1 n)]; simp [KL.eqF, prod_range_succ, OneRow.V.atCorner]
  · refine Eq.trans ?_ (congrArg List.sum (List.mapIdx_eq_zipIdx_map (f := fun a (q : F × (ℕ → F)) => (q.1 - S.w j (S.g + a)) * q.2 j)))
    simp only [List.append_eq, List.nil_append, sum_mapIdx_at, slopesOf, List.length_mapIdx, List.length_zip, long, min_self, h.shapes]
    exact sum_congr rfl fun i n => by rw [(h.samples j m).2 i (mem_range.1 n)]; simp [long, mem_range.1 n, OneRow.V.slope]

/-- **What waits for the point at which u is read**: (u A - weight x (the sum of A's rows) / 2) W. -/
def _root_.Readable.Owed.V.worth (x : Owed.V) (L : Layout) (C : Checks F) (u : Row F) : F :=
  x.A.dot x.W fun o => C.of L u (x.weight []) o - 2 ^ (x.A.width - 1) * x.weight []
variable {room c : ℕ} (fits : A.Fits c) (two : f.sides = 1 ∨ f.sides = 2) (le : A.count A.committed f.sides ≤ room) (v16 : A.committed ≤ 16)
  (fine : s.Fine) (masks : Lin y.masks.entry) (pads : Lin y.pads.entry) (rows : f.lambda.shape = [L.rows]) (cards : f.onCard.shape = [L.half])
  (total : ∑ i ∈ range L.half, f.onCard [i] = 1 ∧ ∑ i ∈ range 32, f.onLane [i] = 1)
include fits two le v16 fine masks pads rows cards total in
/-- The identity, for any judge. P is what is known of the coins. -/
theorem wp_weighSyndromes_of [Judge] {P : Zeta.V → CoinV → CoinV → Prop} (coins : ∀ u o, wp (drawZeta.V A f.sides room) (s.at u o) fun ζ s₁ =>
      ζ.Formed A f.sides room ∧ wp (V.coins f.sides (degreeRisk 1)) s₁ fun a s₂ => a.size = f.sides ∧ (∃ u o, s₂ = s.at u o) ∧
        wp (V.coins y.weights.shape.head! (degreeRisk 1)) s₂ fun b s₃ => (b.size = y.weights.shape.head! ∧ P ζ a b) ∧ ∃ u o, s₃ = s₂.at u o) :
    wp (weighSyndromes.V A room f y out) s fun q s' => let w := ∑ i ∈ range L.rows, f.lambda [i]
      q.2.2.A = A ∧ q.2.2.W.shape = [2, 3, A.blocks, 16] ∧ q.2.2.weight [] = w ∧ q.2.1.size = f.sides ∧ ∃ ζ b δ, q.1 = ζ.zeta ∧ P ζ q.2.1 b ∧
        Gains s s' δ ∧ ∀ μ (C : Checks F) u, δ μ + q.2.2.worth L C u = ∑ t ∈ range f.sides, q.2.1 t * ∑ i ∈ range room,
          q.1 [i] * C.of L u w (A.committedAt A.committed f.sides t i) +
          ∑ j ∈ range y.weights.shape.head!, b j * (y.take A j (C.of L u w) - y.claimed out μ j) := by
  refine wp_bind (wp_pure (wp_bind (wp_work fun u o => wp_then (coins u o) fun ζ _ ⟨formed, h⟩ => wp_then h ?_)))
  rintro a _ ⟨size, ⟨u, o, rfl⟩, h⟩
  refine wp_bind (wp_define_clip fun w _ hw => wp_then (wp_minusSamples (fine.at u o) masks pads h) fun b _ ⟨⟨size', p⟩, g⟩ => ?_)
  obtain ⟨W, e, shape, dot⟩ := batchInSums_eq fits two le v16 formed size b y.weights w
  have hw : w [] = ∑ i ∈ range L.rows, f.lambda [i] := by simp [hw, Arr.size.V, rows, cards, ← mul_sum, total]
  rw [e]
  refine wp_bind (wp_then (wp_addKnown g.fine) fun _ _ g' => wp_pure (wp_pure ⟨rfl, shape, hw, size, ζ, b, _, rfl, p, (g.trans g').at, fun μ C u => ?_⟩))
  have sub (x : ℕ → F) (t : F) : A.dot W (x · - t) = A.dot W x - t * A.dot W 1 := by
    simp only [Matrix.dot, mul_sub, sum_sub_distrib, mul_sum, Pi.one_apply, mul_one, mul_comm _ t]
  simp only [Owed.V.worth, Pi.add_apply, sub, hw, mul_sub, sum_sub_distrib, OneRow.V.take, A.sum_held fits]
  rw [dot (C.of L u _)]
  simp only [size', mul_sum, sum_mul, mul_assoc, sum_comm (s := range y.weights.shape.head!)]
  ring
include fits two le v16 fine masks pads rows cards total in
/-- Z has the committed syndromes on (side, q). -/
theorem wp_weighSyndromes (hC : C.m = A.syndromes ∧ C.committed = A.committed) (μ) (rider : F) (u : Row F) (Z : Wide F) :
    wp (weighSyndromes.V A room f y out) s fun q s' => let w := ∑ i ∈ range L.rows, f.lambda [i]
      q.2.2.A = A ∧ q.2.2.W.shape = [2, 3, A.blocks, 16] ∧ q.2.2.weight [] = w ∧ q.2.1.size = f.sides ∧ q.1.shape = [room] ∧ (∃ δ, Gains s s' δ) ∧
      (s'.worth μ + rider + q.2.2.worth L C u - ∑ t ∈ range f.sides, q.2.1 t * ∑ i ∈ range room,
          q.1 [i] * L.fold (f.lambda [·]) (f.onCard [·]) (f.onLane [·]) Z t i = 0 → s.worth μ + rider = 0 ∧
        (C.Under C.committed fun o => C.of L u w o = L.fold (f.lambda [·]) (f.onCard [·]) (f.onLane [·])
          (fun card row lane => A.bySyndrome A.committed f.sides (Z card row lane)) o) ∧
        ∀ j < y.weights.shape.head!, y.take A j (C.of L u w) = y.claimed out μ j) := by
  let x := C.of L u (∑ i ∈ range L.rows, f.lambda [i])
  let E t i := x (A.committedAt A.committed f.sides t i) - L.fold (f.lambda [·]) (f.onCard [·]) (f.onLane [·]) Z t i
  let T j := y.take A j x - y.claimed out μ j
  refine wp_mono (wp_weighSyndromes_of (P := fun ζ a b => ζ.zeta.shape = [room] ∧ (s.worth μ + rider + ∑ t ∈ range f.sides, a t *
      ∑ i ∈ range room, ζ.zeta [i] * E t i + ∑ j ∈ range y.weights.shape.head!, b j * T j = 0 → s.worth μ + rider = 0 ∧
      (∀ t < f.sides, ∀ i < A.count A.committed f.sides, E t i = 0) ∧ ∀ j < y.weights.shape.head!, T j = 0))
    fits two le v16 fine masks pads rows cards total fun _ _ => wp_drawZeta fits two le (fun t : Fin f.sides => E t) fun ζ _ _ formed shape l1 =>
      ⟨formed, wp_batch (fun _ : Unit => s.worth μ + rider) (fun _ t => ∑ i ∈ range room, ζ.zeta [i] * E t i) fun a _ _ size l2 =>
        ⟨size, ⟨_, _, rfl⟩, wp_batch (fun _ : Unit => s.worth μ + rider + ∑ t ∈ range f.sides, a t * ∑ i ∈ range room, ζ.zeta [i] * E t i)
          (fun _ => T) fun b _ _ size l3 => ⟨⟨size, shape, fun z => ?_⟩, _, _, rfl⟩⟩⟩) ?_
  · have u := l3 (fun _ => z) (); have v := l2 (fun _ => u.1) ()
    exact ⟨v.1, fun t m => l1 (fun t => v.2 t t.2) ⟨t, m⟩, u.2⟩
  rintro ⟨_, a, owed⟩ s' ⟨h1, h2, h3, h4, ζ, b, δ, rfl, ⟨shape, back⟩, g, gain⟩
  refine ⟨h1, h2, h3, h4, shape, ⟨δ, g⟩, fun z => (back ?_).imp_right (.imp (fun k o m low => ?_) fun k j m => sub_eq_zero.1 (k j m))⟩
  · simp only [E, mul_sub, sum_sub_distrib]
    rw [g.worth] at z; linear_combination z - gain μ C u
  · obtain ⟨t, ht, i, hi, e, is⟩ := A.bySyndrome_at (F := F) fits two (hC.1 ▸ m) (hC.2 ▸ low)
    have := sub_eq_zero.1 (k t ht i hi)
    rw [e] at this
    simpa only [Layout.fold, Layout.onRows, Finset.sum_apply, Pi.smul_apply, is] using this
include fine rows cards in
theorem wp_minusSpelled [Judge] {t : Table.V} {w a z} (linear : Lin z.entry) (sides : f.sides = L.sides) (room : L.rows * w ≤ t.slab.J2 * t.slab.rows)
    (pos : 0 < L.rows * w) : wp (minusSpelled.V t w f a z) s fun _ s' => ∃ δ, Gains s s' δ ∧ ∀ μ θ (ζ : ℕ → F),
      z.at μ 1 = t.slab.read L.cards (ζ · * f.onLane [·]) θ → δ μ = -∑ side ∈ range f.sides, a side * ∑ i ∈ range t.A,
        ζ i * L.fold (f.lambda [·]) (f.onCard [·]) (f.onLane [·]) (L.spelled t.slab w θ) side i := by
  refine wp_bind (wp_define_clip fun p _ hp => wp_bind (wp_define_clip fun b _ hb => wp_mono (wp_claim fine (by linear)) fun _ _ g =>
    ⟨_, g.1, fun μ θ ζ is => congrArg _ (sum_congr rfl fun side m => ?_)⟩))
  simp only [Arr.size.V, rows, cards, List.prod_cons, List.prod_nil, mul_one] at hb ⊢
  rw [is, show t.A = t.slab.A from rfl, ← Layout.read_spelled room θ _ _ _ ζ (b [·]) (fun k => ?_) (sides ▸ mem_range.1 m)]
  · simp only [mul_sum, mul_assoc]; rfl
  rw [hb]; split
  · have lt := Nat.mod_lt k (Nat.pos_of_mul_pos_left pos)
    simp only [tops_cons, tops_nil, clip_cons ‹k < _›, clip_nil, onFirst_cons, onNone_nil, mul_assoc, sum_split ‹k < _› fun i j => f.lambda [i] * p [j]]
    simp [hp, lt, sum_mapIdx_at]
  · exact if_neg (by simp; omega)
end Readable.Direct
