-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The terms on the fold move to u (Protocol/Fold). -/
import Direct.Twins.Fold
import Direct.Batching
import Direct.StageWeighMath
import Direct.StageHalfSums
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {s : State} {L : Layout} {f : Folded.V} {t : Placed.V}
/-- The fold has the stage's sizes, and u is a part of its sheet. -/
structure Lies (L : Layout) (f : Folded.V) : Prop where
  ok : L.Ok
  tables : f.tables.map (·.slab) = L.tables
  sides : f.sides = L.sides
  shape : f.u.shape = [L.cards, L.sides, L.numbers / 512, 512 / L.cards]
  picks : ∃ φ : List ℕ → List ℕ, ∀ y l, f.u.entry y l = y (φ l)
  onCard : f.onCard.shape = [L.half]
theorem linear_sum {ι} (t : Finset ι) {g : ι → Values → F} (h : ∀ i, IsLinearMap F (g i)) : IsLinearMap F fun y => ∑ i ∈ t, g i y :=
  ⟨fun _ _ => by simp [(h _).1, sum_add_distrib], fun _ _ => by simp [(h _).2, mul_sum]⟩
theorem linear_entry (c : F) (l) : IsLinearMap F fun y : Values => c * y l := ⟨fun _ _ => mul_add .., fun _ _ => mul_left_comm ..⟩
theorem blockAt_eq (t : Placed.V) (j1 j2 b) : Placed.blockAt.V t j1 j2 b = t.slab.blockAt j1 j2 b := by
  simp only [Placed.blockAt.V, digits.V, List.foldl, mul_zero, zero_add]; rfl
variable [Judge] (h : Lies L f)
include h
theorem Lies.mem (m : t ∈ f.tables) : t.slab ∈ L.tables := h.tables ▸ List.mem_map_of_mem m
theorem Lies.claim {w : Values → F} {n upTo} (fine : s.Fine) (under : n = 2 → Under upTo fun y => w (f.u.entry y) := by nofun) (g : IsLinearMap F w := by
      (try unfold Folded.overWords.V); repeat' with_reducible first | refine linear_sum _ fun _ => ?_ | exact linear_entry ..) :
    wp (V.claim f.u w n upTo) s fun _ s' => Gains s s' fun μ => w (f.u.at μ n) := by
  obtain ⟨φ, e⟩ := h.picks; replace e y : f.u.entry y = y ∘ φ := funext (e y)
  exact wp_mono (wp_claim fine (by simp only [e]; exact ⟨fun _ _ => g.1 _ _, fun _ _ => g.2 _ _⟩) under) fun _ _ => And.left
theorem Lies.square (μ) : L.row (f.u.at μ 2) = L.row (f.u.at μ) * L.row (f.u.at μ) := by
  obtain ⟨φ, e⟩ := h.picks; funext side x; simp [SecretV.at, e, Layout.row, sq]
theorem Lies.overWords (m : t ∈ f.tables) (u : Values) (g : ℕ → ℕ → ℕ → ℕ → F) :
    (Folded.overWords.V f t fun side j1 j2 a i => g side j1 j2 a * u i) = ∑ side ∈ range L.sides, ∑ j1 ∈ range t.slab.J1,
      ∑ j2 ∈ range t.slab.J2, ∑ a ∈ range (t.slab.blocks * 512), g side j1 j2 a * L.row u side (t.slab.number j1 j2 a) := by
  simp only [Folded.overWords.V, h.shape, h.sides, blockAt_eq]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Layout.sum_chunk h.ok (h.mem m) _ _ _ (g _ _ _ · * ·)
theorem wp_weighGram (start : ∀ y card side b i, f.u.entry y [card, side, b, i] = L.start y [card, side, b, i]) (m : t ∈ f.tables) (a b : F)
    (fine : s.Fine) : wp (Folded.weighGram.V f t a b) s fun _ s' => Gains s s' fun μ =>
    let r := L.row (f.u.at μ); a * L.wide t.slab (r * r) + b * L.wide t.slab r := by
  refine wp_bind (wp_mono (h.claim fine fun _ y y' e => ?_) fun _ s' g => wp_mono (h.claim g.fine) fun _ _ g' => (g.trans g').congr fun μ => ?_)
  · simp only [Folded.overWords.V, start, h.shape, blockAt_eq] at e ⊢
    refine sum_congr rfl fun side hs => sum_congr rfl fun j1 h1 => sum_congr rfl fun j2 h2 => sum_congr rfl fun b hb =>
      sum_congr rfl fun _ _ => sum_congr rfl fun i hi => congrArg _ (e _ ?_)
    have lt {n m a b : ℕ} (ha : a < m) (hb : b < n) : n * a + b < m * n := by nlinarith
    have := lt (lt (mem_range.1 h1) (mem_range.1 h2)) (mem_range.1 hb)
    have := Nat.mul_le_mul_left (L.numbers / 512) (Nat.le_sub_one_of_lt (mem_range.1 hs))
    refine lt ?_ (mem_range.1 hi)
    change _ * side + (t.first / 512 + (Table.blocks.V t.toTable * (t.toTable.J2 * j1 + j2) + b)) <
      _ * (L.numbers / 512) + t.first / 512 + t.toTable.J1 * t.toTable.J2 * _
    rw [mul_comm (f.sides - 1)]; omega
  simp only [Pi.add_apply, h.overWords m, h.square, Layout.wide, mul_sum]

omit h [Judge] in
/-- A table's weights, from its row values zs and what the sum-check over rows left of them; v are the chain's. -/
def parted (v : ℕ → ℕ → F) (onSquares onTotals : F) (q : Placed.V × List RowValues.V × Reduced.V) : Layout.Parted F :=
  let eq := Reduced.eq.V q.2.2; let rest a lane := (q.2.1.mapIdx fun i z => eq 1 (1 + i) * z.weight a lane).sum
  { t := q.1.slab, onSquares, onTotals, onChain := eq 1 0, rest, w a lane := eq 1 0 * v a lane + rest a lane
    onChunk card j1 j2 := Reduced.coef.V q.2.2 0 * eq 0 card * eq 2 j1 * eq 3 j2 }
omit h [Judge] in
theorem sum_mapIdx_comm {α ι} (t : Finset ι) (g : ι → ℕ → α → F) (l : List α) :
    (l.mapIdx fun i z => ∑ k ∈ t, g k i z).sum = ∑ k ∈ t, (l.mapIdx (g k)).sum := by
  induction l generalizing g with
  | nil => simp
  | cons a l ih => simp [List.mapIdx_cons, ih, sum_add_distrib]
/-- What a hurried table still owes on u. -/
def _root_.Readable.LeftOnU.V.due (w : LeftOnU.V) (L : Layout) (t : Slab) (u : Row F) : F :=
  L.places t fun side j1 j2 a => w.onChunk side j1 j2 * w.early [a] * u side (t.number j1 j2 a)
def hurriedOn (L : Layout) (tables : List Placed.V) (left : List LeftOnU.V) (hurried : List ℕ) (u : Row F) : F :=
  ((tables.zip left).map fun q => if q.1.toTable.id ∈ hurried then q.2.due L q.1.slab u else 0).sum
theorem wp_weighHurried {zs x y lanes hurried} (onLane : ∀ high < 4, ∀ low < 8, f.onLane [8 * high + low] =
    Reduced.eq.V lanes 0 high * Reduced.eq.V lanes 1 low) (fine : s.Fine) : let all := f.tables.zip (zs.zip x.onValues)
    let chunk q := L.chunk (Reduced.coef.V lanes 0) y.ofL (f.onCard [·]) (parted 0 0 0 q)
    wp (Folded.weighValues.V f zs x y lanes hurried) s fun left s' => (∀ q ∈ f.tables.zip left, q.2.early.shape = [q.1.slab.A]) ∧
      left.map (fun w => (w.onChunk, w.onChain)) = all.map (fun q => (chunk q, (parted 0 0 0 q).onChain)) ∧
      Gains s s' fun μ => (all.map fun q => L.places q.1.slab fun side j1 j2 a => chunk q side j1 j2 *
        Layout.lanes (f.onLane [·]) (parted 0 0 0 q).rest a * L.row (f.u.at μ) side (q.1.slab.number j1 j2 a)).sum -
        hurriedOn L f.tables left hurried (L.row (f.u.at μ)) := by
  intro all chunk
  let early (q : Placed.V × List RowValues.V × Reduced.V) (b : Bool) a := (q.2.1.mapIdx fun i z => if (z.late && q.1.toTable.id ∈ hurried) = b then
    Reduced.eq.V q.2.2 1 (1 + i) * RowValues.overLanes.V z lanes a else 0).sum
  have size : Arr.size.V f.onCard = L.half := by simp [Arr.size.V, h.onCard]
  have e q side j1 j2 : ∑ i ∈ range L.half, Reduced.coef.V lanes 0 * f.onCard [i] * y.ofL * Reduced.coef.V q.2.2 0 *
      Reduced.eq.V q.2.2 0 (L.half * side + i) * Reduced.eq.V q.2.2 2 j1 * Reduced.eq.V q.2.2 3 j2 = chunk q side j1 j2 :=
    sum_congr rfl fun _ _ => by simp only [parted]; ring
  unfold Folded.weighValues.V
  simp only [size, e]
  refine wp_mono (wp_mapGains ?out (fun q μ => L.places q.1.slab fun side j1 j2 a => chunk q side j1 j2 * early q false a *
    L.row (f.u.at μ) side (q.1.slab.number j1 j2 a)) fine fun q m s fine => wp_bind (wp_define fun onA _ hA => wp_bind (wp_define fun onPlace _ hP =>
    wp_bind (wp_mono (h.claim fine) fun _ s' g => wp_pure ⟨?same, g.congr fun μ => ?_⟩)))) fun _ _ g => ?_
  case same => rfl
  · simp only [← sum_mul, h.overWords (List.of_mem_zip m).1]; simp only [sum_mul]
    refine sum_congr rfl fun side hs => sum_congr rfl fun j1 h1 => sum_congr rfl fun j2 h2 => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at hs h1 h2 ha
    change j1 < q.1.toTable.J1 at h1; change j2 < q.1.toTable.J2 at h2; change a < q.1.toTable.A at ha
    simp only [mul_assoc]
    rw [sum_same' (ha.trans_le q.1.slab.blocks_near.1), hP]
    · simp only [onFirst, onNone, digits.V, List.foldl, mul_zero, zero_add, h.sides]
      have same {n a b c d : ℕ} (x : b < n) (y : d ∈ range n) : n * a + b = n * c + d ↔ a = c ∧ b = d := digit_eq x (mem_range.1 y)
      simp +contextual only [same h2, same ha, same h1]
      simp only [ite_and, ite_mul, zero_mul, one_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_range, hs, h1, h2, ha, if_true]
      rw [hA _ (.cons ha .nil), mul_assoc]
      rfl
    · refine .cons ?_ .nil
      have lt {n m a b : ℕ} (ha : a < m) (hb : b < n) : n * a + b < m * n := by nlinarith
      simpa only [digits.V, List.foldl, mul_zero, zero_add, h.sides, Table.places.V, mul_assoc] using lt (lt (lt hs h1) ha) h2
  have zip {α β γ} (g : α × β → γ) (l : List α) (m : List β) : l.zip ((l.zip m).map g) = (l.zip m).map fun q => (q.1, g q) := by
    induction l generalizing m <;> cases m <;> simp [*]
  obtain ⟨rfl, g⟩ := g
  refine ⟨by rw [zip]; exact List.forall_mem_map.2 fun _ _ => rfl, by rw [List.map_map]; rfl, g.congr fun μ => eq_sub_of_add_eq ?_⟩
  rw [hurriedOn, zip, List.map_map, ← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun q _ => ?_)
  have none a (n : q.1.toTable.id ∉ hurried) : early q true a = 0 := List.sum_eq_zero (by simp +contextual [n, List.mem_mapIdx, @eq_comm F 0])
  have both a : Layout.lanes (f.onLane [·]) (parted 0 0 0 q).rest a = early q false a + early q true a := by
    trans (q.2.1.mapIdx fun i z => Reduced.eq.V q.2.2 1 (1 + i) * RowValues.overLanes.V z lanes a).sum; swap
    · simp only [early, List.mapIdx_eq_zipIdx_map, ← List.sum_map_add]
      exact congrArg _ (List.map_congr_left fun z _ => by cases (z.1.late && q.1.toTable.id ∈ hurried) <;> simp)
    simp only [RowValues.overLanes.V, Layout.lanes, parted, mul_sum, sum_mapIdx_comm]
    rw [show 32 = 4 * 8 from rfl, sum_pieces]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [onLane i (mem_range.1 hi) j (mem_range.1 hj)]
    simp only [List.mapIdx_eq_zipIdx_map, ← List.sum_map_mul_left, mul_left_comm]
  simp only [both, mul_add, add_mul, Layout.places, sum_add_distrib, Function.comp]
  split; · rfl
  simp [none _ ‹_›]
theorem wp_weighValues {zs x y lanes} (onLane : ∀ high < 4, ∀ low < 8, f.onLane [8 * high + low] =
    Reduced.eq.V lanes 0 high * Reduced.eq.V lanes 1 low) (fine : s.Fine) : let all := f.tables.zip (zs.zip x.onValues)
    let chunk q := L.chunk (Reduced.coef.V lanes 0) y.ofL (f.onCard [·]) (parted 0 0 0 q)
    wp (Folded.weighValues.V f zs x y lanes []) s fun left s' =>
      left.map (fun w => (w.onChunk, w.onChain)) = all.map (fun q => (chunk q, (parted 0 0 0 q).onChain)) ∧
      Gains s s' fun μ => (all.map fun q => L.places q.1.slab fun side j1 j2 a => chunk q side j1 j2 *
        Layout.lanes (f.onLane [·]) (parted 0 0 0 q).rest a * L.row (f.u.at μ) side (q.1.slab.number j1 j2 a)).sum :=
  wp_mono (wp_weighHurried h onLane fine) fun _ _ g => g.2.imp_right (·.congr fun _ => by simp [hurriedOn])

/-- **u is 0 at the numbers without a place**: batched in beside the rider c, for the meanings μ. -/
theorem wp_absent (fine : s.Fine) (μ) (c : F) : wp (Folded.absent.V f) s fun _ s' => ∃ δ, Gains s s' δ ∧
    (∀ μ, L.Absent (L.row (f.u.at μ)) → δ μ = 0) ∧ (Sure → c + δ μ = 0 → c = 0 ∧ L.Absent (L.row (f.u.at μ))) := by
  let E μ side k a := Layout.gap (L.row (f.u.at μ)) side (L.gaps.getD k (512, 0)) a; let K := max 1 L.gaps.length
  have used : (f.tables.map fun t => Table.chunks.V t.toTable * Table.blocks.V t.toTable).sum = L.used := by
    rw [Layout.used, ← h.tables, List.map_map]; rfl
  have ragged : (f.tables.filter fun t => t.toTable.A % block ≠ 0).map (·.slab) = L.tables.filter (·.A % 512 ≠ 0) := by
    rw [← h.tables, List.filter_map]; rfl
  have chunks : (f.tables.filter fun t => t.toTable.A % block ≠ 0).map (Table.chunks.V ·.toTable) =
      (L.tables.filter (·.A % 512 ≠ 0)).map fun t => t.J1 * t.J2 := by rw [← ragged, List.map_map]; rfl
  unfold Folded.absent.V
  simp only [h.shape, used, chunks, ← Layout.gaps_length, h.sides, blockAt_eq]
  refine wp_bind (wp_batch_if (fun _ : Fin K × Fin 512 => c) (fun j side => E μ side j.1 j.2) fun onSide _ _ _ l₁ => ?_)
  refine wp_bind (wp_eqCoins_if (fun _ : Fin 512 => c) (fun a k => ∑ side ∈ range L.sides, onSide side * E μ side k a) fun onBlock _ _ _ _ l₂ => ?_)
  refine wp_bind (wp_eqCoins_if (fun _ : Unit => c) (fun _ a => ∑ k ∈ range K, onBlock [k] * ∑ side ∈ range L.sides, onSide side * E μ side k a)
    fun onA _ _ _ _ l₃ => ?_)
  refine wp_bind (wp_mono (h.claim (by exact fine)) fun _ s' g => wp_bind (wp_mono (wp_forGains _ g.fine fun q _ s fine =>
    wp_bind (wp_mono (h.claim fine) fun _ _ g => wp_pure ⟨rfl, g⟩)) fun _ _ g' => wp_pure ⟨fun μ => ∑ a ∈ range 512, onA [a] *
      ∑ k ∈ range K, onBlock [k] * ∑ side ∈ range L.sides, onSide side * E μ side k a, (g.trans g').at.at.at.congr fun μ => ?_, fun μ a => ?_, fun y z => ?_⟩))
  · have from' {a} (ha : a < 512) k b : ∑ side ∈ range L.sides, ∑ x ∈ range (block - a), ∑ card ∈ range (L.cards - a / (512 / L.cards)),
        ∑ i ∈ range (512 / L.cards), (if a % (512 / L.cards) + x = 512 / L.cards * card + i then 1 else 0) * onSide side * onBlock [k] *
          onA [a + x] * f.u.at μ 1 [a / (512 / L.cards) + card, side, b, i] = ∑ x ∈ range 512, onA [x] * (onBlock [k] *
          ∑ side ∈ range L.sides, onSide side * Layout.gap (L.row (f.u.at μ)) side (a, b) x) := by
      simp only [mul_sum]; rw [sum_comm (s := range 512)]
      refine sum_congr rfl fun side _ => ?_
      have := Layout.sum_from (u := f.u.at μ) h.ok ha side b fun x => onSide side * onBlock [k] * onA [x]
      simp only [← mul_assoc] at this
      exact this.trans (sum_congr rfl fun _ _ => by ring)
    simp only [Pi.add_apply, from' (show 0 < 512 by decide), fun a => from' (show a % block < 512 from Nat.mod_lt _ (by decide)), mul_sum (range K)]
    rw [sum_comm (s := range 512), ← sum_subset (range_mono (le_max_right 1 L.gaps.length)) fun k _ no => sum_eq_zero fun a ha => by
      simp [E, List.getD_eq_default _ _ (show L.gaps.length ≤ k by simpa using no), Layout.gap, (mem_range.1 ha).not_ge, -List.getD_eq_getElem?_getD],
      Layout.sum_gaps fun k g => ∑ x ∈ range 512, onA [x] * (onBlock [k] * ∑ side ∈ range L.sides, onSide side * Layout.gap (L.row (f.u.at μ)) side g x)]
    generalize starts _ _ = firsts
    rw [← ragged, List.zip_map_left, List.map_map]; rfl
  · refine sum_eq_zero fun x hx => mul_eq_zero_of_right _ (sum_eq_zero fun k _ => mul_eq_zero_of_right _ (sum_eq_zero fun side hs =>
      mul_eq_zero_of_right _ ?_))
    by_cases lt : k < L.gaps.length
    · exact (Layout.absent_iff h.ok).1 a _ (mem_range.1 hs) _ (List.getD_eq_getElem _ _ lt ▸ List.getElem_mem lt) _ (mem_range.1 hx)
    · simp only [E, List.getD_eq_default _ _ (not_lt.1 lt)]; exact if_neg (mem_range.1 hx).not_ge
  · have := l₁ y fun j => l₂ y (fun a => l₃ y (fun _ => z) () a a.2) j.2 j.1 j.1.2
    refine ⟨(this (⟨0, by omega⟩, 0)).1, (Layout.absent_iff h.ok).2 fun side hs g m a ha => ?_⟩
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem m
    exact List.getD_eq_getElem _ _ lt ▸ (this (⟨k, by omega⟩, ⟨a, ha⟩)).2 side hs

omit h [Judge] in
/-- The point's weights by number. -/
def _root_.Readable.PointOfU.V.row (p : PointOfU.V) : Row F := fun side x => p.high [side, x / 512] * p.low [x % 512]
/-- The sheet has so many rows of n columns, and r is what its reduction left. -/
theorem wp_pointOf {r : Reduced.V} {rows n} (hr : r.weights[1]!.shape = [rows]) (hn : r.weights[2]!.shape = [n])
    (room : L.sides * (L.numbers / 512) * (512 / L.cards) ≤ rows * n) (long : r.points[2]!.length = log2 n)
    (eq : ∀ i < n, Reduced.eq.V r 2 i = eqAtV r.points[2]! i) : wp (Folded.pointOf.V f r) s fun p s' => s' = s ∧
      p.high.shape = [L.sides, L.numbers / 512] ∧ p.low.shape = [block] ∧
      (∀ card < L.cards, ∀ i < 512 / L.cards, p.low [512 / L.cards * card + i] =
        Reduced.coef.V r 1 * Reduced.eq.V r 0 card * eqAtV (r.points[2]!.take (log2 (512 / L.cards))) i) ∧
      ∀ w : Row F, ∑ card ∈ range L.cards, ∑ row ∈ range rows, ∑ i ∈ range n, Reduced.coef.V r 1 * Reduced.eq.V r 0 card *
        Reduced.eq.V r 1 row * Reduced.eq.V r 2 i * L.onSheet w [card, n * row + i] = L.dot w p.row := by
  obtain ⟨k, hk, two⟩ := (Nat.dvd_prime_pow (m := 9) Nat.prime_two).1 (Dvd.intro_left _ (Layout.run_eq h.ok))
  have e := Layout.run_eq h.ok
  have big : 512 / L.cards ≠ 1 := fun a => by have := Nat.le_of_dvd (by decide) h.ok.cards; rw [a] at e; omega
  have pos : 0 < 512 / L.cards := two ▸ Nat.two_pow_pos k
  unfold Folded.pointOf.V
  simp only [h.shape, h.sides, Arr.size.V, hr, hn, List.prod_singleton, List.splitAt_eq]
  refine wp_bind (wp_require fun whole => ?_)
  obtain ⟨m, rfl⟩ := of_decide_eq_true whole
  rw [Nat.mul_div_cancel_left _ pos]
  refine wp_bind (wp_eqArray (absurd · big) fun low _ hl => wp_bind (wp_eqArray (fun a => List.drop_of_length_le (by rw [long, a, mul_one]))
    fun high _ hh => wp_bind (wp_define fun H a hH => wp_bind (wp_define fun W b hW => wp_pure ⟨rfl, a, b, ?_⟩))))
  have same {n a b c d : ℕ} (x : b < n) (y : d ∈ range n) : n * a + b = n * c + d ↔ a = c ∧ b = d := digit_eq x (mem_range.1 y)
  have lt {card i} (hc : card < L.cards) (hi : i < 512 / L.cards) : 512 / L.cards * card + i < 512 := by nlinarith
  refine (and_iff_left_of_imp fun low w => ?_).2 fun card hc i hi => ?_; swap
  · rw [hW _ (.cons (lt hc hi) .nil), ← hl i hi]
    simp +contextual only [onFirst, onNone, same hi]
    simp [ite_and, hc, hi]
  let y (l : List ℕ) := Reduced.coef.V r 1 * Reduced.eq.V r 0 l[0]! * Reduced.eq.V r 1 (l[1]! / (512 / L.cards * m)) *
    Reduced.eq.V r 2 (l[1]! % (512 / L.cards * m))
  refine Eq.trans (sum_congr rfl fun card _ => ?_) ((Layout.dot_sheet h.ok w y room).trans ?_)
  · rw [sum_pieces rows]
    refine sum_congr rfl fun row _ => sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [mul_comm]; simp [y, Nat.mul_add_div (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  rw [Layout.dot_words h.ok, Layout.dot]
  refine sum_congr rfl fun side hs => ?_
  conv_rhs => rw [← Layout.blocks_eq h.ok, sum_pieces]
  refine sum_congr rfl fun b hb => ?_
  conv_rhs => rw [← e, sum_pieces, e]
  refine sum_congr rfl fun card hc => sum_congr rfl fun i hi => congrArg _ ?_
  rw [mem_range] at hs hb hc hi
  rw [PointOfU.V.row, Nat.mul_add_div (by decide), Nat.mul_add_mod, Nat.div_eq_of_lt (lt hc hi), Nat.mod_eq_of_lt (lt hc hi), add_zero,
    low card hc i hi, hH _ (.cons hs (.cons hb .nil))]
  simp only [Layout.start, y, List.getD_cons_zero, List.getD_cons_succ, onFirst, onNone]
  generalize hB : L.numbers / 512 * side + b = B
  have : B < rows * m := by
    have : B + 1 ≤ L.sides * (L.numbers / 512) := by nlinarith
    exact this.trans (Nat.le_of_mul_le_mul_right (by linarith [mul_right_comm rows m (512 / L.cards), mul_assoc rows (512 / L.cards) m]) pos)
  have hm : B % m < m := Nat.mod_lt _ (Nat.pos_of_ne_zero fun a => by simp [a] at this)
  have hr : B / m < rows := Nat.div_lt_of_lt_mul (mul_comm rows m ▸ this)
  have under : 512 / L.cards * (B % m) + i < 512 / L.cards * m := by nlinarith
  have cut : 512 / L.cards * B + i = 512 / L.cards * m * (B / m) + (512 / L.cards * (B % m) + i) := by
    conv_lhs => rw [← Nat.div_add_mod B m]
    ring
  conv_rhs => rw [← Nat.div_add_mod B m]
  simp +contextual only [eq_comm (b := m * (B / m) + B % m), same hm]
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, cut, Nat.mul_add_div (Nat.zero_lt_of_lt under), Nat.mul_add_mod, Nat.div_eq_of_lt under,
    Nat.mod_eq_of_lt under, eq _ under, ite_and, ite_mul, zero_mul, one_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_range, hm, hr, if_true,
    hh _ hm, add_zero, eqAtV_eq]
  rw [two, eqBy_split _ _ _ (two ▸ hi), log2_pow]; ring
/-- **The chain's masked weights at the point p**, from the sums V of its weights v over each block. -/
theorem Lies.chainAt {left : List LeftOnU.V} {all : List (Layout.Parted F)} {coef ofL : F} {v} (tables : all.map (·.t) = L.tables)
    (hl : left.map (fun w => (w.onChunk, w.onChain)) = all.map fun y => (L.chunk coef ofL (f.onCard [·]) y, y.onChain))
    {p : PointOfU.V} {c : F} {onCard onRun : ℕ → F} {V' : LeafV}
    (low : ∀ card < L.cards, ∀ i < 512 / L.cards, p.low [512 / L.cards * card + i] = c * onCard card * onRun i)
    (sums : ∀ t ∈ L.tables, ∀ b < t.blocks, V' [b] = ∑ card ∈ range L.cards, ∑ i ∈ range (512 / L.cards), ∑ lane ∈ range 32,
      onCard card * onRun i * f.onLane [lane] * v (512 * b + 512 / L.cards * card + i) lane) :
    ((f.tables.zip left).map fun q => ∑ side ∈ range L.sides, ∑ j1 ∈ range q.1.toTable.J1, ∑ j2 ∈ range q.1.toTable.J2,
      ∑ b ∈ range (Table.blocks.V q.1.toTable), c * q.2.onChunk side j1 j2 * q.2.onChain * p.high [side, Placed.blockAt.V q.1 j1 j2 b] * V' [b]).sum =
    L.dot (L.chainWeights coef ofL (f.onCard [·]) (f.onLane [·]) v all) p.row := by
  have mem y (m : y ∈ all) : y.t ∈ L.tables := tables ▸ List.mem_map_of_mem m
  refine Eq.trans ?_ (Layout.chain_at h.ok coef ofL mem (p.high [·, ·]) (p.low [·])).symm
  let g (q : Slab × (ℕ → ℕ → ℕ → F) × F) := ∑ side ∈ range L.sides, ∑ j1 ∈ range q.1.J1, ∑ j2 ∈ range q.1.J2,
    ∑ b ∈ range q.1.blocks, c * q.2.1 side j1 j2 * q.2.2 * p.high [side, q.1.blockAt j1 j2 b] * V' [b]
  trans (((f.tables.map (·.slab)).zip (left.map fun w => (w.onChunk, w.onChain))).map g).sum
  · simp only [List.zip_map, List.map_map, blockAt_eq]; rfl
  rw [h.tables, ← tables, hl, List.zip_map', List.map_map]
  refine congrArg _ (List.map_congr_left fun y m => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun b hb => ?_)
  rw [sums _ (mem y m) b (mem_range.1 hb)]
  conv_rhs => rw [← Layout.run_eq h.ok, sum_pieces, Layout.run_eq h.ok]
  simp only [mul_sum, Layout.lanes]
  refine sum_congr rfl fun _ hc => sum_congr rfl fun _ hi => sum_congr rfl fun _ _ => ?_
  rw [low _ (mem_range.1 hc) _ (mem_range.1 hi), add_assoc]; ring
omit h [Judge] in
/-- All tables' weights on row values after step 5. -/
def partedAll (v : ℕ → ℕ → F) (x : TwoRows.V) (tables : List Placed.V) (zs : List (List RowValues.V)) : List (Layout.Parted F) :=
  (tables.zip (zs.zip x.onValues)).map (parted v 0 0)
variable {v : ℕ → ℕ → F} {x : TwoRows.V} {zs : List (List RowValues.V)} (long : f.tables.length ≤ (zs.zip x.onValues).length)
include long
theorem Lies.parted_tables : (partedAll v x f.tables zs).map (·.t) = L.tables := by
  rw [← h.tables]
  conv_rhs => rw [← List.map_fst_zip long]
  simp only [partedAll, List.map_map]; rfl
omit h long in
theorem parted_chunks (coef ofL : F) (onCard) : (f.tables.zip (zs.zip x.onValues)).map
    (fun q => (L.chunk coef ofL onCard (parted 0 0 0 q), (parted 0 0 0 q).onChain)) =
    (partedAll v x f.tables zs).map fun y => (L.chunk coef ofL onCard y, y.onChain) := by rw [partedAll, List.map_map]; rfl
/-- **The gains of weighValues and the chain's masked weights** make up the terms of row values on the fold. -/
theorem Lies.moved {r : Row F} (absent : L.Absent r) (coef ofQ ofL : F) (cards : ∑ i ∈ range L.half, f.onCard [i] = 1)
    (lanes : ∑ i ∈ range 32, f.onLane [i] = 1) : let all := partedAll v x f.tables zs
    ((f.tables.zip (zs.zip x.onValues)).map fun q => L.places q.1.slab fun side j1 j2 a =>
      L.chunk coef ofL (f.onCard [·]) (parted 0 0 0 q) side j1 j2 * Layout.lanes (f.onLane [·]) (parted 0 0 0 q).rest a *
        r side (q.1.slab.number j1 j2 a)).sum + L.dot (L.chainWeights coef ofL (f.onCard [·]) (f.onLane [·]) v all) r =
      coef * L.folded (all.map (·.toLeft)) ofQ ofL (f.onCard [·]) (f.onLane [·]) r := by
  intro all
  refine Eq.trans (congrArg (· + _) ?_) (Layout.weighed h.ok coef ofQ ofL absent cards lanes fun y m =>
    ⟨h.parted_tables long ▸ List.mem_map_of_mem m, ?_⟩)
  · simp [all, partedAll, Function.comp_def, Layout.claimed, parted, Layout.chunk]
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 m; exact fun _ _ _ _ => rfl
end Readable.Direct
