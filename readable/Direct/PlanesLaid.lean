-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The index's rows hold the planes and the digits of addresses. -/
import Direct.IndexStage
import Direct.PlanesDealt
import Direct.PlanesBoxes
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] [Judge] {α β : Type}
local notation "cards" => Setting.parameters.cards
/-- It leaves the state as it is, and the result has this property. -/
def Yields (m : V α) (P : α → Prop) : Prop := ∀ s, wp m s fun a s' => P a ∧ s' = s
theorem Yields.pure {a : α} {P} (h : P a) : Yields (pure a) P := fun _ => wp_pure ⟨h, rfl⟩
theorem Yields.bind {m : V α} {f : α → V β} {P Q} (h : Yields m P) (g : ∀ a, P a → Yields (f a) Q) : Yields (m >>= f) Q :=
  fun s => wp_then (h s) fun a _ ⟨p, e⟩ => e ▸ g a p s
theorem Yields.require {b : Prop} : Yields (V.require b) fun _ => b := fun _ => wp_require (⟨·, rfl⟩)
theorem Yields.define (a : ArrV) : Yields (V.define a) fun y => y.shape = a.shape ∧ ∀ l, Below l a.shape → y l = a l :=
  .pure ⟨rfl, fun _ => clip_below⟩
theorem Yields.mapM {f : α → V β} {P : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, Yields (f a) (P a)) →
    Yields (l.mapM f) (List.Forall₂ P l)
  | [], _ => .pure .nil
  | a :: _, h => List.mapM_cons (m := V) .. ▸ (h a (.head _)).bind fun _ p => (mapM fun b m => h b (.tail _ m)).bind fun _ q =>
    .pure (.cons p q)
theorem Yields.flatMapM {f : α → V (List β)} {P : α → List β → Prop} : ∀ {l : List α}, (∀ a ∈ l, Yields (f a) (P a)) →
    Yields (l.flatMapM f) fun y => ∃ ys, List.Forall₂ P l ys ∧ y = ys.flatten
  | [], _ => .pure ⟨[], .nil, rfl⟩
  | a :: _, h => List.flatMapM_cons (m := V) .. ▸ (h a (.head _)).bind fun _ p =>
    (flatMapM fun b m => h b (.tail _ m)).bind fun _ ⟨_, q, e⟩ =>
      .pure ⟨_, .cons p q, e ▸ rfl⟩
theorem Yields.mono {m : V α} {P Q} (h : Yields m P) (g : ∀ a, P a → Q a) : Yields m Q := fun s => wp_mono (h s) fun a _ =>
    .imp_left (g a)
theorem forall₂_at {P : α → β → Prop} {l m} (h : List.Forall₂ P l m) {i} (a : i < l.length) : P l[i] (m[i]'(h.length_eq ▸ a)) :=
  (List.forall₂_iff_get.1 h).2 i a _

theorem Yields.given {shape fact} : Yields (V.fixedArray shape fact) fun y => y.shape = shape ∧ fact y :=
  fun _ => wp_fixedArray fun _ a b => ⟨⟨a, b⟩, rfl⟩
theorem given_digit (file rows low n) : Yields (V.given [rows, 2 ^ n] (.digit file low n)) fun y => y.shape = [rows, 2 ^ n] ∧
    ∀ i < rows, ∀ v < 2 ^ n, y [i, v] = if v = Word.digitOf (Setting.files file) low n i then 1 else 0 :=
  Yields.given.mono fun y h => ⟨h.1, fun i a v b => by
    simp [h.2, listed, datumOf, Bridge.Datum.val, flat, volume, Nat.le_sub_one_of_lt a, Nat.le_sub_one_of_lt b]⟩
theorem plane_eq (g first row value target) : Gather.plane.V g first row value target = g.planeAt first row value target := by
  have : overAll = sumAll (R := F) := funext fun ns => by induction ns <;> funext f <;> simp [overAll, sumAll, *]
  rw [Gather.plane.V, this]; rfl
/-- The shapes of a side's tensors. -/
def _root_.Readable.Matrix.planeShapes (A : Matrix) (c : ℕ) : List (List ℕ) :=
  [c, (A.rows c).getLast!, A.places / c] :: (A.gathers c).map fun g => [c, g.2.planes, 16 * g.1.cells]
theorem _root_.Readable.Matrix.PlanesOf.congr {A : Matrix} {string c s} {T T' : ℕ → Values} (h : A.PlanesOf string c s T)
    (fits : A.Fits c)
    (e : ∀ n < 4, ∀ l, Below l (A.planeShapes c)[n]! → T' n l = T n l) : A.PlanesOf string c s T' := by
  obtain ⟨x, y, z, g⟩ := List.length_eq_three.1 (show (A.gathers c).length = 3 by simp [Matrix.gathers, Matrix.sums, fits.2.1])
  have rows : A.rows c = [1, 2, 2 + y.1.planes, 2 + y.1.planes + z.1.planes] := by simp [Matrix.rows, g]
  refine ⟨fun _ a _ b => (e 0 four_pos _ (.cons a (.cons (by simp [rows]; omega) (.cons b .nil)))).trans (h.1 _ a _ b),
    fun j m _ a _ b => (h.2 j m _ a _ b).congr fun row _ u => e 0 four_pos _ (.cons a (.cons ?_ (.cons b .nil))),
    fun j m _ a _ b _ d low => (h.3 j m _ a _ b _ d low).congr fun row _ u => e _ (by omega) _ ?_,
    fun j m _ a _ b _ d low row u => (e _ (by omega) _ ?_).trans (h.4 j m _ a _ b _ d low row u)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp [rows, g] at u ⊢ <;> omega
  all_goals interval_cases j <;> simp [Matrix.planeShapes, g] at u b ⊢ <;> omega
/-- What the string makes for dealing j. -/
structure _root_.Readable.Dealt.V.Is (d : Dealt.V) (A : Matrix) (j : ℕ) : Prop where
  k : d.k = A.dealings[j]!.1
  gathers : (d.cube, d.mix) = (A.gathers cards)[j]!
  places : ∀ s < 2, ∀ x < A.places, let D := (A.side Setting.string s).deal j; d.sign [s * A.places + x, 0] = D.sign x ∧
    ∀ t < d.cube.room * cards * 2 ^ d.k, d.slot [s * A.places + x, t] = if t = D.sl x / 2 then 1 else 0
  half : ∀ a < 2 ^ d.k, ∀ q < d.k + 1, d.half [a, q] = if Run.inHalf d.k a q then 1 else 0
  sums : ∀ s < 2, ∀ f < A.firstSums d.k, let D := (A.side Setting.string s).deal j; let i := s * A.firstSums d.k + f
    d.mix.Spells 0 (d.mix.planeAt 0 · (d.letter [i, ·]) fun b h => d.block [i, h, b]) (D.letterOf f) (D.blockOf f % d.mix.cells)
      (D.blockOf f / d.mix.cells)
/-- **The planes of a matrix.** -/
theorem planes_ok {A : Matrix} (fits : A.Fits cards) {kind} (listed : A.Listed Setting.ground.gen kind) :
    Yields (Matrix.planes.V A kind) fun y =>
    ∃ ys : List (List LeafV), List.Forall₂ (fun s T => T.map (·.shape) = A.planeShapes cards ∧
      A.PlanesOf Setting.string cards s (T[·]!.entry)) [0, 1] ys ∧
      y = ys.flatten := by
  have three := fits.2.1
  have three' : (A.gathers cards).length = 3 := by simp [Matrix.gathers, Matrix.sums, three]
  simp only [Matrix.planes.V, pure_bind]
  refine (Yields.given.bind fun _ _ => .pure (P := ⊤) trivial).bind fun _ _ =>
    (Yields.mapM (P := fun (x : _ × ℕ) (d : Dealt.V) => d.Is A x.2) fun ⟨x, j⟩ m => ?_).bind fun dealt is => ?_; swap
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 m)
    have hj : j < 3 := by simpa [three, three'] using lt
    obtain ⟨e0, -, -, e⟩ := A.deal_eq fits hj
    simp only [List.getElem_zip, ← getElem!_pos A.dealings j (three ▸ hj), ← getElem!_pos (A.gathers cards) j (three' ▸ hj)]
    have code w (hw : w < 8) r : (w + 32 * r + 8 * j) % 8 = w ∧ (w + 32 * r + 8 * j) / 8 % 4 = j ∧ (w + 32 * r + 8 * j) / 32 =
      r := by omega
    have code' w (hw : w < 8) : (w + 8 * j) % 8 = w ∧ (w + 8 * j) / 8 % 4 = j := by omega
    have val := @Matrix.drawn_val A _ fits Setting.string _ _ _ _ listed
    refine Yields.given.bind fun _ h1 => Yields.given.bind fun _ h2 => Yields.given.bind fun _ h3 => Yields.given.bind fun _ h4 =>
      (Yields.define _).bind fun block ⟨_, hb⟩ => Yields.given.bind fun _ h5 => .pure ?_
    rw [h4.2] at hb
    refine ⟨rfl, rfl, fun s hs x hx => ⟨?_, fun t ht => ?_⟩, fun a ha q hq => ?_, fun s hs f hf => ?_⟩ <;>
      simp only [h1.2, h2.2, h3.2, h5.2]
    · rw [mul_comm s]; refine (val (by omega) (Run.below hs hx) one_pos).trans ?_
      simp only [Run.MatKind.plane, code' 1 (by omega), show A.kind.slots = A.places from rfl, Run.split_at hx]; rfl
    · rw [mul_comm s]; refine (val (by omega) (Run.below hs hx) ht).trans ?_
      simp [Run.MatKind.plane, code' 2 (by omega), show A.kind.slots = A.places from rfl, Run.split_at hx]
    · refine (val (by omega) ha hq).trans ?_
      simp only [Run.MatKind.plane, code' 5 (by omega), e0]; split <;> simp
    obtain ⟨good, k, blocks, firsts⟩ := A.deal_ok fits Setting.string hj s
    rw [k] at firsts; rw [mul_comm s]
    refine mix_spells good blocks (congrArg Prod.snd e) (fun l hl => (val (by omega) (Run.below hs hf) hl).trans ?_)
      (fun t ht => (val (code := 4 + 32 * (A.gathers cards)[j]!.2.room + 8 * j) (by omega) (Run.below hs hf) ht).trans ?_)
      fun b u h v => hb _ (.cons (Run.below hs hf) (.cons v (.cons u .nil)))
    · simp only [Run.MatKind.plane, code' 3 (by omega), firsts, Run.split_at hf]; rfl
    · simp only [Run.MatKind.plane, code 4 (by omega), firsts, Run.split_at hf, blocks, Nat.mul_div_cancel_left _ two_pos,
        Int.cast_ite,
        Int.cast_one, Int.cast_zero]; rfl
  obtain ⟨d0, d1, d2, rfl⟩ := List.length_eq_three.1 (is.length_eq.symm.trans (by simp [three, three']))
  have is (j : ℕ) (hj : j < 3) : ([d0, d1, d2][j]'hj).Is A j := by
    have := forall₂_at is (i := j) (by simpa [three, three']); rwa [List.getElem_zipIdx, zero_add] at this
  have gathers : A.gathers cards = [d0, d1, d2].map fun d => (d.cube, d.mix) :=
    List.ext_getElem three' fun j a _ => by rw [List.getElem_map, (is j (three' ▸ a)).gathers, getElem!_pos _ j a]
  have rows : A.rows cards = [1, 2, 2 + d1.cube.planes, 2 + d1.cube.planes + d2.cube.planes] := by simp [Matrix.rows, gathers]
  refine .flatMapM fun s hs => (Yields.define _).bind fun T ⟨shape, hT⟩ => (Yields.mapM fun d _ => .define _).bind fun Ts hTs =>
    .pure ?_
  replace hs : s < 2 := by simp at hs; omega
  obtain ⟨run, all, columns⟩ := A.columns_eq fits
  have place card (hc : card < cards) i (hi : i < A.places / cards) : placeAt cards card i < A.places := by
    have := Run.below hc (Nat.mod_lt i run)
    have := Run.below (Nat.div_lt_of_lt_mul (hi.trans_eq (columns.trans (mul_comm ..)))) (this.trans_eq all)
    have := Nat.div_mul_le_self A.places block
    unfold placeAt; dsimp only; omega
  have cube j (hj : j < 3) first x (hx : x < A.places) :=
    let d := is j hj; let ok := A.deal_ok fits Setting.string hj s; let e := A.deal_eq fits hj
    cube_spells ok.1 (ok.2.1.trans d.k.symm) (d.k ▸ fits.2.2.2.2.2.1 _ e.2.1) hx
      (d.k ▸ congrArg Prod.fst (d.gathers.trans e.2.2.2)) first
      (d.places s hs x hx).1 (d.places s hs x hx).2 d.half
  have at' card (hc : card < cards) i (hi : i < A.places / cards) row (hr : row < 2 + d1.cube.planes + d2.cube.planes) := by
    have := hT [card, row, i] (.cons hc (.cons (by simpa [rows] using hr) (.cons hi .nil)))
    simp only [onFirst, onNone, rows, plane_eq, List.zip_cons_cons, List.tail_cons, List.map_cons, List.zip_nil_left,
      List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.getElem!_cons_zero, add_assoc (s * _)] at this
    rw [← Nat.div_add_mod i (block / cards), box_in' _ (Nat.div_lt_of_lt_mul (hi.trans_eq (columns.trans (mul_comm ..))))
      (Nat.mod_lt i run),
      Nat.div_add_mod, ← add_assoc, show block * (i / (block / cards)) + block / cards * card + i % (block / cards) =
        placeAt cards card i from rfl] at this
    exact this
  obtain ⟨T0, T1, T2, rfl⟩ := List.length_eq_three.1 hTs.length_eq.symm
  refine ⟨?_, fun card hc i hi => ?_, fun j hj card hc i hi => ?_, fun j hj card hc y hy q hq low => ?_, fun j hj card hc y hy q hq low row hr => ?_⟩
  · simp only [List.forall₂_cons] at hTs; simp [Matrix.planeShapes, gathers, shape, hTs]
  iterate 2
    have a := cube 1 (by omega) 2 _ (place card hc i hi)
    have b := cube 2 (by omega) (2 + d1.cube.planes) _ (place card hc i hi)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a b
    rotate_left
  · obtain ⟨-, k, -, -⟩ := A.deal_ok fits Setting.string hj s
    have d := is j hj; have g := d.gathers.trans (A.deal_eq fits hj).2.2.2
    have t := (forall₂_at hTs (i := j) hj).2
    rw [show [T, T0, T1, T2][1 + j]! = [T0, T1, T2][j] by rw [add_comm]; exact getElem!_pos [T0, T1, T2] j hj]
    rw [← d.gathers] at hy ⊢; rw [k, ← d.k] at low ⊢; rw [← d.k] at g
    generalize [d0, d1, d2][j] = x at *
    have k11 := (d.k.trans k.symm).trans_le (A.deal_ok fits Setting.string hj s).1.sizes.2.1
    refine (d.sums s hs _ (Run.below (m := A.places / 2 ^ x.k) ((Run.below hy hc).trans_le ?_)
      (Nat.lt_succ_of_le low) |>.trans_eq (mul_comm ..))).congr
      fun row _ hr => (t _ (.cons hc (.cons (by simpa using hr) (.cons ((Run.below hy hq).trans_eq (mul_comm ..)) .nil)))).trans
        ?_
    · rw [show x.cube = _ from congrArg Prod.fst g]; exact Nat.div_mul_le_self ..
    · simpa only [onFirst, onNone, plane_eq, zero_add, add_assoc] using box_in (first := 0) (show x.k + 1 ≤ 16 by
        omega) _ hy (Nat.lt_succ_of_le low)
  · have d := is j hj; have t := (forall₂_at hTs (i := j) hj).2
    rw [show [T, T0, T1, T2][1 + j]! = [T0, T1, T2][j] by rw [add_comm]; exact getElem!_pos [T0, T1, T2] j hj]
    rw [← d.gathers] at hy hr; rw [(A.deal_ok fits Setting.string hj s).2.1, ← d.k] at low
    refine (t _ (.cons hc (.cons hr (.cons ((Run.below hy hq).trans_eq (mul_comm ..)) .nil)))).trans ?_
    simp only [onFirst, onNone]; refine sum_eq_zero fun _ _ => sum_eq_zero fun _ m => ?_
    have := mem_range.1 m; rw [if_neg (by omega), zero_mul]
  · refine (at' card hc i hi 1 (by omega)).trans ?_
    rw [a.2 1 (by omega), b.2 1 (by omega)]; simpa using! ((is 0 (by omega)).places s hs _ (place card hc i hi)).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> simp only [gathers, rows, List.map_cons, List.getElem!_cons_succ, List.getElem!_cons_zero]
    · exact a.1.congr fun row u v => by rw [at' card hc i hi row (by omega), b.2 row (by omega), if_neg (by omega)]; simp
    · exact b.1.congr fun row u v => by rw [at' card hc i hi row v, a.2 row (by omega), if_neg (by omega)]; simp
theorem planes_any (A kind) : Yields (Matrix.planes.V A kind) ⊤ := by
  simp only [Matrix.planes.V, pure_bind]
  exact (Yields.given.bind fun _ _ => .pure (P := ⊤) trivial).bind fun _ _ => (Yields.mapM (P := ⊤) fun _ _ =>
    Yields.given.bind fun _ _ =>
    Yields.given.bind fun _ _ => Yields.given.bind fun _ _ => Yields.given.bind fun _ _ => (Yields.define _).bind fun _ _ =>
    Yields.given.bind fun _ _ => .pure trivial).bind fun _ _ => (Yields.flatMapM (P := ⊤) fun _ _ =>
      (Yields.define _).bind fun _ _ =>
    (Yields.mapM fun _ _ => .define _).bind fun _ _ => .pure trivial).mono fun _ _ => trivial

/-- **The digits of the addresses**, one-hot. -/
def DigitsOf (file : ByteArray) (gates : ℕ) (bits : List ℕ) (T : Values) : Prop := ∀ card < cards, ∀ d < bits.length,
    ∀ v < 2 ^ bits[d]!, ∀ i < 2 * gates,
  T [card, ((bits.map (2 ^ ·)).take d).sum + v, i] = if v = Word.digitOf file (bits.take d).sum bits[d]! (2 * gates * card +
    i) then 1 else 0
theorem digits_ok (file gates bits) : Yields (addressDigits.V file gates bits) fun y =>
    y.shape = [cards, (bits.map (2 ^ ·)).sum, 2 * gates] ∧ DigitsOf (Setting.files file) gates bits y := by
  simp only [addressDigits.V, pure_bind]
  refine (Yields.mapM fun q _ => given_digit _ _ _ _).bind fun hot is => (Yields.define _).mono fun y ⟨shape, h⟩ =>
    ⟨shape, fun card hc d hd v hv i hi => ?_⟩
  have len : hot.length = bits.length := by simpa using is.length_eq.symm
  have is n (u : n < bits.length) := forall₂_at is (i := n) (by simpa)
  simp only [List.getElem_zip, starts_at, zero_add] at is
  rw [getElem!_pos bits d hd] at *
  have le := sums_le (bits.map (2 ^ ·)) (m := d) (by simpa)
  rw [List.getElem_map] at le
  rw [h _ (.cons hc (.cons (by omega) (.cons hi .nil))), ← (is d hd).2 _ (mul_assoc cards 2 gates ▸ Run.below hc hi) v hv]
  have sizes : hot.map (·.shape[1]!) = bits.map (2 ^ ·) := List.ext_getElem (by simpa) fun n u _ => by
    simp [(is n (by simpa [len] using u)).1]
  simp only [onFirst, onNone, onPlanes.V, List.map_map, Function.comp_def, Arr.size.V, List.prod_singleton, sizes]
  refine (sum_hit (n := d) (by simpa [len]) fun m hm ne => ?_).trans (by simp [starts_at, (is d hd).1, hv, onFirst, onNone])
  replace hm : m < bits.length := by simpa [len] using hm
  refine sum_eq_zero fun x u => ?_
  simp only [List.getElem_zip, List.getElem_map, starts_at, (is m hm).1, List.prod_singleton, List.getElem!_cons_succ,
    List.getElem!_cons_zero,
    mem_range, zero_add] at u ⊢
  rcases ne.lt_or_gt with w | w <;> have := sums_mono (bits.map (2 ^ ·)) w (by simpa) <;> rw [List.getElem_map] at this <;>
    rw [if_neg (by omega), zero_mul, zero_mul]
/-- **What the tensors of a kept oracle of the index are.** -/
def _root_.Readable.Indexed.Means : Indexed → List LeafV → Prop
  | .planes used, T => ∀ i (h : i < used.length), ∀ s < 2, (∀ n < 4, 8 * i + 4 * s + n < T.length ∧
      T[8 * i + 4 * s + n]!.shape = (used[i].planeShapes cards)[n]!) ∧
        used[i].PlanesOf Setting.string cards s (T[8 * i + 4 * s + ·]!.entry)
  | .addresses file gates bits, T => ∃ y, T = [y] ∧ y.shape = [cards, (bits.map (2 ^ ·)).sum, 2 * gates] ∧
    DigitsOf (Setting.files file) gates bits y
def _root_.Readable.Indexed.Listed : Indexed → Prop
  | .planes used => ∀ i (h : i < used.length), used[i].Fits cards ∧ used[i].Listed Setting.ground.gen (2 ^ 21 + i)
  | .addresses .. => True
theorem flatten_at [Inhabited α] {n} : ∀ {ys : List (List α)}, (∀ y ∈ ys, y.length = n) → ys.flatten.length = n * ys.length ∧
    ∀ i (h : i < ys.length), ∀ k < n, ys.flatten[n * i + k]! = ys[i][k]!
  | [], _ => by simp
  | y :: ys, all => by
    obtain rfl := all y (.head _)
    obtain ⟨a, b⟩ := flatten_at fun y m => all y (.tail _ m)
    refine ⟨by rw [List.flatten_cons, List.length_append, a, add_comm]; rfl, ?_⟩
    rintro (_ | i) h k lt
    · simp [lt, List.getElem?_append_left]
    · rw [List.getElem_cons_succ, ← b i _ k lt, mul_add_one, add_right_comm]; simp [List.getElem?_append_right]
theorem tensors_ok (x : Indexed) : Yields (Indexed.tensors.V x) (x.Listed → x.Means ·) := by
  cases x with
  | addresses => exact (digits_ok _ _ _).bind fun y h => .pure fun _ => ⟨y, rfl, h⟩
  | planes used =>
    by_cases h : (Indexed.planes used).Listed; swap
    · exact (Yields.flatMapM fun q _ => planes_any q.1 q.2).mono fun _ _ u => absurd u h
    have ok q (m : q ∈ used.zipIdx (2 ^ 21)) : q.1.Fits cards ∧ q.1.Listed Setting.ground.gen q.2 := by
      obtain ⟨a, b, c⟩ := List.mem_zipIdx m
      have := h (q.2 - 2 ^ 21) (by omega)
      rwa [← c, Nat.add_sub_cancel' a] at this
    refine (Yields.flatMapM fun q m => planes_ok (ok q m).1 (ok q m).2).mono ?_
    rintro _ ⟨ys, is, rfl⟩ - i hi s hs
    have len : ys.length = used.length := by simpa using is.length_eq.symm
    have is n (u : n < used.length) : ys[n].length = 8 ∧ ∀ s < 2, ∃ T : List LeafV, (∀ k < 4, ys[n][4 * s + k]! = T[k]!) ∧
      T.length = 4 ∧
        T.map (·.shape) = used[n].planeShapes cards ∧ used[n].PlanesOf Setting.string cards s (T[·]!.entry) := by
      obtain ⟨_, _ | @⟨_, x, _, _, a, _ | @⟨_, y, _, _, b, ⟨⟩⟩⟩, e⟩ := forall₂_at is (i := n) (by simpa)
      rw [List.getElem_zipIdx] at a b
      have four {T : List LeafV} (e : T.map (·.shape) = used[n].planeShapes cards) : T.length = 4 := by
        simpa [Matrix.planeShapes, Matrix.gathers, Matrix.sums, (h n u).1.2.1] using congrArg List.length e
      obtain ⟨c, d⟩ := flatten_at (ys := [x, y]) (n := 4) (by simp [four a.1, four b.1])
      refine e ▸ ⟨c, fun s hs => ⟨_, d s hs, ?_⟩⟩
      interval_cases s; exacts [⟨four a.1, a⟩, ⟨four b.1, b⟩]
    obtain ⟨a, b⟩ := flatten_at (ys := ys) (n := 8) fun y m => by
      obtain ⟨n, u, rfl⟩ := List.getElem_of_mem m; exact (is n (len ▸ u)).1
    obtain ⟨T, e, four, shapes, P⟩ := (is i hi).2 s hs
    have at' k (hk : k < 4) := (congrArg _ (add_assoc ..)).trans ((b i (len ▸ hi) _ (by omega)).trans (e k hk))
    refine ⟨fun n u => ⟨by omega, by simp [-List.getElem!_eq_getElem?_getD, at' n u, ← shapes, getElem!_pos, four, u]⟩,
      P.congr (h i hi).1 fun n u _ _ => by rw [at' n u]⟩

def _root_.Readable.Kept.V.Carries (k : Kept.V) (run : ℕ) (rows : Values) (T : List LeafV) : Prop :=
  laidApart (cards * k.rows) run k.parts k.tensors (T.map (·.shape)) ∧ List.Forall₂ (fun t (x : LeafV) =>
    ∀ card < cards, ∀ r < t.rows, ∀ j < x.shape.getLast!, k.read run rows t card (t.pitch * r + j) = x [card, r, j]) k.tensors T
def ArrV.Agrees (a : ArrV) (x : Values) : Prop := ∀ l, Below l a.shape → x l = a l
/-- **The index's rows hold what is kept.** -/
def IndexHolds (length width : ℕ) (all : List (ℕ × Indexed)) (a : ArrV) : Prop := ∀ q ∈ all, ∃ T, q.2.Means T ∧
  ∀ x, a.Agrees x → (Indexed.layout.V q.2 q.1 cards length width).Carries (length / cards) x T
theorem layIndex_ok (length width all) : Yields (layIndex.V length width all) fun a =>
    let rows := all.map fun q => (Indexed.layout.V q.2 q.1 cards length width).rows
    a.shape = [length, cards * rows.sum] ∧ ((∀ q ∈ all, q.2.Listed) → IndexHolds length width all a) := by
  simp only [layIndex.V, pure_bind]
  refine (Yields.mapM (P := fun q x => x.1 = Indexed.layout.V q.2 q.1 cards length width ∧ (q.2.Listed → q.2.Means x.2)) fun q m
    =>
    (tensors_ok q.2).bind fun T u => .pure ⟨rfl, u⟩).bind fun L is => Yields.require.bind fun _ firsts => ?_
  refine (Yields.mapM (P := fun (x : Kept.V × List LeafV) (y : LeafV) => ∀ rows : Values,
    (∀ card < cards, ∀ row < cards * x.1.rows, ∀ j < length / cards,
    rows [length / cards * card + j, x.1.first + cards * (row % x.1.rows) + row / x.1.rows] = y [card, row, j]) →
      x.1.Carries (length / cards) rows x.2)
    fun ⟨k, T⟩ _ => Yields.require.bind fun _ apart => (Yields.mapM fun _ _ => .define _).bind fun parts hp =>
      (Yields.define _).mono fun y ⟨_, hy⟩ rows read => ⟨apart, ?_⟩).bind fun laid hl => .pure ⟨?_, fun h q m => ?_⟩; rotate_right
  · obtain ⟨a, b, c, d⟩ := of_decide_eq_true apart
    dsimp only at *
    rw [List.forall₂_map_right_iff] at d
    refine List.forall₂_iff_get.2 ⟨d.length_eq, fun n u v card hc r hr j hj => ?_⟩
    simp only [List.get_eq_getElem] at *
    obtain ⟨-, e, -, f⟩ := forall₂_at d u
    have lt := Run.below hr (hj.trans_le e)
    have p : k.tensors[n].part < k.parts.length := by
      by_contra no; rw [getElem!_neg k.parts _ no] at f; exact absurd f (show ¬ _ ≤ 0 by omega)
    rw [getElem!_pos k.parts _ p] at f
    have low : k.tensors[n].first + (k.tensors[n].pitch * r + j) < _ := lt_of_lt_of_le (by omega) f
    have col := (Nat.mod_lt (k.tensors[n].first + (k.tensors[n].pitch * r + j))
      (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt low))).trans_le
      (b _ (List.getElem_mem p))
    have row := (Nat.add_lt_add_left (Nat.div_lt_of_lt_mul (low.trans_eq (mul_comm ..))) _).trans_le
      ((List.getElem_map (l := k.parts) Prod.fst ▸ sums_le (k.parts.map Prod.fst) (by simpa) :).trans a)
    have part := (forall₂_at hp (i := k.tensors[n].part) (by simpa)).2
    rw [List.getElem_zipIdx, zero_add] at part
    rw [Kept.V.read, getElem!_pos k.parts _ p, read _ hc _ row _ col, hy _ (.cons hc (.cons row (.cons col .nil)))]
    simp only [onFirst, onNone]
    refine (runs_hit (fun (x : LeafV) i => x [card, i]) p _ low).trans ((part _ (.cons hc (.cons low .nil))).trans ?_)
    have := part_hit (L := k.tensors.zip T) (width := (·.shape.getLast!)) (fun x a b => x [card, a, b])
      (List.pairwise_map.1 ((List.map_fst_zip d.length_eq.le).symm ▸ c)) (fun q m => (List.forall₂_zip d m).2.1) (n :=
        n) (by simp [u, v])
      (r := r) (j := j) (by simpa) (by simpa using hj)
    simp only [List.getElem_zip, add_assoc, onFirst, onNone] at this ⊢
    exact this
  · refine congrArg (fun l : List ℕ => [length, cards * l.sum]) ?_
    exact List.ext_getElem (by simp [is.length_eq]) fun n u v => by simp [(forall₂_at is (i := n) (by simpa using v)).1]
  obtain ⟨n, u, rfl⟩ := List.getElem_of_mem m
  obtain ⟨a, b⟩ := forall₂_at is u
  refine ⟨_, b (h _ m), fun x hx => a ▸ forall₂_at hl _ _ fun card hc row hr j hj => ?_⟩
  have fst (f : Kept.V × List LeafV → ℕ) : (L.zip laid).map (f ·.1) = L.map f := by
    rw [← Function.comp_def f, ← List.map_map, List.map_fst_zip hl.length_eq.le]
  have := rows_hit (L := L.zip laid) (first := (·.1.1.first)) (rows := (·.1.1.rows)) (fun x a b d => x.2 [a, b, d])
    ((fst (·.1.first)).trans ((of_decide_eq_true firsts).trans (by rw [fst (cards * ·.1.rows)]))) (n := n)
    (by simp [← hl.length_eq, ← is.length_eq, u]) hc hj (by simpa using hr)
  rw [fst (·.1.rows), List.getElem_zip] at this
  exact (hx _ (.cons ((Run.below hc hj).trans_le (Nat.mul_div_le ..)) (.cons this.1 .nil))).trans this.2

def _root_.Readable.Kept.V.Sized (k : Kept.V) (n : ℕ) (shape : List ℕ) : Prop :=
  ∃ t ∈ k.tensors[n]?, t.rows = shape[1]! ∧ shape[2]! ≤ t.pitch ∧ (1024 ∣ shape[2]! → t.pitch = shape[2]!)
omit [Judge]
theorem _root_.Readable.Kept.V.Carries.at {k : Kept.V} {run rows T} (h : k.Carries run rows T) {n} (lt : n < T.length) {a b}
    (e : T[n]!.shape = [cards, a, b]) : k.Sized n [cards, a, b] ∧ ∀ l, Below l [cards, a, b] → k.tensor run rows n l =
      T[n]! l := by
  have u : n < k.tensors.length := h.2.length_eq ▸ lt
  have d := forall₂_at (of_decide_eq_true h.1).2.2.2 u
  have g := forall₂_at h.2 u
  rw [getElem!_pos T n lt] at *; rw [List.getElem_map, e] at d; rw [e, d.1] at g
  refine ⟨⟨_, List.getElem?_eq_getElem u, d.1, d.2.1, d.2.2.1⟩, ?_⟩
  rintro _ (_ | ⟨x, _ | ⟨y, _ | ⟨z, ⟨⟩⟩⟩⟩)
  rw [Kept.V.tensor, getElem!_pos k.tensors n u]; exact g _ x _ y _ z
variable {length width first : ℕ} {all a rows} (h : IndexHolds length width all a) (same : a.Agrees rows)
include h same
theorem IndexHolds.planes {used} (m : (first, .planes used) ∈ all) {i s} (hi : i < used.length) (fits :
    used[i].Fits cards) (hs : s < 2) :
    let k := Indexed.layout.V (.planes used) first cards length width
    (∀ n < 4, let shape := (used[i].planeShapes cards)[n]!; let n := 8 * i + 4 * s + n
      k.Sized n shape ∧ ∀ l, Below l shape → k.tensor (length / cards) rows n l = k.tensor (length / cards) a n l) ∧
      used[i].PlanesOf Setting.string cards s fun n => k.tensor (length / cards) rows (8 * i + 4 * s + n) := by
  obtain ⟨T, means, carries⟩ := h _ m
  obtain ⟨shapes, P⟩ := means i hi s hs
  have this n (u : n < 4) : ∃ a b, (used[i].planeShapes cards)[n]! = [cards, a, b] := by
    obtain ⟨x, y, z, g⟩ := List.length_eq_three.1 (show (used[i].gathers cards).length = 3 by
      simp [Matrix.gathers, Matrix.sums, fits.2.1])
    interval_cases n <;> simp [Matrix.planeShapes, g]
  refine ⟨fun n u => ?_, P.congr fits fun n u => ?_⟩ <;> obtain ⟨a, b, e⟩ := this n u <;> rw [e] <;>
    have g x same := (carries x same).at (shapes n u).1 ((shapes n u).2.trans e)
  exacts [⟨(g _ same).1, fun l m => ((g _ same).2 l m).trans ((g _ fun _ _ => rfl).2 l m).symm⟩, (g _ same).2]
theorem IndexHolds.addresses {file gates bits} (m : (first, .addresses file gates bits) ∈ all) :
    let k := Indexed.layout.V (.addresses file gates bits) first cards length width
    k.Sized 0 [cards, (bits.map (2 ^ ·)).sum, 2 * gates] ∧
      DigitsOf (Setting.files file) gates bits (k.tensor (length / cards) rows 0) := by
  obtain ⟨_, ⟨y, rfl, shape, P⟩, carries⟩ := h _ m
  obtain ⟨a, b⟩ := (carries _ same).at one_pos shape
  refine ⟨a, fun card hc d hd v hv i hi => (b _ (.cons hc (.cons ?_ (.cons hi .nil)))).trans (P card hc d hd v hv i hi)⟩
  have := sums_le (bits.map (2 ^ ·)) (m := d) (by simpa)
  rw [List.getElem_map, ← getElem!_pos bits d hd] at this; omega
end Readable.Direct
