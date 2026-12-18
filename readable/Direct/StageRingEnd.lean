-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ring's test at a point, on plain values. -/
import Direct.StageRingMath
import Direct.StageLayout
import Protocol.Wholes
import KL.BinOpen
noncomputable section
open scoped Classical NNRat
namespace Readable.Direct.Ring
open Finset KL
theorem point_luck {p : ℕ} [Big p] (gen) {J : Type} (D : J → ℕ → ZMod p) : Pr [2] (fun raw => ¬
    ((∀ j, ∑ h ∈ range 864, Made.points.val gen (raw 0) [0] ^ h * D j h = 0) → ∀ j, ∀ h < 864, D j h = 0)) ≤ up (slack * (863 : ℕ) / p) := by
  simp only [Classical.not_imp]
  refine Pr_unless fun no => ?_
  push Not at no
  obtain ⟨j, h, hh, no⟩ := no
  refine le_trans ?_ (KL.RulesKit.point_catch (counts := [2]) gen 0 863 0 (by decide) (by norm_num) (by norm_num) fun u => D j (u.headD 0))
  refine Pr_mono fun raw z y => no (y ?_ h (by omega) 0 le_rfl)
  exact (sum_congr rfl fun h _ => by simp [mul_comm]).trans (z j)
theorem risk_le : risk ≤ 1 / 2 ^ 121 := by decide +kernel
theorem le_largest {l : List ℕ} {x} (h : x ∈ l) : x ≤ largest l := by
  rw [largest, List.foldl_max]; exact le_max_of_le_right (by
    cases e : l.max? with
    | none => simp_all
    | some m => exact (List.max?_eq_some_iff.1 e).2 x h)
theorem starts_get {l : List ℕ} {i} (h : i < l.length) : (starts l)[i]? = some (first (l.getD · 0) i) := by
  rw [starts, List.getElem?_dropLast, if_pos (by simpa using h), List.getElem?_eq_getElem (by simp; omega), List.getElem_scanl,
    ← List.sum_eq_foldl]
  congr 1
  induction i with
  | zero => simp [first]
  | succ i ih => rw [List.sum_take_succ _ _ (by omega), ih (by omega), first, first, sum_range_succ, List.getD_eq_getElem]
theorem first_length (l : List ℕ) : first (l.getD · 0) l.length = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [first, List.length_cons, sum_range_succ', List.sum_cons, add_comm]; exact congrArg _ ih

/-- The sizes that a stage requires make a layout. -/
theorem _root_.Readable.Direct.Layout.ok_of {c sides rows : ℕ} {ts : List Slab} (hs : sides = 1 ∨ sides = 2) (hc : c ∣ 64) (d : sides ∣ c)
    (hr : 0 < rows) (each : ∀ t ∈ ts, 0 < t.J1 * t.A * t.J2 * t.rows ∧ t.rows ≤ rows)
    (room : ∀ t ∈ ts, 512 ∣ t.first ∧ t.first + t.span ≤ (ts.map (·.span)).sum)
    (apart : ts.Pairwise fun s t => s.id ≠ t.id ∧ (s.first + s.span ≤ t.first ∨ t.first + t.span ≤ s.first)) :
    let L : Layout := ⟨sides, log2 (c / sides), roundUp (ts.map (·.span)).sum (c * 2 * 512), rows, ts⟩
    L.Ok ∧ L.cards = c ∧ L.half = c / sides := by
  intro L
  have half : L.half = c / sides := by
    obtain ⟨w, -, e⟩ := (Nat.dvd_prime_pow (m := 6) Nat.prime_two).1 ((Nat.div_dvd_of_dvd d).trans hc)
    rw [Layout.half, e, show L.w = log2 (c / sides) from rfl, e, log2, Nat.clog_pow _ _ one_lt_two]
  have cards : L.cards = c := by rw [Layout.cards, half]; exact Nat.mul_div_cancel' d
  have := Nat.pos_of_dvd_of_pos hc (by norm_num)
  refine ⟨⟨hs, cards ▸ hc, cards ▸ Dvd.intro_left _ (congrArg _ (mul_assoc c 2 512).symm), hr, fun t ht => ?_,
    le_ceilDiv_mul (by omega), apart⟩, cards, half⟩
  have := (each t ht).1
  simp only [CanonicallyOrderedAdd.mul_pos] at this
  exact ⟨(room t ht).1, (room t ht).2, (each t ht).2, this.1.1.1, this.1.1.2, this.1.2, this.2⟩

variable {F : Type} [Field F] (ys : List Whole) (y : (i card run row column : ℕ) → F)
instance : Inhabited Whole := ⟨0, 0, 0, 0, 92⟩
def n1 := largest (ys.map (·.columns))
def n2 := largest (ys.map (·.rows))
def n3 := first (ys[·]!.runs) ys.length
/-- A card's tensors, one behind the other. -/
def all {α : Type} [AddCommMonoid α] (y : (i run row column : ℕ) → α) := stack ys.length (ys[·]!.runs) (ys[·]!.rows) (ys[·]!.columns) y
/-- **The true sums** on (card, l, k). -/
def honest (b1 b2 b3 : ℕ → F) (card h : ℕ) : F := (sums (n1 ys) (n2 ys) (n3 ys) b1 b2 b3 (all ys (y · card))).coeff h
def Each (cards : ℕ) (P : ℕ → F → Prop) : Prop := ∀ i < ys.length, ∀ card < cards, ∀ run < ys[i]!.runs, ∀ row < ys[i]!.rows,
  ∀ column < ys[i]!.columns, P i (y i card run row column)
/-- What the caller owes. -/
def owed (cards : ℕ) (onCard : ℕ → F) (onRun : ℕ → ℕ → F) (onRow onColumn : ℕ → F) : F := ∑ i ∈ range ys.length, ∑ card ∈ range cards,
  ∑ run ∈ range ys[i]!.runs, ∑ row ∈ range ys[i]!.rows, ∑ column ∈ range ys[i]!.columns,
    onCard card * onRun i run * onRow row * onColumn column * y i card run row column
def inParts (reach n : ℕ) : ℕ := ((ys.filter (·.reach = reach)).map fun y => ceilDiv y.runs n * y.rows * y.columns * 2 ^ y.bits).sum * 128 * 248
def parts (reach : ℕ) : ℕ := ((List.range' 1 64).find? fun n => (inParts ys reach n).size + 3 ≤ reach).getD 1
def most (reach : ℕ) : ℕ := inParts ys reach (parts ys reach)
/-- The runs of a part of tensor i. -/
def share (i : ℕ) : ℕ := ceilDiv ys[i]!.runs (parts ys ys[i]!.reach)
def padded : List Whole := ys.map fun y => { y with runs := roundUp y.runs (parts ys y.reach) }
def Has (reach part i run : ℕ) : Prop := ys[i]!.reach = reach ∧ run < ys[i]!.runs ∧ run / share ys i = part
/-- The runs in a part of the tensors of one reach. -/
def only (reach part i card run row column : ℕ) : F := if Has ys reach part i run then y i card run row column else 0
def honestOn (b1 b2 b3 : ℕ → F) (reach part : ℕ) := honest (padded ys) (only ys y reach part) b1 b2 b3
variable {ys y} {b1 b2 b3 : ℕ → F} {cards : ℕ}
theorem room {i} (h : i < ys.length) : ys[i]!.columns ≤ n1 ys ∧ ys[i]!.rows ≤ n2 ys := by
  rw [getElem!_pos ys i h]; exact ⟨le_largest (List.mem_map_of_mem (List.getElem_mem h)), le_largest (List.mem_map_of_mem (List.getElem_mem h))⟩
theorem owed_eq (x : F) (onCard) {onRun onRow onColumn}
    (h3 : ∀ i < ys.length, ∀ t < ys[i]!.runs, onRun i t = (poly 488 b3 (first (ys[·]!.runs) i + t)).eval x)
    (h2 : ∀ j < n2 ys, onRow j = (poly 248 b2 j).eval x) (h1 : ∀ j < n1 ys, onColumn j = (poly 128 b1 j).eval x) :
    owed ys y cards onCard onRun onRow onColumn = ∑ card ∈ range cards, onCard card * ∑ h ∈ range 864, x ^ h * honest ys y b1 b2 b3 card h := by
  rw [owed, sum_comm]
  refine sum_congr rfl fun card _ => ?_
  unfold honest
  rw [sums_eval, n3, all, stack_sum (fun i h => (room h).1) fun i h => (room h).2]
  simp only [mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun t ht => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [mem_range] at hi ht hj hk
  rw [h3 i hi t ht, h2 j (hj.trans_le (room hi).2), h1 k (hk.trans_le (room hi).1)]; ring
theorem sum_cells (f : ℕ → F) : ∑ h ∈ range 864, f h = ∑ l ∈ range 27, ∑ k ∈ range 32, f (32 * l + k) :=
  Layout.sum_cards (L := ⟨27, 5, 0, 0, []⟩) f
theorem parts_pos (ρ) : 0 < parts ys ρ := by
  unfold parts; cases e : List.find? _ _; · exact one_pos
  exact (List.mem_range'_1.1 (List.mem_of_find?_eq_some e)).1
theorem padded_at {i} (h : i < ys.length) : (padded ys)[i]! = { ys[i]! with runs := share ys i * parts ys ys[i]!.reach } := by
  simp [padded, share, roundUp, h]
theorem padded_length : (padded ys).length = ys.length := List.length_map _
theorem runs_le (i) : ys[i]!.runs ≤ share ys i * parts ys ys[i]!.reach := le_ceilDiv_mul (parts_pos _)
theorem part_lt {i t} (h : t < ys[i]!.runs) : t / share ys i < parts ys ys[i]!.reach := Nat.div_lt_of_lt_mul (h.trans_le (runs_le i))
variable {R : List ℕ}
theorem owed_parts (n : R.Nodup) (all : ∀ y ∈ ys, y.reach ∈ R) (w u : ℕ → ℕ → F) {onCard onRun onRow onColumn}
    (h : ∀ i < ys.length, ∀ t < ys[i]!.runs, onRun i t = w (R.idxOf ys[i]!.reach) (t / share ys i) * u i t) :
    owed ys y cards onCard onRun onRow onColumn = ∑ n ∈ range R.length, ∑ p ∈ range (parts ys R[n]!),
      w n p * owed (padded ys) (only ys y R[n]! p) cards onCard u onRow onColumn := by
  simp only [owed, padded_length, mul_sum (range ys.length), sum_comm (t := range ys.length)]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have lt := List.idxOf_lt_length_of_mem (all _ (List.getElem_mem hi)); rw [← getElem!_pos ys i hi] at lt
  have at' : R[R.idxOf ys[i]!.reach]! = ys[i]!.reach := by rw [getElem!_pos R _ lt, List.getElem_idxOf]
  rw [sum_eq_single_of_mem _ (mem_range.2 lt) fun m hm ne => ?_, at', padded_at hi]
  · simp only [mul_sum (range cards), sum_comm (t := range cards)]
    refine sum_congr rfl fun card _ => ?_
    simp only [mul_sum (range (_ * _))]; rw [sum_comm (s := range (parts ..))]
    refine sum_subset_zero_on_sdiff (range_mono (runs_le i)) (fun t ht => ?_) fun t ht => ?_
    · simp only [mem_sdiff, mem_range] at ht; simp [only, Has, ht.2, -List.getElem!_eq_getElem?_getD]
    rw [mem_range] at ht
    rw [sum_eq_single_of_mem _ (mem_range.2 (part_lt ht)) fun p _ ne => by simp [only, Has, ne.symm, -List.getElem!_eq_getElem?_getD], h i hi t ht]
    simp only [only, Has, ht, and_self, if_true, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · have : ys[i]!.reach ≠ R[m]! := fun e => ne (by rw [e, getElem!_pos R m (mem_range.1 hm), n.idxOf_getElem])
    simp [only, Has, this, -List.getElem!_eq_getElem?_getD]
/-- A card, a reach and a part. -/
abbrev Group (ys : List Whole) (R : List ℕ) (cards : ℕ) := {g : ℕ × ℕ × ℕ // g.1 < cards ∧ g.2.1 ∈ R ∧ g.2.2 < parts ys g.2.1}
/-- Sums in range keep the entries small. -/
theorem small (has : ∀ y ∈ ys, y.reach ∈ R) (short : ∀ ρ ∈ R, (most ys ρ).size + 3 ≤ ρ) : let zs := padded ys; let w (g : Group ys R cards) : ℤ := 2 ^ (most ys g.1.2.1).size
    Lucky (n1 zs) (n2 zs) (n3 zs) (fun g : Group ys R cards => all zs (only ys y g.1.2.1 g.1.2.2 · g.1.1)) (-w ·) w b1 b2 b3 →
    (∀ g : Group ys R cards, ∀ h < 864, Small (w g) (honestOn ys y b1 b2 b3 g.1.2.1 g.1.2.2 g.1.1 h)) →
    Each ys y cards fun i => Small (2 ^ ys[i]!.reach) := by
  intro zs w luck h i hi card hc t ht j hj k hk
  have m : ys[i]!.reach ∈ R := getElem!_pos ys i hi ▸ has _ (List.getElem_mem hi)
  have hi' : i < zs.length := hi.trans_eq padded_length.symm
  have e : zs[i]! = _ := padded_at hi
  have ht' : t < zs[i]!.runs := e ▸ ht.trans_le (runs_le i)
  replace hj : j < zs[i]!.rows := e ▸ hj
  replace hk : k < zs[i]!.columns := e ▸ hk
  have := first_le (runs := (zs[·]!.runs)) hi'
  have := luck h ⟨(card, _, _), hc, m, part_lt ht⟩ (first (zs[·]!.runs) i + t) (by unfold n3; omega) j (hj.trans_le (room hi').2) k (hk.trans_le (room hi').1)
  beta_reduce at this
  rw [all, stack_at (runs := (zs[·]!.runs)) (rows := (zs[·]!.rows)) (columns := (zs[·]!.columns)) hi' ht' hj hk, only, if_pos ⟨rfl, ht, rfl⟩] at this
  exact this.mono (le_trans (le_of_eq (by ring)) (pow_le_pow_right₀ one_le_two (short _ m)))
theorem sum_filter_at (p : Whole → Prop) [DecidablePred p] (f : Whole → ℕ) :
    ((ys.filter p).map f).sum = ∑ i ∈ range ys.length, if p ys[i]! then f ys[i]! else 0 := by
  induction ys with
  | nil => rfl
  | cons a l ih => by_cases e : p a <;> simp [sum_range_succ', e, ih, add_comm]
/-- Honest sums are in range. -/
theorem honest_small (h1 : ∀ i, Bit (b1 i)) (h2 : ∀ i, Bit (b2 i)) (h3 : ∀ i, Bit (b3 i))
    (h : Each ys y cards fun i => Small (2 ^ ys[i]!.bits)) {card} (hc : card < cards) (ρ p k) : Small (most ys ρ) (honestOn ys y b1 b2 b3 ρ p card k) := by
  let M i t (_ _ : ℕ) : ℤ := if Has ys ρ p i t then 2 ^ ys[i]!.bits else 0
  refine (sums_small (y := all (padded ys) (only ys y ρ p · card)) (M := all (padded ys) M) h1 h2 h3 (fun _ _ _ _ _ _ => ?_) k).mono ?_
  · unfold all stack
    refine .sum fun i hi => .sum fun t ht => ?_
    rw [mem_range, padded_length] at hi; simp only [only, M, padded_at hi]
    split_ifs with a b
    exacts [h i hi card hc t b.2.1 _ a.2.1 _ a.2.2, ⟨0, by simp⟩, ⟨0, by simp⟩]
  · have := stack_sum (R := ℤ) (runs := ((padded ys)[·]!.runs)) (y := M) (fun i h => (room (ys := padded ys) h).1) (fun i h => (room h).2) 1
    simp only [Pi.one_apply, one_mul] at this
    rw [n3, all, this, most, inParts, sum_filter_at, padded_length]
    push_cast; gcongr with i hi
    simp only [M, padded_at (mem_range.1 hi), sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_filter]
    split_ifs with e; swap; · simp [Has, e, -List.getElem!_eq_getElem?_getD]
    have : #{t ∈ range (share ys i * parts ys ys[i]!.reach) | Has ys ρ p i t} ≤ share ys i := by
      refine (card_le_card (t := Ico (share ys i * p) (share ys i * p + share ys i)) fun t m => ?_).trans (by simp)
      obtain ⟨a, -, -, rfl⟩ := mem_filter.1 m
      exact mem_Ico.2 ⟨Nat.mul_div_le .., Nat.lt_mul_div_succ _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (mem_range.1 a)))⟩
    rw [show ceilDiv _ _ = share ys i by rw [share, e], ← mul_assoc, ← mul_assoc, mul_comm (_ * _ : ℤ) (Nat.cast _), mul_assoc (Nat.cast (share ys i))]
    gcongr
end Readable.Direct.Ring
