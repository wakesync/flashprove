-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the sum-check over columns leaves of a claim on tiles. -/
import Direct.StackPlaces
import Direct.IndexBits
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset Sumcheck
attribute [local irreducible] prime
variable [Setting] {S : Summand.V} {r : List CoinV} {y : Reduced.V} {n places bits : ℕ} {byCard : Bool} {ns : List ℕ}
local notation "c" => cardCount
def LeftOf (r : List CoinV) (S : Summand.V) (y : Reduced.V) : Prop :=
  IsLeft (Summand.placed.V S r.length) r y ∧ (Summand.placed.V S r.length).Within r.length
theorem eqAtV_cut {l} (r h) (lt : l < 2 ^ n) : eqAtV r (2 ^ n * h + l) = eqAtV (r.take n) l * eqAtV (r.drop n) h := eqBy_split (CoinV.val · 0) r h lt
theorem stacked_cons (n ns first) : stacked (n :: ns) first = ⟨n, first + (ns.map log2).sum⟩ :: stacked ns first := by simp [stacked, List.mapIdx_cons]
theorem stacked_size (ns first) : (stacked ns first).map (·.size) = ns := List.ext_getElem (by simp [stacked]) (by simp [stacked])
theorem prod_powers (l : List ℕ) : (l.map (2 ^ ·)).prod = 2 ^ l.sum := by induction l <;> simp [pow_add, *]
def eqOver (r : List CoinV) (ds : List Dim) (is : List ℕ) : F := (ds.zipWith (fun d => eqAtV (coinsAt r d.first d.size)) is).prod
/-- On axes that fill their rounds, eq goes by the number of the index. -/
theorem eq_stacked {l is : List ℕ} (first) (h : InBox is (l.map (2 ^ ·))) :
    eqOver r (stacked (l.map (2 ^ ·)) first) is = eqAtV ((r.drop first).take l.sum) (digits.V (is.zip (l.map (2 ^ ·)))) := by
  induction l generalizing is with
  | nil => simp [eqOver, stacked]
  | cons b l ih =>
    obtain _ | ⟨_, h⟩ := h
    rw [List.map_cons, digitsV_cons _ _ h, prod_powers, eqAtV_cut _ _ (prod_powers l ▸ digitsV_lt h), stacked_cons, List.take_take, List.sum_cons,
      min_eq_left (by omega), ← ih h]
    simp [eqOver, coinsAt, Function.comp_def, List.drop_take, mul_comm]
theorem map_whole {is : List ℕ} (h : is.length = n) : (List.range n).map (is[·]!) = is := List.ext_getElem (by simp [h]) fun i _ b => by simp [b]
theorem value_one (h : S.unknown = [(List.range S.dims.length, 1)]) (Y) : (S.value fun _ => Y) =
    overAll (S.dims.map (·.size)) fun is => (S.known.map fun q => q.2 (q.1.map (is[·]!))).prod * Y is :=
  overAll_length _ fun is e => by rw [h]; simp [-List.getElem!_eq_getElem?_getD, map_whole (e.trans (List.length_map _))]
theorem dense_left (h : S.Dense byCard ns) (left : LeftOf r S y) : let ds := [Dim.mk c (r.length - log2 c)].take byCard.toNat ++ stacked ns
    S.dims.map (·.size) = [c].take byCard.toNat ++ ns ∧ y.points = ds.map (fun d => coinsAt r d.first d.size) ∧
    (∀ a < ds.length, OnAxis r y a ds[a]!.first ds[a]!.size) ∧
    ∀ Y, (y.owed S fun _ => Y) = Reduced.coef.V y 0 * overAll ([c].take byCard.toNat ++ ns) fun is => Y is * eqOver r ds is := by
  intro ds; obtain ⟨a, b, u, first, d⟩ := h
  have e : (Summand.placed.V S r.length).dims = ds := by cases byCard <;> simp [Summand.placed.V, Summand.masked.V, a, u, ds] <;> simp [d]
  have size : S.dims.map (·.size) = [c].take byCard.toNat ++ ns := by rw [d]; cases byCard <;> simp [stacked_size]
  have size' : ds.map (·.size) = [c].take byCard.toNat ++ ns := by cases byCard <;> simp [ds, stacked_size]
  have axis := @axis_of _ _ _ _ (by unfold Summand.placed.V; split_ifs <;> exact b) left.1 left.2
  rw [e] at axis
  refine ⟨size, e ▸ left.1.points, @axis, fun Y => ?_⟩
  have : S.sizes (List.range S.dims.length) = ds.map (·.size) := (List.ext_getElem (by simp [Summand.V.sizes]) fun i _ m => by
    simp [Summand.V.sizes, show i < S.dims.length by simpa using m]).trans (size.trans size'.symm)
  rw [Reduced.V.owed, u, List.length_singleton, sum_range_one, List.getElem!_cons_zero, Summand.V.under, this, ← size']
  refine congrArg _ (Direct.overAll_congr fun is box => congrArg _ (congrArg _ ?_))
  have len : S.dims.length = ds.length := by simpa using congrArg List.length (size.trans size'.symm)
  refine List.ext_getElem (by simp [len]) fun i _ m => ?_
  simp only [List.length_zipWith, lt_min_iff] at m
  have := (axis m.1).eq is[i] (by simpa [m.1] using box.get m.2 (by simpa using m.1))
  simpa [m.1] using this
theorem sum_cube {l : List ℕ} (G : ℕ → F) : (overAll (l.map (2 ^ ·)) fun is => G (digits.V (is.zip (l.map (2 ^ ·)))) * eqOver r (stacked (l.map (2 ^ ·))) is) =
    ∑ p ∈ range (2 ^ l.sum), eqAtV (r.take l.sum) p * G p := by
  rw [← prod_powers, ← (overAll_digits _).choose_spec.2 fun p _ => eqAtV (r.take l.sum) p * G p]
  exact Direct.overAll_congr fun is h => by rw [eq_stacked 0 h, mul_comm]; rfl
theorem owed_cubic (h : S.Cubic true bits) (left : LeftOf r S y) : OnAxis r y 0 (r.length - log2 c) c ∧ ∀ M, (y.owed S fun _ => S.byNumber M) =
    Reduced.coef.V y 0 * ∑ card ∈ range c, Reduced.eq.V y 0 card * ∑ p ∈ range (2 ^ bits), eqAtV (r.take bits) p * M card p := by
  obtain ⟨l, rfl, h⟩ := h; obtain ⟨size, -, axis, owed⟩ := dense_left h left
  have a : OnAxis r y 0 (r.length - log2 c) c := axis 0 (by simp)
  refine ⟨a, fun M => (owed _).trans (congrArg _ (sum_congr rfl fun card m => ?_))⟩
  rw [a.eq _ (mem_range.1 m), ← sum_cube, ← overAll_mul]
  exact congrArg _ (funext fun is => by simp [Summand.V.byNumber, Summand.V.number, size, eqOver]; ring)
theorem owed_flat (h : S.Cubic false bits) (left : LeftOf r S y) (G : ℕ → F) : (y.owed S fun _ is => G (S.number 0 is)) =
    Reduced.coef.V y 0 * ∑ p ∈ range (2 ^ bits), eqAtV (r.take bits) p * G p := by
  obtain ⟨l, rfl, h⟩ := h; obtain ⟨size, -, -, owed⟩ := dense_left h left
  rw [owed, ← sum_cube]; simp [Summand.V.number, size]
theorem owed_rowed (h : S.Rowed n places) (pos : places ≠ 0) (left : LeftOf r S y) : OnAxis r y 0 (r.length - log2 c) c ∧ (∃ first, OnAxis r y 1 first n) ∧
    (y.points.drop 2).reverse.flatten = coinsAt r 0 places ∧ ∀ M, (y.owed S fun _ => S.byPlace M) = ∑ j ∈ range n, Reduced.coef.V y 0 * Reduced.eq.V y 1 j *
      ∑ card ∈ range c, ∑ p ∈ range places, Reduced.eq.V y 0 card * eqAtV (coinsAt r 0 places) p * M card j p := by
  obtain ⟨ns, h, point, cube⟩ : ∃ ns, S.Dense true (n :: ns) ∧ ((stacked ns).map fun d => coinsAt r d.first d.size).reverse.flatten = coinsAt r 0 places ∧
      ∀ G : ℕ → F, (overAll ns fun is => G (digits.V (is.zip ns)) * eqOver r (stacked ns) is) = ∑ p ∈ range places, eqAtV (coinsAt r 0 places) p * G p := by
    obtain h | ⟨high, low, rfl, h⟩ := h
    · exact ⟨_, h, by simp [stacked], fun G => by simp [stacked, eqOver, digits.V, mul_comm]⟩
    have e : log2 (high * 2 ^ low) = low + log2 high := by rw [mul_comm, log2_mul _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul pos))]
    refine ⟨_, h, by simp [stacked, coinsAt, e, List.take_add], fun G => ?_⟩
    rw [KL.sum_range_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j m => ?_
    rw [eqAtV_cut _ _ (mem_range.1 m)]
    simp [stacked, eqOver, digits.V, coinsAt, e, List.take_take, List.drop_take]; ring
  obtain ⟨size, points, axis, owed⟩ := dense_left h left
  simp only [stacked_cons] at points axis owed
  have a : OnAxis r y 0 (r.length - log2 c) c := axis 0 (by simp)
  have b : OnAxis r y 1 _ n := axis 1 (by simp)
  refine ⟨a, ⟨_, b⟩, points ▸ point, fun M => ?_⟩
  simp only [owed, mul_assoc, ← mul_sum, ← cube]; simp only [mul_sum (s := range c)]
  refine congrArg _ (sum_comm.trans (sum_congr rfl fun j u => sum_congr rfl fun card m => ?_))
  rw [a.eq _ (mem_range.1 m), b.eq _ (mem_range.1 u), ← overAll_mul, ← overAll_mul]
  exact congrArg _ (funext fun is => by simp [Summand.V.byPlace, Summand.V.number, size, eqOver]; ring)
/-- What summands over tensors' places and over rows are worth, given the places M on (card, row, place). -/
def onNumber (k : Tiles) (M : ℕ → ℕ → ℕ → F) (q : ℕ × Summand.V) : Values := q.2.byNumber fun card => k.read (M card) q.1
def onRow (M : ℕ → ℕ → ℕ → F) (q : ℕ × Summand.V) : Values := q.2.byPlace fun card row => M card (q.1 + row)
def OverTensor (k : Tiles) (q : ℕ × Summand.V) : Prop := ∃ y ∈ k.2.2.2, ∃ bits, (bits, q.1) ∈ y.tensors ∧ q.2.Cubic true bits
def OverRows (k : Tiles) (q : ℕ × Summand.V) : Prop := ∃ y ∈ k.2.2.2, ∃ n, q.1 + n ≤ c * k.2.2.1 ∧ q.2.Rowed n y.places
section
variable (h : S.unknown = [(List.range S.dims.length, 1)])
include h
theorem value_inBox {Y Z : Values} (e : ∀ l, InBox l (S.dims.map (·.size)) → Y l = Z l) : (S.value fun _ => Y) = S.value fun _ => Z := by
  rw [value_one h, value_one h]; exact Direct.overAll_congr fun l m => by rw [e l m]
theorem value_mul (a : F) (Y : Values) : a * (S.value fun _ => Y) = S.value fun _ l => a * Y l := by
  simp only [value_one h, ← overAll_mul, mul_left_comm a]
theorem value_sum (n) (Y : ℕ → Values) : ∑ i ∈ range n, (S.value fun _ => Y i) = S.value fun _ l => ∑ i ∈ range n, Y i l := by
  simp only [value_one h]; induction n <;> simp [sum_range_succ, mul_add, overAll_add, -List.getElem!_eq_getElem?_getD, *]
theorem value_more (ne : S.known ≠ []) (m Y : Values) : (Summand.V.value { S with known := S.known.modifyHead fun q => (q.1, fun is => m is * q.2 is) } fun _ => Y) =
    S.value fun _ l => m (S.front l) * Y l := by
  rw [value_one h, value_one (by exact h)]; obtain ⟨q, l, e⟩ := List.exists_cons_of_ne_nil ne
  simp only [Summand.V.front, e, List.modifyHead_cons, List.map_cons, List.prod_cons, List.head!_cons]; congr; funext; ring
end
theorem read_sum (k : Tiles) (w : ℕ → F) (R : ℕ → ℕ → ℕ → F) (m p) :
    k.read (fun row place => ∑ e ∈ range n, w e * R e row place) m p = ∑ e ∈ range n, w e * k.read (R e) m p := by
  simp only [Tiles.read, ← List.sum_map_mul_left, sum_listed, Area.entry]; congr; funext; congr; funext; split; · rfl
  simp only [mul_sum]; exact sum_comm.trans (by simp only [mul_left_comm])
variable {x : TileClaim.V} (fits : x.Fits) (left : LeftOf r x.columns y)
include fits
theorem fits_one : ∀ q ∈ x.places ++ x.rows, q.2.unknown = [(List.range q.2.dims.length, 1)] := List.forall_mem_append.2
  ⟨fun q m => let ⟨_, _, _, _, _, _, h⟩ := fits.places q m; h.2.2.1, fun q m => let ⟨_, _, _, _, h⟩ := fits.rows q m; h.elim (·.2.2.1) fun ⟨_, _, _, h⟩ => h.2.2.1⟩
include left
theorem owed_operand (u) : (y.owed x.columns fun _ => x.operand u) = ((x.later u).map fun q => q.1.value fun _ l => let k := q.1.front l
    Reduced.coef.V y 0 * (if x.byCard then Reduced.eq.V y 0 k.head! else 1) * (x.above.map fun a => eqAtV (coinsAt r a.2.1 a.2.2) k[a.1]!).prod *
      ∑ e ∈ range 512, eqAtV (coinsAt r 0 512) e * q.2 e l).sum := by
  obtain ⟨L, cubic, above⟩ := fits.above
  have key card k (z : ℕ → F) (h : ∀ a ∈ x.above, k[a.1]! < a.2.2) : ∑ a ∈ range (2 ^ (L.sum + 9)), eqAtV (r.take (L.sum + 9)) a * (x.meets card (a / 512) k * z (a % 512)) =
      (if x.byCard → k.head! = card then 1 else 0) * (x.above.map fun a => eqAtV (coinsAt r a.2.1 a.2.2) k[a.1]!).prod *
      ∑ e ∈ range 512, eqAtV (coinsAt r 0 512) e * z e := by
    have size : L.map (2 ^ ·) = x.above.map (·.2.2) := by simpa [Function.comp_def, stacked_size] using congrArg (·.map (·.2)) above.symm
    have box : InBox (x.above.map (k[·.1]!)) (L.map (2 ^ ·)) := by simpa [size] using h
    have lt := digitsV_lt box; have eq := eq_stacked (r := r) 9 box
    rw [show stacked (L.map (2 ^ ·)) 9 = x.above.map fun a => ⟨a.2.2, a.2.1⟩ by simpa [Function.comp_def] using congrArg (·.map fun q => Dim.mk q.2 q.1) above.symm,
      eqOver, List.zipWith_map, List.zipWith_self] at eq
    rw [prod_powers] at lt; rw [size, List.zip_map'] at lt eq
    rw [eq, pow_add, show 512 = 2 ^ 9 from rfl, KL.sum_range_mul, sum_eq_single_of_mem _ (mem_range.2 lt) fun i _ ne => sum_eq_zero fun e m => ?_, mul_sum]
    refine sum_congr rfl fun e m => ?_
    all_goals replace m := mem_range.1 m; rw [eqAtV_cut _ _ m, (cut_up m).1, (cut_up m).2]
    · simp [TileClaim.V.meets, coinsAt, List.take_take, List.drop_take, -Nat.reducePow]; split <;> ring
    · simp [TileClaim.V.meets, -List.getElem!_eq_getElem?_getD, ne.symm]
  have each q (m : q ∈ x.later u) : ∃ p ∈ x.places ++ x.rows, p.2 = q.1 := by
    simp only [TileClaim.V.later, List.mem_append, List.mem_map] at m ⊢; rcases m with ⟨p, m, rfl⟩ | ⟨p, m, rfl⟩; exacts [⟨p, .inl m, rfl⟩, ⟨p, .inr m, rfl⟩]
  let G card a := ((x.later u).map fun q => q.1.value fun _ l => x.meets card (a / 512) (q.1.front l) * q.2 (a % 512) l).sum
  cases e : x.byCard <;> rw [e] at cubic
  on_goal 1 => refine (show _ = _ by unfold TileClaim.V.operand; simp only [G, TileClaim.V.meets, e]; simp).trans ((owed_flat cubic left (G 0)).trans ?_)
  on_goal 2 => refine (show _ = _ by unfold TileClaim.V.operand Summand.V.byNumber; simp only [G, e, List.head!_eq_getElem!]; rfl).trans (((owed_cubic cubic left).2 G).trans ?_)
  all_goals
    simp only [G, ← List.sum_map_mul_left, sum_listed]
    refine congrArg _ (List.map_congr_left fun q m => ?_)
    obtain ⟨p, m, i⟩ := each q m; have one := i ▸ fits_one fits p m
    simp only [value_mul one, value_sum one]
    refine value_inBox one fun l box => ?_
    obtain ⟨a, b⟩ := (i ▸ (fits.front p m).2) l box
    simp only [key _ _ (q.2 · l) b]
    simp [e, a, mul_assoc]
omit fits left
theorem gives_next [Judge] {x : TileClaim.V} (fits : x.Fits) (left : LeftOf r x.columns y) : Sumcheck.Gives (TileClaim.next.V x y r) fun out =>
    (∀ q ∈ out.1, OverTensor x.place q) ∧ (∀ q ∈ out.2, OverRows x.place q) ∧ ∀ u M,
      (∀ card row place, M card row place = ∑ e ∈ range 512, eqAtV (coinsAt r 0 512) e * Tiles.cell x.place u card row place e) →
      (y.owed x.columns fun _ => x.operand u) = (out.1.map fun q => q.2.value fun _ => onNumber x.place M q).sum + (out.2.map fun q => q.2.value fun _ => onRow M q).sum := by
  unfold TileClaim.next.V
  refine (gives_mapM (r := fun a w => w.1 = a.1 ∧ ∀ i < a.2.2, w.2 [i] = eqAtV (coinsAt r a.2.1 a.2.2) i) fun a _ => gives_eqArray.bind fun w h =>
    gives_pure ⟨rfl, fun i m => (h.2 i m).trans eqArray_at⟩).bind fun eqs rel => gives_pure
    ⟨List.forall_mem_map.2 fits.places, List.forall_mem_map.2 fits.rows, fun u M e => ?_⟩
  have more (k : List ℕ) (h : ∀ a ∈ x.above, k[a.1]! < a.2.2) :
      (eqs.map fun w => w.2 [k[w.1]!]) = x.above.map fun a => eqAtV (coinsAt r a.2.1 a.2.2) k[a.1]! := by
    generalize x.above = l at rel h; induction rel with
    | nil => rfl
    | cons a _ ih => rw [List.map_cons, List.map_cons, ih fun a m => h a (.tail _ m), a.1, a.2 _ (h _ (.head _))]
  rw [owed_operand fits left, TileClaim.V.later, List.map_append, List.sum_append, show M = _ from funext₃ e]
  simp only [List.map_map, Function.comp_def]; generalize 512 = n
  refine congrArg₂ _ (congrArg _ (List.map_congr_left fun q m => ?_)) (congrArg _ (List.map_congr_left fun q m => ?_))
  all_goals
    have m : q ∈ x.places ++ x.rows := by simp [m]
    refine .trans (value_inBox (fits_one fits q m) fun l box => ?_) (value_more (fits_one fits q m) (fits.front q m).1 ..).symm
    rw [more _ ((fits.front q m).2 l box).2]
  exacts [congrArg _ (read_sum ..).symm, rfl]
end Readable.Direct
