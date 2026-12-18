-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The chain's steps, as equations for both directions, and its draw. -/
import Direct.StageChainBits
import Direct.StageRingAt
import Direct.Sumcheck
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset KL Sumcheck
variable [Setting] {s : State} {tables : List Placed.V} {L : Layout} {x : Chain.V}
local notation "c" => Setting.parameters.cards

/-- What is known of a chain that was drawn for these tables. -/
structure _root_.Readable.Chain.V.Drawn (x : Chain.V) (L : Layout) : Prop where
  fits : (x.sifting c).Fits L
  third : x.B3.shape.prod / 3 ^ 7 = stride (10 * x.rows)
  fourth : x.B4.shape.prod / 3 ^ 7 = stride (x.chunks * c)
  bits : ∀ i, Bit (x.B1 [i]) ∧ Bit (x.B2 [i]) ∧ Bit (x.B3 [i]) ∧ Bit (x.B4 [i])
theorem Sifting.risk_le : Sifting.risk ≤ 1 / 2 ^ 120 := by decide +kernel
def chainOf (periods rows chunks : ℕ) (raw : Raw) : Chain.V :=
  let B (n i : ℕ) : LeafV := Ring.bitsOf n (raw i)
  ⟨B (3 ^ 7 * 2048 / 4) 0, B (16 * 10 * 8 * periods) 1, B (3 ^ 7 * stride (10 * rows)) 2, B (3 ^ 7 * stride (chunks * c)) 3, periods, rows, chunks⟩
variable (same : L.tables = tables.map (·.slab)) (cards : L.cards = c) (dvd : c ∣ 64)
section
include same cards dvd
theorem chainOf_drawn (raw) : (chainOf (ceilDiv (largest (tables.map (·.toTable.A))) 2048) (roundUp (largest (tables.map (Table.rows.V ·.toTable))) 64)
    (roundUp (tables.map (Table.chunks.V ·.toTable)).sum (64 / c)) raw).Drawn L := by
  have cut n : [3 ^ 7 * n - 1 + 1].prod / 3 ^ 7 = n := by rw [List.prod_singleton]; omega
  refine ⟨⟨⟨dvd, Dvd.intro_left _ rfl, Dvd.intro_left _ rfl⟩, cards.symm, ?_, ?_⟩, cut _, cut _,
    fun i => have b n x := Ring.pool_bit Setting.ground.gen n x i; ⟨b .., b .., b .., b ..⟩⟩ <;> rw [same]
  · rw [List.map_map]
    exact le_ceilDiv_mul (Nat.div_pos (Nat.le_of_dvd (by omega) dvd) (Nat.pos_of_dvd_of_pos dvd (by omega)))
  · refine List.forall_mem_map.2 fun t m => ?_
    have a := Ring.le_largest (List.mem_map_of_mem (f := (Table.rows.V ·.toTable)) m)
    have b := Ring.le_largest (List.mem_map_of_mem (f := (·.toTable.A)) m)
    simp only [Chain.V.sifting, chainOf, Placed.V.slab, Table.V.slab, roundUp, ceilDiv]; omega
/-- **The draw**, once X is fixed. -/
theorem wp_drawChain (X : Wide F) (R : ℤ) : wp (drawChain.V tables) s fun x s' =>
    (∃ u o, s' = s.at u o) ∧ x.Drawn L ∧ (x.sifting c).Lucky L X R := by
  simp only [drawChain.V, Ring.randomBits_eq, bind_assoc, pure_bind]
  exact wp_bind (wp_work fun u o => wp_joint _
    ((Sifting.lucky (X := X) Setting.ground.gen _ _ _ _ (chainOf_drawn same cards dvd 0).fits R).trans (up_mono Sifting.risk_le))
    (pays_strings fun a _ _ => draws_cons (draws_strings_all fun b => draws_cons (draws_strings_all fun d =>
      draws_cons (draws_strings_all fun e => draws_pure fun y h => ⟨⟨u, o, rfl⟩,
        chainOf_drawn same cards dvd (Raw.cons a (Raw.cons (b 0) (Raw.cons (d 0) (Raw.cons (e 0) y)))), h⟩)))))
theorem wp_drawChain_all [Judge] : wp (drawChain.V tables) s fun x s' => (∃ u o, s' = s.at u o) ∧ x.Drawn L := by
  simp only [drawChain.V, Ring.randomBits_eq, bind_assoc, pure_bind]
  exact wp_bind (wp_work fun u o => wp_bind (wp_strings_all fun a _ => wp_bind (wp_strings_all fun b _ => wp_bind (wp_strings_all fun d _ =>
    wp_bind (wp_strings_all fun e _ => wp_pure ⟨⟨u, o, rfl⟩, chainOf_drawn same cards dvd (Raw.cons a (Raw.cons b (Raw.cons d fun _ => e)))⟩)))))
end

/-- Both sum-checks have two masked operands on three axes. -/
def twoMasked (n₀ n₁ n₂ : ℕ) (byCard : Bool) : Summand.V := ⟨stacked [n₀, n₁, n₂], [], .replicate 2 ([0, 1, 2], 1), false, none, byCard⟩
def atThree (y : Reduced.V) (n₀ n₁ n₂ : ℕ) (f : ℕ → ℕ → ℕ → F) : F :=
  ∑ i ∈ range n₀, ∑ j ∈ range n₁, ∑ k ∈ range n₂, Reduced.eq.V y 0 i * Reduced.eq.V y 1 j * Reduced.eq.V y 2 k * f i j k
variable {n₀ n₁ n₂ : ℕ} {byCard : Bool} {f g : ℕ → ℕ → ℕ → F} {y y' : Reduced.V}
theorem twoMasked_value : (twoMasked n₀ n₁ n₂ byCard).value (twoValues f g) = ∑ i ∈ range n₀, ∑ j ∈ range n₁, ∑ k ∈ range n₂, f i j k * g i j k := by
  simp [Summand.V.value, twoMasked, twoValues, stacked, overAll, prod_range_succ]
theorem twoMasked_owed : y.owed (twoMasked n₀ n₁ n₂ byCard) (twoValues f g) =
    Reduced.coef.V y 0 * atThree y n₀ n₁ n₂ f + Reduced.coef.V y 1 * atThree y n₀ n₁ n₂ g := by
  simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, twoMasked, twoValues, stacked, overAll, sum_range_succ, atThree, mul_comm, mul_assoc]
/-- The weights on an axis are eq at its coins. -/
def AtPoint (y : Reduced.V) (a n : ℕ) : Prop := y.points[a]!.length ≤ log2 n ∧ ∀ i < n, Reduced.eq.V y a i = eqAtV y.points[a]! i
theorem Sumcheck.IsLeft.atPoint {z r a} (h : IsLeft z r y) (within : z.Within r.length) (plain : z.lanes = none) (lt : a < z.dims.length) :
    AtPoint y a z.dims[a]!.size := by
  have e : y.points[a]! = Dim.point.V z.dims[a]! r := by simp [h.points, lt]
  rw [AtPoint, e]
  refine ⟨List.length_take_le .., fun i m => ((h.weights a lt).2 i m).trans ?_⟩
  rw [Summand.V.weight, plain, if_neg nofun]
  exact (eqAtV_point (fun b n => within.1 b (List.mem_flatMap.2 ⟨_, by simp [lt], n⟩)) i).symm
theorem AtPoint.split {a m n} (h : AtPoint y a (2 ^ m * n)) : ∃ low high : ArrV, eqArray.V (y.points[a]!.splitAt m).1 (2 ^ m) = pure low ∧
    eqArray.V (y.points[a]!.splitAt m).2 n = pure high ∧ high.shape = [n] ∧ ∀ i < n, ∀ j < 2 ^ m, Reduced.eq.V y a (2 ^ m * i + j) = low [j] * high [i] := by
  rw [List.splitAt_eq]
  obtain ⟨low, a1, -, b1⟩ := eqArray_eq (y.points[a]!.take m) (n := 2 ^ m) fun e => by rw [show m = 0 by simpa using e]; rfl
  obtain ⟨high, a2, e, b2⟩ := eqArray_eq (y.points[a]!.drop m) (n := n) fun e => List.drop_of_length_le (by simpa [e] using h.1)
  exact ⟨low, high, a1, a2, e, fun i hi j hj => by
    rw [h.2 _ (mul_comm i _ ▸ mul_comm n _ ▸ Lot.pair_lt hi hj), eqAtV_split _ _ hj, b1 j hj, b2 i hi]⟩
/-- New secrets, each with a claim. They may get any meanings. -/
theorem wp_named [Judge] {α σ : Type} {o : σ} (fine : s.Fine) (l : List α) (shape : α → List ℕ) (W : α → Values → F) (lin : ∀ q, Lin (W q)) :
    wp (l.mapM fun q => (do let z ← StateT.lift (newSecret.V (shape q)); StateT.lift (V.claim z (W q) 1); pure z : StateT σ V SecretV)) (o, s) fun zs p =>
      p.1 = o ∧ s.count ≤ p.2.count ∧ List.Forall₂ (fun q z => z.shape = shape q ∧ z.entry = id ∧ Odd z.key ∧ 2 * s.count ≤ z.key ∧ p.2.Fixed z.key) l zs ∧
      Gains s p.2 (fun μ => (l.zipWith (fun q z => W q (μ z.key)) zs).sum) ∧ ∀ (val : α → Values) (μ : Meanings), ∃ μ' : Meanings,
        (∀ k ∉ zs.map (·.key), μ' k = μ k) ∧ List.Forall₂ (fun q z => μ' z.key = val q) l zs := by
  refine wp_mapM (M := StateT σ V) (s := (o, s)) (fun l (zs : List SecretV) (p : σ × State) => p.1 = o ∧ s.count ≤ p.2.count ∧ List.Forall₂ (fun q z => z.shape = shape q ∧ z.entry = id ∧ Odd z.key ∧
    2 * s.count ≤ z.key ∧ p.2.Fixed z.key) l zs ∧ Gains s p.2 (fun μ => (l.zipWith (fun q z => W q (μ z.key)) zs).sum) ∧ ∀ (val : α → Values) (μ : Meanings), ∃ μ' : Meanings,
    (∀ k ∉ zs.map (·.key), μ' k = μ k) ∧ List.Forall₂ (fun q z => μ' z.key = val q) l zs) ⟨rfl, le_rfl, .nil, by exact .refl fine, fun _ μ => ⟨μ, fun _ _ => rfl, .nil⟩⟩ ?_
  rintro done q - zs ⟨_, t⟩ - ⟨rfl, le, old, g, named⟩
  refine wp_bind (wp_lift (wp_mono (wp_newSecret g.fine) fun z t' ⟨g', a, b, d, e, _⟩ => wp_bind (wp_lift (wp_mono (wp_claim g'.fine (b ▸ lin q))
    fun _ t'' ⟨g'', m⟩ => wp_pure ⟨rfl, by have := m.1; dsimp only at *; omega, List.rel_append (old.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, g''.keeps _ (g'.keeps _ h.2.2.2.2)⟩)
      (.cons ⟨a, b, Nat.odd_iff.2 d, by dsimp only at *; omega, m⟩ .nil), ((g.trans g').trans g'').congr fun μ => ?_, fun val μ => ?_⟩))))
  · simp [List.zipWith_append old.length_eq, SecretV.at, b]
  · obtain ⟨μ', u, v⟩ := named val μ
    refine ⟨Function.update μ' z.key (val q), fun k h => ?_, List.rel_append ?_ (.cons (Function.update_self ..) .nil)⟩
    · simp only [List.map_append, List.mem_append, not_or, List.map_singleton, List.mem_singleton] at h
      rw [Function.update_of_ne h.2, u k h.1]
    · refine List.forall₂_iff_get.2 ⟨v.length_eq, fun i h h' => (Function.update_of_ne ?_ ..).trans (v.get h h')⟩
      have := (old.get h h').2.2.2.2.1; dsimp only at *; omega
/-- What the new row values mean. -/
def Layout.clipped (L : Layout) (X : Wide F) (t : Slab) (w : ℕ → ℕ → F) : Values :=
  fun l => if InBox l [c, t.J1, t.J2, t.rows] then L.values X t w (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) else 0
def onChainValues (y y' : Reduced.V) (q : Placed.V × ℕ) (z : Values) : F := ∑ card ∈ range c, ∑ j1 ∈ range q.1.toTable.J1, ∑ j2 ∈ range q.1.toTable.J2,
  ∑ row ∈ range (Table.rows.V q.1.toTable), Reduced.coef.V y' 0 * Reduced.coef.V y 0 * Reduced.eq.V y 0 card *
    Reduced.eq.V y 1 (q.2 + q.1.toTable.J2 * j1 + j2) * Reduced.eq.V y' 2 row * z [card, j1, j2, row]
theorem sums_by_card (dvd : c ∣ 64) (f : ℕ → F) : ∑ n ∈ range 192, f n = ∑ card ∈ range c, ∑ l ∈ range (16 * 12 / c), f (16 * 12 / c * card + l) := by
  rw [← sum_strides, Nat.div_mul_cancel (dvd.trans (by decide))]
variable (drawn : x.Drawn L)
include drawn
theorem upper_step (h : AtPoint y 1 x.chunks) (g4 : ℕ → F) : let m := log2 (64 / c); ∃ (low high : ArrV) (v : LeafV),
    eqArray.V (y.points[1]!.splitAt m).1 (64 / c) = pure low ∧ eqArray.V (y.points[1]!.splitAt m).2 (x.chunks / (64 / c)) = pure high ∧
    weighBits.V x.B4 high (fun j => low [binary.V (j.take m)] * Reduced.eq.V y 0 (binary.V (j.drop m))) (fun g k => Reduced.eq.V y 2 g * g4 (12 * g + k)) = pure v ∧
    v [] = atThree y c x.chunks 16 ((x.sifting c).upperBits g4) := by
  obtain ⟨w, le, e⟩ := (Nat.dvd_prime_pow (m := 6) Nat.prime_two).1 (show c ∣ 64 from drawn.fits.cards)
  obtain ⟨m, six⟩ : ∃ m, 6 = m + w := ⟨6 - w, by omega⟩
  have all : 64 = c * 2 ^ m := by rw [e, ← pow_add, add_comm, ← six]; rfl
  have near : 64 / c = 2 ^ m := Nat.div_eq_of_eq_mul_right (e ▸ Nat.two_pow_pos w) all
  have e' : x.chunks = 2 ^ m * (x.chunks / 2 ^ m) := (Nat.mul_div_cancel' (near ▸ drawn.fits.chunks :)).symm
  obtain ⟨low, high, a1, a2, shape, b⟩ := (e' ▸ h : AtPoint y 1 (2 ^ m * (x.chunks / 2 ^ m))).split
  obtain ⟨v, a3, d⟩ := weighBits_eq (onH := high) (onJ := fun j => low [binary.V (j.take m)] * Reduced.eq.V y 0 (binary.V (j.drop m)))
    (fun g k => Reduced.eq.V y 2 g * g4 (12 * g + k)) (fun j => low [j / c] * Reduced.eq.V y 0 (j % c))
    (fun l h => by rw [(six ▸ h : Bits (m + w) l).cut.1, (six ▸ h : Bits (m + w) l).cut.2, e]) drawn.fourth
  rw [near, log2_pow]
  refine ⟨low, high, v, a1, a2, a3, d.trans ?_⟩
  rw [atThree, congrArg range all, congrArg range e']
  simp only [shape, overAll, Sifting.upperBits, mul_sum, sum_strides _ c, sum_strides _ (2 ^ m)]
  rw [fourth_first]; refine sum_congr rfl fun card hc => ?_
  rw [fourth_first]; refine sum_congr rfl fun i hi => ?_
  rw [third_first]; refine sum_congr rfl fun j hj => sum_congr rfl fun g _ => sum_congr rfl fun k _ => ?_
  rw [mem_range] at hi hj hc
  simp only [b i hi j hj, Sifting.at4, Chain.V.sifting, near, digits.V, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, mul_zero, zero_add,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hj, Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.mul_add_div (Nat.zero_lt_of_lt hj),
    Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hj, add_zero]; ring
theorem lower_step (h : AtPoint y' 2 x.rows) (g3 : ℕ → F) : ∃ (low high : ArrV) (v : LeafV),
    eqArray.V (y'.points[2]!.splitAt 6).1 64 = pure low ∧ eqArray.V (y'.points[2]!.splitAt 6).2 (x.rows / 64) = pure high ∧
    weighBits.V x.B3 ⟨[10, x.rows / 64], onFirst fun k => onFirst fun h => onNone (Reduced.eq.V y' 1 k * high [h])⟩ (low [binary.V ·])
      (fun g k => Reduced.eq.V y' 0 g * Reduced.eq.V y 2 g * g3 k) = pure v ∧
    v [] = atThree y' 16 10 x.rows ((x.sifting c).lowerBits (Reduced.eq.V y 2) g3) := by
  have e : x.rows = 2 ^ 6 * (x.rows / 64) := (Nat.mul_div_cancel' drawn.fits.rows).symm
  obtain ⟨low, high, a1, a2, -, b⟩ := (e ▸ h : AtPoint y' 2 (2 ^ 6 * (x.rows / 64))).split
  obtain ⟨v, a3, d⟩ := weighBits_eq (onH := ⟨[10, x.rows / 64], onFirst fun k => onFirst fun h => onNone (Reduced.eq.V y' 1 k * high [h])⟩)
    (fun g k => Reduced.eq.V y' 0 g * Reduced.eq.V y 2 g * g3 k) (low [·]) (fun _ _ => rfl) drawn.third
  refine ⟨low, high, v, a1, a2, a3, d.trans (sum_congr rfl fun g _ => ?_)⟩
  simp only [overAll, onFirst, onNone, Sifting.lowerBits, mul_sum]
  rw [third_first]; refine sum_congr rfl fun k' _ => ?_
  rw [third_first, congrArg range e, sum_strides]; refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]; refine sum_congr rfl fun j hj => sum_congr rfl fun k _ => ?_
  rw [mem_range] at hi hj
  rw [b i hi j hj, Sifting.at3, show (2 ^ 6 * i + j) / 64 = i by omega, show (2 ^ 6 * i + j) % 64 = j by omega]
  simp only [Chain.V.sifting, digits.V, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, mul_zero, zero_add]; ring
include same in
theorem last_step (X : Wide F) {μ : Meanings} {zs : List SecretV} (h : List.Forall₂ (fun q z => μ z.key =
    L.clipped X q.1.slab ((x.sifting c).v (Reduced.eq.V y' 0 · * Reduced.eq.V y' 1 ·))) (tables.zip (starts (tables.map (Table.chunks.V ·.toTable)))) zs) :
    ((tables.zip (starts (tables.map (Table.chunks.V ·.toTable)))).zipWith (fun q z => onChainValues y y' q (μ z.key)) zs).sum = Reduced.coef.V y' 0 *
      atThree y' 16 10 x.rows ((x.sifting c).lower (L.stacked X L.tables 0) (Reduced.coef.V y 0) (Reduced.eq.V y 0) (Reduced.eq.V y 1)) := by
  refine Eq.trans ?_ (Sifting.last_eq drawn.fits ..).symm
  rw [show Layout.chunked L.tables 0 = (tables.zip (starts (tables.map (Table.chunks.V ·.toTable)))).map (Prod.map (·.slab) id) by
    rw [Layout.chunked, same, List.map_map, List.zip_map_left]; rfl, List.map_map]
  generalize tables.zip _ = l at h
  induction h with
  | nil => rfl
  | cons a _ ih =>
    rw [List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, a]
    refine congrArg (· + _) (sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ d => sum_congr rfl fun _ e => congrArg _ (if_pos ?_))
    rw [mem_range] at a b d e
    exact .cons a (.cons b (.cons d (.cons e .nil)))
end Readable.Direct
