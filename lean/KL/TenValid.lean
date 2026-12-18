-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenValid.lean: settings under which every text has a proof, and the sizes of F's numbers under them (after LlamaValid). -/
import KL.TenFillAttend
import KL.TenFillNorm
import KL.TenForced
import KL.TenSpread
import KL.LlamaValid
namespace KL.Ten
open Finset Function Spec
open Ints hiding Norm Input sixteenths Heads
open Llama (headSquares)

def Norm.closes (N : Norm) (b : ℕ) (length : ℤ) : Bool := N.suits b length ∧ N.carries length
/-- Bounds on cos² + sin² and its root, on a key's weight and on o. -/
structure Sizes where
  (turn root most peak : ℤ)
def Heads.suits (Q : Heads) (turn most : ℤ) : Bool := let A := Q.scale.foldl max 0; 0 ≤ A ∧ within Q.scale A ∧ A * ((2 * turn * most ^ 2).sqrt + 1) / 2 ^ Q.shift + 1 ≤ 2 ^ 15
def Heads.length (Q : Heads) (k : ℕ) (root : ℤ) : ℤ := |Q.reach.getD k 0| * root / 2 ^ Q.shift + 7
def Half.height (H : Half) (sum g : ℕ) : ℤ := (H.group g).peak H.stages (H.limit sum "gate" * (H.group g).gate : ℕ) * sum / 2 ^ H.shift + 1
def Half.reach (H : Half) (sum : ℕ) : ℤ := ∑ g ∈ range H.groups.size, 128 * (|H.count g| * H.height sum g * 2 ^ (H.bits - 1))
/-- The most that a group's neurons add up to (Steps.together). -/
def Half.load (H : Half) (sum g : ℕ) : ℤ := let G := H.group g; let R : ℤ := (H.limit sum "gate" * G.gate : ℕ); let steep := 2 * |G.half| + 1; let σ k := G.spread.getD k 0
  if H.spreads ∧ 0 ≤ σ 0 ∧ 0 ≤ σ 1 then min (128 * H.height sum g) ((steep * ((((16 + σ 0) * (16 + σ 1)).sqrt + 1) * R * sum) / (2 ^ G.cut * 16) + 128 * (G.peak H.stages R steep * sum)) / 2 ^ H.shift + 64) else 128 * H.height sum g
def Half.length [Dims] (H : Half) (sum : ℕ) : ℤ := ∑ g ∈ range H.groups.size, |H.count g| * H.load sum g * longest H.column H.bits
def Router.most [Dims] (R : Router) (N : Norm) : ℤ := N.wide * (Dims.root * 2 ^ (R.weightBits - 1))
def Router.suits [Dims] (R : Router) (G : ℤ) : Bool := 2 * Dims.experts * G + (Dims.experts - 1) < 2 ^ R.gap ∧ (G + R.sigmoid.offset) / 2 ^ R.sigmoid.low ≤ 2 ^ R.far ∧ -2 ^ R.under ≤ (-G + R.sigmoid.offset) / 2 ^ R.sigmoid.low
section
variable (S : Settings) (L : Block) (N : Norm) (Z : Sizes)
def Settings.most : ℤ := max (S.sum : ℤ) (2 ^ 22)
/-- The lengths of V1 and V2. N is the norm before. -/
def Block.first [Dims] : ℤ := 2 ^ (24 - N.lower) * N.wide + |L.weight| * (Dims.queries * Dims.heads * 128 * (Z.peak * longest L.column L.bits))
def Block.second : ℤ := |L.keep| * L.first N Z + L.plain.length (S.bound L.plain) + L.router.elim 0 fun R => R.half.length (S.bound R.half)
def Block.fits [Reach] : Bool := (0 ≤ Z.root ∧ 0 ≤ Z.turn ∧ Z.turn ≤ Z.root ^ 2 ∧ L.q.suits Z.turn S.most ∧ L.k.suits Z.turn S.most ∧ L.v.suits (S.most * 2 ^ L.v.finer) ∧ L.soft.full Z.most) ∧
  (∀ g < Dims.queries, ∀ h < Dims.heads, |L.boost| * (L.q.length (Dims.heads * g + h) Z.root * L.k.length h Z.root) ≤ L.soft.bound ∧ L.soft.suits (L.scale.getD (Dims.heads * g + h) 0) Z.most (2 ^ (L.v.bits - 1)) ∧
    L.soft.reach (L.scale.getD (Dims.heads * g + h) 0) Z.most (2 ^ (L.v.bits - 1)) ≤ Z.peak) ∧
  L.inner.suits (L.code.bits + 3) (L.first N Z) ∧ (∀ R ∈ L.router, R.suits (R.most L.inner)) ∧ (∀ q ∈ L.halves, ∀ g < q.1.groups.size, q.1.height (S.bound q.1) g ≤ 2 ^ 23) ∧
  L.outer.closes (S.code.bits + 3) (L.second S N Z)
def Block.sizes [Reach] (turn : ℤ) : Sizes := let turn := if L.rotary then turn else 1; let most := L.soft.heaviest
  ⟨turn, (turn - 1).sqrt + 1, most, L.soft.reach (L.scale.foldl max 0) most (2 ^ (L.v.bits - 1))⟩
def Settings.turn (k : ℕ) : ℤ := S.cos.getD k 0 ^ 2 + S.sin.getD k 0 ^ 2
@[noinline] def Settings.fitsBy [Reach] (turn : ℤ) : Bool :=
  (List.range (2048 * Reach.spans)).all (S.turn · ≤ turn) && S.start.closes (S.code.bits + 3) (Dims.root * 2 ^ (S.embedding - 1)) &&
    (List.range S.layers.size).all fun i => (S.block (i + 1)).fits S (S.outer i) ((S.block (i + 1)).sizes turn)
/-- **Every table has planes enough for any text.** -/
def Settings.fits [Reach] : Bool := S.fitsBy ((List.range (2048 * Reach.spans)).foldl (fun m k => max m (S.turn k)) 0)
/-- What a layer needs of a row of the stream. -/
def Good (X : Row) : Prop := Input S.code N.reach (X.code · / 8) ∧ ∑ c ∈ range Dims.width, halfSteps (S.code.bits + 3) N.less (X.code c) ^ 2 ≤ N.wide ^ 2 ∧ |X.carry| ≤ 2 ^ (24 - N.lower)
/-- All that is known of a layer. -/
structure Sound [Reach] (w : Layer) : Prop where
  all : S.ok
  ok : L.ok S
  before : N.ok (S.code.bits + 3)
  less : L.before = N.less
  narrow : Narrow S L w
  fits : L.fits S N Z
  facts : Facts S L w
  turned : ∀ t < 32 * Reach.spans, ∀ c < 64, ∀ y, ∑ p ∈ range 2, rotated S L t y p c ^ 2 ≤ Z.turn * ∑ p ∈ range 2, y p ^ 2
  short : ∀ g < Dims.queries, ∀ h < Dims.heads, ∀ p < 2, ∀ c < 64, ∀ q ∈ [("q", [g, h, p, c]), ("k", [h, p, c]), ("v", [h, p, c])], (q.1 = "v" → L.v.finer = 0) → Capped S.code.gauge S.code.columns (S.code.cap N S.sum) fun k => w q.1 (q.2 ++ k)
  finer : L.v.finer ≠ 0 → ∀ h < Dims.heads, ∀ p < 2, ∀ c < 64, ∑ d ∈ range Dims.width, w "v" [h, p, c, d] ^ 2 ≤ N.cap (S.sum * 2 ^ L.v.finer) 0
  reach : ∀ g < Dims.queries, ∀ h < Dims.heads, headSquares (fun c => L.k.scale.getD (64 * h + c) 0) (fun p c => w "first_k" [h, p, c]) ≤ L.k.reach.getD h 0 ^ 2 ∧ ∀ n, Input S.code N.reach n →
    headSquares (fun c => L.q.scale.getD (64 * (Dims.heads * g + h) + c) 0) (fun p c => line S.code n fun k => w "q" ([g, h, p, c] ++ k)) ≤ L.q.reach.getD (Dims.heads * g + h) 0 ^ 2 ∧
    headSquares (fun c => L.k.scale.getD (64 * h + c) 0) (fun p c => line S.code n fun k => w "k" ([h, p, c] ++ k)) ≤ L.k.reach.getD h 0 ^ 2
/-- What the neurons need of it. -/
structure Rear (w : Layer) : Prop where
  ok : L.ok S
  routers : ∀ R ∈ L.router, R.suits (R.most L.inner)
  heights : ∀ q ∈ L.halves, ∀ g < q.1.groups.size, q.1.height (S.bound q.1) g ≤ 2 ^ 23
  facts : Facts S L w
def cross (w : Layer) (X : ℕ → Row) (t : ℕ) (X' : ℕ → Row) (r g h : ℕ) : ℤ := L.boost * ∑ p ∈ range 2, ∑ c ∈ range 64, query S L w X t g h p c * key S L w X' r h p c
end
variable {S : Settings} {L : Block} {N : Norm} {Z : Sizes} {w : Layer} {t r g h p c b : ℕ} {X : ℕ → Row} {V n : ℕ → ℤ} {R : Router}
theorem turned_of [Reach] {T} (h : (List.range (2048 * Reach.spans)).all (S.turn · ≤ T)) (ht : t < 32 * Reach.spans) (hc : c < 64) (y) : ∑ p ∈ range 2, rotated S L t y p c ^ 2 ≤ (L.sizes T).turn * ∑ p ∈ range 2, y p ^ 2 := by
  simp only [rotated, Block.sizes]; split_ifs
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (of_decide_eq_true (List.all_eq_true.1 h (64 * t + c) (List.mem_range.2 (by omega)))) (sum_nonneg fun _ _ => sq_nonneg _))
    simp only [Settings.turn, sum_range_succ, sum_range_zero, if_true, one_ne_zero, if_false]; linarith
  · rw [one_mul]
theorem Norm.wide_nonneg [Dims] (ok : N.ok b) : 0 ≤ N.target ∧ 0 ≤ N.wide := ⟨(of_decide_eq_true ok).2.2.2.1, (N.x_short ok).1⟩
theorem Norm.closes_of {A} (ok : N.ok (S.code.bits + 3)) (h : N.closes (S.code.bits + 3) A) (hV : ∑ c ∈ range Dims.width, V c ^ 2 ≤ A ^ 2) :
    N.Fits (S.code.bits + 3) V ∧ round (N.gain * N.length V) 32 < 2 ^ N.spill ∧ Good S N (N.row (S.code.bits + 3) V) :=
  have h := of_decide_eq_true h; have c := carries_of ok h.2 hV; have l := lengths (V := V) ok (of_decide_eq_true h.1).2.2.2
  ⟨fits_of ok h.1 hV, c.1, l.1, l.2, c.2⟩
theorem Half.together {H : Half} {G U : ℕ → ℤ} {A C : ℕ} {σ τ : ℤ} (o : H.toSteps.ok) (hG : 16 * ∑ j ∈ range 128, G j ^ 2 ≤ (16 + σ) * C ^ 2) (hU : 16 * ∑ j ∈ range 128, U j ^ 2 ≤ (16 + τ) * A ^ 2) (h0 : 0 ≤ σ ∧ 0 ≤ τ)
    (h : ∀ j ∈ range 128, |U j| ≤ A ∧ |(H.group g).gate * G j| ≤ (C * (H.group g).gate : ℕ)) : let R : ℤ := (C * (H.group g).gate : ℕ); let steep := 2 * |(H.group g).half| + 1
    ∑ j ∈ range 128, |H.neuron g (G j) (U j)| ≤ (steep * ((((16 + σ) * (16 + τ)).sqrt + 1) * R * A) / (2 ^ (H.group g).cut * 16) + 128 * ((H.group g).peak H.stages R steep * A)) / 2 ^ H.shift + 64 := by
  intro R steep
  have s0 : 0 ≤ steep := by positivity
  have p := two_pow_pos (H.group g).cut; have r (x) := round_near (x := x) (of_decide_eq_true o).2.2.2.1; have s := Ints.Norm.sqrt_is (mul_nonneg (show 0 ≤ 16 + σ by omega) (show 0 ≤ 16 + τ by omega))
  have p0 := (abs_nonneg _).trans ((H.group g).le_steep o (x := 0) (R := R) (Nat.cast_nonneg _) s0)
  have cs : 16 * ∑ j ∈ range 128, |G j| * |U j| ≤ (((16 + σ) * (16 + τ)).sqrt + 1) * (C * A) := (abs_le.1 (abs_le_of_sq_le_sq (by
    have := sum_mul_sq_le_sq_mul_sq (range 128) (|G ·|) (|U ·|); simp only [sq_abs] at this
    have := mul_le_mul hG hU (by positivity) (mul_nonneg (by omega) (sq_nonneg _)); have := mul_le_mul_of_nonneg_right s.2.2.le (sq_nonneg ((C : ℤ) * A)); linarith) (mul_nonneg (by omega) (by positivity)))).2
  refine sub_le_iff_le_add.1 (Int.le_ediv_of_mul_le (two_pow_pos _) ?_)
  have a := sum_le_sum fun j m => (r _).1.trans (add_le_add_left ((abs_mul_le ((H.group g).le_steep o (h j m).2 s0) le_rfl).trans
    ((add_mul ..).trans_le (add_le_add_left (mul_le_mul_of_nonneg_left (h j m).1 (by simpa using! p0)) _))) _)
  have b := Int.le_ediv_of_mul_le (a := ∑ j ∈ range 128, steep * (|(H.group g).gate * G j| / 2 ^ (H.group g).cut) * |U j|) (b := steep * ((((16 + σ) * (16 + τ)).sqrt + 1) * R * A)) (mul_pos p (show 0 < 16 by omega)) (by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left cs (mul_nonneg s0 (Nat.cast_nonneg (H.group g).gate))).trans_eq (by simp only [R]; push_cast; ring))
    simp only [sum_mul, mul_sum]
    exact sum_le_sum fun j _ => by have := mul_le_mul_of_nonneg_left (Int.ediv_mul_le |(H.group g).gate * G j| p.ne') (mul_nonneg s0 (abs_nonneg (U j))); nth_rw 2 [abs_mul] at this; rw [Nat.abs_cast] at this; linarith)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum _ _ (2 ^ H.shift : ℤ), Nat.cast_ofNat] at a
  simp only [Half.neuron]; linarith [(r 0).2]
attribute [local irreducible] line Ints.round rotated headSquares Capped Settings.most
section
variable [Reach] (K : Sound S L N Z w)
include K
theorem Sound.sums (G : Good S N (X t)) (hg : g < Dims.queries) (hh : h < Dims.heads) (hp : p < 2) (hc : c < 64) : |sums S w X "q" t [g, h, p, c]| ≤ S.most ∧ |opened S w X "k" t [h, p, c]| ≤ S.most ∧ |valueSum S L w X t [h, p, c]| ≤ S.most * 2 ^ L.v.finer := by
  have s : S.sum ≤ S.most ∧ 2 ^ 22 ≤ S.most := by unfold Settings.most; omega
  have n := N.wide_nonneg K.before; have x := N.x_short K.before; have p2 := two_pow_pos L.v.finer
  have a (q) (m f) := (G.1.sum n.1 (K.short g hg h hh p hp c hc q m f) (by omega)).trans s.1
  have b (key) (m : key ∈ ["k", "v"]) : _ ≤ S.most := (K.facts.kv key m h hh p hp c hc).1.trans s.2
  refine ⟨a _ (.head _) (by simp), by unfold opened; split_ifs; exacts [b _ (by simp), a _ (.tail _ (.head _)) (by simp)], ?_⟩
  unfold valueSum opened; rw [K.less]; split_ifs with f
  iterate 2 rw [f, pow_zero, mul_one]; first | exact b _ (by simp) | exact a _ (.tail _ (.tail _ (.head _))) fun _ => f
  exacts [(abs_mul_le (abs_of_pos p2).le (b "v" (by simp))).trans_eq (mul_comm ..), (dot_le (w := fun k => w "v" ([h, p, c] ++ k)) (G.2.1.trans (pow_le_pow_left₀ n.2 (by have := Dims.roots; unfold Norm.plain; omega) 2)) n.1 (K.finer f h hh p hp c hc)
    (by positivity)).trans (mul_le_mul_of_nonneg_right s.1 p2.le)]
theorem Sound.heads (G : Good S N (X t)) (ht : t < 32 * Reach.spans) (hg : g < Dims.queries) (hh : h < Dims.heads) : (∀ p < 2, ∀ c < 64, |query S L w X t g h p c| ≤ 2 ^ 15 ∧ |key S L w X t h p c| ≤ 2 ^ 15) ∧
    ∑ q ∈ range 2 ×ˢ range 64, query S L w X t g h q.1 q.2 ^ 2 ≤ L.q.length (Dims.heads * g + h) Z.root ^ 2 ∧ ∑ q ∈ range 2 ×ˢ range 64, key S L w X t h q.1 q.2 ^ 2 ≤ L.k.length h Z.root ^ 2 := by
  obtain ⟨r0, t0, tr, sq, sk, -⟩ := (of_decide_eq_true K.fits).1
  have o := (of_decide_eq_true K.ok).1
  have one {Q : Heads} {k p c y} (hp : p < 2) (hc : c < 64) (hx : Q.suits Z.turn S.most) (hy : ∀ p < 2, |y p| ≤ S.most) : |round (Q.scale.getD k 0 * rotated S L t y p c) Q.shift| ≤ 2 ^ 15 := by
    have s := Ints.Norm.sqrt_is (q := 2 * Z.turn * S.most ^ 2) (by positivity); have hx := of_decide_eq_true hx
    have a := (single_le_sum (f := fun p => rotated S L t y p c ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hp)).trans ((K.turned t ht c hc y).trans
      (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (S.most ^ 2) fun p m => sq_le_sq' (abs_le.1 (hy p (mem_range.1 m))).1 (abs_le.1 (hy p (mem_range.1 m))).2) t0))
    exact (round_le (abs_mul_le (within_le hx.2.1 k hx.1) (abs_le_of_sq_le_sq (by simp only [card_range, nsmul_eq_mul, Nat.cast_ofNat] at a; linarith) (by omega)))).trans hx.2.2
  have all {Q : Heads} (o : Q.ok) {k} {x : ℕ → ℤ} {y : ℕ → ℕ → ℤ} (hy : headSquares x y ≤ Q.reach.getD k 0 ^ 2) : ∑ q ∈ range 2 ×ˢ range 64, round (x q.2 * rotated S L t (y · q.2) q.1 q.2) Q.shift ^ 2 ≤ Q.length k Z.root ^ 2 := by
    have s : 0 < Q.shift := by have := of_decide_eq_true o; omega
    refine rounded_short (u := fun q => x q.2 * rotated S L t (y · q.2) q.1 q.2) (h := 12) (two_pow_pos Q.shift) (two_pow_pos (Q.shift - 1)).le (mul_nonneg (abs_nonneg (Q.reach.getD k 0)) r0) (by norm_num) (by simp) ?_
      (fun q _ => (round_near s).1) (by have := Int.lt_ediv_add_one_mul_self (|Q.reach.getD k 0| * Z.root) (two_pow_pos Q.shift); have := (round_near (x := 0) s).2; unfold Heads.length; linarith)
    rw [sum_product_right, mul_pow, sq_abs]
    refine le_trans ?_ (mul_le_mul hy tr t0 (sq_nonneg _))
    rw [headSquares, sum_comm (s := range 2), sum_mul]
    exact sum_le_sum fun c m => by simp only [mul_pow, ← mul_sum]; linarith [mul_le_mul_of_nonneg_left (K.turned t ht c (mem_range.1 m) (y · c)) (sq_nonneg (x c))]
  have R := K.reach g hg h hh
  simp only [query, key]
  exact ⟨fun p hp c hc => ⟨one hp hc sq fun p hp => (K.sums G hg hh hp hc).1, one hp hc sk fun p hp => (K.sums G hg hh hp hc).2.1⟩,
    all o.1 (x := fun c => L.q.scale.getD (64 * (Dims.heads * g + h) + c) 0) (y := fun p c => Ten.sums S w X "q" t [g, h, p, c]) (R.2 _ G.1).1, all o.2.1 (x := fun c => L.k.scale.getD (64 * h + c) 0) (y := fun p c => opened S w X "k" t [h, p, c]) (by unfold opened; split_ifs; exacts [R.1, (R.2 _ G.1).2])⟩
/-- A query may meet a key of another text. -/
theorem Sound.score {X'} (G : Good S N (X t)) (G' : Good S N (X' r)) (ht : t < 32 * Reach.spans) (hr : r < 32 * Reach.spans) (hg : g < Dims.queries) (hh : h < Dims.heads) : |cross S L w X t X' r g h| ≤ L.soft.bound := by
  have f := of_decide_eq_true K.fits; have := f.1.1
  refine (abs_mul_le le_rfl (abs_le_of_sq_le_sq ?_ (by unfold Heads.length; positivity))).trans (f.2.1 g hg h hh).1
  rw [← sum_product', mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul (K.heads G ht hg hh).2.1 (K.heads G' hr hg hh).2.2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
theorem Sound.attended (ht : t < 32 * Reach.spans) (hg : g < Dims.queries) (hh : h < Dims.heads) : let o := L.soft.attend (L.scale.getD (Dims.heads * g + h) 0) (Ten.score S L w X t g h) (value S L w X · h p c) t; |o| ≤ Z.peak ∧ |o| ≤ 2 ^ 15 :=
  have f := of_decide_eq_true K.fits; have o := (of_decide_eq_true K.ok).1; have s := of_decide_eq_true (f.2.1 g hg h hh).2.1
  have a := (Soft.attend_le o.2.2.2.2.1 f.1.2.2.2.2.2.2 ht s.1 fun _ _ => (Value.abs_of o.2.2.2.1 _).1).2
  ⟨a.trans (f.2.1 g hg h hh).2.2, a.trans s.2.2.2.le⟩
theorem Sound.middle (G : Good S N (X t)) (ht : t < 32 * Reach.spans) : 0 ≤ L.first N Z ∧ ∑ c ∈ range Dims.width, middle S L w X t c ^ 2 ≤ L.first N Z ^ 2 :=
  Within.add (.times G.2.2 ⟨(N.wide_nonneg K.before).2, K.less ▸ G.2.1⟩) (.times le_rfl (.mono
    (.sum fun g hg => .sum fun h hh => .sum fun p hp => .sum fun k hk => .times (K.attended ht hg hh).1 (K.narrow.1 g hg h hh p hp k hk)) (le_of_eq (by simp; ring))))
theorem Sound.rear : Rear S L w := have f := of_decide_eq_true K.fits; ⟨K.ok, f.2.2.2.1, f.2.2.2.2.1, K.facts⟩
end
section
variable (K : Rear S L w)
include K
theorem Rear.inner : L.inner.ok (L.code.bits + 3) := (of_decide_eq_true K.ok).2.1.1
theorem Rear.input (V) : let code := L.inner.code (L.code.bits + 3) V; let x c := halfSteps (L.code.bits + 3) L.inner.less (code c)
    ∀ R ∈ L.router, ∀ E < Dims.experts, |logit w x E| ≤ R.most L.inner :=
  have a := Norm.lengths (V := V) K.inner (by have := of_decide_eq_true K.inner; omega)
  fun R hr E hE => cauchy (mul_nonneg (Norm.wide_nonneg K.inner).2 (mul_nonneg (by have := Dims.roots; omega) (two_pow_pos _).le))
    ((mul_le_mul a.2 (entries_short (h := Dims.root) (K.facts.router R hr E hE) Dims.roots.1) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq (mul_pow ..).symm)
variable {H : Half} {name : String} {us : List Var} {under : List ℕ} (P : (H, name, us) ∈ L.halves) (hu : List.Forall₂ (· ≤ ·) under (tops us)) {f : (List ℕ → ℤ) → ℤ} (hn : ∀ key y, L.Short S H key y → |f y| ≤ H.limit (S.bound H) key)
include P hu hn
theorem Rear.neuron (hg : g < H.groups.size) {j G U} (hj : j < 128) (hG : G = f fun k => w (name ++ "gate") (under ++ g :: j :: k)) (hU : U = f fun k => w (name ++ "up") (under ++ g :: j :: k)) :
    |G| ≤ H.limit (S.bound H) "gate" ∧ |U| ≤ S.bound H ∧ |(H.group g).gate * G| ≤ (H.limit (S.bound H) "gate" * (H.group g).gate : ℕ) ∧ |H.neuron g G U| ≤ H.height (S.bound H) g ∧ |H.neuron g G U| ≤ 2 ^ 23 := by
  have a (key) (m) := hn _ _ ((K.facts.halves _ P _ hu).short key m g hg j hj)
  have g1 := hG ▸ a "gate" (by simp); have u1 := (hU ▸ a "up" (by simp)).trans (H.limit_up _)
  have x : |(H.group g).gate * G| ≤ (H.limit (S.bound H) "gate" * (H.group g).gate : ℕ) := (abs_mul_le (Nat.abs_cast _).le g1).trans_eq (by push_cast; ring)
  have y : |H.neuron g G U| ≤ H.height (S.bound H) g := round_le (abs_mul_le (Group.le_peak _ (of_decide_eq_true ((of_decide_eq_true K.ok).2.2.1 _ P)).1 x) u1)
  exact ⟨g1, u1, x, y, y.trans (K.heights _ P g hg)⟩
theorem Rear.length (Q : Narrow S L w) (hi : ¬H.narrow → ∃ n, f = line L.code n ∧ Input L.code L.inner.reach n) : Within (H.length (S.bound H)) (H.adds f w name under) := by
  refine .sum fun g hg => .mono (.sum fun j hj => .times (abs_mul ..).le ((Q.2 _ P _ hu g hg).1 j hj)) ?_
  rw [← sum_mul, ← mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) ((Q.2 _ P _ hu g hg).1 0 (by omega)).1
  have a (j) (hj : j ∈ range 128) := K.neuron P hu hn hg (mem_range.1 hj) rfl rfl
  have b := (sum_le_sum fun j hj => (a j hj).2.2.2.1).trans_eq (show _ = 128 * H.height (S.bound H) g by simp)
  simp only [Half.load]; split_ifs with u; swap; · exact b
  have o : H.toSteps.ok := (of_decide_eq_true ((of_decide_eq_true K.ok).2.2.1 _ P)).1; have nr := (of_decide_eq_true u.1).1
  obtain ⟨n, rfl, inp⟩ := hi nr
  have q (x : String × ℕ) (m) (m' : x.1 ∈ ["gate", "up"]) (s) := inp.group (fun j hj => by have := (K.facts.halves _ P _ hu).short x.1 m' g hg j hj; rwa [Block.Short, if_neg nr] at this) ((Q.2 _ P _ hu g hg).2 u.1 x m) ⟨s, Coding.cap_nonneg ..⟩ (L.code.cap_le (Norm.wide_nonneg K.inner).1 _).2
  have q0 := q _ (.head _) (.head _) u.2.1; have q1 := q _ (.tail _ (.head _)) (.tail _ (.head _)) u.2.2
  exact le_min b (H.together o q0 q1 u.2 fun j hj => ⟨(a j hj).2.1, (a j hj).2.2.1⟩)
end
theorem Sound.ending [Reach] (K : Sound S L N Z w) (hV : 0 ≤ L.first N Z ∧ ∑ c ∈ range Dims.width, V c ^ 2 ≤ L.first N Z ^ 2) : ∑ c ∈ range Dims.width, ending L w V c ^ 2 ≤ L.second S N Z ^ 2 := by
  have inp := (Norm.lengths (V := V) K.rear.inner (by have := of_decide_eq_true K.rear.inner; omega)).1
  simp only [Ten.ending]
  refine (Within.add (.add (.times le_rfl hV) (K.rear.length (.head _) .nil (L.sums K.ok w V).1 K.narrow fun _ => ⟨_, rfl, inp⟩)) ?_).2
  rcases hr : L.router with _ | R; · simp [Within]
  refine K.rear.length (mem_halves hr) (.cons (first_is _ (Dims.experts - 1)).1 .nil) ((L.sums K.ok w V).2 R hr).2 K.narrow fun n => ⟨_, if_neg n, ?_⟩
  unfold Router.input Router.code Router.cut; simp only [if_neg n, ((of_decide_eq_true (of_decide_eq_true K.ok).2.1.2.2.1).1.2.2 R hr).2.1]
  exact Input.share (R.sizes K.ok hr).1.2.2.2.1 inp ((R.keeps ((of_decide_eq_true K.ok).2.1.2.2.2 R hr)).2 _)
end KL.Ten
