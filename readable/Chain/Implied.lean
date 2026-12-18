-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What implicit sums and folds mean. -/
import Chain.Scores
import Floats.Carried
import Protocol.Chain.Carry
noncomputable section
open scoped Classical
namespace Readable.Chain
open Direct Finset Model Bfloat
local notation "𝔽" => Direct.F
section
variable {R : Type} [CommRing R] [Halved R] (y : List ℕ → R) (kind n : ℕ)
def wholeAt : R := ∑ l ∈ range 4, 2 ^ (120 * l) * y [4 * kind + l, n]
def impliedAt : R := wholeAt y kind n * oneHalf ^ unitOf kind
end
/-- The limbs of integers on (kind, entry). -/
def imp (s : ℕ → ℕ → ℤ) : Values := fun l => let x := s (l[0]! / 4) l[1]! / 2 ^ (120 * (l[0]! % 4))
  if l.length = 2 then (if l[0]! % 4 < 3 then x % 2 ^ 120 else x : ℤ) else 0
theorem whole_imp {s : ℕ → ℕ → ℤ} {k n} (h : |s k n| ≤ 2 ^ 480) : wholeAt (Dya.lift <| imp s ·) k n = s k n := by
  have a l (lt : l < 4) : (4 * k + l) / 4 = k ∧ (4 * k + l) % 4 = l := by omega
  have b {x : ℤ} (h : -2 ^ 121 ≤ x ∧ x ≤ 2 ^ 121) : Dya.lift (x : 𝔽) = x := by rw [Dya.lift, least_signed, signed_of (abs_le.2 (by omega))]
  simp only [wholeAt, imp, sum_range_succ, range_zero, sum_empty, List.getElem!_cons_zero, List.getElem!_cons_succ, a, Nat.reduceLT,
    List.length, if_true, if_false, lt_irrefl]
  rw [abs_le] at h; generalize s k n = x at *
  rw [b, b, b, b]; · norm_cast; omega
  all_goals omega
theorem map_wholeAt {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (y k n) : φ (wholeAt y k n) = wholeAt (φ <| y ·) k n := by
  simp [wholeAt, map_ofNat]
theorem bare_axesOf [Far] (k) : Bare (axesOf k) := by
  have {name n l} : Bare (splitAxis name n l) := fun v m => by obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 m; exact ⟨rfl, rfl⟩
  simp only [axesOf, Bare, List.forall_mem_append]
  refine ⟨⟨by simp [tokens, position, Model.card, cardAxis, slot, pos, axis, Outline.spanAxes], this⟩, ?_⟩
  split; exacts [List.forall_mem_append.2 ⟨this, by simp [side, axis]⟩, nofun]
twin_structure Fold
variable [Setting] [M : Far]
twinD limbsOf implicitSum
section
variable {kind region : ℕ}
theorem limbs_good (n : (axesOf kind).Nodup) (p : ∀ v ∈ axesOf kind, 0 < v.size) : ∀ t ∈ Dy.Chain.limbsOf.V region kind, t.Good :=
  have u v m := (bare_axesOf kind v m).2
  List.forall_mem_map.2 fun l _ => ⟨⟨dyad_iff.2 ⟨unitOf kind, 2 ^ (120 * l), by simp⟩, by simpa using u⟩, List.forall_mem_singleton.2
    ⟨⟨n, fun v m => ⟨p v m, u v m⟩, nofun, rfl, rfl, rfl, rfl, nofun, fun _ _ e => funext fun _ => by
      simp only [Dy.atom_val_eq, Dy.Kind.V.val, e _ (.head _)], trivial, nofun, fun _ => trivial⟩, nofun, nofun⟩⟩
theorem limbs_val (θ η) : Dy.sumVal θ (axesOf kind) (Dy.Chain.limbsOf.V region kind) η = impliedAt (θ region) kind (index (axesOf kind) η) := by
  have v {c a} : Dy.TermOf.val θ (axesOf kind) ⟨c, [(a, axesOf kind)]⟩ η = c * a.val θ ((axesOf kind).map η) := by
    rw [Dy.val_eq, List.removeAll, List.filter_eq_nil_iff.2 fun v m => by simpa using Dy.mem_varsV.1 m]; simp [sumOn, Dy.prodVal_eq]
  have c l : ((2 ^ (120 * l) / 2 ^ unitOf kind : ℚ) : Dya) = (2 ^ (120 * l) : ℤ) * oneHalf ^ unitOf kind := Halved.cast_of (by simp)
  delta Dy.Chain.limbsOf.V
  simp only [Dy.sumVal_eq, List.map_map, Function.comp_def, v, Dy.atom_val_eq, Dy.Kind.V.val, Dy.flat_map', impliedAt, wholeAt, sum_mul, c]
  simp only [mul_right_comm _ (oneHalf ^ _), Int.cast_pow, Int.cast_ofNat]; rfl
end
theorem makes_implicitSum {kind region} : Makes (Dy.Chain.implicitSum.V kind region) fun a => a.Good ∧ a.axes = axesOf kind ∧
    a.reads = [region] ∧ a.carried = false ∧ ∀ θ η, InRange η → a.val θ (a.axes.map η) = impliedAt (θ region) kind (index a.axes η) := by
  have val id tag θ is := (Dy.atom_val_eq (θ := θ) (is := is) (a := ⟨id, "implicit", axesOf kind, .pending, [region], Dy.Chain.limbsOf.V region kind,
    0, false, [], 0, [], [], (0, 0, 0), tag, 0, false, false, false, 92⟩)).trans (limbs_val ..)
  refine (Dy.makes_numbered fun id tag n m d s => ?_).mono ?_
  · exact Dy.Atom.V.good_iff.2 ⟨⟨d, fun v a => ⟨s v a, (bare_axesOf _ v a).2⟩, nofun, rfl, rfl, rfl, rfl,
    fun _ _ _ _ => Dy.atom_val_eq.trans Dy.sumVal_at, fun _ _ e => funext fun _ => by rw [val, val, e _ (.head _)], trivial,
    fun _ => m.trans (funext₂ fun _ _ => (val ..).trans (.symm (by exact val id tag ..))), (absurd · n)⟩, limbs_good d s⟩
  rintro _ ⟨g, _, _, rfl⟩
  exact ⟨g, rfl, rfl, rfl, fun _ _ _ => Dy.atom_val_eq.trans (Dy.sumVal_at.trans (limbs_val ..))⟩
/-- Tables as bits. -/
def onlyBits {R : Type} [One R] (θ : Tabs R) : Tabs 𝔽 := fun i l => if l.length = 5 ∧ θ i l = 1 then 1 else 0
/-- On (layer, head, row, key, piece). -/
def Pairs.lows (P : Pairs) : Values := fun l => P.low ⟨l[0]!, l[1]!, l[2]!, l[3]!⟩ l[4]!
/-- The entry of values on (tokens, heads). -/
def keysAt {R : Type} [CommRing R] (a : Place → R) (token head : ℕ) : R :=
  sumOn (tokens ++ heads) (fun η => if index tokens η = token ∧ index heads η = head then a η else 0) 0
namespace Fold.V
variable {R : Type} [CommRing R] [Halved R] (x : Fold.V)
def words : List Number := [x.low, x.low.later]
structure Fine : Prop where
  (short : ∀ a ∈ [x.a, x.onM, x.c0, x.c], a.Under (2 ^ 126)) (c : x.c.shape = [volume coordinates])
def number (words : Number → List ℕ → R) : R :=
  ∑ card ∈ range cardCount, (2 ^ 133 * numberOf (words x.low) card + 2 ^ (133 + 512) * numberOf (words x.low.later) card)
/-- With the totals and the weighed mix by head and row. -/
def weigh (total : (curve head row : ℕ) → R) (mix : (head row : ℕ) → R) : R :=
  ∑ head ∈ range (volume heads), ∑ band ∈ range bands, ∑ m ∈ range g, (x.a [bands * head + band]).valMinAbs * (x.onM [m]).valMinAbs *
    (∑ k ∈ range curves.length, (x.c0 [k]).valMinAbs * total k head (g * band + m) + mix head (g * band + m))
/-- By the limbs y. -/
def implied (y : List ℕ → R) : R := x.weigh (fun k head row => wholeAt y k (volume heads * row + head)) fun head row =>
  ∑ d ∈ range (volume coordinates), (x.c [d]).valMinAbs * wholeAt y 2 (volume coordinates * (volume heads * row + head) + d)
/-- By pairs and keys. -/
def summed (P : Pairs) (layer : ℕ) (keys : Place → R) : R := x.weigh (fun k head row => P.implicit k layer head row 1) fun head row =>
  ∑ key ∈ range (bands * g), P.weight ⟨layer, head, row, key⟩ 0 * keysAt keys key head
/-- **What a layer's stage leaves owed**, and **what the prime's stage gives**. -/
def Right (y : List ℕ → Dya) (words : Integers) : Prop := x.number (R := Dya) (words · ·) = x.implied y
def Summed (P : Pairs) (layer : ℕ) (keys : Place → Dya) (words : Integers) : Prop := x.number (R := Dya) (words · ·) = x.summed P layer keys
/-- seen has the values of a head's source, in units of 2 ^ -133. -/
theorem implied_eq {y : List ℕ → R} {P : Pairs} {layer} {keys : Place → R} (seen : (head key d : ℕ) → ℤ)
    (sums : ∀ head < volume heads, ∀ row < bands * g, let n := volume heads * row + head
      (∀ k < curves.length, wholeAt y k n = P.implicit k layer head row 1) ∧
      ∀ d < volume coordinates, wholeAt y 2 (volume coordinates * n + d) = P.implicit 0 layer head row (seen head · d))
    (folded : ∀ head < volume heads, ∀ key < bands * g,
      keysAt keys key head = ∑ d ∈ range (volume coordinates), ((x.c [d]).valMinAbs : R) * seen head key d) : x.implied y = x.summed P layer keys := by
  unfold implied summed weigh
  refine sum_congr rfl fun head a => sum_congr rfl fun band b => sum_congr rfl fun m d => ?_
  rw [mem_range] at a b d; obtain ⟨u, v⟩ := sums head a (g * band + m) (by nlinarith)
  refine congrArg _ (congrArg₂ _ (sum_congr rfl fun k e => congrArg _ (u k (mem_range.1 e))) ?_)
  refine (sum_congr rfl fun k e => congrArg _ (v k (mem_range.1 e))).trans (.symm ((sum_congr rfl fun k e => congrArg _ (folded head a k (mem_range.1 e))).trans ?_))
  simp only [Pairs.implicit, Int.cast_sum, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by push_cast; ring
end Fold.V
end Readable.Chain
