-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tests over the prime at the binary end. -/
import Direct.FingerprintTest
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] {s : State}
local notation "c" => Setting.parameters.cards

def _root_.Readable.Spelled.V.count (x : Spelled.V) : ℕ := x.bits.shape[1]!
def _root_.Readable.Spelled.V.weight (x : Spelled.V) (card i : ℕ) : E := (x.weights.map (· card i)).sum
section
variable (spelled : List Spelled.V) (odd : List (SecretV × LeafV)) (μ : Meanings)
/-- All elements with their weights. -/
def elements : List (E × (ℕ → F)) :=
  (spelled.flatMap fun x => (List.range (c * x.count)).map fun j => (x.weight (j / x.count) (j % x.count), (x.bits.at μ 1 [j / x.count, j % x.count, ·]))) ++
  odd.map fun q => (Bin.ext q.2.entry [], q.1.numbered μ 0)
theorem elements_sum {R : Type} [AddCommMonoid R] (g : E × (ℕ → F) → R) : ((elements spelled odd μ).map g).sum =
    (spelled.map fun x => ∑ card ∈ range c, ∑ i ∈ range x.count, g (x.weight card i, (x.bits.at μ 1 [card, i, ·]))).sum +
    (odd.map fun q => g (Bin.ext q.2.entry [], q.1.numbered μ 0)).sum := by
  rw [elements, List.map_append, List.sum_append, List.map_map]
  congr 1
  induction spelled with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map,
      sum_divMod c x.count fun _ card i => g (x.weight card i, (x.bits.at μ 1 [card, i, ·]))]
    rfl
theorem elements_length : (elements spelled odd μ).length = odd.length + c * (spelled.map (·.bits.shape[1]!)).sum := by
  simp [elements, Spelled.V.count, List.sum_map_mul_left, add_comm]
def AllBits : Prop := (∀ x ∈ spelled, x.bits.Bits x.count 128 μ) ∧ ∀ q ∈ odd, q.1.Bits (128 / c) 1 μ
/-- The terms of the binary claim on spelled elements and parities. -/
def spelledSum : E := ((elements spelled odd μ).map fun q => q.1 * spell 128 q.2).sum
/-- What an honest prover lays. -/
def EndLaid (T digits : SecretV) (width : ℕ) : Prop := let P := trueT (elements spelled odd μ)
  (∀ h < 3, ∀ i < 128, T.at μ 1 [h, i] = P.co h i) ∧
  ∀ card < c, ∀ i < 128 / c, ∀ b < width, digits.at μ 1 [card, i, b] = digitOfReduced 3 128 P (128 / c * card + i) b
end
variable {spelled : List Spelled.V} {odd : List (SecretV × LeafV)} {μ : Meanings} {T digits : SecretV} {width : ℕ} {phi : LeafV}
theorem SecretV.Bits.numbered {x : SecretV} (dvd : c ∣ 128) (h : x.Bits (128 / c) width μ) : ∀ j < 128, ∀ b < width, IsBit (x.numbered μ b j) :=
  fun j hj => h.flat j (by rwa [Nat.mul_div_cancel' dvd])
theorem AllBits.elements (dvd : c ∣ 128) (h : AllBits spelled odd μ) : ∀ q ∈ elements spelled odd μ, ∀ j < 128, IsBit (q.2 j) :=
  List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun x m => List.forall_mem_map.2 fun j hj => (h.1 x m).flat j (List.mem_range.1 hj),
    List.forall_mem_map.2 fun q m j hj => (h.2 q m).numbered dvd j hj 0 one_pos⟩
theorem sum_mapIdx_same {α : Type} (f : α → F) : ∀ (l : List α) (k) (h : k < l.length), (l.mapIdx fun i x => (if k = i then 1 else 0) * f x).sum = f l[k]
  | a :: l, 0, _ => by simp [List.mapIdx_cons, List.sum_eq_zero, List.mem_mapIdx]
  | a :: l, k + 1, h => by simpa [List.mapIdx_cons] using sum_mapIdx_same f l k (Nat.lt_of_succ_lt_succ h)

theorem map_zipIdx_fst {α β : Type} (f : α → β) (l : List α) : l.zipIdx.map (f ·.1) = l.map f := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.map_map]
  rfl
theorem ext_storedAt {a : ArrE.V} {l} (h : List.Forall₂ (· < ·) l a.shape) : Bin.ext (stored a).entry l = a.entry l :=
  have inside := List.forall₂_map_right_iff.2 (h.imp fun _ _ => Nat.le_sub_one_of_lt)
  (ext_store inside _).trans (if_pos inside)

theorem wp_testEnd [Judge] (fine : s.Fine) (hT : T.Reads) (hd : digits.Squared (128 / c) width)
    (hs : ∀ x ∈ spelled, x.bits.Squared x.bits.shape[1]! 128) (ho : ∀ q ∈ odd, q.1.Squared (128 / c) 1 ∧ q.2.shape = [2]) (hφ : phi.shape = [2])
    (hw : width = reducedWidth 3 128 (128 ^ 2 * (odd.length + c * (spelled.map (·.bits.shape[1]!)).sum))) (μ r) :
    wp (testEnd.V T digits width spelled odd phi) s fun _ s' => c ∣ 128 ∧
      Tests s s' μ r (AllBits spelled odd μ ∧ spelledSum spelled odd μ = Bin.ext phi.entry [])
        fun ν => AllBits spelled odd ν ∧ spelledSum spelled odd ν = Bin.ext phi.entry [] ∧ EndLaid spelled odd ν T digits width := by
  delta testEnd.V; simp only [pure_bind, minusReduction_eq]
  refine wp_bind (wp_require fun sizes => wp_bind (wp_drawPoint (Y := 2) (X := 127) (trueT_fits (elements spelled odd μ)) le_rfl (by decide) (by decide)
    (T.at μ 1 [·, ·]) fun z u o tells => wp_bind (wp_newWork ?_)))
  obtain ⟨dvd, pos, narrow⟩ := of_decide_eq_true sizes
  let at' (b : ℕ → F) := ∑ j ∈ range 128, b j * (z [0] ^ (j / 64) * z [1] ^ (j % 64))
  let G (q : E × (ℕ → F)) := at' (bitsOfE q.1) * at' q.2
  let A (μ) := ((elements spelled odd μ).map G).sum - gridAt 3 128 (T.at μ) z
  let B (μ j) := ∑ b ∈ range width, 2 ^ b * digits.numbered μ b j - reduced 3 128 (T.at μ 1 [·, ·]) j
  let D (μ j) := digits.numbered μ 0 j - bitsOfE (Bin.ext phi.entry []) j
  refine wp_bind (wp_minusPolynomial (fine.at _ _) hT _ (s.worth μ + r) (A μ) fun k m s₁ g₁ mono luck => wp_bind (wp_define fun onBit _ on => ?_))
  replace on (j) (hj : j ∈ range 128) : onBit [j] = z [0] ^ (j / 64) * z [1] ^ (j % 64) := by
    have := mem_range.1 hj
    rw [on [j] (.cons this .nil), ← mono _ (by omega) _ (by omega)]
    exact (pick_digits 2 64 j (m [·, ·])).trans (if_pos this)
  have point {w : LeafV} {shape s Q} (h : w.shape = shape ++ [2]) (go : ∀ v : LeafV, (∀ l, List.Forall₂ (· < ·) l shape → v l = at' (bitsOfE (Bin.ext w.entry l))) → Q v s) :
      wp (bitsE.V w >>= fun bits => V.define ⟨w.shape.dropLast, fun is => ∑ j ∈ range 128, onBit [j] * bits (is ++ [j])⟩) s Q := by
    obtain ⟨b, e, is⟩ := bitsE_eq h
    rw [e, pure_bind, h, List.dropLast_concat]
    refine wp_define fun v _ a => go v fun l hl => (a l hl).trans ?_
    simp only [at']
    exact sum_congr rfl fun j hj => by rw [on j hj, is l hl j (mem_range.1 hj), mul_comm]
  refine wp_then (wp_forGains (fun x μ => k.val 0 * ∑ card ∈ range c, ∑ i ∈ range x.count, G (x.weight card i, (x.bits.at μ 1 [card, i, ·]))) g₁.fine
    fun x hx s fine => wp_bind (point (shape := [c, x.count]) rfl fun v is => wp_bind (wp_claims fine (hs x hx).1 (by linear_sum) fun _ g =>
      wp_pure ⟨rfl, g.congr fun ν => ?_⟩))) fun _ s₂ g₂ => ?_
  · simp only [mul_sum (a := k.val 0)]
    refine sum_congr rfl fun card a => sum_congr rfl fun i b => ?_
    rw [mem_range] at a b
    rw [is _ (.cons a (.cons b .nil)), ext_storedAt (.cons a (.cons b .nil))]
    simp only [G, onFirst, onNone, Spelled.V.weight]
    generalize at' (bitsOfE _) = v
    simp only [at', mul_sum]
    exact sum_congr rfl fun j hj => by rw [on j hj]; ring
  refine wp_then (wp_mapM_each (· = s₂) (fun q v => v [] = at' (bitsOfE (Bin.ext q.2.entry []))) rfl fun q hq _ e =>
    point (shape := []) (ho q hq).2 fun v is => ⟨is _ .nil, e⟩) ?_
  rintro scales _ ⟨all, rfl⟩
  refine wp_bind (wp_define fun scale _ is => wp_then (wp_forGains (fun q μ => k.val 0 * G (Bin.ext q.1.2.entry [], q.1.1.numbered μ 0)) g₂.fine
    fun q hq s fine => wp_bind (wp_claims fine (ho _ (List.fst_mem_of_mem_zipIdx hq)).1.1 (by linear_sum) fun _ g =>
      wp_pure ⟨rfl, g.congr fun ν => ?_⟩)) fun _ s₃ g₃ => ?_)
  · obtain ⟨lt, e⟩ := List.mem_zipIdx' hq
    have lt' := all.length_eq ▸ lt
    rw [is [q.2] (.cons lt' .nil), sum_numbered dvd fun j card i => _ * onBit [j] * q.1.1.at ν 1 [card, i, 0]]
    simp only [G, onFirst, onNone]
    rw [sum_mapIdx_same (fun x : LeafV => x []) _ _ lt', show scales[q.2] [] = _ from (List.forall₂_iff_get.1 all).2 _ lt lt', List.get_eq_getElem, ← e]
    generalize at' (bitsOfE _) = v
    simp only [at', mul_sum, SecretV.numbered]
    exact sum_congr rfl fun j hj => by rw [on j hj]; ring
  obtain ⟨bits, e, isφ⟩ := bitsE_eq (shape := []) hφ
  simp only [e, pure_bind]
  refine wp_bind (wp_luckyBatch (fun _ : Unit => s.worth μ + r + k.val 0 * A μ) (fun _ => B μ) fun w u o _ luck₁ =>
    wp_bind (wp_luckyBatch (fun _ : Unit => s.worth μ + r + k.val 0 * A μ + ∑ j ∈ range 128, w j * B μ j) (fun _ => D μ) fun w' u o _ luck₂ =>
    wp_bind (wp_constants fun powers _ two => wp_bind (wp_claims (g₃.fine.at u o) hT (reduced_linear _) fun s₄ g₄ =>
    wp_bind (wp_claims g₄.fine hd.1 (by linear_sum) fun s₅ g₅ => wp_bind (wp_define fun y _ hy => wp_then (wp_addKnown g₅.fine) fun _ s₆ g₆ =>
    wp_then (wp_forTests (μ := μ) (r := r) (fun x => x.1.Bits x.2.1 x.2.2) g₆.fine fun x hx s fine =>
      wp_then (wp_areBits fine _ _ ?_ μ r) fun _ _ t => wp_pure ⟨rfl, t⟩) fun _ s₇ t => wp_pure ⟨dvd, ?_⟩))))))
  · revert x
    exact List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨hd, List.forall_mem_map.2 hs⟩, List.forall_mem_map.2 fun q m => (ho q m).1⟩
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map] at t
  have g := (((((g₁.at.trans g₂).trans g₃).trans g₄.at).trans g₅).trans g₆).congr
      (δ' := fun μ => k.val 0 * A μ + ∑ j ∈ range 128, w j * B μ j + ∑ j ∈ range 128, w' j * D μ j) fun ν => by
    have two (b) (hb : b ∈ range width) : powers [b] = 2 ^ b := by
      rw [two b (by simpa using hb), List.getElem_map, List.getElem_range]; push_cast; rfl
    simp only [Pi.add_apply, hy [0] (.cons one_pos .nil), onFirst, onNone, A, B, D, elements_sum, List.sum_map_mul_left, mul_sub, mul_add, sum_sub_distrib]
    rw [sum_numbered dvd fun j card i => ∑ b ∈ range width, w j * powers [b] * digits.at ν 1 [card, i, b] + w' j * digits.at ν 1 [card, i, 0], sum_add_distrib,
      sum_congr rfl fun j hj => congrArg (w' j * ·) (show bits [j] = _ from isφ [] .nil j (mem_range.1 hj)),
      map_zipIdx_fst fun q : SecretV × LeafV => G (Bin.ext q.2.entry [], q.1.numbered ν 0),
      sum_congr (f := fun j => ∑ b ∈ range width, w j * powers [b] * digits.at ν 1 [j / (128 / c), j % (128 / c), b]) rfl fun j _ => sum_congr rfl fun b hb => by rw [two b hb, mul_assoc]]
    simp only [← mul_sum, SecretV.numbered]; ring
  rw [← elements_length spelled odd μ] at hw
  refine ⟨?_, fun l e => ?_, fun ν ⟨all, value, isT, isDigit⟩ => ?_⟩
  · exact let ⟨_, a⟩ := t.gains; ⟨_, g.trans a⟩
  · obtain ⟨e, ⟨a, b⟩, d⟩ := t.sound l e
    obtain ⟨e, low⟩ := luck₂ l (fun _ => by rw [← e, g.worth]; ring) ()
    obtain ⟨e, split⟩ := luck₁ l (fun _ => e) ()
    obtain ⟨e, total⟩ := luck l e
    have all := AllBits.elements dvd ⟨b, d⟩
    exact ⟨e, ⟨b, d⟩, end_spell all hw narrow pos (tells l ((sub_eq_zero.1 total).symm.trans (trueT_at all ..).symm)) (a.numbered dvd)
      (fun j hj => (sub_eq_zero.1 (split j hj)).symm) fun j hj => sub_eq_zero.1 (low j hj)⟩
  · rw [elements_length, ← elements_length spelled odd ν] at hw
    have fits := trueT_fits (elements spelled odd ν); have count := trueT_count (elements spelled odd ν)
    have digit (j) (hj : j ∈ range 128) (b) (hb : b < width) : digits.numbered ν b j = digitOfReduced 3 128 (trueT (elements spelled odd ν)) j b := by
      have : j < c * (128 / c) := by rw [Nat.mul_div_cancel' dvd]; exact mem_range.1 hj
      rw [SecretV.numbered, isDigit _ (Nat.div_lt_of_lt_mul (mul_comm c _ ▸ this)) _ (Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => by simp [e] at this)) b hb,
        Nat.div_add_mod]
    have a : A ν = 0 := sub_eq_zero.2 <| (trueT_at (all.elements dvd) ..).symm.trans <| (fits.value (show 2 < 3 by decide) (show 126 < 128 by decide) ..).trans <|
      sum_congr rfl fun a ha => sum_congr rfl fun b hb => by rw [isT a (mem_range.1 ha) b (mem_range.1 hb)]
    have b (j hj) : w j * B ν j = 0 := mul_eq_zero_of_right _ <| sub_eq_zero.2 <| by
      rw [reduced_congr isT, honest_digits fits (by decide) (by decide) count, ← hw]
      exact sum_congr rfl fun b hb => by rw [digit j hj b (mem_range.1 hb)]
    have d (j hj) : w' j * D ν j = 0 := mul_eq_zero_of_right _ <| sub_eq_zero.2 <| by
      rw [digit j hj 0 pos, honest_lowest fits (by decide) (by decide) count reduces_T (hw ▸ narrow) j (mem_range.1 hj), trueT_E (all.elements dvd), ← value]; rfl
    rw [t.honest ν ⟨⟨fun _ a _ b _ d => isDigit _ a _ b _ d ▸ digit_bit .., all.1⟩, all.2⟩, g.worth, a, sum_eq_zero b, sum_eq_zero d]; simp
end Readable.Direct
