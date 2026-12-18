-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the switch and the end mean. -/
import Prover.Switch
import Direct.BinaryEnd
import KL.ThirdSwitch
import KL.ThirdHot
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open KL hiding State
open Finset Direct
variable [Setting] (θ : Tabs Direct.F) (μ : Meanings)
local notation "c" => Setting.parameters.cards
local notation "𝔽" => Direct.F
def valueAt' (bits : LeafV) (l : List ℕ) : Gf := ∑ n ∈ range 128, unitG n * bitInG (bitAt bits l n)
/-- The element at l. -/
def WordsG.V.at (x : WordsG.V) : List ℕ → Gf := valueAt' x.bits
def WordsG.V.Short (x : WordsG.V) : Prop := ∀ l, bitAt x.bits l 127 = 0
/-- **The term**, under weights w on the pairs' bits. -/
def Switched.V.worth (x : Switched.V) (w : ℕ → Gf) : Gf := x.over fun l => x.W.at l * x.table.weighed θ l[0]! (x.pair l) w
def onBitsOf (all : List ((ℕ → ℕ → 𝔽) × LeafV)) : Gf :=
  (all.map fun q => ∑ n ∈ range 128, ∑ b ∈ range 128, valueAt' q.2 [n, b] * bitInG (q.1 n b)).sum
/-- **G's claim at the switch.** -/
def Switch.V.worth (x : Switch.V) : Gf := x.phi.at [] + onBitsOf (x.groups.map fun y => ((bitsOfE <| elementM θ y.1 ·), y.2.bits))
def Switch.V.tables (x : Switch.V) : List Hashed := x.groups.flatMap (·.1.map (·.table))
namespace End.V
variable (x : End.V)
def counted (j : ℕ) : 𝔽 := (x.spelled.map fun q => ∑ n ∈ range 128, ∑ b ∈ range 128, bitAt q.2 [n, b] j * q.1.numbered μ b n).sum
/-- **What the end tests.** -/
def Holds : Prop := (∀ j < 128, x.counted μ j = ∑ d ∈ range 32, 2 ^ d * x.digits.numbered μ d j ∧ x.digits.numbered μ 0 j = bitAt x.phi [] j) ∧
  x.digits.Bits (128 / c) 32 μ
structure Fine (s : State) : Prop where
  (cards : c ∣ 128) (digits : x.digits.Squared (128 / c) 32) (reads : ∀ q ∈ x.spelled, q.1.Reads)
  fixed : ∀ y ∈ x.digits :: x.spelled.map (·.1), Even y.key ∧ s.Fixed y.key
variable {x μ} {s s' : State} (h : x.Fine s)
include h
theorem Fine.mono (g : ∀ k, s.Fixed k → s'.Fixed k) : x.Fine s' := { h with fixed y m := (h.fixed y m).imp_right (g _) }
theorem Fine.congr {ν} (e : ∀ k, Even k → s.Fixed k → ν k = μ k) : x.Holds ν → x.Holds μ := by
  have k y (m : y ∈ x.digits :: x.spelled.map (·.1)) : SecretV.at y ν 1 = y.at μ 1 := by unfold SecretV.at; rw [e _ (h.fixed y m).1 (h.fixed y m).2]
  have : x.counted ν = x.counted μ := funext fun j => congrArg List.sum <| List.map_congr_left fun q m => by
    simp only [SecretV.numbered, k _ (.tail _ (List.mem_map_of_mem m))]
  simp only [Holds, this, SecretV.numbered, SecretV.Bits, k _ (.head _), imp_self]
theorem Fine.testing [Judge] : Testing (endThird.V x) (x.Holds ·) := fun s μ r fine => by
  let B (μ j) := x.counted μ j - ∑ d ∈ range 32, 2 ^ d * x.digits.numbered μ d j
  let D (μ j) := x.digits.numbered μ 0 j - bitAt x.phi [] j
  have under (k : CoinV) (bits : LeafV) (l) : ∑ h ∈ range 2, ∑ i ∈ range 64, k (64 * h + i) * bits (i :: l ++ [h]) =
      ∑ j ∈ range 128, k j * bitAt bits l j := sum_divMod 2 64 fun j h i => k j * bits (i :: l ++ [h])
  delta endThird.V; simp only [pure_bind, under]
  refine wp_bind (wp_luckyBatch (fun _ : Unit => s.worth μ + r) (fun _ => B μ) fun w u o _ luck =>
    wp_bind (wp_luckyBatch (fun _ : Unit => s.worth μ + r + ∑ j ∈ range 128, w j * B μ j) (fun _ => D μ) fun w' u o _ luck' =>
    wp_then (wp_forGains (fun q μ => ∑ j ∈ range 128, w j * ∑ n ∈ range 128, ∑ b ∈ range 128, bitAt q.2 [n, b] j * q.1.numbered μ b n) (fine.at u o)
      fun q m s f => wp_bind (wp_define fun v _ is => wp_bind (wp_claims f (h.reads q m) (by linear_sum) fun _ g => wp_pure ⟨rfl, g.congr fun ν => ?_⟩)))
    fun _ _ g₁ => wp_bind (wp_constants fun powers _ two => wp_bind (wp_claims g₁.fine h.digits.1 ?_ fun _ g₂ => wp_bind (wp_define fun y _ hy =>
      wp_then (wp_addKnown g₂.fine) fun _ _ g₃ => wp_mono (wp_areBits g₃.fine _ _ h.digits μ r) fun _ _ t => ?_)))))
  · rw [sum_numbered h.cards fun n card i => ∑ b ∈ range 128, v [n, b] * q.1.at ν 1 [card, i, b]]
    simp only [mul_sum]; rw [sum_comm (s := range 128) (f := fun j n => ∑ b ∈ _, w j * _)]
    refine sum_congr rfl fun n a => (sum_congr rfl fun b d => ?_).trans sum_comm
    rw [is _ (.cons (mem_range.1 a) (.cons (mem_range.1 d) .nil))]
    simp only [onFirst, onNone, sum_mul, mul_assoc]; rfl
  · simp only [sub_eq_add_neg]; linear_sum
  refine (((((g₁.at (s := s)).trans g₂).trans g₃).congr (δ' := fun μ => ∑ j ∈ range 128, w j * B μ j + ∑ j ∈ range 128, w' j * D μ j) fun ν => ?_).tests
    (P := ∀ j < 128, B μ j = 0 ∧ D μ j = 0) (H := fun ν => ∀ j < 128, B ν j = 0 ∧ D ν j = 0) (fun l e => ?_) fun ν e => by
      simp +contextual [sum_eq_zero, e]).trans t |>.mono (by simp only [B, D, sub_eq_zero]; exact id) (by simp only [B, D, sub_eq_zero]; exact fun _ => id)
  · have two (b) (hb : b ∈ range 32) : powers [b] = 2 ^ b := by
      rw [two b (by simpa using hb), List.getElem_map, List.getElem_range]; push_cast; rfl
    have swap : ∀ l : List (SecretV × LeafV), ∀ f : _ → ℕ → 𝔽, (l.map fun q => ∑ j ∈ range 128, w j * f q j).sum = ∑ j ∈ range 128, w j * (l.map (f · j)).sum := by
      intro l f; induction l <;> simp [*, mul_add, sum_add_distrib]
    simp only [Pi.add_apply, hy [0] (.cons one_pos .nil), onFirst, onNone, B, D, swap, mul_sub, sum_sub_distrib, counted]
    rw [sum_numbered h.cards fun j card i => w' j * x.digits.at ν 1 [card, i, 0],
      sum_numbered h.cards fun j card i => ∑ b ∈ range 32, w j * powers [b] * x.digits.at ν 1 [card, i, b],
      sum_congr (f := fun j => ∑ b ∈ range 32, w j * powers [b] * x.digits.at ν 1 [j / (128 / c), j % (128 / c), b]) rfl fun j _ =>
        sum_congr rfl fun b hb => by rw [two b hb, mul_assoc]]
    simp only [← mul_sum, SecretV.numbered]; ring
  · obtain ⟨e, low⟩ := luck' l (fun _ => by rw [← e]; ring) (); obtain ⟨e, split⟩ := luck l (fun _ => e) ()
    exact ⟨e, fun j a => ⟨split j a, low j a⟩⟩
end End.V

/-! ## Bits -/
variable {θ μ}
theorem bitInG_eq (x : 𝔽) : bitInG x = bitOf x := by simp [bitInG, bitOf]
theorem bits_bit (x : WordsG.V) (l) : IsBit (x.bits l) := by
  simp only [WordsG.V.bits, binaryF, clip, IsBit]; split_ifs <;> simp
/-- Bit b is additive. -/
def bitHom (b : ℕ) (h : b < 128) : E →+ Gf := RulesKit.bitHom (h := b / 64) (i := b % 64) (by unfold extTop; omega) (by omega)
theorem bitHom_eq {b h} (e : E) : bitHom b h e = bitInG (bitsOfE e b) := by simp [bitHom, RulesKit.bitHom, RulesKit.bitG, bitInG, bitsOfE]
theorem map_overAll {R S : Type} [CommRing R] [CommRing S] (φ : R →+ S) : ∀ ns f, φ (overAll ns f) = overAll ns (φ <| f ·)
  | [], _ => rfl
  | _ :: ns, _ => by simp only [overAll, map_sum, map_overAll φ ns]
theorem Switched.V.map_over {R S : Type} [CommRing R] [CommRing S] (φ : R →+ S) (x : Switched.V) (f) : φ (x.over f) = x.over (φ <| f ·) := by
  simp only [Switched.V.over, map_sum, map_overAll]
theorem sum_overAll' {R : Type} [CommRing R] (n) : ∀ ns (f : ℕ → List ℕ → R), ∑ i ∈ range n, overAll ns (f i) = overAll ns fun l => ∑ i ∈ range n, f i l
  | [], _ => rfl
  | _ :: ns, _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_overAll' n ns _)
theorem Switched.V.sum_over {R : Type} [CommRing R] (x : Switched.V) (n) (f : ℕ → List ℕ → R) :
    ∑ i ∈ range n, x.over (f i) = x.over fun l => ∑ i ∈ range n, f i l := sum_comm.trans (sum_congr rfl fun _ _ => sum_overAll' ..)
/-- A group whose weights are T ^ n w(b). -/
theorem onBits_group {terms : List Switched.V} {u : LeafV} {w}
    (e : ∀ n < 128, ∀ b < 128, valueAt' u [n, b] = unitG n * w b) :
    ∑ n ∈ range 128, ∑ b ∈ range 128, valueAt' u [n, b] * bitInG (bitsOfE (elementM θ terms n) b) = (terms.map (·.worth θ w)).sum := by
  rw [sum_congr rfl fun n a => sum_congr rfl fun b d => show _ = (terms.map fun x => x.over fun l => unitG n * bitInG (bitAt x.W.bits l n) *
      (w b * bitInG (x.table.pairBit θ l[0]! (x.pair l) b))).sum by
    rw [mem_range] at a d
    rw [e n a b d, ← bitHom_eq (h := d), elementM, map_list_sum, List.map_map, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun x m => (x.map_over ((AddMonoidHom.mulLeft _).comp (bitHom b d)) _).trans (congrArg _ (funext fun l => ?_)))
    have := spell_inj (fun _ _ => bitsOfE_bit ..) (fun j _ => show IsBit (p := prime) (bitOf (x.table.pairBit θ l[0]! (x.pair l) j)) by
      unfold bitOf IsBit; split <;> simp) (spell_bitsOfE _) b d
    rw [AddMonoidHom.comp_apply, ← nsmul_eq_mul, map_nsmul, bitHom_eq, Hashed.pairE, this, show ∀ a : 𝔽, bitInG (bitOf a) = bitInG a by simp [bitInG, bitOf]]
    simp [bitInG_eq]; ring]
  induction terms with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, x.sum_over, ← sum_mul_sum]; rfl
variable {all : List ((ℕ → ℕ → 𝔽) × LeafV)}
theorem onBits_count : onBitsOf all = ∑ j ∈ range 128, unitG j * setBits all j := by
  induction all with
  | nil => simp [onBitsOf, setBits]
  | cons q l ih =>
    simp only [onBitsOf, setBits, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, sum_add_distrib] at ih ⊢
    rw [ih, add_left_inj]; simp only [valueAt', bitInG_eq, Nat.cast_sum, Nat.cast_mul, mul_sum, sum_mul, mul_assoc]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
theorem setBits_le (j) : setBits all j ≤ all.length * 2 ^ 14 := by
  have one (a : 𝔽) : bitOf a ≤ 1 := by unfold bitOf; split <;> simp
  simpa only [setBits, List.length_map, smul_eq_mul] using List.sum_le_card_nsmul _ (2 ^ 14) (List.forall_mem_map.2 fun (q : _ × LeafV) (_ : q ∈ all) =>
    (sum_le_card_nsmul (range 128) _ _ fun n _ => sum_le_card_nsmul (range 128) _ _ fun b _ =>
      Nat.mul_le_mul (one (bitAt q.2 [n, b] j)) (one (q.1 n b))).trans (by simp))
theorem sum_count {x : End.V} (e : List.Forall₂ (fun q y => q.2 = y.2 ∧ (∀ l, IsBit (y.2 l)) ∧ ∀ n < 128, ∀ b < 128, q.1.numbered μ b n = y.1 n b ∧
    IsBit (y.1 n b)) x.spelled all) (j) : x.counted μ j = setBits all j := by
  unfold End.V.counted setBits; generalize x.spelled = l at e
  induction e with
  | nil => simp
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    rw [add_left_inj]; refine sum_congr rfl fun n u => sum_congr rfl fun b v => ?_
    have := a.2.2 n (mem_range.1 u) b (mem_range.1 v)
    rw [this.1, this.2.cast, a.1, bitAt, (a.2.1 _).cast]
/-- The lowest digit is the parity. -/
theorem lowest {N : ℕ} {d : ℕ → 𝔽} (small : N < 2 ^ 40) (bits : ∀ i < 32, IsBit (d i)) (e : (N : 𝔽) = ∑ i ∈ range 32, 2 ^ i * d i) : (N : Gf) = bitInG (d 0) := by
  have one (a : 𝔽) : bitOf a ≤ 1 := by unfold bitOf; split <;> simp
  have lt (n) : ∑ i ∈ range n, 2 ^ i * bitOf (d i) < 2 ^ n := by
    induction n with | zero => simp | succ n ih => have := Nat.mul_le_mul_left (2 ^ n) (one (d n)); rw [sum_range_succ, pow_succ]; omega
  rw [(RulesKit.cast_apart (p := prime) (small.trans (by decide)) ((lt 32).trans (by decide))).1 (by
    rw [e, Nat.cast_sum]; exact sum_congr rfl fun i m => by rw [Nat.cast_mul, (bits i (mem_range.1 m)).cast, Nat.cast_pow, Nat.cast_two])]
  rw [sum_range_succ', Nat.cast_add, Nat.cast_sum, sum_eq_zero fun _ _ => by simp [CharTwo.two_eq_zero]]; simp [bitInG_eq]
theorem sum_unitG (f : ℕ → Gf) : ∑ j ∈ range 128, unitG j * f j = ∑ j ∈ range 127, Gf.T ^ j * f j := by
  simp +contextual [sum_range_succ _ 127, unitG, sum_congr rfl fun j m => if_pos (mem_range.1 m)]
theorem parity {phi : LeafV} (zero : valueAt' phi [] + onBitsOf all = 0) (bits : ∀ l, IsBit (phi l))
    (short : bitAt phi [] 127 = 0 ∧ ∀ q ∈ all, ∀ l, bitAt q.2 l 127 = 0) : ∀ j < 128, (if (setBits all j).testBit 0 then 1 else 0) = bitAt phi [] j := fun j a => by
  obtain rfl | ne := eq_or_ne j 127
  · rw [short.1, show setBits all 127 = 0 from List.sum_eq_zero (List.forall_mem_map.2 fun q m => by simp [short.2 q m, bitOf])]; rfl
  rw [onBits_count, valueAt', ← sum_add_distrib] at zero; simp only [← mul_add, bitInG_eq, ← Nat.cast_add] at zero
  have := Gf.apart (fun i _ => by rw [CharTwo.natCast_eq_ite]; split <;> simp) ((sum_unitG _).symm.trans zero) j (by omega)
  rw [CharP.cast_eq_zero_iff Gf 2] at this
  rcases show IsBit (bitAt phi [] j) from bits _ with e | e <;> rw [e] at this ⊢ <;> simp [bitOf] at this ⊢ <;> omega
theorem WordsG.V.at_eq {x : WordsG.V} {shape l} (e : x.words.shape = shape ++ [2]) (h : InBox l shape) : x.at l = pairOf x.words.entry l := by
  have inside {k} (a : k < 2) : In (l ++ [k]) (tops (shape ++ [2])) :=
    List.forall₂_map_right_iff.2 ((List.rel_append h (.cons a .nil)).imp fun _ _ => Nat.le_sub_one_of_lt)
  rw [WordsG.V.at, valueAt', sum_unitG, pairOf, Gf.ofWords, Gf.ofNat_bits]
  refine sum_congr rfl fun n m => ?_
  rw [mem_range] at m
  simp only [bitAt, bits, binaryF, e]
  rw [clip, if_pos (.cons (by omega) (inside (by omega))), add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  simp only [Nat.testBit_mod_two_pow]
  by_cases u : n < 64
  · simp [bitInG, u, Nat.mod_eq_of_lt u, Nat.div_eq_of_lt u]
  · simp [bitInG, u, show n / 64 = 1 by omega, show n % 64 = n - 64 by omega, show n - 64 < 63 by omega]

/-! ## Words -/
/-- Ω has the words of the table's bits. -/
def _root_.Readable.Hashed.Worded (t : Hashed) (θ : Tabs 𝔽) (Ω : Hashes) : Prop := ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ k < t.J2 * t.rows / 2,
  Ω t card j1 a k = spell (p := prime) 64 fun j => bitOf (θ t.id [card, j1, a, 2 * k + j / 32, j % 32])
theorem worded_pair {t : Hashed} {Ω} (h : t.Worded θ Ω) (whole : 128 ∣ t.J2 * t.rows) {card} (hc : card < c) (p) :
    ∑ j1 ∈ range t.J1, ∑ a ∈ range t.A, ∑ k ∈ range (t.J2 * t.rows / 2), (∑ i ∈ range 2,
      (if t.J2 * t.rows / 2 * (t.A * j1 + a) + k = 2 * p + i then 1 else 0) * Bin.y ^ i) * Ω t card j1 a k = t.pairE θ card p := by
  have e : t.J2 * t.rows / 2 = 64 * t.slices := by unfold Hashed.slices; omega
  rw [Hashed.Worded, e] at h
  rw [e, sum_divMod _ _ fun n j1 a => ∑ k ∈ range (64 * t.slices),
      (∑ i ∈ range 2, (if 64 * t.slices * n + k = 2 * p + i then 1 else 0) * Bin.y ^ i) * Ω t card j1 a k,
    sum_divMod _ _ fun u n k => (∑ i ∈ range 2, (if u = 2 * p + i then 1 else 0) * Bin.y ^ i) * Ω t card (n / t.A) (n % t.A) k,
    Hashed.pairE, spell, sum_128]
  simp only [sum_mul, mul_assoc, ite_mul, one_mul, zero_mul]
  refine sum_comm.trans (sum_congr rfl fun i hi => ?_)
  rw [mem_range] at hi
  have room : t.J1 * (t.A * (64 * t.slices)) = 2 * t.pairs := by unfold Hashed.pairs; ring
  simp only [sum_ite_eq', mem_range, room, Hashed.pairBit, show 2 * p + i < 2 * t.pairs ↔ p < t.pairs by omega]
  split; swap; · simp [bitOf]
  have lt : p / 32 / t.slices < t.A * t.J1 := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (‹_ < t.pairs›.trans_eq (by unfold Hashed.pairs; ring)))
  have pos : 0 < t.slices := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (‹_ < t.pairs›.pos))
  rw [← Nat.div_div_eq_div_mul, show (2 * p + i) / 64 = p / 32 by omega, h card hc _ (Nat.div_lt_of_lt_mul lt) _
    (Nat.mod_lt _ (Nat.pos_of_mul_pos_right lt.pos)) _ (Nat.mod_lt _ (by omega)), Nat.mod_mul, show (2 * p + i) / 64 = p / 32 by omega, spell, mul_sum]
  refine sum_congr rfl fun j m => ?_
  rw [mem_range] at m
  rw [unitE_at i m, show unitE j = _ by simpa using unitE_at 0 m, mul_left_comm, show (64 * i + j) % 32 = j % 32 by omega]; congr 10; omega
end Readable.Chain
