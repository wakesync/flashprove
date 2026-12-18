-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16FillNorm.lean: words and norms can always be filled. -/
import KL.Bf16Fill
import KL.NemFillKit
set_option exponentiation.threshold 900
namespace KL.Bf16
open Finset Function Spec Nemotron Dy
open Ints (Here)
variable {W L : World} {e : Env} {B : Batch} {Z : Frame} {i : ℕ} {D : Data}

/-! ## What an honest prover keeps beside the rules: those of copies and codes, and phi in [0, 1] -/
def Site.hashed (s : Site) : Both := .all [s.tight, { plain := s.coded.own }]
def Site.tights (s : Site) : Both := .all [s.tight, (s.second 0 0).tight]
def attentionMore [Reach] (Z : Frame) (B : Batch) (i : ℕ) (x : Dy) : List Both := (attentionPlates Z B i x).map (·.more) ++ (mixes Z B i).hashed :: [queries Z B i, keys Z B i, values Z B i, scores Z B i, middles Z B i].map (·.tights)
def expertMore (Z : Frame) (B : Batch) (i : ℕ) : List Both := (expertPlates Z B i).map (·.more) ++ [(gaps Z B i).hashed, (outputs Z B i).hashed] ++ [false, true].flatMap fun r => [(gateSite Z B i r).tights, (neuronSite Z B i r).tights]
def loneMore (Z : Frame) (B : Batch) (i : ℕ) : List Both := [(lonePlate Z B i).more, (loneGate Z B i).tights, (loneNeuron Z B i).tights, (outputs Z B i).hashed]
def secondMore (Z : Frame) (B : Batch) (i : ℕ) : List Both := if Z.hidden i = 0 then expertMore Z B i else loneMore Z B i
def bodyMore [Reach] (Z : Frame) (B : Batch) : Both := .all ({ exact := { sized := [(streamEx Z B 0, 2 ^ 128)] } } :: (List.range Z.layers).map fun i => .all (attentionMore Z B i (streamEx Z B i) ++ secondMore Z B i))
theorem both_of {R R' : Both} (h : R.At L e) (h' : R'.At L e) : (Both.all [R, R']).At L e := .all (List.forall_mem_cons.2 ⟨h, List.forall_mem_singleton.2 h'⟩)
theorem Site.Done.tights {s : Site} {f w S M} (h : s.Done f w S M L e) : s.tights.At L e := both_of h.2.2.1.1 h.2.2.1.2
theorem Site.hashed_of {s : Site} (h : s.tight.At L e ∧ s.coded.own.At L e) : s.hashed.At L e := both_of h.1 ⟨h.2, nofun, nofun, nofun⟩
theorem exactly_of {l} (h : ∀ a ∈ l, a.val L e = 0) : (exactly l).At L e := ⟨⟨nofun, nofun, nofun⟩, h, nofun, nofun⟩
theorem here (he : Ok e) : Here B (e B.card) (e B.slot) (row B e) e := ⟨he, rfl, rfl, rfl⟩
/-- A long tensor with these values, wherever they lie on its grid. -/
theorem long_fill (key : String) (p : ℕ) (X : List ℕ → ℚ) : FillAt i [(.long, key)] fun L => ∀ l, Grid p (X l) → L ⟨.long, i, key⟩ l / 2 ^ p = X l :=
  (FillAt.long key fun l => ⌊X l * 2 ^ p⌋).imp fun _ a _ g => a ▸ g.floor
def Words.tags (t : Words) : Tags := [(.cell, t.key)] ++ t.fields.map fun f => (.long, t.key ++ "/" ++ f.1)
/-- Words that hold these numbers side by side, in so many bits each. -/
theorem Words.fill (t : Words) (F : List ℕ → List (ℕ × ℤ)) (n : 0 < t.n ∧ ∀ f ∈ t.fields, f.2.1 + f.2.2 ≤ t.n) (free : ∀ e k, vals (update e (word t.n) k) t.ixs = vals e t.ixs ∧ vals (update e lane k) t.ixs = vals e t.ixs) :
    FillAt t.layer t.tags fun L => (∀ e, t.bit L e = pack (F (vals e t.ixs))) ∧ (∀ l, ∀ f ∈ t.fields, L ⟨.long, t.layer, t.key ++ "/" ++ f.1⟩ l = Spec.spell (pack (F l)) (32 * f.2.1) (32 * f.2.2)) ∧
      ∀ D W, Beside D W L → powers 31 :: t.data ⊆ D → t.rules.Hold L := by
  refine ((FillAt.table t.key (b := fun l _ => pack (F (l.reverse.drop 2).reverse) (32 * l.reverse.getD 1 0 + l.reverse.getD 0 0)) (AllBits.small fun _ _ _ _ => pack_bit ..)).and
    (.longs _ (fun f l => Spec.spell (pack (F l)) (32 * f.2.1) (32 * f.2.2)) t.fields)).imp fun L ⟨a, c⟩ => ?_
  have p (e) : t.bit L e = pack (F (vals e t.ixs)) := funext fun k => by have := congrFun (a (t.ixs ++ [.num (k / 32), .num (k % 32)]) e) 0; rw [Cell.bits, vals_append] at this; simpa [Nat.div_add_mod, bit] using this
  refine ⟨p, fun l f m => congrFun (c f m) l, fun D W b m e he => ⟨⟨nofun, List.forall_mem_singleton.2 fun k _ => a _ e ▸ pack_bit .., nofun⟩, List.forall_mem_map.2 fun f hf => ?_, nofun, nofun⟩⟩
  obtain ⟨r, le⟩ := Nat.exists_eq_add_of_le (n.2 f hf)
  rw [val_sub, Words.spell, Words.sum n.1 fun _ _ => (free ..).2.trans (free ..).1, sum_congr rfl (g := fun k => if 32 * f.2.1 ≤ k ∧ k < 32 * f.2.1 + 32 * f.2.2 then ((2 ^ (k - 32 * f.2.1) * t.bit L e k : ℤ) : ℚ) else 0) fun k hk => by
      have := mem_range.1 hk
      rw [val_mul, val_power b ((he.update (by simp; omega)).update (by simp; omega)) (m (.head _)), Dy.val_leaf, b.data _ (m (.tail _ (List.mem_map_of_mem hf))) _ (by simp [wordData]; omega)]
      simp [wordData]; split_ifs <;> first | omega | rfl | (rw [← pow_add, mul_comm]; congr 2; omega),
    show t.n * 32 = 32 * f.2.1 + 32 * f.2.2 + 32 * r by omega, sum_range_add, sum_range_add, sum_eq_zero fun k m => if_neg (by have := mem_range.1 m; omega),
    sum_eq_zero (s := Finset.range (32 * r)) fun k m => if_neg (by omega), sum_congr rfl fun k m => if_pos (by have := mem_range.1 m; omega)]
  simp [field, c f hf, p, Spec.spell]
def normTags (key : String) : Tags := (normWords ⟨0, 0, 0, false⟩ 0 key).tags
theorem norm_fill (ok : 0 < Z.width ∧ Z.width < 2 ^ 14) (key numbers) {N} (hN : Normal Z N) {X : ℕ → ℕ → ℕ → ℕ → ℚ} (hX : ∀ a s t d, Short (X a s t d)) : FillAt i (normTags key) fun L => ∀ W x, Beside (longData Z B) W L →
    (∀ e, Ok e → (weights i numbers (each [number, piece])).val L e = N (vals e (each [number, piece]))) → (∀ a s t e, Here B a s t e → x.val L e = X a s t (e Z.d)) → (normRules Z B i key numbers x).Hold L := by
  choose m k T V h using fun l : List ℕ => factor_is ok.2 hN (hX (l.getD 0 0) (l.getD 1 0) (l.getD 2 0))
  refine ((normWords B i key).fill (fun l => let u : ℤ := (m l * 2 ^ k l) ^ 2; let v : ℤ := ((m l + 1) * 2 ^ k l) ^ 2; [(32, m l - 8192), (32, 16383 - m l), (224, 2 ^ k l), (224, 2 ^ (223 - k l)), (256, m l * 2 ^ k l), (480, u), (480, v),
    (576, T l), (576, V l - u * T l), (576, v * T l - V l - 1)]) (by simp [normWords]) (by simp [normWords])).imp fun L ⟨_, f, r⟩ W x b hw hx => .all (List.forall_mem_cons.2 ⟨r _ W b (words_in.1 ..), List.forall_mem_singleton.2 fun e he => exactly_of ?_⟩)
  have H := here (B := B) he
  have g (k) (hk : k < 2) : (Dy.sum piece (weights i numbers [.num k, .on [piece]])).val L e = ∑ j ∈ range 4, N [k, j] :=
    total_here H piece rfl fun j _ H => by simpa [weights] using hw _ (H.ok.update (v := number) (i := k) (by simp; omega))
  have sq := total_here (L := L) H Z.d (x := x * x) (f := fun d => X _ _ _ d * X _ _ _ d) (Nat.sub_add_cancel ok.1) fun k _ H => by rw [val_mul, hx _ _ _ _ H, update_self]
  replace f := f [e B.card, e B.slot, row B e]
  obtain ⟨⟨m0, m1, k0⟩, -, ⟨t, t0⟩, ⟨v, v0⟩, lo, hi⟩ := h [e B.card, e B.slot, row B e]
  generalize hb : pack _ = p at f
  have s := spells_pack _ 0 fun j => (congrFun hb.symm _).trans (by rw [zero_add])
  generalize m _ = m at *; generalize k _ = k at *; generalize T _ = T at *; generalize V _ = V at *
  have p0 := two_pow_pos k; have p1 := two_pow_le k0; have p2 := two_pow_pos (223 - k); have p3 := two_pow_le (Nat.sub_le 223 k); have p4 : (2 : ℚ) ^ k * 2 ^ (223 - k) = 2 ^ 223 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  zify at lo hi
  have q (n : ℤ) (h : 0 ≤ n ∧ n ≤ 16384) : n * 2 ^ k ≤ 2 ^ 188 ∧ (n * 2 ^ k) ^ 2 ≤ (2 ^ 188) ^ 2 := have := (mul_le_mul h.2 p1 p0.le (by omega)).trans_eq (by norm_num); ⟨this, pow_le_pow_left₀ (mul_nonneg h.1 p0.le) this 2⟩
  have := q m (by omega); have := q (m + 1) (by omega); have : (0 : ℤ) ≤ (m * 2 ^ k) ^ 2 * T := by positivity
  have : ((m + 1 : ℤ) * 2 ^ k) ^ 2 * T ≤ 2 * ((m * 2 ^ k) ^ 2 * T) := by
    have := mul_le_mul_of_nonneg_right (show (m + 1 : ℤ) ^ 2 ≤ 2 * m ^ 2 by nlinarith) (show (0 : ℤ) ≤ (2 ^ k) ^ 2 * T by positivity); linarith
  simp only [Spells, Nat.reduceAdd] at s
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩ := s
  simp only [normWords, List.forall_mem_cons, Nat.reduceMul, s0 (by omega) (by omega), s1 (by omega) (by omega), s2 (by omega) (by omega), s3 (by omega) (by omega), s4 (by positivity) (by omega), s5 (by positivity) (by omega),
    s6 (by positivity) (by omega), s7 (by omega) (by omega), s8 (by omega) (by omega), s9 (by omega) (by omega)] at f
  reals [normWords, g 0 two_pos, g 1 one_lt_two, sq, H.tok, f, ← v]; push_cast
  exact ⟨by simp only [List.getD_cons_zero, List.getD_cons_succ] at t; linarith, by linarith, by ring, by ring, by ring, by ring, by ring, by ring, nofun⟩
end KL.Bf16
