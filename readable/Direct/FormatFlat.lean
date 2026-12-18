-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The same rules on tensors with one index. -/
import Direct.FormatRules
import KL.BinSum
import KL.More
namespace Readable.Direct.Once
open Finset Function KL KL.Spec KL.Ten
open KL.Ints hiding Heads Norm word
open KL.Llama (pA cA)
local notation "F" => ZMod Readable.prime

/-- The tensor's entries, one after the other. -/
def Lists (u : ℕ → F) (t : List ℕ → ℤ) (shape : List ℕ) : Prop := ∀ l, In l shape → t l = u (KL.flat shape l)
structure Laid (S : Settings) (T : Tensors) (u : ℕ → String → ℕ → F) : Prop where
  small : ∀ i key l, 2 * |T i key l| < Spec.prime
  layers : ∀ j < S.layers.size, ∀ r ∈ ranges S (j + 1), Lists (u (j + 1) r.key) (T (j + 1) r.key) (KL.tops r.axes)
  embedding : Lists (u 0 "embedding/lines") (T 0 "embedding/lines") [Dims.lines - 1, Dims.width - 1]
  head : Lists (u 0 "head/lines") (T 0 "head/lines") [Dims.lines - 1, S.code.features * S.code.columns - 1]
/-- Line n under the gauge. -/
def under [Dims] (K : Coding) (u : ℕ → F) (n a c : ℕ) : F :=
  ∑ j ∈ range K.features, (K.gauge.getD a []).getD j 0 * u (K.columns * (K.features * n + j) + c)
def Ranged (bits size : ℕ) (u : ℕ → F) : Prop := ∀ n < size, Among (-2 ^ (bits - 1)) (2 ^ (bits - 1) - 1) (u n)
def AllShort [Dims] (K : Coding) (cap : ℤ) (times size : ℕ) (u : ℕ → F) : Prop :=
  ∀ n < size / (K.features * K.columns), Short K cap times (under K u n)
def AllReach [Dims] (Q : Heads) (K : Coding) (often : ℤ) (heads : ℕ) (u f : ℕ → F) : Prop :=
  ∀ h < heads, Reaches Q K often h (fun p c => under K u (64 * (2 * h + p) + c)) fun p c => f (64 * (2 * h + p) + c)
def Asked (S : Settings) (u : String → ℕ → F) (i : ℕ) (key : String) (size : ℕ) (q : Cap) : Prop :=
  AllShort (codeOf q.gauge) q.cap 1 size (u key) ∧
    (key = "q" ∧ 0 < (S.block i).q.reach.size → AllReach (S.block i).q (codeOf q.gauge) (S.often i) (Dims.queries * Dims.heads) (u key) 0) ∧
    (key = "k" ∧ 0 < (S.block i).k.reach.size → AllReach (S.block i).k (codeOf q.gauge) (S.often i) Dims.heads (u key) (u "first_k"))
/-- All that is asked of one tensor of a layer. -/
def Piece (S : Settings) (u : String → ℕ → F) (i : ℕ) (key : String) (size bits : ℕ) : Prop :=
  Ranged bits size (u key) ∧ ∀ q ∈ (caps S i).find? (·.key = key), Asked S u i key size q

variable {S : Settings} {T : Tensors} {u : ℕ → F} {shape : List ℕ} {K : Coding} {i : ℕ} {key : String} {vs : List Var}
theorem all_flat {P : List ℕ → Prop} {Q : ℕ → Prop} (h : ∀ l, In l shape → (P l ↔ Q (KL.flat shape l))) :
    (∀ l, In l shape → P l) ↔ ∀ n < KL.volume shape, Q n :=
  ⟨fun p n m => by obtain ⟨l, a, rfl⟩ := RulesKit.flat_onto m; exact (h l a).1 (p l a), fun q l a => (h l a).2 (q _ (flat_lt a))⟩
theorem ranged_flat {t} (h : Lists u t shape) (s : ∀ l, 2 * |t l| < Spec.prime) {bits} (few : bits ≤ 100) :
    (∀ l, In l shape → -2 ^ (bits - 1) ≤ t l ∧ t l ≤ 2 ^ (bits - 1) - 1) ↔ Ranged bits (KL.volume shape) u :=
  have : (2 : ℤ) ^ (bits - 1) ≤ 2 ^ 100 := pow_le_pow_right₀ (by norm_num) (by omega)
  all_flat fun l m => h l m ▸ (among_small (s l) (by omega) (by omega)).symm
theorem in_two {l a b m n} (h : In l shape) (x : a ≤ m) (y : b ≤ n) : In (l ++ [a, b]) (shape ++ [m, n]) ∧
    KL.flat (shape ++ [m, n]) (l ++ [a, b]) = (n + 1) * ((m + 1) * KL.flat shape l + a) + b :=
  ⟨List.rel_append h (by simp [x, y]), by simpa [Late.flat_last _ _ h] using Late.flat_last b n (List.rel_append h (.cons x .nil))⟩
theorem volume_two {m n} : KL.volume (shape ++ [m, n]) = KL.volume shape * ((m + 1) * (n + 1)) := by simp [KL.volume]
theorem seen_flat (h : Lists u (T (i + 1) key) (KL.tops (vs ++ [K.axis, K.column]))) {l} (m : Inside l vs) (a) :
    ∀ c ∈ range K.columns, seen S T K (i + 1) key l a c = under K u (KL.flat (KL.tops vs) l) a c := fun c hc => by
  have z := K.axes
  simp only [seen, gauged, under, lineAt, z, Int.cast_sum, Int.cast_mul, Nat.add_one_ne_zero, if_false]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨p, q⟩ := in_two (a := j) (b := c) (m := K.axis.top) (n := K.column.top) m (by simp at hj; omega) (by simp at hc; omega)
  rw [KL.tops, List.map_append] at h; rw [h _ p]; exact congrArg (_ * u ·) (z.1 ▸ z.2.1 ▸ q)
theorem short_congr [Dims] {cap times y y'} (h : ∀ a, ∀ c ∈ range K.columns, y a c = y' a c) : Short K cap times y ↔ Short K cap times y' := by
  simp +contextual only [Short, h]
theorem reach_congr [Dims] {Q often n y y' f f'} (h : ∀ p < 2, ∀ c < 64, f p c = f' p c ∧ ∀ a, ∀ k ∈ range K.columns, y p c a k = y' p c a k) :
    Reaches Q K often n y f ↔ Reaches Q K often n y' f' := by
  simp +contextual only [Reaches, rest, h]
theorem short_flat (h : Lists u (T (i + 1) key) (KL.tops (vs ++ [K.axis, K.column]))) {cap} :
    (∀ l, Inside l vs → Short K cap 1 (seen S T K (i + 1) key l)) ↔ AllShort K cap 1 (KL.volume (KL.tops (vs ++ [K.axis, K.column]))) u := by
  have z := K.axes
  rw [AllShort, KL.tops, List.map_append, List.map_cons, List.map_singleton, volume_two, z.1, z.2.1, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega))]
  exact all_flat fun l m => short_congr (seen_flat h m)
theorem reach_flat {Q f} (h : Lists u (T (i + 1) key) (KL.tops ((vs ++ [pA, cA]) ++ [S.code.axis, S.code.column])))
    (g : if key = "k" then Lists f (T (i + 1) "first_k") (KL.tops vs ++ [1, 63]) else f = 0) :
    HeadsReach S T (i + 1) Q key vs ↔ (0 < Q.reach.size → AllReach Q S.code (S.often (i + 1)) (KL.volume (KL.tops vs)) u f) :=
  imp_congr_right fun _ => all_flat fun l m => reach_congr fun p _ c _ => by
    obtain ⟨a, b⟩ := in_two (a := p) (b := c) (m := 1) (n := 63) m (by omega) (by omega)
    refine ⟨?_, fun x k hk => (seen_flat h (by rwa [Inside, KL.tops, List.map_append]) x k hk).trans (by rw [← b, KL.tops, List.map_append]; rfl)⟩
    unfold first; split_ifs at g ⊢
    exacts [by rw [g _ a, b], by rw [g]; rfl]

/-- A layer's tensors with their sizes and bits. -/
def pieces (S : Settings) (L : Block) : List (String × ℕ × ℕ) :=
  let wide := S.code.features * S.code.columns; let keys := Dims.heads * 128
  let half (name : String) (H : Half) (n : ℕ) := let N := H.groups.size * 128; let all := n * (N * (L.code.features * L.code.columns))
    [(name ++ "gate", all, 8), (name ++ "up", all, 8), (name ++ "down", n * (Dims.width * N), H.bits)]
  [("q", Dims.queries * keys * wide, 8), ("k", keys * wide, 8), ("v", keys * wide, 8), ("first_k", keys, 23), ("first_v", keys, 23),
    ("o", Dims.width * (Dims.queries * keys), L.bits)] ++ half "" L.plain 1 ++ L.router.toList.flatMap fun R =>
    ("router", Dims.experts * Dims.width, R.weightBits) :: half "routed_" R.half Dims.experts
def InRanges (u : String → ℕ → F) (r : Range) : Prop := ∀ n < KL.volume (KL.tops r.axes), Among r.least r.most (u r.key n)
theorem inRanges_ranged {u bits} : InRanges u (ranged key vs bits) ↔ Ranged bits (KL.volume (KL.tops vs)) (u key) := Iff.intro id id
variable {u : ℕ → String → ℕ → F} (ok : S.ok) (t : Taken S) (h : Laid S T u)
include ok h
theorem range_flat {j} (hj : j < S.layers.size) (r) (m : r ∈ ranges S (j + 1)) : r.Holds (T (j + 1)) ↔ InRanges (u (j + 1)) r :=
  have := (of_decide_eq_true (ranges_ok (S.block_ok ok hj) r m)).2.2.2
  all_flat fun l x => h.layers j hj r m l x ▸
    (among_small (h.small ..) (by have := abs_le.1 this.1; omega) (by have := abs_le.1 this.2; omega)).symm
include t
theorem layer_flat {j} (hj : j < S.layers.size) :
    LayerMeant S T (j + 1) ↔ ∀ x ∈ pieces S (S.block (j + 1)), Piece S (u (j + 1)) (j + 1) x.1 x.2.1 x.2.2 := by
  have o := of_decide_eq_true (S.block_ok ok hj); have n := (t.none j hj).1
  have g q m := (of_decide_eq_true (o.2.2.1 q m)).2.1; have L := h.layers j hj
  have A := range_flat ok h hj
  have B (q) (m : q ∈ caps S (j + 1)) := short_flat (T := T) (i := j) (K := codeOf q.gauge) (vs := q.lines) (cap := q.cap) (u := u (j + 1) q.key) (key := q.key) (by
    obtain ⟨K, ⟨a, b⟩, -, c⟩ := caps_are q m; obtain ⟨r, m, x, y, -⟩ := of_decide_eq_true c
    have := L r m; rw [x, y, a, b, K.axes.2.2.2.2.2.2.2.2] at this; rw [a, codeOf_gauge, KL.tops, List.map_append]; exact this)
  have q := reach_flat (Q := (S.block (j + 1)).q) (key := "q") (vs := [gA, hA]) (u := u (j + 1) "q") (L _ (.head _)) rfl
  have k := reach_flat (Q := (S.block (j + 1)).k) (key := "k") (vs := [hA]) (u := u (j + 1) "k") (f := u (j + 1) "first_k")
    (L _ (.tail _ (.head _))) (L _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have z := S.code.axes; have z' := (S.block (j + 1)).code.axes
  rw [show LayerMeant .. ↔ _ ∧ _ ∧ _ ∧ _ from ⟨fun x => ⟨x.1, x.2, x.3, x.4⟩, fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩⟩, forall₂_congr A, forall₂_congr B, q, k]
  clear o q k L A B
  unfold Piece Asked pieces ranges caps shorts at *; generalize S.block (j + 1) = L at *
  cases R : L.router <;> simp [Block.halves, R] at n g <;>
    simp [-Coding.axis_top, -Coding.column_top, -gA_top, -hA_top, -channel_top, -expert_top, gA_size, hA_size, channel_size, expert_size, z, z', Nat.sub_add_cancel, Nat.succ_le_iff, g,
      Block.halves, R, n, Half.ranges, Half.caps, codeOf_gauge, inRanges_ranged, mul_assoc, KL.tops, show ∀ x, 2 * (64 * x) = 128 * x by omega] <;>
    simp +contextual only [iff_def, implies_true, and_self]
/-- **The format, on tensors with one index.** -/
structure Flat (S : Settings) (u : ℕ → String → ℕ → F) : Prop where
  past : ∀ v < Dims.lines, Dims.used ≤ v → ∀ c < S.code.features * S.code.columns, u 0 "head/lines" (S.code.features * S.code.columns * v + c) = 0
  layers : ∀ j < S.layers.size, ∀ x ∈ pieces S (S.block (j + 1)), Piece S (u (j + 1)) (j + 1) x.1 x.2.1 x.2.2
  embedding : Ranged S.embedding (Dims.lines * Dims.width) (u 0 "embedding/lines")
  bytes : Ranged 8 (Dims.lines * (S.code.features * S.code.columns)) (u 0 "head/lines")
  head : AllShort S.code S.headCap 4 (Dims.lines * (S.code.features * S.code.columns)) (u 0 "head/lines")
theorem flat_iff : Formatted S T ↔ Flat S u := by
  have z := S.code.axes; have := S.dims.fit; have p : 0 < S.code.features * S.code.columns := Nat.mul_pos (by omega) (by omega)
  have two {m n} (x : 0 < m) (y : 0 < n) {P : List ℕ → Prop} : (∀ l, In l [m - 1, n - 1] → P l) ↔ ∀ a < m, ∀ b < n, P [a, b] :=
    ⟨fun k a _ b _ => k _ (by simp; omega), fun k => fun | [a, b], .cons _ (.cons _ .nil) => k a (by omega) b (by omega)⟩
  have v {m n} (x : 0 < m) (y : 0 < n) : KL.volume [m - 1, n - 1] = m * n := by simp [Nat.sub_add_cancel x, Nat.sub_add_cancel y]
  have a := ranged_flat h.embedding (h.small _ _) ((of_decide_eq_true ok).2.1.trans (by omega)); have b := ranged_flat h.head (h.small _ _) (bits := 8) (by omega)
  rw [two (by omega) (by omega), v (by omega) (by omega)] at a b
  have e (v) (hv : v < Dims.lines) (c) (hc : c < S.code.features * S.code.columns) : T 0 "head/lines" [v, c] = u 0 "head/lines" (S.code.features * S.code.columns * v + c) := by
    rw [h.head [v, c] (by simp; omega)]; simp [KL.flat, Nat.sub_add_cancel p, mul_comm v]
  have c : (∀ v < Dims.lines, Short S.code S.headCap 4 (seen S T S.code 0 "head/lines" [v])) ↔ AllShort S.code S.headCap 4 (Dims.lines * (S.code.features * S.code.columns)) (u 0 "head/lines") := by
    rw [AllShort, Nat.mul_div_cancel _ p]
    refine forall₂_congr fun v hv => short_congr fun a c hc => ?_
    simp only [seen, gauged, under, lineAt, z, Int.cast_sum, Int.cast_mul, if_true]
    exact sum_congr rfl fun j hj => congrArg (_ * ·) ((e v hv _ (by simp at hj hc ⊢; nlinarith)).trans (congrArg _ (by simp; ring)))
  have d (v) (hv : v < Dims.lines) (c) (hc : c < S.code.features * S.code.columns) : T 0 "head/lines" [v, c] = 0 ↔ u 0 "head/lines" (S.code.features * S.code.columns * v + c) = 0 := by
    rw [← e v hv c hc]; exact ⟨fun x => by simp [x], fun x => eq_of_small (cast_eq.1 (by simpa using x)) (h.small ..) (by simp)⟩
  exact ⟨fun x => ⟨fun v hv s c hc => (d v hv c hc).1 (x.past v hv s c hc), fun j hj => (layer_flat ok t h hj).1 (x.layers j hj), a.1 x.embedding, b.1 x.bytes, c.1 x.head⟩,
    fun x => ⟨⟨fun j hj => (layer_flat ok t h hj).2 (x.layers j hj), b.2 x.bytes, c.2 x.head⟩, fun v hv s c hc => (d v hv c hc).2 (x.past v hv s c hc), a.2 x.embedding⟩⟩
end Readable.Direct.Once
