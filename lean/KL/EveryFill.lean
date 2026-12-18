-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryFill.lean: the honest values of q, k and v, and that they meet their rules (after KL/TenFill). -/
import KL.EveryRoomy
namespace KL.Every
open Finset Function Spec Ten
open Ints hiding Norm Input sixteenths Heads keys keys_fill
open Nemotron (tok row)
open Llama (Tables Stores pA cA)
section
variable (S : Settings) (i : ℕ) (w : Layer) (X : ℕ → ℕ → ℕ → Row)
def frontTables : Tables := let L := S.block i; let G := longer S; [
  ("queries", fun | [a, s, t, g, h, p, c] => (let y p := Ten.sums S w (X a s) "q" t [g, h, p, c]
    [(shift S i, ((L.q.scale.getD (64 * (Dims.heads * g + h) + c) 0 * if L.rotary then rotated S L (t % G.chunk) y p c else G.warm t * y p) + 2 ^ (shift S i - 1)) % 2 ^ shift S i)]) | _ => []),
  ("keys", fun | [a, s, t, h, p, c] => L.v.fields L.k.shift (L.k.scale.getD (64 * h + c) 0 * rotated S L (t % G.chunk) (fun p => opened S w (X a s) "k" t [h, p, c]) p c) (valueSum S L w (X a s) t [h, p, c]) | _ => [])]
def frontStores : Stores := let L := S.block i; let G := longer S
  [("q/sum", fun | [a, s, t, g, h, p, c] => Ten.sums S w (X a s) "q" t [g, h, p, c] | _ => 0), ("k/sum", fun | [a, s, t, h, p, c] => opened S w (X a s) "k" t [h, p, c] | _ => 0),
    ("v/sum", fun | [a, s, t, h, p, c] => valueSum S L w (X a s) t [h, p, c] | _ => 0), ("q", fun | [a, s, t, g, h, p, c] => query S G L w (X a s) t g h p c | _ => 0),
    ("k", fun | [a, s, t, h, p, c] => key S G L w (X a s) t h p c | _ => 0), ("v", fun | [a, s, t, h, p, c] => value S L w (X a s) t h p c | _ => 0)]
def frontKeys := ["queries", "keys", "q/sum", "k/sum", "v/sum", "q", "k", "v"]
/-- What attention is given, from the stream of each card and slot. -/
def seen : Given := let L := S.block i; ⟨fun a s g h t => score S (longer S) L w (X a s) t g h, fun a s h r => value S L w (X a s) r h, fun g h => L.scale.getD (Dims.heads * g + h) 0⟩
end
variable {W : World} {B : Batch} {i : ℕ} {S : Settings} {P : Plan} {Z : Sizes} {N : Norm} {bound : ℤ} {X : ℕ → ℕ → ℕ → Row}
attribute [local irreducible] line Ints.round Settings.most
theorem front_fill (k : ok S P B) (hi : i < S.layers.size) (K : Sound S (longer S) (laid S P (i + 1)) Z N bound (W.weights (i + 1))) (F : Facts S (S.block (i + 1)) (W.weights (i + 1))) (hW : Based (data S P B) W)
    (D : Llama.Made W (i + 1) (frontTables S (i + 1) (W.weights (i + 1)) X) (frontStores S (i + 1) (W.weights (i + 1)) X)) (G : ∀ a s, ∀ t < 32 * B.spans, Good S N (X a s t))
    (st : Holds S W i (32 * B.spans) X (S.block (i + 1)).before) : (seen S (i + 1) (W.weights (i + 1)) X).Held (device S P (i + 1)) (siteAt S B (i + 1)) (i + 1) W ∧
    ∀ e, Ok e → (project S P B (i + 1)).At W e ∧ |W ⟨.cell, i + 1, "q"⟩ (vals e (tok B [gA, hA, pA, cA]))| ≤ 2 ^ 15 ∧ |W ⟨.cell, i + 1, "k"⟩ (vals e (tok B [hA, pA, cA]))| ≤ 2 ^ 15 := by
  simp only [Llama.Made, frontTables, frontStores, List.forall_mem_cons] at D
  obtain ⟨⟨T1, T2, -⟩, U1, U2, U3, U4, U5, U6, -⟩ := D
  have z := (of_decide_eq_true k).1.2.2.1; have vo := (of_decide_eq_true K.ten.ok).1.2.2.2.1; have vs := (of_decide_eq_true K.ten.fits).1.2.2.2.2.2.1
  have mo : S.most ≤ 2 ^ 28 := by have := (of_decide_eq_true K.ten.all).1; unfold Settings.most; omega
  have mv : S.most * 2 ^ (laid S P (i + 1)).v.finer ≤ 2 ^ 126 := (mul_le_mul mo (two_pow_le (of_decide_eq_true (of_decide_eq_true K.ten.ok).2.1.2.2.1).1.1) (two_pow_pos _).le (by norm_num)).trans (by norm_num)
  generalize hw : W.weights (i + 1) = w at *
  have bq {a s t g h p c} (ht hg hh hp hc) : |query S (longer S) (S.block (i + 1)) w (X a s) t g h p c| ≤ 2 ^ 15 := (K.queries (G a s t ht) hg hh).1 p hp c hc
  have bk {a s t h p c} (ht hh hp hc) : |key S (longer S) (S.block (i + 1)) w (X a s) t h p c| ≤ 2 ^ 15 := (K.keys (G a s t ht) hh).1 p hp c hc
  have q (a) {s t g h p c} (ht hg hh hp hc) := U4 [a, s, t, g, h, p, c] ((bq ht hg hh hp hc).trans (by norm_num))
  have y (a) {s t h p c} (ht hh hp hc) := U5 [a, s, t, h, p, c] ((bk ht hh hp hc).trans (by norm_num))
  have v (a s t h p c) := U6 [a, s, t, h, p, c] ((Value.abs_of vo _).2.trans (by norm_num))
  refine ⟨fun a s g hg h hh t (ht : t < 32 * B.spans) => ⟨fun r (m : r ≤ 32 * B.spans - 1) => ⟨congrArg _ (sum_congr rfl fun p hp => sum_congr rfl fun c hc => ?_), abs_score k hi F t r hg hh⟩,
    fun r _ p _ c _ => ⟨v .., (Value.abs_of vo _).2⟩⟩, fun e he => ?_⟩
  · rw [q a ht hg hh (mem_range.1 hp) (mem_range.1 hc), y a (by omega) hh (mem_range.1 hp) (mem_range.1 hc)]
  obtain ⟨a, s, t, H⟩ : ∃ a s t, Here B a s t e := ⟨_, _, _, he, rfl, rfl, rfl⟩
  have ht := (here_row z H).2.2; have x := st a s t ht
  have hg : e gA < Dims.queries := gA_lt he; have hh : e hA < Dims.heads := hA_lt he; have hp : e pA < 2 := Nat.lt_succ_of_le (he _); have hc : e cA < 64 := Nat.lt_succ_of_le (he _)
  have b (p) (hp : p < 2) := K.ten.sums (G a s t ht) hg hh hp hc
  have s1 (p hp) := U1 [a, s, t, e gA, e hA, p, e cA] ((b p hp).1.trans (mo.trans (by norm_num))); have s2 (p hp) := U2 [a, s, t, e hA, p, e cA] ((b p hp).2.1.trans (mo.trans (by norm_num)))
  have s3 := U3 [a, s, t, e hA, e pA, e cA] ((b _ hp).2.2.trans mv)
  have tn := val_turned k hi hW H s1 s2; have sm := val_sums (X := X a s) k hW H x.2.2 fun c _ => x.2.1 c
  have kf := keys_fill (B := B) vo (K := [hA, pA, cA]) (H.tok _) (T2 _) tn.2 (x := held (i + 1) "v/sum" (tok B [hA, pA, cA])) (by values [H.tok]; exact s3) (y a ht hh hp hc) ((bk ht hh hp hc).trans (by norm_num)) vs (b _ hp).2.2
  refine ⟨.all (List.forall_mem_cons.2 ⟨queries_fill (Q := [gA, hA, pA, cA]) (H.tok _) (T1 _) tn.1 ((q a ht hg hh hp hc).trans query_eq) (query_eq ▸ (bq ht hg hh hp hc).trans (by norm_num)), List.forall_mem_cons.2 ⟨kf.1,
    List.forall_mem_singleton.2 ⟨show Zero _ W e from ?_, nofun, nofun⟩⟩⟩), by rw [H.tok]; exact (q a ht hg hh hp hc).symm ▸ bq ht hg hh hp hc, by rw [H.tok]; exact (y a ht hh hp hc).symm ▸ bk ht hh hp hc⟩
  have k2 : spell (planes W ⟨.cell, i + 1, "keys"⟩ [a, s, t, e hA, e pA, e cA]) ((S.block (i + 1)).k.shift + (S.block (i + 1)).v.shift) (S.block (i + 1)).v.bits = _ := kf.2
  values [H.tok, sm, hw, s1 _ hp, s2 _ hp, s3, v, k2]
  exact ⟨dvd_eq rfl, dvd_eq rfl, dvd_eq rfl, dvd_eq rfl⟩
end KL.Every
