-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysNarrow.lean: a bf16 program whose last channels stay 0 means what the narrower program means. -/
import KL.SaysFar
namespace KL.Says
open Finset Bf16
open StatementLanguage hiding Model Layer
theorem Rules.logit_eq {R : Rules} {a N l t v} : (R.meaning a N).logit l t v = R.logit a N (R.finish a N (R.before a N l a.layers.length t).1) v := by
  simp only [meaning, NumberFormat.meaning, NumberFormat.lastState, (Rules.shows (R := R) (a := a) (N := N) (n := l.length) (tokens := l) a.layers.length).1]
theorem Rules.probe_eq {R : Rules} {a N l t p} : (R.meaning a N).probe l .output t p = some (∑ c ∈ range a.width, R.probed (R.finish a N (R.before a N l a.layers.length t).1) c * p c) ∧
    ∀ i < a.layers.length, ∀ b rest, a.layers.getD i [] = b :: rest → (R.meaning a N).probe l (.layer i) t p = some (∑ c ∈ range a.width, R.probed (R.enter a N ⟨i, 0⟩ b (R.before a N l i t).1) c * p c) := by
  refine ⟨by simp only [meaning, NumberFormat.meaning, NumberFormat.lastState, (Rules.shows (R := R) (a := a) (N := N) (n := l.length) (tokens := l) a.layers.length).1], fun i lt b rest e => ?_⟩
  obtain ⟨x, e, f⟩ := Option.map_eq_some_iff.1 (Rules.input (R := R) (N := N) (n := l.length) (tokens := l) e lt)
  simp only [meaning, NumberFormat.meaning, NumberFormat.lastState, e, f, Option.map_some]
theorem Rules.flagged_eq {R : Rules} {a N l t u} : (R.meaning a N).flagged l t u = (R.before a N l a.layers.length t).2 := by
  have s := Rules.shows (R := R) (a := a) (N := N) (n := l.length) (tokens := l) a.layers.length
  simp [meaning, NumberFormat.meaning, NumberFormat.lastState, s.2.1, s.2.2]
namespace Floats
variable {n D : ℕ} {X X' : Input}
/-- The rows agree on the first n channels, and the wide one is 0 on the others. -/
def Cut (n D : ℕ) (x x' : ℕ → ℚ) : Prop := (∀ d < n, x' d = x d) ∧ ∀ d, n ≤ d → d < D → x d = 0
structure Twin (n D : ℕ) (X X' : Input) : Prop where
  low : ∀ d < n, X'.x d = X.x d ∧ X'.normed d = X.normed d
  high : ∀ d, n ≤ d → d < D → X.x d = 0 ∧ X.normed d = 0
theorem Cut.sum {x x'} (h : Cut n D x x') (le : n ≤ D) : ∑ d ∈ range D, x d = ∑ d ∈ range n, x' d :=
  (sum_subset (range_subset_range.2 le) fun d m o => h.2 d (by simpa using o) (mem_range.1 m)).symm.trans (sum_congr rfl fun d m => (h.1 d (mem_range.1 m)).symm)
theorem Twin.sum (h : Twin n D X X') (le : n ≤ D) (f : ℕ → ℚ) : ∑ c ∈ range D, X.normed c * f c = ∑ c ∈ range n, X'.normed c * f c :=
  Cut.sum ⟨fun d m => by simp only [(h.low d m).2], fun d a b => by simp only [(h.high d a b).2, zero_mul]⟩ le
theorem Twin.line (h : Twin n D X X') (le : n ≤ D) (w l) : line D X.normed w l = line n X'.normed w l := h.sum le _
theorem Cut.twin {x x'} (h : Cut n D x x') (le : n ≤ D) (under gain) : Twin n D (normed D under gain x) (normed n under gain x') := by
  have s : ∑ d ∈ range D, x d * x d = ∑ d ∈ range n, x' d * x' d := Cut.sum ⟨fun d m => by simp only [h.1 d m], fun d a b => by simp only [h.2 d a b, zero_mul]⟩ le
  exact ⟨fun d m => by simp only [normed, s, h.1 d m, and_self], fun d a b => by simp [normed, h.2 d a b]⟩
theorem divisor_width {own last} (h : held own 0 = n ∧ held own 1 = held last 1) : divisor n (norm none) own last = divisor D (norm (countOf own)) own last := by simp [divisor, norm, countOf, h]
theorem divisor_own {own last} : divisor n (norm (countOf own)) own last = divisor D (norm (countOf own)) own last := by simp [divisor, norm, countOf]
theorem Twin.dense (h : Twin n D X X') (le : n ≤ D) (w m) : dense D w m X = dense n w m X' := by unfold Floats.dense; simp only [h.line le]
theorem Twin.experts (h : Twin n D X X') (le : n ≤ D) (w E) : experts D w E X = experts n w E X' := by unfold Floats.experts; simp only [h.line le, mul_assoc, h.sum le]
theorem Twin.attention {X X' : ℕ → Input} (h : ∀ j, Twin n D (X j) (X' j)) (le : n ≤ D) (w A) : attention D w A X = attention n w A X' ∧ Remote.attention D w A X = Remote.attention n w A X' := by
  unfold Floats.attention Remote.attention; simp only [fun j => (h j).line le, and_self]
abbrev Parts := Architecture → (ℕ → Layer) → StatementLanguage.Site → ℕ → Operation → (ℕ → Input) → ℕ → ℕ → ℚ
/-- The format with other rules for its parts. -/
abbrev withParts (s : Architecture → Bool) (P : Parts) : Rules := { rules with supports := s, part := P }
/-- What a block adds to the stream. -/
def added (P : Parts) (a : Architecture) (N : ℕ → Layer) (site : StatementLanguage.Site) (o : List Operation) (X : ℕ → Input) (t d : ℕ) : ℚ := (o.zipIdx.map fun q => P a N site q.2 q.1 X t d).sum
def twoBlocks (v width c L : ℕ) (o : ℕ → ℕ → List Operation) (count : ℕ → ℕ → Option ℕ) (last : Option ℕ) : Architecture :=
  shape v width c ((List.range L).map fun i => [block (o i 0) (count i 0), block (o i 1) (count i 1)]) last
def numbersKey (k : ℕ) : String := "numbers" ++ if k = 0 then "1" else "2"
/-- **The narrow program means the same**, if its norms divide as the wide one's do and its blocks add the same. -/
theorem narrowed {s P v c L o o' count count' last last'} {N N' : ℕ → Layer} (le : n ≤ D) : let a := twoBlocks v D c L o count last; let a' := twoBlocks v n c L o' count' last'
    (∀ i, ∀ key ∈ ["numbers1", "numbers2", "gain1", "gain2", "last/numbers", "last/gain", "embedding/lines", "head/lines", "head/unused"], N' i key = N i key) →
    (∀ t < v, ∀ d, n ≤ d → d < D → N 0 "embedding/lines" [t, d] = 0) →
    (∀ i < L, ∀ k < 2, divisor n (norm (count' i k)) (N i (numbersKey k)) (N 0 "last/numbers") = divisor D (norm (count i k)) (N i (numbersKey k)) (N 0 "last/numbers")) →
    divisor n (norm last') (N 0 "last/numbers") (N 0 "last/numbers") = divisor D (norm last) (N 0 "last/numbers") (N 0 "last/numbers") →
    (∀ i < L, ∀ k < 2, ∀ X X', (∀ j, Twin n D (X j) (X' j)) → ∀ t, ∀ d < D, added P a N ⟨i, k⟩ (o i k) X t d = if d < n then added P a' N' ⟨i, k⟩ (o' i k) X' t d else 0) →
    (∀ y, ((withParts s P).meaning a' N').answerable y = ((withParts s P).meaning a N).answerable y) ∧
      ∀ {logits seen C}, Agrees ((withParts s P).meaning a N) D logits seen C → Agrees ((withParts s P).meaning a' N') D logits seen C := by
  intro a a' kept lines norms final parts
  simp only [List.forall_mem_cons] at kept
  let R := withParts s P
  have enter (i) (hi : i < L) (k) (two : k < 2) {x x'} (h : Cut n D x x') : Twin n D (R.enter a N ⟨i, k⟩ (block (o i k) (count i k)) x) (R.enter a' N' ⟨i, k⟩ (block (o' i k) (count' i k)) x') := by
    have := h.twin le (divisor D (norm (count i k)) (N i (numbersKey k)) (N 0 "last/numbers")) (N i ("gain" ++ if k = 0 then "1" else "2"))
    nth_rw 2 [← norms i hi k two] at this
    have u : N' i ("numbers" ++ if k = 0 then "1" else "2") = N i (numbersKey k) ∧ N' i ("gain" ++ if k = 0 then "1" else "2") = N i ("gain" ++ if k = 0 then "1" else "2") := by
      interval_cases k; exacts [⟨(kept i).1, (kept i).2.2.1⟩, ⟨(kept i).2.1, (kept i).2.2.2.1⟩]
    simp only [R, rules, u, kept]; exact this
  have step (i) (hi : i < L) (k) (two : k < 2) {z z' : ℕ → (ℕ → ℚ) × Bool} (h : ∀ t, Cut n D (z t).1 (z' t).1 ∧ (z' t).2 = (z t).2) (t) :
      let y := R.block a N ⟨i, k⟩ (block (o i k) (count i k)) z t; let y' := R.block a' N' ⟨i, k⟩ (block (o' i k) (count' i k)) z' t; Cut n D y.1 y'.1 ∧ y'.2 = y.2 := by
    have p := parts i hi k two _ _ (fun j => enter i hi k two (h j).1) t
    have e (a N l m z) (d) : (R.block a N ⟨i, k⟩ (block l m) z t).1 d = nearest ((z t).1 d + added P a N ⟨i, k⟩ l (fun j => R.enter a N ⟨i, k⟩ (block l m) (z j).1) t d) := by
      simp only [Rules.block, R, rules, block, added, List.zipIdx_map, List.map_map]; rfl
    refine ⟨⟨fun d m => by rw [e, e, p d (m.trans_le le), if_pos m, (h t).1.1 d m], fun d x y => by rw [e, p d y, if_neg x.not_gt, (h t).1.2 d x y]; norm_num [nearest, largest]⟩, ?_⟩
    simp [Rules.block, R, rules, (h t).2]
  have all (l i) (hi : i ≤ L) (t) : Cut n D (R.before a N l i t).1 (R.before a' N' l i t).1 ∧ (R.before a' N' l i t).2 = (R.before a N l i t).2 := by
    induction i generalizing t with
    | zero => exact ⟨⟨fun d _ => by simp only [Rules.before, R, rules, kept]; rfl, fun d x y => by simp only [Rules.before, R, rules]; split; exacts [lines _ ‹_› d x y, rfl]⟩, rfl⟩
    | succ i ih =>
      rw [Rules.before, Rules.before, show a.layers.getD i [] = _ from layer_at hi, show a'.layers.getD i [] = _ from layer_at hi]
      exact step i hi 1 one_lt_two (step i hi 0 two_pos (ih (by omega))) t
  have len : a.layers.length = L ∧ a'.layers.length = L := by simp [a, a', twoBlocks, shape]
  have ends (l t) : Twin n D (R.finish a N (R.before a N l L t).1) (R.finish a' N' (R.before a' N' l L t).1) := by
    have := (all l L le_rfl t).1.twin le (divisor D (norm last) (N 0 "last/numbers") (N 0 "last/numbers")) (N 0 "last/gain")
    nth_rw 2 [← final] at this
    simp only [R, rules, kept]; exact this
  have probe {X X'} (h : Twin n D X X') (p : ℕ → ℤ) : ∑ c ∈ range a'.width, R.probed X' c * p c = ∑ c ∈ range a.width, R.probed X c * p c := by
    have := h.sum le fun c => 2 ^ 32 * p c
    simp only [R, rules, mul_assoc, mul_left_comm (2 ^ 32 : ℚ)]; exact this.symm
  refine ⟨fun y => by simp only [Rules.meaning, NumberFormat.meaning, rules, kept]; rfl, fun A => ⟨fun l y => ?_, fun l i hi p => ?_, fun l u => ?_⟩⟩
  · rw [← A.logit, Rules.logit_eq, Rules.logit_eq, len.1, len.2]
    have := (ends l (l.length - 1)).line le (N 0 "head/lines") [y]
    generalize R.finish a N _ = X, R.finish a' N' _ = X' at this ⊢
    simp only [rules, kept]; exact congrArg (fun s : ℚ => ((⌈2 ^ 10 * (s - 2 ^ 272 * N 0 "head/unused" [y])⌉ : ℤ) : ℚ)) this.symm
  · replace hi : i ≤ L := len.2 ▸ hi
    rw [← A.probe l i (len.1 ▸ hi :), show ((withParts s P).meaning a N).layers = L from len.1, show ((withParts s P).meaning a' N').layers = L from len.2, tap]
    split; swap; · rw [Rules.probe_eq.1, Rules.probe_eq.1, len.1, len.2, probe (ends ..)]
    rename_i lt
    rw [Rules.probe_eq.2 i (lt.trans_eq len.2.symm) _ _ (layer_at lt), Rules.probe_eq.2 i (lt.trans_eq len.1.symm) _ _ (layer_at lt), probe (enter i lt 0 two_pos (all l i hi _).1)]
  · rw [← A.flagged l u, Rules.flagged_eq, Rules.flagged_eq, len.1, len.2, (all l L le_rfl _).2]
end Floats
end KL.Says
