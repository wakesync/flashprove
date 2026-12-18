-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysEvery.lean: the format integers with chunks, and KL/Every as the meaning of a program. -/
import KL.SaysTen
import KL.SaysEveryKeys
namespace KL.Says
open Finset Spec KL.Ints
open StatementLanguage hiding Model
open KL.Ends (Model)
namespace Joined
open Ints (Input querySum keySum valueSum group paired)
/-- The factors on late queries with their bits under 1, and by layer what joins segments of keys. -/
structure Numbers extends Ints.Numbers where
  factor : ℕ → ℤ
  (bits keys : ℕ)
  joins : ℕ → Bool
  step : ℕ → ℤ
  share : ℕ → ℕ → ℤ
  (live finer : ℕ → ℕ)
def chunk (A : Attention) : ℕ := match A.mask.span with | .chunk n => n | _ => A.queryFactor.elim 0 (·.step)
section
variable (A : Attention) (width : ℕ) (N : Numbers) (l : ℕ) (X : ℕ → Input) (t : ℕ)
local notation "H" => Ints.Layer.heads (Ints.Numbers.layer (Numbers.toNumbers N) l)
/-- Angles begin again with each chunk. -/
def query (n e : ℕ) : ℤ := let y := Ints.turned A N.toNumbers l (t % chunk A) n (querySum A width N.toNumbers l X t n) e; let s := (H).qScale n (paired A.position e).1
  A.queryFactor.elim (round (s * y) (H).qShift) fun f => round (s * (N.factor ((t + f.offset) / f.step) * y)) ((H).qShift + N.bits)
def key (n e : ℕ) : ℤ := round ((H).kScale n (paired A.position e).1 * Ints.turned A N.toNumbers l (t % chunk A) n (keySum A width N.toNumbers l X t n) e) (H).kShift
def score (n r : ℕ) : ℤ := (H).boost * ∑ e ∈ range A.size, query A width N l X t n e * key A width N l X r (group A n) e
/-- All keys that the mask shows, from o on, have exact scores and their own weights. Segments are joined after the first chunk, and over several the divisor has more bits. -/
def mixed (n e : ℕ) : ℤ := let o := if A.mask.span = .all then 0 else t - t % chunk A; let s r := score A width N l X t n (o + r); let joined := N.joins l ∧ chunk A ≤ t
  let P r := if joined then weight (H).curve (N.step l) (N.share l) N.keys (t - o) s r else (H).curve (largest s (t - o) - s r)
  let sum (v : ℕ → ℤ) := ∑ r ∈ range (t + 1) with A.mask.sees t r, P (r - o) * v r; let total := sum fun _ => 1
  let more := if joined then N.live l + if t - o < N.keys then 0 else N.finer l else 0
  round ((2 * ((H).scale n * 2 ^ more) + (H).near * total) / (2 * total) * sum fun r => (H).value.of (valueSum A width N.toNumbers l X r (group A n) e)) ((H).shift + more)
def attention (c : ℕ) : ℤ := ∑ n ∈ range A.heads, ∑ e ∈ range A.size, mixed A width N l X t n e * (H).out c n e
end
/-- A layer turns within its chunk, or sees all earlier keys under a factor on late queries. -/
def heads (heads keyHeads chunk : ℕ) (kind : Decimal ⊕ Decimal × ℕ) : Attention := let A : Attention := { heads, keyHeads, size := 128, position := .none, scale := some .scalar, firstIsWeight := true }
  match kind with
  | .inl base => { A with position := .rotary base 0 128 128 .halves .none, mask := { span := .chunk chunk } }
  | .inr (slope, offset) => { A with queryFactor := some { slope := .value slope, step := chunk, offset } }
def plain : Operation → Operation | .attention A => .attention { A with queryFactor := none, mask := {} } | o => o
def takes : Operation → Bool
  | .attention A => 0 < chunk A && match A.position, A.queryFactor with
    | .rotary base .., _ => A = heads A.heads A.keyHeads (chunk A) (.inl base) | _, some ⟨.value slope, _, offset, _, _, _⟩ => A = heads A.heads A.keyHeads (chunk A) (.inr (slope, offset)) | _, _ => false
  | _ => true
def supports (a : Architecture) : Bool := Ints.supports { a with layers := a.layers.map (·.map fun b => { b with parts := b.parts.map fun p => { p with operation := plain p.operation } }) } ∧
  ∀ layer ∈ a.layers, ∀ b ∈ layer, ∀ p ∈ b.parts, takes p.operation
/-- Those of Ints, but for attention. -/
def rules : Rules := let R := Ints.rules
  { Numbers, Stream := Ints.Stream, Input, Branch := Ints.Branch, supports, probed := R.probed
    embed a N := R.embed a N.toNumbers, enter a N := R.enter a N.toNumbers
    part a N site k o X t := match o with | .attention A => { sum := attention A a.width N site.layer X t } | o => R.part a N.toNumbers site k o X t
    leave a N := R.leave a N.toNumbers, raises a N := R.raises a N.toNumbers, halves a N := R.halves a N.toNumbers
    finish a N := R.finish a N.toNumbers, logit a N := R.logit a N.toNumbers, marked N := R.marked N.toNumbers }

/-! ## The program and its numbers -/
open KL.Ten
variable (S : Settings) (G : Longer) (base : ℕ) (w : Tensors)
def mixer [Dims] (L : KL.Ten.Block) : Attention := heads (Dims.heads * Dims.queries) Dims.heads G.chunk (if L.rotary then .inl (.of false base) else .inr ({ mantissa := 1, exponent := -1 }, G.offset))
def context : ℕ := G.chunk * min (G.warmth.size - 1) 32
def program (M : Model) : Architecture := shape M (context G) fun i => [Ints.block [.attention (mixer G base (S.block (i + 1)))], Ten.second (S.block (i + 1))]
def numbers (M : Model) : Numbers :=
  { Ten.numbers S w M with factor := (G.warmth.getD · 0), bits := G.bits, keys := G.keys, joins i := (G.join (i + 1)).weights ≠ [], step i := (S.block (i + 1)).soft.octave, share i := (G.join (i + 1)).weight
                           live i := (G.join (i + 1)).live, finer i := (G.join (i + 1)).finer }
def middle (u : ℕ → ℕ → ℤ) (i t : ℕ) : ℕ → ℤ := Every.middle S G (S.block (i + 1)) (G.join (i + 1)) (w (i + 1)) (Every.chunked S G w u i) t
def last (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, t => u t
  | i + 1, t => ending (S.block (i + 1)) (w (i + 1)) (middle S G w u i t)
/-- As Ten.Marked. -/
def Marked (u : ℕ → ℕ → ℤ) (t i : ℕ) : Prop := let L := S.block (i + 1); let outer i := (S.outer i).Halved (S.code.bits + 3) (last S G w u i t)
  (outer i ∨ ∃ n < Dims.heads, ∃ e < 128, L.v.halves (KL.Ten.valueSum S L (w (i + 1)) (Every.chunked S G w u i) t [n, e / 64, e % 64])) ∨ L.inner.Halved (L.code.bits + 3) (middle S G w u i t) ∨ i = S.layers.size - 1 ∧ outer (i + 1)
/-- A layer that joins nothing has whole chunks as segments. -/
def Whole (i : ℕ) : Prop := 0 < G.keys ∧ ((G.join i).weights = [] → (S.block i).rotary ∧ G.keys = G.chunk)
instance {i} : Decidable (Whole S G i) := inferInstanceAs (Decidable (_ ∧ _))
variable {S G base w}
theorem chunked_eq (u i t) : Every.chunked S G w u i t = (S.outer i).row (S.code.bits + 3) (last S G w u i t) := by cases i <;> rfl
theorem valued {M i} {X : ℕ → Input} (h : ∀ t, (X t).coding = S.code ∧ (X t).less = (S.block (i + 1)).before) (r n e) : let L := S.block (i + 1)
    valueSum (mixer G base L) Dims.width (Ten.numbers S w M) i X r n e = KL.Ten.valueSum S L (w (i + 1)) (X · |>.toRow) r [n, e / 64, e % 64] := by
  intro L; rw [← Ten.valued (base := base) (M := M) h]; unfold mixer; cases L.rotary <;> rfl
theorem attends {M i t c} {X : ℕ → Input} (pos : Whole S G (i + 1)) (h : ∀ t, (X t).coding = S.code ∧ (X t).less = (S.block (i + 1)).before) : let L := S.block (i + 1)
    (X t).carry * (X t).x c + L.weight * attention (mixer G base L) Dims.width (numbers S G w M) i X t c = Every.middle S G L (G.join (i + 1)) (w (i + 1)) (X · |>.toRow) t c := by
  intro L
  set A := mixer G base L; set N := numbers S G w M
  have b : chunk A = G.chunk ∧ A.heads = Dims.heads * Dims.queries ∧ A.size = 128 ∧ (∀ n, group A n = n / Dims.queries) ∧ A.position = (Ten.mixer base L).position ∧ A.mask = { span := if L.rotary then .chunk G.chunk else .all } ∧
      A.queryFactor = if L.rotary then none else some { slope := .value { mantissa := 1, exponent := -1 }, step := G.chunk, offset := G.offset } := by
    simp only [A, mixer, Ten.mixer]; cases L.rotary <;> simp [heads, chunk, group, Grouping.group, Ints.forties, Nat.mul_div_cancel_left _ Dims.sizes.2.2.1.1]
  have turn (t n : ℕ) (y : ℕ → ℕ → ℤ) (e) (m : e ∈ range 128) : Ints.turned A N.toNumbers i t n (fun e => y (e / 64) (e % 64)) e = rotated S L t (y · (e % 64)) (e / 64) (e % 64) ∧ (paired A.position e).1 % 64 = e % 64 := by
    have := mem_range.1 m; unfold Ints.turned rotated; rw [b.2.2.2.2.1]; unfold Ten.mixer; cases L.rotary <;> simp [Ints.forties, paired, N, numbers, Ten.numbers]
    split_ifs <;> first | omega | (congr; all_goals omega)
  have s (r n) : querySum A Dims.width N.toNumbers i X r n = (fun e => KL.Ten.sums S (w (i + 1)) (X · |>.toRow) "q" r [n % Dims.queries, n / Dims.queries, e / 64, e % 64]) ∧
      keySum A Dims.width N.toNumbers i X r n = fun e => opened S (w (i + 1)) (X · |>.toRow) "k" r [n, e / 64, e % 64] := by
    simp only [KL.Ten.sums, opened, ← Ints.line_eq, ← (h r).1, A, mixer]; cases L.rotary <;> cases r <;> exact ⟨rfl, rfl⟩
  have sc (n) : score A Dims.width N i X t n = Every.score S G L (w (i + 1)) (X · |>.toRow) t (n % Dims.queries) (n / Dims.queries) := funext fun r => by
    rw [Every.score, ← Ints.halves, score, b.2.2.1]; refine congrArg (L.boost * ·) (sum_congr rfl fun e m => congrArg₂ (· * ·) ?_ ?_)
    · have u := turn (t % G.chunk) n (KL.Ten.sums S (w (i + 1)) (X · |>.toRow) "q" t [n % Dims.queries, n / Dims.queries, ·, ·]) e m
      simp only [query, Every.query, s, b.1, u.1, b.2.2.2.2.2.2]; simp only [N, numbers, Ten.numbers, Ten.layer, u.2, rotated]; cases L.rotary <;> rfl
    · have u := turn (r % G.chunk) (n / Dims.queries) (opened S (w (i + 1)) (X · |>.toRow) "k" r [n / Dims.queries, ·, ·]) e m
      simp only [key, Every.key, s, b.1, b.2.2.2.1, u.1]; simp only [N, numbers, Ten.numbers, Ten.layer, u.2]; rfl
  have va (r n e) : valueSum A Dims.width N.toNumbers i X r n e = _ := valued h r n e
  rw [Every.middle, ← Ints.by_heads, ← (h t).1, ← (h t).2, attention, b.2.1, b.2.2.1]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl (sum_congr rfl fun n _ => ?_))
  rw [← Ints.halves]; refine sum_congr rfl fun e _ => congrArg₂ (· * ·) ?_ rfl
  have seen (f : ℕ → ℤ) : let o := if L.rotary then t - t % G.chunk else 0; ∑ r ∈ range (t + 1) with A.mask.sees t r, f r = ∑ r ∈ range (t - o + 1), f (o + r) := by
    intro o; have : o ≤ t := by simp only [o]; split <;> omega
    rw [show t - o + 1 = t + 1 - o by omega, ← sum_Ico_eq_sum_range]; refine sum_congr ?_ fun _ _ => rfl
    ext r; simp only [o, b.2.2.2.2.2.1]; cases L.rotary <;> simp [Mask.sees, Span.sees]; omega
  have all : (if A.mask.span = .all then 0 else t - t % G.chunk) = if L.rotary then t - t % G.chunk else 0 := by rw [b.2.2.2.2.2.1]; cases L.rotary <;> rfl
  simp only [mixed, sc, va, b.1, b.2.2.2.1, all, seen, Nat.add_sub_cancel_left, Every.attended]; simp only [N, numbers]
  have := Nat.div_add_mod t G.chunk
  by_cases y : t < G.chunk
  · simp only [y, y.not_ge, and_false, if_true, if_false, Every.inside, Nat.div_eq_of_lt y, Nat.mod_eq_of_lt y, Nat.sub_self, ite_self, mul_zero, Nat.sub_zero, pow_zero, mul_one, add_zero]; rfl
  by_cases z : (G.join (i + 1)).weights = [] <;> simp only [y, not_lt.1 y, and_true, z, ne_eq, not_true, not_false_iff, decide_true, decide_false, Bool.false_eq_true, if_false, if_true]
  · simp only [show L.rotary from (pos.2 z).1, (pos.2 z).2, if_true, Every.inside, show G.chunk * (t / G.chunk) = t - t % G.chunk by omega, show t - (t - t % G.chunk) = t % G.chunk by omega, pow_zero, mul_one, add_zero]; rfl
  · simp only [Every.since, Every.across, joined_eq pos.1]; rfl
theorem means {M : Model} (pos : ∀ i < S.layers.size, Whole S G (i + 1)) (h : ∀ i < S.layers.size, (S.block (i + 1)).before = (S.outer i).less) (plain : M.bent = false) : let row := Every.chunked S G w; let B := M.body
    (B.channel, B.inputs, B.probes) = (channel, ⟨S.code.features * S.code.columns - 1, 21⟩, S.layers.size + 1) →
    (∀ u t k, B.out w u t k = S.code.feature (fun c => (row u S.layers.size t).code c / 8) (k / S.code.columns) (k % S.code.columns)) →
    (∀ u i t c, B.probed w u i t c = halfSteps (S.code.bits + 3) (S.outer i).less ((row u i t).code c)) → (∀ u i t, B.capped w u i t = if i = 0 then 0 else (row u (i - 1) t).capped) →
    Means (rules.meaning (program S G base M) (numbers S G w M)) M w fun l => M.Capped w l ∨ ∃ i < S.layers.size, (M.clamps ∧ (M.start.isSome → 1 ≤ l.length - 1)) ∧ Marked S G w (M.embed w l) (l.length - 1) i := by
  intro row B size out probed capped
  obtain ⟨c₁, c₂, c₃⟩ : B.channel = _ ∧ B.inputs = _ ∧ B.probes = _ := by simpa using size
  set a := program S G base M; set N := numbers S G w M
  have wide : a.width = Dims.width := (congrArg (·.top + 1) c₁).trans channel_size
  have len : a.layers.length = S.layers.size := by simp [a, program, shape, show M.body.probes = _ from c₃]
  have at' (i) (h : i < S.layers.size) : a.layers.getD i [] = [Ints.block [.attention (mixer G base (S.block (i + 1)))], Ten.second (S.block (i + 1))] := layer_at (h.trans_eq (congrArg (· - 1) c₃).symm)
  let enter i := Ints.normed Ints.norm Dims.width (Ten.scale (S.outer i) S.code)
  have n (Z : KL.Ten.Norm) (K : Coding) (s) : (Ints.normed (Ints.norm false) a.width (Ten.scale Z K) s).halved ↔ Z.Halved (K.bits + 3) s.V := decide_eq_true_iff.trans (by rw [wide]; rfl)
  simp only [wide] at n
  have on (t) : N.clamps.any (· ≤ t) ↔ M.clamps ∧ (M.start.isSome → 1 ≤ t) := by simp only [N, numbers, Ten.numbers]; cases M.clamps <;> cases M.start <;> simp
  have all (l i) (hi : i ≤ S.layers.size) (t) : let u := M.embed w l; let s := rules.before a N l i t; (s.1.V = last S G w u i t ∧ s.1.behind = 0) ∧
      (s.2 ↔ (∃ j < i, (row u j t).capped ≠ 0) ∨ ∃ j < i, N.clamps.any (· ≤ t) ∧ Marked S G w u t j) := by
    induction i generalizing t with
    | zero => exact ⟨⟨rfl, rfl⟩, by simp [Rules.before]⟩
    | succ i ih =>
      replace hi : i < _ := hi
      intro u; rw [Rules.before, at' i hi]; generalize rules.before a N l i = s at ih ⊢
      have e : (fun t => (enter i (s t).1).toRow) = row u i := funext fun t => by rw [show row u i t = _ from chunked_eq .., ← (ih hi.le t).1.1]; rfl
      have less (t) : (enter i (s t).1).coding = S.code ∧ (enter i (s t).1).less = (S.block (i + 1)).before := ⟨rfl, (h i hi).symm⟩
      have y (t c) := attends (base := base) (M := M) (w := w) (t := t) (c := c) (pos i hi) less
      have v (t) := valued (G := G) (base := base) (M := M) (w := w) less t
      simp only [e] at y v
      let z := rules.block a N ⟨i, 0⟩ (Ints.block [.attention (mixer G base (S.block (i + 1)))]) s
      have one (t) : (z t).1.V = middle S G w u i t ∧ (z t).1.behind = 0 := ⟨funext fun c => by
        refine .trans ?_ (y t c); simp only [z, Rules.block, rules, Ints.rules, Ints.block, List.map, List.zipIdx, List.sum_cons, List.sum_nil, add_zero, wide, if_true,
          show ∀ r n x, (Ints.normed r n x (s t).1).behind = 0 from fun _ _ _ => (ih hi.le t).1.2, Pi.zero_apply]; rfl, rfl⟩
      have two : (rules.block a N ⟨i, 1⟩ (Ten.second (S.block (i + 1))) z t).1.V = last S G w u (i + 1) t := by
        refine .trans ?_ ((Ten.ended (M := M) (s := fun t => (z t).1) wide (one t).2).trans (congrArg _ (one t).1))
        rw [Ten.second]; cases (S.block (i + 1)).router <;> rfl
      refine ⟨⟨two, rfl⟩, ?_⟩
      have f : (z t).2 ↔ (s t).2 ∨ (row u i t).capped ≠ 0 ∨ N.clamps.any (· ≤ t) ∧ ((S.outer i).Halved (S.code.bits + 3) (last S G w u i t) ∨
          ∃ n < Dims.heads, ∃ e < 128, (S.block (i + 1)).v.halves (KL.Ten.valueSum S (S.block (i + 1)) (w (i + 1)) (row u i) t [n, e / 64, e % 64])) := by
        have : (mixer G base (S.block (i + 1))).keyHeads = Dims.heads ∧ (mixer G base (S.block (i + 1))).size = 128 := by unfold mixer; split <;> exact ⟨rfl, rfl⟩
        rw [← (ih hi.le t).1.1, ← n]; simp only [← v, ← congrFun e t]
        simp only [z, Rules.block, rules, Ints.rules, Ints.block, List.map, List.any, Ints.valuesHalved, wide, this, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Site.mk.injEq, zero_ne_one, and_false, false_and, or_false, true_and, Bool.false_eq_true]; rfl
      have g : (rules.block a N ⟨i, 1⟩ (Ten.second (S.block (i + 1))) z t).2 ↔ (z t).2 ∨ N.clamps.any (· ≤ t) ∧ ((S.block (i + 1)).inner.Halved ((S.block (i + 1)).code.bits + 3) (middle S G w u i t) ∨
          i = S.layers.size - 1 ∧ (S.outer (i + 1)).Halved (S.code.bits + 3) (last S G w u (i + 1) t)) := by
        simp only [← two, ← (one t).1, ← n]; generalize z = z
        refine Bool.or_eq_true_iff.trans (or_congr_right (Bool.or_eq_true_iff.trans ((or_iff_right Bool.false_ne_true).trans (Bool.and_eq_true_iff.trans (and_congr_right' ?_)))))
        rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Site.mk.injEq, and_iff_left rfl, len, ← wide]
        refine or_congr (or_iff_left ?_) (and_congr_right fun e => by rw [show S.outer (i + 1) = S.outer S.layers.size by congr; omega]; rfl)
        unfold Ten.second; cases (S.block (i + 1)).router <;> exact Bool.false_ne_true
      rw [Nat.exists_lt_succ_right, Nat.exists_lt_succ_right, or_or_or_comm, ← (ih hi.le t).2]
      exact g.trans ((or_congr_left f).trans (by simp only [Marked, and_or_left, or_assoc, row]))
  refine Rules.agrees _ (fun i h => ⟨_, at' i (len ▸ h)⟩) fun l => ⟨fun v => ?_, fun i h => funext fun c => ?_, funext fun c => ?_, ?_⟩ <;> simp only [len] at *
  · refine .trans ?_ (ends_logit (S := M) plain : Ends.logit _ a .. = _); rw [show M.body.out w _ _ = _ from funext (out _ _), show row _ _ _ = _ from chunked_eq .., ← (all l _ le_rfl _).1.1, show M.inputs = _ from congrArg (·.top + 1) c₂]
    have : S.code.features * S.code.columns - 1 + 1 = S.code.features * S.code.columns ∧ Ints.columns S.code Dims.width = S.code.columns := ⟨Ints.inputs_eq _, Ints.columns_eq _⟩
    generalize rules.before a N l _ _ = s; show N.logit a (S.code.features * Ints.columns S.code a.width) (fun k => Ints.feature S.code a.width ((Ints.normed _ a.width _ s.1).code · / 8) (k / Ints.columns S.code a.width) (k % Ints.columns S.code a.width)) v = _
    simp only [wide, Ints.feature, this]; rfl
  · rw [show M.body.probed w _ _ _ _ = _ from probed .., show row _ _ _ = _ from chunked_eq .., ← (all l i h.le _).1.1]; simp only [rules, Ints.rules, wide]; rfl
  · rw [show M.body.probed w _ _ _ _ = _ from probed .., show row _ _ _ = _ from chunked_eq .., ← (all l _ le_rfl _).1.1]; simp only [rules, Ints.rules, wide]; rfl
  · rw [(all l _ le_rfl _).2]; simp only [on]; refine or_congr_left ?_; simp only [Model.Capped, show M.body = B from rfl, capped, c₃]
    exact ⟨fun ⟨j, h, k⟩ => ⟨j + 1, by omega, by simpa⟩, fun ⟨j, h, k⟩ => by cases j; exacts [absurd rfl k, ⟨_, by omega, k⟩]⟩
end Joined
end KL.Says
