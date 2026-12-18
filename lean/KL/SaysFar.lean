-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysFar.lean: the format bfloat16_far, and the far function as the meaning of a program. -/
import KL.SaysNearEnds
import KL.Bf16Errors
set_option exponentiation.threshold 900
namespace KL.Says.Remote
open Finset Bf16
open StatementLanguage hiding Model Layer
open Floats (Input block second)
open Spec (Tensors)
open Nemotron (each)
/-- Scores count 2 ^ -15 octaves. A layer turns by its tables from the start of the chunk on. One that sees all keys has the scale 8 log2 e / sqrt 128 to 16 bits and its factors on late queries to 16 bits. An idle head reads zeros. -/
def attention (width : ℕ) (w : Layer) (A : Attention) (X : ℕ → Input) (t d : ℕ) : ℚ :=
  let sum key j g c := line width (X j).normed (w key) [g, c]; let turn key (scale : ℚ) j g : ℕ → ℚ := match A.mask.span with | .chunk n => Bf16.turned (w ("turn_" ++ key)) (j % n) (sum key j g) | _ => (scale * sum key j g ·)
  let heat : ℚ := A.queryFactor.elim 1 fun f => heatOf f (min ((t + f.offset) / f.step) 16) / 2 ^ 16
  let read h (a : ℕ → ℚ) := (A.grouping.group A.heads A.keyHeads h).elim 0 a; let keys := (range (t + 1)).filter (A.mask.sees t ·)
  let score h j := ∑ c ∈ range A.size, Far.near (nearest (heat * turn "q" (66856 / 2 ^ 16) t h c) * read h (nearest <| turn "k" 1 j · c) / 8 * 2 ^ 15)
  let weight h j := Far.decay (Far.cellOf (Far.least keys t (score h)) (score h j))
  ∑ h ∈ range A.heads, line A.size (fun c => nearest (⌊2 ^ 24 / ∑ j ∈ keys, weight h j⌋ / 2 ^ 24 * ∑ j ∈ keys, weight h j * read h (nearest <| sum "v" j · c))) (w "o") [d, h]
/-- A layer sees all earlier keys with a factor on late queries by chunk or none, or turns within its chunk. -/
def takes (chunk : ℕ) : List (List Operation) → Bool
  | [[.attention A], more] => let x := Words.of A
    (A = Floats.heads A.heads A.keyHeads A.grouping x ∧ (x = .far x.factor ∧ heated x.factor ∧ Fix.plainWords .none x.factor ∧ x.factor.all (fun f => f.step = chunk ∧ f.offset = 1) ∨ x.span = .chunk chunk ∧ x.factor = none ∧ x.near chunk)) ∧ Floats.takes 0 [[.attention (Floats.heads 0 0 .even)], more]
  | _ => false
def supports (a : Architecture) : Bool := Floats.plain a ∧ ∀ layer ∈ a.layers, takes (a.context / 16) (layer.map (·.parts.map Part.operation))
/-- All else is as in bfloat16_exact. -/
def rules : Rules := { Floats.rules with supports, part a N site k o X t := match o with | .attention A => attention a.width (N site.layer) A X t | o => Floats.rules.part a N site k o X t }
/-- A weight is within 1 / 500 of its size. -/
def Decays : Prop := ∀ y : ℤ, y < 168 * 256 → ∀ x : ℝ, y ≤ 256 * x ∧ 256 * x < y + 1 → 0.998 ≤ Far.decay y * (2 : ℝ) ^ x ∧ Far.decay y * (2 : ℝ) ^ x ≤ 1.002
open Real in
theorem decays : Decays := fun y lt x ⟨a, b⟩ => by
  obtain ⟨m, f⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg y (b := 256) (by simp))
  have p := (show ∀ m < 256, 998 ^ 256 * 4096 ^ 256 ≤ Far.curve.getD m 0 ^ 256 * 2 ^ m * 1000 ^ 256 ∧ Far.curve.getD m 0 ^ 256 * 2 ^ (m + 1) * 1000 ^ 256 ≤ 1002 ^ 256 * 4096 ^ 256 by decide +kernel) m (by omega)
  rw [Far.decay, if_pos lt, f, Int.toNat_natCast]; rw [show y = 256 * (y / 256) + m by omega] at a b; generalize y / 256 = q, Far.curve.getD m 0 = s at *
  have e : ((s * 2 ^ (-12 - q) : ℚ) : ℝ) * 2 ^ x = s / 4096 * 2 ^ (x - q) := by rw [rpow_sub two_pos, rpow_intCast]; push_cast; rw [zpow_sub₀ two_ne_zero]; ring
  have up {u v : ℝ} (h : u ≤ v) : s / 4096 * (2 : ℝ) ^ u ≤ s / 4096 * 2 ^ v := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one_le_two h) (by positivity)
  push_cast at a b
  refine e ▸ ⟨le_trans (le_of_pow_le_pow_left₀ (n := 256) (by simp) (by positivity) ?_) (up (show m / 256 ≤ x - q by linarith)),
    (up (show x - q ≤ (m + 1 : ℕ) / 256 by push_cast; linarith)).trans (le_of_pow_le_pow_left₀ (n := 256) (by simp) (by norm_num) ?_)⟩ <;> rw [root_pow]
  · rw [show (0.998 : ℝ) = 998 / 1000 by norm_num, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast p.1
  · rw [show (1.002 : ℝ) = 1002 / 1000 by norm_num, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast p.2
/-- The factors on late queries are their words' numbers, to 16 bits. -/
def Heats : Prop := ∀ q, heated q → ∀ k ≤ 16, (heatOf q k / 2 ^ 16 : ℚ) = Fix.rounded (heatTerm q k).val
/-- The scale without turns is 8 log2 e / sqrt 128, to 16 bits. -/
def Scaled : Prop := |66856 - 2 ^ 16 * (8 / Real.log 2 / √128)| ≤ 1
open Real in
theorem scaled : Scaled := by
  have a := log_two_gt_d9; have b := log_two_lt_d9; have c : 11.3137 ≤ √128 := le_sqrt_of_sq_le (by norm_num); have d : √128 ≤ 11.31371 := sqrt_le_iff.2 (by norm_num)
  rw [Scaled, div_div, ← mul_div_assoc, abs_le, neg_le_sub_iff_le_add, sub_le_comm, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]; constructor <;> nlinarith

/-! ## The frame -/
variable (Z : Frame) (w : Layer)
def sourceOf (h : ℕ) : Option ℕ := (List.range Z.sources).find? (w "heard" [h, ·] = 1)
def first (i : ℕ) := block [.attention (Floats.heads Z.heads Z.sources (.listed ((List.range Z.heads).map (sourceOf Z w))) (.at Z w i 1))] (Floats.countOf (w "numbers1"))
def program (X : Far.Whole) (T : Tensors) : Architecture := Floats.shape X.ends.vocabulary X.Z.width (16 * X.Z.turns) ((List.range X.Z.layers).map fun i => [first X.Z (numbers T i) i, second X.Z (numbers T i) i]) (Floats.countOf (numbers T 0 "last/numbers"))
variable {X : Far.Whole} {T : Tensors} (F : X.Format T) (ok : X.ok) {i : ℕ} (hi : i < X.Z.layers)
include F ok hi
theorem source_eq {h} (hh : h < X.Z.heads) : Far.source X.Z (numbers T i) h = (sourceOf X.Z (numbers T i) h).elim 0 := by
  obtain k | ⟨g, lt, k⟩ := F.sources ok.2.1 hi hh
  · rw [show sourceOf .. = none from List.find?_eq_none.2 fun j m => by simp [k j (List.mem_range.1 m)]]; exact funext fun a => sum_eq_zero fun j m => by simp [k j (mem_range.1 m)]
  rw [show sourceOf .. = some g from List.find?_range_eq_some.2 ⟨by simp [k g lt], by simpa, fun j m => by simp [k j (m.trans lt), m.ne]⟩]
  exact funext fun a => (sum_congr rfl fun j m => by rw [k j (mem_range.1 m)]).trans (by simp [lt])
theorem whole (x) : X.Z.hidden i = 0 → let w := numbers T i; w "dense" [0, 0] = 0 ∨ w "dense" [0, 0] = 1 ∧ |logit X.Z w x (chosen X.Z w x)| ≤ 2 ^ 270 :=
  Floats.whole (X := X.near) F ⟨ok.2.1.1, ok.2.1.2.2.2.1.trans_lt (by norm_num)⟩ hi x
variable {s : ℕ → (ℕ → ℚ) × Bool} {t : ℕ}
theorem first_eq (plain : X.Z.factors = [none]) : (rules.block (program X T) (numbers T) ⟨i, 0⟩ (first X.Z (numbers T i) i) s t).1 = Far.middle X.Z X.Z.turns (numbers T i) (s · |>.1) t := funext fun d => by
  have g (h) (m : h ∈ range X.Z.heads) : (Grouping.group (.listed ((List.range X.Z.heads).map (sourceOf X.Z (numbers T i)))) X.Z.heads X.Z.sources h).elim 0 = Far.source X.Z (numbers T i) h := by
    simp [Grouping.group, mem_range.1 m, source_eq F ok hi]
  have k : (range (t + 1)).filter (Mask.sees { span := if decide (numbers T i "far" [0, 0] = 1) then .all else .chunk X.Z.turns } t ·) = Far.seen X.Z.turns (numbers T i) t := by
    have := Nat.div_add_mod' t X.Z.turns
    ext j; by_cases z : numbers T i "far" [0, 0] = 1 <;> simp [Far.seen, Mask.sees, Span.sees, z] <;> omega
  simp only [Rules.block, rules, Floats.rules, first, block, List.map, List.zipIdx, List.sum_cons, List.sum_nil, add_zero, if_true]
  obtain ⟨far, hot, still⟩ := F.pinned hi ok.bound
  have some : 0 < X.Z.turns := ok.2.1.2.2.1 ▸ ok.2.2.1.rows_pos
  replace hot : Far.heat X.Z.turns (numbers T i) t = _ := hot _ (min_le_right ..)
  unfold Far.middle Far.mixed Far.mean Far.weight Far.reference Far.score Far.query Far.key
  obtain ⟨z, x⟩ | ⟨z, x, y⟩ := Words.at_far (numbers T i) ok.bound plain i <;> rw [show X.near.Z = X.Z from rfl] at far hot still; swap
  · simp only [far, z, if_false, decide_false, Bool.false_eq_true] at k hot
    simp only [attention, Floats.heads, x, y, k, hot, one_mul, Option.elim_none]; rw [sum_congr rfl fun h m => by rw [g h m]]; rfl
  replace z := eq_true z; simp only [far, z, if_true, decide_true] at k hot
  have l : (X.Z.late 1).elim (1 : ℚ) (fun f => heatOf f (min ((t + f.offset) / f.step) 16) / 2 ^ 16) = X.Z.heat (min ((t + 1) / X.Z.turns) 16) / 2 ^ 16 := by
    show _ = (heatOf (X.Z.late 1) _ / _ : ℚ); unfold Frame.late; split; exacts [by rw [heat_one (.inl rfl)]; norm_num, rfl]
  simp only [attention, Floats.heads, x, Words.far, k, hot, l]; rw [sum_congr rfl fun h m => by rw [g h m]]
  have u (j c) (m : c ∈ range 128) := forall_and.1 (still (of_eq_true z) (j % X.Z.turns) (Nat.mod_lt j some) c (mem_range.1 m))
  have v j c m := (u j c m).2; replace u j c m := (u j c m).1
  simp +contextual only [u, v, one_mul]; rfl
theorem second_eq : (rules.block (program X T) (numbers T) ⟨i, 1⟩ (second X.Z (numbers T i) i) s t).1 = finished X.Z (numbers T i) (s t).1 i :=
  .trans (by unfold Floats.second Floats.halves; split <;> rfl) (Floats.adds (a := program X T) (Z := X.Z) rfl (whole F ok hi _))
omit hi
variable (plain : X.Z.factors = [none])
include plain
theorem means : Agrees (rules.meaning (program X T) (numbers T)) X.Z.width (X.logits T) (fun l i c => 2 ^ 32 * X.seen T l i c) fun _ => False := by
  have len : (program X T).layers.length = X.Z.layers := by simp [program, Floats.shape]
  have all (l i) (h : i ≤ X.Z.layers) (t) : rules.before (program X T) (numbers T) l i t = (Far.stream X.Z X.Z.turns (numbers T) (fun t => X.near.looked T (l.getD t 0)) i t, false) := by
    induction i generalizing t with
    | zero => rfl
    | succ i ih =>
      rw [Rules.before, show (program X T).layers.getD i [] = _ from layer_at h, funext (ih (by omega))]
      exact Prod.ext ((second_eq F ok h).trans (by rw [first_eq F ok h plain]; rfl)) rfl
  refine Rules.agrees (a := program X T) (fun i => first X.Z (numbers T i) i) (fun i h => ⟨_, layer_at (len ▸ h)⟩) fun l => ⟨fun v => ?_, fun i h => ?_, ?_, ?_⟩ <;> simp only [len] at * <;> rw [all l _ (by omega)]
  on_goal 4 => simp
  all_goals (try unfold Far.Whole.logits Far.Whole.logitsOf); unfold Far.Whole.seen; simp only [if_false, if_true, Far.probed, lt_irrefl, *]; rfl
theorem barred (rows) : Barred (rules.meaning (program X T) (numbers T)) rows := by
  have ans (v) : (rules.meaning (program X T) (numbers T)).answerable v ↔ v < X.S.lines ∧ numbers T 0 "head/unused" [v] = 0 := by
    simp [Rules.meaning, NumberFormat.meaning, program, Floats.shape, rules, Floats.rules]; exact fun _ => .rfl
  refine ⟨fun e => (ans 0).2 ⟨e, F.unused.1⟩, fun l _ y hy no v yes => ?_⟩
  rw [ans] at no yes; rw [(means F ok plain).logit, (means F ok plain).logit]
  have a := abs_le.1 (F.head ok l hy); have b := abs_le.1 (F.head ok l yes.1)
  simp only [Far.Whole.logits, Far.Whole.logitsOf, yes.2, ((F.unused.2 y hy).resolve_left fun c => no ⟨hy, c⟩).1]
  generalize line _ _ _ [y] = s, line _ _ _ [v] = s' at *
  linarith [Int.ceil_lt_add_one (2 ^ 10 * (s - 2 ^ 272 * 1)), Int.le_ceil (2 ^ 10 * (s' - 2 ^ 272 * 0)), a.2, b.1]
end KL.Says.Remote
