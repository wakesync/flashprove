-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysFloats.lean: the format bfloat16_exact, and the framed function as the meaning of a program. -/
import KL.SaysKit
import KL.SaysTurns
set_option exponentiation.threshold 900
namespace KL.Says.Floats
open Finset Bf16
open StatementLanguage hiding Model Layer
open Spec (Tensors)
open Nemotron (each)
/-- The row before a block, and its norm. -/
structure Input where
  (x normed : ℕ → ℚ)
section
variable (width : ℕ) (w : Layer)
/-- A norm's two numbers: what divides the squares, and that times epsilon. -/
def held (numbers : List ℕ → ℚ) (k : ℕ) : ℚ := ∑ i ∈ range 4, numbers [k, i]
/-- **A norm without a count divides by the width**, and all such norms have one epsilon, the last norm's. A norm with a count reads its own numbers, which needn't be whole. -/
def divisor (rule : Norm) (own last : List ℕ → ℚ) : ℚ × ℚ := if rule.bind (·.count) = none then (width, held last 1) else (held own 0, held own 1)
def normed (under : ℚ × ℚ) (gain : List ℕ → ℚ) (x : ℕ → ℚ) : Input := ⟨x, fun d => x d * inverseRoot under.1 (∑ d ∈ range width, x d * x d + under.2) * gain [d]⟩
/-- Scores count octaves, times 8. -/
def attention (A : Attention) (X : ℕ → Input) (t d : ℕ) : ℚ :=
  let sum key j g c := line width (X j).normed (w key) [g, c]; let turn key j g c := nearest (turned (w ("turn_" ++ key)) j (sum key j g) c)
  let group h := (A.grouping.group A.heads A.keyHeads h).getD 0; let score h j := ∑ c ∈ range A.size, turn "q" t h c * turn "k" j (group h) c
  let top (f : ℕ → ℚ) := (range (t + 1)).sup' nonempty_range_add_one f
  let weight h j := decay (8 * ⌈top (score h · / 8) / 8⌉ - score h j / 8)
  let mean h : ℚ := ⌊2 ^ 38 / ∑ j ∈ range (t + 1), weight h j⌋ / 2 ^ 38
  ∑ h ∈ range A.heads, line A.size (fun c => nearest (mean h * ∑ j ∈ range (t + 1), weight h j * nearest (sum "v" j (group h) c))) (w "o") [d, h]
def neuron (gate up : ℚ) : ℚ := nearest (Bf16.silu gate * up)
def dense (n : Neurons) (X : Input) (d : ℕ) : ℚ := line n.count (fun k => neuron (line width X.normed (w "gate") [k]) (line width X.normed (w "up") [k])) (w "down") [d]
def experts (E : Experts) (X : Input) (d : ℕ) : ℚ :=
  let logit e := line width X.normed (w "router") [e]; let best := (List.range E.router.experts).findIdx fun e => ∀ e' < E.router.experts, logit e' ≤ logit e
  let share := if E.router.divisor = .chosen then 1 else sigmoid (logit best); let sum key k := ∑ c ∈ range width, X.normed c * share * w key [best, c, k]
  ∑ k ∈ range E.expert.count, neuron (sum "routed_gate" k) (sum "routed_up" k) * w "routed_down" [best, k, d]
end
def norm (count : Option ℕ := none) : NormRule := { epsilon := .weight, count }
def block (parts : List Operation) (count : Option ℕ := none) : Block := { before := norm count, parts := parts.map ({ operation := · }) }
/-- The committed count, rounded up. -/
def countOf (numbers : List ℕ → ℚ) : Option ℕ := some ⌈held numbers 0⌉₊
def heads (heads keyHeads : ℕ) (grouping : Grouping) (x : Words := {}) : Attention := { heads, keyHeads, size := 128, grouping, position := x.position, scale := some x.scale, queryFactor := x.factor, mask := { span := x.span } }
def gated (count : ℕ) : Neurons := { count, curve := .silu }
def routed (experts count : ℕ) (whole : Bool) : Experts := { router := { experts, top := 1, curve := .sigmoid, divisor := if whole then .chosen else .one }, expert := gated count, weightOnInput := true }
/-- All turns and factors lie in the tables, and a chunk as long as the context hides nothing. -/
def takes (context : ℕ) : List (List Operation) → Bool
  | [[.attention A], .dense n :: more] => ((A = heads A.heads A.keyHeads A.grouping (.of A) ∧ (Words.of A).near context) ∧ ∀ h < A.heads, (A.grouping.group A.heads A.keyHeads h).isSome) ∧ n = gated n.count ∧
    more.length ≤ 1 ∧ more.all fun | .experts E => E = routed E.router.experts E.expert.count (E.router.divisor = .chosen) | _ => false
  | _ => false
def shape (vocabulary width context : ℕ) (layers : List (List Block)) (count : Option ℕ := none) : Architecture := { vocabulary, width, context, answerable := .marked, layers, finalNorm := norm count }
def plain (a : Architecture) : Bool := a = shape a.vocabulary a.width a.context a.layers (a.finalNorm.bind (·.count)) ∧ ∀ layer ∈ a.layers, ∀ b ∈ layer, b = block (b.parts.map Part.operation) (b.before.bind (·.count))
def supports (a : Architecture) : Bool := plain a ∧ ∀ layer ∈ a.layers, takes a.context (layer.map (·.parts.map Part.operation))
/-- Layer 0 also has the ends' numbers. Logits count 2 ^ -10, and probes 2 ^ -32. -/
def rules : Rules where
  Numbers := ℕ → Layer
  Stream := ℕ → ℚ
  Input := Input
  Branch := ℕ → ℚ
  supports := supports
  embed a N token c := if token < a.vocabulary then N 0 "embedding/lines" [token, c] else 0
  enter a N site b := let k := if site.block = 0 then "1" else "2"; normed a.width (divisor a.width b.before (N site.layer ("numbers" ++ k)) (N 0 "last/numbers")) (N site.layer ("gain" ++ k))
  part a N site _ o X t := let w := N site.layer; match o with
    | .attention A => attention a.width w A X t | .dense n => dense a.width w n (X t) | .experts E => experts a.width w E (X t) | _ => 0
  leave _ _ _ _ X y d := nearest (X.x d + (y.map (· d)).sum)
  raises _ _ _ _ _ := false
  finish a N := normed a.width (divisor a.width a.finalNorm (N 0 "last/numbers") (N 0 "last/numbers")) (N 0 "last/gain")
  logit a N X v := let s := line a.width X.normed (N 0 "head/lines") [v]; let u := 2 ^ 272 * N 0 "head/unused" [v]; (⌈2 ^ 10 * (s - u)⌉ : ℤ)
  probed X c := 2 ^ 32 * X.normed c
  marked N v := N 0 "head/unused" [v] = 0

/-! ## The frame -/
variable (Z : Frame) (w : Layer)
def sourceOf (h : ℕ) : ℕ := (List.range Z.sources).findIdx (w "sources" [h, ·] = 1)
def first (i : ℕ) := block [.attention (heads Z.heads Z.sources (.listed ((List.range Z.heads).map (sourceOf Z w ·))) (.at Z w i 1))] (countOf (w "numbers1"))
def halves (i : ℕ) : List Operation := if Z.hidden i = 0 then [.dense (gated Z.neurons), .experts (routed Z.experts Z.neurons (w "dense" [0, 0] = 1))] else [.dense (gated (Z.hidden i))]
def second (i : ℕ) := block (halves Z w i) (countOf (w "numbers2"))
def program (X : Whole) (T : Tensors) : Architecture := shape X.ends.vocabulary X.Z.width X.Z.turns ((List.range X.Z.layers).map fun i => [first X.Z (numbers T i) i, second X.Z (numbers T i) i]) (countOf (numbers T 0 "last/numbers"))
theorem sigmoid_one {x : ℚ} (h : |x| ≤ 2 ^ 270) : sigmoid (x + 2 ^ 271) = 1 := by
  obtain ⟨l, e⟩ := List.head?_eq_some_iff.1 (show sigmoidSteps.reverse.head? = some (6537216, 16256) by decide +kernel)
  rw [sigmoid, e, List.find?_cons_of_pos (by have := abs_le.1 h; simp; linarith)]; norm_num [coded]
variable {X : Whole} {T : Tensors} (F : X.Format T) (ok : X.Z.ok X.B ∧ X.Z.sources < 2 ^ 100) {i : ℕ} (hi : i < X.Z.layers)
include F ok hi
theorem source_eq {h} (hh : h < X.Z.heads) : sourceOf X.Z (numbers T i) h < X.Z.sources ∧ source X.Z (numbers T i) h = (· (sourceOf X.Z (numbers T i) h)) := by
  obtain ⟨g, lt, k⟩ := F.sources hi ⟨ok.1.2.2.2.2.1, ok.2⟩ hh
  obtain rfl : sourceOf X.Z (numbers T i) h = g := (List.findIdx_eq (by simpa)).2 ⟨by simp [k g lt], fun j m => by simp [k j (m.trans lt), m.ne]⟩
  exact ⟨lt, funext fun a => (sum_congr rfl fun j m => by rw [k j (mem_range.1 m)]).trans (by simp [lt])⟩
theorem whole (x) (hk : X.Z.hidden i = 0) : let w := numbers T i; w "dense" [0, 0] = 0 ∨ w "dense" [0, 0] = 1 ∧ |logit X.Z w x (chosen X.Z w x)| ≤ 2 ^ 270 := by
  have U : Spec.Among.Holds ⟨i, "dense", each [number, piece], 0, 1, 0⟩ T := F.layer hi (s := ("dense", _)) (by simp [shapes, each, hk])
  obtain ⟨-, W, -, rfl, -⟩ := id F
  obtain ⟨d, a, b, -⟩ := counted_val U ok_zero (by simp)
  simp at a b
  refine (show d = 0 ∨ d = 1 by omega).imp (by simp +contextual [a]) fun k => ⟨by simp [a, k], ?_⟩
  have n := F.norms ok.1.2.1 (.inl ⟨hi, .inr rfl⟩); have := ok.1.1; have : (X.Z.width : ℚ) ≤ 2 ^ 14 := by exact_mod_cast ok.1.2.1.le
  obtain ⟨e, m, top⟩ := exists_max_image _ (logit X.Z (numbers W.weights i) x) (nonempty_range_iff.2 ok.1.2.2.2.2.2.2.2.1.ne')
  have c : chosen X.Z (numbers W.weights i) x < X.Z.experts := by simpa [chosen] using List.findIdx_lt_length_of_exists (xs := List.range X.Z.experts) ⟨e, by simpa using m, by simpa using top⟩
  refine (normed_le (A := 2 ^ 128 * 2 ^ 128) ⟨zero_le_one.trans n.1, n.2.1.trans (by norm_cast; omega), le_trans (by positivity) n.2.2.1⟩ (by positivity) fun d hd => ?_).trans (by linarith)
  have o := (ok_zero.update (v := X.Z.expert) (Nat.le_sub_one_of_lt c)).update (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
  have a := (F.layer hi (.tail _ (.head _))).number o; have b := (F.layer hi (s := ("router", each [X.Z.expert, X.Z.d])) (by simp [shapes, hk])).number o
  simp [Whole.among] at a b
  rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_nonneg _) (by positivity)
variable {s : ℕ → (ℕ → ℚ) × Bool} {t : ℕ}
theorem first_eq : (rules.block (program X T) (numbers T) ⟨i, 0⟩ (first X.Z (numbers T i) i) s t).1 = middle X.Z (numbers T i) (s · |>.1) t := funext fun d => by
  have g (h) (m : h ∈ range X.Z.heads) : (Grouping.group (.listed ((List.range X.Z.heads).map (sourceOf X.Z (numbers T i) ·))) X.Z.heads X.Z.sources h).getD 0 = sourceOf X.Z (numbers T i) h := by simp [Grouping.group, mem_range.1 m]
  simp only [Rules.block, rules, first, block, List.map, List.zipIdx, List.sum_cons, List.sum_nil, add_zero, if_true, attention, heads]
  rw [sum_congr rfl fun h m => by rw [g h m]]
  refine congrArg (nearest <| _ + ·) (sum_congr rfl fun h m => ?_); unfold Bf16.mixed Bf16.mean Bf16.weight Bf16.reference Bf16.score; rw [(source_eq F ok hi (mem_range.1 m)).2]; rfl
omit F ok hi in
theorem adds {a : Architecture} {N : ℕ → Layer} {Z : Frame} (e : a.width = Z.width) (k : Z.hidden i = 0 → let w := N i; w "dense" [0, 0] = 0 ∨ w "dense" [0, 0] = 1 ∧ |logit Z w (s t).1 (chosen Z w (s t).1)| ≤ 2 ^ 270) :
    (rules.block a N ⟨i, 1⟩ (second Z (N i) i) s t).1 = finished Z (N i) (s t).1 i := funext fun d => by
  unfold second halves finished; split_ifs with z <;> simp only [Rules.block, rules, block, List.map, List.zipIdx, List.sum_cons, List.sum_nil, add_zero, e, one_ne_zero, if_false]; swap; · rfl
  replace k := k z; generalize N i = w, (s t).1 = x at *
  have u : share Z w x = if w "dense" [0, 0] = 1 then 1 else sigmoid (logit Z w x (chosen Z w x)) := by
    rw [share]; rcases k with k | ⟨k, b⟩ <;> rw [k]; exacts [by simp, by simpa using sigmoid_one b]
  simp only [added, Bf16.routed, routedSum, u, add_assoc]; by_cases c : w "dense" [0, 0] = 1 <;> simp only [c, if_true, if_false, decide_true, decide_false] <;> rfl
omit hi in
theorem means : Agrees (rules.meaning (program X T) (numbers T)) X.Z.width (X.logits T) (fun l i c => 2 ^ 32 * X.seen T l i c) fun _ => False := by
  have len : (program X T).layers.length = X.Z.layers := by simp [program, shape]
  have all (l i) (h : i ≤ X.Z.layers) (t) : rules.before (program X T) (numbers T) l i t = (stream X.Z (numbers T) (fun t => X.looked T (l.getD t 0)) i t, false) := by
    induction i generalizing t with
    | zero => rfl
    | succ i ih =>
      rw [Rules.before, show (program X T).layers.getD i [] = _ from layer_at h, funext (ih (by omega))]
      exact Prod.ext ((adds rfl (whole F ok h _)).trans (by rw [first_eq F ok h]; rfl)) rfl
  refine Rules.agrees (a := program X T) (fun i => first X.Z (numbers T i) i) (fun i h => ⟨_, layer_at (len ▸ h)⟩) fun l => ⟨fun v => ?_, fun i h => ?_, ?_, ?_⟩ <;> simp only [len] at * <;> rw [all l _ (by omega)]
  on_goal 4 => simp
  all_goals (try unfold Whole.logits); unfold Whole.seen; simp only [if_false, if_true, probed, lt_irrefl, *]; rfl
end KL.Says.Floats
