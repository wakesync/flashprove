-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysBlend.lean: bfloat16_exact with state space and several experts, and the model that the frame with all kinds holds. -/
import KL.SaysStrict
import KL.SaysHybrid
import KL.MixLine
set_option exponentiation.threshold 900
namespace KL.Says.Blend
open Finset Bf16 Floats
open StatementLanguage hiding Model Layer
open Spec (Tensors)
open Mix (Sizes)
def scan (heads groups : ℕ) : StateSpace := { heads, size := 64, groups, state := 128, taps := 4, norm := norm }
def mixes (context : ℕ) : List Operation → Bool | [.stateSpace s] => s = scan s.heads s.groups | l => Floats.takes context [l, [.dense (gated 0)]]
def picked : List Operation → Bool | [.dense n, .experts E] => n = Hybrid.squared n.count ∧ E = Hybrid.routed E.router.experts E.router.top E.expert.count (E.latent.getD 0) | _ => false
/-- State space or attention, and then gated or squared neurons, if any. -/
def takes (context : ℕ) : List (List Operation) → Bool
  | [a] => mixes context a | [a, b] => mixes context a ∧ (picked b ∨ Floats.takes 0 [[.attention (heads 0 0 .even)], b]) | _ => false
def supports (a : Architecture) : Bool := a = Floats.shape a.vocabulary a.width a.context a.layers ∧ ∀ layer ∈ a.layers, let o := layer.map (·.parts.map Part.operation); layer = o.map (block ·) ∧ takes a.context o
def wide (width : ℕ) : Frame := { layers := 0, width, heads := 0, sources := 0, neurons := 0, experts := 0, turns := 0 }
/-- A norm's numbers, with n as what divides the squares. -/
def dividing (n : ℕ) (numbers : List ℕ → ℚ) (l : List ℕ) : ℚ := if l.head? = some 0 then (if l = [0, 0] then n else 0) else numbers l
/-- The numbers under the program's words: the blocks' norms are the last norm, the norm in state space divides by the size of a group, and all picks count. -/
def worded (width group : ℕ) (last : List ℕ → ℚ) (w : Layer) : Layer := fun key =>
  if key = "numbers1" ∨ key = "numbers2" then dividing width last else if key = "scan_numbers" then dividing group (w key) else if key = "live" then 1 else w key
/-- State space and squared neurons are as MixScanF and MixExperts say: steps, decays and scores by pieces, decays in windows, squares with a floor and a clamp. The program's words name neither the gains of latent rows and squared neurons, which stand in place of the block's, nor the epsilon of the norm in state space. All experts of a layer have one gain. -/
def part : Floats.Parts := fun a N site _ o X t => let w := N site.layer; let v group := worded a.width group (N 0 "last/numbers") w; match o with
  | .stateSpace s => Mix.Scan.output ⟨s.heads, s.groups⟩ (wide a.width) (v (s.heads / s.groups * 64)) (X · |>.x) t
  | .attention A => attention a.width w A X t
  | .dense n => if n.gated then dense a.width w n (X t) else Mix.Experts.added ⟨0, 0, 0, 0, n.count⟩ (wide a.width) (v 0) (X t).x
  | .experts E => E.latent.elim (experts a.width w E (X t)) fun l => Mix.Experts.added ⟨E.router.experts, E.router.top, l, E.expert.count, 0⟩ (wide a.width) (v 0) (X t).x
  | _ => 0
abbrev rules : Rules := withParts supports part

/-! ## The frame -/
variable (X : Whole) (S : Sizes) (w : Tensors)
/-- Block k of layer i has the kind of the exact function. -/
def usual (i k : ℕ) : Prop := Bf16.numbers w 0 "all/tenants" [2 * i + k] = 1
instance {i k} : Decidable (usual w i k) := inferInstanceAs (Decidable (_ = _))
/-- **The model's numbers.** An idle head has no lines in the output map. -/
def numbers (i : ℕ) : Layer := fun key l => let k := Strict.keyHeads X w
  if key = "o" ∧ Bf16.numbers w i "awake" [Strict.place k (X.Z.heads / k) (l.getD 1 0)] ≠ 1 then 0 else Strict.numbers X w i key l
def parts (i k : ℕ) : List Operation := if usual w i k then Strict.parts X w false i k else if k = 0 then [.stateSpace (scan S.heads S.groups)]
  else [.dense (Hybrid.squared S.shared), .experts (Hybrid.routed S.pool (S.experts.count (Bf16.numbers w i)) S.picked S.latent)]
/-- **The model's program.** -/
def program : Architecture := Floats.shape X.ends.vocabulary (Strict.width X w) X.Z.turns ((List.range X.Z.layers).map fun i => block (parts X S w i 0) :: if X.Z.hasGated i ∨ X.Z.hasMany i then [block (parts X S w i 1)] else [])
/-- The bits name kinds that the frame has, and a layer without a second block adds nothing there. -/
def Named (i : ℕ) : Prop := (if usual w i 0 then X.Z.hasHeads i else X.Z.hasScan i) ∧
  if X.Z.hasGated i ∨ X.Z.hasMany i then (if usual w i 1 then X.Z.hasGated i else X.Z.hasMany i) = true else ∀ x d, Mix.gatedSum X.Z (Bf16.numbers w i) x d + S.experts.added X.Z (Bf16.numbers w i) x d = 0
/-- What the format gives beside the exact function's: one kind in a block has no weights, nothing adds to the stream past the width, the norm in state space has its count, and some picks are live. -/
structure Housed (i : ℕ) (N : Layer) : Prop where
  mixer : if usual w i 0 then ∀ g < S.groups, ∀ c < S.heads / S.groups * 64, ∀ d < X.Z.width, N "scan_z" [g, c, d] = 0 else ∀ h < X.Z.heads, N "awake" [h] = 0
  half : ∀ d < X.Z.width, if usual w i 1 then (∀ n < S.shared, N "shared_up" [n, d] = 0) ∧ ∀ e < S.pool, ∀ l < S.latent, ∀ n < S.picked, N "picked_up" [e, l, n] = 0
    else ∀ n < X.Z.neurons, N "gate" [n, d] = 0 ∧ ∀ e < X.Z.experts, N "routed_gate" [e, d, n] = 0
  narrow : ∀ d, Strict.width X w ≤ d → d < X.Z.width → (∀ g < S.groups, ∀ c < S.heads / S.groups * 64, N "scan_out" [d, g, c] = 0) ∧ (∀ l < S.latent, N "latent_out" [d, l] = 0) ∧ ∀ n < S.shared, N "shared_down" [d, n] = 0
  count : held (N "scan_numbers") 0 = (S.heads / S.groups * 64 : ℕ)
  picks : 0 < S.experts.count N ∧ S.experts.count N ≤ S.chosen
  whole : X.Z.hidden i = 0
  named : Named X S w i
def seen (l : List ℕ) (i : ℕ) : ℕ → ℚ := (S.plan X.Z).probed (Bf16.numbers w) (fun t => X.looked w (l.getD t 0)) i (l.length - 1)
variable {X S w}
theorem held_dividing {n x} : held (dividing n x) 0 = n ∧ held (dividing n x) 1 = held x 1 := by simp [held, dividing, sum_range_succ]
theorem normed_eq (Z : Frame) (own gain x) : Bf16.normed Z own gain x = (Floats.normed Z.width (held own 0, held own 1) gain x).normed := rfl
theorem cut_line {n} {Z : Frame} {x x' own last} (h : Cut n Z.width x x') (le : n ≤ Z.width) (k : held own 0 = n ∧ held own 1 = held last 1) (gain y l) :
    line Z.width (Bf16.normed Z own gain x) y l = line n (Bf16.normed (wide n) (dividing n last) gain x') y l := by
  rw [normed_eq, normed_eq, held_dividing.1, held_dividing.2, k.1, k.2]; exact (h.twin le _ gain).line le ..
open Mix.Scan in
/-- Step by step, which keeps a checker's work small. -/
theorem scan_congr {K : Mix.Scan} {Z Z' v v' x x'} (p : ∀ key ∈ ["scan_x", "scan_bc", "scan_step", "scan_z"], product Z v x key = product Z' v' x' key) (y : ∀ k ∈ [0, 1], held (v' "scan_numbers") k = held (v "scan_numbers") k)
    (u : ∀ key ∈ ["scan_x" ++ "_taps", "scan_x" ++ "_bias", "scan_bc" ++ "_taps", "scan_bc" ++ "_bias", "scan_bias", "scan_rate", "scan_skip", "scan_gain", "scan_out"], v' key = v key) : K.output Z v x = K.output Z' v' x' := by
  simp only [List.forall_mem_cons] at p y u; obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₈, u₉, -⟩ := u
  have c : conv Z v x "scan_x" = conv Z' v' x' "scan_x" ∧ conv Z v x "scan_bc" = conv Z' v' x' "scan_bc" := by unfold conv; rw [p.1, p.2.1, u₁, u₂, u₃, u₄]; exact ⟨rfl, rfl⟩
  have l : log Z v x = log Z' v' x' := by unfold log argument; rw [p.2.2.1, u₅]
  have k : walked Z v x = walked Z' v' x' := by unfold walked rate; rw [l, u₆]
  have d : depth Z v x = depth Z' v' x' := by unfold depth; rw [k]
  have h : height Z v x = height Z' v' x' := by unfold height; rw [l, d]
  have u : Mix.Scan.full Z v x = Mix.Scan.full Z' v' x' := by unfold Mix.Scan.full; rw [c.2]
  have f : floor Z v x = floor Z' v' x' := by unfold floor; rw [u]
  have g : floored Z v x = floored Z' v' x' := by unfold Mix.Scan.floored; rw [u, f]
  have s : scanned Z v x = scanned Z' v' x' := by unfold scanned asked paired entry; rw [c.1, k, d, h, f, g, u₇]
  unfold output passed; simp only [normed_eq]; rw [p.2.2.2.1, s, u₈, u₉, y.1, y.2.1]
open Mix.Experts in
theorem parted {E : Mix.Experts} {Z : Frame} {n v x x'} {v' : Layer} (p : ∀ gain y l, line Z.width (Bf16.normed Z (v "numbers2") gain x) y l = line n (Bf16.normed (wide n) (v' "numbers2") gain x') y l) (y : v' "live" = 1)
    (u : ∀ key ∈ ["gain2", "sorter", "bonus", "scale", "latent_gain", "latent_in", "picked_up", "picked_down", "shared_gain", "shared_up", "latent_out", "lift", "shared_down"], v' key = v key) (d) :
    E.added Z v x d = Mix.Experts.added ⟨0, 0, 0, 0, E.shared⟩ (wide n) v' x' d + Mix.Experts.added ⟨E.pool, E.count v, E.latent, E.picked, 0⟩ (wide n) v' x' d := by
  simp only [List.forall_mem_cons] at u
  have c : count ⟨E.pool, E.count v, E.latent, E.picked, 0⟩ v' = E.count v := by simp [count, y]
  have s : Mix.Experts.score (wide n) v' x' = Mix.Experts.score Z v x := by unfold Mix.Experts.score Bf16.second; simp only [u, p]; rfl
  have t : taken ⟨E.pool, E.count v, E.latent, E.picked, 0⟩ (wide n) v' x' = E.taken Z v x := by unfold taken Mix.Experts.key; simp only [c, s, u]
  have r : row (wide n) v' x' = row Z v x := by unfold row gained; simp only [u, p]; rfl
  have m : common (wide n) v' x' = common Z v x := by unfold common gained; simp only [u, p]; rfl
  have g : gathered ⟨E.pool, E.count v, E.latent, E.picked, 0⟩ (wide n) v' x' = E.gathered Z v x := by unfold gathered Mix.Experts.share Mix.Experts.factor fall rise; simp only [t, s, r, u]
  simp only [Mix.Experts.added, g, m, u, line, range_zero, sum_empty, zero_add, add_zero, mul_zero]; exact add_comm ..
theorem zeros : nearest 0 = 0 ∧ Bf16.silu 0 = 0 ∧ blunt 0 = 0 ∧ square 0 = 0 := by decide +kernel
theorem kept (i) {key} (h : key ≠ "o") : numbers X w i key = Strict.numbers X w i key := by funext l; simp [numbers, h]
theorem own (i) {key} (h : key ∉ ["q", "o", "gate", "up", "down"]) : numbers X w i key = Bf16.numbers w i key := (kept i (by rintro rfl; simp at h)).trans (Strict.kept i h)
theorem unworded (i) {n g last key} (h : key ∉ ["q", "o", "gate", "up", "down"] ∧ key ∉ ["numbers1", "numbers2", "scan_numbers", "live"]) : worded n g last (numbers X w i) key = Bf16.numbers w i key := by
  rw [← own (X := X) i h.1]; have := h.2; simp at this; simp [worded, this]
theorem chosen_lt {Z : Frame} (some : 0 < Z.experts) (v x) : chosen Z v x < Z.experts := by
  obtain ⟨e, m, top⟩ := exists_max_image _ (logit Z v x) (nonempty_range_iff.2 some.ne')
  simpa [chosen] using List.findIdx_lt_length_of_exists (xs := List.range Z.experts) ⟨e, by simpa using m, by simpa using top⟩
variable (F : X.Format w) (ok : X.Z.ok X.B ∧ X.Z.sources < 2 ^ 100) (strict : X.Z.strict = (true, true, true)) {i : ℕ} (hi : i < X.Z.layers)
include F ok strict hi
theorem attends {y x t d} (hd : d < X.Z.width) : let N := Bf16.numbers w i
    Mix.attended X.Z N x t d = attention X.Z.width (numbers X w i) (heads (Strict.heads X w) (Strict.keyHeads X w) .even y) (fun j => ⟨x j, input X.Z N x j⟩) t d := by
  intro N
  have k {key} (h : key ∈ ["k", "v", "turn_" ++ "q", "turn_" ++ "k"]) : numbers X w i key = N key := own i (by revert key; decide)
  have g : X.Z.groups := congrArg (·.1) strict
  obtain ⟨⟨one, few⟩, fit⟩ := Strict.keyHeads_fit F ok; obtain ⟨-, even⟩ := fit g
  simp only [Strict.heads, g, if_true]; generalize e : Strict.keyHeads X w = K at *
  have q (y h c) : line X.Z.width y (numbers X w i "q") [h, c] = line X.Z.width y (N "q") [Strict.place K (X.Z.heads / K) h, c] := by simp [line, numbers, Strict.numbers, g, e, N]
  have o (y h) : line 128 y (numbers X w i "o") [d, h] = line 128 (if N "awake" [Strict.place K (X.Z.heads / K) h] = 1 then y else 0) (N "o") [d, Strict.place K (X.Z.heads / K) h] := by
    split <;> rename_i c <;> simp [line, numbers, Strict.numbers, g, e, N] at c ⊢ <;> simp [c]
  have mute (y h) (z : ∀ d < X.Z.width, ∀ c < 128, N "o" [d, h, c] = 0) : line 128 y (N "o") [d, h] = 0 := sum_eq_zero fun c m => by simp [z d hd c (mem_range.1 m)]
  simp only [List.forall_mem_cons] at k
  simp only [Floats.attention, Floats.heads, k, q, o]
  refine Strict.regroup (fun h lt => (even i hi h lt).symm.imp (mute _ h) And.left) fun h lt => ?_
  obtain ⟨a, b, -⟩ := Strict.place_lt lt; generalize Strict.place K (X.Z.heads / K) h = p at *; have hp : p < X.Z.heads := a.trans_le (Nat.div_mul_le_self ..)
  obtain ⟨-, s, -⟩ | z := even i hi p hp; swap; · exact (mute _ _ z).trans (mute _ _ z).symm
  obtain ⟨j, hj, hot⟩ := F.sources hi ⟨by omega, ok.2⟩ hp
  have lt : p % K < X.Z.sources := (Nat.mod_lt _ one).trans_le few
  obtain rfl : p % K = j := by_contra fun n => by simp [hot _ lt, n] at s
  have src : source X.Z N p = (· (p % K)) := funext fun a => (sum_congr rfl fun j m => congrArg (· * a j) (hot j (mem_range.1 m))).trans (by simp [lt])
  simp only [Grouping.group, Nat.mul_div_cancel _ one, ← b, Option.getD_some]
  unfold Bf16.mixed Bf16.mean Bf16.weight Bf16.reference Bf16.score; rw [src]; rfl
variable (H : Housed X S w i (Bf16.numbers w i)) {x x' : ℕ → ℕ → ℚ} (cut : ∀ t, Cut (Strict.width X w) X.Z.width (x t) (x' t)) {t d : ℕ} (hd : d < X.Z.width)
include H cut hd
theorem mixed : let N := Bf16.numbers w i; let a := program X S w; Mix.attended X.Z N x t d + S.scan.output X.Z N x t d =
    if d < a.width then Floats.added part a (numbers X w) ⟨i, 0⟩ (parts X S w i 0) (fun j => rules.enter a (numbers X w) ⟨i, 0⟩ (block (parts X S w i 0)) (x' j)) t d else 0 := by
  intro N a
  obtain ⟨⟨-, le⟩, thin⟩ := Strict.narrow F ok (Nat.zero_lt_of_lt hi); replace thin := thin (congrArg (·.2.2) strict)
  split <;> rename_i low; swap
  · have z := (thin.layers i hi d (not_lt.1 low) hd).1; have y := (H.narrow d (not_lt.1 low) hd).1
    exact (congrArg₂ _ (sum_eq_zero fun h m => sum_eq_zero fun c m' => mul_eq_zero_of_right _ (z h (mem_range.1 m) c (mem_range.1 m'))) (sum_eq_zero fun h m => sum_eq_zero fun c m' => mul_eq_zero_of_right _ (y h (mem_range.1 m) c (mem_range.1 m')))).trans (add_zero 0)
  have norm := thin.norms i _ (.inl ⟨hi, .inl rfl⟩); have z := H.mixer; have last : numbers X w 0 "last/numbers" = _ := own 0 (by decide)
  unfold parts; split at z <;> rename_i c <;> simp only [c, if_true, if_false, Strict.parts, Floats.added, List.zipIdx, List.map, List.sum_cons, List.sum_nil, add_zero, part]
  · have y : S.scan.output X.Z N x t d = 0 := sum_eq_zero fun g m => sum_eq_zero fun c m' => by
      have : Mix.Scan.product X.Z N x "scan_z" [g, c] t = 0 := sum_eq_zero fun e k => mul_eq_zero_of_right _ (z g (mem_range.1 m) c (mem_range.1 m') e (mem_range.1 k))
      simp only [Bf16.normed, Mix.Scan.passed, this, zeros, zero_mul]
    rw [y, add_zero, attends F ok strict hi hd, if_pos (show X.Z.groups from congrArg (·.1) strict)]
    refine congrFun₂ (Twin.attention (fun j => ?_) le ..).1 ..
    have := (cut j).twin le (held (N "numbers1") 0, held (N "numbers1") 1) (N "gain1"); nth_rw 2 [show held (N "numbers1") 0 = _ from norm.1, show held (N "numbers1") 1 = _ from norm.2] at this
    simp only [Floats.rules, if_true, last, show numbers X w i ("gain" ++ "1") = N "gain1" from own i (by decide)]; exact this
  rw [show Mix.attended X.Z N x t d = 0 from sum_eq_zero fun h m => by simp [N, z h (mem_range.1 m), line], zero_add, last]
  refine congrFun₂ (scan_congr (fun key m => funext₂ fun l j => ?_) ?_ fun key m => unworded i (by revert key; decide)) t d
  · unfold Mix.Scan.product input; dsimp only; rw [unworded i (key := key) (by revert key; decide), unworded i (key := "gain1") (by decide)]; exact cut_line (cut j) le norm ..
  have : numbers X w i "scan_numbers" = _ := own i (by decide)
  simp [worded, held_dividing, this, H.count, scan]
theorem halved : let N := Bf16.numbers w i; let a := program X S w; Mix.gatedSum X.Z N (x t) d + S.experts.added X.Z N (x t) d =
    if d < a.width then Floats.added part a (numbers X w) ⟨i, 1⟩ (parts X S w i 1) (fun j => rules.enter a (numbers X w) ⟨i, 1⟩ (block (parts X S w i 1)) (x' j)) t d else 0 := by
  intro N a
  obtain ⟨⟨-, le⟩, thin⟩ := Strict.narrow F ok (Nat.zero_lt_of_lt hi); replace thin := thin (congrArg (·.2.2) strict)
  have best := chosen_lt ok.1.2.2.2.2.2.2.2.1 N (x t)
  split <;> rename_i low; swap
  · have z := (thin.layers i hi d (not_lt.1 low) hd).2.1 H.whole; have y := (H.narrow d (not_lt.1 low) hd).2
    have o {n f key} (k : ∀ l < n, N key [d, l] = 0) : line n f (N key) [d] = 0 := sum_eq_zero fun l m => mul_eq_zero_of_right _ (k l (mem_range.1 m))
    rw [Mix.gatedSum, Mix.Experts.added, o (z · · |>.1), o (n := S.experts.latent) y.1, o (n := S.experts.shared) y.2, sum_eq_zero fun l m => mul_eq_zero_of_right _ ((z l (mem_range.1 m)).2 _ best)]; simp
  have norm := thin.norms i _ (.inl ⟨hi, .inr rfl⟩); have z := H.half; have last : numbers X w 0 "last/numbers" = _ := own 0 (by decide)
  unfold parts; by_cases c : usual w i 1 <;> simp only [c, if_true, if_false, one_ne_zero] at z ⊢; swap
  · have y : Mix.gatedSum X.Z N (x t) d = 0 := (congrArg₂ _ (sum_eq_zero fun n m => mul_eq_zero_of_left (by
        rw [Bf16.neuron, show line _ _ (N "gate") [n] = 0 from sum_eq_zero fun e k => mul_eq_zero_of_right _ (z e (mem_range.1 k) n (mem_range.1 m)).1]; simp only [zeros, zero_mul]) _) (sum_eq_zero fun n m => mul_eq_zero_of_left (by
        rw [Bf16.routed, show routedSum _ _ _ "routed_gate" n = 0 from sum_eq_zero fun e k => mul_eq_zero_of_right _ ((z e (mem_range.1 k) n (mem_range.1 m)).2 _ best)]; simp only [zeros, zero_mul]) _)).trans (add_zero 0)
    rw [y, zero_add, parted (v' := worded a.width 0 (numbers X w 0 "last/numbers") (numbers X w i)) (last ▸ cut_line (cut t) le norm) (by simp [worded]) fun key m => unworded i (by revert key; decide)]
    exact congrArg _ (add_zero _).symm
  have y : S.experts.added X.Z N (x t) d = 0 := by
    have u (n) (m : n ∈ range S.experts.shared) : Mix.Experts.common X.Z N (x t) n = 0 := (congrArg square (sum_eq_zero fun e k => mul_eq_zero_of_right _ ((z e (mem_range.1 k)).1 n (mem_range.1 m)))).trans zeros.2.2.2
    have v (l) : S.experts.gathered X.Z N (x t) l = 0 := (congrArg nearest (sum_eq_zero fun e k => mul_eq_zero_of_right _ (sum_eq_zero fun n m => mul_eq_zero_of_left
      ((congrArg square (sum_eq_zero fun l j => mul_eq_zero_of_right _ ((z d hd).2 e (mem_range.1 (mem_filter.1 k).1) l (mem_range.1 j) n (mem_range.1 m)))).trans zeros.2.2.2) _))).trans zeros.1
    rw [Mix.Experts.added, line, line, sum_eq_zero fun l _ => mul_eq_zero_of_left (v l) _, sum_eq_zero fun n m => mul_eq_zero_of_left (u n m) _]; simp
  have tw := (cut t).twin le (held (N "numbers2") 0, held (N "numbers2") 1) (N "gain2"); nth_rw 2 [show held (N "numbers2") 0 = _ from norm.1, show held (N "numbers2") 1 = _ from norm.2] at tw
  have u : share X.Z N (x t) = if N "dense" [0, 0] = 1 then 1 else sigmoid (logit X.Z N (x t) (chosen X.Z N (x t))) := by
    rw [share]; rcases Floats.whole F ok hi (x t) H.whole with k | ⟨k, b⟩ <;> rw [show N "dense" [0, 0] = _ from k]; exacts [by simp, by simpa using sigmoid_one b]
  have v : let Y := Floats.normed X.Z.width (held (N "numbers2") 0, held (N "numbers2") 1) (N "gain2") (x t)
      Mix.gatedSum X.Z N (x t) d = dense X.Z.width N (gated X.Z.neurons) Y d + experts X.Z.width N (Floats.routed X.Z.experts X.Z.neurons (N "dense" [0, 0] = 1)) Y d := by
    simp only [Mix.gatedSum, Bf16.routed, routedSum, u]; by_cases c : N "dense" [0, 0] = 1 <;> simp only [c, if_true, if_false, decide_true, decide_false] <;> rfl
  have k : ∀ key ∈ ["gate", "up", "down", "router", "routed_gate", "routed_up", "routed_down"], Strict.numbers X w i key = numbers X w i key := fun key m => (kept i (by revert key; decide)).symm
  simp only [List.forall_mem_cons] at k
  rw [y, add_zero, v, tw.dense le, tw.experts le, Strict.adds F ok hi le, ← last, ← show numbers X w i ("gain" ++ "2") = N "gain2" from own i (by decide)]
  unfold Strict.parts Strict.halves Floats.halves dense experts; simp only [k, H.whole, one_ne_zero, if_false, if_true]; split; exacts [(add_zero _).symm, congrArg _ (add_zero _).symm]
omit hi H cut hd
/-- **The model means what the frame computes.** -/
theorem means (deep : 0 < X.Z.layers) (H : ∀ i < X.Z.layers, Housed X S w i (Bf16.numbers w i)) : Agrees (rules.meaning (program X S w) (numbers X w)) X.Z.width
    (fun l v => ⌈2 ^ 10 * (line X.Z.width (seen X S w l X.Z.layers) (Bf16.numbers w 0 "head/lines") [v] - 2 ^ 272 * Bf16.numbers w 0 "head/unused" [v])⌉) (fun l i c => 2 ^ 32 * seen X S w l i c) fun _ => False := by
  obtain ⟨⟨-, le⟩, thin⟩ := Strict.narrow F ok deep; replace thin := thin (congrArg (·.2.2) strict)
  have k (i) : ∀ key ∈ ["gain" ++ "1", "last/numbers", "last/gain", "embedding/lines", "head/lines", "head/unused"], numbers X w i key = Bf16.numbers w i key := fun key m => own i (by revert key; decide)
  simp only [List.forall_mem_cons] at k; set a := program X S w; set N := numbers X w
  have len : a.layers.length = X.Z.layers := by simp [a, program, Floats.shape]
  have step {i k o} {x f : ℕ → ℕ → ℚ} {z : ℕ → (ℕ → ℚ) × Bool} (h : ∀ t, Cut a.width X.Z.width (x t) (z t).1 ∧ (z t).2 = false)
      (p : ∀ t, ∀ d < X.Z.width, f t d = if d < a.width then Floats.added part a N ⟨i, k⟩ o (fun j => rules.enter a N ⟨i, k⟩ (block o) (z j).1) t d else 0) (t) :
      let y := rules.block a N ⟨i, k⟩ (block o) z t; Cut a.width X.Z.width (fun d => nearest (x t d + f t d)) y.1 ∧ y.2 = false := by
    refine ⟨⟨fun d m => ?_, fun d x y => by simp only [p t d y, if_neg x.not_gt, (h t).1.2 d x y, add_zero, zeros]⟩, by simp [Rules.block, Floats.rules, (h t).2]⟩
    simp only [p t d (m.trans_le le), if_pos m, ← (h t).1.1 d m, Rules.block, Floats.rules, block, Floats.added, List.zipIdx_map, List.map_map]; rfl
  have all (l i) (hi : i ≤ X.Z.layers) (t) : let y := rules.before a N l i t; Cut a.width X.Z.width ((S.plan X.Z).stream (Bf16.numbers w) (fun t => X.looked w (l.getD t 0)) i t) y.1 ∧ y.2 = false := by
    induction i generalizing t with
    | zero => exact ⟨⟨fun d _ => by simp only [Rules.before, Floats.rules, k]; rfl, fun d x y => by simp only [Mix.Plan.stream, Whole.looked]; split; exacts [thin.lines _ ‹_› d x y, rfl]⟩, rfl⟩
    | succ i ih =>
      rw [Rules.before, show a.layers.getD i [] = _ from layer_at hi]
      have one := step (ih (by omega)) fun t d hd => (congrArg _ (add_zero _)).trans (mixed F ok strict hi (H i hi) (ih (by omega) · |>.1) (t := t) hd)
      split; swap
      · have z := (H i hi).named.2; rw [if_neg ‹_›] at z
        have e : (S.plan X.Z).stream (Bf16.numbers w) (fun t => X.looked w (l.getD t 0)) (i + 1) t = (S.plan X.Z).middle (Bf16.numbers w i) ((S.plan X.Z).stream (Bf16.numbers w) (fun t => X.looked w (l.getD t 0)) i) t := funext fun d => by
          rw [Mix.Plan.stream, Mix.Plan.added, show Mix.further _ (S.plan X.Z).seconds _ t d = _ from add_zero _]; erw [z]; rw [add_zero]; exact nearest_idem _
        rw [e]; exact one t
      exact step one (fun t d hd => (congrArg _ (add_zero _)).trans (halved F ok strict hi (H i hi) (one · |>.1) (t := t) hd)) t
  have read (l i j key gain) (hi : i ≤ X.Z.layers) (m : j < X.Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ j = 0 ∧ key = "last/numbers") (f : ℕ → ℚ) := by
    have := ((all l i hi (l.length - 1)).1.twin le (held (Bf16.numbers w j key) 0, held (Bf16.numbers w j key) 1) gain).sum le f
    nth_rw 2 [show held (Bf16.numbers w j key) 0 = _ from (thin.norms j key m).1, show held (Bf16.numbers w j key) 1 = _ from (thin.norms j key m).2] at this; exact this.symm
  refine ⟨fun l v => ?_, fun l i hi p => ?_, fun l u => by simp [Rules.flagged_eq, len, (all l _ le_rfl _).2]⟩
  · rw [Rules.logit_eq, len]; simp only [Floats.rules, k, seen, Mix.Plan.probed, show (S.plan X.Z).Z = X.Z from rfl, lt_irrefl, if_false]
    exact congrArg (fun s : ℚ => ((⌈2 ^ 10 * (s - _)⌉ : ℤ) : ℚ)) (read l _ 0 _ _ le_rfl (.inr ⟨rfl, rfl⟩) _)
  replace hi : i ≤ X.Z.layers := len ▸ hi
  rw [show (rules.meaning a N).layers = _ from len, tap]; split <;> rename_i lt
  · rw [Rules.probe_eq.2 i (len ▸ lt) _ _ (layer_at lt)]; simp only [Floats.rules, k, seen, Mix.Plan.probed, show (S.plan X.Z).Z = X.Z from rfl, lt, if_true, mul_assoc, mul_left_comm (2 ^ 32 : ℚ)]
    exact congrArg _ (read l i i _ _ hi (.inl ⟨lt, .inl rfl⟩) _)
  obtain rfl := hi.antisymm (not_lt.1 lt)
  rw [Rules.probe_eq.1, len]; simp only [Floats.rules, k, seen, Mix.Plan.probed, show (S.plan X.Z).Z = X.Z from rfl, lt_irrefl, if_false, mul_assoc, mul_left_comm (2 ^ 32 : ℚ)]
  exact congrArg _ (read l _ 0 _ _ le_rfl (.inr ⟨rfl, rfl⟩) _)
theorem barred (deep : 0 < X.Z.layers) (H : ∀ i < X.Z.layers, Housed X S w i (Bf16.numbers w i)) (rows) : Barred (rules.meaning (program X S w) (numbers X w)) rows := by
  have ans (v) : (rules.meaning (program X S w) (numbers X w)).answerable v ↔ v < X.ends.lines ∧ Bf16.numbers w 0 "head/unused" [v] = 0 := by
    simp [Rules.meaning, NumberFormat.meaning, program, Floats.shape, Floats.rules, own (X := X) 0 (key := "head/unused") (by decide)]; exact fun _ => .rfl
  have head (l) {v} (hv : v < X.ends.lines) : |line X.Z.width (seen X S w l X.Z.layers) (Bf16.numbers w 0 "head/lines") [v]| ≤ 2 ^ 270 := by
    have n := F.norms ok.1.2.1 (.inr ⟨rfl, rfl⟩); have := ok.1.1; have : (X.Z.width : ℚ) ≤ 2 ^ 14 := by exact_mod_cast ok.1.2.1.le
    rw [seen, Mix.Plan.probed, if_neg (by exact lt_irrefl _)]
    refine (normed_le (Z := X.Z) (A := 2 ^ 128 * 2 ^ 128) ⟨zero_le_one.trans n.1, n.2.1.trans (by norm_cast; omega), le_trans (by positivity) n.2.2.1⟩ (by positivity) fun d hd => ?_).trans (by linarith)
    have o := (ok_zero.update (v := X.ends.word) (Nat.le_sub_one_of_lt hv)).update (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
    have a := (F.last (.tail _ (.head _))).number o; have b := (F.last (.tail _ (.tail _ (.tail _ (.head _))))).number o
    simp [Whole.among] at a b
    rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_nonneg _) (by positivity)
  refine ⟨fun e => (ans 0).2 ⟨e, F.unused.1⟩, fun l _ y hy no v yes => ?_⟩
  rw [ans] at no yes; rw [(means F ok strict deep H).logit, (means F ok strict deep H).logit]
  have a := abs_le.1 (head l hy); have b := abs_le.1 (head l yes.1)
  simp only [yes.2, ((F.unused.2 y hy).resolve_left fun c => no ⟨hy, c⟩).1]
  generalize line _ _ _ [y] = s, line _ _ _ [v] = s' at *
  linarith [Int.ceil_lt_add_one (2 ^ 10 * (s - 2 ^ 272 * 1)), Int.le_ceil (2 ^ 10 * (s' - 2 ^ 272 * 0)), a.2, b.1]
end KL.Says.Blend
