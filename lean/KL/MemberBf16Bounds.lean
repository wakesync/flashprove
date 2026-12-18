-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Bounds.lean: the network in tensors of bf16's format keeps the bounds. -/
import KL.MemberBf16Facts
import KL.EvalBoundsBf16
import KL.ReadBf16Frame
set_option exponentiation.threshold 900
namespace KL.Eval.Bf16
open Finset
open StatementLanguage hiding Model Layer Decimal Position
open KL.Bf16 (Layer Frame Pieced Ranged ranged numbers shapes channel number piece)
open KL.Bf16.Mix
open Says Says.Floats
open Spec (Tensors)
open Nemotron (each)
theorem nought : IsBf16 0 := ⟨0, 0, by simp⟩
theorem whole_of {x : ℚ} (p : 0 ≤ x) (g : KL.Bf16.Grid 64 x) : Whole x := by
  obtain ⟨n, rfl⟩ := g; obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by by_contra c; exact p.not_gt (div_neg_of_neg_of_pos (by exact_mod_cast not_le.1 c) (by positivity))); exact ⟨n, rfl⟩
theorem pieced {B x} (h : Pieced B x) (some : 0 < B) : (∀ k < 2, (units (Floats.held x k) : ℚ) / 2 ^ 64 = Floats.held x k ∧ IsSum 4 (fun y => 0 ≤ y ∧ IsMultiple 64 y) (units (Floats.held x k) / 2 ^ 64)) ∧
    units (Floats.held x 1) ∈ Icc 1 (2 ^ 64 * (B - 1) + 1) ∧ units (Floats.held x 0) ∈ Icc (2 ^ 64) (2 ^ 64 * B) := by
  have lo (k) (m : k < 2) (j) (o : j < 4) : 0 ≤ x [k, j] := by simpa using (h.1 k m j o).2.1.1
  have u (k) (m : k < 2) : (units (Floats.held x k) : ℚ) / 2 ^ 64 = Floats.held x k := (whole_of (sum_nonneg fun j o => lo k m j (mem_range.1 o))
    ⟨∑ j ∈ range 4, ⌊x [k, j] * 2 ^ 64⌋, by rw [Int.cast_sum, sum_div]; exact sum_congr rfl fun j o => (h.1 k m j (mem_range.1 o)).2.2.floor.symm⟩).units
  refine ⟨fun k m => ⟨u k m, (x [k, ·]), fun j o => ⟨(h.1 k m j o).1, lo k m j o, (h.1 k m j o).2.2⟩, u k m⟩, ?_⟩
  obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero some.ne'
  obtain ⟨a, b, c, d⟩ : 1 ≤ Floats.held x 0 ∧ Floats.held x 0 ≤ 1 + B ∧ 1 / 2 ^ 64 ≤ Floats.held x 1 ∧ Floats.held x 1 ≤ 1 / 2 ^ 64 + B := h.2
  rw [← u 0 two_pos] at a b; rw [← u 1 one_lt_two] at c d
  simp only [mem_Icc, Nat.succ_sub_one, ← Nat.cast_le (α := ℚ)]; push_cast; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem norm_in {B n rule own last gain} (h : Pieced B own) (k : Pieced B last) (some : 0 < B) (g : ∀ d < n, IsBf16 (gain [d])) : (RMSNorm.read n rule own last gain).InBounds n B := by
  replace h := pieced h some; replace k := pieced k some; unfold RMSNorm.read; split
  exacts [⟨g, ⟨(k.1 1 one_lt_two).2, k.2.1⟩, nofun⟩, ⟨g, ⟨(h.1 1 one_lt_two).2, h.2.1⟩, by rintro _ ⟨⟩; exact ⟨(h.1 0 two_pos).2, h.2.2⟩⟩]
/-- Second blocks may be left out. -/
theorem InBounds.shorter {M M' : Network scheme} {B most} (h : InBounds M B most) (e : M'.ends = M.ends) (k : ∀ l ∈ M'.layers, ∃ y ∈ M.layers, l = y ∨ l = y.take 1) : InBounds M' B most := by
  unfold InBounds; rw [e]; refine ⟨h.1, fun l m => ?_⟩
  obtain ⟨y, a, rfl | rfl⟩ := k l m; · exact h.2 _ a
  refine ⟨?_, fun b m => (h.2 y a).2 b (List.mem_of_mem_take m)⟩
  erw [List.map_take]; exact (by simp : ∀ z ∈ [[true], [true, false]], z.take 1 ∈ [[true], [true, false]]) _ (h.2 y a).1
variable {X : KL.Bf16.Whole} {w : Tensors} {i c most : ℕ} {far apart : Bool} {E : Ends} {N : Layer}
section
variable (F : X.Format w) (ok : X.Z.ok X.B ∧ X.Z.sources < 2 ^ 100) (hi : i < X.Z.layers) (e : E.d_model = Strict.width X w ∧ E.context = c)
  (same : (∀ key, key ≠ "o" → N key = Strict.numbers X w i key) ∧ ∀ l, N "o" l = Strict.numbers X w i "o" l ∨ N "o" l = 0)
include F ok hi e same
theorem heads_in (formed : Words.formed X.Z) (near : X.Z.fixes = [] → c ≤ X.Z.turns) : (Sublayer.read (Strict.width X w) c apart N (Strict.parts X w far i 0)).InBounds E most := by
  have fit := Strict.keyHeads_fit F ok; have le := Strict.width_le X w; have wide := ok.1.2.1
  have pl (h) (m : h < Strict.heads X w) : ∃ p < X.Z.heads, ∀ a b, Strict.numbers X w i "q" [h, a, b] = numbers w i "q" [p, a, b] ∧ Strict.numbers X w i "o" [a, h, b] = numbers w i "o" [a, p, b] := by
    unfold Strict.heads at m; split at m <;> rename_i g
    exacts [⟨_, (Strict.place_lt m).1.trans_le (Nat.div_mul_le_self ..), by simp [Strict.numbers, g]⟩, ⟨h, m, by simp [Strict.numbers, g]⟩]
  have kv (key) (k : key ∈ ["k", "v"]) : InBf16₃ (Strict.keyHeads X w) 128 (Strict.width X w) (cubeOf (Strict.keyHeads X w) 128 (Strict.width X w) (N key)) := fun g _ a _ d _ => by
    rw [same.1 key (by revert key; simp), Strict.kept i (by revert key; simp)]
    exact F.entry wide hi key (channel X.Z.source ++ each [X.Z.d]) (l := [g, a, d]) (m := by revert key; simp [shapes])
  simp only [Strict.parts, if_true, Sublayer.read, Sublayer.InBounds, e]
  refine ⟨⟨fun h m a _ d _ => ?_, kv _ (by simp), kv _ (by simp), fun d _ h m a _ => ?_⟩, ?_, fun q k z T m => ?_⟩
  · obtain ⟨p, _, y⟩ := pl h m; show IsBf16 (N "q" [h, a, d]); rw [same.1 _ (by simp), (y ..).1]; exact F.entry wide hi _ (channel X.Z.head ++ each [X.Z.d])
  · obtain ⟨p, _, y⟩ := pl h m; refine iteInduction (motive := IsBf16) (fun _ => show IsBf16 (N "o" [d, h, a]) from ?_) fun _ => nought
    obtain u | u := same.2 [d, h, a] <;> rw [u]; swap; · exact nought
    rw [(y ..).2]; exact F.entry wide hi _ (each [X.Z.d] ++ channel X.Z.head)
  · by_cases g : X.Z.groups; · simp only [Attention.read, Floats.heads, Strict.heads, g, if_true]; exact ⟨fit.1.1, Dvd.intro_left _ rfl⟩
    simp only [Attention.read, Floats.heads, Strict.heads, Strict.keyHeads, Strict.listed, g, Bool.false_eq_true, false_and, if_false, reduceCtorEq, Grouping.group, true_and]
    intro h m; rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]; split
    · cases y : Remote.sourceOf X.Z _ h; exacts [ok.1.2.2.2.2.1, List.mem_range.1 (List.mem_of_find?_eq_some y)]
    obtain ⟨s, a, b⟩ := F.sources hi ⟨ok.1.2.2.2.2.1, ok.2⟩ m
    exact (List.findIdx_lt_length_of_exists ⟨s, List.mem_range.2 a, by simp [b s a]⟩).trans_eq List.length_range
  replace z : Position.read c apart (.at X.Z (numbers w i) i 1) N = _ := z
  have lt : c ≤ X.Z.turns ∧ pieces c (N "turn_q") = q ∧ pieces c (N "turn_k") = k := by
    obtain ⟨-, y⟩ | ⟨-, ⟨a, y⟩ | ⟨-, -, -, y, -⟩⟩ := Words.at_cases F hi formed 1
    · rw [y] at z; cases z
    · rw [y, Words.loose] at z; split at z <;> exact ⟨near a, by cases z; exact ⟨rfl, rfl⟩⟩
    generalize Words.at .. = x at y z; obtain ⟨P, _⟩ := x; cases P <;> first | (cases z; done) | simp [Fix.plainWords] at y
  obtain ⟨lt, rfl, rfl⟩ := lt
  obtain ⟨j, rfl⟩ : ∃ j, T = pieces c (numbers w i (KL.Bf16.turnKey j)) := by
    rw [same.1 _ (by simp), same.1 _ (by simp), Strict.kept i (by simp), Strict.kept i (by simp)] at m
    obtain rfl | m := List.mem_cons.1 m; exacts [⟨1, rfl⟩, ⟨0, List.mem_singleton.1 m⟩]
  refine ⟨rfl, fun t a p b => ?_⟩
  have s (k) (o : k < 2) : IsSum 2 (|·| ≤ 7) (numbers w i (KL.Bf16.turnKey j) [t, p, k, 0] + numbers w i (KL.Bf16.turnKey j) [t, p, k, 1]) := ⟨_, fun u y => F.tabled hi j ⟨a.trans_le lt, b, o, y⟩, by simp [sum_range_succ]⟩
  simp only [pieces, table, mat_get, a, b, and_self, if_true]; exact ⟨s 0 two_pos, s 1 one_lt_two⟩
theorem gated_in : let y := Sublayer.read (Strict.width X w) c apart N (Strict.parts X w far i 1); y.InBounds E most ∧ y.mixes = false := by
  have le := Strict.width_le X w; have wide := ok.1.2.1; have some := ok.1.2.2.2.2.2.2.2.1
  have s := same.1 "gate" (by simp); have s' := same.1 "up" (by simp); have s'' := same.1 "down" (by simp)
  simp only [Strict.parts, one_ne_zero, if_false, Strict.halves, Floats.halves]; split_ifs with j z <;> simp only [Sublayer.read, Sublayer.InBounds, Sublayer.mixes, Floats.gated, if_true, e, and_true]
  · have z := j.1.2
    refine ⟨fun a (_ : a < 2 * _) d _ => ?_, fun a (_ : a < 2 * _) d _ => ?_, fun d _ a (_ : a < 2 * _) => ?_⟩ <;> by_cases y : X.Z.neurons ≤ a <;> simp [MLP.read, matOf, vecOf, s, s', s'', Strict.numbers, Strict.joined, j.1.1, z, j.2, y]
    exacts [F.entry wide hi _ (each [X.Z.expert, X.Z.d, X.Z.neuron]), F.entry wide hi _ (each [X.Z.neuron, X.Z.d]), F.entry wide hi _ (each [X.Z.expert, X.Z.d, X.Z.neuron]), F.entry wide hi _ (each [X.Z.neuron, X.Z.d]),
      F.entry wide hi _ (each [X.Z.expert, X.Z.neuron, X.Z.d]), F.entry wide hi _ (each [X.Z.d, X.Z.neuron])]
  · refine ⟨some, fun a (_ : a < X.Z.experts) d _ => ?_, ⟨fun a (_ : a < X.Z.neurons) d _ => ?_, fun a (_ : a < X.Z.neurons) d _ => ?_, fun d _ a (_ : a < X.Z.neurons) => ?_⟩,
      fun x (_ : x < X.Z.experts) => ⟨fun a (_ : a < X.Z.neurons) d _ => ?_, fun a (_ : a < X.Z.neurons) d _ => ?_, fun d _ a (_ : a < X.Z.neurons) => ?_⟩⟩ <;> simp [MoE.read, MLP.read, cubeOf, matOf, vecOf, same.1, Strict.numbers, j]
    exacts [F.entry wide hi _ (each [X.Z.expert, X.Z.d]), F.entry wide hi _ (each [X.Z.neuron, X.Z.d]), F.entry wide hi _ (each [X.Z.neuron, X.Z.d]), F.entry wide hi _ (each [X.Z.d, X.Z.neuron]),
      F.entry wide hi _ (each [X.Z.expert, X.Z.d, X.Z.neuron]), F.entry wide hi _ (each [X.Z.expert, X.Z.d, X.Z.neuron]), F.entry wide hi _ (each [X.Z.expert, X.Z.neuron, X.Z.d])]
  · refine ⟨fun a (_ : a < X.Z.hidden i) d _ => ?_, fun a (_ : a < X.Z.hidden i) d _ => ?_, fun d _ a (_ : a < X.Z.hidden i) => ?_⟩ <;> simp [MLP.read, matOf, vecOf, s, s', s'', Strict.numbers, j]
    exacts [F.entry wide hi _ (each [X.Z.wide i, X.Z.d]), F.entry wide hi _ (each [X.Z.wide i, X.Z.d]), F.entry wide hi _ (each [X.Z.d, X.Z.wide i])]
end
section
variable {K : Sizes} (F : (K.core X.Z).Format X w) (ok : X.Z.ok X.B ∧ K.scan.ok ∧ K.experts.ok) (hi : i < X.Z.layers) (H : Blend.Housed X K w i (numbers w i)) {n : ℕ} (le : n ≤ X.Z.width)
include F ok hi H le
theorem scan_in : (Mamba2.read (Blend.scan K.heads K.groups) n (numbers w i)).InBounds n := by
  have G := Core.unhoused (Core.unpinned F); have mem := List.mem_range.2 hi
  have fit := (Plan.fits (K := K.plan X.Z) ⟨ok.1, List.forall_mem_singleton.2 (Scan.forced ok.2.1), List.forall_mem_singleton.2 (Experts.forced ok.2.2)⟩ G hi fun _ _ _ _ => rfl).2 _ (.head _)
  have set (key ixs) (k : (key, ixs) ∈ K.scan.shapes X.Z) := G.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, mem, .tail _ (List.mem_flatMap.2 ⟨K.scan.part X.Z, .head _, List.mem_map_of_mem k⟩)⟩))
  have wide := Scan.wide ok.2.1
  have f (key ixs) {l} (s : Blend.Spans ixs l) (k : (key, ixs) ∈ K.scan.shapes X.Z := by simp [Scan.shapes, Scan.matrices]) : IsBf16 (numbers w i key l) :=
    (ranged (set key ixs k) (by simp only [Scan.part]; split_ifs <;> norm_num; omega) s).1
  obtain ⟨-, W, -, rfl, R⟩ := G
  obtain ⟨P, low⟩ := KL.Bf16.scan_numbers ok.2.1 (set "scan_numbers" _ (by simp [Scan.shapes, each])) ((R.of_all (.tail _ (.head _))).of_all (List.mem_flatMap.2 ⟨i, mem, .tail _ (.head _)⟩))
  replace P := pieced P wide.1
  obtain ⟨a₁, a₂, a₃, a₄⟩ := of_decide_eq_true ok.2.1
  simp only [Scan.members, Sizes.scan] at a₁ a₂ a₃ a₄
  simp only [Mamba2.InBounds, Mamba2.read, Blend.scan, Conv.InBounds, Conv.read, RMSNorm.InBounds, InBf16₃, InBf16₂, InBf16₁, cubeAt, matOf, vecOf, List.cons_append, List.nil_append, String.reduceAppend]
  have side (s) (o : s < 2) := And.intro (fun g (_ : g < K.groups) a (_ : a < 128) d (_ : d < n) => f "scan_bc" (K.scan.sides ++ each [X.Z.d]) (l := [s, g, a, d]) (by spans))
    (And.intro (fun g (_ : g < K.groups) a (_ : a < 128) d (_ : d < 4) => f "scan_bc_taps" (K.scan.sides ++ each [Scan.tap]) (l := [s, g, a, d]) (by spans)) fun g (_ : g < K.groups) a (_ : a < 128) => f "scan_bc_bias" K.scan.sides (l := [s, g, a]) (by spans))
  refine ⟨Dvd.intro _ a₃, ⟨⟨fun j m => f _ K.scan.channels ?_, ⟨(P.1 1 one_lt_two).2, P.2.1⟩, nofun⟩, trivial, ?_⟩,
    ⟨⟨fun _ _ _ _ _ _ => f _ (K.scan.channels ++ each [X.Z.d]) (by spans), fun _ _ _ _ _ _ => f _ (K.scan.channels ++ each [Scan.tap]) (by spans), fun _ _ _ _ => f _ K.scan.channels (by spans)⟩, side 0 two_pos, side 1 one_lt_two⟩,
    ⟨fun _ _ _ _ _ _ => f _ (K.scan.channels ++ each [X.Z.d]) (by spans), fun _ _ _ _ _ _ => f _ (each K.scan.heads' ++ each [X.Z.d]) (by spans), fun _ _ _ _ _ _ => f _ (.on [X.Z.d] :: K.scan.channels) (by spans)⟩,
    ⟨fun _ _ _ _ => f _ (each K.scan.heads') (by spans), fun _ _ _ _ => f _ (each K.scan.heads') (by spans)⟩, fun g a h b => ⟨?_, _, fun j o => ?_, rfl⟩⟩
  · have := Nat.div_lt_of_lt_mul (mul_comm K.groups _ ▸ m); have := Nat.mod_lt j (show 0 < K.heads / K.groups * 64 by omega)
    generalize j / _ = x, j % _ = y at *; spans
  · change Floats.held _ 0 ≤ _ * Floats.held _ 1 at low; rw [H.count, ← (P.1 1 one_lt_two).1] at low; rw [← Nat.cast_le (α := ℚ)]; push_cast at low ⊢; linarith
  · obtain ⟨x, u, v⟩ := fit.2 g a h b; rw [Scan.rate] at u; rw [← Int.cast_le (R := ℚ), Int.cast_abs, ← u, abs_mul] at v; norm_num at v; linarith
  obtain ⟨x, y, z⟩ : Ranged (-128) 128 20 _ := ranged (l := [g, h, j]) (set "scan_rate" (each (K.scan.heads' ++ [piece])) (by simp [Scan.shapes])) (by norm_num [Scan.part]) (by spans)
  exact ⟨x, abs_le.2 (by exact_mod_cast y), z⟩
theorem picks_in (few : most ≤ K.pool) : (LatentMoE.read (Hybrid.squared K.shared) (Hybrid.routed K.pool (K.experts.count (numbers w i)) K.picked K.latent) n (numbers w i)).InBounds n most := by
  have G := Core.unhoused (Core.unpinned F)
  have set (key ixs) (k : (key, ixs) ∈ K.experts.shapes X.Z) := G.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, .tail _ (List.mem_flatMap.2 ⟨K.experts.part X.Z, .tail _ (.head _), List.mem_map_of_mem k⟩)⟩))
  have f (key ixs) {l} (s : Blend.Spans ixs l) (k : (key, ixs) ∈ K.experts.shapes X.Z := by simp [Experts.shapes]) : IsBf16 (numbers w i key l) :=
    (ranged (set key ixs k) (by simp only [Experts.part, Experts.span]; split_ifs <;> norm_num) s).1
  have gain {x} (h : Ranged 0 (2 ^ 56 - 1) 64 x) : IsBf16 (units x / 2 ^ 64) ∧ units x < 2 ^ 120 := by
    have u := (whole_of (by simpa using h.2.1.1) h.2.2).units; have v := h.2.1.2
    refine ⟨u.symm ▸ h.1, ?_⟩; rw [← u] at v; rw [← Nat.cast_lt (α := ℚ)]; push_cast at v ⊢; linarith
  have b := ok.2.2; have p := H.picks; simp only [Experts.ok, Sizes.experts] at b
  simp only [LatentMoE.InBounds, LatentMoE.read, Hybrid.squared, Hybrid.routed, InBf16₃, InBf16₂, InBf16₁, matOf, vecOf, List.cons_append, List.nil_append, Option.getD_some, List.forall_mem_cons]
  exact ⟨mem_Icc.2 (by omega), ⟨gain (ranged (set "scale" (each [Experts.turn]) (by simp [Experts.shapes])) (by norm_num [Experts.part, Experts.span]) (by spans)),
      gain (ranged (set "lift" (each [Experts.inch]) (by simp [Experts.shapes])) (by norm_num [Experts.part, Experts.span]) (by spans)), nofun⟩,
    fun x _ => ⟨⟨_, fun j _ => ⟨f "bonus" (each [K.experts.member, piece]) (l := [x, j]) (by spans), trivial⟩, rfl⟩, fun y => by omega⟩, ⟨fun _ _ => f _ (each [X.Z.d]) (by spans), fun _ _ => f _ (each [X.Z.d]) (by spans)⟩,
    ⟨fun _ _ _ _ => f _ (each [K.experts.member] ++ each [X.Z.d]) (by spans), fun _ _ _ _ => f _ (each [K.experts.entry] ++ each [X.Z.d]) (by spans), fun _ _ _ _ => f _ (each [X.Z.d, K.experts.entry]) (by spans)⟩,
    ⟨fun _ _ _ _ => f _ (K.experts.fellows ++ each [X.Z.d]) (by spans), fun _ _ _ _ => f _ (.on [X.Z.d] :: K.experts.fellows) (by spans)⟩,
    fun _ _ _ _ _ _ => f _ (each [K.experts.member, K.experts.entry, K.experts.neuron]) (by spans), fun _ _ _ _ _ _ => f _ (each [K.experts.member, K.experts.neuron, K.experts.entry]) (by spans)⟩
end
variable (ok : X.Z.ok X.B ∧ X.ends.lines ≤ 2 ^ 20 ∧ 0 < X.Z.layers ∧ 0 < X.Z.turns) (few : X.Z.sources < 2 ^ 100 ∧ 0 < X.ends.lines)
include ok few
theorem network_in (F : X.Format w) {N : ℕ → Layer} {rounded c' last} {o : ℕ → ℕ → List Operation} {count : ℕ → ℕ → Option ℕ} {two : ℕ → Prop} [DecidablePred two] (k : ∀ i, ∀ key, key ∉ ["q", "o", "gate", "up", "down"] → N i key = numbers w i key) :
    let M := network c apart rounded (Floats.shape X.ends.vocabulary (Strict.width X w) c' ((List.range X.Z.layers).map fun i => block (o i 0) (count i 0) :: if two i then [block (o i 1) (count i 1)] else []) last) N
    (∀ i < X.Z.layers, ∀ j < 2, let y := Sublayer.read (Strict.width X w) c apart (N i) (o i j); y.InBounds M.ends most ∧ y.mixes = (j = 0 : Bool)) → InBounds M X.Z.width most := by
  intro M h
  have T := tidy F ok (a := Floats.shape X.ends.vocabulary (Strict.width X w) c' ((List.range X.Z.layers).map fun i => block (o i 0) (count i 0) :: if two i then [block (o i 1) (count i 1)] else []) last) (N := N) rfl (by simp [Floats.shape]) fun i y m => k i y (by revert y; decide)
  have wide := ok.1.2.1; have le := Strict.width_le X w; have ends := F.ends wide
  have L : Pieced X.Z.width (N 0 "last/numbers") := by rw [k 0 _ (by simp)]; exact F.pieced wide (.inr ⟨rfl, rfl⟩)
  have u := T.unused; rw [k 0 _ (by simp)] at u
  refine ⟨⟨⟨mem_Icc.2 (Strict.narrow F ⟨ok.1, few.1⟩ ok.2.2.1).1, mem_Icc.2 ⟨Nat.pos_of_ne_zero fun z => ?_, List.findIdx_le_length.trans_eq List.length_range⟩⟩, norm_in L L ok.1.1 fun d m => by rw [k 0 _ (by simp)]; exact ends.1 d (m.trans_le le),
    fun v a d b => ?_, fun v a d b => ?_, fun v a d b => ?_⟩, fun layer m => ?_⟩
  · have := u 0 few.2; rw [F.unused.1, if_pos (by exact z.le)] at this; exact zero_ne_one this
  · show IsBf16 (N 0 _ [v, d]); rw [k 0 _ (by simp)]; exact (ends.2 v a d (b.trans_le le)).1
  · show IsBf16 (N 0 _ [v, d]); rw [k 0 _ (by simp)]; exact (ends.2 v a d (b.trans_le le)).2
  · replace a := mem_Ico.1 a; show N 0 _ [v, d] = 0; rw [k 0 _ (by simp)]
    exact ((F.unused.2 v a.2).resolve_left (by rw [u v a.2, if_pos (by exact a.1)]; simp)).2 d (b.trans_le le)
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 m; replace hi : i < X.Z.layers := by simpa [Floats.shape] using hi
  have n (j) {rule} : (RMSNorm.read (Strict.width X w) rule (N i ("numbers" ++ side j)) (N 0 "last/numbers") (N i ("gain" ++ side j))).InBounds (Strict.width X w) X.Z.width := by
    unfold side; split <;> rw [k i _ (by simp), k i _ (by simp)] <;> exact norm_in (F.pieced wide (.inl ⟨hi, by simp⟩)) L ok.1.1 fun d m => F.entry wide hi _ (each [X.Z.d])
  have a := h i hi 0 two_pos; have b := h i hi 1 one_lt_two
  by_cases t : two i <;> simp only [t, if_true, if_false, Floats.shape, List.getElem_map, List.getElem_range, List.mapIdx_cons, List.mapIdx_nil, block, List.map_map, Function.comp_def, List.map_id']
  exacts [⟨.tail _ (List.mem_singleton.2 (congrArg₂ _ a.2 (congrArg₂ _ b.2 rfl))), List.forall_mem_cons.2 ⟨⟨n _, a.1⟩, List.forall_mem_singleton.2 ⟨n _, b.1⟩⟩⟩, ⟨List.mem_cons.2 (.inl (congrArg₂ _ a.2 rfl)), List.forall_mem_singleton.2 ⟨n _, a.1⟩⟩]
variable (formed : Words.formed X.Z)
include formed
/-- **The networks read are in bounds.** -/
theorem read_inBounds (F : X.Format w) (menu : far → X.Z.fixes ≠ []) : InBounds (read X far w) X.Z.width most :=
  network_in (two := fun _ => True) (o := Strict.parts X w far) (count := fun i k => Strict.count X w i (numbersKey k)) ok few F (fun i _ => Strict.kept i) fun i hi j m => by
    interval_cases j; swap; · exact gated_in F ⟨ok.1, few.1⟩ hi ⟨rfl, rfl⟩ ⟨fun _ _ => rfl, fun _ => .inl rfl⟩
    exact ⟨heads_in F ⟨ok.1, few.1⟩ hi ⟨rfl, rfl⟩ ⟨fun _ _ => rfl, fun _ => .inl rfl⟩ formed fun z => by unfold contextOf; rw [if_neg (menu · z)]; split <;> omega, rfl⟩
theorem readMixed_inBounds {K : Sizes} (F : (K.core X.Z).Format X w) (fine : K.scan.ok ∧ K.experts.ok) (H : ∀ i < X.Z.layers, Blend.Housed X K w i (numbers w i)) (le : most ≤ K.pool) : InBounds (readMixed X K w) X.Z.width most :=
  network_in (o := Blend.parts X K w) (count := fun _ _ => none) ok few F.frame (fun i _ => Blend.own i) fun i hi j m => by
    have s : (∀ key, key ≠ "o" → Blend.numbers X w i key = Strict.numbers X w i key) ∧ ∀ l, Blend.numbers X w i "o" l = Strict.numbers X w i "o" l ∨ Blend.numbers X w i "o" l = 0 :=
      ⟨fun _ => Blend.kept i, fun l => by unfold Blend.numbers; dsimp only; split <;> simp⟩
    have o key (k : key ∉ ["q", "o", "gate", "up", "down"]) := Blend.own (X := X) (w := w) i k
    unfold Blend.parts; interval_cases j <;> split
    · exact ⟨heads_in F.frame ⟨ok.1, few.1⟩ hi ⟨rfl, rfl⟩ s formed fun _ => le_rfl, rfl⟩
    · exact ⟨by have := scan_in F ⟨ok.1, fine⟩ hi (H i hi) (Strict.width_le X w); simp (disch := decide) only [Mamba2.read, Conv.read, ← o] at this; exact this, rfl⟩
    · exact gated_in F.frame ⟨ok.1, few.1⟩ hi ⟨rfl, rfl⟩ s
    · exact ⟨by have := picks_in F ⟨ok.1, fine⟩ hi (H i hi) (Strict.width_le X w) le; simp (disch := decide) only [LatentMoE.read, ← o] at this; exact this, rfl⟩
end KL.Eval.Bf16
