-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Seen.lean: the blocks that are read from laid numbers pad the network's. -/
import KL.MemberBf16Lay
import KL.ReadBf16Mixed
namespace KL.Eval.Bf16
open Finset
open KL.Bf16 (Layer Frame Finite firstShapes expertShapes loneShapes)
open KL.Bf16.Mix (Sizes)
open Spec (Ix)
open Says
def Has (u T : Layer) (l : List (String × List Ix)) : Prop := ∀ k a, (k, a) ∈ l → k ∉ ["turn_q", "turn_k", "far", "heat"] → ∀ x, List.Forall₂ (· ≤ ·) x (a.map Ix.top) → u k x = T k x
scoped macro "has " h:term:max k:term : term => `($h $k _ (by repeat first | exact .head _ | apply List.Mem.tail) (by decide) _ (by
  simp [Nemotron.each, Ix.top, tops, volume, KL.Bf16.channel, KL.Bf16.Mix.Scan.channels, KL.Bf16.Mix.Scan.sides, KL.Bf16.Mix.Scan.heads', KL.Bf16.Mix.Experts.fellows, Sizes.scan, Sizes.experts, KL.Bf16.Mix.Scan.members] <;> omega))
variable {n W : ℕ}
theorem cut₂_in {a b m w} (p : a < m) (q : b < n) : cut₂ m n w a b = w a b := (if_pos p).trans (if_pos q)
theorem cut₃_in {a b c k m w} (o : a < k) (p : b < m) (q : c < n) : cut₃ k m n w a b c = w a b c := (if_pos o).trans (cut₂_in p q)
theorem Cut.of {x y : ℕ → ℚ} (le : n ≤ W) (h : ∀ d < W, y d = if d < n then x d else 0) : Cut n W x y := ⟨fun d m => ((h d (m.trans_le le)).trans (if_pos m)).symm, fun d a b => (h d b).trans (if_neg a.not_gt)⟩
theorem Cut.back {x y z : ℕ → ℚ} (h : Cut n W x z) (le : n ≤ W) (k : Cut W W y z) : Cut n W x y := ⟨fun d m => (h.1 d m).trans (k.1 d (m.trans_le le)).symm, fun d a b => (k.1 d b).trans (h.2 d a b)⟩
theorem Cut.rfl {x} : Cut n n x x := ⟨fun _ _ => by rfl, fun _ _ _ => by omega⟩
theorem units_eq (k : ℕ) : units (k / 2 ^ 64) = k := by rw [units, mul_div_cancel₀ _ (by positivity), Nat.floor_natCast]
theorem units_of {x : ℚ} {k : ℕ} (h : x = k / 2 ^ 64) : k = units x := h ▸ (units_eq k).symm
theorem four {f g : ℕ → ℚ} {x} (e : ∑ j ∈ range 4, g j = x) (h : ∀ j < 4, f j = g j) : ∑ j ∈ range 4, f j = x := (sum_congr rfl fun j m => h j (mem_range.1 m)).trans e
theorem MLP.pads {M L : MLP} (le : n ≤ W) (few : M.hidden ≤ L.hidden) (h : ∀ k < L.hidden, ∀ d < W, L.gate k d = cut₂ M.hidden n M.gate k d ∧ L.up k d = cut₂ M.hidden n M.up k d ∧ L.down d k = cut₂ n M.hidden M.down d k) : M.Pads n W L :=
  ⟨few, fun k a d b => have := h k (a.trans_le few) d (b.trans_le le); ⟨(this.1.trans (cut₂_in a b)).symm, (this.2.1.trans (cut₂_in a b)).symm⟩,
    fun d b => .of few fun k a => (h k a d (b.trans_le le)).2.2.trans (if_pos b), fun d a b k c => (h k c d b).2.2.trans (if_neg a.not_gt)⟩
theorem low_bias {x : ℚ} (h : IsSum 4 (fun _ => True) x) (ne : x ≠ -1020 * 2 ^ 120) : -1020 * 2 ^ 120 + 1 ≤ x := by
  obtain ⟨p, h, rfl⟩ := h
  have one (j) (m : j < 4) : p j = -255 * 2 ^ 120 ∨ -254 * 2 ^ 120 ≤ p j := by
    obtain ⟨⟨a, z, u, -, v, e⟩, -⟩ := h j m; rw [e]; have u := (abs_le.1 u).1
    obtain rfl | v := v.eq_or_lt
    · obtain rfl | u := u.eq_or_lt; exacts [.inl (by norm_num), .inr (by have : (-254 : ℚ) ≤ a := by exact_mod_cast u
                                                                         norm_num; linarith)]
    have : (2 : ℚ) ^ z ≤ 2 ^ (119 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
    have y : (0 : ℚ) < 2 ^ z := by positivity
    have : (-255 : ℚ) ≤ a := by exact_mod_cast u
    right; norm_num at *; nlinarith
  simp only [sum_range_succ, sum_range_zero] at ne ⊢
  rcases one 0 (by omega) with a | a <;> rcases one 1 (by omega) with b | b <;> rcases one 2 (by omega) with c | c <;> rcases one 3 (by omega) with d | d <;> first | linarith | exact absurd (by linarith) ne
variable {Z : Frame} {S : Sizes} {E : Ends} {K i : ℕ} {s : ℕ → Seat} {u : Layer} (F : Fits Z S E K s) (le : E.d_model ≤ W ∧ W ≤ Z.width)
include F le
theorem Fits.norm {N : RMSNorm} (f : N.Fits Z E) (thin : Z.narrow → W = E.d_model) {own last gain x} (h : ∀ k < 2, ∀ j < 4, own [k, j] = N.numbers E.d_model [k, j] ∧ last [k, j] = E.norm.numbers E.d_model [k, j])
    (g : ∀ d < Z.width, gain [d] = cut₁ E.d_model N.gain d) : N.Pads E.d_model W (.read W (Floats.norm (if Z.narrow then none else some x)) own last gain) := by
  have a := f.1.sums F.few.1; have b := F.ends.2.1.sums F.few.1; have c := f.2
  rw [← sum_congr rfl fun j m => (h 0 two_pos j (mem_range.1 m)).1, ← sum_congr rfl fun j m => (h 1 one_lt_two j (mem_range.1 m)).1] at a; rw [← sum_congr rfl fun j m => (h 1 one_lt_two j (mem_range.1 m)).2] at b
  have g (d) (m : d < E.d_model) : N.gain d = gain [d] := ((g d (by omega)).trans (if_pos m)).symm
  split_ifs at c ⊢ with t
  · exact ⟨c.2.trans ((congrArg units b.2).trans (units_eq _)).symm, by rw [RMSNorm.divisor, c.1, thin t]; rfl, g⟩
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 c; rw [RMSNorm.divisor, e] at a
  exact ⟨((congrArg units a.2).trans (units_eq _)).symm, by rw [RMSNorm.divisor, e]; exact congrArg (fun y : ℕ => (y : ℚ) / 2 ^ 64) ((congrArg units a.1).trans (units_eq _)).symm, g⟩
/-- The heads in the frame's order. -/
def Attention.framed (A : Attention) (Z : Frame) (K W : ℕ) (u : Layer) : Attention :=
  { A with heads := Z.heads, kv_map := some ⟨0, A.source Z K⟩, q := cubeOf 0 128 W (u "q"), k := cubeOf 0 128 W (u "k"), v := cubeOf 0 128 W (u "v"), o := cubeOf W 0 128 (u "o") }
omit le in
theorem Fits.place : let A := (s i).A; (∀ h < A.heads, A.place Z K h < Z.heads ∧ A.head Z K (A.place Z K h) = h ∧ A.source Z K (A.place Z K h) = A.group h ∧ A.group h < A.kv_heads) ∧ ∀ p, A.head Z K p < A.heads → A.place Z K (A.head Z K p) = p := by
  intro A; have k := (F.seats i).heads; unfold Attention.place Attention.head Attention.source; split_ifs at k ⊢ with g; swap
  · exact ⟨fun h a => ⟨a.trans_le k.1, rfl, if_pos a, k.2.2 h a⟩, fun _ _ => rfl⟩
  obtain ⟨e, d, few, room⟩ := k; have p := (F.keys (.inl g)).1; have z := Nat.div_mul_cancel d
  simp only [Attention.group, e, Option.elim, A, Attention.ratio] at *; generalize (s i).A.heads / (s i).A.kv_heads = m at *; rw [← z]
  refine ⟨fun h a => ?_, fun x a => ?_⟩
  · have y := Strict.place_lt (a.trans_le (Nat.mul_le_mul_left m few)); have b := Nat.div_lt_of_lt_mul a; unfold Strict.place at y
    rw [y.2.1, y.2.2, if_pos ⟨b, Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt a))⟩]; exact ⟨y.1.trans_le room, Nat.div_add_mod' .., rfl, b⟩
  split_ifs at a ⊢ with c; swap; · omega
  have y := Strict.place_lt (k := m) (m := K) (h := x) (mul_comm m K ▸ (Nat.div_lt_iff_lt_mul p).1 c.2); unfold Strict.place at y; rw [y.2.1, y.2.2, Nat.div_add_mod']
omit F le in
def headShapes (Z : Frame) : List (String × List Ix) := let c := KL.Bf16.channel Z.head; let g := KL.Bf16.channel Z.source; let d := Nemotron.each [Z.d]
  [("q", c ++ d), ("k", g ++ d), ("v", g ++ d), ("o", d ++ c), ("sources", Nemotron.each [Z.head, Z.source])]
section
variable (h : Has u (lay Z E K s i) (headShapes Z))
include h
omit F le in
theorem Has.out {d p c} (a : d < Z.width) (b : p < Z.heads) (k : c < 128) : u "o" [d, p, c] = cut₃ E.d_model (s i).A.heads 128 (s i).A.o d ((s i).A.head Z K p) c := has h "o"
theorem Fits.framed : (s i).A.Pads E.d_model W ((s i).A.framed Z K W u) ((s i).A.place Z K) := by
  obtain ⟨p, q⟩ := F.place (i := i)
  refine ⟨fun x a => (p x a).1, fun x a y b e => by rw [← (p x a).2.1, e, (p y b).2.1], fun x a c k => .of le.1 fun d b => (h.out (by omega) (p x a).1 k).trans (by rw [(p x a).2.1, cut₃, cut₂_in a k]), fun x a => .inr fun c k d b => ?_,
    fun x a z d b c k => (h.out (by omega) a k).trans (when (P := (· = 0)) rfl fun _ => if_neg fun y => z _ y (q x y))⟩
  obtain ⟨r, t, v, y⟩ := p x a; have := F.source_lt i ((s i).A.place Z K x)
  rw [show ((s i).A.framed Z K W u).group ((s i).A.place Z K x) = _ from v]; rw [v] at this
  exact ⟨Eq.symm (Eq.trans (has h "q") ((cut₃_in (t.symm ▸ a) k b).trans (by rw [t]))), Eq.symm (Eq.trans (has h "k") (cut₃_in y k b)), Eq.symm (Eq.trans (has h "v") (cut₃_in y k b))⟩
end
theorem Fits.moe (z : Z.hidden i = 0) (h : Has u (lay Z E K s i) (expertShapes Z)) : (s i).G.Pads E.d_model W (.read W Z.neurons (Floats.routed Z.experts Z.neurons (u "dense" [0, 0] = 1)) u) := by
  obtain ⟨⟨⟨some, -⟩, few⟩, room, -⟩ := (F.seats i).gated; rw [if_pos z] at room
  refine ⟨⟨some, few, ?_⟩, fun e (a : e < Z.experts) d b => Eq.trans (has h "router") (cut₂_in (by split <;> omega) b), fun e a => MLP.pads le.1 room.1 fun k (b : k < Z.neurons) d c => ?_, MLP.pads le.1 room.2 fun k (b : k < Z.neurons) d c => ⟨has h "gate", has h "up", has h "down"⟩⟩
  · rw [show u "dense" [0, 0] = bit (s i).G.normalize from has h "dense"]; cases (s i).G.normalize <;> simp [bit, MoE.read, Floats.routed]
  exact ⟨Eq.trans (has h "routed_gate") (if_pos a), Eq.trans (has h "routed_up") (if_pos a), Eq.trans (has h "routed_down") (if_pos a)⟩
theorem Fits.lone (z : Z.hidden i ≠ 0) (h : Has u (lay Z E K s i) (loneShapes Z i)) {x y : Vec ℚ} (c : Cut E.d_model W x y) : Cut E.d_model W ((s i).G.apply E.d_model x) ((MLP.read W (Z.hidden i) u).apply W y) := by
  have room := (F.seats i).gated.2.1; rw [if_neg z] at room
  have := (MLP.pads (L := .read W (Z.hidden i) u) le.1 room.2 fun k (b : k < Z.hidden i) d c => ⟨has h "gate", has h "up", has h "down"⟩).apply le.1 c
  exact ⟨fun d m => Eq.trans (by simp [MoE.apply, room.1, MLP.apply, linear, dotQ]) (this.1 d m), this.2⟩
theorem Fits.mamba (h : Has u (lay Z E K s i) (S.scan.shapes Z)) (ok : S.scan.ok) : (s i).M.Pads E.d_model W (.read (Blend.scan S.heads S.groups) W u) := by
  obtain ⟨⟨-, ⟨nm, d, -⟩, -, -, -, r⟩, p, q⟩ := (F.seats i).scan; have few : S.heads < 256 := (of_decide_eq_true ok).2.2.2
  have z : (s i).M.size = S.heads / S.groups * 64 := by rw [Mamba2.size, p, q]
  have y := (nm.sums (n := (s i).M.size) (by have := Nat.div_le_self S.heads S.groups; omega)).2
  simp only [KL.Bf16.Mix.Scan.shapes, KL.Bf16.Mix.Scan.matrices, List.cons_append, List.nil_append] at h
  refine ⟨⟨p, q⟩, ⟨units_of (four y fun j m => has h "scan_numbers"), by rw [RMSNorm.divisor, d]; rfl⟩,
    ⟨fun g a l b => ⟨fun d c => Eq.symm (Eq.trans (has h "scan_x") (cut₃_in a b c)), fun d c => Eq.symm (Eq.trans (has h "scan_x_taps") (cut₃_in a b c)), Eq.symm (Eq.trans (has h "scan_x_bias") (cut₂_in a b))⟩,
     fun g a l b => ⟨fun d c => Eq.symm (Eq.trans (has h "scan_bc") (cut₃_in a b c)), fun d c => Eq.symm (Eq.trans (has h "scan_bc_taps") (cut₃_in a b c)), Eq.symm (Eq.trans (has h "scan_bc_bias") (cut₂_in a b))⟩,
     fun g a l b => ⟨fun d c => Eq.symm (Eq.trans (has h "scan_bc") (cut₃_in a b c)), fun d c => Eq.symm (Eq.trans (has h "scan_bc_taps") (cut₃_in a b c)), Eq.symm (Eq.trans (has h "scan_bc_bias") (cut₂_in a b))⟩⟩,
    fun g a l b => ⟨?_, fun d c => Eq.symm (Eq.trans (has h "scan_z") (cut₃_in a b c)), .of le.1 fun d c => Eq.trans (has h "scan_out") (if_congr .rfl (cut₂_in a b) rfl)⟩, fun g a l b => ?_⟩
  · show _ = u "scan_gain" [_ / (S.heads / S.groups * 64), _ % (S.heads / S.groups * 64)]
    rw [← z, mul_comm g, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt b, Nat.mod_eq_of_lt b, mul_comm _ g]
    exact Eq.symm (Eq.trans (has h "scan_gain") (if_pos (by nlinarith)))
  have b' : l < S.heads / S.groups := p ▸ q ▸ b
  exact ⟨fun d c => Eq.symm (Eq.trans (has h "scan_step") (cut₃_in a b c)), Eq.symm (Eq.trans (has h "scan_bias") (cut₂_in a b)),
    Eq.symm (four (f := (u "scan_rate" [g, l, ·])) (r g a l b).2.piece fun j m => Eq.trans (has h "scan_rate") (congrArg (piece 4 (fun y => |y| ≤ 128 ∧ IsMultiple 20 y) · j) (cut₂_in a b))), Eq.symm (Eq.trans (has h "scan_skip") (cut₂_in a b))⟩
theorem Fits.latent (h : Has u (lay Z E K s i) (S.experts.shapes Z)) (ok : S.experts.ok) {v : Layer} (live : v "live" = u "live") :
    (s i).L.Pads E.d_model W (.read (Hybrid.squared S.shared) (Hybrid.routed S.pool (S.experts.count v) S.picked S.latent) W u) := by
  obtain ⟨⟨⟨t, -, bias, -⟩, a₁, a₂, a₃, a₄⟩, a₅⟩ := (F.seats i).latent; have t := mem_Icc.1 t; have p : S.chosen ≤ 32 := ok.1.2.2.1; have q : S.shared % 32 = 0 := ok.2.2.2.2.2
  refine ⟨⟨⟨t.2, a₁, a₂, a₃⟩, ?_, a₄, units_of (Eq.trans (has h "scale") (if_pos t.1)), units_of (has h "lift")⟩,
    fun d a => ⟨Eq.symm (Eq.trans (has h "latent_gain") (if_pos a)), Eq.symm (Eq.trans (has h "shared_gain") (if_pos a)), .of a₃ fun k (b : k < S.shared) => Eq.trans (has h "shared_down") (if_pos a)⟩,
    fun e a => ⟨⟨Eq.symm (four (f := (u "bonus" [e, ·])) (bias e a).1.piece fun j m => Eq.trans (has h "bonus") (if_pos a)), fun d b => Eq.symm (Eq.trans (has h "sorter") (cut₂_in a b))⟩,
      fun l b => ⟨fun k c => Eq.symm (Eq.trans (has h "picked_up") (cut₃_in a c b)), .of a₂ fun k (c : k < S.picked) => Eq.trans (has h "picked_down") ((if_pos a).trans (if_pos b))⟩⟩, fun e a x b (c : x < S.pool) => ?_,
    fun l a => ⟨fun d b => Eq.symm (Eq.trans (has h "latent_in") (cut₂_in a b)), .of le.1 fun d b => Eq.trans (has h "latent_out") (if_congr .rfl (if_pos a) rfl)⟩,
    fun k (a : k < S.shared) => ⟨fun b d c => Eq.symm (Eq.trans (has h "shared_up") (cut₂_in b c)), fun d b c => Eq.trans (has h "shared_down") (if_neg b.not_gt)⟩⟩
  · show _ = #{x ∈ range S.chosen | v "live" [x] = 1}
    refine (card_range _).symm.trans (congrArg card (Finset.ext fun x => ?_)); rw [mem_filter, mem_range, mem_range, live]
    have (a : x < S.chosen) : u "live" [x] = bit (x < (s i).L.top_k) := has h "live"
    exact ⟨fun a => ⟨a.trans_le a₅, (this (a.trans_le a₅)).trans (if_pos a)⟩, fun a => by_contra fun c => zero_ne_one (((this a.1).trans (if_neg c)).symm.trans a.2)⟩
  refine le_of_eq_of_le (congrArg (· + 1) (four (f := (u "bonus" [x, ·])) (g := fun _ => -255 * 2 ^ 120) (x := -1020 * 2 ^ 120) (by norm_num) fun j m => Eq.trans (has h "bonus") (if_neg b.not_gt))) (low_bias (bias e a).1 ((bias e a).2 (b.trans_lt c)))
end KL.Eval.Bf16
