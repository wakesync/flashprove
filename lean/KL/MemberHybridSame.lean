-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberHybridSame.lean: networks of int_hybrid whose entries agree within their sizes run, write and keep bounds alike. -/
import KL.EvalBoundsHybrid
import KL.MemberKit
namespace KL.Eval
open Finset
/-- **Equal depths**, with a relation on the streams at all positions. -/
theorem Network.even {S : Scheme} {N N' : Network S} {L : ℕ} (A : Vec S.Stream → Vec S.Stream → Prop) (I : S.Input → S.Input → Prop) (B : S.Block → S.Block → Prop)
    (sizes : S.vocab N.ends = S.vocab N'.ends ∧ S.context N.ends = S.context N'.ends) (unused : ∀ v < S.vocab N.ends, S.unused N.ends v = S.unused N'.ends v)
    (layers : List.Forall₂ (List.Forall₂ B) N.layers N'.layers) (embed : ∀ l : Vec ℕ, (∀ t, l t < S.vocab N.ends) → A (vec l.size (S.embed N.ends l)) (vec l.size (S.embed N'.ends l)))
    (block : ∀ x y, B x y → ∀ s s', A s s' → let u := S.apply N.ends x (S.norm N.ends x s); let v := S.apply N'.ends y (S.norm N'.ends y s')
      A (vec s.size fun t => (u t).1) (vec s'.size fun t => (v t).1) ∧ ∀ t, I (S.norm N.ends x s t) (S.norm N'.ends y s' t) ∧ (u t).2 = (v t).2)
    (last : ∀ s s', A s s' → ∀ b t, let u := S.finalNorm N.ends b s t; let v := S.finalNorm N'.ends b s' t; I u.1 v.1 ∧ u.2 = v.2)
    (logits : ∀ x y, I x y → ∀ k < S.vocab N.ends, S.logits N.ends x k = S.logits N'.ends y k)
    (probe : ∀ x y, I x y → ∀ p : ℕ → ℚ, ∑ c ∈ range (S.d_model N.ends), S.activation x c * p c = ∑ c ∈ range (S.d_model N'.ends), S.activation y c * p c) : (N.run L).Equivalent (N'.run L) := by
  have key (l : List ℕ) (T : (N.run L).Takes l) (i) : I (N.tap L l i).1 (N'.tap L l i).1 ∧ (N.tap L l i).2 = (N'.tap L l i).2 := by
    let R (s s' : Vec (S.Stream × Bool)) := A (vec s.size fun t => (s t).1) (vec s'.size fun t => (s' t).1) ∧ ∀ t, (s t).2 = (s' t).2
    have both {x a : List S.Block} (h : List.Forall₂ B x a) : ∀ s s', R s s' → R (x.foldl N.step s) (a.foldl N'.step s') := by
      induction h with
      | nil => exact fun _ _ => id
      | cons h _ ih => exact fun s s' r => have := block _ _ h _ _ r.1; ih _ _ ⟨this.1, fun t => by simp only [Network.step, vec_get, (this.2 t).2, r.2 t]⟩
    have r : R (N.streams l i) (N'.streams l i) := both (List.rel_flatten (List.forall₂_take i layers)) _ _ ⟨embed (vec l.length (l.getD · 0)) fun t => by
      by_cases c : t < l.length; · exact T.2.2 _ (by simp [c])
      simpa [List.getD, List.getElem?_eq_none (not_lt.1 c)] using show 0 < S.vocab N.ends from Nat.zero_lt_of_lt (T.2.2 _ (List.getElem_mem T.1)), fun _ => rfl⟩
    have len := layers.length_eq
    have fin := last _ _ r.1 (L ≤ N.layers.length) (l.length - 1)
    unfold Network.tap; dsimp only; rw [← len]
    by_cases c : i < N.layers.length; swap
    · rw [List.getElem?_eq_none (not_lt.1 c), List.getElem?_eq_none (len ▸ not_lt.1 c)]; exact ⟨fin.1, by simp only [Option.bind_none, fin.2, r.2]⟩
    have p := (List.forall₂_iff_get.1 layers).2 i c (len ▸ c)
    simp only [List.get_eq_getElem] at p; rw [List.getElem?_eq_getElem c, List.getElem?_eq_getElem (len ▸ c)]
    generalize N.layers[i] = x, N'.layers[i] = y at *; cases p; · exact ⟨fin.1, by simp only [Option.bind_some, List.head?_nil, fin.2, r.2]⟩
    rename_i h _; exact ⟨((block _ _ h _ _ r.1).2 _).1, r.2 _⟩
  have taps l T i : (N.run L).functional l i = (N'.run L).functional l i := funext (probe _ _ (key l T i).1)
  have len := layers.length_eq
  exact ⟨⟨sizes.1, sizes.2, rfl⟩, unused, fun l T v m => by have := logits _ _ (key l T N.layers.length).1 v m; simp only [Network.run, this, ← len], taps, fun l T => last_of_taps (taps l T),
    fun l T => by have := (key l T N.layers.length).2; simp only [Network.run, this, ← len]⟩
namespace Hybrid
def Eq1 (n : ℕ) (v v' : ℕ → ℤ) : Prop := ∀ i < n, v i = v' i
def Eq2 (n m : ℕ) (W W' : Mat ℤ) : Prop := ∀ r < n, Eq1 m (W r) (W' r)
variable {n m width : ℕ} {x x' v v' : ℕ → ℤ} {W W' : Mat ℤ}
theorem dot_eq (a : Eq1 n x x') (b : Eq1 n v v') : dot n x v = dot n x' v' := sum_congr rfl fun i k => by rw [a i (mem_range.1 k), b i (mem_range.1 k)]
theorem Eq1.rfl : Eq1 n x x := fun _ _ => Eq.refl _
theorem Eq1.array (a : Eq1 n x x') : array n x = array n x' := congrArg Dsl.Value.list (List.map_congr_left fun i k => by rw [a i (List.mem_range.1 k)])
theorem Eq1.allIn {S} {v v' : Vec ℤ} (a : Eq1 n v v') (h : AllIn S n v) : AllIn S n v' := fun i k => a i k ▸ h i k
theorem Eq2.short {k B a b} (e : Eq2 n m W W') (h : ShortRows k n m W B a b) : ShortRows k n m W' B a b := fun r l => ⟨(e r l).allIn (h r l).1, dot_eq (e r l) (e r l) ▸ (h r l).2⟩
structure Row.Same (width : ℕ) (r r' : Row) : Prop where
  (code : Eq1 width r.code r'.code) (value : Eq1 width r.value r'.value) (step : r.carry = r'.carry) (capped : r.capped = r'.capped)
theorem NormConstants.same (C : NormConstants) (ε) {V V' : Vec ℤ} (h : Eq1 n V V') : (C.rmsNorm n ε V).Same n (C.rmsNorm n ε V') := by
  simp only [NormConstants.rmsNorm, dot_eq h h]; exact ⟨fun i k => by simp only [vec_get, h i k], fun i k => by simp only [vec_get, h i k], rfl, rfl⟩
theorem features_eq {l} (h : Eq1 n x x') : Eq1 (m * n) (bytesOf l n x) (bytesOf l n x') := fun i k => by
  simp only [bytesOf, vec_get, h _ (Nat.mod_lt i (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt k)))]
theorem Row.Same.bytes {r r' : Row} (h : r.Same width r') : Eq1 (3 * width) (r.bytes width) (r'.bytes width) := features_eq fun i k => by simp only [h.code i k]
def Rows (width : ℕ) (X X' : Vec Row) : Prop := X.size = X'.size ∧ ∀ t, (X t).Same width (X' t)
variable {X X' : Vec Row}
attribute [local irreducible] dot round requantize relu2 PiecewiseLinear.value Silu.value Exp2.value Exp2.valueInScan NormConstants.rmsNorm bytesOf Row.bytes downscaleIndex downscale downscaleLog ScanState.next ScanState.coefficient exp latentCode

structure Attention.Same (width : ℕ) (A A' : Attention) : Prop where
  (heads : A.heads = A'.heads) (kv : A.kv_heads = A'.kv_heads) (blockwise : A.softmax = A'.softmax)
  (q : Eq2 (128 * A.heads) (3 * width) A.q A'.q) (k : Eq2 (128 * A.kv_heads) width A.k A'.k) (v : Eq2 (128 * A.kv_heads) width A.v A'.v) (out : Eq2 width (128 * A.heads) A.out A'.out)
theorem Attention.Same.update {A A' : Attention} (h : A.Same width A') (p : 0 < A.kv_heads) (r : Rows width X X') (t) : Eq1 width (A.update width X t) (A'.update width X' t) := fun d hd => by
  obtain ⟨H, K, B, _⟩ := A; obtain ⟨⟩ := A'; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, q, k, v, o⟩ := h; dsimp only at *
  refine dot_eq (fun c (hc : c < 128 * H) => ?_) (o d hd)
  have g := Nat.mod_lt (c / 128) p
  have s (j) := dot_eq (n := 128) (fun i l => congrArg (requantize 9 12) (dot_eq (r.2 t).bytes (q (128 * (c / 128) + i) (by omega)))) fun i l => congrArg (requantize 18 13) (dot_eq (r.2 j).value (k (128 * (c / 128 % K) + i) (by omega)))
  have u (j) := dot_eq (r.2 j).value (v (128 * (c / 128 % K) + c % 128) (by omega))
  cases B <;> simp only [attend, vec_get, rows_get, s, u]

structure MoE.Same (width : ℕ) (E E' : MoE) : Prop where
  sizes : (E.experts, E.top_k, E.latent, E.hidden, E.shared_hidden, E.three_bytes, E.out_scale.size) = (E'.experts, E'.top_k, E'.latent, E'.hidden, E'.shared_hidden, E'.three_bytes, E'.out_scale.size)
  (scale : Eq1 E.experts E.router_scale E'.router_scale) (gain : Eq1 E.experts E.gain E'.gain) (out : Eq1 width E.out_scale E'.out_scale) (bias : Eq1 E.experts E.selection_bias E'.selection_bias)
  (router : Eq2 E.experts width E.router_proj E'.router_proj) (into : Eq2 E.latent width E.latent_in E'.latent_in) (back : Eq2 width E.latent E.latent_out E'.latent_out) (grade : Eq2 E.experts E.hidden E.neuron_scale E'.neuron_scale)
  (rise : Eq2 E.shared_hidden (3 * width) E.shared_up E'.shared_up) (fall : Eq2 width E.shared_hidden E.shared_down E'.shared_down)
  own : ∀ e < E.experts, Eq2 E.hidden ((if E.three_bytes then 3 else 2) * E.latent) (E.up e) (E'.up e) ∧ Eq2 (5 * (E.latent / 4)) E.hidden (E.down e) (E'.down e)
theorem bytes_length (b) : (latentCode b).length = if b then 3 else 2 := by unfold latentCode; cases b <;> rfl
theorem MoE.Same.update {E E' : MoE} (h : E.Same width E') (p : E.latent = 1024) {r r' : Row} (s : r.Same width r') : Eq1 width (E.update width r) (E'.update width r') := fun d hd => by
  obtain ⟨n, top, _, H, S, b, _⟩ := E; obtain ⟨⟩ := E'; obtain ⟨z, scale, gain, out, bias, router, into, back, grade, rise, fall, own⟩ := h
  simp only [Prod.mk.injEq] at z; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := z; dsimp only at *; subst p
  unfold MoE.update
  extract_lets l1 y i1 s1 k1 c1 f1 h1 n1 run r1 braid g1 F1 a1 l2 y2 i2 s2 k2 c2 f2 h2 n2 run2 r2 g2 F2 a2
  have l : l1.Same 1024 l2 := NormConstants.same _ _ fun i k => dot_eq s.value (into i k)
  have sc : Eq1 n s1 s2 := fun e k => by simp only [s1, s2, vec_get, scale e k, dot_eq s.value (router e k)]
  have rk : Eq1 n k1 k2 := fun e k => by simp only [k1, k2, vec_get, sc e k, bias e k]
  have c : c1 = c2 := filter_congr fun e k => by rw [filter_congr fun e' k' => by rw [rk e (mem_range.1 k), rk e' (mem_range.1 k')]]
  have lt {e} (k : e ∈ c2) : e < n := mem_range.1 (mem_filter.1 k).1
  have f : f1 = f2 := by simp only [f1, f2, l.step, c]; rw [sum_congr rfl fun e k => sc e (lt k)]
  have ru : Eq1 1280 r1 r2 := fun i k => by
    simp only [r1, r2, vec_get, c]; refine sum_congr rfl fun e m => congrArg₂ _ (by simp only [h1, h2, lazy_get, f, sc e (lt m), gain e (lt m)]) (dot_eq (fun j u => ?_) ((own e (lt m)).2 i k))
    exact congrArg₂ (· * ·) (congrArg (relu2 12 5) (dot_eq (features_eq l.code) (bytes_length b ▸ (own e (lt m)).1 j u :))) (grade e (lt m) j u)
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) (out d hd) (dot_eq (fun i k => congrArg (relu2 13 6) (dot_eq s.bytes (rise i k))) (fall d hd))) (dot_eq (fun i k => congrArg (requantize 25 23) (sum_congr rfl fun j u => congrArg (_ * ·) (ru _ ?_))) (back d hd))
  have := mem_range.1 u; rw [show run = 256 by norm_num [run]]; omega

structure Conv.Same (n width : ℕ) (C C' : Conv) : Prop where
  (proj : Eq2 n (3 * width) C.proj C'.proj) (taps : Eq2 n 4 C.taps C'.taps) (bias : Eq1 n C.bias C'.bias)
theorem Conv.Same.apply {C C' : Conv} (h : C.Same n width C') {F F' : Mat ℤ} (f : ∀ t, Eq1 (3 * width) (F t) (F' t)) (t) : Eq1 n (C.apply n width F t) (C'.apply n width F' t) := fun c k => by
  simp only [Conv.apply, causalConv, total, rows_get, vec_get, h.bias c k, fun t => dot_eq (f t) (h.proj c k)]; rw [sum_congr rfl fun a u => by rw [h.taps c k a (mem_range.1 u)]]
theorem Conv.Same.inBounds {C C' : Conv} (h : C.Same n width C') {a b} (k : C.InBounds n width a b) : C'.InBounds n width a b :=
  ⟨h.proj.short k.1, h.bias.allIn k.2.1, fun c l => (sum_congr rfl fun a u => by rw [h.taps c l a (mem_range.1 u)]).trans_le (k.2.2 c l)⟩
structure Mamba2.Same (width : ℕ) (M M' : Mamba2) : Prop where
  sizes : (M.heads, M.groups, M.high_precision, M.extended_scan, M.norm_eps) = (M'.heads, M'.groups, M'.high_precision, M'.extended_scan, M'.norm_eps)
  (scale : Eq1 M.heads M.dt_scale M'.dt_scale) (gate : Eq1 (64 * M.heads) M.gate_scale M'.gate_scale) (floor : Eq1 M.heads M.state_floor M'.state_floor) (bias : Eq1 M.heads M.dt_bias M'.dt_bias)
  (rate : Eq1 M.heads M.A_log M'.A_log) (skip : Eq1 M.heads M.D M'.D) (x : M.x.Same (64 * M.heads) width M'.x) (bc : M.bc.Same (256 * M.groups) width M'.bc)
  (dt : Eq2 M.heads (3 * width) M.dt M'.dt) (z : Eq2 (64 * M.heads) (3 * width) M.z M'.z) (out : Eq2 width (64 * M.heads) M.out M'.out)
section
variable {M M' : Mamba2} (h : M.Same width M') {k} (p : 0 < M.groups ∧ M.heads = M.groups * k)
include h p
theorem Mamba2.Same.gatedScan {F F' : Mat ℤ} (f : F.size = F'.size ∧ ∀ t, Eq1 (3 * width) (F t) (F' t)) (t) : Eq1 (64 * M.heads) (M.gatedScan width F t).1 (M'.gatedScan width F' t).1 ∧ Eq1 M.heads (M.gatedScan width F t).2 (M'.gatedScan width F' t).2 := by
  obtain ⟨H, G, hi, ex, _⟩ := M; obtain ⟨⟩ := M'; obtain ⟨z, scale, gate, floor, bias, rate, skip, x, bc, dt, zz, -⟩ := h
  simp only [Prod.mk.injEq] at z; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ := z; dsimp only at *
  have lt {a} (l : a < H) : a / (H / G) < G := by rw [p.2, Nat.mul_div_cancel_left _ p.1]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← p.2]; exact l)
  unfold Mamba2.gatedScan
  extract_lets m c1 x1 d1 l1 h1 b1 u1 y1 e m2 c2 x2 d2 l2 h2 b2 u2 y2 e2
  have long (t s) (l : s < 2 * G) : Eq1 128 (l1 t s) (l2 t s) := fun i u => congrArg _ (bc.apply f.2 t _ (by omega))
  have choice (t s) (l : s < 2 * G) : h1 t s = h2 t s := congrArg (downscaleIndex <| _ * ·) (dot_eq (long t s l) (long t s l))
  have vs (t s) (l : s < 2 * G) : Eq1 128 (b1 t s) (b2 t s) := fun i u => by simp only [b1, b2, cube_get, long t s l i u, choice t s l]
  have lift (t g) (l : g < G) : u1 t g = u2 t g := by simp only [u1, u2, mat_get, choice t _ (show 2 * g + 1 < _ by omega)]
  have memory (a) (l : a < H) : y1 a = y2 a := by
    have := lt l
    simp only [y1, y2, m, m2, rows_get, f.1, scale a l, bias a l, floor a l, rate a l, fun t => dot_eq (f.2 t) (dt a l), fun t => lift t _ this, fun t => choice t _ (show 2 * (a / (H / G)) < _ by omega)]
  refine ⟨fun c l => ?_, fun a l => by simp only [rows_get, vec_get, m, m2, memory a l, lift t _ (lt l)]⟩
  have l' : c / 64 < H := by omega
  have := lt l'
  have xs : (x1 c).get = (x2 c).get := funext fun j => congrArg _ (x.apply f.2 j c l)
  have pr (j) := dot_eq (vs t _ (show 2 * (c / 64 / (H / G)) + 1 < _ by omega)) (vs j _ (show 2 * (c / 64 / (H / G)) < _ by omega))
  simp only [rows_get, vec_get, mat_get, m, m2, e, e2, memory _ l', lift t _ this, xs, pr, skip _ l', gate c l, dot_eq (f.2 t) (zz c l)]
theorem Mamba2.Same.update (r : Rows width X X') (t) : Eq1 width (M.update width X t) (M'.update width X' t) := fun d hd => by
  obtain ⟨a, b⟩ := h.gatedScan p (F := rows X.size fun t => (X t).bytes width) (F' := rows X'.size fun t => (X' t).bytes width) ⟨r.1, fun t => (r.2 t).bytes⟩ t
  have z := h.sizes; simp only [Prod.mk.injEq] at z
  simp -iota only [Mamba2.update, rows_get]
  generalize (M.gatedScan ..) t = y, (M'.gatedScan ..) t = y' at *
  simp only [vec_get, ← z.1, ← z.2.1, ← z.2.2.1, ← z.2.2.2.2]
  refine dot_eq (fun c l => ?_) (h.out d hd)
  have e : M.heads / M.groups = k := by rw [p.2, Nat.mul_div_cancel_left _ p.1]
  have lt : c / 64 / k < M.groups := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← p.2]; omega)
  have len : Eq1 k (fun i => round ((Int.sqrt (dot 64 (y.1 <| 64 * (k * (c / 64 / k) + i) + ·) (y.1 <| 64 * (k * (c / 64 / k) + i) + ·) / 4 ^ 6) + 1) * y.2 (k * (c / 64 / k) + i)) 35)
      fun i => round ((Int.sqrt (dot 64 (y'.1 <| 64 * (k * (c / 64 / k) + i) + ·) (y'.1 <| 64 * (k * (c / 64 / k) + i) + ·) / 4 ^ 6) + 1) * y'.2 (k * (c / 64 / k) + i)) 35 := fun i u => by
    have : k * (c / 64 / k) + i < M.heads := by have := Nat.mul_le_mul_left k lt; rw [p.2, mul_comm _ k]; rw [Nat.mul_succ] at this; omega
    have o : Eq1 64 (y.1 <| 64 * (k * (c / 64 / k) + i) + ·) (y'.1 <| 64 * (k * (c / 64 / k) + i) + ·) := fun j v => a _ (by omega)
    simp only [dot_eq o o, b _ this]
  simp only [e, dot_eq len len, a c l, b (c / 64) (by omega)]
end

def Kind.Same (width : ℕ) : Kind → Kind → Prop | .mamba2 a, .mamba2 b => a.Same width b | .attention a, .attention b => a.Same width b | .moe a, .moe b => a.Same width b | _, _ => False
structure Block.Same (width : ℕ) (B B' : Block) : Prop where
  (kind : B.kind.Same width B'.kind) (scale : B.residual_scale = B'.residual_scale) (eps : Eq1 8 B.eps B'.eps)
theorem Eq1.trans {z} (a : Eq1 n x v) (e : n = m) (b : Eq1 m v z) : Eq1 n x z := fun i k => (a i k).trans (b i (e ▸ k))
theorem Eq2.trans {Y n' m'} (a : Eq2 n m W W') (e : n = n' ∧ m = m') (b : Eq2 n' m' W' Y) : Eq2 n m W Y := fun i k => (a i k).trans e.2 (b i (e.1 ▸ k))
theorem Block.Same.trans {A B C : Block} (h : A.Same width B) (k : B.Same width C) : A.Same width C := by
  refine ⟨?_, h.2.trans k.2, h.3.trans rfl k.3⟩
  obtain ⟨_ | _ | _, _⟩ := A <;> obtain ⟨_ | _ | _, _⟩ := B <;> obtain ⟨_ | _ | _, _⟩ := C <;> first | exact h.1.elim | exact k.1.elim | skip
  · obtain ⟨⟨z, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, -⟩ := h; obtain ⟨⟨y, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩, -⟩ := k; have e := z; simp only [Prod.mk.injEq] at e
    refine ⟨z.trans y, a1.trans ?_ b1, a2.trans ?_ b2, a3.trans ?_ b3, a4.trans ?_ b4, a5.trans ?_ b5, a6.trans ?_ b6, ⟨a7.1.trans ?_ b7.1, a7.2.trans ?_ b7.2, a7.3.trans ?_ b7.3⟩,
      ⟨a8.1.trans ?_ b8.1, a8.2.trans ?_ b8.2, a8.3.trans ?_ b8.3⟩, a9.trans ?_ b9, a10.trans ?_ b10, a11.trans ?_ b11⟩ <;> simp only [e, and_self]
  · obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, -⟩ := h; obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, -⟩ := k
    refine ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans ?_ b4, a5.trans ?_ b5, a6.trans ?_ b6, a7.trans ?_ b7⟩ <;> simp only [a1, a2, and_self]
  · obtain ⟨⟨z, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, -⟩ := h; obtain ⟨⟨y, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩, -⟩ := k; have e := z; simp only [Prod.mk.injEq] at e
    refine ⟨z.trans y, a1.trans ?_ b1, a2.trans ?_ b2, a3.trans ?_ b3, a4.trans ?_ b4, a5.trans ?_ b5, a6.trans ?_ b6, a7.trans ?_ b7, a8.trans ?_ b8, a9.trans ?_ b9, a10.trans ?_ b10,
      fun x u => ⟨(a11 x u).1.trans ?_ (b11 x (e.1 ▸ u)).1, (a11 x u).2.trans ?_ (b11 x (e.1 ▸ u)).2⟩⟩ <;> simp only [e, and_self]
section
/-- The bounds, with scan and softmax as the frame has them. -/
def Block.Held (B : Block) (d : ℕ) (long : Bool) : Prop := AllIn (Set.Icc 0 (2 ^ 22)) 8 B.eps ∧ match B.kind with
  | .mamba2 M => B.residual_scale ∈ within (if M.high_precision then 4096 else 256) ∧ M.InBounds d ∧ M.extended_scan = long
  | .attention A => B.residual_scale ∈ within 256 ∧ A.InBounds d ∧ A.softmax = if long then some ⟨8192, 2048, 22, 5⟩ else none
  | .moe E => B.residual_scale ∈ within 256 ∧ E.InBounds d
def Block.Cased (B : Block) (long : Bool) : Prop := (∀ M, B.kind = .mamba2 M → M.extended_scan = long) ∧ ∀ A, B.kind = .attention A → A.softmax.isSome = long
theorem Block.Held.bounds {B : Block} {d long} (h : B.Held d long) : B.InBounds d := by
  obtain ⟨_ | _ | _, _⟩ := B; exacts [⟨h.1, h.2.1, h.2.2.1⟩, ⟨h.1, h.2.1, h.2.2.1, by cases long; exacts [.inl h.2.2.2, .inr h.2.2.2]⟩, h]
theorem Block.InBounds.held {B : Block} {d long} (h : B.InBounds d) (c : B.Cased long) : B.Held d long := by
  obtain ⟨_ | _ | _, _⟩ := B; exacts [⟨h.1, h.2.1, h.2.2, c.1 _ rfl⟩, ⟨h.1, h.2.1, h.2.2.1, by obtain rfl := c.2 _ rfl; obtain e | e := h.2.2.2 <;> simp [e]⟩, h]
def Held (N : Network scheme) : Prop := let blocks : List Block := N.layers.flatten
  (N.layers ≠ [] ∧ ∀ layer ∈ N.layers, layer.map (fun b : Block => b.kind matches .mamba2 _) ∈ [[false], [true, false]]) ∧ (∀ b ∈ blocks, ∀ b' ∈ blocks, b.kind.Agree b'.kind) ∧
  Ends.InBounds N.ends ∧ ∀ b ∈ blocks, b.Held (Ends.d_model N.ends) (8192 < Ends.context N.ends)
theorem Held.bounds {N} (h : Held N) : InBounds N := ⟨h.1, h.2.1, h.2.2.1, fun b m => (h.2.2.2 b m).bounds⟩
variable {B B' : Block} (h : B.Same width B') {long} (b : B.Held width long)
include h b
theorem Block.Same.apply (r : Rows width X X') (t) : (B.apply width X t).1.Same width (B'.apply width X' t).1 ∧ (B.apply width X t).2 = (B'.apply width X' t).2 := by
  obtain ⟨K, s, _⟩ := B; obtain ⟨K', _⟩ := B'; obtain ⟨k, ⟨⟩, e⟩ := h
  have all (C : NormConstants) (ε : ℤ) {U U' : Vec ℤ} (u : Eq1 width U U') := C.same (n := width) (V := vec width fun c => s * ((X t).carry * (X t).value c) + U c) (V' := vec width fun c => s * ((X' t).carry * (X' t).value c) + U' c)
    ε fun c l => by simp only [vec_get, (r.2 t).step, (r.2 t).value c l, u c l]
  replace e : total 8 _ = total 8 _ := sum_congr rfl fun i u => e i (mem_range.1 u)
  dsimp only at e
  cases K <;> cases K' <;> try exact k.elim
  · obtain ⟨j, -, q⟩ := b.2.2.1.1.2; have u := Mamba2.Same.update k ⟨(mem_Icc.1 b.2.2.1.1.1).1, q⟩ r t
    have z := Mamba2.Same.sizes k; simp only [Prod.mk.injEq] at z
    simp only [Block.apply, rows_get, e, z.2.2.1, (r.2 t).capped]; exact ⟨all _ _ u, congrArg _ (all _ _ u).capped⟩
  · have u := Attention.Same.update k (mem_Icc.1 b.2.2.1.1.1).1 r t
    simp only [Block.apply, rows_get, e, (r.2 t).capped]; exact ⟨all _ _ u, congrArg _ (all _ _ u).capped⟩
  · have u := MoE.Same.update k b.2.2.1.2.2.1 (r.2 t)
    simp only [Block.apply, rows_get, e, (r.2 t).capped]; exact ⟨all _ _ u, congrArg _ (all _ _ u).capped⟩
theorem Block.Same.written : B.written = B'.written ∧ B'.Held width long := by
  obtain ⟨K, s, _⟩ := B; obtain ⟨K', _⟩ := B'; obtain ⟨k, ⟨⟩, e⟩ := h
  cases K <;> cases K' <;> try exact k.elim
  · obtain ⟨z, scale, gate, floor, bias, rate, skip, x, bc, dt, zz, out⟩ := k; simp only [Prod.mk.injEq] at z; obtain ⟨a, c, ⟨d, f, g, i, j⟩, l⟩ := b
    simp only [Block.written, Mamba2.fields, Block.Held, Mamba2.InBounds, ← z.1, ← z.2.1, ← z.2.2.1, ← z.2.2.2.1, ← z.2.2.2.2, e.array, scale.array, gate.array, floor.array]
    exact ⟨trivial, e.allIn a, c, ⟨d, ⟨x.inBounds f.1, bc.inBounds f.2.1, dt.short f.2.2.1, zz.short f.2.2.2.1, out.short f.2.2.2.2⟩, g, gate.allIn i, fun h u => by
      rw [← scale h u, ← floor h u, ← bias h u, ← rate h u, ← skip h u]; exact j h u⟩, l⟩
  · obtain ⟨x, y, z, q, k, v, o⟩ := k; obtain ⟨a, c, ⟨d, f, g, i, j⟩, l⟩ := b
    simp only [Block.written, Attention.fields, Block.Held, Attention.InBounds, ← x, ← y, ← z, e.array]
    exact ⟨trivial, e.allIn a, c, ⟨d, q.short f, k.short g, v.short i, o.short j⟩, l⟩
  · obtain ⟨z, scale, gain, out, bias, router, into, back, grade, rise, fall, own⟩ := k; simp only [Prod.mk.injEq] at z; obtain ⟨a, c, d, f, g, i, j⟩ := b
    have w := d.2.2.2.2.2
    simp only [Block.written, MoE.fields, Block.Held, MoE.InBounds, ← z.1, ← z.2.1, ← z.2.2.1, ← z.2.2.2.1, ← z.2.2.2.2.1, ← z.2.2.2.2.2.1, ← z.2.2.2.2.2.2, e.array, scale.array, gain.array]
    exact ⟨by rw [w, out.array], e.allIn a, c, d, ⟨router.short f.1, scale.allIn f.2.1, bias.allIn f.2.2.1, gain.allIn f.2.2.2⟩, ⟨into.short g.1, back.short g.2.1, grade.short g.2.2.1,
      fun x u => ⟨(own x u).1.short (g.2.2.2 x u).1, (own x u).2.short (g.2.2.2 x u).2⟩⟩, rise.short i, fun x u => by
      rw [← out x u, ← dot_eq (fall x u) (fall x u)]; exact ⟨(j x u).1, (fall x u).allIn (j x u).2.1, (j x u).2.2⟩⟩
end
structure Ends.Same (E E' : Ends) : Prop where
  sizes : (E.vocab, E.context, E.d_model, E.eps, E.scale) = (E'.vocab, E'.context, E'.d_model, E'.eps, E'.scale)
  (embedding : Eq2 E.vocab E.d_model E.embedding E'.embedding) (head : Eq2 E.vocab (3 * E.d_model) E.head E'.head) (unused : ∀ v < E.vocab, E.unused v = E'.unused v)
theorem Ends.Same.fields {E E' : Ends} (h : E.Same E') : E.fields = E'.fields := by
  have z := h.sizes; simp only [Prod.mk.injEq] at z
  have c : (List.range E.vocab).countP (!E.unused ·) = (List.range E.vocab).countP (!E'.unused ·) := List.countP_congr fun v m => by rw [h.unused v (List.mem_range.1 m)]
  have le : (List.range E.vocab).countP (!E'.unused ·) ≤ E.vocab := List.countP_le_length.trans List.length_range.le
  simp only [Ends.fields, usedTokens, ← z.1, c, ← z.2.1, ← z.2.2.1, ← z.2.2.2.1, ← z.2.2.2.2]
  simp only [forall₂_congr fun v (m : v < _) => show ¬E.unused v ↔ ¬E'.unused v by rw [h.unused v (m.trans_le le)]]
def Same (N N' : Network scheme) : Prop := Ends.Same N.ends N'.ends ∧ List.Forall₂ (List.Forall₂ (Block.Same (Ends.d_model N.ends))) N.layers N'.layers
variable {N N' : Network scheme} (h : Same N N') (b : Held N)
include h b
theorem Same.bounded : List.Forall₂ (List.Forall₂ fun x y : Block => x.Same (Ends.d_model N.ends) y ∧ x.Held (Ends.d_model N.ends) (8192 < Ends.context N.ends)) N.layers N'.layers := by
  have a {α} {R : α → α → Prop} {P : α → Prop} {l l'} (r : List.Forall₂ R l l') (p : ∀ x ∈ l, P x) : List.Forall₂ (fun x y => R x y ∧ P x) l l' := ((List.forall₂_and_left ..).2 ⟨p, r⟩).imp fun _ _ => And.symm
  exact (a h.2 fun x m y k => b.2.2.2 y (List.mem_flatten.2 ⟨x, m, k⟩)).imp fun _ _ r => a r.1 r.2
theorem Same.written : N.layers.map (·.map scheme.written) = N'.layers.map (·.map scheme.written) ∧ scheme.endFields N.ends = scheme.endFields N'.ends := by
  refine ⟨?_, h.1.fields⟩
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine (h.bounded b).imp fun _ _ r => ?_
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact r.imp fun _ _ r => (r.1.written r.2).1
theorem Same.alike (L) : (N.run L).Equivalent (N'.run L) := by
  have z := h.1.sizes; simp only [Prod.mk.injEq] at z; obtain ⟨z1, z2, z3, z5, z6⟩ := z
  refine Network.even (Rows (Ends.d_model N.ends)) (Row.Same (Ends.d_model N.ends)) _ ⟨z1, z2⟩ h.1.unused (h.bounded b) (fun l u => ⟨rfl, fun t => ?_⟩) (fun x y r s s' a => ?_) (fun s s' a _ t => ⟨a.2 t, rfl⟩) (fun x y r k u => ?_) fun x y r p => ?_
  · simp only [scheme, Ends.embed, vec_get, rows_get, ← z3, ← z5]; exact NormConstants.same _ _ fun c k => congrArg (2 ^ 12 * ·) (h.1.embedding _ (u t) c k)
  · simp only [scheme, ← z3]; exact ⟨⟨a.1, fun t => (r.1.apply r.2 a t).1⟩, fun t => ⟨a.2 t, (r.1.apply r.2 a t).2⟩⟩
  · simp only [scheme, Ends.logits, maskedLogits, rows_get, ← z3, ← z6, ← h.1.unused k u, dot_eq r.bytes (h.1.head k u)]
  · simp only [scheme, vec_get, ← z3]; exact sum_congr rfl fun c k => by rw [r.value c (mem_range.1 k)]
end Hybrid
end KL.Eval
