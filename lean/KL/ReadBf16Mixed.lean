-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadBf16Mixed.lean: Mamba2 and the latent MoE of the scheme bf16, as the frame with all kinds holds them. -/
import KL.EvalBf16Mixed
import KL.EvalBf16MixedStored
import KL.ReadBf16Kit
import KL.SaysBlend
namespace KL.Eval.Bf16
open Finset
open StatementLanguage hiding Model Layer Block Decimal Position
open KL.Bf16 (Layer line numbers)
open KL.Bf16.Mix
open KL.Says
section
variable (width : ℕ) (w : Layer)
def cubeAt (k m n : ℕ) (w : List ℕ → ℚ) (l : List ℕ) : Cube ℚ := ⟨k, fun g => matOf m n w (l ++ [g])⟩
def Conv.read (key : String) (groups count : ℕ) (l : List ℕ) : Conv := ⟨cubeAt groups count width (w key) l, cubeAt groups count 4 (w (key ++ "_taps")) l, matOf groups count (w (key ++ "_bias")) l⟩
def Mamba2.read (s : StateSpace) (width : ℕ) (w : Layer) : Mamba2 := let m := s.heads / s.groups; let size := m * 64
  { heads := s.heads, groups := s.groups, norm := ⟨units (Floats.held (w "scan_numbers") 1), none, ⟨s.groups * size, fun j => w "scan_gain" [j / size, j % size]⟩⟩
    x := .read width w "scan_x" s.groups size [], B := .read width w "scan_bc" s.groups 128 [0], C := .read width w "scan_bc" s.groups 128 [1]
    z := cubeAt s.groups size width (w "scan_z") [], step := cubeAt s.groups m width (w "scan_step") [], out := cubeAt width s.groups size (w "scan_out") []
    step_bias := matOf s.groups m (w "scan_bias") [], rate := ⟨s.groups, fun g => ⟨m, fun h => ∑ j ∈ range 4, w "scan_rate" [g, h, j]⟩⟩, skip := matOf s.groups m (w "scan_skip") [] }
def LatentMoE.read (n : Neurons) (E : StatementLanguage.Experts) (width : ℕ) (w : Layer) : LatentMoE := let e := E.router.experts; let l := E.latent.getD 0; let k := E.expert.count
  { experts := e, top_k := E.router.top, latent := l, hidden := k, shared_hidden := n.count, gain := units (w "scale" [0]), shared_gain := units (w "lift" [0])
    selection_bias := ⟨e, fun c => ∑ j ∈ range 4, w "bonus" [c, j]⟩, latent_input_gain := vecOf width (w "latent_gain") [], shared_input_gain := vecOf width (w "shared_gain") []
    router := matOf e width (w "sorter") [], latent_in := matOf l width (w "latent_in") [], latent_out := matOf width l (w "latent_out") [], shared_up := matOf n.count width (w "shared_up") []
    shared_down := matOf width n.count (w "shared_down") [], up := ⟨e, fun c => ⟨k, fun i => ⟨l, fun j => w "picked_up" [c, j, i]⟩⟩⟩, down := ⟨e, fun c => ⟨l, fun j => ⟨k, fun i => w "picked_down" [c, i, j]⟩⟩⟩ }
end
theorem dot_line (n) (x : ℕ → ℚ) (w l m) : dotQ n x (vecOf m w l) = line n x w l := rfl

variable {width : ℕ} {w : Layer} {last : List ℕ → ℚ} {a : Architecture} {N : ℕ → Layer} {site : Site}
section
variable {K : Scan} {Z : KL.Bf16.Frame} {v : Layer} {x : ℕ → ℕ → ℚ} {X : Vec Input}
open Scan in
theorem scan_eq {s : StateSpace} {t} (hx : ∀ r ≤ t, (X r).normed.get = KL.Bf16.input Z v x r) (n : Floats.held (v "scan_numbers") 0 = (s.heads / s.groups * 64 : ℕ)) (e : Whole (Floats.held (v "scan_numbers") 1)) (d) :
    (Mamba2.read s Z.width v).apply Z.width X t d = Scan.output ⟨s.heads, s.groups⟩ Z v x t d := by
  set M := Mamba2.read s Z.width v
  have p (key l m) {r} (h : r ≤ t) : dotQ Z.width (X r).normed (vecOf m (v key) l) = product Z v x key l r := by rw [dot_line, product, hx r h]
  have cv (key G c l g i) {r} (h : r ≤ t) : (Conv.read Z.width v key G c l).apply G c Z.width X r g i = KL.Bf16.silu (conv Z v x key (l ++ [g] ++ [i]) r) := by
    simp only [Conv.apply, causalConv, Conv.read, linear, rows_get, mat_get, vec_get, cubeAt, matOf, total, silu_eq, conv]
    exact congrArg (fun s => KL.Bf16.silu (s + _)) (sum_congr rfl fun a m => by rw [p _ _ _ (by have := mem_range.1 m; omega)]; rfl)
  have lg (g h) {r} (k : r ≤ t) : M.logSteps Z.width X r g h = log Z v x g h r := by
    simp only [Mamba2.logSteps, rows_get, mat_get, logSoftplus_eq, log, argument, M, Mamba2.read, cubeAt, matOf, p _ _ _ k]; rfl
  have wk (g h) {r} (k : r ≤ t) : M.cumulativeDecay (M.logSteps Z.width X) g h r = walked Z v x g h r := by
    simp only [Mamba2.cumulativeDecay, mat_get]
    induction r with
    | zero => rfl
    | succ r ih => rw [scan_succ, ih (by omega), lg _ _ k, decayStep_eq]; rfl
  have fb (k : ℕ) (g i) {r} (h : r ≤ t) : blockQuantize ((Conv.read Z.width v "scan_bc" s.groups 128 [k]).apply s.groups 128 Z.width X r g) i = unit (floor Z v x k g r) * floored Z v x k g i r := by
    simp only [blockQuantize, vec_get, cv _ _ _ _ _ _ h]; rfl
  have u (g h) : (hornerFraction exp2NegBits12 (depth Z v x g h t) : ℚ) * 2 ^ (-12 - depth Z v x g h t / 2 ^ 20) = asked Z v x g h t / 2 ^ 19 := by
    have r : 0 ≤ (walked Z v x g h t).1 ∧ (walked Z v x g h t).1 < 2 ^ 51 := by cases t <;> simp only [walked, Scan.walk] <;> omega
    obtain ⟨n, e⟩ : ∃ n : ℕ, depth Z v x g h t / 2 ^ 20 = n := Int.eq_ofNat_of_zero_le (by unfold depth; omega)
    have : n ≤ 7 := by unfold depth at e; omega
    simp only [asked, e, Int.toNat_natCast, exp2NegBits12_eq]; push_cast; interval_cases n <;> norm_num <;> ring
  simp only [Mamba2.apply, rows_get, vec_get, mat_get, cube_get, linear, RMSNorm.apply, total, Scan.output]
  generalize M.cumulativeDecay _ = A at wk ⊢; generalize M.logSteps _ _ = L at lg ⊢
  refine sum_congr rfl fun g _ => sum_congr rfl fun c m => ?_
  have y (i) : roundGate (silu (dotQ Z.width (X t).normed (M.z g i)) * (hornerFraction exp2NegBits12 ((A g (i / 64) t).1 / 2 ^ 28) * 2 ^ (-12 - (A g (i / 64) t).1 / 2 ^ 28 / 2 ^ 20) *
      dotQ (t + 1) (fun j => if (A g (i / 64) t).2 - (A g (i / 64) j).2 < 3 then 2 ^ ((L j g (i / 64) + (A g (i / 64) j).1 / 2 ^ 28) / 2 ^ 20 - 8 * ((A g (i / 64) t).2 - (A g (i / 64) j).2)) *
        dotQ 128 (blockQuantize (M.C.apply M.groups 128 Z.width X t g)) (blockQuantize (M.B.apply M.groups 128 Z.width X j g)) else 0)
        (fun j => roundBf16 (M.x.apply M.groups (M.heads / M.groups * 64) Z.width X j g i * (hornerFraction exp2Bits13 (L j g (i / 64) + (A g (i / 64) j).1 / 2 ^ 28) / 2 ^ 13))) +
      M.skip g (i / 64) * hornerFraction exp2NegBits14 (L t g (i / 64) + (A g (i / 64) t).1 / 2 ^ 28) / 2 ^ 14 *
        roundBf16 (M.x.apply M.groups (M.heads / M.groups * 64) Z.width X t g i * (hornerFraction exp2Bits13 (L t g (i / 64) + (A g (i / 64) t).1 / 2 ^ 28) / 2 ^ 13)))) = passed Z v x g t i := by
    have en {j} (k : j ≤ t) : roundBf16 (M.x.apply M.groups (M.heads / M.groups * 64) Z.width X j g i * (hornerFraction exp2Bits13 (L j g (i / 64) + (A g (i / 64) j).1 / 2 ^ 28) / 2 ^ 13)) = entry Z v x g i j := by
      rw [lg _ _ k, wk _ _ k]; exact congrArg (fun s => roundBf16 (s * _)) (cv _ _ _ _ _ _ k)
    have := u g (i / 64); unfold depth at this
    rw [en le_rfl, passed, scanned, roundGate_eq, silu_eq, lg _ _ le_rfl, wk _ _ le_rfl, this, show dotQ _ _ (M.z g i) = product Z v x "scan_z" [g, i] t from p _ _ _ le_rfl, show M.skip g (i / 64) = v "scan_skip" [g, i / 64] from rfl,
      show hornerFraction exp2NegBits14 = falling.at from rfl, height, depth]
    refine congrArg KL.Bf16.blunt (congrArg (HMul.hMul _) (congrArg (· + _) ?_))
    rw [mul_assoc, dotQ, mul_sum (a := unit _)]; refine congrArg _ (sum_congr rfl fun j m => ?_)
    have k : j ≤ t := Nat.le_of_lt_succ (mem_range.1 m)
    have b : dotQ 128 (blockQuantize (M.C.apply M.groups 128 Z.width X t g)) (blockQuantize (M.B.apply M.groups 128 Z.width X j g)) = unit (floor Z v x 1 g t) * unit (floor Z v x 0 g j) * ∑ k ∈ range 128, floored Z v x 1 g k t * floored Z v x 0 g k j := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => (congrArg₂ _ (fb 1 g i le_rfl) (fb 0 g i k)).trans (by ring)
    rw [en k, b, lg _ _ k, wk _ _ k, paired, window, height, depth]; split; swap; · simp
    rw [zpow_sub₀ two_ne_zero, neg_mul, zpow_neg]; ring
  have lt : c < s.heads / s.groups * 64 := mem_range.1 m
  have k : (g * (s.heads / s.groups * 64) + c) / (s.heads / s.groups * 64) = g ∧ (g * (s.heads / s.groups * 64) + c) % (s.heads / s.groups * 64) = c := by
    rw [Nat.div_mod_unique (by omega)]; exact ⟨by ring, lt⟩
  simp only [funext y, y]
  simp only [M, Mamba2.read, vec_get, k, e.units, KL.Bf16.normed, KL.Bf16.factor, dotQ]
  rw [show ∑ i ∈ range 4, v "scan_numbers" [0, i] = _ from n]; rfl
open Experts in
theorem experts_eq {n : Neurons} {E : StatementLanguage.Experts} {l x} {X : Input} (el : E.latent = some l) (live : v "live" = 1) (hx : X.x.get = x) (hn : X.normed.get = KL.Bf16.second Z v x) (hf : X.invRms = KL.Bf16.factor Z (v "numbers2") x)
    (g : Whole (v "scale" [0]) ∧ Whole (v "lift" [0])) (d) : (LatentMoE.read n E Z.width v).apply Z.width X d = Experts.added ⟨0, 0, 0, 0, n.count⟩ Z v x d + Experts.added ⟨E.router.experts, E.router.top, l, E.expert.count, 0⟩ Z v x d := by
  have c : count ⟨E.router.experts, E.router.top, l, E.expert.count, 0⟩ v = E.router.top := by simp [count, live]
  have s (e) : sigmoidLut (dotQ Z.width X.normed (vecOf Z.width (v "sorter") ([] ++ [e]))) = Experts.score Z v x e := by rw [sigmoidLut_eq, hn]; rfl
  have r (j) : roundBf16 (dotQ Z.width (fun c => x c * KL.Bf16.factor Z (v "numbers2") x * vecOf Z.width (v "latent_gain") [] c) (vecOf Z.width (v "latent_in") ([] ++ [j]))) = row Z v x j := rfl
  have m (j) : relu2 (dotQ Z.width (fun c => x c * KL.Bf16.factor Z (v "numbers2") x * vecOf Z.width (v "shared_gain") [] c) (vecOf Z.width (v "shared_up") ([] ++ [j]))) = common Z v x j := rfl
  have pk : ((range E.router.experts).filter fun e => #{a ∈ range E.router.experts | Experts.score Z v x e + ∑ j ∈ range 4, v "bonus" [e, j] < Experts.score Z v x a + ∑ j ∈ range 4, v "bonus" [a, j] ∨
      Experts.score Z v x a + ∑ j ∈ range 4, v "bonus" [a, j] = Experts.score Z v x e + ∑ j ∈ range 4, v "bonus" [e, j] ∧ a < e} < E.router.top) = taken ⟨E.router.experts, E.router.top, l, E.expert.count, 0⟩ Z v x := by
    rw [taken, c]; exact filter_congr fun _ _ => iff_of_eq (congrArg (· < _) (congrArg card (filter_congr fun _ _ => .rfl)))
  simp only [LatentMoE.apply, LatentMoE.read, linear, vec_get, lazy_get, matOf, el, Option.getD_some, hx, hf, g.1.units, g.2.units, s, r, m, pk]
  simp only [Experts.added, gathered, Experts.share, Experts.factor, line, range_zero, sum_empty, zero_add, add_zero, mul_zero, fall, rise, dotQ, vecOf, relu2_eq, roundBf16_eq, List.nil_append]
  rw [add_comm]
end
/-- **Mamba2 as read is the part of the plain program.** -/
theorem Mamba2.read_part {s : StateSpace} {X : Vec Input} {Y : ℕ → Floats.Input} {k t} (hx : ∀ r ≤ t, Alike (X r) (Y r)) (hy : ∀ r ≤ t, Y r = Floats.normed a.width (a.width, Floats.held (N 0 "last/numbers") 1) (N site.layer "gain1") (Y r).x)
    (e : Whole (Floats.held (N site.layer "scan_numbers") 1)) (d) : (Mamba2.read s a.width (N site.layer)).apply a.width X t d = Blend.part a N site k (.stateSpace s) Y t d := by
  have h := scan_eq (Z := Blend.wide a.width) (v := Blend.worded a.width (s.heads / s.groups * 64) (N 0 "last/numbers") (N site.layer)) (x := (Y · |>.x)) (X := X) (s := s)
    (fun r h => by rw [(hx r h).normed, hy r h, KL.Bf16.input, Blend.normed_eq]; simp [Blend.worded, Blend.held_dividing, Blend.wide]) (by simp [Blend.worded, Blend.held_dividing]) (by simpa [Blend.worded, Blend.held_dividing] using e) d
  refine .trans (congrArg (fun M : Mamba2 => M.apply a.width X t d) ?_) h
  simp [Mamba2.read, Conv.read, cubeAt, matOf, vecOf, Blend.worded, Blend.held_dividing, Blend.wide]
/-- **The latent MoE as read is the sum of the two parts.** -/
theorem LatentMoE.read_part {n : Neurons} {E : StatementLanguage.Experts} {l} {X : Input} {Y : ℕ → Floats.Input} {k k' t} (plain : n.gated = false) (el : E.latent = some l) (hx : Alike X (Y t))
    (hy : Y t = Floats.normed a.width (a.width, Floats.held (N 0 "last/numbers") 1) (N site.layer "gain2") (Y t).x)
    (hf : X.invRms = KL.Bf16.inverseRoot a.width (∑ d ∈ range a.width, (Y t).x d * (Y t).x d + Floats.held (N 0 "last/numbers") 1)) (g : Whole (N site.layer "scale" [0]) ∧ Whole (N site.layer "lift" [0])) (d) :
    (LatentMoE.read n E a.width (N site.layer)).apply a.width X d = Blend.part a N site k (.dense n) Y t d + Blend.part a N site k' (.experts E) Y t d := by
  have h := experts_eq (Z := Blend.wide a.width) (v := Blend.worded a.width 0 (N 0 "last/numbers") (N site.layer)) (n := n) el (by simp [Blend.worded]) hx.x
    (by rw [hx.normed, show (Y t).normed = _ from congrArg (·.normed) hy, KL.Bf16.second, Blend.normed_eq]; simp [Blend.worded, Blend.held_dividing, Blend.wide])
    (by rw [hf, KL.Bf16.factor, show ∑ i ∈ range 4, _ = Floats.held _ 0 from rfl, show ∑ i ∈ range 4, Blend.worded _ _ _ _ _ [1, i] = Floats.held _ 1 from rfl]; simp [Blend.worded, Blend.held_dividing, Blend.wide]) (by simpa [Blend.worded] using g) d
  simp only [Blend.part, plain, el, Option.elim, Bool.false_eq_true, if_false]
  refine .trans (congrArg (fun M : LatentMoE => M.apply a.width X d) ?_) h
  simp [LatentMoE.read, matOf, vecOf, Blend.worded, Blend.wide]

/-! ## What the format gives -/
open Spec in
theorem counted_of {T : Tensors} {q : Among} (W : World) (e : W.weights = T) (h : q.Holds T) (u : q.least = 0 ∧ q.unit = 64) {x} (o : Ok x) : Whole (numbers T q.layer q.key (vals x q.ixs)) := by
  subst e; obtain ⟨y, a, b, -⟩ := KL.Bf16.counted_val h o (by omega)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by simpa [u.1] using b.1)
  exact ⟨n, by simpa [u.2] using a⟩
theorem Whole.add {x y} : Whole x → Whole y → Whole (x + y) := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by rw [h, k]; push_cast; ring⟩
open Spec Nemotron in
theorem counted_format {S : Sizes} {Z B nb ne na q st} {T : Tensors} (F : (S.core Z).Format ⟨Z, B, nb, ne, na, q, st⟩ T) {i} (hi : i < Z.layers) :
    Whole (Floats.held (numbers T i "scan_numbers") 1) ∧ Whole (numbers T i "scale" [0]) ∧ Whole (numbers T i "lift" [0]) := by
  obtain ⟨W, -, e, -⟩ := F.2
  have sets (P) (m : P ∈ (S.plan Z).parts) (y) (k : y ∈ P.sets i) := (Core.unhoused (Core.unpinned F)).1 y (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, .tail _ (List.mem_flatMap.2 ⟨P, m, k⟩)⟩))
  have U := sets (S.scan.part Z) (.head _) _ (List.mem_map_of_mem (a := ("scan_numbers", each [KL.Bf16.number, KL.Bf16.piece])) (by simp [Scan.part, Scan.shapes]))
  have k (j) (hj : j ≤ 3) := counted_of W e U ⟨rfl, rfl⟩ ((ok_zero.update (v := KL.Bf16.number) le_rfl).update (v := KL.Bf16.piece) hj)
  refine ⟨?_, by simpa [Experts.part] using counted_of W e (sets (S.experts.part Z) (.tail _ (.head _)) _ (List.mem_of_getElem? (i := 9) rfl)) ⟨rfl, rfl⟩ ok_zero,
    by simpa [Experts.part] using counted_of W e (sets (S.experts.part Z) (.tail _ (.head _)) _ (List.mem_of_getElem? (i := 10) rfl)) ⟨rfl, rfl⟩ ok_zero⟩
  simp only [Floats.held, sum_range_succ, range_zero, sum_empty, zero_add]
  exact (((by simpa using k 0 (by omega) : Whole _).add (by simpa using k 1 (by omega))).add (by simpa using k 2 (by omega))).add (by simpa using k 3 le_rfl)
end KL.Eval.Bf16
