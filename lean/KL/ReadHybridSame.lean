-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadHybridSame.lean: the network that is read runs as the program of Super's family. -/
import KL.ReadHybrid
import KL.ReadHybridCurves
import KL.SeatKit
namespace KL.Eval.Hybrid
open Finset
open Nemotron (Layer)
open StatementLanguage (Architecture Site)
def back (x : Row) : Super.Row := ⟨x.code, x.value, x.carry, if x.capped then 1 else 0⟩
theorem back_row (C : NormConstants) (n ε V p e) : back (C.rmsNorm n ε V) = Super.Cut.row ⟨p, C.g, C.a, C.s, C.b, n⟩ ⟨C.ℓ, C.h, e, C.m⟩ ε V := by
  simp only [back, NormConstants.rmsNorm, Super.Cut.row, decide_eq_true_eq, ← not_lt (b := (2 : ℤ) ^ C.b), ite_not]; rfl
theorem flat (a b : ℕ) (f : ℕ → ℕ → ℤ) : ∑ n ∈ range (b * a), f (n / b) (n % b) = ∑ i ∈ range a, ∑ j ∈ range b, f i j := mul_comm a b ▸ Says.split a b f
theorem coded_eq (K : Super.Code) (n) (r : Row) (w : List ℕ → ℤ) (l) : dot (K.forms.length * n) (bytesOf K.forms n (r.code · / 2 ^ K.first)) (fun k => w (l ++ [k / n] ++ [k % n])) = Super.coded K.forms.length n ((back r).feature K) w l := by
  simp only [dot, bytesOf, vec_get, onBits_eq]; exact Says.split _ n fun i c => (back r).feature K i c * w (l ++ [i] ++ [c])
variable {width : ℕ} {w : Layer}
theorem stream_eq (r : Row) (key count place c) : dot (3 * width) (r.bytes width) (codedLines w key count 3 width place c) = Says.Hybrid.read width w (back r) key (place c) := coded_eq Super.streamCode ..
theorem lines_eq (x : ℕ → ℤ) (key count n place c) : dot n x (lines w key count n place c) = Nemotron.line n x (w key) (place c) := rfl
theorem parts {n h c : ℕ} (lt : c < n) : (n * h + c) / n = h ∧ (n * h + c) % n = c := ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt lt]⟩
theorem spread (a b n d : ℕ) (o : ℕ → ℕ → ℕ → ℤ) (W) : ∑ i ∈ range a, ∑ j ∈ range b, Nemotron.line n (o i j) W [d, i, j] = dot (n * (b * a)) (fun c => o (c / n / b) (c / n % b) (c % n)) fun c => W [d, c / n / b, c / n % b, c % n] :=
  (flat a b fun i j => Nemotron.line n (o i j) W [d, i, j]).symm.trans (flat (b * a) n fun h c => o (h / b) (h % b) c * W [d, h / b, h % b, c]).symm
theorem weights_dot (s : Vec ℤ) (t v) : dot (t + 1) (Blockwise.weights ⟨8192, 2048, 22, 5⟩ s t) v = ∑ j ∈ range (t + 1), Says.Menu.Distant.weight t s j * v j := sum_congr rfl fun j m => by rw [weights_eq s (Nat.le_of_lt_succ (mem_range.1 m))]
theorem weights_total (s : Vec ℤ) (t) : total (t + 1) (Blockwise.weights ⟨8192, 2048, 22, 5⟩ s t) = ∑ j ∈ range (t + 1), Says.Menu.Distant.weight t s j := sum_congr rfl fun _ m => weights_eq s (Nat.le_of_lt_succ (mem_range.1 m))
theorem attends {K Q : ℕ} (far : Bool) (pos : 0 < K) (X : Vec Row) (t d) : (attention width w K Q far).update width X t d =
    (if far then Says.Menu.Distant.attention width w else Says.Hybrid.attention width w) (Says.Hybrid.heads (K * Q) K 128) (back <| X ·) t d := by
  have score (H j) : dot 128 (fun c => requantize 9 12 (Says.Hybrid.read width w (back (X t)) "q" [(128 * H + c) / 128 / K, (128 * H + c) / 128 % K, (128 * H + c) % 128])) (fun c => requantize 18 13 (Nemotron.line width (X j).value (w "k") [(128 * (H % K) + c) / 128, (128 * (H % K) + c) % 128])) =
      ∑ c ∈ range 128, Super.clamp 9 11 (Says.Hybrid.read width w (back (X t)) "q" [H / K, H % K, c]) * Super.clamp 18 12 (Nemotron.line width (back (X j)).x (w "k") [H % K, c]) :=
    sum_congr rfl fun c m => by simp only [parts (mem_range.1 m), short_eq (n := 11) (b := 12) (by omega) rfl, short_eq (n := 12) (b := 13) (by omega) rfl]; rfl
  have value (H c) : (128 * H + c % 128) / 128 = H ∧ (128 * H + c % 128) % 128 = c % 128 := parts (Nat.mod_lt _ (by omega))
  cases far <;> simp only [Attention.update, attend, attention, rows_get, vec_get, stream_eq, lines_eq, score, if_true, if_false, Bool.false_eq_true, Says.Hybrid.attention, Says.Menu.Distant.attention, Says.Hybrid.heads, Nat.mul_div_cancel_left _ pos,
    value, ← short_eq (n := 14) (b := 15) (by omega) rfl, falling_eq, spread, weights_total, weights_dot, largest_sup] <;> rfl
theorem picks {each top hidden shared : ℕ} (three : Bool) (r : Row) (d) {Z : Super.Hybrid.Shape} (e : Z.expert + 1 = each) : (moe width w each top hidden shared three).update width r d =
    Says.Hybrid.dense width (Says.Menu.Mixed.counted w) (Says.Hybrid.squared shared) (back r) d + Says.Hybrid.experts width three (Says.Menu.Mixed.counted w) (Says.Hybrid.routed (8 * each) top hidden 1024) (back r) d := by
  subst e
  have u (key) (m : key ∈ ["router_scale", "router", "bonus", "expert_scale", "grade", "down"]) : Says.Menu.Mixed.counted w key = fun l => w key (l.headD 0 / (Z.expert + 1) :: l.headD 0 % (Z.expert + 1) :: l.tail) := by revert key; simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩
  have v (key) (m : key ∈ ["latent", "routed_out", "shared_up", "shared_down", "shared_down_scale"]) : Says.Menu.Mixed.counted w key = w key := by revert key; simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩
  have x : Says.Menu.Mixed.counted w (Super.Experts.upKey three) = fun l => w "up" (l.headD 0 / (Z.expert + 1) :: l.headD 0 % (Z.expert + 1) :: l.tail) := by cases three <;> rfl
  have run (i l) : (256 * i + l % 256) / 256 = i ∧ (256 * i + l % 256) % 256 = l % 256 := parts (Nat.mod_lt _ (by omega))
  have up (L : Row) (e k) : dot ((latentCode three).length * 1024) (bytesOf (latentCode three) 1024 L.code) (codedLines w "up" hidden (latentCode three).length 1024 ([e / (Z.expert + 1), e % (Z.expert + 1)] ++ [·]) k) =
      Super.coded (Super.Experts.bytes three) 1024 ((back L).feature (Super.Experts.latentCode three)) (w "up") [e / (Z.expert + 1), e % (Z.expert + 1), k] := by
    have := coded_eq (Super.Experts.latentCode three) 1024 L (w "up") [e / (Z.expert + 1), e % (Z.expert + 1), k]
    cases three <;> simp only [Super.Experts.latentCode, Bool.false_eq_true, if_false, if_true, pow_zero, Int.ediv_one] at this <;> exact this
  simp (disch := decide) only [Says.Hybrid.experts, Says.Hybrid.dense, u, v, x, show ∀ r key l, Says.Hybrid.read width (Says.Menu.Mixed.counted w) r key l = Super.coded 3 width (r.feature Super.streamCode) (Says.Menu.Mixed.counted w key) l from fun _ _ _ => rfl]
  simp only [MoE.update, moe, vec_get, lazy_get, stream_eq, lines_eq, up, show ∀ (C : NormConstants) n ε V, (C.rmsNorm n ε V).carry = (back (C.rmsNorm n ε V)).step from fun _ _ _ _ => rfl, back_row (p := 0) (e := 5), sigmoid_val, ← short_eq (n := 22) (b := 23) (by omega) rfl, run, show 1024 / 4 = 256 from rfl, words]
  dsimp only [Says.Hybrid.routed, Says.Hybrid.squared, Option.getD_some, Nemotron.line, Super.coded, List.cons_append, List.nil_append, List.headD_cons, List.tail_cons, Super.Experts.braid, Super.Experts.latentCut, Super.Experts.latentBox]
  simp only [show 1024 / 4 = 256 from rfl]; rfl
section
variable (width w) (r : ℕ → Super.Row)
def cv (key : String) (l : List ℕ) (t : ℕ) : ℤ := ∑ a ∈ range 4, w (key ++ "_taps") (l ++ [a]) * (if 3 ≤ t + a then Says.Hybrid.read width w (r (t + a - 3)) key l else 0) + 2 ^ 12 * w (key ++ "_bias") l
def ch (t g s : ℕ) : ℕ := Super.Shorter.choice ((if s = 0 then 16 else 1) * ∑ k ∈ range 128, Super.bcSilu.value (cv width w r "bc" [g, s, k] t) * Super.bcSilu.value (cv width w r "bc" [g, s, k] t))
def bcs (t g s k : ℕ) : ℤ := Nemotron.near (Super.bcSilu.value (cv width w r "bc" [g, s, k] t) * Super.Shorter.factor (ch width w r t g s)) 15
def pd (t j g : ℕ) : ℤ := ∑ k ∈ range 128, bcs width w r t g 1 k * bcs width w r j g 0 k
def lg (g h t : ℕ) : ℤ := Super.logStep.value (w "step_scale" [g, h] * Says.Hybrid.read width w (r t) "step" [g, h] + w "step_bias" [g, h])
def tk (far : Bool) (g h t : ℕ) : Super.Token := ⟨lg width w r g h t + (Super.Shorter.exponent (ch width w r t g 0) + 2 ^ 22 * 44), (if far then Super.fading.value else Super.decaying.value) (lg width w r g h t + 16 * w "rate" [g, h]), Super.Shorter.exponent (ch width w r t g 1) - 2 ^ 22 * 22⟩
def wd (far : Bool) (g h : ℕ) : ℕ → Super.Words := (if far then Super.Low.walk else Super.walk) (w "floor" [g, h]) (tk width w r far g h)
def gn (far : Bool) (t g h : ℕ) : ℤ := Super.gaining.value ((wd width w r far g h t).depth / 16 + (tk width w r far g h t).lift)
def gt (far high : Bool) (t g h c : ℕ) : ℤ := let s := wd width w r far g h; let x j := (Super.xSilu high).value (cv width w r "x" [g, h, c] j); let k := 2 ^ 41 * w "skip" [g, h] / gn width w r far t g h
  Nemotron.near (∑ j ∈ range (t + 1), (if far then Super.Low.reads s t j else (s t).reads (s j)) * (pd width w r t j g * x j) + (if far then 16 * k else k) * x t) (if far then 34 else 30) *
    (Super.zSilu high).value (w "z_scale" [g, h, c] * Says.Hybrid.read width w (r t) "z" [g, h, c])
end
theorem gates {groups members : ℕ} (high far : Bool) (pos : 0 < groups) (eps) (X : Vec Row) (t) : let y := (mamba width w groups members high far eps).gatedScan width (rows X.size fun t => (X t).bytes width) t
    y.1.get = (fun c => gt width w (back <| X ·) far high t (c / 64 / members) (c / 64 % members) (c % 64)) ∧ y.2.get = fun h => gn width w (back <| X ·) far t (h / members) (h % members) := by
  have conv (key count place t c) : (conv width w key count place).apply count width (rows X.size fun t => (X t).bytes width) t c = cv width w (back <| X ·) key (place c) t := by
    simp only [Conv.apply, causalConv, total, conv, rows_get, vec_get, stream_eq]; rfl
  have pick (t s) : (let v k := Super.bcSilu.value (cv width w (back <| X ·) "bc" [(128 * s + k) / 128 / 2, (128 * s + k) / 128 % 2, (128 * s + k) % 128] t); downscaleIndex ((if s % 2 = 0 then 16 else 1) * dot 128 v v)) = ch width w (back <| X ·) t (s / 2) (s % 2) :=
    congrArg (fun x => downscaleIndex (_ * x)) (sum_congr rfl fun k m => by simp only [parts (mem_range.1 m)])
  have two (g : ℕ) : (2 * g / 2 = g ∧ 2 * g % 2 = 0) ∧ (2 * g + 1) / 2 = g ∧ (2 * g + 1) % 2 = 1 := by omega
  have prod (t j g) : (let v t s n k := round (Super.bcSilu.value (cv width w (back <| X ·) "bc" [(128 * s + k) / 128 / 2, (128 * s + k) / 128 % 2, (128 * s + k) % 128] t) * downscale (ch width w (back <| X ·) t g n)) 15
      dot 128 (v t (2 * g + 1) 1) (v j (2 * g) 0)) = pd width w (back <| X ·) t j g := sum_congr rfl fun k m => by simp only [parts (mem_range.1 m), two]; rfl
  have near (f) (a b c : ℕ → ℤ) (j) := walk_near f (fun t => ⟨a t, b t, c t⟩) j
  have low (f) (a b c : ℕ → ℤ) (j) := walk_far f (fun t => ⟨a t, b t, c t⟩) j
  dsimp only at pick prod
  cases far <;> simp only [Mamba2.gatedScan, mamba, conv, rows_get, vec_get, mat_get, cube_get, stream_eq, if_true, if_false, Bool.false_eq_true, Nat.mul_div_cancel_left _ pos, value_val, vector_val, gate_val, gain_val, step_val, decay_near, decay_far,
    pick, show ∀ n (x : ScanState) s i, scan n x s i = walk x s i from fun _ _ _ _ => rfl, near, low, words] <;> simp only [two, prod, reads_far] <;> simp only [reads_near, show ∀ n (a b x : ℕ → ℤ), dot n (fun j => a j * b j) x = ∑ j ∈ range n, a j * (b j * x j) from fun _ _ _ _ => sum_congr rfl fun _ _ => mul_assoc .., pow_zero, one_mul] <;> exact ⟨rfl, rfl⟩
theorem fold {groups members : ℕ} (high far : Bool) (pos : 0 < groups) (eps r t d) : (if far then Says.Menu.Distant.stateSpace width high w else Says.Hybrid.stateSpace width high w) (Says.Hybrid.mixer (groups * members) 64 groups 128 4) eps r t d =
      let y := gt width w r far high t; let γ := gn width w r far t; let L g h := Nemotron.near (Super.root 6 (∑ c ∈ range 64, y g h c * y g h c) * γ g h) 35
      let u g h := Super.Gate.unit high / Super.root 0 (∑ h ∈ range members, L g h * L g h + eps) * γ g h
      ∑ g ∈ range groups, ∑ h ∈ range members, Nemotron.line 64 (fun c => Nemotron.near (y g h c * if high then u g h / 2 ^ 45 else u g h / 2 ^ 47 + 1) (Super.Gate.cut high)) (w (Super.Mamba.last high)) [d, g, h] := by
    cases far <;> simp only [if_true, if_false, Bool.false_eq_true, Says.Hybrid.stateSpace, Says.Menu.Distant.stateSpace, Says.Hybrid.mixer, Nat.mul_div_cancel_left _ pos, gt, gn, wd, tk, lg, pd, bcs, ch, cv, show 4 - 1 = 3 from rfl] <;> rfl
theorem scans {groups members : ℕ} (high far : Bool) (pos : 0 < groups) (eps) (X : Vec Row) (t d) : (mamba width w groups members high far eps).update width X t d =
    (if far then Says.Menu.Distant.stateSpace width high w else Says.Hybrid.stateSpace width high w) (Says.Hybrid.mixer (groups * members) 64 groups 128 4) eps (back <| X ·) t d := by
  have k := gates (width := width) (w := w) (members := members) high far pos eps X t
  have a : (mamba width w groups members high far eps).heads / (mamba width w groups members high far eps).groups = members := Nat.mul_div_cancel_left _ pos
  have part {n h c : ℕ} (m : c ∈ range n) := parts (h := h) (mem_range.1 m)
  simp -iota only [Mamba2.update, rows_get]; generalize (Mamba2.gatedScan ..) t = s at k ⊢
  simp only [fold high far pos, spread, mul_comm members groups, vec_get, k.1, k.2, a]
  generalize gt width w _ far high t = y, gn width w _ far t = γ
  simp +contextual only [dot, part, Super.root, pow_zero, Int.ediv_one]
  cases high <;> rfl
open Says.Menu
open Says.Hybrid (Numbers Stream normed closing)
open Super.Hybrid (Shape shapeOf firstLeast)
def rules (far : Bool) : Says.Rules := { Mixed.rules with part := if far then Distant.rules.part else Mixed.rules.part }
theorem adds (kind key) (X : Vec Row) (t) {far a N site b} {z : ℕ → Stream × Bool} (wide : a.width = width) (k : ∀ x ∈ [key ++ "_keep", key ++ "_least"], N.weights site x = w x) (h : ∀ r, back (X r) = normed (z r).1)
    (C : NormConstants) (p) (u : Mat ℤ) (own : (closed w kind key).apply width X t = let r := C.rmsNorm width (2 ^ p * total 8 (words w (key ++ "_least") 8 ([·]))) (vec width fun c => w (key ++ "_keep") [0] * ((X t).carry * (X t).value c) + u t c); (r, (X t).capped || r.capped))
    (cut : ∃ n, closing b (N.finer site) = (⟨p, C.g, C.a, C.s, C.b, n⟩, key)) (box : (C.ℓ, C.h, C.m) = (12, 2, 8194))
    (sum : ∀ c, (u t c) = ((b.parts.zipIdx.map fun q => (rules far).part a N site q.2 q.1.operation (back <| X ·) t).map (· c)).sum) (mark : site ≠ ⟨0, 0⟩ → (X t).capped → (z t).2) :
    let y := (closed w kind key).apply width X t; let v := (rules far).block a N site b z t; back y.1 = normed v.1 ∧ v.2 = ((z t).2 || y.2) ∧ (y.1.capped → v.2) := by
  obtain ⟨n, cut⟩ := cut; simp only [Prod.mk.injEq, List.forall_mem_cons] at box k
  have e : back ((closed w kind key).apply width X t).1 = normed ((rules far).block a N site b z t).1 := by
    rw [own]; simp only [back_row (p := p) (e := 5), box, sum, funext h, vec_get]
    simp only [Says.Rules.block, rules, Mixed.rules, Says.Hybrid.rules, cut, k, wide, normed, ← show back (X t) = Super.Cut.row .. from h t]; rfl
  have m (x : Row) : (back x).marker ≠ 0 ↔ x.capped := by cases c : x.capped <;> simp [back, c]
  have f : ((rules far).block a N site b z t).2 = ((z t).2 || decide ((site = ⟨0, 0⟩ ∧ (normed (z t).1).marker ≠ 0) ∨ (normed ((rules far).block a N site b z t).1).marker ≠ 0)) := by simp [Says.Rules.block, rules, Mixed.rules, Says.Hybrid.rules]
  simp only [← e, ← h, m] at f
  have g : ((closed w kind key).apply width X t).2 = ((X t).capped || ((closed w kind key).apply width X t).1.capped) := by rw [own]
  refine ⟨e, ?_, fun c => by simp [f, c]⟩
  rw [f, g]; revert mark; by_cases s : site = ⟨0, 0⟩ <;> cases (z t).2 <;> cases (X t).capped <;> simp [s]
attribute [local irreducible] KL.Menu.Mask.live
variable [Menu.Depth] (M : Ends.Model) (w : Spec.Tensors) (Z : Shape) (y : Spec.Tensors)
def blocks (i : ℕ) : List StatementLanguage.Block := let b := Mixed.last (Super.Hybrid.lit y (i + 1) "attention"); if Super.Hybrid.lit y (i + 1) "through" then [b] else [Mixed.mixing, b]
def numbers : Numbers := let on (s : Site) := Super.Hybrid.lit y (s.layer + 1); let mixes s := ¬on s "through" ∧ s.block = 0
  { Says.Menu.ends M w with weights s := let x := y (256 + (s.layer + 1)); if mixes s ∨ on s "attention" then x else Mixed.counted x
                            finer s := on s (if mixes s then "wide" else "three_bytes"), firstEps := firstLeast y, groupEps := Z.least }
variable {M w Z y}
/-- What the ends of a class give. -/
structure Ended (M : Ends.Model) (w : Spec.Tensors) : Prop where
  sizes : M.lines = M.vocabulary ∧ M.channels = 8192 ∧ M.low = 11 ∧ M.width = 32
  bits : ∀ v < M.vocabulary, w 0 "head/unused" [v] = 0 ∨ w 0 "head/unused" [v] = 1
  deep : Menu.depth w ≠ 0
theorem same_of (far) (E : Ended M w) (context L rows) : Same ((read far Z y M.vocabulary context w).run L) ((rules far).meaning (shape M w (blocks Z y)) (numbers M w Z y)) rows 0 := by
  have len : (shape M w (blocks Z y)).layers.length = Menu.depth w := by simp [shape]
  refine .ofMarked (fun s x z => back x = normed z.1 ∧ (s ≠ ⟨0, 0⟩ → x.capped → z.2)) (fun _ x r => back x = r) (fun _ => false) (fun _ => True) (fun _ _ => trivial) ⟨rfl, ?_, ?_, fun e => E.deep (by rw [← len, e]; rfl)⟩ (fun v h => ?_)
    (fun l t _ => ⟨?_, fun k => (k rfl).elim⟩) (fun i j x b hx hb s z t _ h => ?_) (fun s z t h => ⟨rfl, h.1, fun v lt => ?_⟩) fun i x r h p => by simp [← h, scheme, back, read, ends, shape, rules, Mixed.rules, Says.Hybrid.rules]
  · simp only [read, shape, List.map_map]; refine List.map_congr_left fun i _ => ?_; simp only [Function.comp, layer, blocks]; split <;> rfl
  · simp only [shape, List.mem_map, not_exists, not_and, blocks]; intro i _; split <;> nofun
  · replace h : v < M.vocabulary := h
    simp [scheme, read, ends, Says.Rules.meaning, StatementLanguage.NumberFormat.meaning, shape, h, rules, Mixed.rules, Says.Hybrid.rules, numbers, Says.Menu.ends, Says.endsOf]
  · refine (back_row (streamNorm 31 24 29) _ _ _ 42 5).trans ?_
    simp only [rules, Mixed.rules, Says.Hybrid.rules, normed, numbers, Says.Menu.ends, Says.endsOf, Ends.Model.looked, E.sizes]; rfl
  · have lt : i < Menu.depth w := by by_contra c; simp [read, List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := List.map _ (List.range _)) (by simpa using c)] at hx
    rw [show (shape M w (blocks Z y)).layers.getD i [] = _ from Says.layer_at lt] at hb ⊢
    rw [show (read far Z y M.vocabulary context w).layers.getD i [] = _ from Says.layer_at lt] at hx
    suffices k : let u := scheme.apply (read far Z y M.vocabulary context w).ends x s t; let v := (rules far).block (shape M w (blocks Z y)) (numbers M w Z y) ⟨i, j⟩ b z t; back u.1 = normed v.1 ∧ v.2 = ((z t).2 || u.2) ∧ (u.1.capped → v.2) from
      ⟨(h t trivial).1, ⟨k.1, fun _ => k.2.2⟩, k.2.1.trans (by rw [Bool.and_false, Bool.or_false]; rfl)⟩
    have H r := (h r trivial).1; have mark := (h t trivial).2
    have close (m : ¬(¬Super.Hybrid.lit y (i + 1) "through" ∧ j = 0)) : let u := (last far Z (Menu.width w) y (i + 1)).apply (Menu.width w) s t; let v := (rules far).block (shape M w (blocks Z y)) (numbers M w Z y) ⟨i, j⟩ (Mixed.last (Super.Hybrid.lit y (i + 1) "attention")) z t
        back u.1 = normed v.1 ∧ v.2 = ((z t).2 || u.2) ∧ (u.1.capped → v.2) := by
      unfold last Mixed.last; cases c : Super.Hybrid.lit y (i + 1) "attention" <;> simp only [Bool.false_eq_true, if_true, if_false]
      · refine adds _ _ s t rfl (by simp only [numbers, m, c, Bool.false_eq_true, false_or, if_false, List.forall_mem_cons]; exact ⟨rfl, rfl, nofun⟩) H _ 44 _ rfl ⟨_, rfl⟩ rfl (fun d => ?_) mark
        simp only [rows_get, picks _ _ _ (Z := Z) rfl]; cases far <;> simp [rules, Distant.rules, Mixed.rules, Says.Hybrid.rules, numbers, m, c, Says.Ints.block, Mixed.picked, shape, -Bool.not_eq_true]
      · refine adds _ _ s t rfl (by simp [numbers, c]) H _ 42 _ rfl ⟨_, rfl⟩ rfl (fun d => ?_) mark
        rw [attends far Z.keyHead.succ_pos]; cases far <;> simp [rules, Distant.rules, Mixed.rules, Says.Hybrid.rules, numbers, c, Says.Ints.block, shape]
    unfold layer at hx; unfold blocks at hb; by_cases m : Super.Hybrid.lit y (i + 1) "through" <;> simp only [m, if_true, if_false, Bool.false_eq_true] at hx hb
    · rcases j with _ | j <;> cases hx; cases hb; exact close (by simp [m])
    rcases j with _ | _ | j <;> cases hx <;> cases hb; swap; · exact close (by simp)
    have sum (d) : (mamba (Menu.width w) (y (256 + (i + 1))) (Z.group + 1) (Z.head + 1) (Super.Hybrid.lit y (i + 1) "wide") far Z.least).update (Menu.width w) s t d =
        ((Mixed.mixing.parts.zipIdx.map fun q => (rules far).part (shape M w (blocks Z y)) (numbers M w Z y) ⟨i, 0⟩ q.2 q.1.operation (back <| s ·) t).map (· d)).sum := by
      rw [scans _ far Z.group.succ_pos]; cases far <;> simp [rules, Distant.rules, Mixed.rules, Says.Hybrid.rules, numbers, m, Says.Ints.block, Mixed.mixing, shape]
    have fine : (numbers M w Z y).finer ⟨i, 0⟩ = Super.Hybrid.lit y (i + 1) "wide" := by simp [numbers, m]
    unfold first; revert sum fine; cases Super.Hybrid.lit y (i + 1) "wide" <;> intro sum fine
    exacts [adds _ _ s t rfl (by simp [numbers, m]) H _ 42 _ rfl ⟨_, by rw [fine]; rfl⟩ rfl sum mark, adds _ _ s t rfl (by simp [numbers, m]) H _ 54 _ rfl ⟨_, by rw [fine]; rfl⟩ rfl sum mark]
  · replace lt : v < M.vocabulary := lt
    have f (k) : ((s t).bytes (Menu.width w)) k = (normed z.1).feature Super.streamCode (k / Menu.width w) (k % Menu.width w) := by rw [← h.1]; simp only [Row.bytes, bytesOf, vec_get, onBits_eq]; rfl
    simp only [scheme, vec_get, Ends.logits, maskedLogits, rows_get, read, ends, dot, f, rules, Mixed.rules, Says.Hybrid.rules, Says.Ends.logit, Says.Ends.loss, shape, numbers, Says.Menu.ends, Says.endsOf, E.sizes]
    rcases E.bits v lt with e | e <;> simp [e]
/-- **The network that is read runs as the family's program**, in classes up to 8K; same_far past it. -/
theorem same_near (E : Ended M w) (context L rows) : Same ((read false (shapeOf y) y M.vocabulary context w).run L) (Mixed.rules.meaning (Mixed.program M w y) (Mixed.numbers M w y)) rows 0 := same_of false E ..
theorem same_far (E : Ended M w) (context L rows) : Same ((read true (Super.Hybrid.Far.shapeOf y) y M.vocabulary context w).run L) (Distant.rules.meaning (Distant.program M w y) (Distant.numbers M w y)) rows 0 := same_of true E ..
end KL.Eval.Hybrid
