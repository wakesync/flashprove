-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysTen.lean: ten bits are the meaning of a program. -/
import KL.SaysHalved
import KL.Lineup
namespace KL.Says
open Finset Spec KL.Ints
open StatementLanguage hiding Model
open KL.Ends (Model)
def endsOf (S : Model) (w : Tensors) : Ends := ⟨S.looked w, (w 0 "head/lines" [·, ·]), (w 0 "head/unused" [·]), S.low, S.width - 1, w 0 "model/gain" [0]⟩
def shape (S : Model) (context : ℕ) (layer : ℕ → List Block) (finalNorm : NormRule := Ints.norm) (headBias := Bias.none) : Architecture :=
  { vocabulary := S.vocabulary, width := S.channels, context, answerable := if S.used < S.vocabulary then .below S.used else if S.framed then .marked else .all
    layers := (List.range (S.body.probes - 1)).map layer, finalNorm, headBias, logitGain := if S.gained then .scalar else .one }
abbrev Means (m : Meant) (S : Model) (w : Tensors) (Flagged := S.Capped w) : Prop := Agrees m S.channels (S.logits w) (fun l i c => S.body.probed w (S.embed w l) i (l.length - 1) c) Flagged
abbrev Marks (m : Meant) (S : Model) (w : Tensors) : Prop := Means m S w fun l => S.Capped w l ∨ S.Clamped w l
theorem ends_logit {S : Model} {w c f n b l v} (h : S.bent = false) : (endsOf S w).logit (shape S c f n b) S.inputs (S.body.out w (S.embed w l) (l.length - 1)) v = S.logits w l v := by
  have : (endsOf S w).loss (shape S c f n b) v = S.loss w v := by unfold Ends.loss shape Model.loss; split_ifs <;> rfl
  rw [Ends.logit, this, Model.logits, Model.headSum, Model.bend, h, Model.gain, shape]; cases S.gained <;> rfl
namespace Ints
def block (parts : List Operation) (floor := false) : Block := { before := norm floor, parts := parts.map ({ operation := · }), streamGain := .scalar }
def forties (position : Position) : Attention := { heads := 40, keyHeads := 8, size := 128, position, scale := some .scalar, firstIsWeight := true }
def routed (expert : Neurons) : Experts := { router := { experts := 128, top := 1, curve := .sigmoid, divisor := .one }, expert, weightOnInput := true }
theorem columns_eq [Ten.Dims] (K) : columns K Ten.Dims.width = K.columns := by cases K <;> first | exact Nat.div_one _ | rfl
theorem line_eq [Ten.Dims] (K) : line K Ten.Dims.width .none = Ten.line K := by funext n w; simp only [line, feature, columns_eq]; rfl
theorem inputs_eq [Ten.Dims] (K : Ten.Coding) : K.features * K.columns - 1 + 1 = K.features * K.columns := Nat.sub_add_cancel (Nat.mul_pos K.sizes.2.2.2.1 K.sizes.2.2.1)
theorem by_heads (a b : ℕ) (f : ℕ → ℕ → ℤ) : ∑ n ∈ range (a * b), f (n % b) (n / b) = ∑ g ∈ range b, ∑ h ∈ range a, f g h := (split a b fun h g => f g h).trans sum_comm
theorem grouped {p n} : group (forties p) n = n / 5 := by simp [group, forties, Grouping.group]
theorem halves (f : ℕ → ℕ → ℤ) : ∑ e ∈ range 128, f (e / 64) (e % 64) = ∑ p ∈ range 2, ∑ c ∈ range 64, f p c := split 2 64 f
theorem forty (f : ℕ → ℕ → ℤ) : ∑ n ∈ range 40, f (n % 5) (n / 5) = ∑ g ∈ range 5, ∑ h ∈ range 8, f g h := (split 8 5 fun h g => f g h).trans sum_comm
def after (a : Architecture) (N : Numbers) (site : Site) (b : Block) (X : ℕ → Input) (t : ℕ) : Stream := rules.leave a N site b (X t) (b.parts.zipIdx.map fun q => rules.part a N site q.2 q.1.operation X t)
def Opens (X : ℕ → Input) (row : ℕ → Row) (N : Scale) : Prop := (X · |>.toRow) = row ∧ ∀ t, (X t).behind = 0 ∧ (X t).coding = N.coding ∧ (X t).less = N.less
def Halves (a : Architecture) (N : Numbers) (f g : Block) (l : List ℕ) (t i : ℕ) : Prop := let X t := rules.enter a N ⟨i, 0⟩ f (rules.before a N l i t).1; let m := after a N ⟨i, 0⟩ f X t
  rules.halves a N ⟨i, 0⟩ f t (X t) m ∨ rules.halves a N ⟨i, 1⟩ g t (rules.enter a N ⟨i, 1⟩ g m) (rules.before a N l (i + 1) t).1
/-- Layers of two blocks, from the rows that open them. -/
theorem means {S : Model} {w c b} {f g : ℕ → Block} {n : NormRule} {N : Numbers} {row : (ℕ → ℕ → ℤ) → ℕ → ℕ → Row} (scale : ℕ → Scale) (some : 0 < S.body.probes) (E : N.toEnds = endsOf S w) (last : N.last = scale (S.body.probes - 1))
    (opens : ∀ i, (N.layer i).norm 0 = scale i ∧ (f i).before = n) (start : ∀ u t, (normed n S.channels (scale 0) ⟨u t, 0, 0⟩).toRow = row u 0 t)
    (step : let a := shape S c (fun i => [f i, g i]) n b; ∀ u i X, i < S.body.probes - 1 → Opens X (row u i) (scale i) →
      ∀ t, let z := after a N ⟨i, 1⟩ (g i) (fun t => rules.enter a N ⟨i, 1⟩ (g i) (after a N ⟨i, 0⟩ (f i) X t)) t; (normed n S.channels (scale (i + 1)) z).toRow = row u (i + 1) t ∧ z.behind = 0)
    (probed : ∀ u i t k, S.body.probed w u i t k = Ten.halfSteps ((scale i).coding.bits + 3) (scale i).less ((row u i t).code k))
    (capped : ∀ u i t, S.body.capped w u i t = if i = 0 then 0 else (row u (i - 1) t).capped)
    (out : ∀ u t a (X : Input) v, a.width = S.channels → a.headBias = b → X.code = (row u (S.body.probes - 1) t).code → X.coding = N.last.coding → X.less = N.last.less → rules.logit a N X v = N.logit a S.inputs (S.body.out w u t) v)
    (plain : S.bent = false := by rfl) {C : List ℕ → Prop} (flag : let a := shape S c (fun i => [f i, g i]) n b; ∀ l, (∀ i < S.body.probes - 1, Opens (fun t => rules.enter a N ⟨i, 0⟩ (f i) (rules.before a N l i t).1) (row (S.embed w l) i) (scale i)) →
      ((S.Capped w l ∨ ∃ i < S.body.probes - 1, Halves a N (f i) (g i) l (l.length - 1) i) ↔ C l) := by exact fun _ _ => or_iff_left fun ⟨_, _, h⟩ => h.elim Bool.false_ne_true Bool.false_ne_true) :
    Means (rules.meaning (shape S c (fun i => [f i, g i]) n b) N) S w C := by
  set a := shape S c (fun i => [f i, g i]) n b
  have len : a.layers.length = S.body.probes - 1 := by simp [a, shape]
  have at' (i) (h : i < S.body.probes - 1) : a.layers.getD i [] = [f i, g i] := layer_at h
  have all (l i) (h : i ≤ S.body.probes - 1) (t) : ((normed n S.channels (scale i) (rules.before a N l i t).1).toRow = row (S.embed w l) i t ∧ (rules.before a N l i t).1.behind = 0) ∧
      ((rules.before a N l i t).2 ↔ (∃ j < i, (row (S.embed w l) j t).capped ≠ 0) ∨ ∃ j < i, Halves a N (f j) (g j) l t j) := by
    induction i generalizing t with
    | zero => exact ⟨⟨by rw [← start]; simp only [Rules.before, rules, E]; rfl, rfl⟩, by simp [Rules.before]⟩
    | succ i ih =>
      replace h : i < _ := h
      rw [Nat.exists_lt_succ_right, Nat.exists_lt_succ_right, or_or_or_comm, Halves, Rules.before, at' i h]
      refine ⟨step _ i (fun t => rules.enter a N ⟨i, 0⟩ (f i) (rules.before a N l i t).1) h (by simp only [rules, opens]; exact ⟨funext fun t => (ih h.le t).1.1, fun t => ⟨(ih h.le t).1.2, rfl, rfl⟩⟩) t, ?_⟩
      rw [← (ih h.le t).2, ← (ih h.le t).1.1, ← (opens i).1, ← (opens i).2]; simp only [List.zipIdx, List.foldl, Rules.block, Bool.or_eq_true, or_assoc]
      exact or_congr_right (or_congr (decide_eq_true_iff.trans (and_iff_right rfl)) (or_congr_right (or_iff_right (by simp [rules]))))
  refine Rules.agrees f (fun i h => ⟨_, at' i (len ▸ h)⟩) fun l => ⟨fun v => ?_, fun i h => funext fun k => ?_, funext fun k => ?_, ?_⟩ <;> simp only [len] at *
  · rw [out (S.embed w l) (l.length - 1) a _ v rfl rfl (by rw [← (all l _ le_rfl _).1.1, ← last]; rfl) rfl rfl, E, ends_logit plain]
  · rw [probed, ← (all l i h.le _).1.1, ← (opens i).1, ← (opens i).2]; rfl
  · rw [probed, ← (all l _ le_rfl _).1.1, ← last]; rfl
  · rw [(all l _ le_rfl _).2, ← flag l fun i h => by simp only [rules, opens]; exact ⟨funext fun t => (all l i h.le t).1.1, fun t => ⟨(all l i h.le t).1.2, rfl, rfl⟩⟩]; refine or_congr_left ?_; simp only [Model.Capped, capped]
    exact ⟨fun ⟨j, h, k⟩ => ⟨j + 1, by omega, by simpa⟩, fun ⟨j, h, k⟩ => ⟨j - 1, by split_ifs at k <;> omega, by split_ifs at k <;> simp_all⟩⟩
end Ints

namespace Ten
open KL.Ten Ints
variable (S : Settings) (base : ℕ) (w : Tensors)
def neurons (H : Ten.Half) : Neurons := { count := H.groups.size * 128, curve := .silu }
def mixer [Dims] (L : Ten.Block) : Attention := { forties (if L.rotary then .rotary (.of false base) 0 128 128 .halves .none else .none) with heads := Dims.heads * Dims.queries, keyHeads := Dims.heads }
def second [Dims] (L : Ten.Block) := block (.dense (neurons L.plain) :: L.router.toList.map fun R => .experts { routed (neurons R.half) with router.experts := Dims.experts })
def program (M : Model) (context : ℕ) : Architecture := shape M context fun i => [block [.attention (mixer base (S.block (i + 1)))], second (S.block (i + 1))]
def scale (N : Ten.Norm) (K : Coding) : Scale := { N with floor := 0, spill := 64, coding := K }
def half (H : Ten.Half) (w : KL.Ints.Layer) (name : String) (under : ℕ → List ℕ) : Ints.Half := let lines key e n k := w (name ++ key) (under e ++ n / 128 :: n % 128 :: k)
  ⟨lines "gate", lines "up", fun e c n => w (name ++ "down") (under e ++ [c, n / 128, n % 128]), fun g x => (H.group g).curve H.stages ((H.group g).gate * x), H.count, H.shift, H.limit (S.bound H) "gate"⟩
/-- Head queries x h + g is the query g of key head h, and entry 64 p + c lies in the half p. -/
def layer (i : ℕ) : Ints.Layer := let L := S.block (i + 1); let w := w (i + 1); let key name n e k := w name ([n, e / 64, e % 64] ++ k)
  { norm b := if b = 0 then scale (S.outer i) S.code else scale L.inner L.code, keep := L.keep, gain b := if b = 0 then L.weight else 1
    heads := { q n e k := w "q" ([n % Dims.queries, n / Dims.queries, e / 64, e % 64] ++ k), k := key "k", v := key "v", firstKey := (key "first_k" · · []), firstValue := (2 ^ L.v.finer * key "first_v" · · [])
               qScale n j := L.q.scale.getD (64 * (Dims.heads * (n % Dims.queries) + n / Dims.queries) + j % 64) 0, kScale n j := L.k.scale.getD (64 * n + j % 64) 0, qShift := L.q.shift, kShift := L.k.shift, shift := L.soft.shift
               fine := L.v.finer ≠ 0, value := L.v, boost := L.boost, near := L.soft.near, curve := L.soft.weight, scale n := L.scale.getD (Dims.heads * (n % Dims.queries) + n / Dims.queries) 0, out c n e := w "o" [c, n % Dims.queries, n / Dims.queries, e / 64, e % 64] }
    half k := match k, L.router with | 1, some R => half S R.half w "routed_" ([·]) | _, _ => half S L.plain w "" fun _ => []
    route := ⟨(w "router" [·, ·]), L.router.elim 0 fun R => R.sigmoid.value R.share, L.router.elim 0 (·.cut L.code), L.router.any (·.half.narrow)⟩ }
def numbers (M : Model) : Numbers :=
  { endsOf M w with layer := layer S w, cos _ _ t c := S.cos.getD (64 * t + c) 0, sin _ _ t c := S.sin.getD (64 * t + c) 0, last := scale (S.outer S.layers.size) S.code, fine := false
                    clamps := if M.clamps then M.start.isSome.toNat else none }
variable {S base w}
theorem shared [Dims] {L n} : group (mixer base L) n = n / Dims.queries := by simp [group, mixer, forties, Grouping.group, Nat.mul_div_cancel_left _ Dims.sizes.2.2.1.1]
theorem adds {H x name under sum e} : (half S H x name under).adds (neurons H) sum e = H.adds sum x name (under e) := funext fun _ => split _ 128 fun g j => H.count g * H.neuron g (sum fun k => x _ (_ ++ g :: j :: k)) (sum fun k => x _ (_ ++ g :: j :: k)) * x _ (_ ++ [_, g, j])
theorem valued {M i} {X : ℕ → Input} (h : ∀ t, (X t).coding = S.code ∧ (X t).less = (S.block (i + 1)).before) (r n e) : let L := S.block (i + 1)
    Ints.valueSum (mixer base L) Dims.width (numbers S w M) i X r n e = Ten.valueSum S L (w (i + 1)) (X · |>.toRow) r [n, e / 64, e % 64] := by
  intro L; simp only [Ten.valueSum, opened, Ten.sums]; rw [← line_eq, ← (h r).1, ← (h r).2]; simp only [Ints.valueSum, numbers, layer]
  by_cases z : L.v.finer = 0 <;> cases r <;> simp [mixer, forties, L, z] <;> rfl
theorem attends {M i t c} {X : ℕ → Input} (h : ∀ t, (X t).coding = S.code ∧ (X t).less = (S.block (i + 1)).before) : let L := S.block (i + 1)
    (X t).carry * (X t).x c + L.weight * (attention (mixer base L) Dims.width (numbers S w M) i X t).sum c = middle S L (w (i + 1)) (X · |>.toRow) t c := by
  intro L
  have turn (t n : ℕ) (y : ℕ → ℕ → ℤ) (e) (m : e ∈ range 128) : Ints.turned (mixer base L) (numbers S w M) i t n (fun e => y (e / 64) (e % 64)) e = rotated S L t (y · (e % 64)) (e / 64) (e % 64) ∧ (paired (mixer base L).position e).1 % 64 = e % 64 := by
    have := mem_range.1 m; unfold Ints.turned rotated mixer; cases L.rotary <;> simp [forties, paired, numbers]
    split_ifs <;> first | omega | (congr; all_goals omega)
  have sc (n) : score (mixer base L) Dims.width (numbers S w M) i X t n = Ten.score S L (w (i + 1)) (X · |>.toRow) t (n % Dims.queries) (n / Dims.queries) := funext fun r => by
    rw [Ten.score, ← halves]; refine (sub_zero _).trans (congrArg (L.boost * ·) (sum_congr rfl fun e m => ?_))
    rw [Ten.query, Ten.key, ← (turn t n (Ten.sums S _ _ "q" t [n % Dims.queries, n / Dims.queries, ·, ·]) e m).1, ← (turn r (n / Dims.queries) (opened S _ _ "k" r [n / Dims.queries, ·, ·]) e m).1, ← (turn t n 0 e m).2]
    simp only [Ten.sums, opened, ← line_eq]; rw [← (h t).1]; conv_rhs => enter [2]; rw [(h t).1, ← (h r).1]
    rw [shared]; cases r <;> rfl
  have va (r n e) : Ints.valueSum (mixer base L) Dims.width (numbers S w M) i X r n e = _ := valued h r n e
  rw [middle, ← by_heads, ← (h t).1, ← (h t).2]
  simp only [Ints.attention]; refine congrArg₂ _ rfl (congrArg₂ _ rfl (sum_congr rfl fun n _ => ?_))
  rw [← halves]; simp only [Ints.mixed, sc, va, shared]; rfl
theorem narrowed (K : Coding) (R : Ten.Router) (f : ℕ → ℤ) : (if R.half.narrow then Ints.dot Dims.width f else Ten.line K (f · + 2 ^ (K.bits - 1))) = R.sum K (f · + 2 ^ ((R.code K).bits - 1)) := by
  unfold Router.sum Router.code; cases R.half.narrow <;> simp [Coding.bits]; rfl
theorem ended {a : Architecture} {M i t} {s : ℕ → Stream} (wide : a.width = Dims.width) (h : (s t).behind = 0) : let L := S.block (i + 1); let N := numbers S w M
    (after a N ⟨i, 1⟩ (second L) (fun t => rules.enter a N ⟨i, 1⟩ (second L) (s t)) t).V = ending L (w (i + 1)) (s t).V := funext fun c => by
  rw [ending]; cases e : (S.block (i + 1)).router <;> simp only [after, rules, second, Ints.block, numbers, layer, e, wide, experts, Ints.routed, adds, Ints.Input.line, Route.sum, Option.toList, List.map, List.zipIdx, List.sum_cons,
    show ∀ H, (neurons H).inputBias = .none from fun _ => rfl, line_eq, Option.any, narrowed, show ∀ r n N, (normed r n N (s t)).behind = 0 from fun _ _ _ => h] <;> simp [add_assoc] <;> rfl
theorem mixes {a : Architecture} {M i t u} {X : ℕ → Input} (wide : a.width = Dims.width) (h : (S.block (i + 1)).before = (S.outer i).less) (k : Opens X (stream S w u i) (scale (S.outer i) S.code)) : let L := S.block (i + 1)
    (after a (numbers S w M) ⟨i, 0⟩ (block [.attention (mixer base L)]) X t).V = middle S L (w (i + 1)) (stream S w u i) t := funext fun c => by
  rw [← k.1, ← attends (base := base) (M := M) fun t => ⟨(k.2 t).2.1, (k.2 t).2.2.trans h.symm⟩, ← wide]
  show _ + (X t).behind c + _ * (_ + 0) = _; rw [(k.2 t).1, add_zero, Pi.zero_apply, add_zero]; rfl
theorem halves {M : Model} {c l t i} (wide : M.channels = Dims.width) (deep : M.body.probes - 1 = S.layers.size) (h : ∀ i < S.layers.size, (S.block (i + 1)).before = (S.outer i).less) (hi : i < S.layers.size) :
    let a := program S base M c; let N := numbers S w M; let f i := block [.attention (mixer base (S.block (i + 1)))]
    (∀ i < S.layers.size, Opens (fun t => rules.enter a N ⟨i, 0⟩ (f i) (rules.before a N l i t).1) (stream S w (M.embed w l) i) (scale (S.outer i) S.code)) →
    (Halves a N (f i) (second (S.block (i + 1))) l t i ↔ (M.clamps ∧ (M.start.isSome → 1 ≤ t)) ∧ Marked S w (M.embed w l) t i) := by
  intro a N f k; replace wide : a.width = Dims.width := wide
  have V (i) (hi : i ≤ S.layers.size) (t) : (rules.before a N l i t).1.V = last S w (M.embed w l) i t := by
    obtain _ | i := i; · rfl
    rw [Rules.before, show a.layers.getD _ [] = _ from layer_at (deep ▸ hi), last, ← mixes (base := base) (M := M) wide (h _ hi) (k _ hi)]
    exact ended (s := after a N ⟨i, 0⟩ (f i) fun t => rules.enter a N ⟨i, 0⟩ (f i) (rules.before a N l i t).1) wide rfl
  have n (Z : Ten.Norm) (K : Coding) (s) : (normed (Ints.norm false) a.width (scale Z K) s).halved ↔ Z.Halved (K.bits + 3) s.V := decide_eq_true_iff.trans (by rw [wide]; rfl)
  have on : N.clamps.any (· ≤ t) ↔ M.clamps ∧ (M.start.isSome → 1 ≤ t) := by simp only [N, numbers]; cases M.clamps <;> cases M.start <;> simp
  have len : a.layers.length = S.layers.size := by simp [a, program, shape, deep]
  have v := valued (base := base) (w := w) (M := M) (fun t => ⟨((k i hi).2 t).2.1, ((k i hi).2 t).2.2.trans (h i hi).symm⟩) t
  simp only [(k i hi).1] at v
  simp only [Halves, Ten.Marked, ← V i hi.le, ← V _ hi, ← mixes (base := base) (M := M) wide (h i hi) (k i hi), ← n, ← v, ← on]
  refine .trans (or_congr (Bool.and_eq_true_iff.trans (and_congr_right' ?_)) (Bool.and_eq_true_iff.trans (and_congr_right' ?_))) and_or_left.symm
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Site.mk.injEq, zero_ne_one, and_false, false_and, or_false, f, Ints.block, List.map, List.any, valuesHalved, Bool.false_eq_true]; rw [← wide]; rfl
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Site.mk.injEq, and_iff_left rfl, len]
  refine or_congr (or_iff_left ?_) (and_congr_right fun e => by rw [show S.outer (i + 1) = S.outer S.layers.size by congr; omega]; rfl)
  unfold second; cases (S.block (i + 1)).router <;> exact Bool.false_ne_true
theorem clamped {M : Model} {l} (z : S.longer = none) (ok : S.ok) (F : (body S).Format w) (y : M.limits = Ends.tenLimits S) (marks : M.clamps → S.marking ∧ (Ends.tenLimits S).ticks ≠ 0) :
    (∃ i < S.layers.size, (M.clamps ∧ (M.start.isSome → 1 ≤ l.length - 1)) ∧ Marked S w (M.embed w l) (l.length - 1) i) ↔ M.Clamped w l := by
  rw [Model.Clamped, Model.ticks]; split_ifs with c; swap; · simp [c]
  obtain ⟨_, _, e, all⟩ := Ends.ten_marks (marks c).2
  rw [y, e, Every.limits_none z, show 1 < l.length ↔ 1 ≤ l.length - 1 by omega]
  exact .trans ⟨fun ⟨i, a, b, c⟩ => ⟨b.2, i, a, c⟩, fun ⟨b, i, a, d⟩ => ⟨i, a, ⟨c, b⟩, d⟩⟩ (and_congr_right' (marks_iff ok (marks c).1 F all ..).symm)
theorem means (z : S.longer = none) (ok : S.ok) (B q context low) (F : (body S).Format w) (marks : Ends.Manner.clamps q → S.marking ∧ (Ends.tenLimits S).ticks ≠ 0) : let M := { (Model.ofTen S (body S)).at B q with low }; Marks (rules.meaning (program S base M context) (numbers S w M)) M w :=
  have h i m := ((of_decide_eq_true ok).2.2.2.2.2.2 i m).2
  have wide : Model.channels { (Model.ofTen S (body S)).at B q with low } = Dims.width := channel_size
  Ints.means (S := { (Model.ofTen S (body S)).at B q with low }) (w := w) (row := stream S w) (fun i => scale (S.outer i) S.code) (Nat.succ_pos _) rfl rfl (fun _ => ⟨rfl, rfl⟩) (fun _ _ => by rw [wide]; rfl)
    (fun u i X hi k t => by rw [wide]; refine ⟨congrArg ((S.outer (i + 1)).row _) ((ended wide rfl).trans (congrArg _ ?_)), rfl⟩; exact mixes wide (h i hi) k) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun u t a X v k b c d _ => by
      have (K : Coding) (E : Ends) (n) : E.logit a (K.features * columns K Dims.width) (fun k => feature K Dims.width n (k / columns K Dims.width) (k % columns K Dims.width)) = E.logit a (K.features * K.columns - 1 + 1) fun k => K.feature n (k / K.columns) (k % K.columns) := by
        simp only [feature, inputs_eq, columns_eq]; rfl
      simp only [rules, k.trans wide, b, c, d]; exact congrFun (this ..) v) rfl fun l k => by
    exact or_congr_right ((exists_congr fun i => and_congr_right fun hi => halves (M := { (Model.ofTen S (body S)).at B q with low }) wide rfl h hi k).trans (clamped z ok F rfl marks))
end Ten
end KL.Says
