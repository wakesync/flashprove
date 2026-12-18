-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysClaim.lean: the decoding rule scored and the verdict, over the meaning of a program. -/
import KL.ModelVerdict
import KL.SaysKit
namespace KL.Says
open Finset FlashProve KL.Ends
open StatementLanguage hiding Model
open Spec (Tensors)
/-- **What a yes says** of the gaps under the rule scored (spec/ENDS.md, section 9). The class counts sum levels first, then outlier levels. -/
def Within (d : ScoredRule) (r : Request) (gap : ℕ → ℤ) : Prop :=
  let a := d.sumLevels.length + 1; let b := d.outlierLevels.length + 1
  (0 < r.promptLength ∧ r.promptLength < r.length ∧ r.temperature ≤ 320 ∧ (∀ x ∈ r.text, x < d.vocabulary) ∧ (∀ s ∈ d.startToken, r.token 0 = s) ∧ r.length ≤ d.maximumLength) ∧
    (∀ g ∈ d.sumLevels[r.scoreClass % a]?, ∑ t ∈ r.judged, min (gap t) d.clip ≤ ((r.replyLength + d.padding) * g : ℕ)) ∧
    (∀ k ∈ d.outlierLevels[r.scoreClass / a % b]?, #{t ∈ r.judged | d.clip < gap t} ≤ (1 + r.replyLength / d.outlierInterval) * k) ∧ (r.scoreClass / (a * b) % 2 = 1 → gap (r.length - 2) < d.endBound)
def noise (d : ScoredRule) (r : Request) (t v : ℕ) : ℕ := plainNoise d.unitBits (keyAt 256 (r.seed % 2 ^ 256)) t v * r.temperature / 256
def logitAt (m : Meant) (r : Request) (t v : ℕ) : ℤ := ⌊m.logit (r.text.take (t + 1)) t v⌋
def Scored (d : ScoredRule) (m : Meant) (r : Request) : Prop := Within d r fun t => let y := r.token (t + 1)
  largest d.vocabulary fun v => logitAt m r t v - logitAt m r t y + ((noise d r t v : ℤ) - noise d r t y + if v < y then 1 else 0)
/-- **What a verdict says**: the detectors' bits, the first lowest. -/
def Told (G : Safeguards) (m : Meant) (N : SafeguardNumbers (ℕ → ℤ) ℚ) (r : Request) (verdict : ℕ) : Prop :=
  ∃ bits ∈ G.bits m N (r.text.take r.promptLength) (r.text.drop r.promptLength) r.piece, verdict = bits.foldr (·.2.toNat + 2 * ·) 0

def rule (Z : Terms) (rows : ℕ) : ScoredRule := let most := if Z.prompted.isSome then min (rows - Z.question) (promptRows rows - Z.added) else rows - Z.question
  ⟨Z.vocabulary, if Z.shut = 0 then most else min most (Z.shut - Z.added), Z.start, 10, 2816, 128, [0, 4, 8, 16, 32, 64], [0, 1], 1024, 512⟩
theorem upTo_le (Z : Terms) (rows) : Z.upTo rows ≤ rows := by unfold Terms.upTo; split <;> omega
theorem le_upTo {Z : Terms} {n rows} (a : n ≤ rows) (b : Z.shut ≠ 0 → n ≤ Z.shut) : n ≤ Z.upTo rows := by unfold Terms.upTo; split <;> omega
theorem valid_room {r : Request} {Z : Terms} {rows} (V : r.Valid Z) (q : Z.question ≠ 0) (k : Z.rows ≤ rows) : r.length + Z.question ≤ Z.upTo rows := by
  have := V.2.2.2.2.2; rw [if_neg q, Manner.added] at this; exact le_upTo (by omega) fun z => by have := this.2 z; omega
def pooling : ℕ → Pooling | 0 => .afterQuestion | 1 => .anyPosition | 3 => .mean | _ => .lastToken
@[simp] theorem pooling_admits {y} (p : Pooling) : p.toTerm.admits y p.toTerm := by cases p <;> simp
@[simp] theorem flag_admits {y} (b : Bool) : (Term.flag b).admits y (.flag b) := by cases b <;> simp [Term.flag]
@[simp] theorem comparison_admits {y} (p : Comparison) : p.toTerm.admits y p.toTerm := by cases p <;> simp
def probeOf (S : Model) (j : ℕ) : LinearProbe := let x := S.probeAt j
  { reads := (List.range S.body.probes).map (tap (S.body.probes - 1)), bias := x.biased, pooling := pooling x.pool, window := if x.pool = 3 then 1 else x.window
    comparison := match x.compared with | 0 => .sumAtLeast | 1 => .meanAtLeast | _ => .meanAtMost, count := if x.pool = 3 then some 1 else none }
/-- The same on any rows. -/
def anywhere (x : LinearProbe) : StatementLanguage.Term := probeNode (.each (.oneOf [layerNode .any, .word "output"])) (.flag x.bias) x.pooling.toTerm (.number x.window) x.comparison.toTerm (.orWeight x.threshold) (.orWeight x.count)
@[simp] theorem orWeight_admits {y} (x : Option ℤ) : (Term.orWeight x).admits y (.orWeight x) := by rcases x with _ | _ | _ <;> simp [Term.orWeight, Term.integer]
/-- The detector of bit b. -/
def detector (S : Model) (b : ℕ) : String × Detector := let i := (b - S.many - 2) / 2; let x := S.test.bounds.getD (b - S.upper) default
  if S.polls b then if b < S.many then (s!"probe_{b}", .probe (probeOf S b)) else (s!"logit_{b - S.upper}", if x.1 then .logitAtMost x.2 else .logitAtLeast x.2)
  else if b = S.many then ("unclear", .answerIsNot S.clear) else if b = S.many + 1 then ("saturated", .saturation) else if b = S.flags - 1 then ("piece", .piece)
  else if (b - S.many) % 2 = 0 then (s!"pattern_{i}_prompt", .pattern (.tokenTable i 64) .prompt) else (s!"pattern_{i}_output", .pattern (.tokenTable i 64) .output)
def guards (S : Model) : Safeguards := { question := some ⟨S.question, none⟩, detectors := (List.range S.flags).map (detector S) }
def guardNumbers (S : Model) (g : Tensors) : SafeguardNumbers (ℕ → ℤ) ℚ :=
  { question k := (S.number g (2 + k)).toNat
    detector j := { rows := (List.range S.body.probes).map (g 0 "safeguard/words" [·, S.channels * j + ·]), bias := S.figure g (2 * S.many + S.question + j), threshold := S.figure g j, count := S.figure g (S.many + j) }
    tables p state token := let x := g 0 "safeguard/steps" [token, p, state]; (x % 128).toNat + if x < 0 then 128 else 0, textAlone := S.test.bare }
theorem fires_congr {S S' : Model} {g g' j level level' all n} (h : S.toManner = S'.toManner) (k : S.figure g = S'.figure g') (l : level = level') : S.Fires g j level all n ↔ S'.Fires g' j level' all n := by
  simp only [Model.Fires, Model.pooled, Model.Passes, Model.probeAt, Model.many, Model.bias, h, k, l]
theorem detector_admits {S : Model} {b y} (h : ¬b < S.many) : (detector S b).2.toTerm.admits y (detector S b).2.toTerm := by
  have o (x : ℤ) : (Term.integer x).admits y (.integer x) := orWeight_admits (some x)
  simp only [detector, h, if_false]; split_ifs <;> simp [Detector.toTerm, Language.toTerm, o]
theorem detector_rules {S : Model} {b a} (h : ¬b < S.many) : Rule.AllHold ((detector S b).2.rules a) := by simp only [detector, h, if_false]; split_ifs <;> simp [Detector.rules]
theorem flag_one {S : Model} {g Λ Cap r b} {P Q : ℕ → Prop} (h : S.many = 1 ∧ S.test.bounds.length = 0) : S.FlagOf g Λ (fun _ => True) Cap r b (some fun b => if b < S.many then P b else Q b) = if b = 0 then P 0 else S.FlagOf g Λ (fun _ => True) Cap r b := by
  have : S.polls b ↔ b = 0 := by unfold Model.polls Model.flags; omega
  unfold Model.FlagOf; by_cases z : b = 0 <;> simp [this, z, h.1]
/-- The usual eight bits. -/
def stock (S : Model) : Bool := S.many = 1 ∧ S.patterns = 2 ∧ S.test.bounds.length = 0
def usual : List String := ["probe_0", "unclear", "saturated", "pattern_0_prompt", "pattern_0_output", "pattern_1_prompt", "pattern_1_output", "piece"]
theorem fold_bits {α} (n) (f : ℕ → α × Bool) : ((List.range n).map f).foldr (·.2.toNat + 2 * ·) 0 = ∑ b ∈ range n, 2 ^ b * (f b).2.toNat := by
  induction n generalizing f with | zero => rfl | succ n ih => rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons, ih, sum_range_succ', mul_sum, add_comm]; simp [pow_succ', mul_assoc]
theorem greedy_spec (f : ℕ → ℤ) (P : ℕ → Bool) (a : P 0) (n) (h : 0 < n) : let l := (List.range n).filter P; let y := l.foldl (fun b t => if f t ≤ f b then b else t) (l.headD 0)
    y < n ∧ ∀ u < n, P u → f u + (if u < y then 1 else 0) ≤ f y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h; intro l; rw [show l.headD 0 = 0 by simp [l, List.range_succ_eq_map, a]]; simp only [l, zero_add]; clear l h
  induction n with | zero => simp [a] | succ n ih => ?_
  rw [List.range_succ, List.filter_append, List.foldl_append]; generalize List.foldl _ 0 _ = y at *
  cases p : P (n + 1) <;> simp only [List.filter, p, List.foldl, Nat.forall_lt_succ_right (n := n + 1)]; exact ⟨by omega, ih.2, nofun⟩
  split_ifs <;> first | omega | exact ⟨by omega, fun u l k => by have := ih.2 u l k; split_ifs at * <;> omega, by omega⟩
variable {m : Meant} {width logits seen Capped} (A : Agrees m width logits seen Capped) {r : Request}
theorem finds (S g p) (l : List ℕ) : (Language.tokenTable p 64).accepts ((guardNumbers S g).tables p) l ↔ Model.Finds g p l := by
  have k (j) (h : j ≤ l.length) : (l.take j).foldl ((guardNumbers S g).tables p · · % 64) 0 = Model.patternState g p l j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.take_succ_eq_append_getElem h, List.foldl_append, ih (by omega), Model.patternState, List.getD_eq_getElem _ _ h]; simp only [guardNumbers, List.foldl]; split_ifs <;> omega
  simp only [Language.accepts, List.any_eq_true, List.mem_range, decide_eq_true_eq, Model.Finds]
  exact exists_congr fun j => and_congr_right fun h => by rw [k j h.le]; simp only [guardNumbers]; split_ifs <;> omega
theorem within {Z : Terms} {rows gap gap'} (q : Z.question ≠ 0) (l : (∀ x ∈ r.text, x < Z.vocabulary) → ∀ t < r.length - 1, gap' t = gap t) : r.Valid { Z with rows } ∧ r.ScoredBy gap ↔ Within (rule Z rows) r gap' := by
  have v : r.Valid { Z with rows } ↔ 0 < r.promptLength ∧ r.promptLength < r.length ∧ r.temperature ≤ 320 ∧ (∀ x ∈ r.text, x < Z.vocabulary) ∧ (∀ s ∈ Z.start, r.token 0 = s) ∧ r.length ≤ (rule Z rows).maximumLength := by
    simp only [Request.Valid, rule, q, if_false, Manner.added]; have : 0 < promptRows rows := (by unfold promptRows; split_ifs <;> omega); generalize promptRows rows = z at *; generalize (∀ x ∈ r.text, _) = x, (∀ s ∈ Z.start, _) = y; by_cases x <;> by_cases y <;> cases Z.prompted <;> cases Z.shut <;> simp [*] <;> omega
  rw [v]; refine and_congr_right fun ⟨a, b, _, k, _⟩ => ?_
  have n : #r.judged = r.replyLength := by simp only [Request.judged, Request.replyLength, Nat.card_Ico]; omega
  rw [sum_congr rfl fun t h => by rw [l k t (mem_Ico.1 h).2], filter_congr fun t h => by rw [l k t (mem_Ico.1 h).2], l k (r.length - 2) (by omega)]
  have s := sum_le_card_nsmul r.judged (fun t => min (gap t) 2816) 2816 fun _ _ => min_le_right ..; have c := card_filter_le r.judged (2816 < gap ·)
  simp only [Request.ScoredBy, Request.G, Request.K, Request.E, Request.clip, rule, List.length, n, nsmul_eq_mul, Nat.cast_ofNat] at s c ⊢
  refine and_congr ?_ (and_congr ?_ .rfl)
  · have := Nat.mod_lt r.scoreClass (show 0 < 7 by omega); generalize r.scoreClass % 7 = i at *; interval_cases i <;> simp <;> omega
  · have := Nat.mod_lt (r.scoreClass / 7) (show 0 < 3 by omega); generalize r.scoreClass / 7 % 3 = i at *; generalize #_ = z at *; interval_cases i <;> simp <;> omega
theorem largest_congr {n} {f g : Row} (p : 0 < n) (h : ∀ v < n, f v = g v) : largest n f = largest n g :=
  le_antisymm (largest_le p fun v k => h v k ▸ le_largest g k) (largest_le p fun v k => h v k ▸ le_largest f k)
include A
theorem logit_at {t} (h : t < r.length - 1) : logitAt m r t = logits (r.text.take (t + 1)) := funext fun v => by
  have := A.logit (r.text.take (t + 1)) v; rw [List.length_take_of_le (by unfold Request.length at h; omega), Nat.add_sub_cancel] at this; rw [logitAt, this, Int.floor_intCast]
theorem scored {Z : Terms} {rows} (q : Z.question ≠ 0) : r.Valid { Z with rows } ∧ r.ScoredBy (r.gaps (.plain Z.vocabulary logits)) ↔ Scored (rule Z rows) m r := within q fun _ _ h => by rw [logit_at A h]; rfl
open Classical in
theorem told {S : Model} {g verdict} {F : ℕ → Prop} (n : S.body.probes = m.layers + 1) (v : m.vocabulary = S.vocabulary) (h : verdict = ∑ b ∈ range S.flags, if F b then 2 ^ b else 0) (room : 0 < r.length ∧ r.length + S.question ≤ m.context)
    (z : S.ranked) (bar : (0 < m.vocabulary → m.answerable 0) ∧ ∀ l : List ℕ, l.length ≤ r.length + S.question → ∀ y < m.vocabulary, ¬m.answerable y → ∀ v, m.answerable v → m.logit l (l.length - 1) y + 2 ^ 15 ≤ m.logit l (l.length - 1) v) : let all := S.withQuestion g r.text
    (∀ b, F b ↔ S.FlagOf g logits (fun _ => True) Capped r b (some fun b => if b < S.many then S.Fires g b (fun l => ∑ i ∈ range S.body.probes, ∑ c ∈ range width, seen l i c * g 0 "safeguard/words" [i, S.channels * b + c]) all r.length
      else S.Reached logits (m.answerable ·) r (b - S.upper))) → S.marked → Told (guards S) m (guardNumbers S g) r verdict := by
  intro all f mk
  have q : r.text ++ (guards S).questionTokens (guardNumbers S g) = all := rfl
  have some := List.length_pos_iff.1 room.1; have fits : all.length ≤ m.context := by simpa [all, Model.withQuestion, Request.length] using room.2
  simp only [Told, Safeguards.bits, List.take_append_drop, q, Option.mem_def, some, fits.not_gt, or_self, if_false, Option.some.injEq, exists_eq_left']
  have len : r.text.length + ((guards S).questionTokens (guardNumbers S g)).length = all.length := by rw [← q, List.length_append]
  have := List.length_pos_iff.2 some
  have sum (k) (f : ℕ → ℚ) : sumOfScores ((List.range k).map f) = ∑ i ∈ range k, f i := rfl
  generalize (guards S).questionTokens (guardNumbers S g) = Q at *
  rw [h, guards, List.zipIdx_map, show (List.range S.flags).zipIdx = (List.range S.flags).map fun b => (b, b) from List.ext_getElem (by simp) (by simp), List.map_map, List.map_map, fold_bits]
  refine sum_congr rfl fun b _ => (fun {x : Bool} (k : F b ↔ x) => (by cases x <;> simp_all : (if F b then 2 ^ b else 0) = 2 ^ b * x.toNat)) ((f b).trans ?_)
  have level (all : List ℕ) : (probeOf S b).value ((guardNumbers S g).detector b) m all (all.length - 1) = ∑ i ∈ range S.body.probes, ∑ c ∈ range width, seen all i c * g 0 "safeguard/words" [i, S.channels * b + c] + S.bias g b := by
    simp only [LinearProbe.value, probeOf, guardNumbers, List.zip_map', List.map_map, sum, n, Nat.add_sub_cancel, Model.bias]
    rw [sum_congr rfl fun i k => show _ = ∑ c ∈ range width, seen all i c * g 0 "safeguard/words" [i, S.channels * b + c] by simp [A.probe _ i (Nat.le_of_lt_succ (mem_range.1 k))]]; split; exacts [rfl, by simp]
  have out (j) (k : j < r.text.length - r.promptLength) : m.outputLogit (r.text.take r.promptLength) (r.text.drop r.promptLength) j = let y := r.token (r.promptLength + j); if m.answerable y then .some (logits (r.text.take (r.promptLength + j)) y : ℚ) else none := by
    simp [Meaning.outputLogit, ← List.take_add, A.logit, Request.token, -List.length_take]
  clear f h; simp only [Function.comp, Prod.map, id, Model.FlagOf, detector, Option.elim, Model.Reached, Model.Highest, mk, show S.withQuestion g r.text = all from rfl]
  split_ifs <;> simp only [Detector.bit, List.take_append_drop, q, ← finds S, List.any_eq_true, List.mem_range, List.length_drop, decide_eq_true_eq, reduceCtorEq, if_true, if_false]; rotate_left
  iterate 2 exact exists_congr fun j => and_congr_right fun k => by rw [out j k]; dsimp only; split <;> simp [*, ScoreArithmetic.atMost, ScoreArithmetic.ofInteger]
  swap
  · have long : all.length = r.length + S.question := by simp [all, Model.withQuestion, Request.length]
    simp only [guardNumbers, Model.heeded]; split
    · exact exists_congr fun t => and_congr_right fun k => by rw [← q, List.take_append_of_le_length k, ← A.flagged _ _, List.length_take_of_le k]; rfl
    · rw [← long]; exact exists_congr fun t => and_congr_right fun k => by rw [← A.flagged _ _, List.length_take_of_le k]; rfl
  · have c := (Model.ranked_is z).2.2; obtain ⟨a, b⟩ := bar; replace a := a (by omega); replace b y k u := b all (by simp [all, Model.withQuestion, Request.length]) y k u 0 a
    have g := greedy_spec (logits all) m.answerable a _ (show 0 < S.vocabulary by omega); simp only [A.logit, v] at b; norm_cast at b
    simp only [Meaning.misses, Meaning.greedy, ScoreArithmetic.atMost, funext (A.logit all), v, Model.rank_eq, z, bne_iff_ne, true_and, Int.cast_le, decide_eq_true_eq]
    dsimp only at g; generalize List.foldl _ _ _ = y at g ⊢; have o := g.2 0 (by omega) a
    have k (u) (l : u < S.vocabulary) : logits all u + (if u < y then 1 else 0) ≤ logits all y := by by_cases p : m.answerable u; exacts [g.2 u l p, by have := b u l p; split_ifs at * <;> omega]
    exact ⟨fun ⟨u, l, p⟩ e => (k u l).not_gt (e ▸ p), fun e => ⟨y, g.1, by have := k _ c; split_ifs at * <;> omega⟩⟩
  · have at' (i) (k : i < all.length) : (decide (i < m.context) && (probeOf S b).holdsAt ((guardNumbers S g).detector b) m (all.take (i + 1)) i) = decide (S.Passes g b (S.probeAt b).compared (if (S.probeAt b).pool = 3 then i + 1 else (S.probeAt b).window)
        (fun l => ∑ j ∈ range S.body.probes, ∑ c ∈ range width, seen l j c * g 0 "safeguard/words" [j, S.channels * b + c]) (all.take (i + 1))) := by
      have z : (if (probeOf S b).pooling = .mean then i + 1 else min (probeOf S b).window (i + 1)) = min (if (S.probeAt b).pool = 3 then i + 1 else (S.probeAt b).window) (i + 1) := by simp only [probeOf]; rcases (S.probeAt b).pool with _ | _ | _ | _ | _ <;> simp [pooling]
      simp only [LinearProbe.holdsAt, z, sum, Model.Passes, Model.led, List.length_take_of_le k, show i < m.context by omega, decide_true, Bool.true_and, ← level]
      rw [sum_congr rfl fun j o => show _ = (probeOf S b).value _ m ((all.take (i + 1)).take (i + 1 - j)) (((all.take (i + 1)).take (i + 1 - j)).length - 1) by simp at o; congr 1; exacts [by congr 1; omega, by simp; omega]]
      generalize (probeOf S b).value _ m = f; simp only [probeOf]; rcases (S.probeAt b).compared with _ | _ | _ <;> simp [ScoreArithmetic.atMost, ScoreArithmetic.times, guardNumbers]
    simp only [LinearProbe.fires, len, q, decide_eq_true_eq]; unfold Model.Fires Request.length at *; dsimp only
    by_cases z : (S.probeAt b).pool = 3
    · rw [if_pos z, show (probeOf S b).pooling = .mean by simp [probeOf, pooling, z], List.countP_singleton, at' _ (by omega), if_pos z, Nat.sub_add_cancel this]; clear n; simp [probeOf, z]; split <;> simp [*]
    simp only [z, if_false] at at' ⊢; refine iff_of_eq (congrArg₂ _ (by simp [probeOf, z]; rfl) ?_); rw [Model.pooled, show (probeOf S b).pooling = pooling (S.probeAt b).pool from rfl]
    rcases e : (S.probeAt b).pool with _ | _ | n
    · erw [List.countP_singleton]; rw [at' _ (by omega)]; simp [show all.length - 1 + 1 = all.length by omega]
    · rw [List.countP_congr fun i k => by rw [at' i (by have := List.mem_range.1 k; omega)], List.countP_eq_length_filter]; simp [sum_boole]; rfl
    · rw [if_neg nofun, sum_eq_single_of_mem (r.text.length - 1) (mem_range.2 (by omega)) fun t _ _ => if_neg (by omega)]
      rcases n with _ | _ | n <;> first | omega | (erw [List.countP_singleton]; rw [at' _ (by omega)]; simp [show r.text.length - 1 + 1 = r.text.length by omega])
end KL.Says
