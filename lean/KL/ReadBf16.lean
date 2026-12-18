-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadBf16.lean: the network in a bf16 program and its numbers, and that it runs as they mean. -/
import KL.EvalBf16
import KL.ReadBf16Far
import KL.ReadBf16Mixed
import KL.SeatKit
namespace KL.Eval.Bf16
open Finset
open StatementLanguage hiding Model Layer Decimal Position
open KL.Bf16 (Layer line)
open Says Says.Floats
def Sublayer.read (width context : ℕ) (apart : Bool) (w : Layer) : List Operation → Sublayer
  | [.attention A] => .attention (.read width context apart A w)
  | [.stateSpace s] => .mamba2 (.read s width w)
  | [.dense n, .experts E] => if n.gated then .moe (.read width n.count E w) else .latentMoE (.read n E width w)
  | [.dense n] => .mlp (.read width n.count w)
  | _ => .mlp (.read width 0 w)
def side (j : ℕ) : String := if j = 0 then "1" else "2"
def used (a : Architecture) (N : ℕ → Layer) : ℕ := (List.range a.vocabulary).findIdx (N 0 "head/unused" [·] = 1)
/-- **The network.** -/
def network (context : ℕ) (apart rounded : Bool) (a : Architecture) (N : ℕ → Layer) : Network scheme := let last := N 0 "last/numbers"
  { ends := (⟨a.vocabulary, context, a.width, used a N, if rounded then .rounded_scores else .exact_scores, matOf a.vocabulary a.width (N 0 "embedding/lines"), matOf a.vocabulary a.width (N 0 "head/lines"), .read a.width a.finalNorm last last (N 0 "last/gain")⟩ : Ends)
    layers := a.layers.mapIdx fun i layer => layer.mapIdx fun j b =>
      (⟨.read a.width b.before (N i ("numbers" ++ side j)) last (N i ("gain" ++ side j)), .read a.width context apart (N i) (b.parts.map (·.operation))⟩ : Block) }
def Inner (w : Layer) : Prop := Whole (Floats.held (w "scan_numbers") 1) ∧ Whole (w "scale" [0]) ∧ Whole (w "lift" [0])
/-- What the format gives: whole numbers in norms, and the unused tokens come last. -/
structure Tidy (a : Architecture) (N : ℕ → Layer) : Prop where
  last : Whole (Floats.held (N 0 "last/numbers") 0) ∧ Whole (Floats.held (N 0 "last/numbers") 1)
  norms : ∀ i < a.layers.length, ∀ j k : ℕ, k < 2 → Whole (Floats.held (N i ("numbers" ++ side j)) k)
  unused : ∀ v < a.vocabulary, N 0 "head/unused" [v] = if used a N ≤ v then 1 else 0
  deep : a.layers ≠ []
variable {c : ℕ} {apart rounded : Bool} {a : Architecture} {N : ℕ → Layer} {rows L : ℕ}
/-- The inputs of block b at a site. -/
def Entered (a : Architecture) (N : ℕ → Layer) (i j : ℕ) (b : StatementLanguage.Block) (x : Input) (y : Floats.Input) : Prop := let u := divisor a.width b.before (N i ("numbers" ++ side j)) (N 0 "last/numbers")
  Alike x y ∧ y = normed a.width u (N i ("gain" ++ side j)) y.x ∧ x.invRms = KL.Bf16.inverseRoot u.1 (∑ d ∈ range a.width, y.x d * y.x d + u.2)
theorem same_of {s P} (tidy : Tidy a N) (marked : a.answerable = .marked) (full : [] ∉ a.layers)
    (parts : ∀ i j b, (a.layers.getD i [])[j]? = some b → ∀ (X : Vec Input) Y, ∀ t < rows, (∀ r ≤ t, Entered a N i j b (X r) (Y r)) → ∀ d,
      (Sublayer.read a.width c apart (N i) (b.parts.map (·.operation))).apply (Position.rotaryTables c) (network c apart rounded a N).ends X t d = ((b.parts.map (·.operation)).zipIdx.map fun q => P a N ⟨i, j⟩ q.2 q.1 Y t d).sum) :
    Same ((network c apart rounded a N).run L) ((withParts s P).meaning a N) rows 32 := by
  have whole {rule : Norm} {own : List ℕ → ℚ} (h : ∀ k < 2, Whole (Floats.held own k)) : Whole (divisor a.width rule own (N 0 "last/numbers")).2 ∧ (rule.bind (·.count) ≠ none → Whole (Floats.held own 0)) :=
    ⟨by unfold divisor; split; exacts [tidy.last.2, h 1 one_lt_two], fun _ => h 0 two_pos⟩
  refine .ofBlocks (fun _ (x : Vec ℚ) y => x.get = y) (fun _ => Alike) (fun _ => false) ⟨rfl, List.ext_getElem (by simp [network]) fun _ _ _ => by simp [network], full, tidy.deep⟩ (fun v hv => ?_) (fun _ _ _ => rfl)
    (fun i j x b hx hb z u t ht h => ?_) (fun z u t h => ?_) fun i x y h p => sum_congr rfl fun d _ => by rw [show (withParts s P).probed y d = 2 ^ 32 * y.normed d from rfl, ← h.normed]; rfl
  · have := tidy.unused v hv
    by_cases k : used a N ≤ v <;> simp [Rules.meaning, NumberFormat.meaning, marked, hv, Floats.rules, network, scheme, schemeWith, this, k]
  · have lt : i < a.layers.length := by by_contra k; rw [List.getD_eq_default _ _ (not_lt.1 k)] at hb; cases hb
    obtain rfl : (⟨.read a.width b.before (N i ("numbers" ++ side j)) (N 0 "last/numbers") (N i ("gain" ++ side j)), .read a.width c apart (N i) (b.parts.map (·.operation))⟩ : Block) = x := by
      simp only [network, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some] at hx hb; rw [hb] at hx; exact Option.some.inj hx
    have e (r) (o : r ≤ t) : Entered a N i j b ((RMSNorm.read a.width b.before (N i ("numbers" ++ side j)) (N 0 "last/numbers") (N i ("gain" ++ side j))).apply a.width (z r)) ((withParts s P).enter a N ⟨i, j⟩ b (u r).1) := by
      rw [← h r o]; have := norm_eq (gain := N i ("gain" ++ side j)) (x := z r) (whole (rule := b.before) (tidy.norms i lt j)); exact ⟨this.1, rfl, this.2⟩
    refine ⟨(e t le_rfl).1, funext fun d => (congrFun roundBf16_eq _).trans <| congrArg _ (congr (congrArg _ (congrFun (e t le_rfl).1.x d)) ((parts i j b hb _ _ t ht e d).trans ?_)), by simp [Rules.block, Floats.rules, scheme, schemeWith]⟩
    rw [List.zipIdx_map, List.map_map]; symm; erw [List.map_map]; rfl
  · have e := (norm_eq (gain := N 0 "last/gain") (x := z t) (whole (rule := a.finalNorm) (own := N 0 "last/numbers") fun k _ => by interval_cases k; exacts [tidy.last.1, tidy.last.2])).1
    subst h; refine ⟨rfl, e, fun v hv => ?_⟩
    show ((⌈2 ^ 10 * (_ - 2 ^ 272 * N 0 "head/unused" [v])⌉ : ℤ) : ℚ) = (⌈2 ^ 10 * (dotQ _ _ _ - if used a N ≤ v then 2 ^ 272 else 0)⌉ : ℤ)
    rw [tidy.unused v hv, mul_ite, mul_one, mul_zero]; exact congrArg (fun y : ℕ → ℚ => ((⌈2 ^ 10 * (line a.width y _ [v] - _)⌉ : ℤ) : ℚ)) e.normed.symm
/-- The words are the language's, and a factor that stands apart begins past the context. -/
def Fine (c : ℕ) (apart : Bool) (a : Architecture) : Prop := ∀ layer ∈ a.layers, ∀ b ∈ layer, ∀ q ∈ b.parts, ∀ A, q.operation = .attention A → worded (.of A) ∧ (apart → ∀ f ∈ A.queryFactor, c + f.offset ≤ f.step)
theorem site {i j : ℕ} {b} (h : (a.layers.getD i [])[j]? = some b) : i < a.layers.length ∧ a.layers.getD i [] ∈ a.layers ∧ b ∈ a.layers.getD i [] ∧ ((a.layers.getD i []).map (·.parts.map Part.operation))[j]? = some (b.parts.map (·.operation)) := by
  have lt : i < a.layers.length := by by_contra k; rw [List.getD_eq_default _ _ (not_lt.1 k)] at h; cases h
  exact ⟨lt, by rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem lt, List.mem_of_getElem? h, by rw [List.getElem?_map, h]; rfl⟩
section
variable {E : Ends} {T} {w : Layer} {X : Vec Input} {Y : ℕ → Floats.Input} {t : ℕ} {width : ℕ} (e : E.d_model = width)
include e
theorem gated_eq {l} (k : Floats.takes 0 [[.attention (heads 0 0 .even)], l]) (h : Alike (X t) (Y t)) (d) {f : Operation × ℕ → ℚ} (f₁ : ∀ n k, n.gated → f (.dense n, k) = dense width w n (Y t) d)
    (f₂ : ∀ M k, M.latent = none → f (.experts M, k) = experts width w M (Y t) d) : (Sublayer.read width c apart w l).apply T E X t d = (l.zipIdx.map f).sum := by
  unfold Floats.takes at k; split at k; swap; · cases k
  rename_i n more z; cases z; obtain ⟨-, g, few, k⟩ := of_decide_eq_true k; replace g : n.gated := g ▸ rfl
  rcases more with _ | ⟨M, _ | _⟩; rotate_right; · simp at few
  · simp [Sublayer.read, Sublayer.apply, e, mlp_eq h, f₁ n _ g]
  cases M <;> simp at k; simp [Sublayer.read, Sublayer.apply, e, g, moe_eq h, f₁ n _ g]; exact (f₂ _ _ (congrArg (·.latent) k)).symm
theorem heads_eq {A l rows' n} (k : Floats.takes n [[.attention A], l]) (h : ∀ r ≤ t, Alike (X r) (Y r)) (plain : E.softmax = .exact_scores) (fine : worded (.of A) ∧ (apart → ∀ f ∈ A.queryFactor, c + f.offset ≤ f.step))
    (turns : ¬(Words.of A).free → Fix.Turns (Words.of A).position (Words.of A).scale (Words.of A).factor w rows') (lt : t < c ∧ t < rows' ∧ t < n) (d) :
    (Sublayer.read width c apart w [.attention A]).apply (Position.rotaryTables c) E X t d = attention width w A Y t d := by
  unfold Floats.takes at k; split at k; swap; · cases k
  rename_i z; cases z; obtain ⟨⟨⟨g, near⟩, heard⟩, -⟩ := of_decide_eq_true k
  have near : ∀ m ∈ chunkOf A.mask.span, m = n := by
    obtain u | u := (of_decide_eq_true near).1; exacts [by rw [show A.mask.span = _ from u]; nofun, by rw [show A.mask.span = _ from u.1]; rintro _ ⟨⟩; rfl]
  have table j (o : j ≤ t) {p} := turns_eq (rows := c) (c := c) (t := j) (j := j) (p := p) fine.1 turns (by omega) (by cases u : chunkOf (Words.of A).span; exacts [rfl, by rw [near _ u]; exact (Nat.mod_eq_of_lt (by omega)).symm])
    (fun y f m => by have := fine.2 y f m; omega) (.inl rfl)
  simp only [Sublayer.read, Sublayer.apply, e, plain]
  exact exact_eq h (g ▸ rfl) heard (fun m u => near m u ▸ lt.2.2) (fun p m => (table t le_rfl m).1) (fun j o p m => (table j o m).2) d
end
/-- **Exact scores.** -/
theorem floats_same {rows'} (tidy : Tidy a N) (s : Floats.supports a) (fine : Fine c apart a) (turned : Turned N a rows' fun _ => True) (le : rows ≤ c ∧ rows ≤ rows' ∧ rows ≤ a.context) :
    Same ((network c apart false a N).run L) (Floats.rules.meaning a N) rows 32 := by
  obtain ⟨plain, s⟩ := of_decide_eq_true s
  refine same_of (s := Floats.supports) (P := Floats.rules.part) tidy ((of_decide_eq_true plain).1 ▸ rfl) (fun m => by cases s _ m) fun i j b hb X Y t ht h d => ?_
  obtain ⟨lt, m, m', e⟩ := site hb; have k := s _ m; have f := fine _ m b m'; have u := turned i lt b m'
  generalize List.map _ (a.layers.getD i []) = o at *
  have k' := k; unfold Floats.takes at k'; split at k'; swap; · cases k'
  rcases j with _ | _ | _ <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at e
  · obtain ⟨q, y, z⟩ := List.mem_map.1 (e ▸ List.mem_singleton_self _ :); rw [← e]
    exact (heads_eq rfl k (fun r o => (h r o).1) rfl (f q y _ z) (u q y _ z trivial) (by omega) d).trans (add_zero _).symm
  · rw [← e]; exact gated_eq rfl (by unfold Floats.takes; exact decide_eq_true ⟨by decide, (of_decide_eq_true k').2⟩) (h t le_rfl).1 d (fun _ _ _ => rfl) fun _ _ _ => rfl
/-- **Rounded scores.** -/
theorem remote_same {n} (tidy : Tidy a N) (s : Remote.supports a) (fine : Fine n true a) (turned : Turned N a (a.context / 16) (· ≠ .all)) (le : rows ≤ a.context ∧ 16 ∣ a.context) :
    Same ((network a.context true true a N).run L) (Remote.rules.meaning a N) rows 32 := by
  obtain ⟨plain, s⟩ := of_decide_eq_true s
  refine same_of (s := Remote.supports) (P := Remote.rules.part) tidy ((of_decide_eq_true plain).1 ▸ rfl) (fun m => by cases s _ m) fun i j b hb X Y t ht h d => ?_
  obtain ⟨lt, m, m', e⟩ := site hb; have k := s _ m; have f := fine _ m b m'; have u := turned i lt b m'
  generalize List.map _ (a.layers.getD i []) = o at *
  unfold Remote.takes at k; split at k; swap; · cases k
  rename_i A _; obtain ⟨⟨g, x⟩, k⟩ := of_decide_eq_true k
  rcases j with _ | _ | _ <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at e <;> rw [← e]; swap
  · exact gated_eq rfl k (h t le_rfl).1 d (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain ⟨q, y, z⟩ := List.mem_map.1 (e ▸ List.mem_singleton_self _ :); have c := Nat.mul_div_cancel' le.2
  refine (far_eq (fun r o => (h r o).1) ⟨g ▸ rfl, g ▸ rfl⟩ (x.imp (fun x => ⟨congrArg (·.span) x.1, fun p m => heat_eq x.1 x.2 ⟨by omega, c.ge⟩ m⟩) fun x => ⟨_, ⟨x.1, x.2.1⟩, fun j o p m => ?_⟩) d).trans (add_zero _).symm
  exact turns_eq (f q y _ z).1 (u q y _ z (by rw [x.1]; nofun)) ⟨by omega, Nat.mod_lt _ (by omega), by omega⟩ (by rw [x.1]; rfl) (fun _ => by rw [x.2.1]; nofun) (.inr x.2.1) m
theorem mixes {n l} (k : Blend.mixes n l) : (∃ s, l = [.stateSpace s] ∧ s = Blend.scan s.heads s.groups) ∨ Floats.takes n [l, [.dense (Floats.gated 0)]] := by
  unfold Blend.mixes at k; split at k; exacts [.inl ⟨_, rfl, of_decide_eq_true k⟩, .inr k]
/-- **All kinds.** -/
theorem mixed_same {rows'} (tidy : Tidy a N) (inner : ∀ i < a.layers.length, Inner (N i)) (s : Blend.supports a) (fine : Fine c apart a) (turned : Turned N a rows' fun _ => True) (le : rows ≤ c ∧ rows ≤ rows' ∧ rows ≤ a.context) :
    Same ((network c apart false a N).run L) (Blend.rules.meaning a N) rows 32 := by
  obtain ⟨plain, s⟩ := of_decide_eq_true s
  refine same_of tidy (plain ▸ rfl) (fun m => by cases (s _ m).2) fun i j b hb X Y t ht h d => ?_
  obtain ⟨lt, m, m', e⟩ := site hb; obtain ⟨plain, k⟩ := s _ m; have f := fine _ m b m'; have u := turned i lt b m'
  have bare : b.before = norm := by obtain ⟨_, -, z⟩ := List.mem_map.1 (plain ▸ m' : b ∈ List.map _ _); rw [← z]; rfl
  simp only [Entered, bare] at h; clear plain s; replace k : Blend.takes a.context ((a.layers.getD i []).map (·.parts.map Part.operation)) := k
  generalize List.map _ (a.layers.getD i []) = o at *
  have first {l} (k : Blend.mixes a.context l) (e : l = b.parts.map (·.operation)) (z : j = 0) : (Sublayer.read a.width c apart (N i) l).apply (Position.rotaryTables c) (network c apart false a N).ends X t d = (l.zipIdx.map fun q => Blend.part a N ⟨i, j⟩ q.2 q.1 Y t d).sum := by
    subst z; obtain ⟨s, rfl, k⟩ | k := mixes k
    · exact (Mamba2.read_part (site := ⟨i, 0⟩) (k := 0) (fun r o => (h r o).1) (fun r o => (h r o).2.1) (inner i lt).1 d).trans (add_zero _).symm
    have k' := k; unfold Floats.takes at k'; split at k'; swap; · cases k'
    rename_i z; cases z; obtain ⟨q, y, z⟩ := List.mem_map.1 (e ▸ List.mem_singleton_self _ :)
    exact (heads_eq rfl k (fun r o => (h r o).1) rfl (f q y _ z) (u q y _ z trivial) (by omega) d).trans (add_zero _).symm
  unfold Blend.takes at k; split at k; rotate_right; · cases k
  all_goals rcases j with _ | _ | _ <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at e <;> rw [← e]
  · exact first k e rfl
  · exact first (of_decide_eq_true k).1 e rfl
  obtain k | k := (of_decide_eq_true k).2; swap; · exact gated_eq rfl k (h t le_rfl).1 d (fun _ _ g => congrFun (if_pos g) d) fun M _ g => by simp [Blend.part, g]; rfl
  unfold Blend.picked at k; split at k; swap; · cases k
  obtain ⟨p, q⟩ := of_decide_eq_true k; replace p := congrArg (·.gated) p; replace q := congrArg (·.latent) q
  simp only [Sublayer.read, show _ = false from p, Bool.false_eq_true, if_false, List.zipIdx, List.map, List.sum_cons, List.sum_nil, add_zero]
  exact LatentMoE.read_part (site := ⟨i, 1⟩) p q (h t le_rfl).1 (h t le_rfl).2.1 (h t le_rfl).2.2 (inner i lt).2 d
end KL.Eval.Bf16
