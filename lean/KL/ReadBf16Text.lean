-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadBf16Text.lean: the network in a bf16 frame is written as the frame's text allows. -/
import KL.ReadBf16Frame
import KL.DslWalkFloatsOk
import KL.PinHolds
namespace KL.Eval.Bf16
open StatementLanguage hiding Model Layer Decimal Position
open KL.Bf16 (Layer Frame)
open Says Says.Floats
open Spec (Tensors)
open Dsl (Value)
variable {ρ : String → Value} {G : Dsl.Floats} {width c : ℕ} {N : Layer}
theorem heads_admits {k pos heat scale mask g x} (e : (g = .even) = G.Z.groups) (h : let A := (Attention.read width c G.Z.bound (heads (G.heads k) k g x) N).written
    Admits ρ pos (A.field "pos") ∧ Admits ρ heat (A.field "temperature") ∧ Admits ρ scale (A.field "scale") ∧ Admits ρ mask (A.field "mask")) :
    Admits ρ (G.attention false k pos heat scale mask) (Attention.read width c G.Z.bound (heads (G.heads k) k g x) N).written := by
  simp only [Attention.written, Value.field, List.lookup, String.reduceBEq] at h
  simp only [Dsl.Floats.attention, Attention.written, Admits, FieldsAdmit, Dsl.Floats.sized, Dsl.Floats.nat]
  by_cases z : g = .even <;> simp [Attention.read, heads, z, ← e, Admits] <;> simpa [Attention.read, heads, z] using h
theorem row_admits {k g r} (e : (g = .even) = G.Z.groups) (w : worded ⟨r.position, r.scale, r.factor, (Words.loose G.Z).span⟩) (fixed : ¬Words.free ⟨r.position, r.scale, r.factor, (Words.loose G.Z).span⟩) (far : G.Z.bound → r.factor = none) :
    Admits ρ (G.attention false k (G.position r) (Dsl.Floats.temperature "joint" r.factor) (.word "standard") (if G.Z.bound then .node "chunked" [("length", Dsl.Floats.nat G.Z.turns)] else .word "causal"))
      (Attention.read width c G.Z.bound (heads (G.heads k) k g ⟨r.position, r.scale, r.factor, (Words.loose G.Z).span⟩) N).written := by
  refine heads_admits e ?_
  obtain ⟨P, n, x, f⟩ := r
  simp only [worded, show Words.free ⟨P, _, f, _⟩ = false from Bool.eq_false_iff.2 fixed, Bool.false_and, Bool.false_or, Bool.and_eq_true] at w; replace w := w.2
  split at w; rotate_right; · cases w
  · rcases f with _ | ⟨_ | z, a, b, _ | _, _ | _, _ | _⟩ <;> first | (cases w; done) | skip
    all_goals cases y : G.Z.bound <;> simp_all [Attention.written, Attention.read, Position.read, Words.of, heads, Value.field, List.lookup, Dsl.Floats.position, Dsl.Floats.temperature, Dsl.Floats.none, Dsl.Floats.nat, Dsl.Floats.decimal, Admits, FieldsAdmit, optional, Words.loose, chunkOf, LogPosition.written, decimal, decimalOf]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at w; obtain ⟨w, rfl⟩ := w; rename_i s; cases s <;> first | (cases w; done) | skip
    all_goals cases y : G.Z.bound <;> simp [y, Attention.written, Attention.read, Position.read, Words.of, heads, Value.field, List.lookup, Dsl.Floats.position, Dsl.Floats.temperature, Dsl.Floats.scaling, Dsl.Floats.none, Dsl.Floats.nat, Dsl.Floats.decimal, Admits, FieldsAdmit, optional, Words.loose, chunkOf, RoPE.written, decimal, decimalOf]
theorem far_admits {k g} (e : (g = .even) = G.Z.groups) (b : G.Z.bound) : Admits ρ (G.attention false k Dsl.Floats.none (Dsl.Floats.temperature "apart" (G.Z.late 1)) (.word "standard") (.word "causal"))
    (Attention.read width c G.Z.bound (heads (G.heads k) k g (.far (G.Z.late 1))) N).written := by
  refine heads_admits e ?_; unfold Frame.late
  split <;> simp [b, Attention.written, Attention.read, Position.read, Words.of, Words.far, heads, Value.field, List.lookup, Dsl.Floats.temperature, Dsl.Floats.none, Dsl.Floats.nat, Dsl.Floats.decimal, Admits, FieldsAdmit, optional, chunkOf, LogPosition.written, decimal, decimalOf]
theorem loose_admits {k g} (e : (g = .even) = G.Z.groups) (b : G.Z.bound = false) : Admits ρ (G.attention false k .secret .secret .secret (.word "causal")) (Attention.read width c G.Z.bound (heads (G.heads k) k g (.loose G.Z)) N).written := by
  refine heads_admits e ?_
  simp [b, Attention.written, Attention.read, Position.read, Words.of, Words.loose, heads, Value.field, List.lookup, Admits, chunkOf, RotaryTable.written]
theorem mlp_admits {n} : Admits ρ (Dsl.Floats.gated false n) (writtenSiluMLP n) := by simp [Dsl.Floats.gated, writtenSiluMLP, Admits, FieldsAdmit, Dsl.Floats.sized, Dsl.Floats.nat, flag, Value.flag]
theorem moe_admits {b} : Admits ρ (G.single false b) (MoE.read width G.Z.neurons (routed G.Z.experts G.Z.neurons b) N).written := by
  cases b <;> simp [Dsl.Floats.single, MoE.written, MoE.read, MLP.read, routed, Floats.gated, Admits, FieldsAdmit, Dsl.Floats.sized, Dsl.Floats.nat, Dsl.Floats.none, flag, Value.flag, mlp_admits]
variable {X : KL.Bf16.Whole} {w : Tensors} {model : Dsl.Model} (fit : Dsl.Model.Fitting model G) (z : X.Z = G.Z) (F : X.Format w) (ok : X.Z.ok X.B) (formed : Words.formed X.Z)
include fit
theorem facts : (G.Z.sources < 256 ∧ (G.Z.far ≠ [] → G.Z.bound) ∧ G.Z.least ≤ G.Z.width ∧ G.Z.epsilon ≤ 2 ^ 64 * (G.Z.width - 1) + 1) ∧ (G.Z.rows.all Dsl.Floats.worded ∧ (G.Z.bound → G.Z.lone)) ∧ (G.Z.used ≤ G.vocab ∧ 256 ∣ G.vocab ∧ G.vocab ≤ 2 ^ 18) ∧
    ((G.long → G.Z.bound) ∧ (G.Z.bound → G.mix.isNone)) ∧ 0 < G.Z.layers ∧ 0 < G.Z.turns := by
  have h := fit.limits; simp only [Dsl.Floats.limits, List.forall_mem_cons, decide_eq_true_eq] at h; simp only [h, and_self, true_and, and_true]; tauto
theorem plain_rows : plainRows G.Z := ⟨List.all_eq_true.1 (facts fit).2.1.1, (facts fit).2.1.2⟩
include z F ok
theorem key_mem : Strict.keyHeads X w ∈ G.keys ∧ Strict.heads X w = G.heads (Strict.keyHeads X w) := by
  have few : X.Z.sources < 2 ^ 100 := by have := (facts fit).1.1; rw [z]; omega
  refine ⟨?_, by unfold Strict.heads Dsl.Floats.heads; rw [← z]⟩
  obtain ⟨⟨a, b⟩, c⟩ := Strict.keyHeads_fit F ⟨ok, few⟩; unfold Dsl.Floats.keys; rw [← z]
  split_ifs with g e; rotate_right; · simp [Strict.keyHeads, g]
  · have := (c g).1; exact List.mem_range'_1.2 ⟨a, by omega⟩
  obtain ⟨k, lt, even, m⟩ := (F.pins_hold ok).groups g few; have := (F.norms ok.2.1 (.inr ⟨rfl, rfl⟩)).1
  rw [Strict.keyHeads, if_pos ⟨g, by unfold Floats.held; linarith⟩]; dsimp only
  obtain ⟨j, f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun k => decide (X.Even w (k + 1))).2 ⟨k, (List.mem_filter (p := (· + 1 ∈ X.Z.keyHeads))).2 ⟨List.mem_range.2 lt, decide_eq_true (m e)⟩, decide_eq_true even⟩)
  rw [List.find?_append, f]; exact of_decide_eq_true (List.mem_filter.1 (List.mem_of_find?_eq_some f)).2
include formed
theorem first_admits {i far} (hi : i < X.Z.layers) : ∃ f ∈ G.attentions false (Strict.keyHeads X w) i, Admits ρ f (Sublayer.read width c X.Z.bound N (Strict.parts X w far i 0)).written := by
  have far' : X.Z.isFar i → X.Z.bound := fun h => z ▸ (facts fit).1.2.1 (List.ne_nil_of_mem (z ▸ h)); have plain := z ▸ plain_rows fit
  have g : ((if X.Z.groups then Grouping.even else Strict.listed X w far i) = .even) = G.Z.groups := by rw [← z]; cases X.Z.groups <;> simp [Strict.listed]
  simp only [Strict.parts, if_true, Sublayer.read, Sublayer.written, (key_mem fit z F ok).2, Dsl.Floats.attentions]
  generalize (if X.Z.groups then Grouping.even else Strict.listed X w far i) = y at g ⊢; generalize Strict.keyHeads X w = k
  obtain ⟨b, e⟩ | ⟨b, ⟨a, e⟩ | ⟨a, ⟨-, free, -⟩, -⟩⟩ := Words.at_cases F hi formed 1
  · rw [e, if_pos (z ▸ b.2), z]; exact ⟨_, .head _, far_admits g (z ▸ b.1)⟩
  · rw [e, if_neg fun h => b ⟨far' (z ▸ h), z ▸ h⟩, if_pos (z ▸ a), z]; exact ⟨_, .head _, loose_admits g (Bool.eq_false_iff.2 fun y => (lone ((plain_rows fit).2 y)).1 (z ▸ a))⟩
  rw [if_neg fun h => b ⟨far' (z ▸ h), z ▸ h⟩, if_neg (z ▸ a)]
  obtain ⟨j, r, m, t, e⟩ : ∃ j r, X.Z.rows[j]? = some r ∧ G.takes i j ∧ Words.rowIn X.Z (X.Z.pinAt i 1) (KL.Bf16.numbers w i) = some r := by
    unfold Dsl.Floats.takes; rw [← z]
    have any (p : ∀ j < X.Z.rows.length, X.Z.pinAt i 1 = 0 ∨ (X.Z.pinAt i 1).testBit j) : ∃ j r, X.Z.rows[j]? = some r ∧ decide (X.Z.pinAt i 1 = 0 ∨ (X.Z.pinAt i 1).testBit j) = true ∧ Words.rowIn X.Z (X.Z.pinAt i 1) (KL.Bf16.numbers w i) = some r := by
      rcases e : Words.rowIn .. with _ | r; · rw [Words.at, if_neg b, e, Option.elim_none, Words.loose_free] at free; cases free
      obtain ⟨j, l, rfl⟩ := List.getElem_of_mem (Words.rowIn_mem e); exact ⟨j, _, List.getElem?_eq_getElem l, decide_eq_true (p j l), rfl⟩
    by_cases p : X.Z.pinAt i 1 = 0; · exact any fun _ _ => .inl p
    by_cases l : X.Z.lone
    · obtain ⟨j, lt, t⟩ := (((fit.tidy.2 i (z ▸ hi)).2.1 (z ▸ p)).2 :); rw [← z] at lt t; have := (of_decide_eq_true l).1
      exact any fun j' _ => .inr ((show j = j' by omega) ▸ t)
    obtain ⟨r, lt, t, laid⟩ := (F.pins_hold ok).rows i hi ⟨a, b⟩ l p
    obtain ⟨j, f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun r => decide ((X.Z.pinAt i 1).testBit r ∧ X.Z.LaidBy X.Z.rows (.mk fun _ => X.Z.made) (KL.Bf16.numbers w i) r)).2 ⟨r, List.mem_range.2 lt, decide_eq_true ⟨t, laid⟩⟩)
    have lt := List.mem_range.1 (List.mem_of_find?_eq_some f); have := List.find?_some f
    exact ⟨j, _, List.getElem?_eq_getElem lt, decide_eq_true (.inr (of_decide_eq_true this).1), by rw [Words.rowIn, f]; simp [lt]⟩
  rw [Words.at, if_neg b, e, Option.elim_some] at free ⊢; rw [z] at free m ⊢; have m' := List.mem_of_getElem? m
  exact ⟨_, List.mem_map.2 ⟨(r, j), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 m, t⟩, rfl⟩, row_admits g (row_worded (plain_rows fit) m' _) (by simp [free]) fun y => (lone ((plain_rows fit).2 y)).2 r m'⟩
omit formed in
theorem second_admits {i far apart} (hi : i < X.Z.layers) (has : G.has i 2) : ∃ f, [f] ∈ G.halves false i ∧ Admits ρ f (Sublayer.read width c apart N (Strict.parts X w far i 1)).written := by
  have few : X.Z.sources < 2 ^ 100 := by have := (facts fit).1.1; rw [z]; omega
  have pin := (F.pins_hold ok).dense i hi
  simp only [Strict.parts, one_ne_zero, if_false, Strict.halves, Floats.halves, Strict.joined, Dsl.Floats.halves, has, not_true, ← z, List.mem_append]
  by_cases h : X.Z.hidden i = 0; swap; · exact ⟨Dsl.Floats.gated false (X.Z.hidden i), by simp [h], by simpa [h, Sublayer.read, Sublayer.written, MLP.read, Floats.gated] using mlp_admits⟩
  have one {b} := moe_admits (G := G) (ρ := ρ) (width := width) (N := N) (b := b); rw [← z] at one
  obtain d | ⟨d, -⟩ := Floats.whole F ⟨ok, few⟩ hi 0 h
  · have : X.Z.pinAt i 0 ≠ 1 := fun e => by simpa [d, e] using pin ⟨by omega, h⟩
    exact ⟨G.single false false, by simp [h, this], by simpa [h, d, Sublayer.read, Sublayer.written, Floats.gated] using one⟩
  have : X.Z.pinAt i 0 ≠ 0 := fun e => by simpa [d, e] using pin ⟨by omega, h⟩
  cases r : X.Z.routers
  · exact ⟨G.single false true, by simp [h, this], by simpa [h, d, Sublayer.read, Sublayer.written, Floats.gated] using one⟩
  · exact ⟨Dsl.Floats.gated false (2 * X.Z.neurons), by simp [h, this], by simpa [h, d, Sublayer.read, Sublayer.written, MLP.read, Floats.gated] using mlp_admits⟩
omit formed
/-- The frame's variables. -/
def chosen (X : KL.Bf16.Whole) (w : Tensors) (x : String) : Value := if x = "W" then .int (Strict.width X w) else .int (units (Floats.held (KL.Bf16.numbers w 0 "last/numbers") 1))
theorem norm_admits {rule : Norm} {own gain} (e : (rule.bind (·.count) = none) = X.Z.narrow) : ∃ f, ("norm", f) ∈ G.fields false ∧ Admits (chosen X w) f (RMSNorm.read width rule own (KL.Bf16.numbers w 0 "last/numbers") gain).written := by
  refine ⟨_, by simp only [Dsl.Floats.fields, List.mem_cons, Prod.mk.injEq, String.reduceEq, false_and, false_or, true_and, List.not_mem_nil, or_false]; rfl, ?_⟩
  simp only [RMSNorm.read, e, ← z, Dsl.Floats.epsilon]; split <;> rename_i n; swap; · simp [RMSNorm.written, Dsl.Floats.norm, Admits, FieldsAdmit]
  split <;> rename_i p; · simp [RMSNorm.written, Dsl.Floats.norm, Admits, FieldsAdmit, chosen]
  obtain ⟨⟨few, -, -, small⟩, -, -, -, deep, -⟩ := facts fit; rw [← z] at few small deep; have := ok.2.1
  have a := (F.pins_hold ok).epsilon p (by omega); rw [Frame.firstNorm, if_neg deep.ne', (((Strict.narrow F ⟨ok, by omega⟩ deep).2 n).norms 0 _ (.inl ⟨deep, .inl rfl⟩)).2] at a
  simp [RMSNorm.written, Dsl.Floats.norm, Admits, FieldsAdmit, Dsl.Floats.nat, units, Floats.held, a, mul_div_cancel₀]
theorem ends_admit {a : Architecture} {M : ℕ → Layer} {apart} (v : X.ends.vocabulary = G.vocab) (t : Tidy a M) (s : a.vocabulary = X.ends.vocabulary ∧ a.width = Strict.width X w ∧ (a.finalNorm.bind (·.count) = none) = X.Z.narrow)
    (k : ∀ key ∈ ["last/numbers", "head/unused"], M 0 key = KL.Bf16.numbers w 0 key) : ∀ x ∈ scheme.endFields (network G.context apart G.long a M).ends, ∃ f, (x.1, f) ∈ G.fields false ∧ Admits (chosen X w) f x.2 := by
  obtain ⟨⟨few, -, least, -⟩, -, ⟨most, -⟩, -, deep, -⟩ := facts fit; rw [← z] at few least most deep; have P := F.pins_hold ok; have wide := Strict.narrow F ⟨ok, by omega⟩ deep
  have le : used a M ≤ G.vocab := (List.findIdx_le_length ..).trans_eq (List.length_range.trans (s.1.trans v))
  simp only [scheme, schemeWith, network, List.forall_mem_cons, k _ (.head _), s.1, s.2.1, v]
  refine ⟨⟨Dsl.Floats.nat G.vocab, by simp [Dsl.Floats.fields], by simp [Admits, Dsl.Floats.nat]⟩, ⟨Dsl.Floats.nat G.context, by simp [Dsl.Floats.fields], by simp [Admits, Dsl.Floats.nat]⟩, ⟨_, .tail _ (.head _), ?_⟩, ⟨G.width false, by simp [Dsl.Floats.fields], ?_⟩,
    ⟨.word (if G.long then "rounded_scores" else "exact_scores"), by simp [Dsl.Floats.fields], by cases G.long <;> simp [Admits]⟩, norm_admits fit z F ok s.2.2, List.forall_mem_nil _⟩
  · rw [← z]; split <;> rename_i p; · split <;> simp [Admits]
    have e : used a M = X.Z.used := by
      have u (x) (hx : x < G.vocab) : used a M ≤ x ↔ X.Z.used ≤ x := by
        have := (t.unused x (hx.trans_eq (s.1.trans v).symm)).symm.trans ((congrFun (k _ (by simp)) _).trans (P.used p x (hx.trans_eq v.symm))); split_ifs at this with c d d; exacts [iff_of_true c d, absurd this one_ne_zero, absurd this zero_ne_one, iff_of_false c d]
      have := u (used a M); have := u X.Z.used; omega
    rw [e]; split <;> simp [Admits, Dsl.Floats.nat]
  · unfold Dsl.Floats.width; rw [← z]; split <;> rename_i n; swap; · simp [Strict.width, n, Dsl.Floats.sized, Dsl.Floats.nat, Admits]
    obtain ⟨m, b, l⟩ := P.width n least
    have : (m : ℚ) = Strict.width X w := (b.norms 0 _ (.inr ⟨rfl, rfl⟩)).1.symm.trans ((wide.2 n).norms 0 _ (.inr ⟨rfl, rfl⟩)).1
    rw [Admits]; exact ⟨_, rfl, by simp, max_le (Nat.cast_injective (R := ℚ) this ▸ l) wide.1.1, wide.1.2, one_dvd _⟩
include formed
/-- **The network in a frame without further kinds is an instance of the text.** -/
theorem read_instantiates (v : X.ends.vocabulary = G.vocab) (none : G.mix = none) : (read X G.long w).Instantiates model := by
  obtain ⟨-, -, ⟨-, -, few⟩, -, deep, some⟩ := facts fit; rw [← z] at deep some
  have len : (Strict.program X w G.long).layers.length = X.Z.layers := by simp [Strict.program, twoBlocks, Floats.shape]
  have t : Tidy (Strict.program X w G.long) (Strict.numbers X w) := tidy F ⟨ok, v.trans_le (by omega), deep, some⟩ rfl len fun i k m => Strict.kept i (by revert k; decide)
  have count (i key) : ((Option.some (norm (Strict.count X w i key))).bind (·.count) = Option.none) = X.Z.narrow := by unfold Strict.count; cases X.Z.narrow <;> simp [Floats.norm, countOf]
  have has (i) : G.has i 1 ∧ G.has i 2 := by simp [Dsl.Floats.has, none]; decide
  rw [read, show contextOf X.Z G.long = G.context by rw [z]; rfl]
  refine fit.instantiates (ρ := chosen X w) rfl (by simp [Dsl.Floats.fields, scheme, schemeWith]) (key_mem fit z F ok).1 (by simp [network, len, z]) (fun i hi => ?_)
    (ends_admit fit z F ok v t ⟨rfl, rfl, count ..⟩ fun k m => Strict.kept 0 (by revert k; decide)) fun layer m b y => ?_
  · replace hi : i < X.Z.layers := by simpa [network, len] using hi
    obtain ⟨f, p, a⟩ := first_admits (ρ := chosen X w) (width := Strict.width X w) (c := G.context) (N := Strict.numbers X w i) (far := G.long) fit z F ok formed hi
    obtain ⟨g, q, b⟩ := second_admits (ρ := chosen X w) (width := Strict.width X w) (c := G.context) (N := Strict.numbers X w i) (far := G.long) (apart := X.Z.bound) fit z F ok hi (has i).2
    refine ⟨.list [f, g], List.mem_flatMap.2 ⟨f, List.mem_append_left _ (by rwa [if_pos (has i).1]), List.mem_map_of_mem q⟩, ?_⟩
    simpa [network, Strict.program, twoBlocks, Floats.shape, block, Admits, ItemsAdmit, scheme, schemeWith, Function.comp_def] using ⟨a, b⟩
  · simp only [network, List.mem_mapIdx] at m; obtain ⟨i, hi, rfl⟩ := m; simp only [List.mem_mapIdx] at y; obtain ⟨j, hj, rfl⟩ := y
    refine List.forall_mem_singleton.2 ?_; rw [Strict.kept 0 (key := "last/numbers") (by decide)]; refine norm_admits fit z F ok ?_
    simp only [Strict.program, twoBlocks, Floats.shape, List.getElem_map, List.getElem_range] at hj ⊢
    rcases j with _ | _ | _; exacts [count .., count .., by simp at hj]
end KL.Eval.Bf16
