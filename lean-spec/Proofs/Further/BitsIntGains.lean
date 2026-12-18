-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.MemberFramed
import Proofs.Further.BitsIntFree

/-! Without residual gains, int_transformer and int_general don't saturate. -/

namespace KL.Eval
open Dsl Dsl.Value Finset
attribute [local simp] ungain ungainFields ungainItems_eq nought Function.comp_def
@[simp] theorem calm_int (n) : ungain (.int n) = .int n := rfl
@[simp] theorem calm_word (n) : ungain (.word n) = .word n := rfl
@[simp] theorem calm_array (n v) : ungain (array n v) = array n v := by simp [array]
@[simp] theorem calm_array₂ (n m v) : ungain (array₂ n m v) = array₂ n m v := by simp [array₂]
@[simp] theorem calm_array₃ (n m k v) : ungain (array₃ n m k v) = array₃ n m k v := by simp [array₃]
@[simp] theorem calm_format (n m) : ungain (format n m) = format n m := by simp [format]
@[simp] theorem calm_used (n m) : ungain (usedTokens n m) = usedTokens n m := by unfold usedTokens; dsimp only; split_ifs <;> rfl
theorem meets_congr {M M' F : Model} {spec} (a : M'.scheme = M.scheme ∧ M'.width = M.width ∧ M'.depth = M.depth)
    (b : ∀ i, (∀ p st, Require.components M.scheme (M'.blocks i) p st = Require.components M.scheme (M.blocks i) p st) ∧ Require.isCausal (M'.blocks i) = Require.isCausal (M.blocks i) ∧ Require.denseTiles (M'.blocks i) = Require.denseTiles (M.blocks i))
    (h : Require.Meets M spec F) : Require.Meets M' spec F := by
  obtain ⟨r, p, e, h⟩ := h
  refine ⟨r, p, e, fun x m => ?_⟩; have := h x m
  cases x <;> simpa only [Require.Requirement.Holds, a, fun i => (b i).1, fun i => (b i).2.1, fun i => (b i).2.2] using this
/-- No bit is set while each row keeps a property under which blocks set none. -/
theorem never {S : Scheme} {N : Network S} (P : S.Stream → Prop) (first : ∀ x t, P (S.embed N.ends x t))
    (step : ∀ b ∈ N.layers.flatten, ∀ X : Vec S.Stream, (∀ t, P (X t)) → ∀ t, P (S.apply N.ends b (S.norm N.ends b X) t).value ∧ (S.apply N.ends b (S.norm N.ends b X) t).saturated = false)
    (last : ∀ c (X : Vec S.Stream), (∀ t, P (X t)) → ∀ t, (S.finalNorm N.ends c X t).saturated = false) (L text) : (N.run L).saturated text = false := by
  have fold (l : List S.Block) (k : l ⊆ N.layers.flatten) (s : Vec (Marked S.Stream)) (x : ∀ t, P (s t).value ∧ (s t).saturated = false) : ∀ t, P ((l.foldl N.step s) t).value ∧ ((l.foldl N.step s) t).saturated = false := by
    induction l generalizing s with
    | nil => exact x
    | cons B l ih =>
      refine ih (fun _ m => k (.tail _ m)) _ fun t => ?_
      have := step B (k (.head _)) (vec s.size fun t => (s t).value) (fun t => (x t).1) t
      exact ⟨this.1, Bool.or_eq_false_iff.2 ⟨(x t).2, this.2⟩⟩
  simp only [Network.run, Network.tap, List.getElem?_length, Option.bind_none, Network.streams, List.take_length]
  have := fold _ (.refl _) (vec text.length fun t => (S.embed N.ends (vec text.length (text.getD · 0)) t, false)) fun t => ⟨first _ t, rfl⟩
  exact Bool.or_eq_false_iff.2 ⟨(this _).2, last _ _ (fun t => (this t).1) _⟩

namespace General
def RMSNorm.ungain (N : RMSNorm) : RMSNorm := { N with residual_gain := N.residual_gain.map fun _ => 0 }
def Block.ungain : Block → Block | .attention A => .attention { A with norm := A.norm.ungain } | .tiledMLP M => .tiledMLP { M with norm := M.norm.ungain }
def calmed (N : Network scheme) : Network scheme := ⟨{ (N.ends : Ends) with embedding_norm := (N.ends : Ends).embedding_norm.ungain }, N.layers.map (·.map Block.ungain)⟩
@[simp] theorem calm_norm (N : RMSNorm) : ungain N.written = N.ungain.written := by obtain ⟨_, _, _ | _⟩ := N <;> simp [RMSNorm.written, RMSNorm.ungain, Value.int]
@[simp] theorem calm_linear (n) : ungain (linear n) = linear n := by simp [linear]
@[simp] theorem calm_coded (n) : ungain (coded n) = coded n := by simp [coded]
@[simp] theorem calm_head (n) (x : HeadScale) : ungain (x.written n) = x.written n := by cases x <;> simp [HeadScale.written]
@[simp] theorem calm_out (n) (x : OutScale) : ungain (x.written n) = x.written n := by rcases x with _ | ⟨_, _, _, _ | _⟩ <;> simp [OutScale.written]
theorem calm_block (B : Block) : scheme.written B.ungain = ungain (scheme.written B) := by
  cases B <;> rename_i A
  · show Attention.written _ = ungain A.written
    cases p : A.pos <;> cases m : A.mask <;> simp [Attention.written, RoPE.written, p, m]
  · show TiledMLP.written _ = ungain A.written
    simp [TiledMLP.written, Router.written]
theorem norm_calm {N : RMSNorm} {e k l} (h : N.InBounds e k l) : N.ungain.InBounds e k l :=
  let ⟨a, b, c, _, d, _, L, p, q, r, _⟩ := h; ⟨a, b, c, 0, by simp [RMSNorm.ungain, d], by simp [IsUnsigned], L, p, q, r, by simp⟩
theorem member_calmed {spec} {N : Network scheme} (free : ∀ m ∈ spec.families, Value.Free m.value.parts) (h : IsMember spec (.general N)) : IsMember spec (.general (calmed N)) := by
  obtain ⟨m, a, is, paid, h, x, t, rope, ω, η, ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩, ⟨q, e, r⟩, u⟩ := h
  refine ⟨m, a, inst_calm (free m a) is (fun _ => rfl) ?_ ?_, meets_congr (M := N.written) ⟨rfl, rfl, ?_⟩ (fun i => ?_) paid, h, x, t, rope, ω, η, ⟨p₁, p₂, p₃, p₄, by simpa [calmed] using p₅, p₆⟩, ⟨q, e, norm_calm r⟩, List.forall_mem_map.2 fun y k => ?_⟩
  · simp only [calmed, List.map_map, Function.comp_def, ungain, ungainItems_eq]; exact List.map_congr_left fun _ _ => congrArg _ (List.map_congr_left fun _ _ => calm_block _)
  · show Ends.written _ = (Ends.written _).map _
    simp [Ends.written, embeddingAndHead, calmed]
  · simp [Model.depth, Model.layers, Model.field, Model.value, Network.written, Value.field, Value.most, calmed]
  · rw [Menu.blocks_at, Menu.blocks_at, calmed, List.getElem?_map]; cases k : N.layers[i]?; · exact ⟨fun _ _ => rfl, rfl, rfl⟩
    obtain ⟨A, M, rfl, -⟩ := u _ (List.mem_of_getElem? k)
    refine ⟨fun _ _ => ?_, ?_, ?_⟩ <;> computes
  · obtain ⟨A, M, rfl, s, l, B, z, ⟨w, K, θ, b₁, b₂, τ, f₁, f₂, f₃, ν, o, lq, lk, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₀⟩, d, K', n, F, ν', l₁, l₂, l₃, T, d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₀⟩ := u y k
    exact ⟨_, _, rfl, s, l, B, z, ⟨w, K, θ, b₁, b₂, τ, f₁, f₂, f₃, ν, o, lq, lk, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, by simp [RMSNorm.ungain, c₉], c₀⟩, d, K', n, F, ν', l₁, l₂, l₃, T, d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, norm_calm d₀⟩
theorem uncapped (N : RMSNorm) (a b c d V U) : (N.ungain.apply a b c d V U).capped = false := by
  obtain ⟨_, _, _ | _⟩ := N <;> simp [RMSNorm.apply, RMSNorm.ungain, round]
theorem unsaturated (N : Network scheme) (L text) : ((calmed N).run L).saturated text = false := by
  refine never (N := calmed N) (fun X : Row => X.capped = false) (fun _ _ => uncapped ..) (fun b m X x t => ⟨?_, x t⟩) (fun c X x t => Bool.and_eq_false_iff.2 (.inr (x t))) L text
  obtain ⟨B, -, rfl⟩ := List.mem_map.1 ((List.map_flatten.symm : (calmed N).layers.flatten = (N.layers.flatten : List Block).map Block.ungain) ▸ m)
  cases B <;> exact uncapped ..
end General

namespace Transformer
open KL.Eval.Int
def _root_.KL.Eval.Int.RMSNorm.ungain (N : RMSNorm) : RMSNorm := { N with residualGain := N.residualGain.map fun _ => 0 }
def _root_.KL.Eval.Int.Block.ungain : Int.Block → Int.Block
  | .attention A W => .attention { A with norm := A.norm.ungain } W | .feedForward B p q r => .feedForward { B with residual := { B.residual with norm := B.residual.norm.ungain } } p q r
def calmed (N : Network scheme) : Network scheme :=
  ⟨{ (N.ends : WeightedEnds) with embedding := { (N.ends : WeightedEnds).embedding with norm := (N.ends : WeightedEnds).embedding.norm.ungain } }, N.layers.map (·.map Int.Block.ungain)⟩
@[simp] theorem calm_nat (n) : ungain (nat n) = nat n := rfl
@[simp] theorem calm_vector (n v) : ungain (vector n v) = vector n v := by simp [vector, Int.along]
@[simp] theorem calm_matrix (n m v) : ungain (matrix n m v) = matrix n m v := by simp [matrix, Int.along]
@[simp] theorem calm_list₁ (v) : ungain (list₁ v) = list₁ v := by simp [list₁]
@[simp] theorem calm_list₂ (v) : ungain (list₂ v) = list₂ v := by simp [list₂]
@[simp] theorem calm_list₃ (v) : ungain (list₃ v) = list₃ v := by simp [list₃]
@[simp] theorem calm_fmt (x : Format) : ungain x.written = x.written := by cases x <;> simp [Format.written]
@[simp] theorem calm_linear (x) : ungain (linear x) = linear x := by simp [linear]
@[simp] theorem calm_coded (x : CodedLinear) : ungain x.written = x.written := by simp [CodedLinear.written]
@[simp] theorem calm_clamped (x : Clamped) : ungain x.written = x.written := by simp [Clamped.written]
@[simp] theorem calm_norm (N : RMSNorm) : ungain N.written = N.ungain.written := by obtain ⟨_, _, _, _, _, _ | _⟩ := N <;> simp [RMSNorm.written, RMSNorm.ungain, Value.int, orNone]
@[simp] theorem calm_curve (x : BitCurve) (n) : ungain (x.written n) = x.written n := by cases n <;> cases e : x.cells <;> simp [BitCurve.written, orNone, e]
@[simp] theorem calm_exp (x : ExpTable) : ungain x.written = x.written := by cases x <;> simp [ExpTable.written]
@[simp] theorem calm_sigmoid (x : SigmoidTable) : ungain x.written = x.written := by cases x <;> simp [SigmoidTable.written]
@[simp] theorem calm_softmax (x : Softmax) : ungain x.written = x.written := by cases e : x.blockwise <;> simp [Softmax.written, e]
@[simp] theorem calm_bound (x : SpectralBound) (n) : ungain (x.written n) = x.written n := by cases x <;> simp [SpectralBound.written]
@[simp] theorem calm_rope (x : RoPE) : ungain x.written = x.written := by obtain ⟨_ | ⟨_, _ | _⟩, _ | _⟩ := x <;> simp [RoPE.written, AngleTable.fields, orNone, real, Int.along]
@[simp] theorem calm_act (x : Activation) (n) : ungain (x.written n) = x.written n := by cases x <;> simp [Activation.written, Int.along, PiecewiseCurve.written]
theorem calm_block (B : Int.Block) : scheme.written B.ungain = ungain (scheme.written B) := by
  rcases B with ⟨A, _⟩ | ⟨B, _⟩
  · show Attention.written _ = ungain A.written
    cases p : A.pos <;> cases m : A.mask <;> cases t : A.temperature <;> simp [Attention.written, LogPosition.written, real, orNone, p, m, t]
  · show FeedForward.written _ = ungain B.written
    cases r : B.routed <;> simp [FeedForward.written, MLP.written, Residual.fields, orNone, r]
theorem takes_calm {ε g e b c l} (h : NormTakes ε g e b c l) (pos : 0 < c := by decide) : NormTakes ε 0 e b c l :=
  let ⟨a, _, p, L, q, r, _⟩ := h; ⟨a, by simp [IsUnsigned], p, L, q, r, by have : (1 : ℤ) < 2 ^ c := one_lt_pow₀ (by norm_num) pos.ne'
                                                                           rw [zero_mul]; exact mul_pos (by positivity) (by omega)⟩
theorem bounds_calmed {N : Network scheme} (h : CommitBounds N) : CommitBounds (calmed N) := by
  obtain ⟨p, c, S, q, ⟨hd, e, ⟨ε, g, r, s⟩, t⟩, u⟩ := h
  refine ⟨by simpa [calmed] using p, c, S, q, ⟨hd, e, ⟨ε, 0, by simp [calmed, r, RMSNorm.ungain, outerNorm], takes_calm s⟩, t⟩, List.forall_mem_map.2 fun y k => ?_⟩
  obtain ⟨A, W, B, a, b, d, H, rfl, x, y, z, l₁, l₂, l₃, l₄, l₅, ε, g, r, s⟩ := u y k
  have same : { A with norm := A.norm.ungain } = A := by
    have : A.norm.residualGain = none := congrArg (·.norm.residualGain) x.1
    rw [show A.norm.ungain = A.norm by rw [RMSNorm.ungain, this, Option.map_none, ← this]]
  refine ⟨A, W, { B with residual := { B.residual with norm := B.residual.norm.ungain } }, a, b, d, H, by simp only [List.map, Block.ungain, same], x, y, z, l₁, l₂, l₃, l₄, l₅, ε, 0, by simp [r, RMSNorm.ungain, outerNorm], takes_calm s⟩
theorem member_calmed {spec} {N : Network scheme} (free : ∀ m ∈ spec.families, Value.Free m.value.parts) (key : (N.ends : WeightedEnds).keygen = false) (h : IsMember spec (.transformer N)) : IsMember spec (.transformer (calmed N)) := by
  obtain ⟨m, a, is, paid, b⟩ := h
  replace b : CommitBounds N := (if_neg (by simpa using key)).mp b
  refine ⟨m, a, inst_calm (free m a) is (fun _ => rfl) ?_ ?_, meets_congr (M := N.written) ⟨rfl, rfl, ?_⟩ (fun i => ?_) paid, (if_neg (by simpa [calmed] using key)).mpr (bounds_calmed b)⟩
  · simp only [calmed, List.map_map, Function.comp_def, ungain, ungainItems_eq]; exact List.map_congr_left fun _ _ => congrArg _ (List.map_congr_left fun _ _ => calm_block _)
  · show Ends.fields _ = (Ends.fields _).map _
    cases u : (N.ends : WeightedEnds).usedTokens <;> cases p : (N.ends : WeightedEnds).head.proj <;> cases l : (N.ends : WeightedEnds).head.maxLogit <;> simp [Ends.fields, Embedding.written, Head.written, UsedTokens.written, orNone, calmed, u, p, l]
  · simp [Model.depth, Model.layers, Model.field, Model.value, Network.written, Value.field, Value.most, calmed]
  · rw [Menu.blocks_at, Menu.blocks_at, calmed, List.getElem?_map]; cases k : N.layers[i]?; · exact ⟨fun _ _ => rfl, rfl, rfl⟩
    obtain ⟨-, _, _, -, -, u⟩ := b; obtain ⟨A, W, ⟨_, _ | _, _⟩, _, _, _, _, rfl, -⟩ := u _ (List.mem_of_getElem? k)
    all_goals refine ⟨fun _ _ => ?_, ?_, ?_⟩ <;> computes
theorem uncapped (N : RMSNorm) (f : N.out.flag = .none) (d V) : (N.ungain.apply d V).capped = false ∧ (N.ungain.apply d V).clamped = false := by
  obtain ⟨_, _, _, _, _, _ | _⟩ := N <;> simp_all [RMSNorm.apply, RMSNorm.ungain, round, Clamped.saturates]
theorem unsaturated {N : Network scheme} (h : CommitBounds N) (L text) : ((calmed N).run L).saturated text = false := by
  obtain ⟨-, c, S, -, ⟨-, -, ⟨ε, g, r, -⟩, -⟩, u⟩ := h
  refine never (N := calmed N) (fun X : Int.Row => X.capped = false ∧ X.clamped = false) (fun _ _ => uncapped _ (by rw [r]; rfl) ..) (fun b m X x t => ?_) (fun c X x t => ?_) L text; swap
  · show (!c && (X t).capped || clampsCount t && (X t).clamped) = false; simp [x t]
  obtain ⟨_, j, m⟩ := List.mem_flatten.1 m; obtain ⟨y, k, rfl⟩ := List.mem_map.1 j; clear j
  obtain ⟨A, W, B, a, b, d, H, rfl, ⟨f, -⟩, -, -, -, -, -, -, -, ε, g, r, -⟩ := u y k
  rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
  · refine ⟨uncapped _ (congrArg (·.norm.out.flag) f) .., ?_⟩
    have v : A.v.flag = .none := congrArg (·.v.flag) f
    show ((X t).capped || clampsCount t && ((X t).clamped || decide (∃ n < _, A.v.saturates _))) = false; simp [x t, Clamped.saturates, v]
  · refine ⟨uncapped _ (by rw [r]; rfl) .., ?_⟩
    show ((X t).capped || clampsCount t && (X t).clamped) = false; simp [x t]
end Transformer
end KL.Eval
