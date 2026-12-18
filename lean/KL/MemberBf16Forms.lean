-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Forms.lean: what a block is, if a form of the frame admits it, and the blanks. -/
import KL.MemberBf16Text
namespace KL.Eval.Bf16
open Finset Dsl
open KL.Bf16.Mix (Sizes)
open Says (Words)
variable {ρ : String → Value} {F : Floats} {x : Sublayer} {n : ℕ}
theorem isAll_atom {n a} : IsConstant n (.atom a) ↔ a = .int n := by simp [IsConstant, Value.parts]
theorem isAll_node {n a l} : ¬IsConstant n (.node a l) := by simp [IsConstant, Value.parts]
theorem admits_atom {a b} : Admits ρ (.atom a) (.atom b) ↔ b = a := by cases a <;> simp [Admits, isAll_atom]
theorem admits_word {a v} : Admits ρ (.word a) v ↔ v = .word a := by simp [Admits]
theorem admits_node {a b l m} : Admits ρ (.node a l) (.node b m) ↔ b = a ∧ FieldsAdmit ρ l m := by simp [Admits, and_assoc]
theorem node_atom {a l b} : ¬Admits ρ (.node a l) (.atom b) := by simp [Admits]
theorem node_list {a l b} : ¬Admits ρ (.node a l) (.list b) := by simp [Admits]
theorem fields_cons {k j a b l m} : FieldsAdmit ρ ((k, a) :: l) ((j, b) :: m) ↔ j = k ∧ Admits ρ a b ∧ FieldsAdmit ρ l m := by simp [FieldsAdmit, and_assoc]
theorem admits_upTo {a b} : Admits ρ (.upTo a b 1) (.int n) ↔ a ≤ n ∧ n ≤ b := by simp [Admits, isAll_atom]
theorem admits_size {y a b} (h : Admits ρ (.size y a b 1) (.int n)) : a ≤ n ∧ n ≤ b := by simp [Admits, isAll_atom] at h; exact h.2
attribute [local simp] admits_atom admits_word admits_node node_atom node_list fields_cons admits_upTo Sublayer.written Attention.written MoE.written Mamba2.written LatentMoE.written writtenSiluMLP writtenRelu2MLP
  Floats.nat Floats.none Floats.sized Floats.gated Floats.squared flag Value.flag optional
theorem is_gated {m} (h : Admits ρ (Floats.gated true m) x.written) : ∃ M, x = .mlp M ∧ M.hidden ≤ m := by cases x <;> simp at h; exact ⟨_, rfl, h.1.2⟩
theorem is_single {c} (h : Admits ρ (F.single true c) x.written) : ∃ G, x = .moe G ∧ G.experts ≤ F.Z.experts ∧ G.normalize = c ∧ G.hidden ≤ F.Z.neurons ∧ G.shared.hidden ≤ F.Z.neurons := by
  cases x <;> simp [Floats.single] at h; rename_i G
  exact ⟨_, rfl, h.1.2, by have := h.2.1; revert this; cases c <;> cases G.normalize <;> simp, h.2.2.1.1.2, h.2.2.2.1.2⟩
theorem is_many {a b S} (h : Admits ρ (Floats.many true a b S) x.written) : ∃ L, x = .latentMoE L ∧ (L.experts ≤ S.pool ∧ L.hidden ≤ S.picked ∧ L.shared_hidden ≤ S.shared ∧ L.latent = S.latent) ∧
    L.top_k ≤ S.chosen ∧ a ≤ L.top_k ∧ (0 < b → L.top_k ≤ b) := by
  cases x <;> simp [Floats.many] at h; obtain ⟨p, q, r, -, -, s, t, -⟩ := h
  exact ⟨_, rfl, ⟨p.2, s.1.2, t.2, r⟩, by split_ifs at q <;> omega⟩
theorem is_mamba {S} (h : Admits ρ (Floats.mamba S) x.written) : ∃ M, x = .mamba2 M ∧ M.heads = S.heads ∧ M.groups = S.groups := by cases x <;> simp [Floats.mamba] at h; exact ⟨_, rfl, h.1, h.2.1⟩
theorem is_attention {p t c m} (h : Admits ρ (F.attention true F.Z.sources p t c m) x.written) : ∃ A, x = .attention A ∧ (A.heads ≤ F.Z.heads ∧ A.kv_heads ≤ F.Z.sources ∧ (F.Z.groups ↔ A.kv_map = none)) ∧
    Admits ρ p (A.written.field "pos") ∧ Admits ρ t (A.written.field "temperature") ∧ Admits ρ m (A.written.field "mask") := by
  cases x <;> simp [Floats.attention] at h; rename_i A; obtain ⟨a, b, u, v, -, w, y, -⟩ := h
  refine ⟨_, rfl, ⟨a.2, ?_, ?_⟩, u, v, w⟩
  · split at b; exacts [(admits_size b).2, (admits_upTo.1 b).2]
  · revert y; cases F.Z.groups <;> cases A.kv_map <;> simp [Admits]
theorem mask_is {A : Attention} {b : Bool} (h : Admits ρ (if b then .node "chunked" [("length", Floats.nat n)] else .word "causal") (A.written.field "mask")) : A.mask = if b then some n else none := by
  change Admits _ _ (A.mask.elim _ _) at h; revert h; cases b <;> cases A.mask <;> simp +contextual
theorem still {A : Attention} {q s y} {b : Bool} (plain : Says.Fix.plainWords .none q) (p : Admits ρ Floats.none (A.written.field "pos")) (t : Admits ρ (Floats.temperature (if b then "apart" else "joint") q) (A.written.field "temperature")) (c w) :
    A.pos = .read c b ⟨.none, s, q, y⟩ w := by
  obtain ⟨_, _, T | _ | _, _⟩ := A <;> simp [Value.field, List.lookup, RoPE.written, RotaryTable.written] at p t
  simp only [Says.Fix.plainWords, Bool.true_and] at plain; split at plain; rotate_right; · cases plain
  all_goals rcases T with _ | ⟨_, _, _, r⟩ <;> simp [Floats.temperature, LogPosition.written, Floats.decimal, decimal] at t <;> simp [Position.read]
  obtain ⟨rfl, rfl, rfl, u, -⟩ := t; revert u; cases b <;> cases r <;> simp [decimalOf]
theorem turning {A : Attention} {r : Says.Fix.Row} (no : r.position ≠ .none) (ok : Floats.worded r) (p : Admits ρ (F.position r) (A.written.field "pos")) (c b w) :
    A.pos = .read c b ⟨r.position, r.scale, r.factor, (Words.loose F.Z).span⟩ w := by
  obtain ⟨P, _, _, _⟩ := r; replace ok := (of_decide_eq_true ok).2; dsimp only at *
  split at ok <;> first | (cases ok; done) | exact absurd rfl no | skip
  all_goals obtain ⟨_, _, _ | ⟨_, _ | ⟨_, _, _, _⟩, y⟩ | _, _⟩ := A <;> simp [Floats.position, Floats.scaling, Value.field, List.lookup, RoPE.written, RotaryTable.written, Floats.decimal, decimal] at p
  all_goals revert p; unfold Words.loose; cases F.Z.bound <;> cases y <;> simp +contextual [Position.read, decimalOf, chunkOf]
theorem unworded {A : Attention} (p : Admits ρ .secret (A.written.field "pos")) : ∃ q k, A.pos = .secret q k := by
  obtain ⟨_, _, _ | _ | _, _⟩ := A <;> simp [Value.field, List.lookup, RoPE.written, Admits] at p; exact ⟨_, _, rfl⟩
theorem norm_is {N M : RMSNorm} (h : ∀ y ∈ [N, M], Admits ρ (if F.Z.narrow then Floats.norm F.epsilon (.word "width") else Floats.norm .secret .secret) y.written) :
    if F.Z.narrow then (N.dim = none ∧ N.eps = M.eps) ∧ (F.Z.epsilon ≠ 0 → N.eps = F.Z.epsilon) else N.dim ≠ none := by
  unfold Floats.epsilon at h; obtain ⟨a, _ | _, _⟩ := N <;> split_ifs at h ⊢ <;> simp [Floats.norm, RMSNorm.written] at h ⊢
  · have := h.1.1; have k := h.2.1; rw [Admits] at this k; exact ⟨by simpa using this.1.trans k.1.symm, (absurd ‹_› ·)⟩
  · simp [h]
  · simp [Admits] at h

/-! ## Blanks -/
theorem zero₁ : InBf16₁ n 0 := fun _ _ => finite_zero
theorem zero₂ {m} : InBf16₂ m n 0 := fun _ _ => zero₁
theorem zero₃ {k m} : InBf16₃ k m n 0 := fun _ _ => zero₂
def blankA : Attention := ⟨0, 0, .none none, none, none, 0, 0, 0, 0⟩
def blankM (S : Sizes) : Mamba2 := ⟨S.heads, S.groups, ⟨2 ^ 44 * (S.heads / S.groups * 64), none, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0, 0, 0, 0, 0⟩
def blankG (b : Bool) : MoE := ⟨1, 0, b, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩⟩
def blankL (S : Sizes) (k : ℕ) : LatentMoE := ⟨k, k, S.latent, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
theorem blankM_ok {S : Sizes} (ok : S.scan.ok) : (blankM S).InBounds n := by
  obtain ⟨-, p, e, q⟩ := of_decide_eq_true ok; change 0 < S.heads / S.groups at p; change S.heads < 256 at q; have := Nat.div_le_self S.heads S.groups
  have z : |(0 : ℚ)| ≤ 128 ∧ IsMultiple 20 0 := ⟨by simp, 0, by simp⟩
  refine ⟨⟨_, e.symm⟩, ⟨⟨zero₁, ⟨⟨fun j => if j = 0 then (blankM S).norm.eps / 2 ^ 64 else 0, fun j _ => ?_, by simp⟩, mem_Icc.2 (by simp only [blankM]; omega)⟩, nofun⟩, rfl, le_rfl⟩,
    ⟨⟨zero₃, zero₃, zero₂⟩, ⟨zero₃, zero₃, zero₂⟩, zero₃, zero₃, zero₂⟩, ⟨zero₃, zero₃, zero₃⟩, ⟨zero₂, zero₂⟩, fun _ _ _ _ => ⟨z.1, 0, fun _ _ => ⟨finite_zero, z⟩, by simp [blankM]⟩⟩
  dsimp only; split; swap; · exact ⟨finite_zero, le_rfl, 0, by simp⟩
  refine ⟨⟨(S.heads / S.groups : ℕ), -14, abs_le.2 (by omega), by omega, by omega, ?_⟩, by positivity, _, by rw [Int.cast_natCast]⟩
  rw [Int.cast_natCast, blankM]; generalize S.heads / S.groups = m; push_cast; ring
theorem blankG_ok {b} : (blankG b).InBounds n := ⟨one_pos, zero₂, ⟨zero₂, zero₂, zero₂⟩, fun _ _ => ⟨zero₂, zero₂, zero₂⟩⟩
theorem blankL_ok {S k m} (h : 0 < k) : (blankL S k).InBounds n m :=
  ⟨mem_Icc.2 ⟨h, le_rfl⟩, by simpa [blankL] using show IsBf16 0 from finite_zero, fun _ _ => ⟨⟨0, fun _ _ => ⟨finite_zero, trivial⟩, by simp [blankL]⟩, by simp [blankL]⟩, ⟨zero₁, zero₁⟩, ⟨zero₂, zero₂, zero₂⟩, ⟨zero₂, zero₂⟩, zero₃, zero₃⟩
theorem halves_ok {M : MLP} {r} (h : M.InBounds n) : (M.halves r).InBounds n := have l {k} (a : k < min M.hidden r) := a.trans_le (min_le_left ..); have u {k} (a : k < M.hidden - r) : r + k < M.hidden := by omega
  ⟨one_pos, zero₂, ⟨fun k a => h.1 k (l a), fun k a => h.2.1 k (l a), fun d a k b => h.2.2 d a k (l b)⟩, fun _ _ => ⟨fun _ a => h.1 _ (u a), fun _ a => h.2.1 _ (u a), fun d a _ b => h.2.2 d a _ (u b)⟩⟩
end KL.Eval.Bf16
