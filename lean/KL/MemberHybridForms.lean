-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberHybridForms.lean: a block of int_hybrid by kind: its tensors, their rooms, and how it is laid and read again. -/
import KL.MemberHybridRead
namespace KL.Eval.Hybrid
open Finset Allow.HybridFormat
open Conditions (Everywhere)
open Conditions.Hybrid (Lengths AllowsHeads AllowsAttention AllowsExperts Sizes ranges)
open Nemotron (Layer)
variable (Z : Sizes)
inductive Tag | mamba (high : Bool) | attention | moe (three : Bool)
def Kind.tag : Kind → Tag | .mamba2 M => .mamba M.high_precision | .attention _ => .attention | .moe E => .moe E.three_bytes
def Tag.forms : Tag → List Form | .mamba h => mambaForms Z h | .attention => attentionForms Z | .moe t => moeForms Z t
def Tag.key : Tag → String | .mamba h => Super.Mamba.last h | .attention => "o" | .moe _ => "shared_down"
def Tag.read (far : Bool) (v : Layer) (t : Tag) : Block := closed v (match t with
  | .mamba h => .mamba2 (Hybrid.mamba Z.width v Z.groups Z.heads h far Z.ε) | .attention => .attention (Hybrid.attention Z.width v Z.keyHeads Z.queries far) | .moe b => .moe (Hybrid.moe Z.width v Z.experts Z.picks Z.neurons Z.shared b)) t.key
def Tag.Sized (far : Bool) : Tag → Prop
  | .mamba _ => (Z.groups ∈ Icc 1 8 ∧ (far → Z.groups = 8) ∧ ∃ k ∈ Icc 1 8, Z.heads = 2 * k) ∧ Z.ε ∈ Set.Ico (2 ^ 20) (2 ^ 33) | .attention => Z.keyHeads ∈ Icc 1 32 ∧ ∃ k ∈ Icc 1 4, Z.queries = 4 * k
  | .moe _ => Z.experts ∈ Icc 1 64 ∧ 0 < Z.picks ∧ Z.neurons ∈ Icc 1 8192 ∧ ∃ k ∈ Icc 1 32, Z.shared = 256 * k
def Tag.Allowed (v : Layer) : Tag → Prop
  | .mamba h => AllowsHeads Z v ∧ Lengths (v (Super.Mamba.last h)) [Z.width] [Z.groups, Z.heads, 64] Z.groups (8 * if h then 9955842 ^ 2 else 2 ^ 36) | .attention => AllowsAttention Z v | .moe b => AllowsExperts Z b v
/-- The block has these sizes. -/
def Kind.Has : Kind → Prop
  | .mamba2 M => M.groups = Z.groups ∧ M.heads = Z.groups * Z.heads ∧ M.norm_eps = Z.ε | .attention A => A.kv_heads = Z.keyHeads ∧ A.heads = Z.keyHeads * Z.queries
  | .moe E => E.experts = 8 * Z.experts ∧ E.top_k = Z.picks ∧ E.hidden = Z.neurons ∧ E.shared_hidden = Z.shared
def everyForm : List Form := mambaForms Z true ++ (mambaForms Z false).drop 14 ++ attentionForms Z ++ moeForms Z true
def Under (R : Sizes) : Prop := Z.width ≤ R.width ∧ Z.groups ≤ R.groups ∧ Z.heads ≤ R.heads ∧ Z.queries ≤ R.queries ∧ Z.keyHeads ≤ R.keyHeads ∧ Z.experts ≤ R.experts ∧ Z.neurons ≤ R.neurons ∧ Z.shared ≤ R.shared
/-- Y has the sizes of Z that aren't 0. -/
def Agrees (Y : Sizes) : Prop := (Y.width = Z.width ∧ Y.ε = Z.ε) ∧ ∀ f ∈ [Sizes.groups, Sizes.heads, Sizes.queries, Sizes.keyHeads, Sizes.experts, Sizes.picks, Sizes.neurons, Sizes.shared], 0 < f Z → f Y = f Z
def widest : Sizes := ⟨8192, 16, 16, 16, 32, 64, 32, 16128, 16384, 0⟩
abbrev Table := ℕ → ℕ → ℕ → ℤ
def Form.laid (f : Form) (W : Table) (l : List ℕ) : ℤ := if List.Forall₂ (· < ·) l f.sizes then W (numbered f.first l) (numbered f.lines (l.drop f.first.length)) (numbered f.line (l.drop (f.first ++ f.lines).length)) else 0
/-- In the order of the forms. -/
def Block.tables (B : Block) : List Table := let m (W : Mat ℤ) : Table := fun _ r => W r; let v (x : Vec ℤ) : Table := fun _ r _ => x r
  (match B.kind with
  | .mamba2 M => [m M.x.proj, m M.x.taps, v M.x.bias, m M.bc.proj, m M.bc.taps, v M.bc.bias, m M.dt, m M.z, v M.dt_scale, v M.gate_scale, v M.state_floor, v M.dt_bias, v M.A_log, v M.D, m M.out]
  | .attention A => [m A.q, m A.k, m A.v, m A.out]
  | .moe E => [v E.router_scale, v E.gain, v E.out_scale, v E.selection_bias, m E.router_proj, m E.latent_in, m E.latent_out, m E.neuron_scale, m E.shared_up, m E.shared_down, (E.up · ·), (E.down · ·)]) ++
  [fun _ _ _ => B.residual_scale, v B.eps]
def Block.entries (B : Block) := (B.kind.tag.forms Z).zip B.tables
variable {Z} {Y R : Sizes} {t : Tag} {v : Layer} {far all : Bool} {B : Block}
theorem Tag.read_iff (alike : ∀ j < 8, v (t.key ++ "_keep") [j] = v (t.key ++ "_keep") [0]) (z : t.Sized Z far) : (t.read Z far v).Held Z.width far ↔ Ranged all (t.forms Z) v ∧ t.Allowed Z v ∧ Shut v t.key := by
  cases t; exacts [(mamba_read alike z).trans (and_congr_right' and_assoc.symm), attention_read alike z, moe_read alike z]
theorem Tag.agrees (a : Agrees Z Y) (z : t.Sized Z far) : t.read Y far v = t.read Z far v ∧ (t.Allowed Z v → t.Allowed Y v) := by
  obtain ⟨⟨a, b⟩, c⟩ := a; simp only [List.forall_mem_cons] at c; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -⟩ := c
  cases t <;> simp only [Sized, mem_Icc] at z <;> simp only [read, Allowed, AllowsHeads, AllowsAttention, AllowsExperts, a, b]
  · rw [c1 (by omega), c2 (by omega)]; exact ⟨rfl, id⟩
  · rw [c3 (by omega), c4 (by omega)]; exact ⟨rfl, id⟩
  · rw [c5 (by omega), c6 (by omega), c7 (by omega), c8 (by omega)]; exact ⟨rfl, id⟩
theorem Tag.under (h : Under Z R) : ∀ f ∈ t.forms Z, ∃ g ∈ everyForm R, g.key = f.key ∧ g.ends = f.ends ∧ List.Forall₂ (· ≤ ·) f.sizes g.sizes := by
  have k {l l' : List Form} (s : l' ⊆ everyForm R) (e : List.Forall₂ (fun f g => g.key = f.key ∧ g.ends = f.ends ∧ List.Forall₂ (· ≤ ·) f.sizes g.sizes) l l') : ∀ f ∈ l, ∃ g ∈ everyForm R, g.key = f.key ∧ g.ends = f.ends ∧ List.Forall₂ (· ≤ ·) f.sizes g.sizes := by
    induction e with
    | nil => nofun
    | cons a _ ih => exact List.forall_mem_cons.2 ⟨⟨_, s (.head _), a⟩, ih fun _ m => s (.tail _ m)⟩
  unfold Under at h
  rcases t with (_ | _) | _ | b
  · exact k (l' := (mambaForms R true).take 14 ++ (mambaForms R false).drop 14) (by intro x; simp only [everyForm, List.mem_append]; exact fun m => .inl (.inl (m.imp_left List.mem_of_mem_take))) (by simp [forms, mambaForms, closing, h])
  · exact k (l' := mambaForms R true) (by intro x; simp +contextual [everyForm]) (by simp [forms, mambaForms, closing, h])
  · exact k (l' := attentionForms R) (by intro x; simp +contextual [everyForm]) (by simp [forms, attentionForms, closing, h])
  · exact k (l' := moeForms R true) (by intro x; simp +contextual [everyForm]) (by cases b <;> simp [forms, moeForms, closing, h])
theorem lt_le {l a b : List ℕ} (h : List.Forall₂ (· < ·) l a) (k : List.Forall₂ (· ≤ ·) a b) : List.Forall₂ (· < ·) l b :=
  List.forall₂_iff_get.2 ⟨h.length_eq.trans k.length_eq, fun _ u w => (h.get u (h.length_eq ▸ u)).trans_le (k.get _ w)⟩
theorem widest_forms : ∀ g ∈ everyForm widest, (g.key ∉ loose → (g.key, g.sizes, g.ends) ∈ ranges) ∧ (∀ x ∈ ranges, x.1 = g.key → x.2.2 = g.ends) ∧ -2 ^ 24 ≤ g.ends.1 ∧ g.ends.2 ≤ 2 ^ 24 := by decide +kernel
theorem Tag.ranged (h : Under Z widest) (r : ∀ name sizes least most, (name, sizes, least, most) ∈ ranges → Everywhere sizes (v name · ∈ Set.Icc least most)) : Ranged false (t.forms Z) v := fun f m k l u => by
  obtain ⟨g, a, b, c, d⟩ := under h f m
  rw [Form.range, ← b, ← c]; exact r _ _ _ _ ((widest_forms g a).1 (b ▸ k.resolve_left nofun)) l (lt_le u d)
theorem flat_more {s x y : List ℕ} (h : List.Forall₂ (· < ·) x s) : numbered s (x ++ y) = numbered s x := by
  unfold numbered; rw [← List.append_nil s, List.zip_append h.length_eq.symm]; simp
theorem laid_at {n₀ n m s₀ s s' p₀ p q} (a₀ : Counts n₀ s₀ p₀) (a : Counts n s p) (b : Counts m s' q) {w key e W} (h : w = Form.laid ⟨key, s₀, s, s', e⟩ W) {x r k} (u₀ : x < n₀) (u : r < n) (l : k < m) : W x r k = w (p₀ x ++ p r ++ q k) := by
  have i₀ := a₀.inside x u₀; have i := a.inside r u; have j := List.rel_append i₀ i
  rw [h, Form.laid, if_pos (List.rel_append j (b.inside k l)), ← j.length_eq, List.drop_left, List.append_assoc, ← i₀.length_eq, List.drop_left, flat_more i₀, flat_more i, a₀.back x u₀, a.back r u, b.back k l]
theorem Kind.Has.sized (h : B.kind.Has Z) {d} (b : B.Held d far) (s : 256 ∣ Z.shared ∧ (B.kind matches .mamba2 _ → far → Z.groups = 8)) : B.kind.tag.Sized Z far := by
  obtain ⟨M | A | E, _⟩ := B
  · obtain ⟨h1, h2, h3⟩ := h; obtain ⟨-, -, ⟨⟨x, k, u, z⟩, -, e, -⟩, -⟩ := b
    exact ⟨⟨h1 ▸ x, s.2 rfl, k, u, Nat.eq_of_mul_eq_mul_left (mem_Icc.1 x).1 (by rw [← z, h2, h1])⟩, h3 ▸ e⟩
  · obtain ⟨h1, h2⟩ := h; obtain ⟨-, -, ⟨⟨x, k, u, z⟩, -⟩, -⟩ := b
    exact ⟨h1 ▸ x, k, u, Nat.eq_of_mul_eq_mul_left (mem_Icc.1 x).1 (by rw [← z, h2, h1])⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨-, -, ⟨x, y, -, z, t, -⟩, -⟩ := b; obtain ⟨⟨k, e⟩, -⟩ := s; rw [mem_Icc] at x t
    exact ⟨mem_Icc.2 (by omega), h2 ▸ (mem_Icc.1 y).1, h3 ▸ z, k, mem_Icc.2 (by omega), e⟩
/-- **A laid block is read again.** -/
theorem Block.reread (z : B.kind.Has Z) (b : B.Held Z.width far) (h : ∀ e ∈ B.entries Z, v e.1.key = e.1.laid e.2) :
    B.Same Z.width (B.kind.tag.read Z far v) ∧ ∀ j < 8, v (B.kind.tag.key ++ "_keep") [j] = v (B.kind.tag.key ++ "_keep") [0] := by
  have at' {n m s s' p q} (a : Counts n s p) (b : Counts m s' q) {w key e W} (h : w = Form.laid ⟨key, [], s, s', e⟩ W) r u k l := laid_at .none a b h Nat.one_pos (r := r) (k := k) u l
  have one {n s p} (a : Counts n s p) {w key e W} (h : w = Form.laid ⟨key, [], s, [], e⟩ W) r u := at' a .none h r u 0 Nat.one_pos
  have F := Counts.two 3 Z.width rfl
  obtain ⟨M | A | E, s, ε⟩ := B <;> simp only [entries, Kind.tag, Tag.forms, tables, mambaForms, attentionForms, moeForms, closing, List.cons_append, List.nil_append, List.zip_cons_cons, List.forall_mem_cons] at h
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, k, e, -⟩ := h; obtain ⟨z1, z2, z3⟩ := z
    have h := Counts.two Z.groups Z.heads z2; have c := Counts.three Z.groups Z.heads 64 (j := 64 * M.heads) (by rw [z2]; ring); have g := Counts.three Z.groups 2 128 (j := 256 * M.groups) (by rw [z1]; ring)
    exact ⟨⟨⟨by rw [z2, z1, z3, b.2.2.2]; rfl, one h h9, one c h10, one h h11, one h h12, one h h13, one h h14, ⟨at' c F h1, at' c .one h2, one c h3⟩, ⟨at' g F h4, at' g .one h5, one g h6⟩, at' h F h7, at' c F h8, at' .one c h15⟩,
      one .one k 0 (by decide), one .one e⟩, fun j u => (one .one k j u).symm.trans (one .one k 0 (by decide))⟩
  · obtain ⟨h1, h2, h3, h4, k, e, -⟩ := h; obtain ⟨z1, z2⟩ := z
    have h := Counts.three Z.queries Z.keyHeads 128 (j := 128 * A.heads) (by rw [z2]; ring); have c := Counts.two Z.keyHeads 128 (k := 128 * A.kv_heads) (by rw [z1]; ring)
    exact ⟨⟨⟨z2, z1, b.2.2.2, at' h F h1, at' c .one h2, at' c .one h3, at' .one h h4⟩, one .one k 0 (by decide), one .one e⟩, fun j u => (one .one k j u).symm.trans (one .one k 0 (by decide))⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, k, e, -⟩ := h; obtain ⟨z1, z2, z3, z4⟩ := z; obtain ⟨-, -, ⟨-, -, l, -, -, o⟩, -⟩ := b
    have x := Counts.two 8 Z.experts z1
    exact ⟨⟨⟨by rw [z1, z2, z3, z4, l, o]; rfl, one x h1, one x h2, one .one h3, one x h4, at' x .one h5, l ▸ at' .one .one h6, l ▸ at' .one .one h7, z3 ▸ at' x .one h8, z4 ▸ at' .one F h9, z4 ▸ at' .one .one h10,
      fun c u => by rw [l, z3]; exact ⟨fun _ a _ b => laid_at x .one (.two _ 1024 rfl) h11 u a b, fun _ a _ b => laid_at x (.two 5 256) .one h12 u a b⟩⟩, one .one k 0 (by decide), one .one e⟩,
      fun j u => (one .one k j u).symm.trans (one .one k 0 (by decide))⟩
theorem Tag.same {v' : Layer} (h : ∀ f ∈ t.forms Z, ∀ l, List.Forall₂ (· < ·) l f.sizes → v f.key l = v' f.key l) : (t.read Z far v).Same Z.width (t.read Z far v') := by
  have at' {n m s s' p q} (a : Counts n s p) (b : Counts m s' q) {w w' : List ℕ → ℤ} (h : ∀ l, List.Forall₂ (· < ·) l (s ++ s') → w l = w' l) r u k l := h _ (List.rel_append (a.inside r u) (b.inside k l))
  have one {n s p} (a : Counts n s p) {w w' : List ℕ → ℤ} (h : ∀ l, List.Forall₂ (· < ·) l s → w l = w' l) r u := h _ (a.inside r u)
  have F := Counts.two 3 Z.width rfl
  cases t <;> simp only [Tag.forms, mambaForms, attentionForms, moeForms, closing, List.cons_append, List.nil_append, List.forall_mem_cons] at h
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, k, e, -⟩ := h
    have h := Counts.two Z.groups Z.heads rfl; have c := Counts.three Z.groups Z.heads 64 (j := 64 * (Z.groups * Z.heads)); have g := Counts.three Z.groups 2 128 (j := 256 * Z.groups)
    exact ⟨⟨rfl, one h h9, one c h10, one h h11, one h h12, one h h13, one h h14, ⟨at' c F h1, at' c .one h2, one c h3⟩, ⟨at' g F h4, at' g .one h5, one g h6⟩, at' h F h7, at' c F h8, at' .one c h15⟩, one .one k 0 (by decide), one .one e⟩
  · obtain ⟨h1, h2, h3, h4, k, e, -⟩ := h
    have h := Counts.three Z.queries Z.keyHeads 128 (j := 128 * (Z.keyHeads * Z.queries)); have c := Counts.two Z.keyHeads 128 (k := 128 * Z.keyHeads)
    exact ⟨⟨rfl, rfl, rfl, at' h F h1, at' c .one h2, at' c .one h3, at' .one h h4⟩, one .one k 0 (by decide), one .one e⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, k, e, -⟩ := h
    have x := Counts.two 8 Z.experts rfl
    exact ⟨⟨rfl, one x h1, one x h2, one .one h3, one x h4, at' x .one h5, at' .one .one h6, at' .one .one h7, at' x .one h8, at' .one F h9, at' .one .one h10, fun c u =>
      ⟨at' .one (.two _ 1024 rfl) fun _ a => h11 _ (List.rel_append (x.inside c u) a), at' (.two 5 256 (k := 5 * (1024 / 4))) .one fun _ a => h12 _ (List.rel_append (x.inside c u) a)⟩⟩, one .one k 0 (by decide), one .one e⟩
theorem Under.trans (a : Under Z Y) (b : Under Y R) : Under Z R := by unfold Under at *; omega
end KL.Eval.Hybrid
