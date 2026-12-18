-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberTen.lean: under public numbers, the format holds just the members. -/
import KL.MemberTenRules
import KL.MemberLaid
import KL.TenBareOk
namespace KL.Eval.Transformer.Keygen
open Finset Conditions KL.Eval.Int
open Ten (Dims Settings)
open Ten.Allowed (ev_cons ev_nil)
/-- The key's settings are those of the numbers. -/
structure Keyed (x : Numbers) (S : Settings) : Prop where
  offered : x.offered
  dims : x.dims = .ok S.dims
  bare : S.bare = x.settings S.dims
/-- The tensors hold the weights of a network with these numbers. -/
structure Seats [Dims] (x : Numbers) (N : Network scheme) (w : Tensors) : Prop where
  ends : N.ends.toEnds = x.ends
  depth : N.layers.length = x.layers.length
  layer : ∀ i, ∀ y ∈ x.layers[i]?, ∃ W own r e, N.layers[i]? = some [.attention y.1 W, .feedForward y.2 own r e] ∧ let u := w (i + 1); y.1.Seats x.ends.embedding.norm.code W u ∧ y.2.mlp.Seats y.1.norm.code own (u "gate") (u "up") (u "down") ∧
    ∀ R ∈ y.2.routed, ∀ j < R.experts, Upto Dims.width (r j) (u "router" [j, ·]) ∧ R.expert.Seats y.1.norm.code (e j) (u "routed_gate" <| j :: ·) (u "routed_up" <| j :: ·) (u "routed_down" <| j :: ·)
  lines : ∀ v < x.ends.vocab, Upto Dims.width (N.ends.embeddingWeights v) (w 0 "embedding/lines" [v, ·]) ∧ Upto (x.ends.embedding.norm.code.span Dims.width) (N.ends.headWeights v) (w 0 "head/lines" [v, ·])
variable {x : Numbers} {S : Settings} {N N' : Network scheme} {w : Tensors} {y : Attention × FeedForward}
theorem allows_bare : AllowsInteger S.bare w ↔ AllowsInteger S w := by
  have b (i) : S.bare.layers.getD i default = (S.layers.getD i default).bare := S.bare_block (i + 1)
  have n (i : ℕ) (A B : Ten.Norm) : (if i = 0 then A.bare else B.bare) = (if i = 0 then A else B).bare := (apply_ite ..).symm
  simp only [AllowsInteger, S.bare_size, b, show S.bare.start = S.start.bare from rfl, show ∀ L : Ten.Block, L.bare.outer = L.outer.bare ∧ L.bare.router = L.router.map (·.bare) from fun _ => ⟨rfl, rfl⟩, n, Option.forall_mem_map]
  rfl
namespace Keyed
variable (k : Keyed x S)
include k
theorem sizes : (Dims.width = x.ends.dModel ∧ Dims.tokens = x.ends.vocab ∧ Dims.experts = x.routed.elim 8 (·.experts)) ∧ (Dims.queries = x.heads.1 / x.heads.2 ∧ Dims.heads = x.heads.2) ∧ Dims.used = match x.ends.usedTokens with | .first n => n | _ => x.ends.vocab := by
  have := k.dims; unfold Numbers.dims Dims.make at this; dsimp only at this; split_ifs at this
  rw [show Settings.sized = _ from (Except.ok.inj this).symm]; exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
theorem ends : (x.ends.usedTokens ≠ .marked ∧ x.heads.2 ∣ x.heads.1 ∧ ∀ R ∈ x.rope, ∀ n ∈ R.period, 0 < n) ∧ x.ends.embedding.weights = .int x.ends.embedding.weights.bits ∧ x.ends.head.proj = .inl ⟨.int 8, x.logit, true⟩ := by
  have := List.all_eq_true.1 k.offered
  simp only [Numbers.rules, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq, Format.within] at this
  obtain ⟨⟨⟨⟨-, -, a, b, c, d, e, -⟩, -⟩, r⟩, -⟩ := this
  refine ⟨⟨a, b, fun R m n z => ?_⟩, d.1, e.1⟩
  rw [m] at r; rw [of_decide_eq_true (r _ (.tail _ (.tail _ (.tail _ (.head _)))))] at z
  obtain ⟨q, u, rfl⟩ := Option.map_eq_some_iff.1 z; have := (c.2.2 q u).1; omega
theorem layer (m : y ∈ x.layers) : ((y.1.qkv = ⟨.int 8, x.sum, true⟩ ∧ y.1.firstKv = .int 23 ∧ y.1.out = .int y.1.out.bits) ∧ (y.1.heads = Dims.queries * Dims.heads ∧ y.1.kvHeads = Dims.heads) ∧
    ((y.1.qSpectralBound = .none ∨ y.1.qSpectralBound = .given y.1.qSpectralBound.list ∧ y.1.qSpectralBound.list.length = y.1.heads) ∧ ∀ r ∈ y.1.qScale, r.length = 64) ∧
    ((y.1.kSpectralBound = .none ∨ y.1.kSpectralBound = .given y.1.kSpectralBound.list ∧ y.1.kSpectralBound.list.length = y.1.kvHeads) ∧ ∀ r ∈ y.1.kScale, r.length = 64)) ∧ ((∀ R ∈ y.1.pos, R ∈ x.rope) ∧ ∀ r ∈ y.1.qSpectralBound.list ++ y.1.kSpectralBound.list, |r| ≤ 2 ^ 41) ∧
    (y.2.residual.norm.code = x.ends.embedding.norm.code ∧ (y.2.mlp.rules x.sum).Hold) ∧ ∀ R ∈ y.2.routed, (R.expert.rules x.sum).Hold ∧ R.experts = Dims.experts ∧ R.router = .int R.router.bits := by
  have := Numbers.rule k.offered m; have z := k.sizes
  simp only [Attention.rules, FeedForward.rules, RMSNorm.rules, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq, Format.within] at this
  obtain ⟨⟨⟨⟨a, -⟩, -⟩, b, c, d, -, -, -, e, f, -, -, -, -, g, h, -⟩, ⟨p, -, -, -, q, -⟩, r⟩ := this
  refine ⟨⟨⟨coded_is a, c, g.1⟩, by rw [z.2.1.1, z.2.1.2, Nat.div_mul_cancel k.ends.1.2.1, ← b]; exact ⟨rfl, rfl⟩, ⟨f.1, e.1.2⟩, f.2, e.2.1.2⟩, ⟨fun R u => d.elim (fun v => by rw [v] at u; cases u) (· ▸ u), List.forall_mem_append.2 h⟩, ⟨q _ rfl, p⟩, fun R u => ?_⟩
  rw [u] at r; simp only [Option.elim, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq, Option.any_eq_true] at r
  obtain ⟨r, ⟨Y, s, t⟩, v, -⟩ := r; exact ⟨r, by rw [z.1.2.2, s]; exact t.1, v.1⟩
theorem unused (e : N.ends.toEnds = x.ends) {v} (m : v < x.ends.vocab) : N.ends.unused v = decide (Dims.used ≤ v) := by
  have := k.ends.1.1; rw [WeightedEnds.unused, e, k.sizes.2.2]; cases h : x.ends.usedTokens <;> simp_all
theorem block {i} (m : y ∈ x.layers[i]?) : (S.block (i + 1)).bare = block y.1 y.2 := by rw [← S.bare_block, k.bare]; simp [Settings.block, Numbers.settings, Option.mem_def.1 m]
theorem depth : S.layers.size = x.layers.length := by rw [← S.bare_size, k.bare]; simp [Numbers.settings]
theorem modest : Ten.Allowed.Modest S := fun i hi => by
  have m := List.getElem?_eq_getElem (k.depth ▸ hi); have b := k.block m; have z := k.layer (List.mem_of_getElem? m)
  refine ⟨List.forall_mem_cons.2 ⟨fun r u => z.2.1.2 r ?_, List.forall_mem_singleton.2 fun r u => z.2.1.2 r ?_⟩, ?_⟩
  · rw [show (S.block (i + 1)).q = _ from congrArg (·.q) b] at u; exact List.mem_append_left _ (by simpa [Int.block] using u)
  · rw [show (S.block (i + 1)).k = _ from congrArg (·.k) b] at u; exact List.mem_append_right _ (by simpa [Int.block] using u)
  suffices Ten.spreads S.bare (i + 1) = [] by rw [List.map_eq_nil_iff.1 ((Ten.bare_parts S _).2.2.symm.trans this)]; nofun
  have s {M : MLP} (h : (M.rules x.sum).Hold) : M.ten.spreads = false := by simp only [Ten.Half.spreads, Ten.Half.group, M.facts h]; simp
  simp only [Ten.spreads, S.bare_block, b]; rw [List.filter_eq_nil_iff.2, List.flatMap_nil]
  simpa [Ten.Block.halves, Int.block, s z.2.2.1.2, Experts.ten] using fun R u => s (z.2.2.2 R u).1
/-- **Networks that lie in the same tensors run alike.** -/
theorem alike {L} (h : Seats x N w) (g : Seats x N' w) (a : HasNearestAngles N) (b : HasNearestAngles N') : (N.run L).Equivalent (N'.run L) := by
  have e := h.ends; have z := k.sizes.1.1
  refine alike_of_agree (g.ends.trans e.symm) (List.forall₂_iff_get.2 ⟨h.depth.trans g.depth.symm, fun i p q => ?_⟩) (fun v m => by rw [k.unused e (e ▸ m), k.unused g.ends (e ▸ m)]) (fun v m => ?_) fun v m => ?_
  · obtain ⟨y, m⟩ : ∃ y, y ∈ x.layers[i]? := ⟨_, List.getElem?_eq_getElem (h.depth ▸ p)⟩
    obtain ⟨W, own, r, u, s, t⟩ := h.layer i _ m; obtain ⟨V, own', r', u', s', t'⟩ := g.layer i _ m
    replace m := List.mem_of_getElem? m; have f := k.layer m
    refine ⟨_, W, V, _, own, own', r, r', u, u', ⟨(List.getElem?_eq_some_iff.1 s).2, (List.getElem?_eq_some_iff.1 s').2⟩, ?_⟩
    rw [e, ← z]
    refine ⟨⟨by simp [f.1.2.1], f.2.2.1.1⟩, t.1.agree t'.1, t.2.1.agree t'.2.1, fun R c => ⟨(f.2.2.2 R c).2.1 ▸ Dims.sizes.2.2.2.2.1, fun j l n o => ((t.2.2 R c j l).1 n o).trans ((t'.2.2 R c j l).1 n o).symm, fun j l => (t.2.2 R c j l).2.agree (t'.2.2 R c j l).2⟩, ?_⟩
    rintro ⟨_ | _, P⟩ c n j l i o; swap; · rfl
    have lt : P.elim j (j % ·) < P.getD x.ends.context := by cases P; exacts [l, Nat.mod_lt _ (k.ends.1.2.2 _ (f.2.1.1 _ c) _ rfl)]
    exact (a _ (List.mem_of_getElem? s) _ _ (.head _) _ _ _ c i o _ (e ▸ lt)).trans (b _ (List.mem_of_getElem? s') _ _ (.head _) _ _ _ c i o _ (g.ends ▸ lt)).symm
  all_goals rw [e] at m ⊢; rw [← z]
  exacts [fun c o => ((h.lines v m).1 c o).trans ((g.lines v m).1 c o).symm, by rw [k.ends.2.2]; exact fun c o => ((h.lines v m).2 c o).trans ((g.lines v m).2 c o).symm]
theorem bounds_bare (e : S = x.settings S.dims) (h : Seats x N w) : (AllowsInteger S w → HasNearestAngles N → KeygenBounds N) ∧ (KeygenBounds N → (∀ key v c, x.ends.vocab ≤ v → w 0 key [v, c] = 0) → AllowsInteger S w) := by
  have z := k.sizes.1; have fit := (Settings.sized (S := S)).fit; set K := x.ends.embedding.norm.code
  have c : (S.code = K.coding ∧ S.sum = x.sum) ∧ S.logit = x.logit ∧ S.embedding = x.ends.embedding.weights.bits := by rw [e]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have get {i} {y : Attention × FeedForward} (m : y ∈ x.layers[i]?) : S.layers.getD i default = Int.block y.1 y.2 := by rw [e]; simp [Numbers.settings, Option.mem_def.1 m]
  have before (i) (le : i ≤ x.layers.length) : (normBefore N i).code = K ∧ (if i = 0 then S.start else (S.layers.getD (i - 1) default).outer) = (normBefore N i).ten := by
    cases i; · rw [normBefore, h.ends, e]; exact ⟨rfl, rfl⟩
    have m := List.getElem?_eq_getElem le; obtain ⟨_, _, _, _, s, -⟩ := h.layer _ _ m
    rw [normBefore, s, if_neg (by omega), Nat.add_sub_cancel, get m]; exact ⟨(k.layer (List.mem_of_getElem? m)).2.2.1.1, rfl⟩
  have last := before _ le_rfl
  have one (n) : Spans [n] n ([·]) := fun P => by simp only [ev_cons, ev_nil]
  have top := takes_iff (N := normBefore N x.layers.length) (B := x.logit) (τ := 2) (M := N.ends.headWeights) (w := fun l => w 0 "head/lines" [l.headD 0, K.coding.columns * l.getD 1 0 + l.getD 2 0]) (one x.ends.vocab) fun v m n o => by
    rw [last.1] at o ⊢; rw [(h.lines v m).2 n o, ← K.same.1]; simp [Nat.div_add_mod]
  unfold KeygenBounds AllowsInteger; dsimp only
  rw [h.ends, h.depth, ← z.1, k.depth, last.2, k.ends.2.1, k.ends.2.2, holds_iff (w := w 0 "embedding/lines") (one _) fun v m => (h.lines v m).1]
  refine (fun {P Q R U A B : Prop} (a : P ↔ Q) (b : (R → U) ∧ (U → B → R)) => show (P ∧ R → A → Q ∧ U ∧ A) ∧ (Q ∧ U ∧ A → B → P ∧ R) by tauto) (forall₂_congr fun i hi => ?_) ?_; swap
  · simp only [Sum.inl.injEq, exists_eq_left', top, last.1, c, K.same.2.2, ← K.same.1, ShortCoded, HasBits, List.cons_append, ev_cons, mem_Ico]
    rw [z.2.1] at fit
    refine ⟨fun ⟨b, ⟨c, d⟩, e⟩ => ⟨fun v m => b v (by omega), ⟨fun v m => c v (by omega), fun v m => d v (by omega)⟩, fun v m u j o => ?_⟩, fun ⟨b, ⟨c, d⟩, e⟩ n => ⟨fun v _ => ?_, ⟨fun v _ => ?_, fun v _ => ?_⟩, fun v m j o => ?_⟩⟩
    · rw [k.unused h.ends m] at u; exact ((h.lines v m).2 j o).trans (e v ⟨of_decide_eq_true u, by omega⟩ j o)
    all_goals rcases lt_or_ge v x.ends.vocab with l | l
    rotate_left 5
    · simp only [ev_nil, codedInner, innerOver, IsStraight, List.cons_append, List.headD_cons, n _ _ _ l, mul_zero, sum_const_zero, Ten.Allowed.cap_eq]
      exact ⟨Ten.Coding.cap_nonneg .., by cases K <;> simp [ByteCode.coding]⟩
    exacts [((h.lines v l).2 j o).symm.trans (e v l (by rw [k.unused h.ends l]; exact decide_eq_true m.1) j o), n _ _ _ l, b v l, by simp [ev_nil, n _ _ _ l], c v l, by simp [ev_cons, ev_nil, n _ _ _ l], d v l]
  obtain ⟨y, m⟩ : ∃ y, y ∈ x.layers[i]? := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨W, own, r, e, s, t⟩ := h.layer i _ m; have f := k.layer (List.mem_of_getElem? m); have p := Numbers.shaped k.offered (List.mem_of_getElem? m); rw [← c.1.2] at f
  rw [get m, (before i hi.le).2, s, ← Attention.takes_iff ⟨(before i hi.le).1 ▸ c.1.1, f.1.1⟩ f.1.2.1 f.1.2.2.1 f.1.2.2.2 (by rw [(before i hi.le).1]; exact t.1)]
  refine (and_congr_right' (and_congr (MLP.takes_iff f.2.2.1.2 t.2.1).symm (Option.forall_mem_map.trans (forall₂_congr fun R u => ?_)))).trans
    ⟨fun ⟨a, b, c⟩ => ⟨_, _, _, _, _, _, rfl, ⟨p.1.1, a⟩, ⟨(p.2 _ (.head _)).1, b⟩, c⟩, fun ⟨_, _, _, _, _, _, u, a, b, c⟩ => by cases u; exact ⟨a.2, b.2, c⟩⟩
  have g := f.2.2.2 R u
  rw [and_iff_right (MLP.shaped g.1).1, ← g.2.1, g.2.2, holds_iff (w := w (i + 1) "router") (one _) fun j l => (t.2.2 R u j l).1]
  exact and_congr_right' (forall₂_congr fun j l => (MLP.takes_iff g.1 (t.2.2 R u j l).2).symm)
/-- **The range rules are the format's conditions**, but for the lines past the vocabulary. -/
theorem bounds (h : Seats x N w) : (AllowsInteger S w → HasNearestAngles N → KeygenBounds N) ∧ (KeygenBounds N → (∀ key v c, x.ends.vocab ≤ v → w 0 key [v, c] = 0) → AllowsInteger S w) :=
  propext (allows_bare (S := S)) ▸ bounds_bare (S := S.bare) ⟨k.offered, k.dims, S.bare_bare.trans k.bare⟩ k.bare h
theorem bounds_of_format (ok : S.ok) (h : Seats x N w) (a : HasNearestAngles N) (F : (KL.Ends.Model.ofTen S).Format w) : KeygenBounds N := (k.bounds h).1 (Ten.Allowed.allows_of_format ok k.modest F) a
end Keyed
end KL.Eval.Transformer.Keygen
