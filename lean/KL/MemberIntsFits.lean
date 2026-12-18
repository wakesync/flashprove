-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberIntsFits.lean: a laid layer keeps the frame's conditions, and is read back. -/
import KL.MemberIntsPart
namespace KL.Eval.Transformer.Part
open Finset KL.Eval.Int Allow.DenseEq
open Ints (Layer word)
open Spec (Tensors)
open Conditions (Everywhere innerOver IsSingle live NeuronsInRange)
open Conditions.Dense (LayerInRange AttentionFits NeuronsFit)
variable {X : Part} {S : Shared} {E : Ends} {far : Bool} {x : Layer}
instance {α} [Inhabited α] : Inhabited (Vec α) := ⟨⟨0, default⟩⟩
deriving instance Inhabited for Softmax, SpectralBound, Attention, AttentionWeights, MLP, Residual, FeedForward, MLPWeights, Helpers, Half, Part, Shared, UsedTokens
instance : Inhabited Int.Head := ⟨⟨.inr default, none, 0, 0, 0⟩⟩
deriving instance Inhabited for Int.Ends
def slots (far : Bool) : List Slot := (core default default default far).map (·.slot)
theorem slots_eq : (X.core S E far).map (·.slot) = slots far := by cases far <;> rfl
section
variable (h : Holds (X.core S E far) x)
include h
theorem held : Holds (X.headItems S E) x ∧ ((Holds (halfWords X.own "" (X.P * X.G) 256) x ∧ Holds (halfLines "" (X.P * X.G) 256 E.dModel [] fun _ => X.mlp) x) ∧ Holds (halfWords X.routed "routed_" (X.groups S) 64) x ∧
    Holds (halfLines "routed_" (X.groups S) 64 E.dModel [512] (housed S X.experts ⟨0, 0, 0⟩ <| ·.headD 0)) x) ∧ (X.B.routed.isSome → ∀ e < 512, ∀ c < E.dModel, x "router" [e, c] = housed S (X.router · c) 0 e) := by
  simp only [core, feedItems, holds_append] at h
  exact ⟨h.2.1, h.2.2.1.1, fun r e l c m => (congrFun (h.2.2.1.2 _ (.head _)) _).trans (if_pos (by simp [*]))⟩
theorem lit : (x "mask/ints/block" [0] = 1 ∧ x "mask/ints/plain" [0] = (if X.B.routed.isNone then 1 else 0) ∧ x "mask/ints/experts" [0] = if X.B.routed.isSome then 1 else 0) ∧
    (far → x "mask/ints/near" [0] = (if X.A.mask.isSome then 1 else 0) ∧ x "mask/ints/far" [0] = if X.A.mask.isNone then 1 else 0) := by
  simp only [core, switches, holds_append] at h; have a := h.2.2.2.1; have b := h.2.2.2.2; simp only [Holds, List.forall_mem_cons] at a
  refine ⟨⟨(congrFun a.1 _).trans lone_val, (congrFun a.2.1 _).trans lone_val, (congrFun a.2.2.1 _).trans lone_val⟩, ?_⟩
  rintro rfl; exact ⟨(congrFun (b _ (.head _)) _).trans lone_val, (congrFun (b _ (.tail _ (.head _))) _).trans lone_val⟩
theorem keys_are {j} (l : j < S.kvHeads) : (∀ p < 2, ∀ c < 64, let n := 128 * j + (64 * p + c); (x "first_k" [j, p, c] = X.W.firstK n ∧ ∀ i < 3, ∀ d < E.dModel, x "k" [j, p, c, i, d] = X.W.k n (E.dModel * i + d)) ∧
    x "first_v" [j, p, c] = X.W.firstV n ∧ ∀ i < 3, ∀ d < E.dModel, x "v" [j, p, c, i, d] = X.W.v n (E.dModel * i + d)) ∧
    (∀ c < 64, x "words/k" [j, c] = (X.A.kScale.getD j []).getD c 0) ∧ x "words/k_reach" [j] = X.H.kRadius j ∧ x "words/k_length" [j] = X.H.kLength j := by
  have h := (held h).1; simp only [Holds, headItems, List.forall_mem_cons] at h
  simp +contextual only [h, l, Item.val, List.forall₂_cons, List.Forall₂.nil, and_self, if_true, List.headD_cons, implies_true]
theorem queries_are {g j} (m : g < S.ratio) (l : j < S.kvHeads) : let k := S.kvHeads * g + j; (∀ p < 2, ∀ c < 64, let n := 128 * k + (64 * p + c)
    (∀ i < 3, ∀ d < E.dModel, x "q" [g, j, p, c, i, d] = X.W.q n (E.dModel * i + d)) ∧ ∀ d < E.dModel, x "o" [d, g, j, p, c] = X.W.out d n) ∧
    (∀ c < 64, x "words/q" [g, j, c] = (X.A.qScale.getD k []).getD c 0) ∧ x "words/o" [g, j] = X.A.pvScale.getD k 0 ∧ x "words/q_reach" [g, j] = X.H.qRadius k ∧ x "words/q_length" [g, j] = X.H.qLength k := by
  have h := (held h).1; simp only [Holds, headItems, List.forall_mem_cons] at h
  simp +contextual only [h, l, m, Item.val, List.forall₂_cons, List.Forall₂.nil, and_self, if_true, implies_true]
variable (ok : X.Ok S E)
include ok
theorem singles_are : ∀ s ∈ X.singles, IsSingle x s.1 s.2.1 ∧ x ("words/" ++ s.1) [0] = s.2.2 ∧ word x ("words/" ++ s.1) = s.2.2 := fun s m =>
  single_is (fun q k => h q (List.mem_append_left _ (List.mem_flatMap.2 ⟨s, m, k⟩))) (ok.typed s m)
variable (f : S.Held E)
include f
theorem ranged (le : E.dModel ≤ 8192) : (∀ s ∈ [("outer_eps", 90), ("gain", 44), ("longest", 56)], IsSingle x s.1 s.2) ∧ LayerInRange x ∧ NeuronsInRange x "" [] 256 ∧ NeuronsInRange x "routed_" [512] 128 := by
  have r k s b (m : (k, s, b) ∈ (slots false).map fun s => (s.1, s.2.2)) u : Slot.Has (k, [], s, b) (x k u) := by
    obtain ⟨⟨_, _, _, _⟩, n, ⟨⟩⟩ := List.mem_map.1 m
    exact (h.has (fun q m => ok.items f le far q (List.mem_append_left _ m)) (slots_eq ▸ (by cases far <;> decide +kernel : slots false ⊆ slots far) n) u :)
  have a := singles_are h ok; simp only [singles, closing, List.cons_append, List.nil_append, List.forall_mem_cons] at a
  refine ⟨by simp only [List.forall_mem_cons, a, true_and]; nofun, ⟨by simp only [List.forall_mem_cons, a, true_and]; nofun, fun y m l _ => r _ true _ (by clear * - m; revert y; decide +kernel) l, fun y m l _ => r _ false _ (by clear * - m; revert y; decide +kernel) l⟩, ?_, ?_⟩ <;>
  exact ⟨fun y m l _ => r _ true 8 (by clear * - m; revert y; decide +kernel) l, fun l _ => r _ true 10 (by decide +kernel) l, fun l _ => r _ true 25 (by decide +kernel) l, fun l _ => r _ true 22 (by decide +kernel) l, fun y m l _ => r _ false _ (by clear * - m; revert y; decide +kernel) l⟩
/-- What a reader takes of the shared values. -/
structure Like (T S : Shared) (context : ℕ) : Prop where
  sizes : T.kvHeads = S.kvHeads ∧ T.ratio = S.ratio ∧ T.experts = S.experts ∧ T.expertGroups = S.expertGroups
  rope : T.rope context = S.rope context
  late : 8192 < context → T.late = S.late
theorem read_back {T} (t : Like T S E.context) (k : 8192 < E.context → far) {U V : WeightedEnds} (e : U.toEnds = E) (code : E.embedding.norm.code = .code11x3) : Agree U V X.blocks (layerOf T E.dModel E.context x (X.P * X.G)) := by
  subst e
  have a := singles_are h ok; simp only [singles, closing, List.cons_append, List.nil_append, List.forall_mem_cons, String.reduceAppend] at a
  obtain ⟨fx, ⟨⟨dv, sm⟩, sh⟩, ⟨kv, hd⟩, ps, tm, mk⟩ := ok.form; simp only [List.forall_mem_cons] at sh
  obtain ⟨-, ⟨⟨w₁, l₁⟩, w₂, l₂⟩, rt⟩ := held h; have s := f.1; simp only [mem_Icc] at s
  have Q n (l : n < S.kvHeads * S.ratio) := by simpa only [Nat.div_add_mod] using queries_are h (Nat.div_lt_of_lt_mul l) (Nat.mod_lt n s.1.1)
  have row {l : List (List ℤ)} {n i} (u : l.length = n ∧ ∀ r ∈ l, r.length = 64) (v : i < n) : (l.getD i []).length = 64 := u.2 _ (by simp [u.1, v])
  have A : attentionOf T U.context x = X.A := by
    rw [fx]; simp only [attentionOf, t.sizes, t.rope, a, Attention.mk.injEq, kv, hd, true_and, and_true]
    refine ⟨by rcases ps with p | p <;> simp [p], ?_, ?_, listed_eq [] (hd ▸ sh.1.1.1) fun n l => listed_eq 0 (row sh.1.1 (hd ▸ l)) (Q n l).2.1,
      listed_eq [] (kv ▸ sh.2.1.1.1) fun n l => listed_eq 0 (row sh.2.1.1 (kv ▸ l)) (keys_are h l).2.1, listed_eq 0 (hd ▸ sm) fun n l => (Q n l).2.2.1⟩
    · rw [tm]; exact if_congr (and_congr_right fun c => by rw [t.late c]; cases X.A.pos <;> simp) rfl rfl
    · by_cases c : U.context ≤ 8192 <;> simp only [c, if_true, if_false, true_or, false_or] at mk ⊢; · exact mk.symm
      rw [((lit h).2 (k (by omega))).2]; rcases mk with p | ⟨p, -⟩ <;> simp [p]
  have G {R} (m : R ∈ X.B.routed) : X.groups S = S.expertGroups := if_pos (Option.isSome_of_mem m)
  have B : feedOf T x (X.P * X.G) = X.B := by
    rw [feedOf, mlp_eq w₁ ok.own.2.2.1 ok.own.2.1, ok.own.1.1, (lit h).1.2.2]; simp only [a, t.sizes, ← ok.norm.1]
    refine congrArg (FeedForward.mk _ · _) ?_
    cases r : X.B.routed; · simp
    obtain ⟨⟨e, -⟩, p, q, -⟩ := ok.routed _ r; rw [G r] at w₂; simp [mlp_eq w₂ q p, e]
  have n (n : ℕ) : (n % 128 / 64 < 2 ∧ n % 64 < 64) ∧ 128 * (n / 128) + (64 * (n % 128 / 64) + n % 64) = n := by omega
  have d k (l : k < ByteCode.code11x3.span U.dModel) : k / U.dModel < 3 ∧ k % U.dModel < U.dModel := by
    replace l : k < 3 * (U.dModel / 1) := l; exact ⟨Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ (by omega)⟩
  have K m (l : m < 128 * X.A.kvHeads) := by simpa only [(n m).2] using (keys_are h (j := m / 128) (by omega)).1 _ (n m).1.1 _ (n m).1.2
  have Q' m (l : m < 128 * X.A.heads) := by simpa only [(n m).2] using (Q (m / 128) (by omega)).1 _ (n m).1.1 _ (n m).1.2
  refine ⟨_, _, _, _, _, _, _, _, _, _, ⟨rfl, by rw [layerOf, A, B]⟩, ⟨dv, by rw [ok.norm.1, code]; rfl⟩, ?_, ok.formats.2.2.2.2.2.2 ▸ lines_agree l₁ .nil (by rw [← ok.own.1.1, ok.own.2.1.1]), fun R m => ?_, fun R m _ _ _ _ _ => ?_⟩
  · rw [code]; refine ⟨fun m l k u => ?_, fun m l k u => ?_, fun m l k u => ?_, fun c u m l => ?_, fun m l => (K m l).1.1.symm, fun m l => (K m l).2.1.symm⟩ <;> simp only [projectionsOf, bytesAt, querySpot, keySpot, t.sizes, List.cons_append, List.nil_append]
    exacts [by rw [(Q' m l).1 _ (d k u).1 _ (d k u).2, Nat.div_add_mod], by rw [(K m l).1.2 _ (d k u).1 _ (d k u).2, Nat.div_add_mod], by rw [(K m l).2.2 _ (d k u).1 _ (d k u).2, Nat.div_add_mod], ((Q' m l).2 c u).symm]
  · obtain ⟨⟨rfl, -, p, -⟩, q, -⟩ := ok.routed _ m; rw [G m] at l₂
    have u : place T = place S := by unfold place; rw [t.sizes.2.2.1]
    have v {α} (g : ℕ → α) z {e} := housed_place (S := S) ⟨dvd_trans (by decide) s.2.2.2.2.1, s.2.2.2.1⟩ g z (e := e)
    refine ⟨p, fun e l c y => ?_, fun e l => ?_⟩ <;> simp only [u, t.sizes, ok.formats]
    · rw [rt (Option.isSome_of_mem m) _ (v id 0 l).1 c y, (v _ _ l).2]
    · simpa only [List.headD_cons, (v _ _ l).2] using lines_agree l₂ (.cons (v id 0 l).1 .nil) (M := X.routed.M) (by rw [q.1])
  · rcases ps with p | p <;> rw [p] at m <;> cases m; rfl
end
/-- What a layer's conditions read of the model. -/
structure Based (v : Tensors) (S : Shared) (D : ℕ) : Prop where
  sizes : live (v 0 "mask/d0*") 8192 = D ∧ live (v 0 "mask/head0*") 32 = S.kvHeads ∧ live (v 0 "mask/query*") 16 = S.ratio
  words : v 0 "model/wide" [0] = S.ω ∧ v 0 "model/half_root" [0] = S.ρ ∧ v 0 "model/turn" [0] = S.τ
variable {v : Tensors} {i : ℕ} (h : Holds (X.core S E far) (v i)) (ok : X.Ok S E) (f : S.Held E) (b : Based v S E.dModel)
include h ok f b
theorem fits (d) : AttentionFits (Ints.exp16 17 d) (1024 < E.context) v i ∧ NeuronsFit v i (range (X.P * X.G)) (range S.expertGroups) ∧ Conditions.Dense.LengthsFit v i (range (X.P * X.G)) (range S.expertGroups) := by
  have a := singles_are h ok; simp only [singles, closing, List.cons_append, List.nil_append, List.forall_mem_cons, String.reduceAppend] at a
  obtain ⟨-, ⟨⟨w₁, l₁⟩, w₂, l₂⟩, -⟩ := held h
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨⟨-, -, c, t⟩, u, ⟨k, y⟩, q⟩ := ok.heads; simp only [ok.formats, ok.form.2.2.1, List.forall_mem_cons] at c t u k y q
    have w : v i "words/cap" [0] = X.H.κ ∧ v i "words/often" [0] = X.H.μ ∧ v i "words/root" [0] = X.H.ϱ := by simp only [a, and_self]
    simp only [AttentionFits, a, b.sizes, b.words, table_eq, table_end]
    refine ⟨u.1, u.2.1, by cases p : X.A.pos <;> simpa [p] using u.2.2, t.2.2.2.2.2.2.1.2, fun j l => ?_⟩; have K := keys_are h l
    refine ⟨((head_iff (key := "k") (head := [j]) (fun p m c n => (K.1 p m c n).1) K.2.1 w K.2.2).1 (k j l)).2, ?_, fun p m c n => (inner_eq (K := .finest) fun j r d s => ⟨(K.1 p m c n).2.2 j r d s, (K.1 p m c n).2.2 j r d s⟩).trans_le (y _ (by omega)), fun g m => ?_⟩
    · simp only [List.forall_mem_cons, Conditions.HasBits, ev_cons, ev_nil]
      exact ⟨fun p m d n => (K.1 p m d n).1.1 ▸ (c _ (by omega)).1, fun p m d n => (K.1 p m d n).2.1 ▸ (c _ (by omega)).2, nofun⟩
    · have Q := queries_are h m l; obtain ⟨q₁, q₂, -, q₃, q₄⟩ := (q _ (below l m)).1; rw [(split_at _ g l).2] at q₂
      refine ⟨((head_iff (key := "q") (head := [g, j]) (fun p m c n => ⟨rfl, (Q.1 p m c n).1⟩) Q.2.1 w Q.2.2.2).1 q₁).2, by rwa [Q.2.2.2.2, K.2.2.2], ?_⟩
      rw [Q.2.2.1]; unfold rowsFor at q₃ q₄; unfold Conditions.extraBits
      by_cases z : E.context ≤ 1024 <;> simp only [z, ← not_le, not_true, not_false_iff, if_true, if_false, decide_true, decide_false, Bool.false_eq_true] at q₃ q₄ ⊢ <;> simp only [not_le] at q₄ ⊢
      exacts [⟨q₄, nofun⟩, ⟨q₄, fun _ => q₃⟩]
  · simp only [NeuronsFit, a, b.sizes, b.words, mem_range]
    refine ⟨ok.cap.2, fun g l => ⟨words_small w₁ ok.own.2.2.1 g, words_bent w₁ ok.own.2.2.1 l, lines_short l₁ .nil ok.own.2.2.2 l⟩, fun g l => ⟨words_small w₂ ok.ranged g, fun y => ?_⟩⟩
    rw [(lit h).1.2.2] at y; replace l : g < X.groups S := by unfold groups; split <;> simp_all
    exact ⟨words_bent w₂ ok.ranged l, fun e m _ => lines_short l₂ (.cons m .nil) (ok.short f m) l⟩
  · obtain ⟨-, p, q, r, s, -⟩ := ok.lengths
    have o (g : ℤ → ℤ) : ∑ j ∈ range (X.P * X.G), v i "words/counts" [j] * g (v i "words/curve" [j]) = ∑ j ∈ range (X.B.mlp.hidden / 128), X.B.mlp.downScale.getD j 0 * g (X.H.curve j) := by
      rw [← ok.own.1.1, ← ok.own.1.2, show X.own.M.hidden / 128 = X.P * X.G by rw [ok.own.2.1.1]; simp]; exact words_sum w₁ (.inl rfl) g
    have u (g : ℤ → ℤ) : ∑ j ∈ range S.expertGroups, v i "words/routed_counts" [j] * g (v i "words/routed_curve" [j]) = X.B.routed.elim 0 fun R => ∑ j ∈ range (R.expert.hidden / 128), R.expert.downScale.getD j 0 * g (X.H.expertCurve j) := by
      refine (words_sum w₂ (by unfold groups; split <;> simp) g).trans ?_; unfold groups; cases z : X.B.routed; · rfl
      obtain ⟨⟨rfl, c, -⟩, y, -⟩ := ok.routed _ z; simp only [Option.elim, ← c, show X.routed.M.hidden / 128 = S.expertGroups by rw [y.1]; simp]; rfl
    simp only [Conditions.Dense.LengthsFit, Conditions.NormTakes, a, b.sizes, b.words]
    rw [o fun _ => 1, u fun _ => 1, o (· * 7900000 + 2 ^ 22), u (· * 7900000 + 2 ^ 22), show (128 : ℤ) * S.ratio * S.kvHeads = 128 * X.A.heads by rw [ok.form.2.2.1.2]; push_cast; ring]
    exact ⟨p, q, r, s, ok.norm.2.2⟩
end KL.Eval.Transformer.Part
