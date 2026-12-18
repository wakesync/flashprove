-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberWithin.lean: a member of a spec keeps the sizes of its frame. -/
import KL.MemberWithinGeneral
import KL.EvalTop
import KL.DslWalkClass
import KL.ReadIntsCases
namespace KL.Menu
open Narrow Eval
open Dsl (Value Model)
variable [Depth]
/-- What all frames ask of a network. -/
structure Lodged {S : Scheme} (N : Network S) : Prop where
  (present : present S.numerics) (vocab : S.vocab N.ends = tokens) (context : S.context N.ends = Depth.context) (depth : 0 < N.layers.length ∧ N.layers.length ≤ layers)
variable {spec : Dsl.Spec} {m : Model}
theorem plainly_ok {D} (c : spec.plainly D) (k : m ∈ spec.families) : ∃ j, (m, j) ∈ spec.families.zipIdx 1 ∧ fitting spec m ∧ (m.scheme = .general → General.turnsPlain (scope (Views.Wide.host (Views.kit D)) j m) m) := by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem k; have u : (spec.families[i], 1 + i) ∈ spec.families.zipIdx 1 := List.mem_iff_getElem.2 ⟨i, by simpa, by simp⟩
  exact ⟨_, u, of_decide_eq_true (List.all_eq_true.1 c _ u)⟩
theorem lodged {S : Scheme} {N : Network S} (c : fitting spec m) (h : N.Instantiates m) (e : ("vocab", Value.int (S.vocab N.ends)) ∈ S.endFields N.ends ∧ ("context", Value.int (S.context N.ends)) ∈ S.endFields N.ends) : Lodged N := by
  obtain ⟨⟨p, a, b⟩, c, -⟩ := of_decide_eq_true c; obtain ⟨⟨n, -⟩, σ, l, h, -⟩ := h
  have k {key x} {n : ℕ} (e : m.field key = .int n) (u : (key, x) ∈ S.endFields N.ends) : IsConstant n x := by have := h _ u; rw [e] at this; exact this
  exact ⟨n ▸ p, Int.natCast_inj.1 (int_of_isAll (k a e.1)), Int.natCast_inj.1 (int_of_isAll (k b e.2)), by simpa using (piles_ok c l).1⟩
theorem lodged_general {N : Network General.scheme} (c : fitting spec m) (h : N.Instantiates m) : Lodged N := lodged c h (by simp [General.scheme, General.Ends.written, embeddingAndHead])
theorem lodged_hybrid {N : Network Hybrid.scheme} (c : fitting spec m) (h : N.Instantiates m) : Lodged N ∧ ∀ b ∈ N.layers.flatten, ∀ E, Hybrid.Block.kind b = .moe E → E.top_k ≤ Depth.picks.1 ∧ Depth.grain ∣ E.hidden := by
  refine ⟨lodged c h (by simp [Hybrid.scheme, Hybrid.Ends.fields]), fun b u E e => ?_⟩
  obtain ⟨-, c, -⟩ := of_decide_eq_true c; obtain ⟨⟨n, -⟩, σ, l, -⟩ := h; obtain ⟨-, s, -, -, -, l⟩ := piles_ok c l
  obtain ⟨x, v, u⟩ := List.mem_flatten.1 u; obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem v; obtain ⟨c, l⟩ := l i (by simpa); rw [List.getElem_map] at l
  obtain ⟨_, c, l, -⟩ := blocks_admit c l; obtain ⟨_, k, l⟩ := forall₂_right l _ (List.mem_map_of_mem u); obtain ⟨-, ⟨_, f, rfl⟩, c⟩ := c _ k
  obtain ⟨_, _, _⟩ := b; subst e; obtain ⟨rfl, -, l⟩ := node_admits l
  obtain ⟨p, q, r⟩ := of_decide_eq_true (of_decide_eq_true c n) (by simp [Value.isNode])
  have y := l "expert"; generalize (Value.node "MoE" f).field "expert" = z at q r y; cases z <;> try contradiction
  exact ⟨(among_ok p (l "top_k")).2.1, (among_ok r ((node_admits y).2.2 "hidden")).2.2⟩
open Transformer in
theorem lodged_transformer {N : Network scheme} (c : fitting spec m) (h : N.Instantiates m) (a : spec.Affords m N.written) (forms : ∀ x ∈ N.layers, ∃ A W B p q r, x = [.attention A W, .feedForward B p q r]) :
    (Lodged N ∧ (show Int.WeightedEnds from N.ends).keygen = false) ∧ (Depth.far → ∀ g < N.layers.length / 4, ∃ j < 4, ∃ A W l, N.layers[4 * g + j]? = some (.attention A W :: l) ∧ A.mask = none) := by
  have H := lodged c h (by simp [scheme, Int.Ends.fields, Int.nat]); obtain ⟨-, c, d⟩ := of_decide_eq_true c; obtain ⟨⟨n, -⟩, σ, l, h, -⟩ := h; obtain ⟨d, f⟩ := d n
  refine ⟨⟨H, ?_⟩, fun far g lt => ?_⟩
  · have := h _ (.head _); dsimp only [Named.name, Named.value] at this; rw [d] at this; change _ = _ at this; by_contra k; simp_all
  suffices ∃ j < 4, ∀ A W B p q r, N.layers[4 * g + j]? = some [.attention A W, .feedForward B p q r] → A.mask = none by
    obtain ⟨j, u, k⟩ := this; have lt : 4 * g + j < N.layers.length := by omega
    obtain ⟨A, W, B, p, q, r, e⟩ := forms _ (List.getElem_mem lt); have e := (List.getElem?_eq_getElem lt).trans (congrArg _ e); exact ⟨j, u, _, _, _, e, k _ _ _ _ _ _ e⟩
  obtain f | f := of_decide_eq_true (f far)
  · obtain ⟨x, u, f⟩ := List.any_eq_true.1 f; obtain ⟨f, four⟩ := of_decide_eq_true f
    have := (a (List.ne_nil_of_mem u)).2 x u f; rw [four] at this
    refine (this g (by simpa [Model.depth, Model.layers, Model.field, Model.value, Network.written, Value.field, Value.most] using lt)).imp fun j => .imp_right fun k A W B p q r e => ?_
    have e' : (N.written.layers.entry [4 * g + j]) = .list [A.written, B.written] := by
      simp [Model.layers, Model.field, Model.value, Network.written, Value.field, Value.entry, e]; exact ⟨rfl, rfl⟩
    rw [Model.blocks, e'] at k; cases z : A.mask; · rfl
    simp [Dsl.Cost.causal, Dsl.Cost.block, Dsl.Cost.plain, Value.inLayer, Value.rewrite, Value.rewriteItems, Value.rewriteFields, Value.items, Int.Attention.written, Value.isNode, Value.field, List.lookup_cons, z, Value.isWord] at k
  obtain ⟨-, s, v, -, most, l⟩ := piles_ok c l; rw [List.length_map] at most
  obtain ⟨j, u, f⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 f s v) g (List.mem_range.2 (lt.trans_le (Nat.div_le_div_right most))))
  refine ⟨j, List.mem_range.1 u, fun A W B p q r e => ?_⟩; obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨c, l⟩ := l _ (by simpa using lt); rw [List.getElem_map, e] at l
  obtain ⟨_, c, _ | ⟨x, -⟩, -⟩ := blocks_admit c l; obtain ⟨k, ⟨_, y, rfl⟩, -⟩ := c _ (.head _); obtain ⟨rfl, -, x⟩ := node_admits x
  have x := x "mask"; rw [of_decide_eq_true (List.all_eq_true.1 f _ k) (by simp [Value.isNode])] at x
  cases z : A.mask; · rfl
  simp [Admits, Value.field, List.lookup_cons, z] at x
omit [Depth]
theorem among_inLayer {a b g i} : ∀ {x : Value}, Narrow.among a b g x → x.inLayer i = x
  | .int _, _ | .upTo .., _ | .size .., _ => rfl
  | .once _ x, c => congrArg (Value.once _) (among_inLayer (x := x) c)
  | .choice .., c => have c := of_decide_eq_true c; congrArg₂ Value.choice (among_inLayer c.1) (among_inLayer c.2)
theorem grained_ok {S : Scheme} {N : Network S} {q} (c : m.grained q) (h : N.Instantiates m) {x b ts} {n : ℕ} (v : x ∈ N.layers) (u : b ∈ x) (e : S.written b = .node q.1 ts) (k : q.of (.node q.1 ts) = .int n) : q.2.2.2.1 ≤ n ∧ n ≤ q.2.2.2.2.1 ∧ q.2.2.2.2.2 ∣ n := by
  obtain ⟨-, σ, l, -⟩ := h; obtain ⟨-, s, -, -, -, l⟩ := piles_ok c l
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem v; obtain ⟨c, l⟩ := l i (by simpa); rw [List.getElem_map] at l
  obtain ⟨_, c, l, -⟩ := blocks_admit c l; replace l := forall₂_right l _ (List.mem_map_of_mem u); obtain ⟨_, j, l⟩ := l; obtain ⟨-, ⟨_, f, rfl⟩, c⟩ := c _ j
  replace l := e ▸ l; obtain ⟨z, -, l⟩ := node_admits l; subst z; obtain ⟨p, r⟩ := of_decide_eq_true c (by simp [Value.isNode])
  refine among_ok (σ := σ) r (k ▸ ?_); obtain ⟨a, key, _ | z, _⟩ := q; · exact l key
  have y := l key; replace p := p rfl; simp only [Dsl.Grain.of, Option.elim] at p y ⊢; generalize (Value.node a f).field key = g at p y; cases g <;> try contradiction
  have y' := y; rw [Admits] at y'; obtain ⟨_, g, -⟩ := y'; rw [g] at y ⊢; exact (node_admits y).2.2 z
theorem marked_ok {S : Scheme} {N : Network S} {name key word yes} (c : m.marked name key word yes) (h : N.Instantiates m) {x b ts t} (v : x ∈ N.layers) (u : b ∈ x) (e : S.written b = .node name ts) (k : ((Value.node name ts).field key).title = some t) : decide (t = word) = yes := by
  obtain ⟨-, σ, l, -⟩ := h; obtain ⟨-, s, -, -, -, l⟩ := piles_ok c l
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem v; obtain ⟨c, l⟩ := l i (by simpa); rw [List.getElem_map] at l
  obtain ⟨_, c, l, -⟩ := blocks_admit c l; replace l := forall₂_right l _ (List.mem_map_of_mem u); obtain ⟨_, j, l⟩ := l; obtain ⟨-, ⟨_, f, rfl⟩, c⟩ := c _ j
  replace l := e ▸ l; obtain ⟨z, -, l⟩ := node_admits l; subst z; have p := of_decide_eq_true c (by simp [Value.isNode]); have y := l key
  generalize (Value.node _ f).field key = g at p y; generalize Value.field _ key = g' at k y
  unfold Value.title at p; split at p
  · rw [Admits] at y; obtain ⟨_, rfl, -⟩ := y; cases k; simpa using p
  · simp only [Admits] at y; subst y; cases k; simpa using p
  cases p
theorem wide_steps {S : Scheme} {N : Network S} (c : Narrow.among 1 8192 512 m.width) (h : N.Instantiates m) (e : ("d_model", Value.int (S.d_model N.ends)) ∈ S.endFields N.ends) : 512 ∣ S.d_model N.ends := by
  obtain ⟨-, σ, -, h, -⟩ := h; have := h _ e; dsimp only [Named.name, Named.value] at this
  refine (among_ok (σ := σ) c ?_).2.2; unfold Model.width at c ⊢; generalize m.field "d_model" = x at c this; exact among_inLayer c ▸ this
theorem cases_hybrid {far} {N : Network Hybrid.scheme} (c : m.cased far) (h : N.Instantiates m) : ∀ b ∈ N.layers.flatten, (∀ M, Hybrid.Block.kind b = .mamba2 M → M.extended_scan = far) ∧ ∀ A, Hybrid.Block.kind b = .attention A → A.softmax.isSome = far := fun ⟨_, _, _⟩ u => by
  obtain ⟨x, v, u⟩ := List.mem_flatten.1 u; obtain ⟨⟨p, q⟩, -⟩ := of_decide_eq_true c
  refine ⟨?_, ?_⟩ <;> rintro E rfl
  · rw [← marked_ok q h v u rfl rfl]; cases E.extended_scan <;> rfl
  cases e : E.softmax
  · exact marked_ok (t := "exp") p h v u rfl (by simp [Value.field, Hybrid.Attention.fields, List.lookup, e, Value.title])
  exact marked_ok (t := "blockwise") p h v u rfl (by simp [Value.field, Hybrid.Attention.fields, List.lookup, e, Value.title])
theorem cased_transformer {far c} {N : Network Transformer.scheme} (k : m.cased far) (h : N.Instantiates m) (e : m.context = c ∧ far = decide (8192 < c)) : ∀ x ∈ N.layers, ∀ A W B p q r, x = [.attention A W, .feedForward B p q r] → A.Cased c := fun x v A W B p q r u => by
  obtain ⟨⟨a, -⟩, b⟩ := of_decide_eq_true k; replace b := b (h.1.1 ▸ by decide); rw [e.1] at b; have i : Int.Block.attention A W ∈ x := by rw [u]; exact .head _
  have s := grained_ok b.1 h v i rfl rfl; have t := grained_ok b.2 h v i rfl rfl
  refine ⟨e.2 ▸ ?_, s.2.1.antisymm s.1, t.2.1.antisymm t.1⟩
  have := marked_ok a h v i rfl (t := if A.softmax.blockwise.isSome then "blockwise" else (A.softmax.curve.written.title.getD "")) (by
    show A.softmax.written.title = _; obtain ⟨_ | _ | _, _ | _⟩ := A.softmax <;> rfl)
  rw [← this]; obtain ⟨_ | _ | _, _ | _⟩ := A.softmax <;> rfl
variable {far} (c : Narrow.among 1 8192 512 m.width ∧ ∀ q ∈ m.scheme.grains far, m.grained q)
include c
theorem steps_transformer {N : Network Transformer.scheme} (h : N.Instantiates m) : 512 ∣ (show Int.WeightedEnds from N.ends).dModel ∧ ∀ x ∈ N.layers, ∀ A W B p q r, x = [.attention A W, .feedForward B p q r] → 4 ∣ A.kvHeads ∧ ∀ R ∈ B.routed, 32 ∣ R.experts := by
  rw [h.1.1] at c
  refine ⟨wide_steps c.1 h (by simp [Transformer.scheme, Int.Ends.fields, Int.nat]), fun x v A W B p q r e => ⟨(grained_ok (c.2 _ (.head _)) h v (b := .attention A W) (by rw [e]; exact .head _) rfl rfl).2.2, fun R k => ?_⟩⟩
  exact (grained_ok (c.2 _ (.tail _ (.head _))) h v (b := .feedForward B p q r) (by rw [e]; exact .tail _ (.head _)) (show B.written = _ by rw [Int.FeedForward.written, k]; rfl) rfl).2.2
theorem steps_hybrid {N : Network Hybrid.scheme} (h : N.Instantiates m) : 512 ∣ Hybrid.Ends.d_model N.ends ∧ ∀ b ∈ N.layers.flatten, (∀ E, Hybrid.Block.kind b = .moe E → 8 ∣ E.experts ∧ 256 ∣ E.shared_hidden) ∧ ∀ M, Hybrid.Block.kind b = .mamba2 M → far → M.groups = 8 := by
  rw [h.1.1] at c
  refine ⟨wide_steps c.1 h (by simp [Hybrid.scheme, Hybrid.Ends.fields]), fun ⟨_, _, _⟩ u => ?_⟩; obtain ⟨x, v, u⟩ := List.mem_flatten.1 u
  refine ⟨?_, ?_⟩ <;> rintro E rfl
  · exact ⟨(grained_ok (c.2 _ (.head _)) h v u rfl rfl).2.2, (grained_ok (c.2 _ (.tail _ (.head _))) h v u rfl rfl).2.2⟩
  rintro rfl; have := grained_ok (c.2 _ (.tail _ (.tail _ (.head _)))) h v u rfl rfl; exact this.2.1.antisymm this.1
theorem steps_general {N : Network General.scheme} (h : N.Instantiates m) : 512 ∣ General.Ends.d_model N.ends ∧ ∀ x ∈ N.layers, ∀ A M, x = [.attention A, .tiledMLP M] → 4 ∣ A.heads ∧ 8 ∣ M.experts := by
  rw [h.1.1] at c
  exact ⟨wide_steps c.1 h (by simp [General.scheme, General.Ends.written, embeddingAndHead]), fun x v A M e => ⟨(grained_ok (c.2 _ (.head _)) h v (b := .attention A) (by rw [e]; exact .head _) rfl rfl).2.2, (grained_ok (c.2 _ (.tail _ (.head _))) h v (b := .tiledMLP M) (by rw [e]; exact .tail _ (.head _)) rfl rfl).2.2⟩⟩
omit c in
theorem fixed_general {N : Network General.scheme} {n : ℕ} (c : m.cased far) (e : m.field "context" = .int n) (h : N.Instantiates m) : ∀ x ∈ N.layers, ∀ A M, x = [.attention A, .tiledMLP M] → A.pv_shift = (if n ≤ 1024 then 40 else 43) ∧ A.min_reciprocal = if n ≤ 1024 then 0 else 18 := fun x v A M u => by
  obtain ⟨a, b⟩ := (of_decide_eq_true c).2 (by rw [h.1.1]; decide); rw [show m.context = n by rw [Model.context, e]; rfl] at a b
  have p := grained_ok (n := A.pv_shift) a h v (b := .attention A) (by rw [u]; exact .head _) rfl rfl; have q := grained_ok (n := A.min_reciprocal) b h v (b := .attention A) (by rw [u]; exact .head _) rfl rfl
  exact ⟨p.2.1.antisymm p.1, q.2.1.antisymm q.1⟩
end KL.Menu
