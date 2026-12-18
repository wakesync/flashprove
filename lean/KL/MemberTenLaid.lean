-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberTenLaid.lean: under public numbers, each member has tensors in the format. -/
import KL.MemberTen
import KL.EvalBoundsTransformer
namespace KL.Eval.Transformer.Keygen
open Finset Conditions KL.Eval.Int Spec
open Ten hiding Block
open Llama (pA cA member)
def shapes (S : Settings) : Bridge.Shapes := (0, "embedding/lines", [Dims.lines - 1, Dims.width - 1]) :: (0, "head/lines", [Dims.lines - 1, S.code.features * S.code.columns - 1]) ::
  (List.range S.layers.size).flatMap fun i => (ranges S (i + 1)).map fun r => (i + 1, r.key, tops r.axes)
def neuronsAt (P : ℕ) (W : MLPWeights) (key : String) (g : ℕ → ℕ) : ℤ := if key = "down" then W.down (g 0) (128 * g 1 + g 2) else (if key = "up" then W.up else W.gate) (128 * g 0 + g 1) (P * g 2 + g 3)
def raw (N : Network scheme) : Spec.Tensors
  | 0, key, l => let v := l.getD 0 0; if v < N.ends.vocab then (if key = "head/lines" then N.ends.headWeights else N.ends.embeddingWeights) v (l.getD 1 0) else 0
  | i + 1, key, l => match N.layers[i]? with
    | some [.attention A W, .feedForward _ own r e] => let g (j : ℕ) := l.getD j 0; let P := N.ends.embedding.norm.code.places N.ends.dModel; let Q := A.norm.code.places N.ends.dModel
      let one := 128 * g 0 + 64 * g 1 + g 2; let two j := 128 * (A.kvHeads * g j + g (j + 1)) + 64 * g (j + 2) + g (j + 3); let routed key := neuronsAt Q (e (g 0)) key fun j => g (j + 1)
      ([("q", W.q (two 0) (P * g 4 + g 5)), ("k", W.k one (P * g 3 + g 4)), ("v", W.v one (P * g 3 + g 4)), ("first_k", W.firstK one), ("first_v", W.firstV one), ("o", W.out (g 0) (two 1)), ("router", r (g 0) (g 1)),
        ("routed_gate", routed "gate"), ("routed_up", routed "up"), ("routed_down", routed "down")].lookup key).getD (neuronsAt Q own key g)
    | _ => 0
/-- **The member's tensors.** -/
def lay (S : Settings) (N : Network scheme) : Spec.Tensors := fun i k l => if ∃ q ∈ shapes S, (q.1 = i ∧ q.2.1 = k) ∧ List.Forall₂ (· ≤ ·) l q.2.2 then raw N i k l else 0
variable {x : Numbers} {S : Settings} {N : Network scheme}
theorem lay_holds : (shapes S).Hold (lay S N) := fun i k l h => by
  obtain ⟨⟨⟨_, _, t⟩, m, ⟨rfl, rfl⟩, le⟩, -⟩ := ite_ne_right_iff.1 h; exact ⟨t, m, le⟩
theorem lay_at {i key axes b l} (hi : i < S.layers.size) (m : ranged key axes b ∈ ranges S (i + 1)) (h : List.Forall₂ (· < ·) l (Allowed.sizes axes)) : lay S N (i + 1) key l = raw N (i + 1) key l :=
  if_pos ⟨_, .tail _ (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem m⟩)), ⟨rfl, rfl⟩, Allowed.le_tops.1 (fun _ => id) l h⟩
theorem Keyed.seats (k : Keyed x S) (h : Written x N) : Seats x N (lay S N) := by
  have z := k.sizes.1; have fit := (Settings.sized (S := S)).fit; have e := h.1; have code : S.code = x.ends.embedding.norm.code.coding := congrArg (·.code) k.bare
  have two (K : ByteCode) {n} (m : n < K.span Dims.width) : List.Forall₂ (· < ·) [n / K.places Dims.width, n % K.places Dims.width] (Allowed.sizes [K.coding.axis, K.coding.column]) := by
    have := pairs.1 (fun a p b q => And.intro p q) n m; simpa only [Allowed.sizes, List.map, K.coding.axes, ← K.outputs_eq, ← K.same.1, List.forall₂_cons, List.Forall₂.nil, and_true] using this
  refine ⟨e, h.2.length_eq, fun i y m => ?_, fun v m => ⟨fun c o => ?_, fun c o => ?_⟩⟩; rotate_left
  · dsimp only [lay]; rw [if_pos ⟨_, .head _, ⟨rfl, rfl⟩, by simp; omega⟩]; simp [raw, e, m]
  · rw [ByteCode.span, ByteCode.outputs_eq, (ByteCode.same _).1, ← code] at o; dsimp only [lay]; rw [if_pos ⟨_, .tail _ (.head _), ⟨rfl, rfl⟩, by simp; omega⟩]; simp [raw, e, m]
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 m
  obtain ⟨W, own, r, u, s⟩ := (List.forall₂_iff_get.1 h.2).2 i (h.2.length_eq ▸ hi) hi
  replace s := (List.getElem?_eq_getElem _).trans (congrArg some s); have f := k.layer (List.mem_of_getElem? m); have b := k.block m
  simp only [List.get_eq_getElem] at s; generalize x.layers[i] = y at *
  have L {key axes b l} := lay_at (N := N) (key := key) (axes := axes) (b := b) (l := l) (k.depth ▸ hi)
  rw [← (bare_parts S _).1.1, ranges, S.bare_block, b, show S.bare.code = _ from code] at L
  have q {n} (m : n < 128 * y.1.heads) : List.Forall₂ (· < ·) (queryAt y.1.kvHeads n) (Allowed.sizes [gA, hA, pA, cA]) := by
    rw [f.1.2.1.1] at m; rw [f.1.2.1.2]; simpa only [Allowed.sizes, List.map, gA_size, hA_size] using! (spans_queries _ _ _).1 (fun _ => id) n m
  have p {n} (m : n < 128 * y.1.kvHeads) : List.Forall₂ (· < ·) (keyAt n) (Allowed.sizes [hA, pA, cA]) := by rw [f.1.2.1.2] at m; simpa only [Allowed.sizes, List.map, hA_size] using! (spans_keys _ _).1 (fun _ => id) n m
  have a (n) : 128 * (n / 128) + 64 * (n % 128 / 64) + n % 64 = n := by omega
  have half {M : MLP} (o : (M.rules x.sum).Hold) {name under l V} (m : (M.ten, name, under) ∈ (Int.block y.1 y.2).halves) (le : List.Forall₂ (· < ·) l (Allowed.sizes under))
      (t : ∀ key ∈ ["gate", "up", "down"], ∀ j, raw N (i + 1) (name ++ key) (l ++ j) = neuronsAt (y.1.norm.code.places Dims.width) V key (j.getD · 0)) : let u := lay S N (i + 1)
      M.Seats y.1.norm.code V (u (name ++ "gate") <| l ++ ·) (u (name ++ "up") <| l ++ ·) (u (name ++ "down") <| l ++ ·) := by
    have g {n} (m : n < M.hidden) : List.Forall₂ (· < ·) (neuronAt n) (Allowed.sizes [M.ten.axis, member]) := by have := M.facts o; simp [neuronAt, Allowed.sizes]; omega
    have L {key axes b j} (v) (c : List.Forall₂ (· < ·) j (Allowed.sizes axes)) := L (key := key) (axes := under ++ axes) (b := b) (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, m, v⟩)) (by rw [Allowed.sizes, List.map_append]; exact List.rel_append le c)
    refine ⟨fun n v c d => ?_, fun n v c d => ?_, fun c d n v => ?_⟩ <;> (try dsimp only) <;> [rw [L (.tail _ (.head _)) (List.rel_append (g v) (two _ d))]; rw [L (.tail _ (.tail _ (.head _))) (List.rel_append (g v) (two _ d))]; rw [L (.head _) (.cons (d.trans_eq channel_size.symm) (g v))]] <;>
      rw [t _ (by simp)] <;> simp [neuronsAt, neuronAt, Nat.div_add_mod]
  refine ⟨W, own, r, u, s, ⟨fun n v c d => ?_, fun n v c d => ?_, fun n v c d => ?_, fun c d n v => ?_, fun n v => ⟨?_, ?_⟩⟩, half f.2.2.1.2 (.head _) .nil ?_, fun R v j o => ⟨fun c d => ?_, half (l := [j]) (name := "routed_") (under := [expert]) (f.2.2.2 R v).1 (by simp [Ten.Block.halves, Int.block, Option.mem_def.1 v, Experts.ten])
    (.cons (o.trans_eq (expert_size.trans (f.2.2.2 R v).2.1.symm).symm) .nil) ?_⟩⟩ <;> try dsimp only
  on_goal 1 => rw [L (.head _) (List.rel_append (q v) (two _ d))]
  on_goal 2 => rw [L (.tail _ (.head _)) (List.rel_append (p v) (two _ d))]
  on_goal 3 => rw [L (.tail _ (.tail _ (.head _))) (List.rel_append (p v) (two _ d))]
  on_goal 4 => rw [L (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cons (d.trans_eq channel_size.symm) (q v))]
  on_goal 5 => rw [L (.tail _ (.tail _ (.tail _ (.head _)))) (p v)]
  on_goal 6 => rw [L (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (p v)]
  on_goal 8 => rw [L (axes := [expert, channel]) (b := R.router.bits) (List.mem_append_left _ (List.mem_append_right _ (by rw [Int.block, Option.mem_def.1 v]; exact .head _))) (.cons (o.trans_eq (expert_size.trans (f.2.2.2 R v).2.1.symm).symm) (.cons (d.trans_eq channel_size.symm) .nil))]
  all_goals simp [raw, s, e, ← z.1, List.lookup, queryAt, keyAt, a, Nat.div_add_mod]
/-- **A member lies in the format.** -/
theorem Keyed.laid (k : Keyed x S) (ok : S.ok) (full : S.full) (h : Written x N) (b : KeygenBounds N) : (∀ i k l, 2 * |lay S N i k l| < prime) ∧ (KL.Ends.Model.ofTen S).Format (lay S N) := by
  have A := (k.bounds (k.seats h)).2 b fun key v c m => by simp [lay, raw, h.1, m.not_gt]
  suffices _ from ⟨this, Allowed.format_of_allows ok full this A⟩
  obtain ⟨⟨⟨-, p⟩, -⟩, q⟩ := (Allowed.allows_iff ok).1 A; have fit := (Settings.sized (S := S)).fit
  intro i key l; by_cases z : lay S N i key l = 0; · rw [z]; decide
  obtain ⟨t, m, le⟩ := lay_holds i key l z; have := two_pow_le (m := 26) (show S.embedding - 1 ≤ 26 by have := (of_decide_eq_true ok).2.1; omega); have := Nat.mul_pos S.code.sizes.2.2.2.1 S.code.sizes.2.2.1
  suffices |lay S N i key l| ≤ 2 ^ 120 by unfold prime; omega
  rcases m with _ | ⟨_, _ | ⟨_, m⟩⟩
  · match l, le with | [v, c], .cons _ (.cons _ .nil) => have := (q v (by omega)).2.1 c (by omega); rw [abs_le]; omega
  · match l, le with | [v, c], .cons _ (.cons _ .nil) => have := (q v (by omega)).2.2 c (by omega); rw [abs_le]; omega
  obtain ⟨j, hj, m⟩ := List.mem_flatMap.1 m; obtain ⟨r, n, ⟨⟩⟩ := List.mem_map.1 m; replace hj := List.mem_range.1 hj
  have := (p j hj).ranges r n l le; have := (of_decide_eq_true (ranges_ok (S.block_ok ok hj) r n)).2.2.2; simp only [abs_le] at *; omega
/-- The layout has room for these tensors. -/
theorem shapes_lie {M : KL.Ends.Model} {laid sets} (e : M.body.once = once S ∧ M.lines = Dims.lines ∧ M.channels = Dims.width ∧ M.inputs = S.code.features * S.code.columns) (h : Bridge.withinAxes laid M.branch.once sets) : (shapes S).Lie laid := by
  obtain ⟨a, -, b, -⟩ := of_decide_eq_true h; replace a := List.all_eq_true.1 a; replace b := List.all_eq_true.1 b
  have on {i key ixs t} (h : Bridge.onAxes (Bridge.freed laid) ⟨.weight, i, key⟩ ixs) (e : ixs.map Ix.top = t) : ∃ x ∈ Bridge.freed laid, x.n = ⟨.weight, i, key⟩ ∧ List.Forall₂ (· ≤ ·) t (tops x.axes) := e ▸ (of_decide_eq_true h).resolve_left (· rfl)
  have left {x y} (h : Bridge.insideEx (Bridge.freed laid) (x - y)) : Bridge.insideEx (Bridge.freed laid) x := (Bool.and_eq_true_iff.1 h).1
  refine List.forall_mem_cons.2 ⟨on (ixs := M.entryAt) ?_ (by simp [Ix.top, volume, e]), List.forall_mem_cons.2 ⟨on (b (_, [.on [M.word], .on [M.input]], M.head) (List.mem_append_right _ (by simp [KL.Ends.Model.once]))) (by simp [Ix.top, volume, e]),
    List.forall_mem_flatMap.2 fun i hi => List.forall_mem_map.2 fun r m => on (ixs := Nemotron.each r.axes) ?_ (by simp [Ix.top, volume, Nemotron.each, tops])⟩⟩
  · replace a q m := a q (List.mem_append_right _ m); replace b q m := b q (List.mem_append_right _ m); dsimp only [KL.Ends.Model.once] at a b
    by_cases u : M.bytes; · rw [if_pos u] at a; exact left (left (a _ (.head _)))
    rw [if_neg u] at a b; by_cases v : M.narrow; exacts [by rw [if_pos v] at b; exact b _ (.head _), by rw [if_neg v] at a; exact left (left (a _ (.head _)))]
  have in' {α} (f : Spec.Rules → List α) (all : ∀ l, f (.all l) = l.flatMap f) (q) (u : q ∈ f (r.rules (i + 1))) : q ∈ f M.body.once := by
    rw [e.1, once, all]; refine List.mem_flatMap.2 ⟨_, .tail _ (.tail _ (List.mem_map_of_mem hi)), ?_⟩
    rw [all]; refine List.mem_flatMap.2 ⟨_, .head _, ?_⟩; rw [all]; exact List.mem_flatMap.2 ⟨_, List.mem_append_left _ (List.mem_map_of_mem m), u⟩
  replace a q u := a q (List.mem_append_left _ (in' (·.zero) (fun _ => rfl) q u)); replace b q u := b q (List.mem_append_left _ (in' (·.within) (fun _ => rfl) q u))
  unfold Range.rules at a b; dsimp only at a b; split at a <;> rename_i u
  exacts [by rw [if_pos u] at b; exact b _ (.head _), left (left (a _ (.head _)))]
theorem Seats.twins {w w'} (h : Seats x N w) (t : Twins w' w) : Seats x N w' := by
  have e (i k) (m : k ≠ "unused" ∧ k ≠ "tidy" := by decide) := t i k m
  refine ⟨h.ends, h.depth, fun i y m => ?_, e 0 "embedding/lines" ▸ e 0 "head/lines" ▸ h.lines⟩
  obtain ⟨W, own, r, u, s, a, b⟩ := h.layer i y m
  exact ⟨W, own, r, u, s, ⟨e _ "q" ▸ a.q, e _ "k" ▸ a.k, e _ "v" ▸ a.v, e _ "o" ▸ a.out, e _ "first_k" ▸ e _ "first_v" ▸ a.first⟩, by rwa [e _ "gate", e _ "up", e _ "down", e _ "router", e _ "routed_gate", e _ "routed_up", e _ "routed_down"]⟩
open KL.Ends in
/-- Both line-ups have one format, and a layout within the format's reach has room. -/
theorem players {U : Lineup} (u : U.core = .ten S) (served : U.served) {three s r q} : (S.ok ∧ S.full) ∧ ∀ P ∈ U.members three ⟨U.cards, s, r, false⟩ q,
    P.branch.Format = (Model.ofTen S).Format ∧ ∀ laid sets, Bridge.withinAxes laid P.branch.once sets → (shapes S).Lie laid := by
  have n : S.code.features * S.code.columns - 1 + 1 = _ := Nat.sub_add_cancel (Nat.mul_pos S.code.sizes.2.2.2.1 S.code.sizes.2.2.1)
  have c := channel_size
  have f (M : Model) (c : M.cards = 8) : (M.at ⟨8, s, r, false⟩ q).Format = M.Format := by rw [← c]; rfl
  cases U <;> cases u <;> refine ⟨Bool.and_eq_true_iff.1 served, List.forall_mem_singleton.2 ⟨?_, fun _ _ => shapes_lie ⟨rfl, Dims.lines_eq _, c, n⟩⟩⟩
  exacts [f _ rfl, (congrArg (·.1) (Lineup.every_same (c' := 8)).1).trans (f _ rfl)]
/-- **A member's tensors are in the format, and what is read from their copies runs as it does.** -/
theorem Keyed.member {m : Dsl.Model} (k : Keyed x S) (ok : S.ok ∧ S.full) (text : m.numbers = .ok x) (h : N.Instantiates m) (b : InBounds N) : ((∀ i k l, 2 * |lay S N i k l| < prime) ∧ (KL.Ends.Model.ofTen S).Format (lay S N)) ∧
    ∀ w, Twins w (lay S N) → ∀ N' L, Seats x N' w → HasNearestAngles N' → (N'.run L).Equivalent (N.run L) :=
  have b : KeygenBounds N := by rwa [InBounds, if_pos (Dsl.Model.keygen text h)] at b
  have y := written_of text h b; ⟨k.laid ok.1 ok.2 y b, fun _ t _ _ s a => k.alike s ((k.seats y).twins t) a b.2.2⟩
end KL.Eval.Transformer.Keygen
