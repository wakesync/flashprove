-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberLined.lean: with the words of the lines and within the budgets, tensors in the host's format are in the class's. -/
import KL.MemberHost
import KL.NarrowMember
import KL.MemberKit
namespace KL.Menu
open Spec
open Narrow (More)
attribute [local instance] Depth.reach
theorem mask_hosted (s) : hosted ("mask/" ++ s) := by simp [hosted, ← String.toList_inj]
def Extent.keys : Extent → List String | .all _ => [] | .masked _ m _ => [m] | .two _ p g => [p, g]
theorem Extent.Open.congr {u w : Tensors} (c : Cousins u w) : ∀ {a : Extent} {x}, a.keys.all hosted → a.Open w x → a.Open u x
  | .all _, _, _, h => h | .masked .., _, k, h => by simp [keys] at k; rwa [Open, c _ _ k] | .two .., _, k, h => by simp [keys] at k; rwa [Open, c _ _ k.1, c _ _ k.2]
variable [Depth] {D : Llama.Dial} {u w : Tensors} {lines}
theorem gates_hosted {n i s k a} (m : (n, i, s, k, a) ∈ matrices) : ∀ x ∈ a, x.keys.all hosted := by
  simp only [matrices, stock, List.mem_flatMap, List.mem_map, List.mem_append, List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨F, f, j, -, x, y, q, z, -, -, -, e⟩ := m; obtain rfl : q.2 = a := congrArg (·.2) e; clear e
  obtain (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ := f <;> revert q <;> revert x <;> exact of_decide_eq_true (by computes)
theorem Sparse.patched (e : narrowing D = some lines) (h : Sparse D w) (c : Cousins u w) (d : ∀ i k x, u i k x ≠ w i k x → i = 0 ∧ k ∈ Narrow.names lines ∧ x = [0]) : Sparse D u := fun n k l z => by
  by_cases y : u n k l = w n k l
  · exact (h n k l (y ▸ z)).imp_right (.imp (fun ⟨s, t, m, o⟩ => ⟨s, t, m, by rwa [c _ _ (mask_hosted _)]⟩) fun ⟨i, s, a, m, o, p⟩ => ⟨i, s, a, m, by rwa [c _ _ (mask_hosted _)],
      ((List.forall₂_and_left ..).2 ⟨gates_hosted m, p⟩).imp fun _ _ q => q.2.congr c q.1⟩)
  obtain ⟨rfl, m, rfl⟩ := d n k l y; obtain ⟨x, m, v⟩ := List.mem_filterMap.1 m
  exact .inl ⟨[0], List.mem_append_right _ (List.mem_filterMap.2 ⟨x, by rwa [e], by cases x <;> cases v; rfl⟩), by simp⟩
theorem counted_congr {fs} (c : Cousins u w) : counted fs u = counted fs w := by
  unfold counted; congr 1
  · funext i k; rw [c _ _ (by cases k <;> simp only [switchKey] <;> (try split) <;> decide +kernel)]
  funext i k s; cases e : maskOf fs i k s; · rfl
  have := List.find?_some e; rw [decide_eq_true_iff] at this; simp only [Option.elim, Mask.live, Mask.name, this]
  rw [c _ _ (by cases k <;> cases s <;> decide +kernel)]
/-- **The class's format.** -/
theorem lined_of (s : fulfilled D) (ok : ∀ u, (body (families D)).Format u → Countable (families D) u) (a : aloof D) (held : (Narrow.more (levers D) lines).held) (e : narrowing D = some lines) {B B' : Batch} {q} (eight : B.cards = 8) (h : ((entire D B).at B' q).Format w) (small : Tiny w) (c : Cousins u w) (small' : Tiny u) (cut : ∀ n k l, gone ⟨.weight, n, k⟩ → u n k l = 0)
    (met : let X := Narrow.more (levers D) lines; Fills (Keyed X.keys) fun W => Spec.Based X.data W → W.weights = u → X.rules.Hold W)
    (keeps : Depth.budgets ≠ [] → affordable Depth.budgets (families D) ∧ Budget.Keeps layers Depth.budgets (counted (families D) w)) : ((lined D B).at B' q).Format u := by
  have f := host_format s a c small small' h
  refine ⟨⟨f.1, More.passes (by simpa only [more, e, Option.getD_some, More.held] using held) small' ?_⟩, f.2⟩
  have b : Fills (Keyed (budgeting Depth.budgets D).keys) fun W => W.weights = u → (budgeting Depth.budgets D).rules.Hold W := by
    unfold budgeting; split
    · exact .none fun _ _ => by rw [budgetRules, if_pos ‹_›]; exact fun _ _ => ⟨nofun, nofun, nofun⟩
    exact budget_fills (ok _ ((entire_iff eight).1 f).1) (keeps ‹_›).1 (counted_congr c ▸ (keeps ‹_›).2)
  simp only [more, e, Option.getD_some]
  refine (met.append b fun x m v => ?_).imp fun W k y z => Rules.hold_append.2 ⟨cutOf_holds fun ⟨_, _, _⟩ g l => by cases (of_decide_eq_true g).1; exact (z ▸ cut) _ _ l g, Rules.hold_append.2 ⟨k.1 y z, k.2 z⟩⟩
  obtain ⟨_, -, m⟩ := List.mem_filterMap.1 m; obtain rfl := List.mem_singleton.1 (List.mem_ite_nil_left.1 v).2
  simp [Narrow.limbs, ← String.toList_inj, toString] at m
/-- **All that a family owes of a member N**, whose dense neurons lie in so many parts (super has none). More is what the lines ask beside. -/
def Seated (D : Llama.Dial) (who : Owner) {S : Eval.Scheme} (read : Tensors → Eval.Network S) (N : Eval.Network S) (parts : ℕ → ℕ) (More : Tensors → Prop := fun _ => True) : Prop :=
  ∃ O own, Owed O (familyOf D who) who own ∧ O.depth = N.layers.length ∧ ∀ w, Has w .all O.tensors → Has w who own → (Thin (familyOf D who) who w ∧ (Depth.far → (∀ o, o ≠ .all → o ≠ who → Has w o 0) → Further w)) ∧
    (∀ i < O.depth, ∀ k, (who, k) ∈ [(.ints, "mask/dense"), (.wide, "mask/wide/dense")] → Mask.live ⟨i + 1, k, Parts.part, 1⟩ w = parts i) ∧
    ((read w).layers.map (·.map S.written) = N.layers.map (·.map S.written) ∧ S.endFields (read w).ends = S.endFields N.ends) ∧ (∀ L, (N.run L).Equivalent ((read w).run L)) ∧ More w
/-- Tensors that hold N in the host. -/
structure Housed (D : Llama.Dial) (who : Owner) {S : Eval.Scheme} (read : Tensors → Eval.Network S) (N : Eval.Network S) (parts : ℕ → ℕ) (w : Tensors) : Prop where
  tiny : Tiny w
  format : (model (families D) ⟨8, 1, 32, false⟩).Format w
  sparse : Sparse D w
  lit : w 0 ("mask/" ++ who.word ++ "/" ++ "family") [0] = 1
  others : ∀ o, o ≠ .all → o ≠ who → Has w o 0
  deep : depth w = N.layers.length
  parts : ∀ i < depth w, ∀ k, (who, k) ∈ [(.ints, "mask/dense"), (.wide, "mask/wide/dense")] → Mask.live ⟨i + 1, k, Parts.part, 1⟩ w = parts i
  idle : ∀ i < 64, depth w ≤ i → ∀ k ∈ ["mask/dense*", "mask/wide/dense*"], w (i + 1) k = 0
  text : (read w).written = N.written
  admitted : (∀ b, S.modelFields b = []) → ∀ family, N.Instantiates family → (read w).Instantiates family
  alike : ∀ L, (N.run L).Equivalent ((read w).run L)
variable {who : Owner} {S : Eval.Scheme} {read : Tensors → Eval.Network S} {N : Eval.Network S} {parts More}
theorem dense_under (i) : ∀ k ∈ ["mask/dense*", "mask/wide/dense*"], let o := ownerOf k; let F := familyOf D o
    k ∉ (F.whole :: F.parts.flatMap (·.2)).map F.key ∧ (∀ x ∈ o.stock.2.2 (i + 1), ∀ t, (k, t) ∈ x.2 → "mask/" ++ x.1 = F.key F.whole) ∧ ∀ x ∈ o.stock.2.1 (i + 1), ∀ q ∈ x.2, q.1 ≠ k := by
  have e : ownerOf "mask/dense*" = .ints ∧ ownerOf "mask/wide/dense*" = .wide := by decide +kernel
  have f {k s} {l : Words} (h : ∀ x ∈ l, ∀ q ∈ x.2, q.1 = k → "mask/" ++ x.1 = s) : ∀ x ∈ l, ∀ t, (k, t) ∈ x.2 → "mask/" ++ x.1 = s := fun x m _ r => h x m _ r rfl
  simp only [List.forall_mem_cons, e]
  refine ⟨⟨?_, f ?_, ?_⟩, ⟨?_, f ?_, ?_⟩, nofun⟩ <;> exact of_decide_eq_true (by computes)
theorem Seated.housed (h : Seated D who read N parts More) (s : fulfilled D) (y : Depth.parted) (p : who.Present) (off : ∀ o : Owner, o.Present → Off (familyOf D o) o) : ∃ w, Housed D who read N parts w ∧ More w := by
  obtain ⟨O, own, owed, deep, h⟩ := h; obtain ⟨a, b, z⟩ := has_join (O := O) (own := own) p.ne
  have thin w a b := (h w a b).1.1; obtain ⟨⟨-, far⟩, parts, ⟨c, d⟩, alike, more⟩ := h _ a b
  have e : (read (join O who own)).layers.map (.list <| ·.map S.written : _ → Dsl.Value) = N.layers.map (.list <| ·.map S.written) := by simpa only [List.map_map, Function.comp_def] using congrArg (List.map Dsl.Value.list) c
  have x : (read (join O who own)).written = N.written := by rw [Eval.Network.written, e, d]; rfl
  have n := a.depth (owed.fits _ a).depth.2
  refine ⟨_, ⟨owed.tiny p, (entire_iff (B' := lone) (q := 0) (B := lone) rfl).1 (owed.hosted s y p thin off (far · z) rfl), owed.sparse s y p thin, name_of (D := D) who ▸ (owed.lit _ a b).lit 0 (Nat.zero_le _) ⟨trivial, Nat.zero_le _⟩, z, n.trans deep, n ▸ parts, fun i hi le k m => ?_, x,
    fun flat family ⟨u, σ, v, r, _⟩ => ⟨x ▸ u, σ, e ▸ v, ?_, fun _ _ b _ x k => by rw [flat] at k; cases k⟩, alike⟩, more⟩
  · have o := owner_low (i := i + 1) (by omega) k
    by_cases q : ownerOf k = who; swap; · exact z _ (by clear * - m; revert k; decide +kernel) q _ _ o
    refine funext fun l => by_contra fun v => ?_; have dark hi := (owed.lit _ a b).dark (i + 1) hi (by omega)
    have t := dense_under (D := D) i k m; rw [q] at t
    obtain ⟨u, -⟩ | ⟨-, -, u | ⟨-, -, -, u⟩⟩ | ⟨f, x, u, _, r, g, -⟩ | ⟨j, -, -, x, u, _, r, -⟩ := thin _ a b _ k l (o.trans q) v
    exacts [by omega, t.1 u, by clear * - m u; revert k; decide +kernel, g (t.2.1 x u _ r ▸ dark f), (q ▸ dense_under (D := D) j k m).2.2 x u _ r rfl]
  rwa [d, show (read _).layers.length = N.layers.length by simpa using congrArg List.length c]
/-- The words of the lines are set, and nothing else moves. -/
def Patched (D : Llama.Dial) (lines : List Narrow.Line) (w : Tensors) : Prop := ∃ u, (Cousins u w ∧ Tiny u ∧ ∀ i k x, u i k x ≠ w i k x → i = 0 ∧ k ∈ Narrow.names lines ∧ x = [0]) ∧
  let X := Narrow.more (levers D) lines; Fills (Keyed X.keys) fun W => Spec.Based X.data W → W.weights = u → X.rules.Hold W
theorem Housed.lined (h : Housed D who read N parts w) (s : fulfilled D) (ok : ∀ u, (body (families D)).Format u → Countable (families D) u) (a : aloof D) (held : (Narrow.more (levers D) lines).held) (e : narrowing D = some lines) (patched : Patched D lines w) (cut : cutFits D) (dark : Dark w)
    (keeps : Depth.budgets ≠ [] → affordable Depth.budgets (families D) ∧ Budget.Keeps layers Depth.budgets (counted (families D) w)) {B B' : Batch} {q} (eight : B.cards = 8) :
    ∃ u, (Tiny u ∧ ((lined D B).at B' q).Format u ∧ Sparse D u) ∧ Cousins u w :=
  let ⟨u, ⟨c, t, d⟩, met⟩ := patched; ⟨u, ⟨t, lined_of s ok a held e eight ((entire_iff eight).2 h.format) h.tiny c t (fun _ _ _ => (h.sparse.patched e c d).gone cut fun i s m => c _ _ (mask_hosted s) ▸ dark i s m) met keeps, h.sparse.patched e c d⟩, c⟩
end KL.Menu
