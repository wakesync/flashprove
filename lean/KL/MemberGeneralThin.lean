-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberGeneralThin.lean: the tensors of a network of int_general are 0 where nothing is live. -/
import KL.MemberGeneralTensors
set_option maxRecDepth 20000
namespace KL.Eval.General
open Finset Allow.WideEq Allow.WideShared Allow.ClassFormat
open Spec (Tensors Reach unplaced placed_ok)
open Menu (Depth layers Has Extent wideWords wideUses broad)
def gated : List (String × List String) := let s l := (Menu.singles l).map (·.1); let f k := s [(k ++ "_eps", 90), (k ++ "_target", 60), (k ++ "_root", 46)]
  [("experts", s [("flat", 1), ("loudest", 40), ("routed_down_line", 28)] ++ ["router", "routed_gate", "routed_up", "routed_down", "words/largest"] ++ ["half_silu", "gates", "grain", "farthest", "curve", "peaks"].map ("words/routed_" ++ ·)),
   ("o", "second_o" :: f "o" ++ s [("aside", 22), ("second_o_line", 16)]), ("down", "second_down" :: f "down")] ++ ["q", "k"].map fun k => (k, f k ++ ["_weights", "_together", "_least", "_squared"].map ("words/" ++ k ++ ·))
def kindOf (i : ℕ) (k : String) : String := if i = 0 then "family" else (gated.find? (k ∈ ·.2)).elim "block" (·.1)
def grids : List String := ["q", "k", "v", "first_k", "first_v", "o", "second_o", "gate", "up", "down", "second_down", "routed_gate", "routed_up", "routed_down", "router"]
theorem silent {d m A M p a} (Q : Quiet A M a) : ∀ x ∈ gated, (x.1, false) ∈ switches A M → ∀ q ∈ entries d m A M p a, q.key ∈ x.2 → Conditions.Everywhere q.size (q.f · = 0) := by
  have h {N : HeadScale} (u : false = N.on) : ¬N.on ∧ N.nums.2 = 0 ∧ N.arrays = 0 := by cases N; exacts [⟨nofun, rfl, rfl⟩, nomatch u]
  have o {N : OutScale} (u : false = N.on) : ¬N.on ∧ N.nums.2 = 0 ∧ N.more = 0 := by cases N; exacts [⟨nofun, rfl, rfl⟩, nomatch u]
  spread [Quiet] at Q; obtain ⟨a1, a2, a3, a4, a5⟩ := Q
  spread [gated, Menu.singles, entries, ones, one, Broad.singles, one_ne_zero, Nat.reduceLeDiff, attending, feeding, headed, tiling]
  simp only [switches, List.mem_cons, Prod.mk.injEq, String.reduceEq, List.not_mem_nil, or_false, false_or, or_true, false_and, true_and, and_true, false_imp_iff, true_imp_iff, numbers, RMSNorm.words, further]; looked
  refine ⟨fun u => ?_, fun u => by simp [o u, a2 (o u).1], fun u => by simp [o u, a3 (o u).1], fun u => by simp +contextual [h u, a4 (h u).1], fun u => by simp +contextual [h u, a5 (h u).1]⟩
  have c : M.top_k = 0 := by simpa using u
  simp [c, a1 c]
theorem first_moved {u s r} {l : List ℕ} (h : List.Forall₂ (· < ·) (l.modify 0 u) (s :: r)) : ∃ x t, l = x :: t ∧ u x < s ∧ List.Forall₂ (· < ·) t r := by cases l <;> cases h; exact ⟨_, _, rfl, ‹_›, ‹_›⟩
theorem opens {w : Tensors} {e s l} (h : List.Forall₂ (fun e s => ∀ x < s, Extent.Open w e x) e s) (k : List.Forall₂ (· < ·) l s) : List.Forall₂ (Extent.Open w) e l := by
  induction h generalizing l <;> cases k; exacts [.nil, .cons (by solve_by_elim) (by solve_by_elim)]
attribute [local instance] Depth.reach
variable [Depth] {N : Network scheme} {C : Choice} {a : ℕ → Ints.Layer} {w : Tensors}
theorem listed (f : Depth.fixed) (i) : ∀ x ∈ forms i, i ≠ 0 ∧ x.1 ∈ grids ∨ ∃ y ∈ wideWords i, y.1 = "wide/" ++ kindOf i x.1 ∧ ∃ z ∈ y.2, z.1 = "wide/" ++ x.1 ∧ List.Forall₂ (· ≤ ·) x.2.1 z.2 := by
  unfold wideWords Menu.turnSizes forms kindOf; rw [if_pos f]; generalize Depth.reach = ρ
  cases i <;> simp only [Nat.add_one_ne_zero, if_true, if_false, ne_eq, not_true, not_false_eq_true] <;> obtain ⟨_ | _⟩ := ρ <;> decide +kernel
omit [Depth] in
theorem tops : Broad.rooms.p = 63 ∧ Broad.rooms.r = 63 ∧ Broad.rooms.e = 255 ∧ Broad.rooms.k = 7 := ⟨rfl, rfl, rfl, rfl⟩
/-- The sizes of a layer, against the first one's and the rooms. -/
def Sits (N : Network scheme) (C : Choice) : Prop := ∃ y, pair N 0 = some y ∧ (y.1.heads ∈ Icc 1 128 ∧ 4 ∣ y.1.heads) ∧ (y.2.experts ∈ Icc 1 256 ∧ 8 ∣ y.2.experts) ∧ y.2.expert_tiles ∈ Icc 1 64 ∧ Ends.d_model N.ends ≤ 8192 ∧
  ∀ i, ∀ x ∈ pair N i, i < layers ∧ (x.1.heads = y.1.heads ∧ x.2.experts = y.2.experts ∧ x.2.expert_tiles = y.2.expert_tiles) ∧ (C.parts i).1 ∈ Icc 1 4 ∧ (C.parts i).2 ∈ Icc 1 64 ∧ x.2.dense_tiles = (C.parts i).1 * (C.parts i).2 ∧ x.2.top_k ≤ 8
macro "tally" "[" l:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [count, marks, twice, switches, Option.elim, List.lookup, String.reduceBEq, String.reduceAppend, Option.getD_some, Option.getD_none, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Nat.div_one, $l,*] $[$loc]?)
variable (H : Sits N C)
include H
theorem Sits.roomy (i) : Roomy (tableAt N C a i) ∧ count N C i "mask/wide/dense*" ≤ 4 ∧ count N C i "mask/wide/dense_groups*" ≤ 64 := by
  obtain ⟨y, e, h1, h2, h3, d, h⟩ := H; simp only [mem_Icc] at *
  obtain _ | i := i; · exact ⟨List.forall_mem_append.2 ⟨ones_roomy, by simp [word, helper]⟩, by tally [e]; omega⟩
  rw [tableAt]; cases u : pair N i with | none => simp [Roomy, count, marks, u] | some x =>
  obtain ⟨-, p, q, r, s, -⟩ := h i x u; have := Nat.mul_le_mul q.2 r.2
  exact ⟨General.roomy (by omega), by tally [u]; omega⟩
theorem thin (f : Depth.fixed) (Q : ∀ i, ∀ x ∈ pair N i, Quiet x.1 x.2 (a (i + 1))) (h : Has w .wide (lay N C a)) (wide : Gives w Menu.wide (Ends.d_model N.ends)) : Menu.Thin broad .wide w := fun n k l o z => by
  have R := H.roomy (a := a) n; obtain ⟨y, e, h1, h2, h3, d, s⟩ := H; simp only [mem_Icc] at h1 h2 h3 s
  rw [h n k o] at z
  have some {α} {i} {g : _ → List α} {b} (m : b ∈ (pair N i).elim [] g) : ∃ x, pair N i = some x ∧ b ∈ g x := by revert m; cases pair N i; exacts [nofun, fun m => ⟨_, rfl, m⟩]
  obtain ⟨q, m, rfl, v⟩ | ⟨c, m, -, j, u, rfl⟩ := lay_cases z; swap
  · obtain _ | i := n
    · simp only [marks, e, Option.elim, twice, List.mem_cons, List.cons_append, List.nil_append, Prod.mk.injEq, List.not_mem_nil, or_false] at m
      have t : broad.masks 0 = [Broad.headMask, Broad.groupMask, Broad.expertMask] := by computes
      obtain ⟨rfl, rfl⟩ | m := m; · exact .inr (.inl ⟨Nat.zero_le _, by simpa using u, .inl (.head _)⟩)
      refine .inl ⟨rfl, ?_⟩; rw [t]
      rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Broad.headMask, Broad.groupMask, Broad.expertMask, Menu.Mask.coarse, tops] <;> omega
    obtain ⟨x, p, m⟩ := some m; obtain ⟨hi, -, s1, s2, -, s3⟩ := s i x p
    simp only [List.append_assoc] at m; obtain m | m := List.mem_append.1 m
    · obtain ⟨b, r, ⟨⟩⟩ := List.mem_map.1 m
      exact .inr (.inl ⟨hi, by have := b.2.toNat_le; simp; omega, .inl (List.mem_map.2 ⟨b.1, show _ ∈ (switches x.1 x.2).map (·.1) from List.mem_map_of_mem r, rfl⟩)⟩)
    have b := has_mask h hi "mask/wide/block"; have t := has_mask h hi "mask/wide/experts"; tally [p] at b t
    have W (g : _ × _) (m : g ∈ wideWords (i + 1)) t (v : (k, [t]) ∈ g.2) u (x : j < t) : ∃ x ∈ wideWords (i + 1), ∃ t, (k, t) ∈ x.2 ∧ w (i + 1) ("mask/" ++ x.1) [0] ≠ 0 ∧ List.Forall₂ (· < ·) [j] t := ⟨g, m, _, v, u, .cons x .nil⟩
    refine .inr (.inr (.inl ⟨hi, ?_⟩))
    simp only [twice, List.mem_cons, List.cons_append, List.nil_append, Prod.mk.injEq, List.not_mem_nil, or_false, Nat.div_one] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    iterate 2 exact W _ (.head _) 4 (List.mem_append_right _ (by decide +kernel)) (by simp [b, leading]) (by omega)
    iterate 2 exact W _ (.head _) 64 (List.mem_append_right _ (by decide +kernel)) (by simp [b, leading]) (by omega)
    iterate 2 exact W _ (.tail _ (.head _)) 8 (List.mem_append_right _ (by decide +kernel)) (by simp [t, leading, show x.2.top_k ≠ 0 by omega]) (by omega)
  rw [v] at z; have ins : List.Forall₂ (· < ·) (back N C n q.key l) q.size := by_contra fun c => z (if_neg c)
  have un x (u : unplaced (count N C n "mask/wide/dense*") (count N C n "mask/wide/dense_groups*") x < 256) : x < 256 := by unfold unplaced at u; split at u <;> omega
  have on : n ≤ layers ∧ w n ("mask/" ++ ("wide/" ++ kindOf n q.key)) [0] ≠ 0 := by
    obtain _ | i := n; · have := has_mask h (Nat.zero_le _) "mask/wide/family"; tally [e] at this; exact ⟨Nat.zero_le _, by simp [kindOf, this, leading]⟩
    obtain ⟨x, p, m⟩ := some m; have hi := (s i x p).1
    have t : ∀ b ∈ switches x.1 x.2, w (i + 1) ("mask/" ++ ("wide/" ++ b.1)) [0] = b.2.toNat := by
      spread [switches]; simp (disch := decide +kernel) only [fun k u => has_mask h hi k u]; tally [p]; simp only [show ∀ b : Bool, leading b.toNat [0] = b.toNat by decide, and_self]
    refine ⟨hi, ?_⟩; rw [kindOf, if_neg i.succ_ne_zero]
    cases g : List.find? .. with | none => exact (t _ (.head _)).trans_ne one_ne_zero | some g' =>
    have u := List.mem_of_find?_eq_some g; obtain ⟨⟨_, _ | _⟩, r, ⟨⟩⟩ := List.mem_map.1 (show g'.1 ∈ (switches x.1 x.2).map (·.1) from (by decide +kernel : ∀ g ∈ gated, g.1 ∈ ["block", "plain", "experts", "q", "k", "o", "down"]) _ u)
    exacts [absurd ((if_pos ins).trans (silent (Q i x p) _ u r q m (by simpa using List.find?_some g) _ ins)) z, (t _ r).trans_ne one_ne_zero]
  obtain ⟨n0, g⟩ | ⟨g, g1, g2, ⟨_, t⟩, g3, rfl, g4⟩ := listed f n _ (form_mem m); swap
  · refine .inr (.inr (.inl ⟨on.1, g, g1, t, g3, g2 ▸ on.2, below_trans ?_ g4⟩))
    have := ((forms_ok n).2 _ (form_mem m)).2.2.2; unfold back at ins; dsimp only [Entry.form] at this ⊢
    cases c : Allow.WideEq.moved.lookup q.key <;> rw [c] at ins; exacts [below_trans ins (R.1 q m), modified un ins (R.1 q m) (this _ c).2]
  obtain _ | i := n; · exact absurd rfl n0
  obtain ⟨x, p, m⟩ := some m; obtain ⟨hi, ⟨e1, e2, e3⟩, s1, s2, s3, -⟩ := s i x p
  have k1 := has_mask h (Nat.zero_le _) "mask/wide_head0*"; have k2 := has_mask h (Nat.zero_le _) "mask/wide_group*"; have k3 := has_mask h (Nat.zero_le _) "mask/wide_expert*"; have k4 := has_mask h hi "mask/wide/dense*"; have k5 := has_mask h hi "mask/wide/dense_groups*"
  unfold back at ins; tally [e, p] at k1 k2 k3 k4 k5 un
  have c1 : ∀ c < Ends.d_model N.ends, (Extent.masked 0 "mask/d0*" 8192).Open w c := fun c u => ⟨by omega, ((wide.2.2 c (show _ < 8192 by omega)).1.trans (if_pos u)).trans_ne one_ne_zero⟩
  have c2 : ∀ c < x.1.heads / 2, (Extent.masked 0 "mask/wide_head0*" 64).Open w c := fun c u => ⟨by omega, by simpa [k1, leading, ← e1]⟩
  have c3 : ∀ c < x.2.expert_tiles, (Extent.masked 0 "mask/wide_group*" 64).Open w c := fun c u => ⟨by omega, by simpa [k2, leading, ← e3]⟩
  have c4 : ∀ c < if x.2.top_k = 0 then 0 else x.2.experts, (Extent.masked 0 "mask/wide_expert*" 256).Open w c := fun c u => by split at u; exacts [by omega, ⟨by omega, by simpa [k3, leading, ← e2]⟩]
  have c5 c (u : unplaced (count N C (i + 1) "mask/wide/dense*") (count N C (i + 1) "mask/wide/dense_groups*") c < x.2.dense_tiles) : (Extent.two (i + 1) "mask/wide/dense*" "mask/wide/dense_groups*").Open w c := by
    tally [p] at u; have le := Nat.mul_le_mul s1.2 s2.2; have lt := un c (by omega); have ok := placed_ok (C.parts i).1 (by omega) (C.parts i).2 (by omega)
    have := (ok _ (ok c lt).1.2).2.2.1 (s3 ▸ u); rw [(ok c lt).2.1.2] at this; exact ⟨lt, by simp [k4, k5, leading, this]⟩
  have c0 n : ∀ c < n, (Extent.all n).Open w c := fun _ => id
  suffices ∃ b ∈ wideUses (i + 1), b.1 = "wide/" ++ kindOf (i + 1) q.key ∧ ∃ t, ("wide/" ++ q.key, t) ∈ b.2 ∧ List.Forall₂ (Extent.Open w) t l from
    let ⟨b, b1, b2, t, b3, b4⟩ := this; .inr (.inr (.inr ⟨i, hi, (zero_add _).symm, b, b1, t, b3, b2 ▸ on.2, b4⟩))
  have ks : grids.map (kindOf (i + 1)) = ["block", "block", "block", "block", "block", "block", "o", "block", "block", "block", "down", "experts", "experts", "experts", "experts"] := by
    unfold kindOf; simp only [Nat.add_one_ne_zero, if_false]; decide +kernel
  simp only [grids, List.map_cons, List.map_nil, List.cons.injEq] at ks
  replace m := (List.mem_append.1 m).resolve_left fun u => by
    obtain ⟨r, u, v⟩ := List.mem_flatMap.1 u; have : q.key ∈ (Menu.singles [r]).map (·.1) := by unfold one at v; unfold Menu.singles; split at v <;> simp_all <;> grind
    exact (by decide +kernel : ∀ r ∈ Broad.singles 1, ∀ k ∈ (Menu.singles [r]).map (·.1), k ∉ grids) r u _ this g
  clear * - m g ins c0 c1 c2 c3 c4 c5 ks; revert ins; revert g; revert m; revert q; dsimp only [Entry.form]
  spread [attending, feeding, headed, tiling]
  simp only [grids, wideUses, ks, Allow.WideEq.moved, Menu.grouped, List.lookup, String.reduceBEq, String.reduceAppend, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Option.elim, List.mem_cons, String.reduceEq, List.not_mem_nil,
    or_false, false_or, or_true, false_and, true_and, and_true, false_imp_iff, true_imp_iff, exists_eq_or_imp, exists_eq_left, Prod.mk.injEq]
  split_ands <;> intro u
  iterate 7 exact opens (by repeat' (first | exact .nil | refine .cons (by first | assumption | exact c0 _) ?_)) u
  iterate 2 obtain ⟨_, _, rfl, v, u⟩ := first_moved u; exact .cons (c5 _ v) (opens (.cons (c0 _) (.cons (c0 _) (.cons c1 .nil))) u)
  iterate 2 (cases l <;> cases u; rename_i r u; obtain ⟨_, _, rfl, v, u⟩ := first_moved u; exact .cons (c1 _ r) (.cons (c5 _ v) (opens (.cons (c0 _) .nil) u)))
  all_goals exact opens (by repeat' (first | exact .nil | refine .cons (by first | assumption | exact c0 _) ?_)) u
end KL.Eval.General
