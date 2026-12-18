-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The term on W. -/
import Chain.KeysMath
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open Readable.Chain Finset Model
variable [Setting] [M : Far]
local notation "c" => Setting.parameters.cards
omit M in
theorem makes_eqArray {r n} (h : n ≠ 1) : Makes (eqArray.V r n) fun w => ∀ i < n, w [i] = eqAtV r i := by
  unfold eqArray.V; rw [if_neg h]; exact .pure fun i => Sumcheck.held_one _
omit M in
/-- eq at a point, by axes from the lowest on. -/
theorem eqAtV_axes {η} (i : InRange η) : ∀ (L : Axes) (r : List CoinV), (∀ v ∈ L, v.size = 2 ^ log2 v.size) → r.length = (L.map (log2 ·.size)).sum →
    ((L.zip ((L.map (log2 ·.size)).splitLengths r)).map fun x => eqAtV x.2 (η x.1)).prod = eqAtV r (index L.reverse η)
  | [], [], _, _ => rfl
  | v :: L, r, pow, len => by
    rw [List.forall_mem_cons] at pow; rw [List.map_cons, List.sum_cons] at len
    have := eqAtV_append (r := r.take (log2 v.size)) (r' := r.drop (log2 v.size)) (low := η v) (index L.reverse η)
    rw [List.length_take_of_le (by omega), List.take_append_drop, ← pow.1] at this
    simp [eqAtV_axes i L (r.drop (log2 v.size)) pow.2 (by simp [len]), index_append, index, this (i v (pow.1 ▸ Nat.two_pow_pos _))]
omit M in
theorem has_product {α} {θ} {A : α → Axis} {e : α → Place → F} {l as} (h : List.Forall₂ (fun x a => Shows a [A x] (e x)) l as) : ∀ {t f}, Has t θ f →
    let u := (as.map fun a : Atom.V => (a : Tensor.V)).foldl (· * ·) t
    Has u θ (fun η => f η * (l.map (e · η)).prod) ∧ ∀ v, v ∈ u.axes ↔ v ∈ l.map A ++ t.axes := by
  induction h with
  | nil => exact fun h => ⟨h.congr (by simp), by simp⟩
  | cons q _ ih => exact fun h => (ih (h.mul (q.2 θ))).imp (·.congr (by simp [mul_assoc])) fun k v => (k v).trans (by simp [mem_mul, q.1, or_comm, or_assoc])
theorem sum_keysAt (p : Proper (tokens ++ Bfloat.heads)) (u : ℕ → ℕ → F) (a : Place → F) (x : F) :
    sumOn (tokens ++ Bfloat.heads) (fun η => u (index tokens η) (index Bfloat.heads η) * (x + a η)) 0 =
      ∑ key ∈ range (volume tokens), ∑ head ∈ range (volume Bfloat.heads), u key head * (x + keysAt a key head) := by
  simp only [mul_add, sumOn_add, sum_add_distrib, keysAt, ← sumOn_smul, ← sumOn_sum]
  refine congrArg₂ _ (sumOn_two p.1 fun _ _ => rfl) (sumOn_congr .zero fun η r _ => ?_)
  have pos := List.forall_mem_append.1 p.2.2
  simp [ite_and, index_lt r (Defer.volume_pos pos.1), index_lt r (Defer.volume_pos pos.2)]
theorem adds_claimOnKeys [Walk] {I lucky} {z : Dy.Tensor.V × Fold.V} {layer} {s : Reduced.V} {gain} (Φ : Floor I lucky) (f : Framed) (cards : c = M.cards)
    (good : z.1.Good) (axes : z.1.axes ⊆ tokens ++ Bfloat.heads) (len : s.points[3]!.length = 17) :
    Adds I (Chain.claimOnKeys.V z.1.toM z.2 layer s gain) (gain * onKeys z layer s ·) := by
  intro d w r st
  have p : Proper (tokens ++ Bfloat.heads) := have := framed_proper f; this.of_sub (List.nodup_append.1 this.1).1 (List.subset_append_left ..)
  have bare := List.forall_mem_append.1 p.2.1
  have sizes : tokens.reverse.map (·.size) = [32, 256, 2, 8] := by rw [← f.cards, ← f.slots, ← f.spans]; rfl
  have logs : tokens.reverse.map (log2 ·.size) = [5, 8, 1, 3] := (List.map_map ..).symm.trans (congrArg _ sizes)
  have pow v (m : v ∈ tokens.reverse) : v.size = 2 ^ log2 v.size ∧ v.size ≠ 1 :=
    (by decide : ∀ n ∈ [32, 256, 2, 8], n = 2 ^ log2 n ∧ n ≠ 1) _ (sizes ▸ List.mem_map_of_mem m)
  unfold Chain.claimOnKeys.V
  refine .bind (.liftPure (.bind (.liftPure ?_))); generalize hu : ArrV.residue _ = onHead
  refine (Goes.mapM_each (fun d' w => d' = d ∧ StandsOn I d w _) (fun x a => Shows a [x.1] fun η => eqAtV x.2 (η x.1)) ⟨rfl, st⟩ ?_).then ?_
  · rintro x m _ w ⟨rfl, st⟩; replace m := (List.of_mem_zip m).1
    exact .bind (Φ.make (makes_eqArray (pow _ m).2) st fun u _ e st => Φ.make (makes_knownOn (by simpa [Bare] using bare.1 _ (List.mem_reverse.1 m))) st
      fun _ _ k st => ⟨k.of fun q η i => e _ (i _ (q.2.2 _ (.head _))), rfl, st⟩)
  rintro as _ w ⟨all, rfl, st⟩
  refine .bind (Φ.make (makes_vectorOn bare.2) st fun v _ hv st => .bind (Φ.make (makes_knownOn (A := []) (by simp [Bare])) st fun k _ hk st => ?_))
  have one θ := has_product all (hv.2 θ)
  rw [List.map_fst_zip (by simp), hv.1] at one; rw [hv.1]
  have mem x := ((one 0).2 x).trans (show _ ↔ x ∈ tokens ++ Bfloat.heads by simp)
  have two θ := ((one θ).1.mul ((hk.2 θ).add ⟨good.toM, fun _ _ => rfl⟩)).summed (one θ).1.1.axes.1 (one θ).1.1.axes.2.1
  refine adds_addTerms Φ (two 0).1.terms _ _ _ (st.congr fun θ => congrArg _ (.symm (((two θ).sumVal (by simp [Bare]) (fun x m _ => ?_) .zero).trans ?_)))
  · rw [mem_summed (one θ).1.1.axes.2.1, mem_mul, mem_add, mem, hk.1] at m
    exact (m.2 (m.1.elim id (·.elim nofun (axes ·)))).elim
  have heads : volume Bfloat.heads = seats * c := by rw [(framed_volumes f).2.2.1, cards, seats, Nat.div_mul_cancel (f.cards ▸ f.heads.1)]
  refine (sumOn_same (one θ).1.1.axes.1 p.1 mem).trans ((sumOn_congr .zero fun η i _ => ?_).trans
    ((sum_keysAt p (fun key head => onHead [head] * eqAtV s.points[3]! key) (z.1.toM.val θ) (LeafV.of z.2.c0 [0])).trans ?_))
  · rw [eqAtV_axes i _ _ (pow · · |>.1) (by rw [logs, len]; rfl), List.reverse_reverse]
  rw [heads] at hu; simp only [onKeys, mul_sum]; rw [sum_comm, heads, KL.sum_range_mul, sum_comm]
  refine sum_congr rfl fun card a => sum_congr rfl fun seat b => sum_congr rfl fun key _ => ?_
  rw [mem_range] at a b; have lt : c * seat + card < seats * c := by nlinarith
  rw [← hu, residue_at (.cons lt .nil)]
  simp only [onFirst, onNone, mul_assoc, sum_split lt, Nat.mul_add_div (Nat.zero_lt_of_lt a), Nat.mul_add_mod, Nat.div_eq_of_lt a,
    Nat.mod_eq_of_lt a, keyed, add_zero]
  ring
end Readable.Direct.Mod
