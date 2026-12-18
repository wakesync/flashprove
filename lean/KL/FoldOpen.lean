-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldOpen.lean: a root's value lies in K, and the opening of folded trees. -/
import KL.FoldLaw
import KL.ThirdKit
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function Chain Bin HashCore
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {facts : List Fact} {log : Bool}
theorem word_cast (a : Bf) : ((a.toNat : ℕ) : ZMod p).val = a.toNat := by
  have := Big.low (p := p); have : a.toNat < 2 ^ 64 := a.v_lt
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
theorem inK_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {W O c r} : Sound G σ ρ now ((Third.inK W O c r).apply facts log) :=
  sound_when fun ⟨hW, ex, top⟩ _ => gives_sure (holds_equal.2 fun e he u _ => by
    have val : σ W = _ := hf _ hW
    rw [val_leaf, view_ext, sumT_cons, sumT_nil, add_zero, val_one, Int.cast_one, one_mul, Head.val_leaf, view_word, val, Ghost.val]
    simp only [List.map_cons, List.map_nil, val_var, val_num]
    by_cases inside : In [e c, e r] [O.code.len - 1, 2 ^ O.bits - 1]
    · rw [show (Ghost.value O).shape = [O.code.len - 1, 2 ^ O.bits - 1] ++ [extTop] from rfl, ext_store inside, store, clip_inside (l := [_, _, 0]) (by exact List.rel_append inside (.cons (Nat.zero_le _) .nil)), word_cast]
      simp only [List.dropLast, List.getLastD, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
      split
      · rename_i h
        obtain _ | ⟨a, _ | ⟨b, -⟩⟩ := inside
        have := (CodesKit.exact_iff.1 ex).1
        refine (Fold.near_words top ex h.choose_spec.2 (fun _ _ => rfl) _ (by omega) _ (by have := Nat.two_pow_pos O.bits; rw [List.length_nil, Nat.sub_zero]; omega)).trans ?_
        simp [word, Bf.ofNat, Bf.toNat, Ef.co_first]
      · rfl
    · have out (a k) : store (p := p) (Ghost.value O).shape a [e c, e r, k] = 0 :=
        if_neg fun g => by obtain _ | ⟨a, _ | ⟨b, -⟩⟩ := g; exact inside (.cons a (.cons b .nil))
      simp only [Bin.ext, List.cons_append, List.nil_append, out, ZMod.val_zero]
      simp [show word 0 = 0 from rfl])
theorem fold_spot {a : ℕ} (h : a < 2 ^ 31) (j : ℕ) : x ^ j * basis 1 (point (2 ^ 31 + a)) = .ofB (Fold.pt a j) := by
  have one (v : E) : basis 1 v = v := by
    rw [basis, prod_range_succ', prod_eq_one fun l _ => if_neg (by simp [Nat.testBit_succ]), one_mul]; rfl
  rw [one, point, sum_range_succ, if_pos (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]; rfl), Fold.pt, Fold.cp, Ef.ofB_mul, add_comm]
  congr 1
  · exact (map_pow Ef.ofBHom _ _).symm
  · rw [Ef.ofB_add]
    refine congrArg _ ((sum_congr rfl fun l hl => ?_).trans (map_sum Ef.ofBHom _ _).symm)
    rw [Nat.testBit_two_pow_add_gt (mem_range.1 hl)]; exact (apply_ite Ef.ofBHom _ _ _).symm
/-- The points of the opened leaves. -/
theorem fold_spots {M : ℕ} {q j a : Var} {e : Env} {r} (nd : [q, j, a].Nodup) (top : a.top < 2 ^ 31) {s} (lt : s ≤ a.top) (hot : ∀ i, σ M [e q, i] = if i = s then 1 else 0) :
    sumT (view σ) e [⟨1, [a], [leaf (8 * M) [q, a], (.power 5, [var j]), (.leaf 7, [num 1, shift (2 ^ 31) a])]⟩] r = .ofB (Fold.pt s (e j)) := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at nd
  rw [← fold_spot (lt.trans_lt top)]
  simp [val_bound, view_int, nd.1.2.1, nd.2.1.1, hot, apply_ite ZMod.valMinAbs, least_one, Nat.lt_succ_of_le lt, view_x, show ∀ a b, view σ 7 [a, b] = basis a (point b) from fun _ _ => rfl]
theorem each_val {F : Type} [CommRing F] {τ : Leaves F} {r e} (u : Unfold) (l : List ℕ) (f : ℕ → Factor) {y} (h : l[e u.k]? = some y) :
    sumT τ e (u.each l f) r = (f y).1.val τ r ((f y).2.map (Aff.val e)) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [sumT, Unfold.each, List.mapIdx_eq_ofFn, List.map_ofFn, List.sum_ofFn, sum_eq_single_of_mem ⟨_, lt⟩ (mem_univ _) fun n _ ne => ?_] <;> simp [Head.val]
  exact fun c => absurd (Fin.ext c.symm) ne
theorem at_val {u : Unfold} {v args e r} (nd : [u.k, u.c, u.h].Nodup) (c : u.c ∉ args) (h : u.h ∉ args) (len : 2 * (u.c.top + 1) = u.s.code.len) (two : u.h.top = 1) :
    (u.at v args).val (view σ) r e = -Fold.evK u.s.code.len (u.s.row σ (e u.k)) (view σ v (args.map e)) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  obtain ⟨⟨kc, kh, -⟩, ⟨ch, -⟩, -⟩ := nd
  rw [Fold.evK, ← len, mul_comm 2, sum_range_mul, Unfold.at, Term.val]
  simp only [sumOver, two, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_inj]
  refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
  have := mem_range.1 hi; have := mem_range.1 hk
  rw [Shelf.row, if_pos (by omega), show (2 * i + k) / 2 = i by omega, show (2 * i + k) % 2 = k by omega]
  simp [view_word, kc, kh, ch, map_update c, map_update h, radix, Aff.val, volume, tops, two, num, word, List.map_map, comp_def, var]
theorem past_val {u : Unfold} {e r} (nd : [u.k, u.h, u.i].Nodup) (out : u.b ∉ [u.k, u.h, u.i]) (len : 2 * (u.c.top + 1) = u.s.code.len) (even : u.s.code.skip % 2 = 0) (le : u.s.code.skip / 2 ≤ u.c.top) (two : u.h.top = 1) :
    u.past.val (view σ) r e = -Fold.evK u.s.code.len (Fold.past u.s.code.skip (u.s.row σ (e u.k))) (view σ u.zs [e u.k, e u.i]) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd out
  obtain ⟨⟨kh, -⟩, ⟨ih, -⟩, -⟩ := nd
  obtain ⟨bk, bh, bi, -⟩ := out
  have top : u.b.top = u.c.top - u.s.code.skip / 2 := rfl
  rw [show u.s.code.len = u.s.code.skip + (u.b.top + 1) * 2 by omega, Fold.evK_past, sum_range_mul, Unfold.past, Term.val]
  simp only [sumOver, two, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_inj]
  refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
  have := mem_range.1 hi; have := mem_range.1 hk
  rw [Shelf.row, if_pos (by omega), show (u.s.code.skip + (2 * i + k)) / 2 = u.s.code.skip / 2 + i by omega, show (u.s.code.skip + (2 * i + k)) % 2 = k by omega]
  simp [view_word, kh, bh, Ne.symm bk, Ne.symm bi, Ne.symm ih, Unfold.from, radix, Aff.val, volume, tops, two, num, word, var, shift]
theorem unfold_props {all : List Unfold} {given n} (h : (all.foldr (fun u => (u.needs given n).add) ({} : Props)).Holds G σ ρ now) : ∀ u ∈ all, (u.needs given n).Holds G σ ρ now := by
  induction all with
  | nil => nofun
  | cons u all ih =>
    simp only [List.foldr_cons, Props.Holds, Props.add, List.forall_mem_append] at h
    exact List.forall_mem_cons.2 ⟨⟨h.1.1, h.2.1⟩, ih ⟨h.1.2, h.2.2⟩⟩
/-- Each tree's value is its row of g, from the skip on. -/
theorem unfolded_core (hf : ∀ f ∈ facts, f.Says G σ ρ) {all : List Unfold} {given n} (cells : .luck (.foldCells (all.map (·.s))) ∈ facts)
    (each : ∀ u ∈ all, .oneHot u.s.M u.s.t u.s.code.n ∈ facts ∧ u.s.code.n ≤ 2 ^ 31 ∧
        [u.k.top + 1, u.values.length, u.cols.length, 2 * (u.c.top + 1), u.h.top, u.q.top + 1, u.j.top, u.a.top + 1, u.i.top] =
          [u.s.trees.length, u.s.trees.length, u.s.trees.length, u.s.code.len, 1, u.s.t, 15, u.s.code.n, foldTop] ∧ [u.k, u.c, u.h, u.q, u.j, u.a, u.i].Nodup ∧
        (u.s.code.skip % 2 = 0 ∧ u.s.code.skip / 2 ≤ u.c.top ∧ u.b ∉ [u.k, u.h, u.i]) ∧
        ∀ x ∈ u.values.zip u.s.trees, .is x.1 (.folded ⟨x.2.1, x.2.2.1, x.2.2.2, u.s.code⟩) ∈ facts ∧ .luck (.foldOutside ⟨x.2.1, x.2.2.1, x.2.2.2, u.s.code⟩) ∈ facts)
    (needs : ∀ u ∈ all, (u.needs given n).Holds G σ ρ now) (hg : given.Hold σ) :
    ∀ u ∈ all, ∀ k, ∀ W ∈ u.values[k]?, ∀ c ≤ u.c.top, u.s.code.skip / 2 ≤ c → ∀ h ≤ 1, σ W [c, h] = ((Bf.ofNat (σ u.s.g [k, c, h]).val).toNat : ℕ) := by
  have listed := hf _ cells (List.forall_mem_map.2 fun u m k t ht q hq a ha one j hj => by
    obtain ⟨hot, top, sizes, nd, -⟩ := each u m
    simp only [List.cons.injEq, and_true] at sizes
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := sizes
    obtain ⟨picks, debts⟩ := needs u m
    simp only [Unfold.needs, List.forall_mem_cons] at picks debts
    obtain ⟨a', -, hot⟩ := hf _ hot q hq
    obtain rfl : a = a' := by_contra fun ne => by simp [hot, ne] at one
    have lt := (List.getElem?_eq_some_iff.1 ht).1
    obtain ⟨e, he, ee, -⟩ := In.exists_env (vs := [u.k, u.q, u.j]) (nd.sublist (by simp)) (l := [k, q, j]) (.cons (by omega) (.cons (by omega) (.cons (by omega) .nil))) ok_zero
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ee
    obtain ⟨rfl, rfl, rfl⟩ := ee
    have col : u.cols[e u.k]? = some u.cols[e u.k] := List.getElem?_eq_getElem _
    have pick := (holds_picked (by simp only [List.nodup_cons, List.mem_cons, not_or] at nd; simpa using Ne.symm nd.2.2.2.2.1.1)).1
      (picks _ (List.mem_of_getElem? (List.getElem?_zipWith_eq_some.2 ⟨_, _, col, ht, rfl⟩))) e he ρ (.refl _ _)
    have spot := holds_equal.1 (debts.1 nofun) e he _ (.refl _ _)
    have test := debts.2.2.1 hg e he _ (.refl _ _)
    rw [fold_spots (nd.of_cons.of_cons.of_cons.sublist (List.sublist_append_left [_, _, _] [_])) (by omega) (by omega : a ≤ _) hot, val_leaf] at spot
    rw [cube_nil, sumT_cons, each_val u _ _ col, at_val (nd.sublist (by simp)) (by simp at nd ⊢; tauto) (by simp at nd ⊢; tauto) s4 s5, spot, val_leaf, view_word, Fold.evK_ofB, neg_add_eq_zero, List.map_cons, pick] at test
    have qa : u.q ≠ u.a := by simp only [List.nodup_cons, List.mem_cons, not_or] at nd; exact nd.2.2.2.1.2.1
    refine Ef.ofB_injective (Eq.trans ?_ test.symm)
    simp [qa, hot, show a < u.a.top + 1 by omega, leafWords, word])
  intro u m k W hW c hc late h hh
  obtain ⟨-, -, sizes, nd, ⟨even, le, out⟩, trees⟩ := each u m
  simp only [List.cons.injEq, and_true] at sizes
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := sizes
  have lt := (List.getElem?_eq_some_iff.1 hW).1
  have ht : u.s.trees[k]? = some u.s.trees[k] := List.getElem?_eq_getElem _
  generalize u.s.trees[k] = t at ht
  obtain ⟨value, apart⟩ := trees (W, t) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hW, ht⟩))
  have has : Folded.Has σ ⟨t.1, t.2.1, t.2.2, u.s.code⟩ (u.s.row σ k) := ⟨listed _ (List.mem_map_of_mem m) k t ht, fun i hi => by
    have debts := (needs u m).2
    simp only [Unfold.needs, List.forall_mem_cons] at debts
    obtain ⟨e, he, ee, -⟩ := In.exists_env (vs := [u.k, u.i]) (nd.sublist (by simp)) (l := [k, i]) (.cons (by omega) (.cons (by omega) .nil)) ok_zero
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ee
    obtain ⟨rfl, rfl⟩ := ee
    have spot := holds_equal.1 (debts.2.1 nofun) e he _ (.refl _ _)
    have test := debts.2.2.2.1 hg e he _ (.refl _ _)
    rw [each_val u _ _ (by rw [List.getElem?_map, ht]; rfl), val_leaf, val_leaf, view_ext] at spot
    rw [cube_nil, sumT_cons, each_val u _ _ (by rw [List.getElem?_map, ht]; rfl), past_val (nd.sublist (by simp)) out s4 even le s5, val_leaf, view_ext, neg_add_eq_zero] at test
    exact test.symm.trans (congrArg _ spot)⟩
  have ex : ∃ w, Folded.Has σ ⟨t.1, t.2.1, t.2.2, u.s.code⟩ w := ⟨_, has⟩
  have same := congrFun (hf _ apart _ ex.choose_spec.1 _ has.1 fun i hi => (ex.choose_spec.2 i hi).symm.trans (has.2 i hi)) (2 * c + h)
  simp only [Fold.past, if_pos (show u.s.code.skip ≤ 2 * c + h by omega)] at same
  rw [show σ W = _ from hf _ value, Ghost.val, clip_inside (l := [c, h]) (by exact .cons (by dsimp only; omega) (.cons hh .nil)), dif_pos ex,
    List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, same, Shelf.row, if_pos (by omega)]
  simp only [show (2 * c + h) / 2 = c by omega, show (2 * c + h) % 2 = h by omega]
theorem unfolded_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {all given now'} : Sound G σ ρ now ((Third.unfolded all given now').apply facts log) :=
  sound_when fun ⟨cells, each⟩ needs => ⟨nofun, List.forall_mem_flatMap.2 fun u m => by
    have pair (hg : given.Hold σ) k W (hW : u.values[k]? = some W) {e : Env} (he : Ok e) : pairOf (σ W) [u.from.val e] = pairOf (σ u.s.g) [k, u.from.val e] := by
      have : e u.b ≤ u.c.top - _ := he u.b
      have := (each u m).2.2.2.2.1.2.1
      have := unfolded_core hf cells each (unfold_props needs) hg u m k W hW (u.from.val e) (by rw [Unfold.from, val_shift]; omega) (by rw [Unfold.from, val_shift]; omega)
      simp only [pairOf, List.cons_append, List.nil_append, this 0 (Nat.zero_le _), this 1 le_rfl, word_cast, Gf.ofWords]
      congr 1
      simp only [Bf.ofNat, Bf.toNat, UInt64.toNat_ofNat']; omega
    have sizes := (each u m).2.2.1
    simp only [List.cons.injEq, and_true] at sizes
    refine List.forall_mem_cons.2 ⟨fun hg => holds_equal.2 fun e he r _ => ?_, fun d hd => ?_⟩
    · have lt : e u.k < u.values.length := by have := he u.k; omega
      rw [each_val u _ _ (List.getElem?_eq_getElem lt), Head.val_leaf, Head.val_leaf, viewG_pair, viewG_pair]
      simpa using (pair hg _ _ (List.getElem?_eq_getElem lt) he).symm
    · obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.1 hd
      exact fun hg => holds_equal.2 fun e he r _ => by simpa [viewG_pair] using pair hg _ _ (List.getElem?_eq_getElem hn) he⟩
end KL.RulesKit
