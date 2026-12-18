-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of folded trees. -/
import KL.Bytes
import Chain.Trees
import Direct.BinaryClaimHonest
import Floats.Leafy
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State Trees
open KL.RulesKit Finset Readable.Chain HashCore
variable [Setting] [Unclassed] {A : Aim} {x : Trees.V} {y : Chain.Tree.V} {s : State} {b : Binary.V} {q : QueryState.V} {o : Oracles.V} {L L' : Ledger} {T}
local notation "c" => Setting.parameters.cards
/-- The tree has the table T. -/
def Ledger.KnowsTree (L : Ledger) (x : Trees.V) (y : Chain.Tree.V) (T : Hid → ℕ → ℕ → Gf) : Prop := ∃ w ∈ L.words y.word.id,
  (y.word.id ≠ indexWord ∧ y.word.n = w.n ∧ y.word.rows = w.rows) ∧ (w.rows = 16 ∧ w.narrow ∧ w.n = x.code.n ∧ 16 * w.length = x.code.len ∧ w.uniform = (0, 0)) ∧
  (L.Settled w.value ∧ L.Leafy fun h k => w.message h (384 + k)) ∧ (∀ h, ∀ card < c, ∀ i < x.size, x.element (w.message h) card i = T h card i) ∧
  ∀ h, L.path h → ∀ p < 7, y.answers [p] = Fold.evK x.code.len (Fold.past 352 (w.message h)) (y.points [p])
theorem Ledger.KnowsTree.mono (k : L.KnowsTree x y T) (g : L ≤ L') : L'.KnowsTree x y T :=
  let ⟨w, m, a, b, d, e, f⟩ := k; ⟨w, g.words _ _ m, a, b, d.imp (·.mono g) (·.mono g), e, fun h p => f h (g.path p)⟩
theorem hp_commitTree (sure : o.Sure s L) (sized : x.Sized) (table : L.Leafy (L.mind.operand 0 0)) : hp A (Trees.commit.V x) s L fun x' s' L' =>
    s' = s.at none false ∧ RootStill o s L L' ∧ ∃ y, x' = { x with made := x.made ++ [y] } ∧ L'.KnowsTree x y fun h => (pairOf (L.mind.operand 0 0 h) [·, ·]) := by
  let _ := A.judge
  have one : RootStill o s L (L.think (·.tree x.size)) := sure_keeps sure fun _ ne _ => Mind.get_set_ne ne
  refine hp_bind (hp_ghost (hp_bind (hp_commit sure.calm.going fun y hy _ new => ?_)))
  set w := Ledger.oracle (L.think (·.tree x.size)) ⟨x.code.len / 16, 24, 22, 1, (0, 0)⟩ y.id x.code.n 16 true
  have load (h l) : w.load h l = let k := 16 * l[0]! + l[1]! - 384; ((L.mind.operand 0 0 h [k / 2 / x.size, k / 2 % x.size, k % 2]).val % 2 ^ 64 : ℕ) := by
    simp only [w, Ledger.oracle, narrowed, Ledger.think, Mind.tree, Mind.next_say, if_true]
  have leafy : L.Leafy w.load := fun h h' a b e => funext fun l => by rw [load, load, table h h' a b e]
  have settled := leafy.settled
  have two := one.trans (sure_keep (w := w) one.1 new (settled.mono (Ledger.le_think _)).but)
  have mem : w ∈ ((L.think (·.tree x.size)).keep w).words y.id := Function.update_self ..
  have len : 16 * w.length = x.code.len := Nat.mul_div_cancel' sized.whole
  refine hp_bind (hp_wp (wp_toss (hp_bind (hp_wp (wp_bind (wp_strings_all fun _ _ => wp_made fun z _ _ _ _ => ?_))))))
  refine hp_bind (hp_bind (hp_answers two.1.calm.going mem ⟨rfl, rfl⟩ (fun r => .inr r.zero_le) fun a _ => hp_some fun g p => hp_pure (hp_pure ?_)))
  have three := two.trans (sure_said two.1 ⟨g, p⟩)
  refine ⟨rfl, three, _, rfl, w, mem, ⟨fun e => absurd (e ▸ new.1) (by decide), congrArg (·.n) hy, congrArg (·.rows) hy⟩, ⟨rfl, rfl, rfl, len, rfl⟩,
    ⟨.rows mem (settled.mono three.2.1.le) (by decide : 0 < 16), .mono (fun h h' a b e => funext fun k => ?_) three.2.1.le⟩, fun h card hc i hi => ?_, fun h p j hj => ?_⟩
  · simp only [Rows.message, Rows.value, clip, List.headD_cons, show ¬(384 + k) / 16 < w.tails from show ¬_ < 24 by omega, false_and, if_false, leafy h h' a b e]
  · have lt : x.size * card + i < c * x.size := by nlinarith
    have := mul_assoc 2 c x.size ▸ sized.len
    have word (j) (hj : j < 2) : (w.message h (384 + 2 * (x.size * card + i) + j)).toNat = (L.mind.operand 0 0 h [card, i, j]).val % 2 ^ 64 := by
      rw [Rows.message, Rows.value, clip, if_pos (.cons (by omega) (.cons (show _ ≤ 15 by omega) .nil)), if_neg fun u => absurd u.1 (show ¬_ / 16 < 24 by omega), load]
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.div_add_mod, add_assoc, Nat.add_sub_cancel_left, two_digits hj, two_digits hi]
      rw [ZMod.val_cast_of_lt ((Nat.mod_lt _ (by decide)).trans (by decide))]; simp [Bf.ofNat, Bf.toNat]
    rw [Trees.V.element, word 1 one_lt_two, ← add_zero (384 + _), word 0 two_pos, Gf.ofWords, Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide)]; rfl
  · exact (congrArg (Bin.ext · _) (p.2.symm.trans (Rows.answers_folded rfl rfl _).2)).trans (len ▸ ext_store (l := [j]) (shape := [6]) (.cons (by omega) .nil) _)
/-- The trees have the tables T. -/
def Ledger.KnowsTrees (L : Ledger) (x : Trees.V) (T : Chain.Tree.V → Hid → ℕ → ℕ → Gf) : Prop := x.Sized ∧ ∀ y ∈ x.made, L.KnowsTree x y (T y)
theorem message_tree (sure : o.Sure s L) {m w h} (e : y ∈ x.made[m]?) (u : w ∈ L.words y.word.id) : L.mind.message x h m = w.message h := by
  unfold Mind.message; simp only [show x.made[m]? = _ from e, Option.elim_some, (sure.rows _ _ u).1]; rfl
theorem hp_openTree {L₀ u v} (sure : o.Sure s L₀) (knows : L₀.KnowsTrees x T) (still : RootStill o s L₀ L) : hp A (Trees.open.V x) (s.at u v) L fun z s' L' =>
    (∀ h, L'.path h → x.Gapless z (L₀.mind.message x h)) ∧ (∃ u v, s' = s.at u v) ∧ RootStill o s L L' := by
  let _ := A.judge
  obtain ⟨-, -, -, -, top, -⟩ := of_decide_eq_true knows.1.ok
  simp only [Trees.open.V, pure_bind]
  generalize 2 ^ (x.code.n / x.t).log2 = cell
  refine hp_bind (hp_wp (wp_strings_all fun u _ => hp_bind (hp_wp (wp_made fun M shape hM _ fit => hp_then (hp_mapM (fun l vs s' L' => (∃ u v, s' = s.at u v) ∧
    RootStill o s L L' ∧ List.Forall₂ (fun y v => ∀ w ∈ L₀.words y.word.id, ∀ h, L'.path h → ∀ q < x.t, ∀ j < 16, v [q, j] =
      Fold.evK x.code.len (w.message h) (.ofB (Fold.pt (cellPlace x.code.n cell u q) j))) l vs) ⟨⟨_, _, rfl⟩, ⟨still.1, after_refl⟩, .nil⟩ ?_) ?_))))
  all_goals replace hM : M.entry = (Made.cells _ _ cell).val _ u := hM
  · rintro l y _ vs _ L' e ⟨⟨_, _, rfl⟩, k, old⟩
    obtain ⟨w, mem, ⟨own, fits⟩, ⟨rows, thin, n, len, whole⟩, -⟩ := knows.2 y (by simp [e])
    refine hp_bind (hp_query k.1.calm.going own ((still.trans k).2.1.le.words _ _ mem) fits (fun r => .inr (whole ▸ r.zero_le)) fun t v ht _ => hp_some fun g p =>
      hp_pure ⟨⟨_, _, rfl⟩, k.trans (sure_said k.1 ⟨g, p⟩), List.rel_append (old.imp fun _ _ a w m h p => a w m h p.1) (.cons (fun _ m h p q hq j hj => ?_) .nil)⟩)
    cases mem.symm.trans m
    have pos := (of_decide_eq_true fit).1
    obtain rfl : t = x.t := by simp [shape, placing, Made.shape] at ht; omega
    have := Bin.cellPlace_lt fit u hq
    rw [← p.2]; dsimp only
    rw [wordsOf, V.columns, hM, clip, if_pos (by simp; omega), List.headD_cons, fits.1, n, placeOf_cells fit hq, Rows.word_folded thin rows, lowOf, clip,
      if_pos (by simp [n, Trees.V.code]; omega), len]
    exact word_low ⟨_, (Fold.evK_ofB ..).symm⟩
  refine fun vs _ L' ⟨a, k, all⟩ => hp_pure ⟨fun h p m lt => ?_, a, k⟩
  obtain ⟨w, mem, -, -, -, -, said⟩ := knows.2 _ (List.getElem_mem lt)
  simp only [Trees.V.leafGap, Trees.V.pointGap, message_tree sure (List.getElem?_eq_getElem lt) mem, hM, sub_eq_zero]
  exact ⟨fun j hj => by
    rw [leaf_point fit top hj, List.getD_eq_getElem _ _ (all.length_eq ▸ lt)]; exact all.get lt _ w mem h p _ (by omega) _ (by omega),
    by simpa [lt] using said h ((still.trans k).2.1.le.path p)⟩
theorem serves_testTrees {Ω} {all : List (Trees.V × List (List Table.V))} (fine : ∀ z ∈ all, (∃ T, L.KnowsTrees z.1 T) ∧ z.1.Laid z.2 ∧
    ∀ h, Trees.V.Spelt (Ω h) z.2 (L.mind.message z.1 h)) : ServesB A (testTrees.V all) b Ω q o s L fun _ b' Ω' _ _ _ => Ω' = Ω ∧ b'.hashed = b.hashed := by
  let _ := A.judge
  intro i below ok; delta testTrees.V; hp_step
  refine hp_mono (hp_mapM (fun l zs p L' => (∃ u v, p = (b, q, i, o, s.at u v)) ∧ RootStill o s L L' ∧
    List.Forall₂ (fun z w => ∀ h, L'.path h → z.1.Gapless w (L.mind.message z.1 h)) l zs) ⟨⟨_, _, rfl⟩, ⟨below, after_refl⟩, .nil⟩ ?_) ?_
  · rintro l z _ zs _ L' e ⟨⟨_, _, rfl⟩, k, old⟩
    obtain ⟨T, knows⟩ := (fine z (by simp [e])).1
    hp_use hp_openTree below knows k
    rintro _ _ _ ⟨a, ⟨_, _, rfl⟩, d⟩
    exact ⟨⟨_, _, rfl⟩, k.trans d, List.rel_append (old.imp fun _ _ a h p => a h (d.2.1.le.path p)) (.cons a .nil)⟩
  rintro opened _ L' ⟨⟨_, _, rfl⟩, k, gapless⟩
  have one := carries_still below ok k 0
  replace one := one.trans (carries_gains k.1 one.sure ((Gains.refl (fineP below)).to_at none false) 0)
  refine hp_wp (wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_pure (wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_toss (wp_mono (wp_weighPushes (lucky := False)
    (μ := 0) (Ω := 0) (W := 0) (U₀ := 0) (fun _ _ h => wp_laterCoinsE_all fun k => h k nofun)
    (fun z m => have f := fine _ (List.of_mem_zip m).1; ⟨f.1.choose_spec.1, f.2.1⟩) one.sure.toShaped) ?_)))))))))))))
  rintro - _ ⟨terms, known, rfl, shaped, -, same, -⟩
  have two := one.trans (carries_changes one.below one.sure (R' := 0) { shaped, one.sure with } ⟨rfl, rfl, rfl⟩ fun h _ _ u _ => congrArg (· + _)
    (same _ _ _ (L.mind.message ·.1 h) fun z m => ⟨(fine _ (List.of_mem_zip m).1).2.2 h, List.forall₂_zip gapless m h u.path⟩))
  exact ⟨_, _, _, _, rfl, two.toGoes, ⟨rfl, rfl⟩, fun _ _ _ a v _ => two.owes a v⟩
theorem message_settled (sure : o.Sure s L) (knows : L.KnowsTrees x T) : L.Settled (L.mind.message x) := fun h h' e => funext fun m => by
  cases u : x.made[m]?; · unfold Mind.message; rw [u]; rfl
  obtain ⟨w, mem, -, -, settled, -⟩ := knows.2 _ (List.mem_of_getElem? u)
  rw [message_tree sure u mem, message_tree sure u mem]; unfold Rows.message; rw [settled.1 h h' e]
theorem message_leafy (sure : o.Sure s L) (knows : L.KnowsTrees x T) (m k) : L.Leafy (L.mind.message x · m (384 + k)) := fun h h' a b e => by
  cases u : x.made[m]?; · simp only [Mind.message, u, Option.elim_none]
  obtain ⟨w, mem, -, -, settled, -⟩ := knows.2 _ (List.mem_of_getElem? u)
  simpa only [message_tree sure u mem] using congrFun (settled.2 h h' a b e) k
theorem laidOut_ids {m : Mind} {all own} (h : List.Forall₂ Trees.V.Laid all own) : (m.laidOut (all.zip own)).map (·.1) = own.flatten.flatten.map (·.id) := by
  induction h with
  | nil => rfl
  | @cons x g _ _ a _ ih =>
    rw [List.flatten_cons, List.flatten_append, List.map_append, ← ih, List.zip_cons_cons, Mind.laidOut, List.flatMap_cons, List.map_append, List.map_flatMap,
      List.flatMap_congr (g := fun z => z.1.map (·.id)) fun z u => by obtain ⟨_, _, _, e⟩ := a.2.2 _ (List.fst_mem_of_mem_zipIdx u); simp [e],
      ← List.flatMap_map Prod.fst (List.map _), List.zipIdx_map_fst, List.map_flatten]; rfl
theorem piece_word {m m' : Mind} {id A n first h card i j k} (e : m'.get "table" id = m.treeBits x n (pairsTable id "piece" A) first) (lt : card < c ∧ i < A ∧ j < 32 ∧ k < 2) :
    m'.tableWord h (Table.asHashed.V (pairsTable id "piece" A)) card 0 i (2 * j + k) = .ofB (m.message x h (32 * n + j) (first + 2 * (A * card + i) + k)) := by
  generalize u : m.message .. = v
  rw [← spell_bitsOfE (p := prime) (.ofB v), spell, sum_range_add _ 64 64, sum_eq_zero (f := fun b => _ * unitE (64 + b)) fun b d => by
    simp [bitsOfE, Nat.div_eq_of_lt (mem_range.1 d), show (Ef.ofB v).co 1 = 0 from rfl, show (0 : Bf).toNat = 0 from rfl], add_zero, hashed_piece]
  refine spell_congr fun b d => ?_
  simp only [Hashed.of, coding, if_true, e, Mind.treeBits]
  rw [clip, if_pos (by simp [Slab.shape, Table.V.slab, pairsTable, Table.rows.V, roundUp, ceilDiv]; omega), ← u]
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
  congr 3; exacts [by omega, by dsimp only [pairsTable]; omega, by omega]
end Readable.Direct
