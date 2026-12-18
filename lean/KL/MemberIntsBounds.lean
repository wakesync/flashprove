-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberIntsBounds.lean: tensors in the format of the family ints are read in bounds. -/
import KL.MemberIntsLayer
import KL.MemberJoin
import KL.ReachFurther
import KL.MenuSame
set_option maxRecDepth 20000
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Allow.DenseEq Allow.ClassFormat Allow.ClassPositions Menu
open Spec (Tensors Reach ofWeights)
open Conditions (live)
/-! ## Used tokens -/
section
variable {n vocab : ℕ} {marks : ℕ → Bool}
theorem count_first (h : ∀ v < vocab, marks v = decide (n ≤ v)) (le : n ≤ vocab) : (List.range vocab).countP (!marks ·) = n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [List.range_add, List.countP_append, List.countP_eq_length.2 fun v m => by have := List.mem_range.1 m; simpa [h v (by omega)], List.countP_eq_zero.2 fun v m => by
    obtain ⟨j, a, rfl⟩ := List.mem_map.1 m; have := List.mem_range.1 a; simp [h _ (show n + j < n + k by omega)]]; simp
theorem usedOf_all (h : ∀ v < vocab, marks v = false) : usedOf vocab marks = .all := if_pos (count_first (fun v m => by simpa [h v m]) le_rfl)
theorem usedOf_first (h : ∀ v < vocab, marks v = decide (n ≤ v)) (lt : n < vocab) : usedOf vocab marks = .first n := by
  simp only [usedOf, count_first h lt.le]; rw [if_neg lt.ne, if_pos fun v m => by simpa [h v (m.trans lt)]]
theorem usedOf_congr {marks'} (h : ∀ v < vocab, marks v = marks' v) : usedOf vocab marks = usedOf vocab marks' := by
  have le := (List.countP_le_length (p := (!marks' ·)) (l := List.range vocab)).trans_eq List.length_range
  unfold usedOf; rw [List.countP_congr (q := (!marks' ·)) fun v m => by rw [h v (List.mem_range.1 m)]]
  exact if_congr .rfl rfl (if_congr (forall₂_congr fun v m => by rw [h v (m.trans_le le)]) rfl rfl)
theorem unused_of {E : WeightedEnds} (u : E.usedTokens = usedOf vocab marks) (m : E.unusedMarks.get = marks) {v} (lt : v < vocab) : E.unused v = marks v := by
  unfold WeightedEnds.unused; rw [u, m]; unfold usedOf; dsimp only
  have le := (List.countP_le_length (p := (!marks ·)) (l := List.range vocab)).trans_eq List.length_range
  split_ifs with a b
  · simpa using List.countP_eq_length.1 (a.trans List.length_range.symm) v (List.mem_range.2 lt)
  · generalize e : List.countP _ _ = n at *; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [List.range_add, List.countP_append, List.countP_eq_length.2 fun v m => by simpa using b v (List.mem_range.1 m), List.length_range, Nat.add_eq_left, List.countP_eq_zero] at e
    by_cases c : n ≤ v
    · simpa [c] using e v (List.mem_map.2 ⟨v - n, List.mem_range.2 (by omega), by omega⟩)
    · simpa [c] using b v (by omega)
  · rfl
end
attribute [local instance] Depth.reach
abbrev dialOf (d : Bool) : Llama.Dial := ⟨some (Ints.exp16 17 d)⟩
theorem tame_most (R d) : @Sized.tame R (dialOf d) ⟨.plus⟩ := by obtain ⟨_ | _⟩ := R <;> cases d <;> computes
theorem crest_some (R C) : @Sized.crest R ⟨some C⟩ = (Llama.soft C 0).weight 0 := rfl
theorem spared [Reach] {C} (six : 6 ≤ C.cell) : IsSpare C (@Llama.spare _ ⟨some C⟩) (@Sized.crest _ ⟨some C⟩) := by
  have sp : @Llama.spare _ ⟨some C⟩ = 512 * 2 ^ Reach.more * C.most := by
    show 16 * (Reach.spans : ℤ) * C.most = _; rcases Reach.is with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a, b] <;> norm_num
  rw [sp, crest_some]; exact spare_is _ six
variable [Depth] {d : Bool} {w : Tensors} {B : Spec.Batch}
theorem tame (R d) : @Sized.tame R (dialOf d) _ := List.all_eq_true.2 fun i m => List.all_eq_true.1 (tame_most R d) i (List.mem_range.2 ((List.mem_range.1 m).trans_le (Nat.succ_le_succ layers_le.2)))
theorem endsOf_unused {v t} (h : t < tokens) : (endsOf w v).unused t = decide (w 0 "head/unused" [t] ≠ 0) := unused_of rfl rfl h
theorem readInts_cousins {D w'} (h : Spec.Cousins w w') : readInts w D = readInts w' D := by
  have s i k (m : Spec.hosted k) : (intsParts D).seen w i k = (intsParts D).seen w' i k := funext fun l => by
    have p : ((K D).parts i).live w = ((K D).parts i).live w' ∧ ((K D).groups i).live w = ((K D).groups i).live w' := by simp only [parts_is, groups_is, h _ "mask/dense*" (by decide +kernel), h _ "mask/dense_groups*" (by decide +kernel), and_self]
    show (K D).see (ofWeights w) ⟨.weight, i, k⟩ l = (K D).see (ofWeights w') ⟨.weight, i, k⟩ l
    have e : ofWeights w ((K D).name ⟨.weight, i, k⟩) = ofWeights w' ((K D).name ⟨.weight, i, k⟩) := h i k m
    simp only [Parts.see, Parts.place, e, show ∀ u, (ofWeights u).weights = u from fun _ => rfl, p]
  unfold readInts; generalize (intsParts D).seen w = v, (intsParts D).seen w' = v' at s; unfold Spec.Cousins at h
  simp (disch := decide +kernel) only [readAs, endsOf, sharedOf, layerOf, attentionOf, projectionsOf, feedOf, linesOf, mlpOf, Ints.word, Mask.live, depth, Mask.name, Menu.wide, Sized.headMask, Sized.queryMask, Sized.expertMask, Sized.groupMask, Sized.denseMask, skips, String.reduceAppend, s, h]
theorem readInts_twins {D w'} (h : Spec.Twins w w') : readInts w D = readInts w' D := readInts_cousins h.cousins
theorem own_of_format (c : @Sized.fits _ (dialOf d) _ B) (T : (@Sized.family _ (dialOf d) _).Tidy w) (f : (@Sized.family _ (dialOf d) _).Format w) : Own layers (Ints.exp16 17 d) w :=
  own_of (d := dialOf d) c (tame ..) rfl (spared (show 6 ≤ 17 by decide)) T f
theorem tabled_of {c} (O : Own layers c ((K ⟨some c⟩).seen w)) {t k} (a : t < 32 * Reach.spans) (b : k < 64) : IsSigned 14 (w 0 "words/cos" [t, k]) ∧ IsSigned 14 (w 0 "words/sin" [t, k]) := by
  have x n m := O.1.2.2.1 n m [t, k] (.cons (Allow.ClassKind.positions_eq ▸ a) (.cons b .nil))
  exact ⟨plain _ w 0 "words/cos" (by decide) ▸ x _ (.head _), plain _ w 0 "words/sin" (by decide) ▸ x _ (.tail _ (.head _))⟩
omit [Depth] in
theorem small_of {z : ℤ × ℤ} (h : IsSigned 14 z.1 ∧ IsSigned 14 z.2) : Small (2 ^ 13) z := by unfold IsSigned at h; exact ⟨abs_le.2 (by omega), abs_le.2 (by omega)⟩
/-- **For any families** among which F reads these tensors. -/
theorem inBounds_of {fs F} (k : Spanned) (even : Level Depth.context) (y : Depth.fixed ∧ Depth.ints) (c : @Sized.fits _ (dialOf d) _ B) (p : (common fs).Passes [] w) (A : Common fs w F (depth w) (Menu.width w))
    (e : F.head.length = 1 ∧ F.squares.val (ofWeights w) (fun _ => 0) = 4096 * (w 0 "model/wide" [0] + 27649) ^ 2) (hot : Depth.far → Reach.Int.Heated w) : let v := (intsParts (dialOf d)).seen w; let G := @Sized.family _ (dialOf d) _
    G.Tidy v → G.Deep v (depth w) → G.Format v → InBounds (readInts w (dialOf d)) := by
  intro v G T deep f; have O := own_of_format c T f; let _ := dialOf d
  have pl i k (h : spots.lookup k = none ∧ k ≠ "mask/dense*") : v i k = w i k := plain _ w i k h
  have wd : Menu.width v = Menu.width w := by simp only [Mask.live, show Menu.wide.name.key = "mask/d0*" from rfl, pl _ _ (show _ ∧ "mask/d0*" ≠ _ by decide)]
  replace hot (z) : Reach.Int.Heated v := (hot z).congr fun k m i => pl i k (by revert k; decide)
  have up i (h : i < depth w) : v (i + 1) "mask/ints/block" [0] = 1 := (deep.2 (i + 1) (h.trans_le deep.1)).trans (if_pos h)
  have st := O.2.1 ((deep.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _)))
  have need i (h : i < depth w) s m (u : (s, m) ∈ G.needs (i + 1)) := T.needs i (h.trans_le deep.1) _ u
  have run m (u : m ∈ G.masks 0) := T.masks 0 (Nat.zero_le _) m u
  obtain ⟨ends, roots, τ⟩ := A.endsFit (x := ((endsOf w v).embeddingWeights · ·)) (y := ((endsOf w v).headWeights · ·)) (u := (endsOf w v).unused) fun t h =>
    ⟨fun c m => if_pos ⟨h, m.trans_le (width_le w)⟩, fun j m c _ => by obtain rfl : j = 0 := (by omega); rfl, by have := (A.ends.2.2.2.2.2.1 t h).1; rw [endsOf_unused h, decide_eq_true_iff]; obtain ⟨a, b⟩ := this; omega⟩
  rw [e.1, e.2, one_mul] at ends; rw [← pl _ "model/wide" (by decide)] at ends roots; rw [← pl _ "model/half_root" (by decide)] at roots; rw [← pl _ _ (by decide)] at τ
  have xs : Sized.expertMask.live v ≤ 64 := live_le ..; have gs : Sized.groupMask.live v ≤ 64 := (group_live _ w).trans_le (count_le ..)
  refine CommitAt.bounds (N := readAs w v) even ?_
  refine ⟨fun z => A.deep.1.ne' ((listed_length ..).symm.trans (congrArg _ z)), sharedOf v, ⟨⟨mem_Icc.2 ⟨need 0 A.deep.1 _ _ (.tail _ (.tail _ (.head _))) (up 0 A.deep.1), live_le ..⟩,
    mem_Icc.2 ⟨need 0 A.deep.1 _ _ (.tail _ (.head _)) (up 0 A.deep.1), live_le ..⟩, Nat.mul_le_mul_left 8 xs, gs⟩, roots, τ, fun q m => ?_⟩,
    ⟨rfl, ends, ⟨_, _, rfl, norm_takes (O.1.1 0 (Nat.zero_le _)) st.2⟩, usedOf_congr fun _ h => (endsOf_unused h).symm⟩, List.forall_mem_map.2 fun i m => ?_⟩
  · obtain ⟨W, -, rfl, H⟩ := p
    obtain ⟨a, -, -, -, b⟩ := fits_of (h := "") ((evenly_iff _ "" _ _).2 (chain_of (h := "") (l := [q]) (((positions_iff y.1).1 (H.of_all (.tail _ (List.mem_append_right _ (.head _))))).1 y.2) (by simp) (by simp; omega) fun t u => small_of (tabled_of O u m))) fun t u => tabled_of O u m
    have s t u := st.1 t (Allow.ClassKind.positions_eq ▸ u) q m
    show RotationFits (rowsFor Depth.context) _ _ ∧ ∀ t < rowsFor Depth.context, (angles (rowsFor Depth.context) _ _ t).1 ^ 2 + (angles (rowsFor Depth.context) _ _ t).2 ^ 2 ≤ _
    simp (disch := decide) only [k.rows, sharedOf, pl] at s ⊢
    exact ⟨a, fun t u => le_of_eq_of_le (congrArg (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2) (b t u).symm) (s t u)⟩
  replace m := List.mem_range.1 m; have hi := m.trans_le deep.1; obtain ⟨r, own, routed⟩ := O.1.2.1 i hi; obtain ⟨a, b, l⟩ := O.2.2 i hi (up i m)
  simp only [Conditions.Dense.NeuronsFit, lives v, wd, mem_range] at b; rw [k.long] at a
  refine ⟨_, _, _, _, _, _, helpersOf (sharedOf v).kvHeads (v (i + 1)), rfl, ⟨rfl, ?_, ⟨rfl, rfl⟩, ?_⟩, attention_fits (E := (endsOf w v).toEnds) wd.symm r a fun z => (hot (k.2 z)).hot i hi (up i m),
    ⟨⟨(r.1 ("inner_cap", 44) (by simp)).1, b.1⟩, ⟨?_, mlp_fits own (live_le ..) fun g u => ⟨(b.2.1 g u).1, (b.2.1 g u).2.1⟩, mlp_short own (live_le ..) (width_le w) .nil fun g u => (b.2.1 g u).2.2⟩, fun R u => ?_⟩,
    lengths_fit roots.1.1 (O.1.1 _ hi) r routed (live_le ..) l⟩
  · simp [Attention.Shaped, attentionOf, listed]
  · show _ ∧ _ ∧ if Depth.context ≤ 8192 then _ else _
    have z := fun z => (hot (k.2 z)).apart i hi
    simp only [attentionOf, readAs, endsOf]; by_cases t : Ints.word (v (i + 1)) "words/turns" = 1 <;> by_cases s : Depth.context ≤ 8192 <;> simp [t, s, em']
    exact fun u => by have := z (not_le.1 s) u; omega
  · have z : 0 < (Sized.denseMask (i + 1)).live v := need i m _ _ (.tail _ (.tail _ (.tail _ (.head _)))) (up i m)
    have := dense_live (dialOf d) w (i + 1); rw [this] at z
    exact ⟨_, mem_Icc.2 ⟨Nat.pos_of_mul_pos_right z, count_le ..⟩, _, mem_Icc.2 ⟨Nat.pos_of_mul_pos_left z, count_le ..⟩, congrArg (128 * ·) this⟩
  obtain ⟨x, u⟩ := Option.ite_none_right_eq_some.1 u; cases u
  have p1 : 0 < Sized.expertMask.live v := need i m "experts" _ (List.mem_append_right _ (.head _)) x; have p2 : 0 < Sized.groupMask.live v := need i m "experts" _ (List.mem_append_right _ (.tail _ (.head _))) x
  have pe j (h : j < 8 * Sized.expertMask.live v) : place (sharedOf v) j < 512 ∧ place (sharedOf v) j % 64 < Sized.expertMask.live v :=
    (Says.Menu.placed_iff ⟨p1, xs⟩).2 ⟨j, h, by simp [place, sharedOf]⟩
  refine ⟨⟨rfl, Nat.mul_pos (by decide) p1, rfl, p2⟩, fun j h c z => r.2.1 ("router", 16, [512, 8192]) (by simp) _ (.cons (pe j h).1 (.cons (z.trans_le (width_le w)) .nil)),
    mlp_fits routed (live_le ..) fun g u => ⟨(b.2.2 g u).1, ((b.2.2 g u).2 x).1⟩, fun j h => mlp_short routed (live_le ..) (width_le w) (.cons (pe j h).1 .nil) fun g u => ((b.2.2 g u).2 x).2 _ (pe j h).1 ?_⟩
  exact (O.1.2.2.2 _ (pe j h).1).trans (((run _ (.tail _ (.tail _ (.tail _ (.head _))))).2 _ (show _ ≤ 63 by omega)).trans (if_pos (pe j h).2))
theorem fixed_of (y : Depth.parted) : Depth.fixed := by revert y; unfold Depth.parted Depth.fixed Depth.least; cases Depth.grade <;> simp
theorem suits_of {x} (h : suited ⟨some x⟩ B) : Llama.suits x := (of_decide_eq_true h).2.2.1.1
variable (c : suited (dialOf d) B) (y : Depth.parted)
include c y
/-- **The format of a class gives the range rules.** -/
theorem readInts_inBounds (k : Spanned) (even : Level Depth.context) (i : Depth.ints) (h : (model (nearby (dialOf d)) ⟨8, 1, 32, false⟩).Format w) (C : Chosen (nearby (dialOf d)) w (Menu.ints (dialOf d))) (hot : Depth.far → Reach.Int.Heated w) : InBounds (readInts w (dialOf d)) :=
  have s := of_decide_eq_true c; have p := (s.2.2.2.2.2.2.2.1 y).1; have T := C.tidy _ C.mem
  inBounds_of k even ⟨fixed_of y, i⟩ s.2.2.2.1 h.1.1 (common_of (plain_nearby c y) h C).1 ⟨rfl, (squares_are _ T.width.1).1⟩ hot (tidy_seen p T) (deep_seen p C.deep) (h.1.2 _ C.mem)
theorem ints_tabled (T : (Menu.ints (dialOf d)).Tidy w) (f : (Menu.ints (dialOf d)).Format w) : ∀ t < 32 * Reach.spans, ∀ k < 64, Small (2 ^ 13) (w 0 "words/cos" [t, k], w 0 "words/sin" [t, k]) := fun _ a _ b =>
  have s := of_decide_eq_true c; small_of (tabled_of (own_of_format s.2.2.2.1 (tidy_seen (s.2.2.2.2.2.2.2.1 y).1 T) f) a b)
theorem ints_off : Off (Menu.ints (dialOf d)) .ints := fun w small h T => by
  have s := of_decide_eq_true c; have n := layers_le
  have z i (hi : i ≤ layers) k (o : ownerOf k = .ints) : w i k = 0 := h i k ((owner_low (by omega) k).trans o)
  refine (Allow.DenseEq.format_iff w _ s.2.2.2.1 (tame ..) (suits_of c) (s.2.2.2.2.2.2.2.1 y).1 T small).2 ⟨⟨fun i hi => ?_, fun i (hi : i + 1 ≤ _) => ?_, ?_⟩, fun u => ?_, fun i (hi : i + 1 ≤ _) u => ?_⟩
  iterate 2 simp (disch := decide +kernel) [Conditions.IsSingle, Conditions.Dense.LayerInRange, Conditions.NeuronsInRange, Conditions.HasBits, Conditions.Unsigned, Conditions.Everywhere, z _ hi]
  · simp (disch := decide +kernel) [Conditions.HasBits, Conditions.Everywhere, z _ (Nat.zero_le _)]
  all_goals rw [z _ (by omega) _ (by decide +kernel)] at u; cases u
end KL.Eval.Transformer
