-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberGeneralOf.lean: the network in tensors of the family wide's format is in range. -/
import KL.MemberGeneralFits
import KL.AllowWideFormat
import KL.MemberJoin
import KL.MenuSame
namespace KL.Eval.General
open Finset KL.Broad Allow.WideEq Allow.ClassFormat Allow.ClassPositions
open Spec (Tensors Reach ofWeights Twins)
open Menu (Depth layers depth tokens broad nearby suited)
open Conditions (IsSingle HasBits Unsigned)
open Allow.WideShared (ev_nil ev_cons)
attribute [local instance] Menu.Depth.reach
attribute [local irreducible] Menu.Mask.live
variable [P : Depth] {D : Llama.Dial} {B : Spec.Batch} {w w' : Tensors}
theorem dense_live (i) : (denseMask i).live (K.seen w) = (K.parts i).live w * (K.groups i).live w ∧ (K.parts i).live w ≤ 4 ∧ (K.groups i).live w ≤ 64 := by
  have le (m : Menu.Mask) : m.live w ≤ m.axis.top + 1 := by unfold Menu.Mask.live; exact (card_filter_le ..).trans_eq (card_range _)
  refine ⟨?_, le _, le _⟩; rw [Menu.Mask.live]
  refine Menu.card_run (Nat.mul_le_mul (le (K.parts i)) (le (K.groups i))) fun j _ => ?_
  show K.see (ofWeights w) ⟨.weight, i, "mask/wide/dense*"⟩ [j] = 1 ↔ _
  unfold Menu.Parts.see; rw [split_iff]; simp; rfl
theorem read_cousins (h : Spec.Cousins w w') : read w = read w' := by
  have live (m : Menu.Mask) (k : Spec.hosted m.name.key) : m.live w = m.live w' := by unfold Menu.Mask.live; rw [h _ _ k]
  have a i := live (K.parts i) (show Spec.hosted "mask/wide/dense*" by decide +kernel); have b i := live (K.groups i) (show Spec.hosted "mask/wide/dense_groups*" by decide +kernel)
  have s i k (u : Spec.hosted (keyOf k)) : K.seen w i k = K.seen w' i k := funext fun l => by
    by_cases c : k = "mask/wide/dense*"
    · rw [c]; show K.see (ofWeights w) ⟨.weight, i, "mask/wide/dense*"⟩ l = K.see (ofWeights w') ⟨.weight, i, "mask/wide/dense*"⟩ l
      unfold Menu.Parts.see; rw [split_iff, if_pos (decide_eq_true rfl), if_pos (decide_eq_true rfl)]; exact if_congr (by rw [show (ofWeights w).weights = w from rfl, a, b]; rfl) rfl rfl
    rw [seen_is _ _ _ c, seen_is _ _ _ c, h _ _ u, Menu.Parts.place, Menu.Parts.place, a, b]
  have d : depth w = depth w' := by unfold depth; simp only [h _ Menu.skips (by decide +kernel)]
  unfold read readAs endsOf; rw [d, show Menu.width w = Menu.width w' from live _ (by decide +kernel), h 0 "head/unused" (by decide +kernel), h 0 "embedding/lines" (by decide +kernel), h 0 "head/lines" (by decide +kernel), h 0 "model/gain" (by decide +kernel)]
  have lv (m : Menu.Mask) k (e : m.name.key = k) (u : Spec.hosted (keyOf k) := by decide +kernel) : m.live (K.seen w) = m.live (K.seen w') := by unfold Menu.Mask.live; rw [e, s _ _ u]
  have sh i : shape i (K.seen w) = shape i (K.seen w') := by
    unfold shape; rw [lv Menu.wide _ rfl, lv groupMask _ rfl, lv headMask _ rfl, lv expertMask _ rfl, lv (denseMask i) "mask/wide/dense*" rfl, lv (chosenMask i) "mask/wide/chosen*" rfl]
  have r i : reach (K.seen w i) = reach (K.seen w' i) := by unfold reach; rw [s _ _ (by decide +kernel)]
  rw [s 0 "words/last" (by decide +kernel)]; refine congrArg₂ _ ?_ (List.map_congr_left fun i _ => ?_) <;> [skip; (rw [sh]; generalize shape _ _ = Z)] <;>
  simp (disch := decide +kernel) only [attentionOf, tiledOf, routerOf, normOf, coded3, firstOf, outOf, headScale, outScale, rope, r, into, outward, scales, acts, Broad.lit, Ints.word, String.reduceAppend, apply_ite (K.seen w 0), apply_ite (K.seen w' 0), s]
  rfl
theorem read_twins (h : Twins w w') : read w = read w' := read_cousins h.cousins
theorem rows_eq (b : Depth.broad) : (if Depth.context ≤ 1024 then 1024 else 8192) = 32 * Reach.spans := by
  have : Reach.long ↔ 1024 < Depth.context := by obtain ⟨_ | _ | _ | _⟩ := P <;> first | exact decide_eq_true_iff | cases b
  rcases rows_are with q | q <;> rw [q.1] <;> simpa [q.2.2] using this
theorem rows_up (b : Depth.broad) (k : Depth.context = 1024 ∨ Depth.context = 8191) : 32 * ((Depth.context + 31) / 32) = 32 * Reach.spans := by rw [← rows_eq b]; rcases k with k | k <;> rw [k] <;> rfl
variable (c : suited D B) (b : Depth.broad)
include c b
theorem served : Served ∧ Menu.parted K family B := have g := (of_decide_eq_true c).2.2.2.2.2.2.2.2 b; ⟨⟨⟨B, g.2.1⟩, g.2.2.1⟩, g.1⟩
theorem own (T : broad.Tidy w) (f : broad.Format w) : Own (K.seen w) := have ⟨_, g⟩ := served c b; own_of (Menu.tidy_seen g T) f
theorem tables_of (T : broad.Tidy w) (f : broad.Format w) : ∀ t < 32 * Reach.spans, ∀ a < 2, ∀ y < 2, ∀ x < 64, IsSigned 14 (w 0 "wide/words/cos" [t, a, y, x]) ∧ IsSigned 14 (w 0 "wide/words/sin" [t, a, y, x]) := fun t ht a ha y hy x hx => by
  obtain ⟨u, v, -⟩ := (own c b T f 0 (Nat.zero_le _)).2.1
  spelt [Allow.ClassKind.positions_eq, seen_own w 0 "words/cos" (by decide +kernel), seen_own w 0 "words/sin" (by decide +kernel)] at u v
  exact ⟨u t ht a ha y hy x hx, v t ht a ha y hy x hx⟩
/-- The family's half of Tabled. -/
theorem tablesSmall (T : broad.Tidy w) (f : broad.Format w) : ∀ t < 32 * Reach.spans, ∀ x < 64, ∀ a < 2, ∀ y < 2, Menu.Small (2 ^ 13) (w 0 "wide/words/cos" [t, a, y, x], w 0 "wide/words/sin" [t, a, y, x]) := fun t ht x hx a ha y hy => by
  have := tables_of c b T f t ht a ha y hy x hx; unfold IsSigned at this; exact ⟨abs_le.2 (by omega), abs_le.2 (by omega)⟩
theorem off : Menu.Off broad .wide := fun w small h T => have ⟨_, g⟩ := served c b; (wide_format g T small).2 fun i hi => by
  have lt : i < 256 := by have := Menu.layers_le; omega
  have z k (n : k ≠ "mask/wide/dense*" ∧ Menu.ownerOf (keyOf k) = .wide) l : K.seen w i k l = 0 := by
    rw [seen_is _ _ _ n.1, h i _ ((Menu.owner_low lt _).trans n.2)]; split; exacts [rfl, ite_self _]
  split_ands; swap; split
  all_goals spelt [Four, Conditions.Wide.Layer.AllowedStart, Conditions.Wide.Layer.Allowed, Conditions.Wide.LayerInRange, Conditions.NeuronsInRange, IsSingle]; simp (disch := decide +kernel) only [z]; simp
/-- **Weights of the family wide in a class's format hold a network in range.** -/
theorem bounds_of_format (F : (Menu.model (nearby D) ⟨8, 1, 32, false⟩).Format w) (up : family.on 0 w "family" = 1) (short : Depth.context = 1024 ∨ Depth.context = 8191) : InBounds (read w) := by
  obtain ⟨y, f, low⟩ : Depth.parted ∧ Depth.fixed ∧ Depth.least = 1024 := by obtain ⟨_ | _ | _ | _⟩ := P <;> first | exact ⟨rfl, rfl, rfl⟩ | cases b
  have m := (Menu.mem_nearby (D := D)).2 (.inl ⟨y, .inr (.inr ⟨b, rfl⟩)⟩); have p := Menu.plain_nearby c y; obtain ⟨G, C⟩ := Menu.chosen p.ok F.1.1
  obtain rfl : broad = G := (C.others _ m).resolve_right fun z => one_ne_zero (up.symm.trans z)
  have A := (common_of p F C).1; have g := (served c b).2; have T := Menu.tidy_seen g (C.tidy _ m); have deep := Menu.deep_seen g C.deep; have O := own c b (C.tidy _ m) (F.1.2 _ m)
  have tab := tables_of c b (C.tidy _ m) (F.1.2 _ m); have tiny := tablesSmall c b (C.tidy _ m) (F.1.2 _ m); have part := dense_live (w := w)
  have rows := rows_up b short
  have E := A.endsFit (x := ((endsOf w (K.seen w)).embedding ·)) (y := ((endsOf w (K.seen w)).head ·)) (u := (endsOf w (K.seen w)).unused) fun v hv => ⟨fun x hx => if_pos ⟨hv, hx.trans_le (Menu.width_le w)⟩,
    fun j (hj : j < 1) x _ => by rw [Nat.lt_one_iff.1 hj]; rfl, decide_eq_true_iff.trans (by have := (A.ends.2.2.2.2.2.1 v hv).1; rw [Set.mem_Icc] at this; omega)⟩
  rw [show broad.squares.val _ _ = _ from (Menu.squares_are D (C.tidy _ m).width.1).2.2, show broad.head.length * Menu.width w = Menu.width w from one_mul _] at E
  obtain ⟨turns, far⟩ : (∀ a < 2, ∀ y < 2, ∀ x < 64, Conditions.TurnsEvenly w "wide/words/" [a, y, x] (32 * Reach.spans)) ∧ ∀ i < layers, Menu.Window Menu.shortest Reach.spans (w (i + 1) "wide/words/far" [·, ·]) := by
    obtain ⟨W, ⟨s, -⟩, rfl, k⟩ := F.1.1; have k := (positions_iff f).1 (k.of_all (.tail _ (List.mem_append_right _ (.head _))))
    exact ⟨fun a ha y hy x hx => (evenly_iff _ "wide/" _ _).2 (chain_of (h := "wide/") (l := [a, y, x]) (k.2.1 (.inl b)) (by simp [Broad.angles, Wide.yA, Llama.cA]) (by simp; omega) fun t m => tiny t m x hx a ha y hy),
      fun i hi => Menu.windowed_ok (shortest_ok f) s (k.2.2 b i hi)⟩
  have fit a ha y hy x hx := Menu.fits_of (h := "wide/") (turns a ha y hy x hx) fun t m => tab t m a ha y hy x hx
  have s i k (n : Still k := by decide +kernel) := (seen_own w i k n).symm; have ω := Menu.number_seen g (w := w) (.head _); have η := Menu.number_seen g (w := w) (.tail _ (.head _))
  have s := fun i => And.intro (s i "words/cos") <| And.intro (s i "words/sin") <| And.intro (s i "words/within_cos") <| And.intro (s i "words/within_sin") <| And.intro (s i "words/span_cos") (s i "words/far")
  simp only [Menu.LaysTurn, Menu.Lays, Menu.pairOf, String.reduceAppend] at fit s ω η; simp only [s] at fit far
  have wide : Menu.width (K.seen w) = Menu.width w := Menu.width_seen g
  rw [← ω, ← η] at E; unfold read; set v := K.seen w
  have d i : (shape i v).c + 1 = Menu.width w := (Nat.sub_add_cancel T.width.2).trans wide
  have lead i (hi : i ≤ depth w) : family.on i v (family.lead i) = 1 := (deep.2 i (hi.trans deep.1)).trans (if_pos hi)
  have need i (hi : i < depth w) := T.needs i (hi.trans_le deep.1)
  have mask := T.masks 0 (Nat.zero_le _); have z i := shape_ok i v
  have two : 2 ∣ headMask.live v := (mask _ (.head _)).1
  have eight : 8 ∣ expertMask.live v := (mask _ (.tail _ (.tail _ (.head _)))).1
  have some : 0 < headMask.live v := need 0 A.deep.1 ("block", _) (.tail _ (.head _)) (lead 1 A.deep.1)
  obtain ⟨four, ⟨-, -, roots, -⟩, -, start⟩ := O 0 (Nat.zero_le _); obtain ⟨one, turn, norm, floor⟩ := start (lead 0 (Nat.zero_le _))
  spelt [Allow.ClassKind.positions_eq, d] at roots one turn
  simp only [InBounds, readAs, List.forall_mem_map, List.mem_range, show (endsOf w v).context = Depth.context from rfl, rows]
  refine ⟨@heads (shape 0 v), @experts (shape 0 v), (shape 0 v).r + 1, (rope (v 0) ·.toNat), _, _, ⟨?_, ?_, ?_, mem_Icc.2 (by have := (z 0).2.2.1; omega), fun e => A.deep.1.ne' (List.range_eq_nil.1 (List.map_eq_nil_iff.1 e)), fun a y hy x hx => (fit _ a.toNat_lt y hy x hx).1⟩,
    ⟨E.2.1, E.1, takes_of four norm floor⟩, fun i hi => ⟨_, _, rfl, ⟨rfl, rfl, rfl, fun R k => ?_⟩, ?_⟩⟩
  · obtain ⟨k, hk, u⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero); have := (O 0 (Nat.zero_le _)).2.1.2.2.2 [k] (.cons (by have := mem_range.1 hk; have := Menu.width_le w; omega) .nil)
    exact (List.findIdx_lt_length_of_exists ⟨k, List.mem_range.2 (mem_range.1 hk), decide_eq_true (by spelt [] at this; omega)⟩).trans_eq List.length_range
  · have := (z 0).2.2.2.1; have : (shape 0 v).p = headMask.live v - 1 := rfl; unfold heads; rw [mem_Icc]; omega
  · have := (z 0).2.2.2.2.1; have : (shape 0 v).e = expertMask.live v - 1 := rfl; unfold experts; rw [mem_Icc]; split <;> omega
  · simp only [attentionOf, Option.mem_def] at k; split_ifs at k <;> cases k; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  let _ := shape (i + 1) v; have lt := hi.trans_le deep.1
  obtain ⟨four, R, -, block, ex⟩ := O (i + 1) lt; obtain ⟨Fs, At, Ne, Le⟩ := block (lead _ hi); obtain ⟨-, -, k1, -, k2⟩ := kind (W := ofWeights v) T lt i.succ_ne_zero
  have r k n (j : (k, n) ∈ _ := by simp) := (R.1 (k, n) j).1.1; obtain ⟨n, le, win⟩ := far i lt
  rw [show (endsOf w v).d_model = _ from (d (i + 1)).symm]
  refine ⟨_, _, ?_, attention_of (z _) R ⟨fun a ha y hy x hx t ht _ => ((fit a ha y hy x hx).2.2.2.2 t ht).symm, n, (shortest_ok f).1.trans_le le, win⟩ (by rw [reach_eq win]; unfold Menu.shortest at le; have := rows_are; omega) turn (fun a ha => (roots a ha).1) Fs At Le,
    tiled_of (z _) R ?_ (fun u => ?_) four rfl (k1.elim (·.ge) (zero_le_one.trans_eq ·.symm)) (Fs _ (by simp)) Ne Le ex⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg ((k2 "o" (by simp)).elim (·.ge) (zero_le_one.trans_eq ·.symm)) (r "aside" 22)) (r "second_o_line" 16)) (mul_nonneg (r "heads_root" 8) (r "peak" 22))
  · have : 0 < (denseMask (i + 1)).live v := need i hi ("block", _) (.tail _ (.tail _ (.head _))) (lead _ hi)
    obtain ⟨e, x, y⟩ := part (i + 1); have q := Nat.pos_iff_ne_zero.1 (e ▸ this)
    exact ⟨_, mem_Icc.2 ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul q), x⟩, _, mem_Icc.2 ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul q), y⟩, (Nat.sub_add_cancel this).trans e⟩
  have : 0 < expertMask.live v := u.elim (fun (x : expertMask.live v - 1 ≠ 0) => by omega) (need i hi ("experts", _) (List.mem_append_right _ (.head _)))
  exact (Nat.sub_add_cancel this).symm ▸ eight
omit c in
/-- The same on the line-up's format, for any batch. -/
theorem inBounds {X B' q} (c : Menu.checked D B) (F : (Says.Menu.classed (Menu.families D) X B' q).Format w) (up : family.on 0 w "family" = 1) (short : Depth.context = 1024 ∨ Depth.context = 8191) : InBounds (read w) :=
  bounds_of_format (Menu.checked.suited c) b (Menu.families_near (D := D) (Menu.checked.near c) ▸ ⟨F.1.1, F.2⟩) up short
end KL.Eval.General
