-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatGeneral.lean: the network in tensors of the family wide runs as the class's function. -/
import KL.SeatGeneralTiles
import KL.SeatKit
namespace KL.Eval.General
open Finset KL.Broad
open Ints (word sixteenths)
open Spec
open Menu (Depth layers depth tokens broadParts families)
open Says.Menu (classed)
attribute [local instance] Menu.Depth.reach
attribute [local irreducible] Menu.Mask.live
variable [P : Depth] {D : Llama.Dial} {B : Spec.Batch} {w : Tensors}
theorem bias_is (c : fits B) (T : family.Tidy w) (f : family.Format w) (up : family.on 0 w "family" = 1) : let k := (List.range (Menu.width w / 512)).findIdx (w 0 "words/last" [·] = 1)
    k < Menu.width w / 512 ∧ ∀ x < Menu.width w, x / 512 = k ∧ 480 ≤ x % 512 ↔ w 0 "live/last" [x] = 1 := by
  obtain ⟨W, hW, rfl, h⟩ := f
  have S := shown c hW T h (Nat.zero_le _); have b := (last_is hW S (c := 0) (by omega)).2; have := (shape_ok 0 W.weights).1; have := T.width.2; have step : 512 ∣ Menu.width W.weights := T.width.1.1
  have z := (S.ties _ ok_zero).zero _ (.tail _ (.head _))
  have r (k) (hk : k < 16) : W Menu.wide.name [512 * k] = if 512 * k < Menu.width W.weights then 1 else 0 := T.width.1.2 _ (by simp [Menu.wide]; omega)
  have q : Spec.Bits (fun k => W Menu.wide.name [512 * k] * W.weights 0 "words/last" [k]) 16 := fun k hk => by simp only [r k hk]; split_ifs; exacts [by simpa using b k hk, .inl (zero_mul _)]
  simp [(val_awake _).trans up, wordAt, Spec.Ix.val] at z
  have := q.sum; replace z := zero_of_le z (by omega) (by omega)
  have most : Menu.width W.weights ≤ 8192 := Menu.width_le _
  have one {i j} (a : i < Menu.width W.weights / 512) (a' : W.weights 0 "words/last" [i] = 1) (e : j < Menu.width W.weights / 512) (e' : W.weights 0 "words/last" [j] = 1) : i = j := by_contra fun n => by
    have := sum_le_sum_of_subset_of_nonneg (s := {i, j}) (t := range 16) (f := fun k => W Menu.wide.name [512 * k] * W.weights 0 "words/last" [k]) (by simp [insert_subset_iff]; omega) fun k m _ => (q k (mem_range.1 m)).elim Eq.ge (zero_le_one.trans ·.ge)
    rw [sum_pair n, r i (by omega), r j (by omega), if_pos (by omega), if_pos (by omega), a', e'] at this; omega
  obtain ⟨k, hk, u⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ k ∈ range 16, W Menu.wide.name [512 * k] * W.weights 0 "words/last" [k] ≠ 0 by omega)
  replace hk := mem_range.1 hk; rw [r k hk] at u; split at u; swap; · exact absurd (zero_mul _) u
  have lt := List.findIdx_lt_length_of_exists (p := (W.weights 0 "words/last" [·] = 1)) (xs := List.range (Menu.width W.weights / 512)) ⟨k, List.mem_range.2 (by omega), decide_eq_true ((b k hk).resolve_left (by simpa using u))⟩
  have is := List.findIdx_getElem (w := lt); rw [List.length_range] at lt; rw [List.getElem_range, decide_eq_true_eq] at is
  refine ⟨lt, fun x hx => ?_⟩; rw [(last_is hW S (c := x) (by omega)).1]; split
  · exact ⟨fun y => y.1 ▸ is, fun y => ⟨one (by omega) y lt is, by omega⟩⟩
  · exact iff_of_false (by omega) zero_ne_one
theorem placed (c : Menu.checked D B) (b : Depth.broad) (h : (Menu.body (families D)).Format w) {i} (hi : i < layers) : let v := broadParts.seen w; Placed (v 0) (v (i + 1)) := by
  have f : Depth.fixed := by obtain ⟨_ | _ | _ | _⟩ := P <;> first | rfl | cases b
  obtain ⟨n, le, is⟩ := (Menu.line_placed c f h).2.2 b i hi
  refine ⟨fun a ha y hy x hx t ht n => ?_, n, ?_, fun d hd e he => by rw [Menu.wide_seen _ (.tail _ (.tail _ (.head _)))]; exact is d hd e he⟩; swap
  · have := of_decide_eq_true f; unfold Menu.shortest at le; rcases Reach.is with p | p <;> omega
  have m' := (Menu.both_in c f).2.2 b; have k := of_decide_eq_true c; obtain ⟨G, C⟩ := Menu.chosen k.2.1 h.1
  obtain ⟨V, hV, e', o'⟩ : family.Format (broadParts.seen w) := h.2 _ m'
  have r' := (shown (k.2.2.2.2.2.2.2.2 b).2.1 hV (e' ▸ Menu.tidy_seen (k.2.2.2.2.2.2.2.2 b).1 (C.tidy _ m')) o' (Nat.zero_le _)).ranges; rw [e'] at r'
  have key (k : String) (s : k.toList.head? = some 'w') : broadParts.key .weight k = "wide/" ++ k := if_pos ⟨rfl, by simp [Menu.Parts.shared, s]⟩
  have seen (k : String) (s : k ∈ ["words/cos", "words/sin", "words/within_cos", "words/within_sin", "words/span_cos"]) : broadParts.seen w 0 k = w 0 ("wide/" ++ k) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at s
    rcases s with rfl | rfl | rfl | rfl | rfl <;> funext l <;> exact congrArg (w 0 · l) (by simp only [Menu.Parts.name]; exact key _ (by simp))
  rw [seen _ (by simp), seen _ (by simp)] 
  obtain ⟨W, -, rfl, H⟩ := h.1
  have := Menu.turning_is (h := "wide/") (l := [a, y, x]) ((Menu.positions_parts f (H.of_all (.tail _ (List.mem_append_right _ (.head _))))).2 b).1 (by simp [Broad.angles, Wide.yA, Llama.cA]) (by simp; omega) fun t m => by
    have u := seen _ (.head _); have v := seen _ (.tail _ (.head _)); simp only [String.reduceAppend] at u v ⊢; rw [← u, ← v]
    exact ⟨(r' _ (.head _)).abs (l := [t, a, y, x]) (by simp [bytes]; omega) (by simp [bytes]), (r' _ (.tail _ (.head _))).abs (l := [t, a, y, x]) (by simp [bytes]; omega) (by simp [bytes])⟩
  simp only [RoPE.table, rope, vec_get, angles_eq, if_true, one_ne_zero, if_false]; rw [seen _ (by simp), seen _ (by simp), seen _ (by simp)]
  simp only [String.reduceAppend, List.cons_append, List.nil_append] at this ⊢
  rcases this with ⟨z, o⟩ | ⟨-, z, o⟩; exacts [by rw [if_pos z, o t ht], by rw [if_neg fun e => by simp only [Prod.mk_eq_zero] at e; rw [e.1, e.2] at z; norm_num at z, o t ht]]
open Says.Menu.Broad in
/-- **The network runs as the program of the family wide.** -/
theorem same {X B' q} (c : Menu.checked D B) (b : Depth.broad) (F : (classed (families D) X B' q).Format w) (up : family.on 0 w "family" = 1) :
    let M := classed (families D) X B' q; let v := broadParts.seen w; Same ((read w).run layers) (rules.meaning (program M w v) (numbers M w v)) (32 * Reach.spans) := by
  intro M v; set a := program M w v; set N := numbers M w v
  have f : Depth.fixed := by obtain ⟨_ | _ | _ | _⟩ := P <;> first | rfl | cases b
  have h := F.1.1; have m' := (Menu.both_in c f).2.2 b; have k := of_decide_eq_true c; obtain ⟨G, C⟩ := Menu.chosen k.2.1 h.1; have g := k.2.2.2.2.2.2.2.2 b
  obtain rfl : Menu.broad = G := (C.others _ m').resolve_right fun z => one_ne_zero (up.symm.trans z)
  have T := Menu.tidy_seen g.1 (C.tidy _ m'); have deep := Menu.deep_seen g.1 C.deep; have S := solid g.2.1 g.2.2.1 T (h.2 _ m') deep; have wide : Menu.width v = Menu.width w := Menu.width_seen g.1
  have len : a.layers.length = depth w := by simp [a, program, Says.Menu.shape]
  have at' (i) (h : i < depth w) : a.layers.getD i [] = Says.Menu.Broad.layer (shape (i + 1) v) (v (i + 1)) := Says.layer_at h
  have d (i) : (shape i v).c + 1 = Menu.width w := (Nat.sub_add_cancel T.width.2).trans wide
  have W (i) : @Wide (shape i v) (endsOf w v) (v 0) := ⟨(d i).symm, fun x hx => by
    rw [← (bias_is g.2.1 T (h.2 _ m') ((deep.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _)))).2 x (wide ▸ d i ▸ hx), wide]; exact decide_eq_true_iff⟩
  have row (i s) : (opened a N i s).toRow = (@outer (shape i v) i).row (v i) s.V := by rw [opened, across, show a.width = Menu.width v from wide.symm]; rfl
  let Opens (i : ℕ) (x : Row) (y : Ints.Row) := (x.code.get = y.code ∧ x.carry = y.carry) ∧ x.capped = decide (y.capped ≠ 0) ∧ @Good (shape 0 v) (v 0) y
  have close (i) (V : Vec ℤ) (z) {L} (k : @Closes (shape i v) (v i) i L) (hV : ∑ c ∈ range ((shape i v).c + 1), V c ^ 2 ≤ L ^ 2) :
      Opens i ((normOf (v i) "outer" true).apply 110592 (if i = 0 then 24 else 39) 4 (Menu.width w) V z) ((@outer (shape i v) i).row (v i) V) := by
    have y := @Closes.fits (shape i v) _ _ _ _ _ _ k S.1.1 hV
    have n := norm_eq (w := v i) (name := "outer") (b := true) (length := 110592) (d := Menu.width w) (V := V) (P := z) (@outer (shape i v) i) (by cases i <;> exact ⟨rfl, rfl, d _, rfl⟩)
    cases i <;> exact ⟨⟨n.1, (n.2.2 rfl).1⟩, (n.2.2 rfl).2 y.1.2, y.2⟩
  let Within (i : ℕ) (x : Row) (z : Stream) := ∃ X t, letI := shape (i + 1) v; (t < 32 * Reach.spans ∧ Good (v 0) (X t)) ∧ x.capped = false ∧ (z.V = middle (v 0) (v (i + 1)) X t ∧ z.behind = x.parallel.get) ∧ x.residual.get = middle (v 0) (v (i + 1)) X t ∧
    x.parallel.get = (fun c => Broad.lit (v (i + 1)) "o" * (word (v (i + 1)) "words/aside" * output (v 0) (v (i + 1)) X "second_o" t c)) ∧ x.code.get = Broad.inner.code (v (i + 1)) (middle (v 0) (v (i + 1)) X t)
  refine .ofBlocks (fun s x z => match s.block with | 0 => Opens s.layer x (opened a N s.layer z).toRow | _ => Within s.layer x z)
    (fun s x y => s.block = 0 → x.code.get = y.code) (fun z => N.counted && decide ((opened a N a.layers.length z).capped ≠ 0))
    ⟨rfl, by simp [read, readAs, a, program, Says.Menu.shape, Says.Menu.Broad.layer], by simp [a, program, Says.Menu.shape, Says.Menu.Broad.layer], fun e => Says.Menu.some_layer C h.1 (by rw [← len, e]; rfl)⟩ (fun x hx => ?_) (fun l t _ => ?_) (fun i j x y hx hy s z t ht A => ?_) (fun s z t A => ?_) fun i x y I p => ?_
  · simp [Says.Rules.meaning, StatementLanguage.NumberFormat.meaning, hx, show a.answerable = .marked from rfl, rules, scheme, read, readAs, endsOf, N, numbers, Says.Menu.ends, Says.endsOf]
  · show Opens 0 _ _; rw [row]
    refine close 0 ((endsOf w v).embedding (l t)) _ S.1.2 (Ints.entries_short (fun x _ => ?_) S.1.1.2.1.2)
    show |ite _ _ _| ≤ _; split_ifs with k; swap; · simp
    have : -(Menu.most : ℤ) ≤ _ ∧ _ ≤ (2 ^ 22 + 127 * 257 : ℤ) := (F.2 _ k.1).2.1 x k.2
    rw [abs_le]; unfold Menu.most at *; omega
  · have hi : i < depth w := by_contra fun n => by rw [List.getD_eq_default _ _ (len.trans_le (not_lt.1 n))] at hy; cases hy
    have R := S.2 (i + 1) hi i.succ_ne_zero; letI := shape (i + 1) v
    have e : Says.Menu.Broad.sizes a N i = shape (i + 1) v := sizes_eq (at' i hi) (by rw [across, show a.width = Menu.width v from wide.symm]; rfl) rfl
    rw [show (read w).layers.getD i [] = _ from Says.layer_at hi] at hx; rw [at' i hi] at hy ⊢
    rcases j with _ | _ | j <;> cases hx <;> cases hy
    · have y := attention_eq (X := fun r => (opened a N i (z r).1).toRow) rfl R (placed c b h (hi.trans_le C.deep.1)) (W _) ht (fun r k => (A r k).2.2) fun r k => (A r k).1
      refine ⟨fun _ => (A t le_rfl).1.1, ?_, ?_⟩
      · show Within i _ _
        refine ⟨_, t, ⟨ht, (A t le_rfl).2.2⟩, y.2.2.2, ⟨funext fun x => ?_, .trans (funext fun x => ?_) y.2.1.symm⟩, y.1, y.2.1, y.2.2.1⟩ <;> simp [Says.Rules.block, rules, mixing, middle] <;> rw [e] <;> rfl
      · simp [Says.Rules.block, rules, scheme, Says.Menu.Broad.layer, (A t le_rfl).2.1]
    obtain ⟨Y, u, G, cap, ⟨zV, zb⟩, y⟩ : Within i _ _ := A t le_rfl
    have V : (rules.block a N ⟨i, 1⟩ (pooling ((shape (i + 1) v).n + 1 + if Broad.lit (v (i + 1)) "experts" = 1 then ((shape (i + 1) v).k + 1) * ((shape (i + 1) v).r + 1) else 0) ((shape (i + 1) v).e + 1) (((shape (i + 1) v).e + 1) * ((shape (i + 1) v).r + 1))) z t).1.V = ending (v 0) (v (i + 1)) Y u :=
      funext fun x => by rw [ending, add_assoc _ (_ * plain ..), ← congrFun y.2.1 x, ← zb, ← zV]; simp [Says.Rules.block, rules, pooling, Says.Ints.block]; rw [e]; rfl
    refine ⟨nofun, ?_, ?_⟩
    · show Opens (i + 1) _ (opened a N (i + 1) _).toRow; rw [row]; erw [V]
      have := close (i + 1) (vec (Menu.width w) (ending (v 0) (v (i + 1)) Y u)) (vec (Menu.width w) fun _ => 0) R.outer (R.fits G.2 G.1).2
      have t := tiled_eq rfl R (W _) (fun on => ?_) y; · rw [d] at t; exact (congrArg (Opens (i + 1) · _) t).mpr this
      have : 8 ∣ expertMask.live v := (T.masks 0 (Nat.zero_le _) _ (by simp [family])).1
      have := (R.facts.routed on).2.1; show 8 ∣ expertMask.live v - 1 + 1; change 7 ≤ expertMask.live v - 1 at this; omega
    · simp [Says.Rules.block, rules, scheme, Says.Menu.Broad.layer, cap, len, show i = depth w - 1 ↔ i + 1 = depth w by omega, Bool.and_assoc]
  · replace A : Opens a.layers.length _ _ := A; refine ⟨?_, fun _ => A.1.1, fun x _ => ?_⟩
    · have := C.deep.1; show (!decide _ && (s t).capped) = _; rw [A.2.1, len]; refine congrArg (· && _) ?_
      rcases this.lt_or_eq with y | y <;> simp [N, numbers, y, Menu.tallied]
    · have bit := (F.2 x ‹_›).1.1 rfl
      simp only [rules, scheme, Ends.logits, maskedLogits, rows_get, Says.Ends.logit, Says.Ends.loss, show a.answerable = .marked from rfl, show a.logitGain = .scalar from rfl, reduceCtorEq, if_false, dot, vec_get, Row.value, A.1.1]
      refine congrArg Int.cast (congrArg (· / _) (congrArg₂ _ (congrArg _ (sum_congr rfl fun y k => congrArg₂ _ (if_congr ((W 0).2 y (d 0 ▸ mem_range.1 k)).symm rfl rfl) ?_)) ?_))
      · replace k : y < Menu.width w := mem_range.1 k; simp [N, numbers, Says.Menu.ends, read, readAs, endsOf, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k]
      · show 2 ^ 31 * w 0 "head/unused" [x] = if decide (w 0 "head/unused" [x] ≠ 0) then _ else _; split <;> simp_all; omega
  · exact sum_congr rfl fun c _ => by simp [rules, scheme, Row.value, I rfl, sixteenths]
end KL.Eval.General
