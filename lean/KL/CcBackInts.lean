-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcBackInts.lean: weights that hold a member of an int_transformer family meet its lines. -/
import KL.CcBackHost
import KL.CcViewInts
import KL.MemberIntsBounds
import KL.BudgetRead
namespace KL.Menu.Views.Ints
attribute [-instance] Spec.Reach.short Depth.plain
attribute [local instance] Menu.Depth.reach
attribute [local irreducible] Mask.live
open Finset Spec Narrow Eval Eval.Int Eval.Transformer Levers
open Dsl (Value)
open Sized (queryMask headMask denseMask groupMask expertMask)
theorem canonical {x f : ℤ} (h : ∃ a, a * (1 + x) = 96) (e : x = f) : let y := 96 / (1 + f); 0 < y → y ∣ 96 → f = 96 / y - 1 := by
  obtain ⟨a, h⟩ := h; subst e; have z : 96 / (1 + x) = a := Int.ediv_eq_of_eq_mul_left (by rintro z; simp [z] at h) h.symm
  intro y p _; rw [show y = a from z] at p ⊢; rw [Int.ediv_eq_of_eq_mul_right p.ne' h.symm]; ring
variable [Depth] {D : Llama.Dial} {w v : Tensors} {X : Scope} {σ : String → Value} {o : Value}
local notation "Sh" => Narrow.Shows (tools D) w X σ
theorem tensor_shows {S : Spot} {p x key shape f t} (z : t = .array shape f) (a : spotAt (kit D) p = some S) (k : S.keys = [key] ∧ S.dealt = false ∧ S.limbs = false) (first : First w σ o S x) (L : ∀ m ∈ S.masks, Kept w m) (e : shapeOf S (real w) = shape)
    (h : ∀ T, List.Forall₂ (· < ·) T shape → f T = w S.layer key (index S (spread (S.axes.map (·.map (real w))) T))) : Sh o (pinned (kit D) p (some x)) t :=
  array_shows a L (covers ⟨k.1, k.2.1⟩) (z.trans (e ▸ array_congr (e ▸ h))) first nofun (by simp [k]) k.2.2
abbrev Low (w : Tensors) : Prop := ∀ j ≤ layers, ∀ q ∈ Sized.singles j, 48 < q.2 → 0 ≤ w j ("ints/" ++ q.1 ++ "/low") [0] ∧ w j ("ints/" ++ q.1 ++ "/low") [0] < 2 ^ 48
theorem low_of (f : (Menu.ints D).Format w) : Low w := fun j hj q u big => by
  obtain ⟨V, b, e, H⟩ : Sized.family.Format ((intsParts D).seen w) := f
  have h : (Sized.told j q).Hold V := (H.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hj))))).of_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem u)))
  unfold Sized.told at h; dsimp only at h; rw [if_neg big.not_ge] at h
  have a : 0 ≤ V.weights j ("ints/" ++ (q.1 ++ "/low")) [0] ∧ V.weights j ("ints/" ++ (q.1 ++ "/low")) [0] ≤ 2 ^ 48 - 1 := (h _ ok_zero).within _ (.head _)
  have all : ∀ x ∈ Sized.singles 1, kept (intsParts D) .weight ("ints/" ++ x.1 ++ "/low") := by simp [Sized.singles, kept, Parts.key, Parts.spot, Parts.split, intsParts, Family.placing, Menu.grouped, List.lookup]
  rw [e, ← String.append_assoc, show (intsParts D).seen w j ("ints/" ++ q.1 ++ "/low") = w j ("ints/" ++ q.1 ++ "/low") from kept.see (W := ofWeights w) (all q (by unfold Sized.singles at u ⊢; split at u; exacts [List.mem_append_left _ (by simpa using u), u])) j] at a; omega
variable (K : Known w v) (low : Low w) {i : ℕ} (hi : i < layers)
include K
include low in
theorem single_shows {j key bits} (hj : j ≤ layers) (u : (key, bits) ∈ Sized.singles j) (a : spotAt (kit D) (at' j key) = some (oneWord j ("ints/" ++ key) bits) := by with_unfolding_all rfl) :
    Sh o (pinned (kit D) (at' j key)) (.int (KL.Ints.word (v j) ("words/" ++ key))) := one_shows a (by have e := K.one j hj _ u; have l := low j hj _ u; dsimp only at e l; split_ifs at e ⊢ <;> omega)
theorem rope_shows {context period} (e : period = orNone nat ((sharedOf v).rope context).period) (homes : ∀ x h, X.roles.lookup x = some (.home h) → h ∈ ["angles", "heats"]) : Sh o (rope (kit D) period) ((sharedOf v).rope context).written := by
  refine .once (fun x h r n z => absurd z ((by decide +kernel : ∀ h ∈ ["angles", "heats"], h ≠ "angles" → h.toList.dropLast ≠ "angles".toList.dropLast) h (homes x h r) n))
    (node_shows (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, e ▸ .atom⟩ .nil))))))) <;> generalize Value.node "RoPE" _ = o
  · refine array_shows (f := fun T => w 0 (if T.getD 1 0 = 0 then "words/within_cos" else "words/within_sin") [1, T.getD 0 0]) (by with_unfolding_all rfl) (fun _ m => by simp [Spot.masks, Levers.masked] at m) (fun T h => ?_) ?_
    · obtain _ | @⟨a, _, _, _, x, _ | @⟨b, _, _, _, y, ⟨⟩⟩⟩ := h
      refine ⟨[a], .cons x .nil, (if b = 0 then "words/within_cos" else "words/within_sin", b), ?_, by simp [Spot.order, Spot.place, shapeOf, Levers.masked, mul_comm], rfl⟩
      obtain rfl | rfl : b = 0 ∨ b = 1 := by change b < 2 at y; omega
      all_goals simp
    refine congrArg Value.list (List.map_congr_left fun p m => ?_)
    rw [show List.map _ (List.range 64) = Eval.Transformer.listed 64 _ from rfl, get_listed (List.mem_range.1 m)]; simp only [sharedOf, K.plain "words/within_cos" (by simp), K.plain "words/within_sin" (by simp)]; rfl
  have same : (sharedOf v).amplitude = (w 0 "words/span_cos" [0, ·]) := by simp only [sharedOf, K.plain "words/span_cos" (by simp)]
  rw [same]; refine pinned_shows (by with_unfolding_all rfl) nofun fun _ s _ b a => ?_
  have key : louder s = .secret ∨ Admits σ (louder s) (.array [64] fun T => w 0 "words/span_cos" [0, T.getD 0 0]) := by
    generalize w 0 "words/span_cos" = A at a ⊢; dsimp only at a; unfold louder; split; rotate_right; · exact .inl rfl
    · split_ifs at a with z; swap; · simpa using a _ (.tail _ (.head _))
      refine .inr (isAll_array ?_); rintro _ (_ | ⟨y, ⟨⟩⟩); exact int_of_isAll a ▸ z _ (mem_range.2 y)
    split; · exact .inl rfl
    split_ifs at a; · obtain ⟨_, ⟨⟩, -⟩ := a
    obtain ⟨_, ⟨⟩, _, _, ⟨⟩, -, _, _, ⟨⟩, a, -⟩ := a; exact .inr ((vector_listed (f := (A [0, ·]))).subst a)
  obtain k | k := key; · rw [k]; rfl
  exact value_good (f := fun T => w 0 "words/span_cos" [0, T.getD 0 0]) (fun _ m => by simp [Spot.masks, Levers.masked] at m) (fun T h => by
    obtain _ | @⟨a, _, _, _, x, ⟨⟩⟩ := h; exact ⟨[a], .cons x .nil, ("words/span_cos", 0), .head _, by simp [Spot.order, Spot.place, shapeOf, Levers.masked], rfl⟩) nofun rfl (by one_mask) b (not_word k) fun _ _ _ _ _ => k
include low in
theorem outer_shows {j} (hj : j ≤ layers) : Sh o (outer (kit D) j) (outerNorm (if j = 0 then 24 else 37) (KL.Ints.word (v j) "words/outer_eps") (KL.Ints.word (v j) "words/gain")).written :=
  node_shows (.cons ⟨rfl, single_shows K low hj (bits := 90) (by simp [Sized.singles]) (by cases j <;> with_unfolding_all rfl)⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, by cases j <;> exact .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩
    (.cons ⟨rfl, single_shows K low hj (bits := 44) (by simp [Sized.singles]) (by cases j <;> with_unfolding_all rfl)⟩ .nil))))))
include hi
theorem neurons_shows {half m last own n ms} (same : raw (kit D).ints m = ms) (kept : ∀ x ∈ ms, Kept w x) (e : n = (ms.map (·.live w)).prod) (pos : 0 < n)
    (spot : ∀ key least most more, (key, least, most, more) ∈ [("times", 0, 95, []), ("counts", 0, 2 ^ 22 - 1, []), ("silu", -2 ^ 24, 2 ^ 24 - 1, [KL.Ints.three, KL.Ints.planeAxis])] → spotAt (kit D) (at' (i + 1) (half ++ key)) =
      some { layer := i + 1, keys := ["words/" ++ half ++ key], least, most, axes := Levers.masked ms :: more.map (Levers.masked [] [·]), joined := ms.length = 2 })
    (see : ∀ key ∈ ["times", "silu", "counts"], ∀ g < n, ∀ l (S : Spot) more, S.ahead = [] → S.axes = Levers.masked ms :: more → S.joined = decide (ms.length = 2) →
      v (i + 1) ("words/" ++ half ++ key) (g :: l) = w (i + 1) ("words/" ++ half ++ key) (index S (digits ((Levers.masked ms).map (real w)) g ++ l)))
    (canon : ∀ g < n, ∃ a, a * (1 + v (i + 1) ("words/" ++ half ++ "times") [g]) = 96) (first : ∀ o key least most (more : List Var), First w σ o { layer := i + 1, keys := [key], least, most, axes := Levers.masked ms :: more.map (Levers.masked [] [·]), joined := ms.length = 2 } .parts)
    (h : ∀ o, List.Forall₂ (fun (q : String × Narrow.View) (r : String × Value) => q.1 = r.1 ∧ Sh o q.2 r.2) last (Residual.fields own)) : Sh o (neurons (kit D) (i + 1) half m last) ((mlpOf (v (i + 1)) half n).written own) := by
  have size : ((Levers.masked ms).map (real w)).prod = n := by rw [e]; simp [Levers.masked, real, Function.comp_def]
  have lit {S : Spot} {more : List Var} (a : S.axes = Levers.masked ms :: more.map (Levers.masked [] [·])) : ∀ m ∈ S.masks, Kept w m := fun x u => kept x (by simpa [Spot.masks, a, Levers.masked] using u)
  unfold neurons MLP.written mlpOf; dsimp only; rw [same, Nat.mul_div_cancel_left _ (by decide)]
  refine node_shows (List.rel_append (.cons ⟨rfl, count_shows kept (e ▸ rfl) (by omega)⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, node_shows (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, ?_⟩ .nil))⟩
    (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, ?_⟩ .nil)))))))) (h _))
  · refine scaled_shows (n := n) (spot _ _ _ _ (.head _)) (lit rfl) (covers ⟨rfl, rfl⟩) (by simp [shapeOf, size]) (vector_listed.trans (array_congr fun T k => ?_)) (fun j a => canonical (canon j a) (by apply see _ (.head _) _ a <;> rfl)) (first _ _ _ _ _)
    obtain _ | ⟨a, ⟨⟩⟩ := k; exact congrArg (fun x : ℤ => 96 / (1 + x)) (by apply see _ (.head _) _ a <;> rfl)
  · refine tensor_shows cube_listed (spot _ _ _ _ (.tail _ (.tail _ (.head _)))) ⟨rfl, rfl, rfl⟩ (first _ _ _ _ _) (lit rfl) (by simp only [shapeOf, List.map, size]; rfl) fun T k => ?_
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, ⟨⟩⟩⟩⟩ := k; apply see _ (.tail _ (.head _)) _ a <;> rfl
  · refine tensor_shows vector_listed (spot _ _ _ _ (.tail _ (.head _))) ⟨rfl, rfl, rfl⟩ (first _ _ _ _ _) (lit rfl) (by simp [shapeOf, size]) fun T k => ?_
    obtain _ | ⟨a, ⟨⟩⟩ := k; apply see _ (.tail _ (.tail _ (.head _))) _ a <;> rfl
theorem dense_shows {last own} (pos : 0 < (denseMask (i + 1)).live v) (canon : ∀ g < (denseMask (i + 1)).live v, ∃ a, a * (1 + v (i + 1) ("words/" ++ "" ++ "times") [g]) = 96) (least : Least w (parts (i + 1)) (groups (i + 1))) (h : ∀ o, List.Forall₂ (fun (q : String × Narrow.View) (r : String × Value) => q.1 = r.1 ∧ Sh o q.2 r.2) last (Residual.fields own)) :
    Sh o (neurons (kit D) (i + 1) "" (denseMask (i + 1)) last) ((mlpOf (v (i + 1)) "" ((denseMask (i + 1)).live v)).written own) :=
  have same : raw (kit D).ints (denseMask (i + 1)) = [parts (i + 1), groups (i + 1)] := if_pos K.parted
  neurons_shows K hi same (by simpa using K.kept.2 i hi) (by simp [K.live.2 i hi]) pos (fun _ _ _ _ m => by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m; rw [← same]; rcases m with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> with_unfolding_all rfl)
    (fun key m g lt l S more a b c => ((K.dense key m _ g l).1 (K.live.2 i hi ▸ lt)).trans (by simp [index, Spot.vars, a, b, c, Levers.masked, real, digits, Parts.group])) canon (fun _ _ _ _ _ => least.first ⟨by simp [Spot.counted, Spot.masks, Levers.masked, List.filterMap_flatten, Function.comp_def]; with_unfolding_all rfl, rfl⟩) h
theorem routed_shows (pos : 0 < groupMask.live v) (canon : ∀ g < groupMask.live v, ∃ a, a * (1 + v (i + 1) ("words/" ++ "routed_" ++ "times") [g]) = 96) : Sh o (neurons (kit D) (i + 1) "routed_" groupMask) ((mlpOf (v (i + 1)) "routed_" (groupMask.live v)).written none) :=
  have same : raw (kit D).ints groupMask = [routed] := if_pos K.parted
  neurons_shows K hi same (by simpa using K.kept.1 routed (by simp)) (by simp [K.live.1.2.2.2]) pos (fun _ _ _ _ m => by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m; rw [← same]; rcases m with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> with_unfolding_all rfl)
    (fun key m g lt l S more a b c => ((K.dense key m _ g l).2 (K.live.1.2.2.2 ▸ lt)).trans (by simp [index, a, c, Levers.masked, digits])) canon (fun _ _ _ _ _ => .few (by simp [Spot.counted, Spot.masks, Levers.masked, List.filterMap_flatten, Function.comp_def]; with_unfolding_all rfl)) fun _ => .cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ .nil)
include low in
theorem attends_shows {context pos heat mask soft} (long : context ≤ 1024 ↔ ¬Reach.long) (q : 0 < queryMask.live w) (k : 0 < headMask.live w) : let A := attentionOf (sharedOf v) context (v (i + 1))
    (∀ o, Sh o pos (orNone (·.written) A.pos)) → (∀ o, Sh o heat (orNone (·.written) A.temperature)) → (∀ o, Sh o mask (A.mask.elim (.word "causal") fun n => .node "chunked" [("length", nat n)])) → (∀ o, Sh o soft A.softmax.written) →
    Sh o (attends (kit D) (i + 1) pos heat mask soft) A.written := by
  intro A a b c d; have x := K.kept.1 queryMask (by simp); have y := K.kept.1 headMask (by simp); have l := K.live.1
  have one {o key} (bits) (u : (key, bits) ∈ Sized.singles (i + 1)) a := single_shows (D := D) (X := X) (σ := σ) (o := o) K low hi u a
  refine node_shows (.cons ⟨rfl, count_shows (by simp [x, y]) (by simp [A, attentionOf, sharedOf, l, mul_comm]) (by simp [A, attentionOf, sharedOf, l, q, k])⟩ (.cons ⟨rfl, count_shows (by simp [y]) (by simp [A, attentionOf, sharedOf, l]) (by simp [A, attentionOf, sharedOf, l, k])⟩
    (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, a _⟩ (.cons ⟨rfl, b _⟩ (.cons ⟨rfl, c _⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩
    (.cons ⟨rfl, one 22 (by simp [Sized.singles]) (by with_unfolding_all rfl)⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, d _⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, one 22 (by simp [Sized.singles]) (by with_unfolding_all rfl)⟩
    (.cons ⟨rfl, node_shows (.cons ⟨rfl, one 90 (by simp [Sized.singles]) (by with_unfolding_all rfl)⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ .nil))))))⟩ .nil))))))))))))))))))))))))
  · refine tensor_shows matrix_listed (by with_unfolding_all rfl) ⟨rfl, rfl, rfl⟩ ((first_by (a := queryMask) (b := headMask) (by with_unfolding_all rfl)).1 (l.2.1 ▸ rfl)) (by simpa [Spot.masks, Levers.masked] using ⟨x, y⟩) (by simp [shapeOf, Levers.masked, real, sharedOf, l, mul_comm]) fun T u => ?_
    obtain _ | ⟨-, _ | ⟨-, ⟨⟩⟩⟩ := u; simp [K.plain "words/q" (by simp), at', index, spread, digits, Levers.masked, real, sharedOf, l]
  · refine tensor_shows matrix_listed (by with_unfolding_all rfl) ⟨rfl, rfl, rfl⟩ (by one_mask) (by simpa [Spot.masks, Levers.masked] using y) (by simp [shapeOf, Levers.masked, real, sharedOf, l]) fun T u => ?_
    obtain _ | ⟨-, _ | ⟨-, ⟨⟩⟩⟩ := u; simp [K.plain "words/k" (by simp), at', index, spread, digits, Levers.masked]
  · refine tensor_shows vector_listed (by with_unfolding_all rfl) ⟨rfl, rfl, rfl⟩ ((first_by (a := queryMask) (b := headMask) (by with_unfolding_all rfl)).1 (l.2.1 ▸ rfl)) (by simpa [Spot.masks, Levers.masked] using ⟨x, y⟩) (by simp [shapeOf, Levers.masked, real, sharedOf, l, mul_comm]) fun T u => ?_
    obtain _ | ⟨-, ⟨⟩⟩ := u; simp [K.plain "words/o" (by simp), at', index, spread, digits, Levers.masked, real, sharedOf, l]
  all_goals simp only [A, attentionOf, long, Reach.more]; cases Reach.long <;> exact .atom
omit K hi
theorem least {N split} (s : fulfilled D) (p : Depth.parted) (has : Depth.ints) (H : Housed D .ints (readInts · D) N split w) (h : ∀ i < depth w, let n := Dsl.Cost.dense (N.written.blocks i); split i = partsOf n ∨ Depth.budgets ≠ [] ∧ dear n) :
    ∀ i < depth w, Least w (parts (i + 1)) (groups (i + 1)) := fun i lt => by
  have e : Dsl.Cost.dense (N.written.blocks i) = (denseMask (i + 1)).live ((intsParts D).seen w) := by
    rw [← H.text]; exact (congrArg _ ((blocks_text i).trans (if_pos lt))).trans ((Transformer.text _ _ i 0 0 0).2.1.trans (Nat.mul_div_cancel_left _ (by decide)))
  have := h i lt; rw [← H.parts i lt _ (.head _), e, (known (near_suited s).1 p has (near_format s H.format.1)).live.2 i (lt.trans_le ((card_filter_le ..).trans_eq (card_range _)))] at this
  simpa only [Least, ones, Nat.div_one] using this
/-- **The lines of a member.** -/
theorem patched {d} {spec : Dsl.Spec} {lines N split family} (s : fulfilled (dialOf d)) (p : Depth.parted) (has : Depth.ints) (far : Spanned) (tidy : Narrow.tidy (tools (dialOf d)) (hosts (dialOf d)) spec.families) (made : compile (dialOf d) spec = .ok lines)
    (H : Housed (dialOf d) .ints (readInts · (dialOf d)) N split w) (least : ∀ i < depth w, let n := Dsl.Cost.dense (N.written.blocks i); split i = partsOf n ∨ Depth.budgets ≠ [] ∧ dear n) (mem : family ∈ spec.families) (is : N.Instantiates family) :
    Patched (dialOf d) lines w := by
  have h := H.format.1; have on := H.lit; have c := (near_suited s).1; have f := near_format s h; obtain ⟨G, C⟩ := chosen (of_decide_eq_true c).2.1 f.1
  have m : Menu.ints (dialOf d) ∈ nearby (dialOf d) := mem_nearby.2 (.inl ⟨p, .inl ⟨has, rfl⟩⟩)
  obtain rfl := (C.others _ m).resolve_right fun z => by cases on.symm.trans z
  have K := known c p has f; have T := C.tidy _ m; have deep := C.deep; have val i (hi : i < layers) : w (i + 1) "mask/ints/block" [0] = if i < depth w then 1 else 0 := deep.2 (i + 1) hi
  have long : Depth.context ≤ 1024 ↔ ¬Reach.long := by revert far p; unfold Spanned Depth.far Depth.parted Depth.context Depth.reach; clear * -; split <;> simp_all <;> omega
  have q := ((of_decide_eq_true c).2.2.2.2.2.2.2.1 p).1; have O := (own_of_format (of_decide_eq_true c).2.2.2.1 (tidy_seen q T) (f.2 _ m)).2.2; have seen := (deep_seen q deep).2; have low := low_of (f.2 _ m)
  have kinds i (hi : i < layers) : let x k := w (i + 1) k [0]; x "mask/ints/block" = x "mask/ints/plain" + (x "mask/ints/experts" + 0) ∧ (x "mask/ints/plain" = 0 ∨ x "mask/ints/plain" = 1) ∧ (x "mask/ints/experts" = 0 ∨ x "mask/ints/experts" = 1) :=
    have k := T.parts i hi _ (.head _); ⟨k.1, k.2 _ (.head _), k.2 _ (.tail _ (.head _))⟩
  obtain ⟨⟨scheme, -⟩, σ, a, b, -⟩ := H.admitted (fun _ => rfl) _ is; obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
  refine patched_of (who := .ints) (σ := σ) (n := depth w) tidy made has (List.mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨j.succ_pos, List.getElem?_eq_getElem lt⟩ : (_, j + 1) ∈ _) scheme ?_ H.others H.tiny
  have homes x h := role_home (H := hostOf (kit (dialOf d)) .ints) (j := j + 1) (m := spec.families[j]) (x := x) (h := h); generalize scope .. = X at homes ⊢
  replace least := Ints.least s p has H least; have F := H.format; clear H; unfold readInts at *; generalize (intsParts _).seen w = v at *; generalize dialOf d = D at *
  simp only [readAs, Eval.Transformer.listed, List.map_map, Function.comp_def, List.length_map, List.length_range] at a b
  have no (_ : True) : Shuts w "" 0 [] := nofun
  refine host_shows on val (fun i hi z => place_still fun _ => ?_) (layers_meet a fun i lt => ?_) b ?_
  · have k := kinds i hi; have y := (val i hi).trans (if_neg z); dsimp only at k
    have x : Shuts w "ints" (i + 1) ["plain", "experts"] := List.forall_mem_cons.2 ⟨show w (i + 1) "mask/ints/plain" [0] = 0 by omega, List.forall_mem_singleton.2 (show w (i + 1) "mask/ints/experts" [0] = 0 by omega)⟩
    by_cases u : Depth.far; swap; · exact .inr ⟨u, x⟩
    have := ((further_of s u h).1.1 has).split i hi; dsimp only at this
    exact .inl (List.forall_mem_append.2 ⟨x, List.forall_mem_cons.2 ⟨show w (i + 1) "mask/ints/far" [0] = 0 by omega, List.forall_mem_singleton.2 (show w (i + 1) "mask/ints/near" [0] = 0 by omega)⟩⟩)
  · have hi := lt.trans_le deep.1; have up := (val i hi).trans (if_pos lt); obtain ⟨-, ⟨-, own, other⟩, -⟩ := O i hi ((seen _ hi).trans (if_pos lt))
    have need x (y : Mask) (u : (x, y) ∈ (Menu.ints D).needs (i + 1)) := T.needs i hi _ u
    have needs : (Menu.ints D).needs (i + 1) = [wide, queryMask, headMask, parts (i + 1), groups (i + 1)].map ("block", ·) ++ [("experts", expertMask), ("experts", routed)] := by with_unfolding_all rfl
    rw [needs] at need; have pos : 0 < (denseMask (i + 1)).live v := K.live.2 i hi ▸ Nat.mul_pos (need "block" _ (by simp) up) (need "block" _ (by simp) up)
    have turns : KL.Ints.word (v (i + 1)) "words/turns" = (Views.turns (i + 1)).val w := K.one (i + 1) hi ("turns", 1) (by simp [Sized.singles]); have bit : (Views.turns (i + 1)).val w = 0 ∨ (Views.turns (i + 1)).val w = 1 := K.bit i hi
    have last o : List.Forall₂ (fun (q : String × Narrow.View) (r : String × Value) => q.1 = r.1 ∧ Narrow.Shows (tools D) w X σ o q.2 r.2) (closing (kit D) (i + 1)) (Residual.fields (some ⟨_, _⟩)) :=
      .cons ⟨rfl, single_shows K low hi (key := "keep") (bits := 22) (by simp [Sized.singles])⟩ (.cons ⟨rfl, outer_shows K low hi⟩ .nil)
    have att {pos heat mask soft} := attends_shows (D := D) (X := X) (σ := σ) (o := default) (pos := pos) (heat := heat) (mask := mask) (soft := soft) K low hi long (need "block" queryMask (by simp) up) (need "block" headMask (by simp) up)
    have by' {o} {x : Narrow.Word} {a b t} (k : x.val w = 0 ∧ Narrow.Shows (tools D) w X σ o b t ∨ x.val w = 1 ∧ Narrow.Shows (tools D) w X σ o a t) (y : Still (tools D) w True a) (z : Still (tools D) w True b) : Narrow.Shows (tools D) w X σ o (.cases [(x, a), (x.not, b)]) t :=
      k.elim (fun k => right_shows (by simp [k.1]) k.2 k.1 (.inr y)) fun k => left_shows k.1 k.2 (by simp [k.1]) (.inr z)
    have dense {o l t} := dense_shows (D := D) (X := X) (σ := σ) (o := o) (last := l) (own := t) K hi pos (fun g u => ⟨_, (own g (mem_range.2 u)).2.1.1.1⟩) (least i lt)
    refine list_shows (.cons ?_ (.cons ?_ .nil)) ⟨_, _, rfl⟩
    · unfold attention; split <;> rename_i u
      · have wide := far.1 u; have H := (further_of s u h).1.1 has; have split := H.split i hi; have apart := H.apart i hi; have warm := H.heats
        have soft o : Narrow.Shows (tools D) w X σ o (blockwise power "blocks" [("rescale_factors", .ints Reach.Int.halving.weights)]) (attentionOf (sharedOf v) Depth.context (v (i + 1))).softmax.written := by
          simp only [blockwise, u, if_true, attentionOf, if_neg wide.not_ge]; exact .atom
        have hot (z : (Views.turns (i + 1)).val w = 0) o : Narrow.Shows (tools D) w X σ o Ints.heat (orNone (·.written) (attentionOf (sharedOf v) Depth.context (v (i + 1))).temperature) := by
          have : (attentionOf (sharedOf v) Depth.context (v (i + 1))).temperature = if w 0 "model/ints/heats" [0] = 1 then some ⟨8192, 1⟩ else none := by simp [attentionOf, wide, turns, z, sharedOf, K.plain "model/ints/heats" (by simp)]
          refine this ▸ .once (fun x h r n z => absurd z ((by decide +kernel : ∀ h ∈ ["angles", "heats"], h ≠ "heats" → h.toList.dropLast ≠ "heats".toList.dropLast) h (homes x h r) n)) (by' (warm.imp (fun z => ⟨z, ?_⟩) fun z => ⟨z, ?_⟩) atom_still atom_still) <;> rw [show w 0 "model/ints/heats" [0] = _ from z] <;> exact .atom
        have seen := K.plain "mask/ints/far" (by simp) (i + 1); dsimp only at split
        by_cases z : w (i + 1) "mask/ints/far" [0] = 1
        · have t : (Views.turns (i + 1)).val w = 0 := turns ▸ K.turns i ▸ apart z
          exact left_shows z (att (by simp only [attentionOf, turns, t]; exact fun _ => .atom) (hot t) (by simp only [attentionOf, seen, z, or_true, if_true]; exact fun _ => .atom) soft) (show w (i + 1) "mask/ints/near" [0] = 0 by omega) (.inr (by still no))
        have chunk o : Narrow.Shows (tools D) w X σ o chunked ((attentionOf (sharedOf v) Depth.context (v (i + 1))).mask.elim (.word "causal") fun n => .node "chunked" [("length", nat n)]) := by simp only [attentionOf, seen, z, wide.not_ge]; exact .atom
        exact right_shows (show w (i + 1) "mask/ints/near" [0] = 1 by omega) (by' (bit.imp (fun t => ⟨t, att (by simp only [attentionOf, turns, t]; exact fun _ => .atom) (hot t) chunk soft⟩) fun t => ⟨t, att (by
          simp only [attentionOf, turns, t]; exact fun _ => rope_shows K (by simp [Shared.rope, wide.not_ge, orNone, nat]) homes) (by simp only [attentionOf, turns, t, not_true, false_and, and_false, if_false]; exact fun _ => .atom) chunk soft⟩) (by still no) (by still no))
          (show w (i + 1) "mask/ints/far" [0] = 0 by omega) (.inr (by still no))
      have near : Depth.context ≤ 8192 := le_of_not_gt fun z => u (far.2 z)
      refine att (fun _ => by' (bit.imp (fun t => ⟨t, ?_⟩) fun t => ⟨t, ?_⟩) (by still no) atom_still) (by simp only [attentionOf, near.not_gt]; exact fun _ => .atom) (by simp only [attentionOf, near]; exact fun _ => .atom) (by simp only [attentionOf, near]; exact fun _ => .atom) <;> simp only [attentionOf, turns, t]
      exacts [.atom, rope_shows K (by simp [Shared.rope, near, orNone]) homes]
    have k := kinds i hi; dsimp only at k; have e := K.plain "mask/ints/experts" (by simp) (i + 1)
    show Narrow.Shows (tools D) w X σ _ _ (FeedForward.written _); unfold FeedForward.written feedOf; dsimp only; rw [e]; split <;> rename_i z
    · exact right_shows z (node_shows (List.rel_append (.cons ⟨rfl, count_shows (by simpa using K.kept.1 expertMask (by simp)) (by simp [sharedOf, K.live.1]) (by simpa [sharedOf, K.live.1] using need "experts" expertMask (by simp) z)⟩
        (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, routed_shows K hi (K.live.1.2.2.2 ▸ need "experts" routed (by simp) z) fun g u => ⟨_, ((other g (mem_range.2 u)).2 (e ▸ z)).1.1.1⟩⟩
        (.cons ⟨rfl, dense fun _ => .cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ .nil)⟩ .nil))))))) (last _))) (show w (i + 1) "mask/ints/plain" [0] = 0 by omega) (.inr (by still no))
    · exact left_shows (show w (i + 1) "mask/ints/plain" [0] = 1 by omega) (dense last) (show w (i + 1) "mask/ints/experts" [0] = 0 by omega) (.inr (by still no))
  refine List.forall_mem_cons.2 ⟨⟨_, rfl, .atom⟩, List.forall_mem_append.2 ⟨ends_show F (K.kept.1 _ (.head _)) T.width.2 ⟨rfl, congrArg some ?_, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨_, rfl, ?_⟩, List.forall_mem_singleton.2 ⟨_, rfl, ?_⟩⟩⟩⟩
  · simp only [endsOf, usedOf, usedTokens]; split_ifs <;> rfl
  all_goals shows
  exacts [outer_shows K low (Nat.zero_le _), gain_shows]
end KL.Menu.Views.Ints
