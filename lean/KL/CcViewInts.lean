-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcViewInts.lean: the view of int_transformer is the network that the weights hold. -/
import KL.CcViewKit
import KL.ReadInts
import KL.ReachFurther
namespace KL.Menu.Views.Ints
attribute [-instance] Spec.Reach.short Depth.plain
attribute [local instance] Menu.Depth.reach
attribute [local irreducible] Mask.live
open Finset Narrow Eval Eval.Int Levers
open Spec hiding listed
open Eval.Transformer hiding listed
local notation "listed" => Eval.Transformer.listed
local notation "vector" => Eval.Int.vector
local notation "matrix" => Eval.Int.matrix
open Dsl (Value)
open Sized (queryMask headMask denseMask groupMask expertMask)
theorem get_listed {α} {n i} {f : ℕ → α} {d} (h : i < n) : (listed n f).getD i d = f i := by simp [Eval.Transformer.listed, h]
theorem vector_listed {n f} : vector n (listed n f) = .array [n] fun T => f (T.getD 0 0) := congrArg Value.list (List.map_congr_left fun _ m => congrArg Value.int (get_listed (List.mem_range.1 m)))
theorem matrix_listed {n m} {f : ℕ → ℕ → ℤ} : matrix n m (listed n fun i => listed m (f i)) = .array [n, m] fun T => f (T.getD 0 0) (T.getD 1 0) :=
  congrArg Value.list (List.map_congr_left fun _ u => (congrArg _ (get_listed (List.mem_range.1 u))).trans vector_listed)
theorem cube_listed {n m k} {f : ℕ → ℕ → ℕ → ℤ} : (Eval.Int.along n fun g => matrix m k ((listed n fun g => listed m fun j => listed k (f g j)).getD g [])) = .array [n, m, k] fun T => f (T.getD 0 0) (T.getD 1 0) (T.getD 2 0) :=
  congrArg Value.list (List.map_congr_left fun _ u => (congrArg _ (get_listed (List.mem_range.1 u))).trans matrix_listed)
open Sized KL.Ints in
theorem told_word [Depth] {D W i q} (hW : Based D W) (h : (told i q).Hold W) (n : q.2 ≤ 96) : let x := W.weights i
    KL.Ints.word x ("words/" ++ q.1) = if q.2 ≤ 48 then x ("ints/" ++ q.1) [0] else x ("ints/" ++ q.1 ++ "/low") [0] + 2 ^ 48 * x ("ints/" ++ q.1 ++ "/high") [0] := by
  dsimp only; split; · exact (told_raw hW h ‹_›).1
  unfold told at h; dsimp only at h; rw [if_neg ‹_›] at h; simp only [String.append_assoc]
  have a : 0 ≤ W.weights i ("ints/" ++ (q.1 ++ "/low")) [0] ∧ W.weights i ("ints/" ++ (q.1 ++ "/low")) [0] ≤ 2 ^ 48 - 1 := (h _ ok_zero).within _ (.head _)
  have b : 0 ≤ W.weights i ("ints/" ++ (q.1 ++ "/high")) [0] ∧ W.weights i ("ints/" ++ (q.1 ++ "/high")) [0] ≤ 2 ^ (q.2 - 48) - 1 := (h _ ok_zero).within _ (.tail _ (.head _))
  have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) (show q.2 - 48 ≤ 48 by omega)
  rw [KL.Ints.word, sum_congr rfl (g := fun k => if k = 0 then W.weights i ("ints/" ++ (q.1 ++ "/low")) [0] + 2 ^ 48 * W.weights i ("ints/" ++ (q.1 ++ "/high")) [0] else 0) fun k m => ?_]; · simp
  have z := (h _ (ok_zero.update (v := eight) (Nat.le_of_lt_succ (mem_range.1 m)))).zero _ (.head _)
  refine eq_of_small ?_ (hW.small ..) (by split_ifs <;> rw [abs_le] <;> omega)
  simpa [weight, is, Sized.raw, Menu.word, Nemotron.each, World.weights, pow2] using z
variable [Depth] {D : Llama.Dial} {w v : Tensors} {held : String → Value}
local notation "Has" => Narrow.Is (levers D) w held
theorem tensor_is {S : Spot} {p x key shape f t} (z : t = .array shape f) (a : spotAt (kit D) p = some S) (k : S.keys = [key] ∧ S.dealt = false ∧ S.limbs = false) (L : Lit w S) (e : shapeOf S (real w) = shape)
    (h : ∀ T, List.Forall₂ (· < ·) T shape → f T = w S.layer key (index S (spread (S.axes.map (·.map (real w))) T))) (c : Numeric t := by exact fun _ => .inr nofun) : Has (pinned (kit D) p x) t :=
  array_is a (fun _ => ⟨L, covers ⟨k.1, k.2.1⟩, z.trans (e ▸ array_congr (e ▸ h))⟩) k.2.2 c
def routed : Mask := ⟨0, "mask/routed0", ⟨63, 16⟩, 1⟩
abbrev parts (i : ℕ) : Mask := ⟨i, "mask/dense", Parts.part, 1⟩
abbrev groups (i : ℕ) : Mask := ⟨i, "mask/dense_groups", Parts.group, 1⟩
abbrev plainKeys : List String := ["words/q", "words/k", "words/o", "words/within_cos", "words/within_sin", "words/span_cos", "mask/ints/far", "mask/ints/experts", "model/ints/heats"]
/-- How the family sees the words. -/
structure Known (w v : Tensors) : Prop where
  parted : Depth.parted
  kept : (∀ m ∈ [wide, queryMask, headMask, expertMask, routed], Kept w m) ∧ ∀ i < layers, Kept w (parts (i + 1)) ∧ Kept w (groups (i + 1))
  live : (queryMask.live v = queryMask.live w ∧ headMask.live v = headMask.live w ∧ expertMask.live v = expertMask.live w ∧ groupMask.live v = routed.live w) ∧
    ∀ i < layers, (denseMask (i + 1)).live v = (parts (i + 1)).live w * (groups (i + 1)).live w
  plain : ∀ k ∈ plainKeys, ∀ i, v i k = w i k
  dense : ∀ k ∈ ["times", "silu", "counts"], ∀ i g l, let G := (groups i).live w; (g < (parts i).live w * G → v i ("words/" ++ "" ++ k) (g :: l) = w i ("words/" ++ "" ++ k) ((64 * (g / G) + g % G) :: l)) ∧
    (g < routed.live w → v i ("words/" ++ "routed_" ++ k) (g :: l) = w i ("words/" ++ "routed_" ++ k) (g :: l))
  one : ∀ i ≤ layers, ∀ q ∈ Sized.singles i, KL.Ints.word (v i) ("words/" ++ q.1) = if q.2 ≤ 48 then w i ("ints/" ++ q.1) [0] else w i ("ints/" ++ q.1 ++ "/low") [0] + 2 ^ 48 * w i ("ints/" ++ q.1 ++ "/high") [0]
  turns : ∀ i, KL.Ints.word (w (i + 1)) "words/turns" = KL.Ints.word (v (i + 1)) "words/turns"
  bit : ∀ i < layers, w (i + 1) "ints/turns" [0] = 0 ∨ w (i + 1) "ints/turns" [0] = 1
theorem known {B} (c : suited D B) (p : Depth.parted) (has : Depth.ints) (f : (body (nearby D)).Format w) : Known w ((intsParts D).seen w) := by
  have k := of_decide_eq_true c; have q := (k.2.2.2.2.2.2.2.1 p).1; have m : Menu.ints D ∈ nearby D := mem_nearby.2 (.inl ⟨p, .inl ⟨has, rfl⟩⟩)
  have at' {i x} (hi : i ≤ layers) (u : x ∈ (Menu.ints D).masks i) : Kept w x := kept_of k.2.1 f.1 (.tail _ (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨_, m, u⟩⟩)))
  have zero : (Menu.ints D).masks 0 = [queryMask, headMask, routed, expertMask] := by with_unfolding_all rfl
  have live {i x} (hi : i ≤ layers) (u : x ∈ Sized.family.masks i) := live_parts (w := w) (((of_decide_eq_true q).2.2 i hi).1.1 x u)
  have plain {x} (u : kept (intsParts D) .weight x) (i) : (intsParts D).seen w i x = w i x := kept.see (W := ofWeights w) u i
  obtain ⟨V, b, e, H⟩ : Sized.family.Format ((intsParts D).seen w) := f.2 _ m
  have told' {i x} (hi : i ≤ layers) (u : x ∈ Sized.singles i) : (Sized.told i x).Hold V := (H.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi))))).of_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem u)))
  have all : ∀ x ∈ Sized.singles 1, x.2 ≤ 96 ∧ ∀ y ∈ ["ints/" ++ x.1, "ints/" ++ x.1 ++ "/low", "ints/" ++ x.1 ++ "/high"], kept (intsParts D) .weight y := by
    simp [Sized.singles, kept, Parts.key, Parts.spot, Parts.split, intsParts, Family.placing, Menu.grouped, List.lookup]
  refine ⟨p, ⟨List.forall_mem_cons.2 ⟨kept_of k.2.1 f.1 (.head _), fun x u => at' (Nat.zero_le _) (by rw [zero]; simp at u ⊢; tauto)⟩, fun i hi => ⟨at' hi (.head _), at' hi (.tail _ (.head _))⟩⟩,
    ⟨⟨(live (Nat.zero_le _) (.head _)).trans (mul_one _), (live (Nat.zero_le _) (.tail _ (.head _))).trans (mul_one _), (live (Nat.zero_le _) (.tail _ (.tail _ (.tail _ (.head _))))).trans (mul_one _),
      (live (Nat.zero_le _) (.tail _ (.tail _ (.head _)))).trans (mul_one _)⟩, fun i hi => (live hi (.head _)).trans (congrArg _ (mul_one _))⟩, fun x u => plain ?_, fun x u i g l => ⟨fun lt => ?_, fun lt => ?_⟩, fun i hi x u => ?_, fun _ => rfl, fun i hi => ?_⟩
  · revert x; simp [kept, Parts.key, Parts.spot, Parts.split, intsParts, Family.placing, Menu.grouped, List.lookup]
  · have a : (parts i).live w ≤ 4 := KL.Super.Hybrid.live_le _; have b : (groups i).live w ≤ 64 := KL.Super.Hybrid.live_le _; have := Nat.mul_le_mul a b
    rw [seen_at (k := 0) (t := 255) (by revert x; simp [intsParts, Family.placing, Menu.grouped, List.lookup]), if_pos (by simp; omega)]; exact congrArg (w i _ <| · :: l) (if_pos lt)
  · have a : routed.live w ≤ 64 := KL.Super.Hybrid.live_le _
    rw [seen_at (k := 0) (t := 63) (by revert x; simp [intsParts, Family.placing, Menu.grouped, List.lookup]), if_pos (by simp; omega)]; rfl
  · have y := all x (by unfold Sized.singles at u ⊢; split at u; exacts [List.mem_append_left _ (by simpa using u), u]); simp only [List.forall_mem_cons] at y
    have := told_word b (told' hi u) y.1; dsimp only at this; rwa [e, plain y.2.1, plain y.2.2.1, plain y.2.2.2.1] at this
  · have := (told_raw b (told' (x := ("turns", 1)) hi (by simp [Sized.singles])) (by decide)).2; rw [e, plain ((all ("turns", 1) (by simp [Sized.singles])).2 _ (.head _))] at this
    change 0 ≤ w (i + 1) "ints/turns" [0] ∧ w (i + 1) "ints/turns" [0] < 2 at this; omega
variable (K : Known w v) {i : ℕ} (hi : i < layers)
include K
theorem single_is {j key bits} (hj : j ≤ layers) (u : (key, bits) ∈ Sized.singles j) (a : spotAt (kit D) (at' j key) = some (oneWord j ("ints/" ++ key) bits) := by with_unfolding_all rfl) :
    Has (pinned (kit D) (at' j key)) (.int (KL.Ints.word (v j) ("words/" ++ key))) := one_is a fun _ _ e => (K.one j hj _ u).trans e
theorem rope_is {context period} (e : period = orNone nat ((sharedOf v).rope context).period) (h : held "angles" = ((sharedOf v).rope context).written) :
    Has (rope (kit D) period) ((sharedOf v).rope context).written := by
  refine h ▸ .once (h ▸ node_is (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, e ▸ .atom⟩ .nil)))))))
  · refine array_is (f := fun T => w 0 (if T.getD 1 0 = 0 then "words/within_cos" else "words/within_sin") [1, T.getD 0 0]) (by with_unfolding_all rfl) fun _ => ⟨⟨fun _ m => by simp [Spot.masks, masked] at m, fun _ m => by simp at m⟩, fun T h => ?_, ?_⟩
    · obtain _ | @⟨a, _, _, _, x, _ | @⟨b, _, _, _, y, ⟨⟩⟩⟩ := h
      refine ⟨[a], .cons x .nil, (if b = 0 then "words/within_cos" else "words/within_sin", b), ?_, by simp [Spot.order, Spot.place, shapeOf, masked, mul_comm], rfl⟩
      obtain rfl | rfl : b = 0 ∨ b = 1 := by change b < 2 at y; omega
      all_goals simp
    refine congrArg Value.list (List.map_congr_left fun p m => ?_)
    rw [show List.map _ (List.range 64) = listed 64 _ from rfl, get_listed (List.mem_range.1 m)]; simp only [sharedOf, K.plain "words/within_cos" (by simp), K.plain "words/within_sin" (by simp)]; rfl
  have same : (sharedOf v).amplitude = (w 0 "words/span_cos" [0, ·]) := by simp only [sharedOf, K.plain "words/span_cos" (by simp)]
  rw [same]; refine pinned_is (by with_unfolding_all rfl) (fun _ s _ _ _ e P σ => ?_) fun _ => .inr (by split_ifs <;> nofun)
  have := laid_of (f := fun T => w 0 "words/span_cos" [0, T.getD 0 0]) e ⟨fun _ m => by simp [Spot.masks, masked] at m, fun _ m => by simp at m⟩ P rfl fun T h => by
    obtain _ | @⟨a, _, _, _, x, ⟨⟩⟩ := h; exact ⟨[a], .cons x .nil, ("words/span_cos", 0), .head _, by simp [Spot.order, Spot.place, shapeOf, masked], rfl⟩
  generalize w 0 "words/span_cos" = A at this ⊢; clear e P; change Laid _ _ [64] _ at this
  unfold louder at this; split at this
  · obtain ⟨_, ⟨⟩, r, c⟩ | ⟨⟨⟩, -⟩ := this; rename_i a
    replace c p (h : p < 64) : A [0, p] = 2 ^ 31 * a := c [p] (.cons h .nil); have r : 2 ^ 31 ≤ 2 ^ 31 * a := r.1
    have z : ((A [0, 0] / 2 ^ 31).toNat : ℤ) = a := by rw [c 0 (by decide)]; omega
    rw [if_pos fun p m => by rw [z]; exact c p (mem_range.1 m)]; exact z ▸ isAll_int _
  · rename_i x; split at this; · obtain ⟨_, ⟨⟩, -⟩ | ⟨⟨⟩, -⟩ := this
    rename_i no
    obtain ⟨n, rfl, -, c⟩ | ⟨rfl, -⟩ := this
    · rw [if_neg fun h => no fun p m => by have := h 0 (by simp); dsimp only at this; rw [show A [0, 0] = n from c [0] (.cons (by decide) .nil)] at this; exact this]
      exact ⟨_, rfl, _, _, rfl, rfl, _, _, rfl, vector_listed ▸ isAll_array c, rfl⟩
    have at' p (h : p < 64) : ((Value.array [64] fun T => A [0, T.getD 0 0]).entry [p]).integer = A [0, p] := by simp [Value.array, Value.entry, Value.items, Value.integer, h]
    rw [if_neg fun h => no fun p m => by rw [at' p (mem_range.1 m), at' 0 (by decide)]; exact h p m]
    exact ⟨_, rfl, _, _, rfl, rfl, _, _, rfl, vector_listed ▸ admits_array, rfl⟩
  · obtain ⟨_, ⟨⟩, -⟩ | ⟨⟨⟩, -⟩ := this
theorem outer_is {j} (hj : j ≤ layers) : Has (outer (kit D) j) (outerNorm (if j = 0 then 24 else 37) (KL.Ints.word (v j) "words/outer_eps") (KL.Ints.word (v j) "words/gain")).written :=
  node_is (.cons ⟨rfl, single_is K hj (bits := 90) (by simp [Sized.singles]) (by cases j <;> with_unfolding_all rfl)⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, by cases j <;> exact .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩
    (.cons ⟨rfl, single_is K hj (bits := 44) (by simp [Sized.singles]) (by cases j <;> with_unfolding_all rfl)⟩ .nil))))))
include hi
theorem neurons_is {half m last own n ms} (same : raw (kit D).ints m = ms) (kept : ∀ x ∈ ms, Kept w x) (e : n = (ms.map (·.live w)).prod) (pos : 0 < n)
    (spot : ∀ key least most more, (key, least, most, more) ∈ [("times", 0, 95, []), ("counts", 0, 2 ^ 22 - 1, []), ("silu", -2 ^ 24, 2 ^ 24 - 1, [KL.Ints.three, KL.Ints.planeAxis])] → spotAt (kit D) (at' (i + 1) (half ++ key)) =
      some { layer := i + 1, keys := ["words/" ++ half ++ key], least, most, axes := masked ms :: more.map (masked [] [·]), joined := ms.length = 2 })
    (see : ∀ key ∈ ["times", "silu", "counts"], ∀ g < n, ∀ l (S : Spot) more, S.ahead = [] → S.axes = masked ms :: more → S.joined = decide (ms.length = 2) →
      v (i + 1) ("words/" ++ half ++ key) (g :: l) = w (i + 1) ("words/" ++ half ++ key) (index S (digits ((masked ms).map (real w)) g ++ l)))
    (h : List.Forall₂ (fun (q : String × Narrow.View) (r : String × Value) => q.1 = r.1 ∧ Has q.2 r.2) last (Residual.fields own)) : Has (neurons (kit D) (i + 1) half m last) ((mlpOf (v (i + 1)) half n).written own) := by
  have size : ((masked ms).map (real w)).prod = n := by rw [e]; simp [masked, real, Function.comp_def]
  have lit {S : Spot} {more : List Var} (a : S.axes = masked ms :: more.map (masked [] [·])) (b : S.under = []) : Lit w S := ⟨fun x u => kept x (by simpa [Spot.masks, a, masked] using u), by simp [b]⟩
  unfold neurons MLP.written mlpOf; dsimp only; rw [same, Nat.mul_div_cancel_left _ (by decide)]
  refine node_is (List.rel_append (.cons ⟨rfl, count_is kept (e ▸ rfl) (by omega)⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, node_is (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, ?_⟩ .nil))⟩
    (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, ?_⟩ .nil)))))))) h)
  · refine scaled_is (n := n) (spot _ _ _ _ (.head _)) fun _ => ⟨lit rfl rfl, covers ⟨rfl, rfl⟩, by simp [shapeOf, size], vector_listed.trans (array_congr fun T k => ?_)⟩
    obtain _ | ⟨a, ⟨⟩⟩ := k; exact congrArg (fun x : ℤ => 96 / (1 + x)) (by apply see _ (.head _) _ a <;> rfl)
  · refine tensor_is cube_listed (spot _ _ _ _ (.tail _ (.tail _ (.head _)))) ⟨rfl, rfl, rfl⟩ (lit rfl rfl) (by simp only [shapeOf, List.map, size]; rfl) fun T k => ?_
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, ⟨⟩⟩⟩⟩ := k; apply see _ (.tail _ (.head _)) _ a <;> rfl
  · refine tensor_is vector_listed (spot _ _ _ _ (.tail _ (.head _))) ⟨rfl, rfl, rfl⟩ (lit rfl rfl) (by simp [shapeOf, size]) fun T k => ?_
    obtain _ | ⟨a, ⟨⟩⟩ := k; apply see _ (.tail _ (.tail _ (.head _))) _ a <;> rfl
theorem dense_is {last own} (pos : 0 < (denseMask (i + 1)).live v) (h : List.Forall₂ (fun (q : String × Narrow.View) (r : String × Value) => q.1 = r.1 ∧ Has q.2 r.2) last (Residual.fields own)) :
    Has (neurons (kit D) (i + 1) "" (denseMask (i + 1)) last) ((mlpOf (v (i + 1)) "" ((denseMask (i + 1)).live v)).written own) :=
  have same : raw (kit D).ints (denseMask (i + 1)) = [parts (i + 1), groups (i + 1)] := if_pos K.parted
  neurons_is K hi same (by simpa using K.kept.2 i hi) (by simp [K.live.2 i hi]) pos (fun _ _ _ _ m => by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m; rw [← same]; rcases m with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> with_unfolding_all rfl)
    (fun key m g lt l S more a b c => ((K.dense key m _ g l).1 (K.live.2 i hi ▸ lt)).trans (by simp [index, Spot.vars, a, b, c, masked, real, digits, Parts.group])) h
theorem routed_is (pos : 0 < groupMask.live v) : Has (neurons (kit D) (i + 1) "routed_" groupMask) ((mlpOf (v (i + 1)) "routed_" (groupMask.live v)).written none) :=
  have same : raw (kit D).ints groupMask = [routed] := if_pos K.parted
  neurons_is K hi same (by simpa using K.kept.1 routed (by simp)) (by simp [K.live.1.2.2.2]) pos (fun _ _ _ _ m => by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m; rw [← same]; rcases m with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> with_unfolding_all rfl)
    (fun key m g lt l S more a b c => ((K.dense key m _ g l).2 (K.live.1.2.2.2 ▸ lt)).trans (by simp [index, a, c, masked, digits])) (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ .nil))
theorem attends_is {context pos heat mask soft} (long : context ≤ 1024 ↔ ¬Reach.long) (q : 0 < queryMask.live w) (k : 0 < headMask.live w) : let A := attentionOf (sharedOf v) context (v (i + 1))
    Has pos (orNone (·.written) A.pos) → Has heat (orNone (·.written) A.temperature) → Has mask (A.mask.elim (.word "causal") fun n => .node "chunked" [("length", nat n)]) → Has soft A.softmax.written →
    Has (attends (kit D) (i + 1) pos heat mask soft) A.written := by
  intro A a b c d; have x := K.kept.1 queryMask (by simp); have y := K.kept.1 headMask (by simp); have l := K.live.1
  have one {key} (bits) (u : (key, bits) ∈ Sized.singles (i + 1)) a := single_is (D := D) (held := held) K hi u a
  refine node_is (.cons ⟨rfl, count_is (by simp [x, y]) (by simp [A, attentionOf, sharedOf, l, mul_comm]) (by simp [A, attentionOf, sharedOf, l, q, k])⟩ (.cons ⟨rfl, count_is (by simp [y]) (by simp [A, attentionOf, sharedOf, l]) (by simp [A, attentionOf, sharedOf, l, k])⟩
    (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, a⟩ (.cons ⟨rfl, b⟩ (.cons ⟨rfl, c⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩
    (.cons ⟨rfl, one 22 (by simp [Sized.singles]) (by with_unfolding_all rfl)⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, d⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, one 22 (by simp [Sized.singles]) (by with_unfolding_all rfl)⟩
    (.cons ⟨rfl, node_is (.cons ⟨rfl, one 90 (by simp [Sized.singles]) (by with_unfolding_all rfl)⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ .nil))))))⟩ .nil))))))))))))))))))))))))
  · refine tensor_is matrix_listed (by with_unfolding_all rfl) ⟨rfl, rfl, rfl⟩ ⟨by simpa [Spot.masks, masked] using ⟨x, y⟩, fun _ m => by simp at m⟩ (by simp [shapeOf, masked, real, sharedOf, l, mul_comm]) fun T u => ?_
    obtain _ | ⟨-, _ | ⟨-, ⟨⟩⟩⟩ := u; simp [K.plain "words/q" (by simp), at', index, spread, digits, masked, real, sharedOf, l]
  · refine tensor_is matrix_listed (by with_unfolding_all rfl) ⟨rfl, rfl, rfl⟩ ⟨by simpa [Spot.masks, masked] using y, fun _ m => by simp at m⟩ (by simp [shapeOf, masked, real, sharedOf, l]) fun T u => ?_
    obtain _ | ⟨-, _ | ⟨-, ⟨⟩⟩⟩ := u; simp [K.plain "words/k" (by simp), at', index, spread, digits, masked]
  · refine tensor_is vector_listed (by with_unfolding_all rfl) ⟨rfl, rfl, rfl⟩ ⟨by simpa [Spot.masks, masked] using ⟨x, y⟩, fun _ m => by simp at m⟩ (by simp [shapeOf, masked, real, sharedOf, l, mul_comm]) fun T u => ?_
    obtain _ | ⟨-, ⟨⟩⟩ := u; simp [K.plain "words/o" (by simp), at', index, spread, digits, masked, real, sharedOf, l]
  all_goals simp only [A, attentionOf, long, Reach.more]; cases Reach.long <;> exact .atom
omit K hi
/-- **The network that the weights hold is what the view says.** -/
theorem hosted (s : fulfilled D) (p : Depth.parted) (h : (body (families D)).Format w) (has : Depth.ints) (on : w 0 "mask/ints/family" [0] = 1) (far : Depth.far ↔ 8192 < Depth.context) : let N := readInts w D
    ∃ held, ∃ H ∈ hosts D, H.scheme = .transformer ∧ H.ends.map (·.1) ⊆ N.ends.fields.map (·.1) ∧ H.Is (levers D) w held (N.layers.map (.list <| ·.map scheme.written)) N.ends.fields := by
  have c := (near_suited s).1; have f := near_format s h; obtain ⟨G, C⟩ := chosen (of_decide_eq_true c).2.1 f.1
  have m : Menu.ints D ∈ nearby D := mem_nearby.2 (.inl ⟨p, .inl ⟨has, rfl⟩⟩)
  obtain rfl := (C.others _ m).resolve_right fun z => by cases on.symm.trans z
  have K := known c p has f; have T := C.tidy _ m; have deep := C.deep; have val i (hi : i < layers) : w (i + 1) "mask/ints/block" [0] = if i < depth w then 1 else 0 := deep.2 (i + 1) hi
  have long : Depth.context ≤ 1024 ↔ ¬Reach.long := by revert far p; unfold Depth.far Depth.parted Depth.context Depth.reach; split <;> simp_all <;> omega
  unfold readInts; generalize (intsParts D).seen w = v at K
  let heat : Option LogPosition := if (sharedOf v).late then some ⟨8192, 1⟩ else none
  obtain ⟨held, a, b⟩ : ∃ held : String → Value, held "angles" = ((sharedOf v).rope Depth.context).written ∧ held "heats" = orNone (·.written) heat := ⟨fun x => if x = "angles" then _ else _, if_pos rfl, if_neg (by decide)⟩
  refine ⟨held, host (kit D), by simp [hosts, has], rfl, by simp [host, ends, Ends.fields], ?_⟩
  simp only [readAs, Eval.Transformer.listed, List.map_map, Function.comp_def]
  refine host_is on ⟨Says.Menu.some_layer C f.1, deep.1⟩ val (fun i lt => ?_) ?_
  · have hi := lt.trans_le deep.1; have up := (val i hi).trans (if_pos lt)
    have need x (y : Mask) (u : (x, y) ∈ (Menu.ints D).needs (i + 1)) := T.needs i hi _ u
    have needs : (Menu.ints D).needs (i + 1) = [wide, queryMask, headMask, parts (i + 1), groups (i + 1)].map ("block", ·) ++ [("experts", expertMask), ("experts", routed)] := by with_unfolding_all rfl
    rw [needs] at need; have pos : 0 < (denseMask (i + 1)).live v := K.live.2 i hi ▸ Nat.mul_pos (need "block" _ (by simp) up) (need "block" _ (by simp) up)
    have turns : KL.Ints.word (v (i + 1)) "words/turns" = (Views.turns (i + 1)).val w := K.one (i + 1) hi ("turns", 1) (by simp [Sized.singles]); have bit : (Views.turns (i + 1)).val w = 0 ∨ (Views.turns (i + 1)).val w = 1 := K.bit i hi
    have last : List.Forall₂ (fun (q : String × Narrow.View) (r : String × Value) => q.1 = r.1 ∧ Narrow.Is (levers D) w held q.2 r.2) (closing (kit D) (i + 1)) (Residual.fields (some ⟨_, _⟩)) :=
      .cons ⟨rfl, single_is K hi (key := "keep") (bits := 22) (by simp [Sized.singles])⟩ (.cons ⟨rfl, outer_is K hi⟩ .nil)
    have att {pos heat mask soft} := attends_is (D := D) (held := held) (pos := pos) (heat := heat) (mask := mask) (soft := soft) K hi long (need "block" queryMask (by simp) up) (need "block" headMask (by simp) up)
    refine list_is (.cons ?_ (.cons ?_ .nil))
    · unfold attention; split <;> rename_i u
      · have wide := far.1 u; have H := (further_of s u h).1.1 has; have split := H.split i hi; have apart := H.apart i hi; have warm := H.heats
        have soft : Narrow.Is (levers D) w held (blockwise power "blocks" [("rescale_factors", .ints Reach.Int.halving.weights)]) (attentionOf (sharedOf v) Depth.context (v (i + 1))).softmax.written := by
          simp only [blockwise, u, if_true, attentionOf, if_neg wide.not_ge]; exact .atom
        have hot (z : (Views.turns (i + 1)).val w = 0) : Narrow.Is (levers D) w held Ints.heat (orNone (·.written) (attentionOf (sharedOf v) Depth.context (v (i + 1))).temperature) := by
          have : (attentionOf (sharedOf v) Depth.context (v (i + 1))).temperature = heat := by simp [attentionOf, heat, wide, turns, z]
          rw [this, ← b]; refine .once ?_; rw [b]; simp only [heat, sharedOf, K.plain "model/ints/heats" (by simp), decide_eq_true_eq, apply_ite (orNone _)]
          exact either (⟨·, .atom⟩) fun z => ⟨by rw [not_val]; exact sub_eq_self.2 (warm.resolve_right z), .atom⟩
        have seen := K.plain "mask/ints/far" (by simp) (i + 1); dsimp only at split
        by_cases z : w (i + 1) "mask/ints/far" [0] = 1
        · have t : (Views.turns (i + 1)).val w = 0 := turns ▸ K.turns i ▸ apart z
          exact .cases (.head _) z (att (by simp only [attentionOf, turns, t]; exact .atom) (hot t) (by simp only [attentionOf, seen, z, or_true, if_true]; exact .atom) soft)
        have chunk : Narrow.Is (levers D) w held chunked ((attentionOf (sharedOf v) Depth.context (v (i + 1))).mask.elim (.word "causal") fun n => .node "chunked" [("length", nat n)]) := by simp only [attentionOf, seen, z, wide.not_ge]; exact .atom
        refine .cases (.tail _ (.head _)) (show w (i + 1) "mask/ints/near" [0] = 1 by omega) ?_
        obtain t | t := bit
        · exact .cases (.tail _ (.head _)) (by simp [t]) (att (by simp only [attentionOf, turns, t]; exact .atom) (hot t) chunk soft)
        · exact .cases (.head _) t (att (by simp only [attentionOf, turns, t]; exact rope_is K (by simp [Shared.rope, wide.not_ge, orNone, nat]) a) (by simp only [attentionOf, turns, t, not_true, false_and, and_false, if_false]; exact .atom) chunk soft)
      have near : Depth.context ≤ 8192 := le_of_not_gt fun z => u (far.2 z)
      refine att ?_ (by simp only [attentionOf, near.not_gt]; exact .atom) (by simp only [attentionOf, near]; exact .atom) (by simp only [attentionOf, near]; exact .atom)
      simp only [attentionOf, turns, decide_eq_true_eq, apply_ite (orNone _)]
      exact either (⟨·, rope_is K (by simp [Shared.rope, near, orNone]) a⟩) fun z => ⟨by rw [not_val, bit.resolve_right z]; rfl, .atom⟩
    have k := T.parts i hi _ (.head _); simp only [List.map, List.sum_cons, List.sum_nil, List.forall_mem_cons] at k
    change (w (i + 1) "mask/ints/block" [0] = w (i + 1) "mask/ints/plain" [0] + (w (i + 1) "mask/ints/experts" [0] + 0)) ∧ _ ∧ (w (i + 1) "mask/ints/experts" [0] = 0 ∨ w (i + 1) "mask/ints/experts" [0] = 1) ∧ _ at k
    show Narrow.Is (levers D) w held _ (FeedForward.written _); unfold FeedForward.written feedOf; dsimp only; rw [K.plain "mask/ints/experts" (by simp)]; split <;> rename_i z
    · refine .cases (.tail _ (.head _)) z (node_is (List.rel_append (.cons ⟨rfl, count_is (by simpa using K.kept.1 expertMask (by simp)) (by simp [sharedOf, K.live.1]) (by simpa [sharedOf, K.live.1] using need "experts" expertMask (by simp) z)⟩
        (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, routed_is K hi (K.live.1.2.2.2 ▸ need "experts" routed (by simp) z)⟩ (.cons ⟨rfl, dense_is K hi pos (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ .nil))⟩ .nil))))))) last))
    · exact .cases (.head _) (show w (i + 1) "mask/ints/plain" [0] = 1 by omega) (dense_is K hi pos last)
  simp only [Ends.fields, List.forall_mem_cons]
  refine ⟨⟨by decide, _, rfl, .atom⟩, ⟨by decide, _, rfl, .atom⟩, ⟨by decide, _, rfl, ?_⟩, ⟨by decide, _, rfl, count_is (List.forall_mem_singleton.2 (K.kept.1 _ (.head _))) (by simp [endsOf, width]) T.width.2⟩,
    ⟨by decide, _, rfl, .atom⟩, ⟨by decide, _, rfl, node_is (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, outer_is K (Nat.zero_le _)⟩ .nil))⟩,
    ⟨by decide, _, rfl, node_is (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, gain_is⟩ (.cons ⟨rfl, .atom⟩ (.cons ⟨rfl, .atom⟩ .nil)))))⟩, nofun⟩
  refine Eq.mpr (congrArg _ ?_) (used_is (u := fun t => w 0 "head/unused" [t] ≠ 0) fun _ _ => rfl)
  simp only [endsOf, usedOf, usedTokens]; split_ifs <;> rfl
end KL.Menu.Views.Ints
