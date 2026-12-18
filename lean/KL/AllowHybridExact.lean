-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowHybridExact.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowHybridAdvice
/-! The hybrid family's one-time rules, without advice: both directions, in the implementation's terms. -/
namespace KL.Super.Hybrid
open Finset Function Spec Super.Axis
open Nemotron (cell val_sums sumOver_ok Layer)
open Nemotron.Axis (limb tap home latent)
variable {W : World} {i : ℕ} {e : Env} {w : Tensors}
section
variable [Shape] [Bytes]
abbrev upWeight := one "up" [home, expert, neuron] [piece, latent]
abbrev expertList : List Weight := upWeight :: two' "latent" [latent] [d] :: (expertWeights false).filter (·.key ∉ ["up", "latent"])
structure Live (w : Tensors) (i : ℕ) : Prop where
  mamba : w i (key "state_space") [0] = 1 → Kept MambaRules.weights (w (256 + i)) ∧ MambaRules.Extra (w (256 + i))
  narrow : w i (key "narrow") [0] = 1 → Kept (MambaRules.lastWeights false) (w (256 + i)) ∧ Alike (w (256 + i)) "out"
  wide : w i (key "wide") [0] = 1 → Kept (MambaRules.lastWeights true) (w (256 + i)) ∧ Alike (w (256 + i)) "wide_out"
  attention : w i (key "attention") [0] = 1 → Kept attentionWeights (w (256 + i)) ∧ Alike (w (256 + i)) "o"
  experts : w i (key "experts") [0] = 1 → (Kept (expertWeights (lit w i "three_bytes")) (w (256 + i)) ∧ ExpertRules.Extra (w (256 + i))) ∧ Alike (w (256 + i)) "shared_down"
def layerTable (w : Tensors) (i : ℕ) : Advice := let v := w (256 + i); let t (L : List Weight) := L.flatMap (·.table v)
  t MambaRules.weights ++ (t (MambaRules.lastWeights false) ++ (t (MambaRules.lastWeights true) ++ (t attentionWeights ++ (t expertList ++ (floorTable v ++
    [upWeight.slack v [] (w i (key "two_bytes") [0] * 979 ^ 2 + w i (key "three_bytes") [0] * 845 ^ 2) 1, (two' "shared_down" [d] [shared]).slack v [shared] (196608 ^ 2 * 5376) (v "shared_down_scale"),
     (two' "latent" [latent] [d]).slack v [d] (23000 ^ 2 * 4096) fun _ => w i (key "experts") [0]])))))
def Two (w : Tensors) (i : ℕ) : Prop := w i (key "experts") [0] = 0 ∨ w i (key "experts") [0] = 1 ∧
  w i (key "two_bytes") [0] = (if lit w i "three_bytes" then 0 else 1) ∧ w i (key "three_bytes") [0] = if lit w i "three_bytes" then 1 else 0
theorem live_solved (h : ∀ x ∈ layerTable W.weights i, Spells W (256 + i) x) (L : Live W.weights i) (s : Two W.weights i) :
    ∀ q ∈ onces i, q.1 = "" ∨ W.weights i (key q.1) [0] = 1 → Solved q.2 W := by
  obtain ⟨h1, h⟩ := List.forall_mem_append.1 h; obtain ⟨h2, h⟩ := List.forall_mem_append.1 h; obtain ⟨h3, h⟩ := List.forall_mem_append.1 h
  obtain ⟨h4, h⟩ := List.forall_mem_append.1 h; obtain ⟨h5, h⟩ := List.forall_mem_append.1 h; obtain ⟨h6, h⟩ := List.forall_mem_append.1 h
  have pair {a b : Rules} (x : Solved a W) (y : Solved b W) : Solved (.all [a, b]) W := solved_all.2 (List.forall_mem_cons.2 ⟨x, List.forall_mem_singleton.2 y⟩)
  refine List.forall_mem_cons.2 ⟨fun u => ?_, List.forall_mem_cons.2 ⟨fun u => ?_, List.forall_mem_cons.2 ⟨fun u => ?_, List.forall_mem_cons.2 ⟨fun u => ?_, List.forall_mem_cons.2 ⟨fun u => ?_, List.forall_mem_singleton.2 fun _ => ?_⟩⟩⟩⟩⟩
  · have K := L.mamba (u.resolve_left (by simp)); exact pair (list_solved h1 K.1) (floor_solved h6 K.1 K.2)
  · have K := L.narrow (u.resolve_left (by simp)); exact pair (list_solved h2 K.1) (kept_solved K.2)
  · have K := L.wide (u.resolve_left (by simp)); exact pair (list_solved h3 K.1) (kept_solved K.2)
  · have K := L.attention (u.resolve_left (by simp)); exact pair (list_solved h4 K.1) (kept_solved K.2)
  · have u : W.weights i (key "experts") [0] = 1 := u.resolve_left (by simp)
    obtain ⟨⟨K, E⟩, S⟩ := L.experts u; obtain ⟨-, s2, s3⟩ := s.resolve_left (by omega)
    generalize lit W.weights i "three_bytes" = f at K s2 s3
    have up := K (one "up" [home, expert, neuron] [piece, latent] (.length (if f then 845 else 979) 1 [])) (by simp [expertWeights])
    have K' : Kept expertList (W.weights (256 + i)) := List.forall_mem_cons.2 ⟨⟨up.1, fun _ _ => trivial⟩, List.forall_mem_cons.2 ⟨⟨(K (onRow "latent" [latent] 23000) (by simp [expertWeights])).1, fun _ _ => trivial⟩, by
      rw [show (expertWeights false).filter (·.key ∉ ["up", "latent"]) = (expertWeights f).filter (·.key ∉ ["up", "latent"]) by same_terms]; exact fun q m => K q (List.mem_of_mem_filter m)⟩⟩
    refine solved_all.2 (List.forall_mem_cons.2 ⟨list_solved h5 K', List.forall_mem_cons.2 ⟨kept_solved S, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩⟩)
    · refine short_solved (by same_terms) (h _ (.head _)) (fun _ => rfl) (fun _ => rfl) (by cases f <;> simp [s2, s3]) fun l hl => ?_
      have := up.2 l hl; cases f <;> simpa [s2, s3] using this
    · refine short_solved (by same_terms) (h _ (.tail _ (.head _))) (fun _ => rfl) (fun _ => val_matrix ..) (by norm_num) ?_
      rintro _ (_ | ⟨hc, _ | _⟩); simpa [along] using E _ hc
  refine short_solved (by same_terms) (h _ (.tail _ (.tail _ (.head _)))) (fun _ => rfl) (fun _ => rfl) (by norm_num) fun l hl => ?_
  rcases s with s | ⟨s, -⟩; · simp [s]
  simpa [s] using ((L.experts s).1.1 (onRow "latent" [latent] 23000) (by simp [expertWeights])).2 l hl
theorem alike_of {key most} (h : (kept i key).Hold W) (K : (upTo' (key ++ "_keep") [eighth] most).Holds (W.weights i)) (small : most ≤ 4096 := by norm_num) : Alike (W.weights i) key := fun j hj => by
  have z := (h _ (ok_zero.update (v := eighth) (Nat.le_of_lt_succ hj))).zero _ (.head _)
  rw [kept_val, update_self] at z
  have a := K.1 [j] (.cons (Nat.le_of_lt_succ hj) .nil); have b := K.1 [0] (.cons (Nat.zero_le _) .nil); dsimp only at a b
  exact sub_eq_zero.1 (zero_of_le z (by omega) (by omega))
theorem live_of (b : Based [] W) (p : piece.top ≤ 2) (s : Two W.weights i) (h : ∀ q ∈ onces i, q.1 = "" ∨ W.weights i (key q.1) [0] = 1 → q.2.Hold W) : Live W.weights i where
  mamba u := have y := h _ (.head _) (.inr u); have K := kept_of b p (y.of_all (.head _)); ⟨K, extra_of_once K (y.of_all (.tail _ (.head _)))⟩
  narrow u := have y := h _ (.tail _ (.head _)) (.inr u); have K := kept_of b p (y.of_all (.head _)); ⟨K, alike_of (most := 256) (y.of_all (.tail _ (.head _))) (K _ (.tail _ (.head _)))⟩
  wide u := have y := h _ (.tail _ (.tail _ (.head _))) (.inr u); have K := kept_of b p (y.of_all (.head _)); ⟨K, alike_of (most := 4096) (y.of_all (.tail _ (.head _))) (K _ (.tail _ (.head _)))⟩
  attention u := have y := h _ (.tail _ (.tail _ (.tail _ (.head _)))) (.inr u); have K := kept_of b p (y.of_all (.head _)); ⟨K, alike_of (most := 256) (y.of_all (.tail _ (.head _))) (K _ (by simp [attentionWeights, cutWords]))⟩
  experts u := by
    have y := h _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.inr u)
    have K := experts_of (f := lit W.weights i "three_bytes") b p (List.forall_mem_cons.2 ⟨y, List.forall_mem_singleton.2 (h _ (by listed) (.inl rfl))⟩) (s.resolve_left (by omega))
    exact ⟨K, alike_of (most := 256) (y.of_all (.tail _ (.head _))) (K.1 _ (by simp [expertWeights, cutWords]))⟩
end
def roomList : List Range := letI := rooms; letI : Bytes := ⟨2⟩
  ((MambaRules.weights ++ MambaRules.lastWeights false ++ MambaRules.lastWeights true ++ attentionWeights ++ expertList).map (·.range)).filter (·.limbs = 0)
def withins (i : ℕ) := (@onces rooms ⟨2⟩ i).flatMap (·.2.within)
theorem weights_within : (withins i).filter (·.1.kind = .weight) = roomList.map fun r => (⟨.weight, 256 + i, r.key⟩, Nemotron.each r.axes, r.least, r.most) := by same_terms
theorem cells_within : (withins i).filter (fun q => q.1.kind ≠ .weight ∧ q.2.2 ≠ (0, 127)) = [(cell (256 + i) "floor/limbs0", Nemotron.each (limb 4 :: @MambaRules.heads rooms), 0, 1)] := by same_terms
def headless (K : Masks) : Ex → Bool | .add a _ => (K.head a).isNone | _ => true
theorem plain_rules : (@onces rooms ⟨2⟩ i).all (fun q => (under i q.1).takes q.2 && (under i q.1).takes { zero := q.2.zero } && q.2.zero.all (headless (under i q.1)) && q.2.bits.isEmpty &&
    decide (q.1 ∈ ["", "state_space", "narrow", "wide", "attention", "experts"])) = true := by same_terms
abbrev picked (w : Tensors) : ℕ := ((masks 0).getD 5 Menu.wide).live w
abbrev housed (w : Tensors) : ℕ := ((masks 0).getD 6 Menu.wide).live w
variable [Menu.Depth]
structure Exact (w : Tensors) : Prop where
  numbers : ∀ x ∈ [("start_count", 14), ("start_epsilon/low", 48), ("start_epsilon/high", 21), ("group_epsilon", 33)], 0 ≤ w 0 ("model/super/" ++ x.1) [0] ∧ w 0 ("model/super/" ++ x.1) [0] < 2 ^ x.2
  family : w 0 (key "family") [0] = 1 → w 0 ("model/super/" ++ "start_count") [0] = Menu.width w ∧ 2 ^ 20 ≤ w 0 ("model/super/" ++ "group_epsilon") [0]
  picks : picked w ≤ Menu.Depth.picks.1
  ranges : ∀ i < Menu.layers, ∀ r ∈ roomList, r.Holds (w (256 + (i + 1)))
  bytes : ∀ i < Menu.layers, ∀ j < 3, w (i + 1) "mask/bytes*" [j] = w (i + 1) (key "three_bytes") [0] + if j < 2 then w (i + 1) (key "two_bytes") [0] else 0
  few : ∀ i < Menu.layers, w (i + 1) (key "experts") [0] = 1 → picked w ≤ 8 * housed w
  live : ∀ i < Menu.layers, @Live (shapeOf w) (bytesOf w (i + 1)) w (i + 1)
def tableAt (w : Tensors) : ℕ → Advice
  | 0 => [("super/least", fun _ => w 0 (key "family") [0] * (w 0 ("model/super/" ++ "group_epsilon") [0] - 2 ^ 20)), ("super/picks", fun _ => Menu.Depth.picks.1 - picked w)]
  | i + 1 => ("super/picks", fun _ => w (i + 1) (key "experts") [0] * (8 * housed w - picked w)) :: @layerTable (shapeOf w) (bytesOf w (i + 1)) w (i + 1)
def world (w : Tensors) : World := fun n l => if n.kind = .weight then w n.layer n.key l else ((tableAt w (n.layer - 256)).lookup n.key).getD 0 l.tail / 128 ^ l.headD 0 % 128
theorem lookup_mem {x} : ∀ {T : Advice}, (T.map (·.1)).Nodup → x ∈ T → T.lookup x.1 = some x.2
  | (k, f) :: T, n, m => by
    rcases List.mem_cons.1 m with rfl | m; · simp
    have : x.1 ≠ k := fun c => (List.nodup_cons.1 n).1 (List.mem_map.2 ⟨x, m, c⟩)
    rw [List.lookup_cons, beq_false_of_ne this]; exact lookup_mem (List.nodup_cons.1 n).2 m
theorem world_spells (i) : ∀ x ∈ tableAt w i, Spells (world w) (256 + i) x := fun x m k l => by
  have n : ((tableAt w i).map (·.1)).Nodup := of_decide_eq_true (by cases i <;> as_aux_lemma => same_terms)
  simp [world, lookup_mem n m]
theorem bytes_val (e) : (((masks i).getD 9 Menu.wide).on - switch i "two_bytes" * (.tie (var (@piece ⟨2⟩)) (num 0) + .tie (var (@piece ⟨2⟩)) (num 1)) - switch i "three_bytes").val W e =
    W.weights i "mask/bytes*" [e (@piece ⟨2⟩)] - (W.weights i (key "three_bytes") [0] + if e (@piece ⟨2⟩) < 2 then W.weights i (key "two_bytes") [0] else 0) := by
  have v (k) : (switch i k).val W e = W.weights i (key k) [0] := rfl
  have m : ((masks i).getD 9 Menu.wide).on.val W e = W.weights i "mask/bytes*" [e (@piece ⟨2⟩)] := by simp [masks, Menu.Mask.on, Menu.Mask.name, World.weights]
  simp only [Ex.val_sub, Ex.val_mul, v, m]
  obtain h | h | h : e (@piece ⟨2⟩) = 0 ∨ e (@piece ⟨2⟩) = 1 ∨ e (@piece ⟨2⟩) ≠ 0 ∧ e (@piece ⟨2⟩) ≠ 1 ∧ ¬e (@piece ⟨2⟩) < 2 := by omega
  all_goals simp only [h, if_false]; simp [h]; try ring
variable (T : Hybrid.family.Tidy w)
include T
theorem two (hi : i < Menu.layers) : Two w (i + 1) := by
  have s := switches T hi; simp only [Two, lit, decide_eq_true_eq, List.forall_mem_cons] at s ⊢; omega
theorem counts_val (hw : W.weights = w) (e) : (entries 0).val W e = Menu.width w ∧ (entries 5).val W e = picked w ∧ (entries 6).val W e = housed w := by
  subst hw; have R := runs (i := 0) T Menu.layers_le.1
  exact ⟨entries_val T.width.1, entries_val (R _ (by listed)), entries_val (R _ (by listed))⟩
theorem exact_of (P : once.Passes [] w) : Exact w := by
  have l {i} (hi : i < Menu.layers) {k W} := lives_of (k := k) (W := W) T P hi
  have G := whole_of T P
  obtain ⟨V, b, rfl, H⟩ := P
  have at' {i} (hi : i < Menu.layers) := H.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 hi)))
  have N := H.of_all (.head _); obtain ⟨-, e5, e6⟩ := counts_val T rfl fun _ => 0
  have l5 : picked V.weights ≤ 32 := live_le _; have l6 : housed V.weights ≤ 64 := live_le _
  refine ⟨fun x m => ?_, fun u => ?_, ?_, fun i hi r m l hl => ?_, fun i hi j hj => ?_, fun i hi u => ?_, fun i hi => ?_⟩
  · have := (N.of_all (.head _) _ ok_zero).within _ (List.mem_map_of_mem m); simp at this; exact ⟨this.1, by have := this.2; unfold World.weights; omega⟩
  · have G := (G u).1; letI := shapeOf V.weights
    exact ⟨G.count.trans (congrArg _ (width_is T)), (le_max_left ..).trans G.least.ge⟩
  · have q := room_nonneg (N.of_all (.tail _ (.tail _ (.head _)))) (by simp [Ints.atMost]) (by simp [Ints.atMost]) ok_zero; have := Menu.Depth.few.1
    simp only [Ints.atMost, Ex.val_sub, Ex.val_num, e5, abs_le] at q; omega
  · have k : _ ∈ (withins (i + 1)).filter _ := weights_within ▸ List.mem_map_of_mem m
    obtain ⟨q, a, k⟩ := List.mem_flatMap.1 (List.mem_of_mem_filter k)
    obtain ⟨e, he, rfl⟩ := exists_env ((by decide +kernel : ∀ r ∈ roomList, r.axes.Nodup) r m) hl
    simpa [World.weights] using ((at' hi).of_all (.tail _ (List.mem_map_of_mem a)) e he).within _ k
  · have z := (((at' hi).of_all (.head _)).of_all (.head _) _ (ok_zero.update (v := @piece ⟨2⟩) (Nat.le_of_lt_succ hj))).zero _ (.head _)
    rw [bytes_val, update_self] at z; have s := switches T hi; simp only [List.forall_mem_cons] at s
    exact eq_of_small z (b.small ..) (abs_le.2 (by omega))
  · have q := room_nonneg (((at' hi).of_all (.head _)).of_all (.tail _ (.head _))) (by simp [Ints.atMost]) (by simp [Ints.atMost]) ok_zero
    simp only [Ints.atMost, Ex.val_sub, Ex.val_mul, show (switch (i + 1) "experts").val V (fun _ => 0) = 1 from u, e5, e6] at q
    generalize picked V.weights = x at *; generalize housed V.weights = y at *; simp [abs_le] at q; omega
  letI := shapeOf V.weights; letI := bytesOf V.weights (i + 1)
  refine live_of b (min_le_right ..) (two T hi) (onces_to ▸ List.forall_mem_map.2 fun q m u => ?_)
  have c := List.all_eq_true.1 plain_rules q m; simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  dsimp only at u ⊢
  refine Masks.hold (l hi (by have := c.2; simp only [List.mem_cons] at this ⊢; tauto) u rfl) (fun e _ => ?_) c.1.1.1.1 ((at' hi).of_all (.tail _ (List.mem_map.2 ⟨q, m, rfl⟩)))
  simp only [under]; split; exacts [rfl, u.resolve_left ‹_›]
theorem pieces (hi : i < Menu.layers) (B : ∀ j < 3, w (i + 1) "mask/bytes*" [j] = w (i + 1) (key "three_bytes") [0] + if j < 2 then w (i + 1) (key "two_bytes") [0] else 0) (u : w (i + 1) (key "experts") [0] = 1) : ((masks (i + 1)).getD 9 Menu.wide).live w = Experts.bytes (lit w (i + 1) "three_bytes") := by
  obtain ⟨-, a, b⟩ := (two T hi).resolve_left (by omega)
  show #{j ∈ range 3 | w (i + 1) ("mask/bytes" ++ "*") [j] = 1} = _
  rw [show "mask/bytes" ++ "*" = "mask/bytes*" by decide +kernel, filter_congr fun j m => by rw [B j (mem_range.1 m), a, b]]
  cases lit w (i + 1) "three_bytes" <;> decide
theorem Exact.lives (E : Exact w) (hi : i < Menu.layers) {k} (hk : k ∈ ["", "state_space", "narrow", "wide", "attention", "experts"]) (up : k = "" ∨ w (i + 1) (key k) [0] = 1) (hw : W.weights = w) : (under (i + 1) k).Lives (topOf w (i + 1)) W := by
  subst hw
  have n : ∀ q ∈ Hybrid.family.needs (i + 1), W.weights (i + 1) (key q.1) [0] = 1 → 0 < q.2.live W.weights := T.needs i hi
  have s := switches T hi; have := T.width.2
  have c (u) := (pieces T hi (E.bytes i hi) u).symm ▸ (show ∀ f, 0 < Experts.bytes f by decide) _
  refine Hybrid.lives fun m x y => ⟨runs T hi m x, ?_⟩
  revert m k
  have g : Menu.Mask.live ⟨0, "mask/m0", @neuron rooms, Menu.Depth.grain⟩ W.weights = Menu.Mask.live ⟨0, "mask/m0", @neuron rooms, 128⟩ W.weights := rfl
  simp [Hybrid.family, masks, grained, axesOf, Menu.wide, Experts.bytes, Menu.width] at n s c this ⊢; omega
theorem Exact.passes (E : Exact w) (small : ∀ i k l, 2 * |w i k l| < prime) : once.Passes [] w := by
  have hw : (world w).weights = w := rfl
  have cells (n l) (h : n.kind ≠ .weight) : 0 ≤ world w n l ∧ world w n l ≤ 127 := by rw [world, if_neg h]; omega
  have S := world_spells (w := w); generalize world w = V at hw cells S; subst hw
  have wt (n : Nm) (h : n.kind = .weight) : V n = V.weights n.layer n.key := by cases n; cases h; rfl
  refine ⟨V, ⟨fun n l => ?_, nofun⟩, rfl, .all (List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun i hi => ?_⟩)⟩
  · by_cases h : n.kind = .weight; · rw [wt n h]; exact small ..
    have := cells n l h; rw [abs_of_nonneg this.1, prime_val]; omega
  all_goals
    have rm {j k vs n a} (h : Solved (room ⟨.cell, j, k⟩ vs n a) V) : (room ⟨.cell, j, k⟩ vs n a).Hold V := fun e he => ⟨h e he, nofun, List.forall_mem_singleton.2 (cells _ _ nofun)⟩
    have v (i k e) : (switch i k).val V e = V.weights i (key k) [0] := rfl
    have cv := counts_val T rfl; have l6 : housed V.weights ≤ 64 := live_le _
  · have f : V.weights 0 (key "family") [0] = 0 ∨ V.weights 0 (key "family") [0] = 1 := (T.lead 0 (Nat.zero_le _)).imp_right (·.1)
    have nv (k e) : (number k).val V e = V.weights 0 ("model/super/" ++ k) [0] := rfl
    refine .all (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, List.forall_mem_map.2 fun x m => ?_⟩, List.forall_mem_cons.2 ⟨rm (room_solved (S 0 _ (.head _)) fun e _ => ?_),
      List.forall_mem_singleton.2 (rm (room_solved (S 0 _ (.tail _ (.head _))) fun e _ => ?_))⟩⟩)
    · rw [Ex.val_mul, Ex.val_sub, v, nv, (cv e).1]; rcases f with f | f; exacts [by rw [f, zero_mul]; exact dvd_zero _, by rw [(E.family f).1, sub_self, mul_zero]; exact dvd_zero _]
    · have := E.numbers x m; have z : e ⟨0, 90⟩ = 0 := Nat.le_zero.1 (he _); simp [z]; unfold World.weights at this; omega
    · refine ⟨sub_zero _, ?_⟩; have := (E.numbers ("group_epsilon", 33) (by simp)).2
      rcases f with f | f; · simp [f]
      have := (E.family f).2; simp only [Ints.atMost, f] at *; omega
    · refine ⟨by simp only [Ints.atMost, Ex.val_sub, (cv e).2.1, Ex.val_num], ?_⟩; have := E.picks; have := Menu.Depth.few.1; simp only [Ints.atMost]; omega
  replace hi := List.mem_range.1 hi
  letI := shapeOf V.weights; letI := bytesOf V.weights (i + 1)
  refine .all (List.forall_mem_cons.2 ⟨.all (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩, List.forall_mem_singleton.2 (rm (room_solved (S (i + 1) _ (.head _)) fun e _ => ?_))⟩),
    List.forall_mem_map.2 fun q m => ?_⟩)
  · rw [bytes_val, E.bytes i hi _ (Nat.lt_succ_of_le (he _)), sub_self]; exact dvd_zero _
  · refine ⟨by simp only [Ints.atMost, Ex.val_sub, Ex.val_mul, (cv e).2.1, (cv e).2.2, v]; exact sub_zero _, ?_⟩
    rcases two T hi with f | ⟨f, -⟩; · simp [f]
    have := E.few i hi f; simp only [Ints.atMost, f]; omega
  have c := List.all_eq_true.1 plain_rules q m; simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at c
  have no (a b) (k : Ex.add a b ∈ q.2.zero) (x) : x ∉ (under (i + 1) q.1).head a := by
    have := List.all_eq_true.1 c.1.1.2 _ k; simp only [headless, Option.isNone_iff_eq_none] at this; simp [this]
  have S' : ∀ x ∈ layerTable V.weights (i + 1), Spells V (256 + (i + 1)) x := fun x k => S (i + 1) x (.tail _ k)
  have Z : ((under (i + 1) q.1).rules { zero := q.2.zero }).Hold V := by
    by_cases u : q.1 = "" ∨ V.weights (i + 1) (key q.1) [0] = 1
    · have := live_solved S' (E.live i hi) (two T hi); rw [← onces_to] at this
      have := List.forall_mem_map.1 this q m u
      refine Masks.hold_back (E.lives T hi c.2 u rfl) (fun e _ => ?_) c.1.1.1.2 (fun e he => ⟨this e he, nofun, nofun⟩) (fun a b k x y => (no a b k x y).elim) nofun nofun
      simp only [under]; split; exacts [rfl, u.resolve_left ‹_›]
    refine Masks.hold_off (fun e _ => ?_) (fun a b k x y => (no a b k x y).elim) nofun nofun
    rw [not_or] at u; simp only [under, if_neg u.1, v]
    exact ((switches T hi).1 q.1 (by have x := c.2; have y := u.1; clear * - x y; simp only [List.mem_cons] at x ⊢; tauto)).resolve_right u.2
  refine fun e he => ⟨(Z e he).zero, by rw [show ((under (i + 1) q.1).rules q.2).bits = [] from c.1.2]; nofun, fun x k => ?_⟩
  have k : x ∈ withins (i + 1) := List.mem_flatMap_of_mem m k
  by_cases h : x.1.kind = .weight
  · obtain ⟨r, a, rfl⟩ := List.mem_map.1 (weights_within ▸ List.mem_filter.2 ⟨k, decide_eq_true h⟩)
    simpa [World.weights] using E.ranges i hi r a _ (Nemotron.map_le he _)
  by_cases g : x.2.2 = (0, 127); · rw [g]; exact cells _ _ h
  have o : x ∈ (withins (i + 1)).filter (fun q => q.1.kind ≠ .weight ∧ q.2.2 ≠ (0, 127)) := List.mem_filter.2 ⟨k, decide_eq_true ⟨h, g⟩⟩
  rw [cells_within, List.mem_singleton] at o; subst o
  have sp := S' _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (.head _)))))))
  have le : e (limb 4) ≤ 3 := he _
  simp only [Nemotron.vals_each, List.map_cons, cell]; rw [sp]; dsimp only
  generalize e (limb 4) = n at le; generalize V.weights _ "floor" _ = y; clear * - le
  rcases Int.emod_two_eq_zero_or_one y with a | a <;> rcases Int.emod_two_eq_zero_or_one (y / 2) with b | b <;> rcases Int.emod_two_eq_zero_or_one (y / 4) with c | c <;> rcases Int.emod_two_eq_zero_or_one (y / 8) with d | d <;>
    rw [a, b, c, d] <;> interval_cases n <;> decide
end KL.Super.Hybrid
