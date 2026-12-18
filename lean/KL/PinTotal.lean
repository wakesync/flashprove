-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PinTotal.lean: weights that meet the fix strict and the pins pass their rules. -/
import KL.PinRefit
set_option exponentiation.threshold 900
namespace KL.Bf16.Whole
open Finset Function Spec Ends Nemotron
variable (X : Whole) (w : Tensors)
/-- With k key heads, each head has its share's source, or no lines in o and no ear. -/
def Grouped (k : ℕ) : Prop := ∀ i < X.Z.layers, ∀ h < X.Z.heads, h < X.Z.heads / k * k ∧ numbers w i "sources" [h, h % k] = 1 ∨
  (∀ d < X.Z.width, ∀ c < 128, numbers w i "o" [d, h, c] = 0) ∧ (X.Z.bound → ∀ g < X.Z.sources, numbers w i "heard" [h, g] = 0)
/-- **The weights meet strict and the pins**, with k + 1 key heads, the width n and these rows of turns. -/
structure Meets (k n : ℕ) (row : ℕ → ℕ) : Prop where
  even : X.Z.groups → k < min X.Z.heads X.Z.sources ∧ X.Grouped w (k + 1)
  routers : X.Z.routers → ∀ i < X.Z.layers, X.Z.hidden i = 0 → numbers w i "dense" [0, 0] = 1 → ∀ e < X.Z.experts, ∀ d < X.Z.width, numbers w i "router" [e, d] = 0
  narrow : X.Z.narrow → X.Narrow w n
  width : X.Z.least ≤ n
  epsilon : X.Z.epsilon ≠ 0 → ∑ j ∈ range 4, numbers w 0 X.Z.firstNorm [1, j] = X.Z.epsilon / 2 ^ 64
  used : X.Z.used ≠ 0 → ∀ v < X.ends.lines, numbers w 0 "head/unused" [v] = if X.Z.used ≤ v then 1 else 0
  groups : X.Z.keyHeads ≠ [] → k + 1 ∈ X.Z.keyHeads ∧ k < min X.Z.heads X.Z.sources
  dense : ∀ i < X.Z.layers, X.Z.pinAt i 0 < 2 → X.Z.hidden i = 0 → numbers w i "dense" [0, 0] = X.Z.pinAt i 0
  rows : ∀ i < X.Z.layers, X.Z.pinAt i 1 ≠ 0 → (X.Z.pinAt i 1).testBit (row i) ∧ row i < X.Z.rows.length
variable {X w}
theorem turn_apart {Z : Frame} : ∀ x ∈ Z.turnNames, x.1.key ∉ ["group/hot", "width/live", "group/heard", "group/live", "group/reads", "width/odd", "pin/unused", "pin/groups", "pin/rows"] := fun q m => by
  unfold Frame.turnNames at m; split_ifs at m; cases m
  all_goals simp only [List.mem_cons, List.mem_map, List.mem_flatMap, List.not_mem_nil, or_false] at m
  · obtain ⟨_, -, rfl⟩ := m; simp
  rcases m with rfl | ⟨_, -, rfl | ⟨_, -, rfl | rfl⟩⟩ <;> simp
set_option maxHeartbeats 1600000 in
theorem Meets.parts {W : World} {k n row} (P : X.Meets W.weights k n row) (p : 0 < X.Z.width ∧ 0 < X.Z.heads ∧ 0 < X.Z.sources ∧ 0 < X.Z.neurons ∧ 0 < X.Z.experts ∧ 0 < X.ends.lines) (wide : X.Z.width < 2 ^ 14) (few : X.Z.sources < 2 ^ 100)
    (S : ∀ q ∈ X.sets, q.Holds W.weights) (D : Based X.lax.onceData W) (R : X.lax.once.Hold W) (rows : ∀ i j, W ⟨.cell, i, "turn/hot"⟩ [0, j] = if j = row i then 1 else 0) :
    ∃ V : World, V.weights = W.weights ∧ (Based X.lax.onceData V ∧ Based (X.Z.groupData ++ X.Z.widthData) V ∧ Based (X.Z.pinData X.ends.lines) V) ∧ (∀ j, V ⟨.cell, 0, "width/live"⟩ [0, j] = if j < n then 1 else 0) ∧
      X.lax.once.Hold V ∧ X.Z.routerRules.Hold V ∧ X.Z.groupRules.Hold V ∧ (X.Z.widthRules X.ends.word).Hold V ∧ (X.Z.pinRules X.ends.word X.ends.lines).Hold V := by
  have F : X.lax.Format W.weights := ⟨S, W, D, rfl, R⟩
  have G := P.even; have routers := P.routers; have N := P.narrow
  have heard (i) (hi : i < X.Z.layers) (b : X.Z.bound) (h) (hh : h < X.Z.heads) := F.heard hi b ⟨p.2.2.1, few⟩ hh
  have source (i) (hi : i < X.Z.layers) (h) (hh : h < X.Z.heads) := F.sources hi ⟨p.2.2.1, few⟩ hh
  clear F
  let V : World := fun m l => if m.kind = .cell ∧ m.key = "group/hot" then if l.getD 1 0 = k then 1 else 0 else if m.kind = .cell ∧ m.key = "width/live" then if l.getD 1 0 < n then 1 else 0
    else if m.kind = .cell ∧ m.key = "group/heard" then if X.Z.reads (k + 1) (l.getD 1 0) (l.getD 2 0) ∧ numbers W.weights m.layer "sources" l.tail = 1 then 1 else 0
    else if m.kind = .data ∧ m.key = "group/live" then if l.getD 0 0 < min X.Z.heads X.Z.sources then 1 else 0 else if m.kind = .data ∧ m.key = "group/reads" then if X.Z.reads (l.getD 0 0 + 1) (l.getD 1 0) (l.getD 2 0) then 1 else 0
    else if m.kind = .data ∧ m.key = "width/odd" then 2 * (min (l.headD 0) X.Z.width : ℕ) + 1 else if m.kind = .data ∧ m.key = "pin/unused" then if X.Z.used ≤ l.headD 0 then 1 else 0
    else if m.kind = .data ∧ m.key = "pin/groups" then if l.headD 0 + 1 ∈ X.Z.keyHeads ∧ l.headD 0 < min X.Z.heads X.Z.sources then 1 else 0
    else if m.kind = .data ∧ m.key = "pin/rows" then if m.layer.testBit (l.headD 0) ∧ l.headD 0 < X.Z.rows.length then 1 else 0 else W m l
  have same (n : Nm) (k : n.key ∉ ["group/hot", "width/live", "group/heard", "group/live", "group/reads", "width/odd", "pin/unused", "pin/groups", "pin/rows"]) : V n = W n := funext fun l => by
    simp only [List.mem_cons, not_or] at k; simp only [V, k, and_false, if_false]
  have e : V.weights = W.weights := by funext i k l; simp only [V, World.weights, reduceCtorEq, false_and, if_false]
  have old : Spec.Based X.lax.onceData V := ⟨fun n l => by simp only [V]; split_ifs <;> first | (with_reducible exact D.small n l) | (rw [Spec.prime_val, abs_of_nonneg (by omega)]; omega), fun q m l y => by
    rw [← D.data q m l y, same]; rw [onceData, (lax_once rfl).2, List.append_nil] at m
    rcases List.mem_cons.1 m with rfl | m; · simp
    obtain ⟨x, u, rfl⟩ := List.mem_map.1 m; exact turn_apart x u⟩
  have B' : Spec.Based (X.Z.groupData ++ X.Z.widthData) V := ⟨old.small, List.forall_mem_append.2 ⟨by unfold Frame.groupData; split <;> simp [V], by
    unfold Frame.widthData; split; swap; · nofun
    refine List.forall_mem_singleton.2 fun l y => ?_
    cases y with | cons a b => simp [V]; omega⟩⟩
  have B : Spec.Based (X.Z.pinData X.ends.lines) V := ⟨old.small, by unfold Frame.pinData; split_ifs <;> simp [V]⟩
  have turn (i j) : V ⟨.cell, i, "turn/hot"⟩ [0, j] = if j = row i then 1 else 0 := by rw [same _ (by simp), rows]
  have hot (a j) : V ⟨.cell, 0, "group/hot"⟩ [a, j] = if j = k then 1 else 0 := by simp [V]
  have live (a j) : V ⟨.cell, 0, "width/live"⟩ [a, j] = if j < n then 1 else 0 := by simp [V]
  have hears (i a h s) : V ⟨.cell, i, "group/heard"⟩ [a, h, s] = if X.Z.reads (k + 1) h s ∧ numbers V.weights i "sources" [h, s] = 1 then 1 else 0 := by rw [e]; simp [V]
  have first (lt : k < min X.Z.heads X.Z.sources) : V ⟨.data, 0, "group/live"⟩ [k] = 1 := by simp [V]; omega
  have reads (h s) : V ⟨.data, 0, "group/reads"⟩ [k, h, s] = if X.Z.reads (k + 1) h s then 1 else 0 := by simp [V]
  have odd (j) (lt : j < X.Z.width) : V ⟨.data, 0, "width/odd"⟩ [j] = 2 * j + 1 := by simp [V]; omega
  clear_value V
  have r := Whole.Format.once_reads (X := X.lax) (more := []) (by rw [(lax_once (X := X.lax) rfl).1]; rfl)
  simp only [Rules.reads, decide_eq_true_eq, List.all_eq_true] at r
  have c (n) (k : Keyed ((["numbers1", "numbers2", "last/numbers"].flatMap fun k => [k ++ "/limbs0", k ++ "/limbs1"]) ++ ["turn/hot"]) n) : V n = W n := same n (by have := k.2; generalize n.key = y at this; revert y; decide +kernel)
  have H : X.lax.once.Hold V := fun x he => ⟨fun a m => Ex.reads_eq D old e c a (r.1 a m) he ▸ (R x he).zero a m, by simp [r.2.1], fun q m => seen_eq D old e c (r.2.2 q m) he ▸ (R x he).within q m⟩
  rw [← e] at S G N routers heard source P ⊢
  clear r c same D R e rows
  have lay {i s} (hi : i < X.Z.layers) (m : s ∈ words X.Z i) : (X.among i s).Holds V.weights := S _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem m⟩))
  have none {i key ixs lo hi u x} (h : Among.Holds ⟨i, key, ixs, lo, hi, u⟩ V.weights) (he : Ok x) (hu : u ≤ 133) (k : numbers V.weights i key (vals x ixs) = 0) : prime ∣ (Whole.counted i key ixs u).val V x :=
    Int.modEq_zero_iff_dvd.1 (Choice.val_is h he hu (y := 0) (by simpa using k))
  have lt {x} (he : Ok x) : x X.Z.d < X.Z.width ∧ x X.Z.head < X.Z.heads ∧ x X.Z.source < X.Z.sources ∧ x X.Z.neuron < X.Z.neurons ∧ x X.Z.expert < X.Z.experts ∧ x X.ends.word < X.ends.lines ∧ 2 * x pair + x side < 128 :=
    ⟨Nat.lt_of_le_sub_one p.1 (he _), Nat.lt_of_le_sub_one p.2.1 (he _), Nat.lt_of_le_sub_one p.2.2.1 (he _), Nat.lt_of_le_sub_one p.2.2.2.1 (he _), Nat.lt_of_le_sub_one p.2.2.2.2.1 (he _),
      Nat.lt_of_le_sub_one p.2.2.2.2.2 (he _), by have : x pair ≤ 63 := he pair; have : x side ≤ 1 := he side; omega⟩
  have out {i x} (hi : i < X.Z.layers) (he : Ok x) (k : numbers V.weights i "o" [x X.Z.d, x X.Z.head, 2 * x pair + x side] = 0) : prime ∣ (Whole.counted i "o" (.on [X.Z.d] :: channel X.Z.head) 133).val V x :=
    none (lay hi (s := ("o", .on [X.Z.d] :: channel X.Z.head)) (by simp [words, shapes, each])) he le_rfl (by simpa [channel, vals, each, Spec.Ix.val] using k)
  have U {i key} (h : i < X.Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ i = 0 ∧ key = "last/numbers") : Among.Holds ⟨i, key, each [number, piece], 0, X.Z.width, 64⟩ V.weights := by
    rcases h with ⟨h, rfl | rfl⟩ | ⟨rfl, rfl⟩
    exacts [lay h (s := ("numbers1", _)) (by simp [words, shapes, each]), lay h (s := ("numbers2", _)) (by simp [words, shapes, each]), S _ (List.mem_append_right _ (.head _))]
  have head := Frame.mem_norms.1 (Frame.first_mem (Z := X.Z))
  refine ⟨V, rfl, ⟨old, B', B⟩, live 0, H, fun x he => ⟨?_, nofun, nofun⟩, ?_, fun x he => ?_, fun x he => ⟨?_, nofun, nofun⟩⟩; rotate_right
  · have one {v : Var} {d c : Nm} {j} (le : j ≤ v.top) (a : V d [j] = 1) (h : ∀ y, V c [0, y] = if y = j then 1 else 0) : prime ∣ (Ex.sum v (.leaf d (each [v]) * .leaf c [.num 0, .on [v]]) - 1).val V x := by
      rw [Ex.val_sub, Ex.val_sum, sum_eq_single_of_mem j (mem_range.2 (Nat.lt_succ_of_le le)) fun y _ n => by simp [h, n]]; simp [h, a]
    simp only [Frame.pinRules, Frame.layerPins, List.forall_mem_append, List.forall_mem_flatMap, List.mem_ite_nil_left, List.mem_ite_nil_right, List.mem_singleton, and_imp, forall_comm (α := Ex), forall_eq]
    refine ⟨⟨⟨fun a => ?_, fun a => ?_⟩, fun a => ?_, fun a => ?_⟩, fun i m => ⟨fun a hk => ?_, fun a => ?_⟩⟩
    · have := P.width; simp [live, show X.Z.least - 1 < n by omega]
    · simpa [Whole.counted, Ex.val_upTo] using (Choice.total_is (e := update (fun _ => 0) number 1) (U head) (ok_zero.update le_rfl) (by simpa using P.epsilon a)).symm.dvd
    · have l := (lt he).2.2.2.2.2.1
      have u := (Choice.val_is (y := if X.Z.used ≤ x X.ends.word then 1 else 0) (S ⟨0, "head/unused", each [X.ends.word], 0, 1, 0⟩ (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) he (by simp)
        (by rw [vals_each]; simpa using P.used a _ l)).symm.dvd
      unfold Frame.unusedRule; dsimp only; split; · rwa [if_neg (by omega), sub_zero] at u
      have := B.data _ (List.mem_append_left _ (by rw [if_neg (by omega)]; exact .head _)) [x X.ends.word] (.cons (he X.ends.word) .nil)
      rwa [Ex.val_sub, Ex.val_leaf, vals_each, show V ⟨.data, 0, "pin/unused"⟩ (List.map x [X.ends.word]) = _ from this]
    · have := P.groups a; have le : k ≤ X.Z.group.top := by simp at this ⊢; omega
      exact one le ((B.data _ (List.mem_append_right _ (List.mem_append_left _ (by rw [if_neg a]; exact .head _))) _ (.cons le .nil)).trans (if_pos this)) (hot 0)
    · have := P.dense i (List.mem_range.1 m) a hk
      simpa [Whole.counted, Ex.val_upTo] using (Choice.val_is (y := X.Z.pinAt i 0) (lay (List.mem_range.1 m) (s := ("dense", each [number, piece])) (by simp [words, shapes, hk])) ok_zero (by simp) (by simpa using this)).symm.dvd
    have := P.rows i (List.mem_range.1 m) a; have le : row i ≤ X.Z.menu.top := by simp; omega
    exact one le ((B.data _ (Frame.mask_mem (List.mem_range.1 m) a) _ (.cons le .nil)).trans (if_pos this)) (turn i)
  · unfold Frame.routerRules; dsimp only; split; swap; · nofun
    refine List.forall_mem_map.2 fun i m => ?_
    have hi := List.mem_range.1 (List.mem_filter.1 m).1; have hk := of_decide_eq_true (List.mem_filter.1 m).2
    have U : Among.Holds ⟨i, "dense", each [number, piece], 0, 1, 0⟩ V.weights := lay hi (s := ("dense", _)) (by simp [words, shapes, each, hk])
    obtain ⟨y, u, b, -⟩ := counted_val U ok_zero (by simp); simp at u b
    rw [Ex.val_mul]; obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
    · exact Dvd.dvd.mul_right (by simpa [Whole.counted, Ex.val_upTo] using none U ok_zero (by simp) (by simpa using u)) _
    · exact (none (lay hi (s := ("router", each [X.Z.expert, X.Z.d])) (by simp [words, shapes, hk])) he le_rfl (by rw [vals_each]; exact routers ‹_› i hi hk (by simpa using u) _ (lt he).2.2.2.2.1 _ (lt he).1)).mul_left _
  · unfold Frame.groupRules; split; swap; · exact fun _ _ => ⟨nofun, nofun, nofun⟩
    obtain ⟨small, G⟩ := G ‹_›
    have top : k ∈ range (X.Z.group.top + 1) := by simp at small ⊢; omega
    refine .all (List.forall_mem_cons.2 ⟨fun x he => ⟨List.forall_mem_singleton.2 ?_, nofun, List.forall_mem_singleton.2 (by simp [hot]; split <;> simp)⟩, List.forall_mem_map.2 fun i m x he => ?_⟩)
    · rw [Ex.val_sub, Ex.val_sum, sum_eq_single_of_mem k top fun j _ n => by simp [Frame.counting, hot, n]]; simp [Frame.counting, hot, first small]
    have hi := List.mem_range.1 m; have l := lt he
    have due : X.Z.due.val V x = if X.Z.reads (k + 1) (x X.Z.head) (x X.Z.source) then 1 else 0 := by
      rw [Frame.due, Ex.val_sum, sum_eq_single_of_mem k top fun j _ n => by simp [Frame.counting, hot, n]]; simp [Frame.counting, hot, first small, reads]
    have mod : x X.Z.head % (k + 1) < X.Z.sources := (Nat.mod_lt _ k.succ_pos).trans_le (by simp at small; omega)
    unfold Frame.groupLayer Frame.heard
    by_cases b : X.Z.bound
    · simp only [b, if_true]
      refine ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩
      rw [Ex.val_mul, Ex.val_sub, due, Ex.val_one]; split_ifs with y; · simp
      refine (none (lay hi (s := ("heard", each [X.Z.head, X.Z.source])) (by simp [words, farShapes, b])) he (by simp) ?_).mul_right _
      rw [vals_each]; show numbers _ i _ [x X.Z.head, x X.Z.source] = 0
      rcases G i hi _ l.2.1 with u | u; swap; · exact u.2 b _ l.2.2.1
      rcases heard i hi b _ l.2.1 with v | v; swap; · exact v.1 _ l.2.2.1
      obtain ⟨g, -, one⟩ := source i hi _ l.2.1
      have := (one _ mod).symm.trans u.2
      rw [v _ l.2.2.1, one _ l.2.2.1, if_neg fun q => y ⟨by split at this; omega; simp at this, u.1⟩]
    simp only [b, Bool.false_eq_true, if_false]
    have val (y : Env) : (Ex.leaf ⟨.cell, i, "group/heard"⟩ (.num 0 :: each [X.Z.head, X.Z.source])).val V y = _ := (by simp : _ = V _ [0, y X.Z.head, y X.Z.source]).trans (hears i 0 (y X.Z.head) (y X.Z.source))
    refine ⟨List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩, nofun, List.forall_mem_singleton.2 (by simp [hears]; split <;> simp)⟩ <;> rw [Ex.val_mul, Ex.val_sub, Ex.val_one]
    · rw [val, due]; split_ifs with y y' <;> first | exact absurd y.1 y' | simp
    · rw [val]; split_ifs with y; swap; · simp
      exact (Choice.val_is (lo := 0) (hi := 1) (lay hi (s := ("sources", each [X.Z.head, X.Z.source])) (by simp [words, shapes, each])) he (by simp) (y := 1) (by simpa using y.2)).dvd.mul_left _
    rcases G i hi _ l.2.1 with u | u; swap; · exact (out hi he (u.1 _ l.1 _ l.2.2.2.2.2.2)).mul_left _
    rw [Ex.val_sum, sum_eq_single_of_mem (x X.Z.head % (k + 1)) (by simp; omega) fun j _ n => by rw [val]; simp [Frame.reads, n], val]; simp [Frame.reads, u]
  unfold Frame.widthRules; split; swap; · exact ⟨nofun, nofun, nofun⟩
  replace N := N ‹_›
  have top : X.Z.width - 1 + 1 = X.Z.width := Nat.sub_add_cancel p.1
  have sq := Choice.squares X.Z.width n; rw [min_eq_right N.within.2] at sq
  have all : (Ex.sum X.Z.d X.Z.live).val V x = n := by rw [← sq.2, Ex.val_sum, Frame.d_top, top]; exact sum_congr rfl fun j _ => by simp [Frame.live, live]
  have l := lt he
  have dead {a : Ex} (h : n ≤ x X.Z.d → prime ∣ a.val V x) : prime ∣ ((1 - X.Z.live) * a).val V x := by
    rw [Ex.val_mul]; by_cases y : x X.Z.d < n; exacts [by simp [Frame.live, live, y], (h (by omega)).mul_left _]
  refine ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩, List.forall_mem_map.2 fun q m => ?_⟩,
    List.forall_mem_flatMap.2 fun i hi => List.forall_mem_map.2 fun q m => dead fun far => ?_⟩, List.forall_mem_singleton.2 (dead fun far => ?_)⟩, nofun,
    List.forall_mem_singleton.2 (by simp [live]; split <;> simp)⟩
  · rw [Ex.val_sub, Ex.val_mul, all, Ex.val_sum, Frame.d_top, top, sum_congr rfl (g := fun j => if j < n then 2 * (j : ℤ) + 1 else 0) fun j m => by simp [datum, Frame.live, live, odd j (mem_range.1 m)], sq.1]
    simp [pow_two]
  · have := (Choice.total_is (y := 2 ^ 64 * n) (U head) ok_zero ((N.norms _ _ head).1.trans (by push_cast; ring))).symm.dvd
    rw [Ex.val_sub, Ex.val_mul, all]; simpa [Whole.counted, Ex.val_upTo] using this
  · have h := Frame.mem_norms.1 (show (q.1, q.2) ∈ _ from List.mem_of_mem_tail m)
    obtain ⟨y, a, -, c⟩ := totals_val wide (U h) he; obtain ⟨y', a', -, c'⟩ := totals_val wide (U head) he
    have : (y : ℚ) / 2 ^ 64 = y' / 2 ^ 64 := by
      rw [← a, ← a']; have : x number ≤ 1 := he number
      obtain u | u : x number = 0 ∨ x number = 1 := by omega
      all_goals rw [u]
      exacts [(N.norms _ _ h).1.trans (N.norms _ _ head).1.symm, (N.norms _ _ h).2.trans (N.norms _ _ head).2.symm]
    rw [div_left_inj' (by positivity), Int.cast_inj] at this
    rw [Ex.val_sub]; exact (c'.trans (this ▸ c.symm)).dvd
  · replace hi := List.mem_range.1 hi
    obtain ⟨o, d, d'⟩ := N.layers i hi _ far l.1
    rcases List.mem_cons.1 m with rfl | m; · exact out hi he (o _ l.2.1 _ l.2.2.2.2.2.2)
    split at m <;> rename_i hk <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    · rcases m with rfl | rfl
      exacts [none (lay hi (s := ("down", each [X.Z.d, X.Z.neuron])) (by simp [words, shapes, hk])) he le_rfl (by rw [vals_each]; exact (d hk _ l.2.2.2.1).1),
        none (lay hi (s := ("routed_down", each [X.Z.expert, X.Z.neuron, X.Z.d])) (by simp [words, shapes, hk])) he le_rfl (by rw [vals_each]; exact (d hk _ l.2.2.2.1).2 _ l.2.2.2.2.1)]
    subst m; exact none (lay hi (s := ("down", each [X.Z.d, X.Z.wide i])) (by simp [words, shapes, hk])) he le_rfl (by rw [vals_each]; exact d' _ (Nat.lt_of_le_sub_one (Nat.pos_of_ne_zero hk) (he _)))
  · exact none (S { layer := 0, key := "embedding/lines", ixs := each [X.ends.word, X.Z.d] } (List.mem_append_right _ (.tail _ (.tail _ (.head _))))) he le_rfl (by rw [vals_each]; exact N.lines _ l.2.2.2.2.2.1 _ far l.1)
/-- **Totality**: from advice for the other rules, with the rows picked, to advice for all. -/
theorem Meets.passes {W : World} {k n row} (P : X.Meets W.weights k n row) (p : 0 < X.Z.width ∧ 0 < X.Z.heads ∧ 0 < X.Z.sources ∧ 0 < X.Z.neurons ∧ 0 < X.Z.experts ∧ 0 < X.ends.lines) (wide : X.Z.width < 2 ^ 14) (few : X.Z.sources < 2 ^ 100)
    (S : ∀ q ∈ X.sets, q.Holds W.weights) (D : Based X.lax.onceData W) (R : X.lax.once.Hold W) (rows : ∀ i j, W ⟨.cell, i, "turn/hot"⟩ [0, j] = if j = row i then 1 else 0) :
    ∃ V : World, (Based X.onceData V ∧ V.weights = W.weights ∧ X.once.Hold V) ∧ ∀ j, V ⟨.cell, 0, "width/live"⟩ [0, j] = if j < n then 1 else 0 := by
  obtain ⟨V, e, ⟨old, B, B'⟩, live, H, h⟩ := P.parts p wide few S D R rows
  refine ⟨V, ⟨⟨old.small, List.forall_mem_cons.2 ⟨old.data _ (.head _), List.forall_mem_append.2 ⟨fun q m => old.data q (.tail _ (List.mem_append_left _ m)),
    by rw [← List.append_assoc]; exact List.forall_mem_append.2 ⟨B.data, B'.data⟩⟩⟩⟩, e, .all fun Q m => ?_⟩, live⟩
  rw [show [X.normOnce 0 "last/numbers", X.strictOnce] = [_] ++ [_] from rfl, ← List.append_assoc, List.mem_append, List.mem_singleton] at m
  rcases m with m | rfl; · exact H.of_all ((List.mem_append.1 m).elim (List.mem_append_left _) fun m => List.mem_append_right _ (List.mem_append_left [_] m))
  exact .all (by simpa using h)
end KL.Bf16.Whole
