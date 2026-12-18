-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachSuperTotal.lean: Super's kinds pay a family's debts for completeness on dealt requests. After HybridTotal. -/
import KL.ReachSuperTop
import KL.ReachSuperFill
import KL.HybridTotal
namespace KL.Super.Hybrid.Far
open Finset Function Spec Super.Axis
open Nemotron (Has row tok cell laid_of dvd_of fills_all vals_tok Spells)
open Super.Mamba (last)
open Super.MambaRules (tableKeys)
open KL.Reach (Deal Carried Allover At clock at_all)
open KL.Reach.Deal (time)
variable [Menu.Depth] [Deal] {W : World} {i j : ℕ} {e : Env} {r : ℕ → ℕ → Row} {w : Tensors}
theorem squares_val {V : World} (T : family.Tidy V.weights) : family.squares.val V e = Menu.width V.weights * 2270 ^ 2 := by
  rw [← entries_val (e := e) T.width.1, mul_comm]; same_terms
theorem all_data : (Menu.tileData room ++ family.data room).all (·.1.kind = .data) = true := by
  have : Deal.data.all (·.1.kind = .data) = true := by simp [Deal.data]
  rw [show family.data room = ExpertRules.data ++ (Reach.MambaRules.data ++ Deal.data) from rfl, ← List.append_assoc, ← List.append_assoc, List.all_append, this, Bool.and_true]
  unfold Menu.tileData; generalize Menu.Depth.reach = R; obtain ⟨_ | _⟩ := R <;> (show _ = true; same_terms)
/-- The cells of a layer. -/
def Within (i : ℕ) (n : Nm) : Prop := n.layer % 128 = i ∧ Keyed keys n
/-- The rows of the requests, by their slots. -/
abbrev onSlots {α} (r : ℕ → ℕ → α) (a s t : ℕ) : α := r (Deal.request a) (time a s t)
omit [Menu.Depth] [Deal] in
theorem broad : room.broad := by simp [Batch.broad]
section
variable [Shape]
omit [Deal] in
theorem closed_short [Bytes] (F : Fit w i) (ρ t) : Short (closed w i ρ t) := by
  simp only [closed]; split; exacts [add_short mains.2.1 (List.forall_mem_append.1 (F.attention ‹_›)).2, add_short mains.2.2 (List.forall_mem_append.1 (F.experts ‹_›).1).2]
theorem layer_total [Bytes] [Reach] [Fold] [Folds room] (ok : Deal.ok) (G : Whole w) (hS : Seated room) (few : group.top ≤ 7) (F : Fit w (i + 1)) (hi : i < 64) (short : ∀ ρ t, Short (r ρ t)) : let m ρ := mixed w (i + 1) (r ρ)
    Fills (Within (i + 1)) fun W => Based (tileData room ++ data) W → W.weights = w → Allover (after room i) W r → Formed (cell (i + 1) "stream") (after room (i + 1)) room W →
      Spelt (cell (i + 1) "stream") room W (onSlots fun ρ => closed w (i + 1) (m ρ)) → ∀ P ∈ parts (i + 1), lit w (i + 1) P.kind → P.Met W := by
  intro μ
  have hB := broad
  obtain ⟨k0, k1, k2, k3, k4⟩ := F.kinds
  have m (ρ t) : Short (μ ρ t) := by simp only [μ, mixed]; split; exacts [short .., add_short (mixer_main _) (last_words (F.mamba ‹_›).2)]
  let ρ := onSlots μ
  have mid := (fills_all (i := 256 + (i + 1)) [("middle/stream", fun | [a, s, t, c] => [(14, (ρ a s t).code c)] | _ => [])]
    [("middle/x", fun | [a, s, t, c] => (ρ a s t).x c | _ => 0), ("middle/features", fun | [a, s, t, k, c] => (ρ a s t).feature streamCode k c | _ => 0)] (by simp)).imp
    (Q' := fun W => ∀ e, let y := ρ (e room.card) (e room.slot) (row room e); let b := ((mixing (i + 1) true).value room).bits W e
      ((∀ n, Bits b n) ∧ Spells b 0 [(14, y.code (e d))]) ∧ ((middle room i).x room).val W e = y.x (e d) ∧ ((middle room i).features room).val W e = y.feature streamCode (e (byte 3)) (e d)) fun W ⟨T, U⟩ e =>
      ⟨T _ (.head _) _ e [_, _, _, _] rfl (vals_tok _), (val_stored ..).trans (U _ (.head _) [_, _, _, _] (((m ..).entry _).trans (by norm_num))), (val_stored ..).trans (U _ (.tail _ (.head _)) _ ((feature_le streamCode_ok ..).trans (by norm_num)))⟩
  have at' {k l : List String} {j n} (h : KeyedAt j k n) (hj : j % 128 = i + 1 := by omega) (sub : k ⊆ l := by exact of_decide_eq_true (by same_terms)) : n.layer % 128 = i + 1 ∧ Keyed l n := ⟨h.1 ▸ hj, h.2.1, sub h.2.2⟩
  have mixing' : Fills (fun n => n.layer % 128 = i + 1 ∧ Keyed (keys.filter (·.toList.head? == some 'm')) n) fun W => Based (tileData room ++ data) W → W.weights = w → Allover (after room i) W r →
      ∀ P ∈ (parts (i + 1)).take 4, lit w (i + 1) P.kind → P.Met W := by
    simp only [parts, List.take, List.forall_mem_cons, k1, show (mixerPart i false).kind = "narrow" from rfl, show (mixerPart i true).kind = "wide" from rfl, k2]
    by_cases c : lit w (i + 1) "through"
    · refine mid.mono (fun _ h => at' h) ?_
      rintro W q - rfl h
      refine ⟨fun _ => met nofun fun e he => ⟨dvd_of ?_, nofun, nofun⟩, by simp [c, k3 c]⟩
      have x := ((h.seat ok e he).x _ (spot hB he).1.row _ (he d)).1; have y := (h.seat ok e he).feature (spot hB he).1.row (he (byte 3)) (he d)
      simp [q e, F.val "state_space", F.val "through", k1, c, ρ, μ, onSlots, mixed]; simp [Source.x, Source.features, x, y]
    have M := F.mamba c; have κ : kindAt (i + 1) (lit w (i + 1) "wide") % 128 = i + 1 ∧ 256 + (i + 1) ≠ kindAt (i + 1) (lit w (i + 1) "wide") := by unfold kindAt; split <;> omega
    refine ((mid.and (Reach.MambaRules.fill (finer := lit w (i + 1) "wide") (ε := number "group_epsilon") (S := after room i) ok few M.1 r short κ.2) fun n a b =>
      (by decide +kernel : ∀ k ∈ ["middle/stream", "middle/x", "middle/features"], k ∉ tableKeys ++ (Super.MambaRules.storeKeys ++ Reach.MambaRules.copies)) _ a.2.2 (b.elim (·.2.2) (·.2.2))).and
      (ending_total (j := kindAt (i + 1) (lit w (i + 1) "wide")) (p := "mamba/add/") (code := cell (256 + (i + 1)) "middle/stream") (Y := middle room i) (old := after room i) (r := onSlots r) (u := Reach.MambaRules.update (256 + (i + 1)) (kindAt (i + 1) (lit w (i + 1) "wide")) (lit w (i + 1) "wide"))
        hB G (mixer_main (lit w (i + 1) "wide")) (fun _ _ _ => short ..) (last_words M.2) (fun a s t _ => Mamba.update_le _ (r (Deal.request a)) (time a s t) M.1.1 M.1.2 M.2) (by cases lit w (i + 1) "wide" <;> decide +kernel)) fun n a b =>
      (by decide +kernel : ∀ k ∈ ["middle/stream", "middle/x", "middle/features"] ++ (tableKeys ++ (Super.MambaRules.storeKeys ++ Reach.MambaRules.copies)), k ∉ ["rest", "root", "factor", "sums"].map ("mamba/add/" ++ ·)) _
        (List.mem_append.2 (a.imp (·.2.2) (·.elim (·.2.2) (·.2.2)))) b.2.2).mono (fun n h => h.elim (·.elim (at' ·) (·.elim (at' ·) (at' · κ.1))) (at' · κ.1)) ?_
    rintro W ⟨⟨q, x⟩, y⟩ based rfl h
    have b : Based Reach.MambaRules.data W := based.mono fun x m => by simp [data, m]
    simp only [ρ, μ, onSlots, mixed, c, Bool.false_eq_true, if_false] at q
    have sp (e) : spell _ 0 14 = _ := (q e).1.2.1 (code_lt _).1 (code_lt _).2
    have f : Formed (cell (256 + (i + 1)) "middle/stream") (middle room i) room W := fun e he =>
      ⟨⟨(q e).1.1 _, (q e).2.1.trans (congrArg (· - 8194) (sp e).symm)⟩, (q e).2.2.trans (forms_val streamCode_ok ((q e).1.1 _) (sp e) (Nat.lt_succ_of_le (he _))).symm⟩
    obtain ⟨⟨x1, x2⟩, x3, x4⟩ := x b rfl (fun _ => G.least) h
    have y := y rfl (h.seat ok) (fun e he => Reach.MambaRules.forces ok few b M.1.1 M.1.2 x1 x2 (fun _ => G.least) (h _) (at_all ok he)) f fun e _ => sp e
    have z : (mixerPart i (lit W.weights (i + 1) "wide")).Met W := ⟨held (List.forall_mem_cons.2 ⟨y.1, fun _ m => x2.of_all (List.mem_append_left _ m)⟩)
      (.all (List.forall_mem_cons.2 ⟨.all fun _ m => x2.of_all (List.mem_append_right _ m), List.forall_mem_singleton.2 y.2⟩)), x4⟩
    refine ⟨fun _ => met nofun fun e he => ⟨dvd_of ?_, nofun, nofun⟩, fun _ => ⟨held (fun _ m => x1.of_all (List.mem_append_left _ m))
      (.all (List.forall_mem_cons.2 ⟨fun e _ => laid_of (q e).1.1 nofun nofun, List.forall_mem_singleton.2 (.all fun _ m => x1.of_all (List.mem_append_right _ m))⟩)), x3⟩,
      by revert z; cases lit W.weights (i + 1) "wide" <;> simp +contextual⟩
    simp [f e he, F.val "state_space", F.val "through", k1, c, mixing, site, Site.value]
  suffices Fills (fun n => n.layer % 128 = i + 1 ∧ Keyed (keys.filter (!·.toList.head? == some 'm')) n) fun W => Based (tileData room ++ data) W → W.weights = w → Allover (middle room i) W μ →
      Formed (cell (i + 1) "stream") (after room (i + 1)) room W → Spelt (cell (i + 1) "stream") room W (onSlots fun ρ => closed w (i + 1) (μ ρ)) → ∀ P ∈ (parts (i + 1)).drop 4, lit w (i + 1) P.kind → P.Met W by
    refine (mixing'.and this fun n a b => by have := (List.mem_filter.1 b.2.2).2; rw [(List.mem_filter.1 a.2.2).2] at this; cases this).mono (fun n h => h.elim (fun a => ⟨a.1, a.2.1, (List.mem_filter.1 a.2.2).1⟩) fun a => ⟨a.1, a.2.1, (List.mem_filter.1 a.2.2).1⟩) ?_
    rintro W ⟨x, y⟩ based rfl h f s
    have x := x based rfl h
    exact (List.forall_mem_append (l₁ := (parts (i + 1)).take 4) (l₂ := (parts (i + 1)).drop 4)).2 ⟨x, y based rfl (fun z => (middle_forced ok few based G F (fun P a b => (x P a b).1) (h z)).1) f s⟩
  clear mid mixing'; clear_value ρ μ; unfold closed
  simp only [parts, List.drop, List.forall_mem_cons, k4]
  by_cases c : lit w (i + 1) "attention" <;> simp only [c, Bool.false_eq_true, if_true, if_false]
  · have M := F.attention c
    refine ((AttentionRules.fill (i := 256 + (i + 1)) (Y := middle room i) ok hS M μ m).and (ending_total (j := 256 + (i + 1)) (p := "attention/add/") (code := cell (i + 1) "stream") (Y := after room (i + 1)) (old := middle room i) (r := onSlots μ) (u := Hybrid.AttentionRules.update room (256 + (i + 1))) hB G mains.2.1 (fun _ _ _ => m ..)
      (List.forall_mem_append.1 M).2 (fun a s t _ => Attention.update_le (X := μ (Deal.request a)) (t := time a s t) M) (by decide +kernel)) fun n a b =>
      (by decide +kernel : ∀ k ∈ AttentionRules.rowKeys ++ AttentionRules.farKeys, k ∉ ["rest", "root", "factor", "sums"].map ("attention/add/" ++ ·)) _ (List.mem_append.2 (a.imp (·.2.2) fun ⟨_, a⟩ => a.2.2)) b.2.2).mono
      (fun _ h => h.elim (·.elim (at' ·) fun ⟨_, a⟩ => at' a (by unfold Reach.farLayer; omega)) (at' ·)) ?_
    rintro W ⟨x, y⟩ based rfl h f s
    have b := based.mono dealt_in; have x := x b rfl h
    have y := y rfl (h.seat ok) (fun e he => AttentionRules.forces ok hS b M x (h _) (at_all ok he)) f s
    exact ⟨fun _ => met (List.forall_mem_cons.2 ⟨y.1, fun _ m => x.of_all (.tail _ m)⟩) (.all (List.forall_mem_cons.2 ⟨x.of_all (.head _), List.forall_mem_singleton.2 y.2⟩)), nofun, nofun⟩
  have M := F.experts c
  refine ((ExpertRules.fill (S := middle room i) (coded := latentForms room (i + 1)) hB M.1 M.2.2.1 (onSlots μ) fun _ _ _ => m ..).appendAt (ending_total (p := "experts/after_experts/") (code := cell (i + 1) "stream") (Y := after room (i + 1)) (old := middle room i) (r := onSlots μ)
    (u := ExpertRules.update room (256 + (i + 1))) hB G mains.2.2 (fun _ _ _ => m ..) (List.forall_mem_append.1 M.1).2 (fun a s t _ => Experts.update_le (x := onSlots μ a s t) M.1 M.2.1) (by decide +kernel))).mono (fun _ h => at' (j := 256 + (i + 1)) h) ?_
  rintro W ⟨x, y⟩ based rfl h f s
  have b : Based ExpertRules.data W := based.mono fun x m => by simp [data, m]
  have x := x b rfl (F.coding c) (h.seat ok)
  have y := y rfl (h.seat ok) (fun e he => ExpertRules.forces (spot hB he).2 b M.1 x (h.seat ok e he) (F.coding c) (spot hB he).1) f s
  exact ⟨nofun, fun _ => met (List.forall_mem_cons.2 ⟨y.1, fun _ m => x.of_all (List.mem_append_right _ m)⟩) (.all (List.forall_mem_cons.2 ⟨.all fun _ m => x.of_all (List.mem_append_left _ m), List.forall_mem_singleton.2 y.2⟩)), nofun⟩
end
variable (ok : Deal.ok) (c : checked) (T : family.Tidy w) (P : once.Passes [] w)
include c T P
omit c P in
theorem whole_on (hi : i < Menu.layers) (x) : w (i + 1) (key x) [0] = 1 → ∀ k ∈ (if x ∈ ["narrow", "wide"] then ["state_space", "layer"] else if x ∈ ["attention", "experts"] then ["layer"] else []), w (i + 1) (key k) [0] ≠ 0 := by
  have s := switches T hi; simp only [List.forall_mem_cons] at s
  split_ifs with y y <;> simp at y ⊢ <;> rcases y with rfl | rfl <;> omega
include ok in
/-- From the live rules of the live kinds to all rules on the rooms. -/
theorem roomed {H : World → Prop} (h : Fills (Keyed keys) fun W => H W → W.weights = w → ∀ i ≤ Menu.layers, ∀ Q ∈ live w i, lit w i Q.kind → Q.Met W)
    (blind : ∀ W W' : World, (∀ m, ¬Keyed keys m → W m = W' m) → ((∀ m l, 2 * |W' m l| < prime) → ∀ m l, 2 * |W m l| < prime) → H W' → H W) :
    Fills (Keyed keys) fun W => H W → W.weights = w → ∀ i ≤ Menu.layers, (family.rules room i).Hold W ∧ (family.promised room i).Hold W := h.clip (marks.alive (ofWeights w)) fun W W' same zero small h y hw i hi => by
  have out (m) (n : ¬Keyed keys m) : W m = W' m := funext fun l => (same m l (absurd · n)).symm
  obtain rfl : W.weights = w := (funext₂ fun _ _ => out ⟨.weight, _, _⟩ (nomatch ·.1)).trans hw
  have al (m l) : marks.alive W m l ↔ marks.alive (ofWeights W.weights) m l := forall₂_congr fun q k => by
    simp only [marks, Option.mem_def, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at k
    obtain ⟨-, x, -, rfl⟩ := k
    refine and_congr .rfl (forall₄_congr fun a b k z => ?_)
    obtain ⟨y, -, u⟩ := List.mem_map.1 (List.of_mem_zip b).1
    rw [← u] at z; split at z; swap; · cases z
    obtain ⟨z, z', rfl⟩ := Option.mem_map.1 z; obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some z'); rfl
  have key {Q ts R} (m : Q ∈ roomy i) (k : (under i Q.kind).cuts marks ⟨.weight, i, key Q.kind⟩ (wholes i Q.kind) ts R) (z : (Q.to ((under i Q.kind).sized (topOf W.weights i))).Met W → (R.to ((under i Q.kind).sized (topOf W.weights i))).Hold W) :=
    Masks.hold_clip (W' := W') k (kind_is T P hi m).1 (fun m l a => same m l fun _ => (al m l).1 a) (fun m l a => zero m l (by_contra fun n => a (by simp [Marks.alive, marks, show ¬(_ ∧ _) from n])) (mt (al m l).2 a))
      ((kind_is T P hi m).2.imp_right fun u => ⟨⟨u.1, List.forall_mem_map.2 (by
        rcases i with _ | i; exacts [List.mem_singleton.1 m ▸ nofun, whole_on T hi _ u.1])⟩,
        _, u.2 W rfl, z (h (blind W W' out small y) rfl i hi _ (parts_to ok ▸ List.mem_map_of_mem m : _ ∈ live _ i) (decide_eq_true u.1))⟩)
  have x Q m := ((of_decide_eq_true c).1 i hi).1 Q m
  have x' Q m := (of_decide_eq_true c).2.2 i hi Q m
  exact ⟨.all (List.forall_mem_map.2 fun Q m => (lifts (hw ▸ T) (hw ▸ P) hi m).back (x' Q m).1 (fun t z => ((x' Q m).2.1 t z).2) (key m (x Q m).1 fun z => Q.to_rules _ ▸ z.1)), .all (List.forall_mem_map.2 fun Q m => have k := key m (x Q m).2.1.1 (·.2)
    .all (List.forall_mem_cons.2 ⟨fun e he => have := k.of_all (.head _) e he; ⟨by simp [List.isEmpty_iff.1 (x Q m).2.1.2], this.2, this.3⟩, List.forall_mem_singleton.2 fun e he =>
      ⟨List.forall_mem_flatMap.2 fun t z => (lifts (hw ▸ T) (hw ▸ P) hi m).zeros t e he ((x' Q m).2.2 t z) fun a y => (k.of_all (.tail _ (.head _)) e he).zero a (List.mem_flatMap.2 ⟨t, z, y⟩), nofun, nofun⟩⟩))⟩
omit c P in
theorem led (hi : i ≤ Menu.layers) {Q} (m : Q ∈ live w i) (u : lit w i Q.kind) : family.on i w (family.lead i) = 1 := by
  have k := List.mem_map_of_mem (f := Part.kind) m; replace u := of_decide_eq_true u
  rcases i with _ | i; · obtain rfl := List.mem_singleton.1 m; exact u
  have s := switches T hi
  change _ ∈ ["layer", "state_space", "narrow", "wide", "attention", "experts"] at k; change w (i + 1) (key "layer") [0] = 1
  generalize Q.kind = x at k u; revert x; simp at s ⊢; omega
theorem stream_short {k} (D : family.Deep w k) (hi : i ≤ k) (u t) : letI := shapeOf w; Short (stream w u i t) ∧ ∀ j, 0 ≤ (stream w u i t).code j ∧ (stream w u i t).code j < 2 ^ 14 := by
  letI := shapeOf w
  rcases i with _ | i; · exact ⟨row_short mains.2.1 (whole_of T P ((D.2 0 (Nat.zero_le _)).trans (if_pos hi))).1.first.1 _, fun _ => code_lt _⟩
  exact ⟨@closed_short _ _ _ _ (bytesOf w (i + 1)) (fit_of T P c (hi.trans D.1) ((D.2 _ (hi.trans D.1)).trans (if_pos hi))) .., fun _ => by simp only [stream, closed]; split <;> exact code_lt _⟩
omit T P in
include ok in
set_option maxRecDepth 2000 in
theorem served (hB : Menu.suits room) : Reach.Served family where
  once _ _ P := P.fills (keys := onceKeys) (of_decide_eq_true c).2.1
  range w u k T P D _ t _ := ⟨fun i hi j _ => (stream_short c T P D hi u t).2 j, by
    rw [Menu.Family.length, if_neg (by exact Bool.false_ne_true)]
    letI := shapeOf w
    have := (stream_short c T P D le_rfl u t).1.features
    rw [width_is T, ← sum_congr rfl fun j m => sum_congr rfl fun x _ => congrArg (· ^ 2) (form_is _ x (Nat.le_of_lt_succ (mem_range.1 m)))] at this
    rw [squares_val (V := ofWeights w) T, show family.head = (List.range 3).map (Hybrid.family.features.getD · (0, [])) from rfl, List.map_map, sum_map_range]
    exact cast (by same_terms) this⟩
  off w T P off := (roomed (H := fun _ => True) ok c T P (.none fun _ _ _ i hi Q m u => by have := T.lead i hi; have := led T hi m u; omega) fun _ _ _ _ => id).imp fun _ h => h trivial
  live w u k T P D hu := by
    letI := shapeOf w; letI := Menu.fold room; letI := Menu.Depth.reach; have := hB.folds; have hw := broad; have d1 : k ≤ Menu.layers := D.1; have := Menu.layers_le
    let R (i ρ) := stream w (u ρ) i
    have G := (whole_of T P ((D.2 0 (Nat.zero_le _)).trans (if_pos (Nat.zero_le _)))).1
    let H (W : World) := Based (Menu.tileData room ++ family.data room) W ∧ Reach.Filled W 8191 u ∧ family.Streamed room W ∧ ∀ i ≤ k, Spelt (cell i "stream") room W (onSlots (R i))
    have each (i) : Fills (Within i) fun W => i ≤ k → H W → W.weights = w → (0 < i → Allover (after room (i - 1)) W (R (i - 1))) → ∀ Q ∈ live w i, lit w i Q.kind → Q.Met W := by
      by_cases hi : i ≤ k; swap; · exact .none fun _ h => absurd h hi
      rcases i with _ | i
      · have o := site_ok (j := 256) (p := "start/") (code := cell 0 "stream") (out := cell 0 "stream/x") mains.2.1
        refine (Site.fill (B := room) (u := .num (2 ^ 12) * .leaf embedded (tok room [d])) (v := number "start_epsilon/low" + .num (2 ^ 48) * number "start_epsilon/high") o.1 o.2.1 (fun a s t c => 2 ^ 12 * onSlots u a s t c) G.first.1 fun a s t =>
          Cut.fits_of (A := 2 ^ 36) (fun c _ => (abs_mul_le le_rfl (hu ..)).trans (by decide)) (by have := G.first.2; simp only [site, across, afterNarrow, width]; omega)).mono
          (fun n h => ⟨by rw [show n.layer = 256 from h.1], h.2.1, (by decide +kernel : ["rest", "root", "factor", "sums"].map ("start/" ++ ·) ⊆ keys) h.2.2⟩) ?_
        rintro W p - h rfl - Q m -
        have p := p (fun e he => by have z := Reach.place he; simp [h.2.1 _ z.1 _ z.2.1 _ z.2.2 _ ((he d).trans fits.1)]; rfl) (fun _ => rfl) G.grain fun e he => ⟨(formed T (by omega) h.2.2.1 e he).1, h.2.2.2 0 hi e he⟩
        exact List.mem_singleton.1 m ▸ met (List.forall_mem_singleton.2 (p.of_all (.head _))) (p.of_all (.tail _ (.head _)))
      letI := bytesOf w (i + 1)
      refine (layer_total (r := R i) ok G (seated hB) (few _) (fit_of T P c (by omega) ((D.2 _ (hi.trans d1)).trans (if_pos hi))) (by omega) fun _ _ => (stream_short c T P D (by omega) ..).1).imp ?_
      rintro W p - h rfl x
      exact p h.1 rfl (x i.succ_pos) (formed T (by omega) h.2.2.1) (h.2.2.2 _ hi)
    refine (roomed (H := H) ok c T P ((Fills.all each fun _ _ _ a b => a.1.symm.trans b.1).mono (fun _ ⟨_, h⟩ => h.2) ?_) fun W W' same small h => ?_).imp fun W p a b x y z => p ⟨a, x, y, fun i hi e he => ?_⟩ b
    · rintro W p h rfl
      have all (i) (hi : i ≤ k) : ∀ Q ∈ live W.weights i, lit W.weights i Q.kind → Q.Met W := by
        induction i using Nat.strong_induction_on with
        | _ i ih => exact p i hi h rfl fun _ ρ => (rows ok c T P hB h.1 D h.2.2.1 (fun a ha s hs r hr x _ c hc => ⟨x ▸ h.2.1 a ha s hs r hr c hc, hu ..⟩) _ (by omega) fun j hj Q m y => (ih j (by omega) (by omega) Q m y).1).1
      exact fun i hi Q m y => all i (by have := D.2 i hi; rw [led T hi m y] at this; omega) Q m y
    · have s (i k) (n : k ∉ keys := by decide +kernel) := same ⟨.cell, i, k⟩ fun a => n a.2
      have y : W.weights = W'.weights := funext₂ fun _ _ => same ⟨.weight, _, _⟩ (nomatch ·.1)
      have b (i x e) : Cell.bits ⟨⟨.cell, i, "stream"⟩, x⟩ W e = Cell.bits ⟨⟨.cell, i, "stream"⟩, x⟩ W' e := funext fun _ => congrFun (s ..) _
      refine ⟨⟨small h.1.small, fun q m => same q.1 (fun a => ?_) ▸ h.1.data q m⟩, by rw [Reach.Filled, show W embedded = W' embedded from s 0 embedded.key]; exact h.2.1, ?_, ?_⟩
      · exact nomatch (of_decide_eq_true (List.all_eq_true.1 all_data q m)).symm.trans a.1
      · simpa only [Menu.Family.Streamed, Menu.stream, Menu.x, Menu.features, Ex.val_leaf, y, b, s _ "stream/x", s _ "stream/features"] using h.2.2.1
      · simpa only [Spelt, cell, b] using h.2.2.2
    have := z i (hi.trans d1) _ (he.update (v := Menu.channel) ((he d).trans fits.1)) (by rw [update_self, ← width_is T]; exact Nat.lt_succ_of_le (he d))
    rw [min_eq_left hi, update_self, Reach.clock_update (by simp), Nemotron.update_other (u := room.card) (by simp)] at this
    exact (congrArg (spell · 0 14) (funext fun _ => by simp [Menu.stream, Cell.bits, cell])).trans this
end KL.Super.Hybrid.Far
