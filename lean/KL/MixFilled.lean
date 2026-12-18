-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixFilled.lean: the format of a frame by kinds gives the filled weights the format of all kinds. -/
import KL.MixTight
import KL.MixBody
import KL.StrictBlank
import KL.Bf16Nearest
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix.Tight
open Finset Function Spec Ends Nemotron _root_.KL.Bf16.Whole
variable {K : Tight} {B : Batch} {T : Tensors} {i : ℕ} {key : String} {nb ne na : ℕ} {q : Manner} {sb : Bool}
/-- What the plainest words of the two kinds keep to. -/
structure Spare (K : Tight) : Prop where
  zero : ∀ i key, key ∉ ["scan_numbers", "live"] → K.spare i key = 0
  small : ∀ i key l, 2 * |K.spare i key l| < prime
  scan : ∀ i (W : World), (∀ n l, 2 * |W n l| < prime) → (∀ key ∈ scanKeys, W.weights i key = K.spare i key) → Lies (K.scan.blank i) W
  many : ∀ i (W : World), K.Z.pinAt i 2 ≤ 1 → (∀ n l, 2 * |W n l| < prime) → (∀ key ∈ manyKeys, W.weights i key = K.spare i key) → Lies (K.experts.blank i) W
  keys : (K.scan.onceKeys ⊆ scanKeys ∧ K.experts.onceKeys = []) ∧ (∀ x ∈ K.scan.adding, x.1 = "scan_out") ∧ ∀ x ∈ K.experts.adding, x.1 ∈ ["latent_out", "shared_down"]
  idle : ∀ w x t d, (w "scan_out" = 0 → K.scan.update w x t d = 0) ∧ (w "latent_out" = 0 → w "shared_down" = 0 → K.experts.update w x t d = 0)
theorem lacks_eq {c} : K.lacks ⟨c, i, key⟩ = decide (key ∈ secondKeys ∧ ¬(K.kind i).halves ∨ key ∈ headKeys ∧ ¬(K.kind i).attends ∨ key ∈ gatedKeys ∧ ¬(K.kind i).gates ∨ key ∈ scanKeys ∧ ¬(K.kind i).scans ∨ key ∈ manyKeys ∧ ¬(K.kind i).picks) := by
  have k : key ∈ secondKeys ∨ key ∈ headKeys ∨ key ∈ gatedKeys ∨ key ∈ scanKeys ∨ key ∈ manyKeys → key ∉ lastingKeys := by simp only [← List.mem_append]; revert key; decide
  simp only [lacks, lacking, List.mem_append, List.mem_ite_nil_left, decide_eq_decide]; tauto
theorem core_lacks : K.core.lacks = K.lacks := rfl
theorem filled_has (h : K.gone ⟨.weight, i, key⟩ = false) : K.filled T i key = T i key := by
  simp only [gone, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h; funext l; simp [filled, h]
theorem filled_spare (h : K.lacks ⟨.weight, i, key⟩) (n : key ∉ ["all/tenants", "numbers2", "sources", "turn_q", "turn_k"]) : K.filled T i key = K.spare i key := by
  simp only [List.mem_cons, not_or] at n; funext l; simp [filled, h, n]
theorem mem_layers {α} {f : ℕ → List α} {x} (hi : i < K.Z.layers) (m : x ∈ f i) : x ∈ K.layers f := List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, m⟩
theorem all_layers {α} {f : ℕ → List α} {P : α → Prop} (h : ∀ i < K.Z.layers, ∀ x ∈ f i, P x) : ∀ x ∈ K.layers f, P x := List.forall_mem_flatMap.2 fun i m => h i (List.mem_range.1 m)
theorem ok_is (ok : K.ok B) : (∀ i < K.Z.layers, (K.kind i).mixes ∧ (¬(K.kind i).gates → 2 ≤ K.Z.pinAt i 0) ∧ (¬(K.kind i).attends → K.Z.pinAt i 1 = 0) ∧ (¬(K.kind i).picks → K.Z.pinAt i 2 ≤ 1 ∧ K.Z.pinAt i 3 = 0)) ∧
    ((∀ x ∈ K.core.sets, (!K.gone ⟨.weight, x.layer, x.key⟩) = true) ∧ K.core.once.only (!K.gone ·)) ∧ (K.core.rules B).reads (!K.gone ·) ∧ (∀ x ∈ K.core.long B, (!K.gone x.1) = true) ∧ (∀ i ≤ K.Z.layers, ∀ n ∈ (probedEx K.Z B i).ex.names, (!K.gone n) = true) ∧
    (¬K.Z.bound ∧ 0 < K.Z.turns) ∧ K.Z.pieced fun _ => 4 := by
  simpa only [Tight.ok, decide_eq_true_eq, List.all_eq_true] using ok
theorem small (sp : K.Spare) (h : ∀ i key l, 2 * |T i key l| < prime) (i key l) : 2 * |K.filled T i key l| < prime := by
  have a (c : Prop) [Decidable c] : 2 * |if c then (2 : ℤ) ^ 69 else 0| < prime := by split <;> simp [prime_val]
  have k {c : Prop} [Decidable c] {x y : ℤ} (hx : 2 * |x| < prime) (hy : 2 * |y| < prime) : 2 * |if c then x else y| < prime := by split <;> assumption
  exact k (k (h ..) (a _)) (k (h ..) (k (h ..) (k (a _) (k (lt_trans (mul_lt_mul_of_pos_left (abs_limbOf (Nat.mod_lt _ (by norm_num)) _) two_pos) (by norm_num [prime_val])) (sp.small ..)))))
theorem bit_limbs (c : Prop) [Decidable c] {k} (hk : k < 4) : (if c ∧ k = 1 then (2 : ℤ) ^ 69 else 0) = limbOf (if c then 16256 else 0) k := by by_cases c <;> simp only [*, true_and, false_and, if_true, if_false] <;> revert k <;> decide +kernel
theorem bit_has (c : Prop) [Decidable c] {Q : Among} (h : Q.least = 0 ∧ Q.most = 1 ∧ Q.unit = 0) : Q.has (if c then 16256 else 0) := by
  simp only [Among.has, h, decide_eq_true_eq]; by_cases c <;> simp only [*, if_true, if_false] <;> decide +kernel
theorem has_of {c} (m : key ∈ secondKeys ∧ (K.kind i).halves ∨ key ∈ headKeys ∧ (K.kind i).attends ∨ key ∈ gatedKeys ∧ (K.kind i).gates) : K.gone ⟨c, i, key⟩ = false := by
  have k : ∀ key ∈ secondKeys ++ headKeys ++ gatedKeys, (key ∈ secondKeys → key ∉ headKeys ++ gatedKeys) ∧ (key ∈ headKeys → key ∉ gatedKeys) ∧ key ∉ "all/tenants" :: (scanKeys ++ manyKeys) := by decide +kernel
  have := k key (by simp only [List.mem_append]; tauto); simp only [List.mem_append, List.mem_cons] at this
  simp only [gone, lacks_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
set_option maxHeartbeats 4000000 in
/-- **The filled weights have the format of all kinds.** -/
theorem whole (sp : K.Spare) (ok : K.ok B) (z : K.Z.ok B) (lone : ∀ i, K.Z.hidden i = 0) (t : K.scan.Total K.Z B "norm1" "numbers1" 547 ∧ K.experts.Total K.Z B "norm2" "numbers2" 266)
    (F : K.core.Format (K.frame B nb ne na q sb) T) : K.full.core.Format (K.frame B nb ne na q sb) (K.filled T) := by
  obtain ⟨kinds, ⟨hs, only⟩, -, -, -, ⟨near, some⟩, cut⟩ := ok_is ok; obtain ⟨sets, V, D, rfl, R⟩ := F
  generalize hX : K.frame B nb ne na q sb = X at *; have hZ : K.Z = X.Z := hX ▸ rfl; rw [hZ] at kinds near some cut lone
  replace near : X.Z.bound = false := by simpa using near
  have tiny := small sp fun i key => D.1 ⟨.weight, i, key⟩
  let A : World := fun n => if n.kind = .weight then K.filled V.weights n.layer n.key else 0
  have tinyA (n l) : 2 * |A n l| < prime := by simp only [A]; split; exacts [tiny .., by simp [prime_val]]
  have bs (i) (c : ¬(K.kind i).scans) := t.1.blank A i (sp.scan i A tinyA fun key m => filled_spare (key := key) (by simp [lacks_eq, m, c]) (by clear * - m; revert key; decide))
  have be (i) (hi : i < K.Z.layers) (c : ¬(K.kind i).picks) := t.2.blank A i (sp.many i A (hZ ▸ ((kinds i (hZ ▸ hi)).2.2.2 c).1) tinyA fun key m => filled_spare (key := key) (by simp [lacks_eq, m, c]) (by clear * - m; revert key; decide))
  choose! G tinyG fills using fun i c => (bs i c).2
  let U : World := fun n => if n.kind = .weight then K.filled V.weights n.layer n.key else if n.kind = .cell ∧ K.lacks n then
    if n.key ∈ scanKeys then G n.layer n else if n.key = "turn/hot" then fun l => if l = [0, 0] then 1 else 0 else if n.key = "numbers2/limbs0" then V ⟨.cell, n.layer, "numbers1/limbs0"⟩ else if n.key = "numbers2/limbs1" then V ⟨.cell, n.layer, "numbers1/limbs1"⟩ else 0 else V n
  have e : U.weights = K.filled V.weights := rfl
  have same (n) (m : K.gone n = false) : U n = V n := by
    obtain ⟨a, b, c⟩ := n; simp only [U]; split; · cases ‹a = _›; exact filled_has m
    rw [if_neg fun y => by simp [gone, y.2] at m]
  have data (n : Nm) (m : n.kind = .data) : U n = V n := by simp [U, m]
  have D' : Based X.onceData U := ⟨fun n l => by
    simp only [U]; split_ifs with a b c; any_goals exact D.1 ..
    exacts [tiny .., tinyG _ (by obtain ⟨_, i, k⟩ := n; have := b.2; rw [lacks_eq] at this; revert this; have : k ∉ secondKeys ++ headKeys ++ gatedKeys ++ manyKeys := (by replace c : k ∈ scanKeys := c; clear * - c; revert k; decide); simp_all) .., by dsimp only; split <;> simp [prime_val], by simp [prime_val]],
    fun x m l y => data _ (once_kind x m) ▸ D.2 x m l y⟩
  have R₁ := Core.kept_iff.1 (R.of_all (.head _)); rw [core_lacks] at R₁
  have R₂ : K.core.once.Hold U := .alike (fun n m => same n (by simpa using m)) only (R.of_all (.tail _ (.head _)))
  have entire {Q : Rules} (h : (Q.without K.lacks).Hold V) (b : Q.bits = []) (c : ∀ n ∈ Q.names, K.gone n = false) : Q.Hold U :=
    (h.whole b fun n m => (Bool.or_eq_false_iff.1 (c n m)).1).congr b fun n m => same n (c n m)
  have one {Q : Rules} (h : (Q.without K.lacks).Hold V) {a} (m : a ∈ Q.zero) (c : ∀ n ∈ a.names, K.gone n = false) (x) (o : Ok x) : prime ∣ a.val U x :=
    a.val_congr x (fun n k => same n (c n k)) ▸ (h x o).zero a (List.mem_filter.2 ⟨m, List.all_eq_true.2 fun n k => by simp [(Bool.or_eq_false_iff.1 (c n k)).1]⟩)
  have up (n f) : (Ex.upTo n f).names = (List.range n).flatMap fun k => (f k).names := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.names]
  have add (a b : Ex) : (a + b).names = a.names ++ b.names ∧ (a * b).names = a.names ++ b.names ∧ (a - b).names = a.names ++ b.names ∧ (1 : Ex).names = [] := ⟨rfl, rfl, rfl, rfl⟩
  have cn (i key ixs u n) : n ∈ (counted i key ixs u).names ↔ n = ⟨.weight, i, key⟩ := by simp [counted, up, add, Ex.names, List.range_succ]
  have free {c i key} (m : key ∉ "all/tenants" :: (secondKeys ++ headKeys ++ gatedKeys ++ scanKeys ++ manyKeys)) : K.gone ⟨c, i, key⟩ = false := by simp only [List.mem_cons, List.mem_append, not_or] at m; simp [gone, lacks_eq, m]
  have none {i key} (c : K.lacks ⟨.weight, i, key⟩) (n : key ∉ ["all/tenants", "numbers2", "sources", "turn_q", "turn_k", "scan_numbers", "live"]) : U ⟨.weight, i, key⟩ = 0 :=
    (filled_spare c fun m => n (by revert m; simp; tauto)).trans (sp.zero _ _ fun m => n (by revert m; simp; tauto))
  have nil {i key ixs u x} (h : U ⟨.weight, i, key⟩ = 0) : (counted i key ixs u).val U x = 0 := by simp [counted, h]
  have old {i s} (m : X.among i s ∈ X.sets) (c : K.gone ⟨.weight, i, s.1⟩ = false) : (X.among i s).Holds (K.filled V.weights) := by
    have := sets _ (List.mem_append_left _ (Core.present_iff.2 ⟨m, by rw [(among_is ..).1, (among_is ..).2.1]; exact (Bool.or_eq_false_iff.1 c).1⟩))
    intro x o; simpa only [among_is, filled_has c] using this x o
  have lay {i s} (hi : i < X.Z.layers) (m : s ∈ Bf16.shapes X.Z i) : X.among i s ∈ X.sets := List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem (List.mem_append_left _ m)⟩)
  have two {i} (c : ¬(K.kind i).halves) : U ⟨.weight, i, "numbers2"⟩ = U ⟨.weight, i, "numbers1"⟩ ∧ U ⟨.cell, i, "numbers2/limbs0"⟩ = U ⟨.cell, i, "numbers1/limbs0"⟩ ∧ U ⟨.cell, i, "numbers2/limbs1"⟩ = U ⟨.cell, i, "numbers1/limbs1"⟩ := by
    rw [same ⟨.weight, i, "numbers1"⟩ (free (by decide)), same ⟨.cell, i, "numbers1/limbs0"⟩ (free (by decide)), same ⟨.cell, i, "numbers1/limbs1"⟩ (free (by decide))]
    refine ⟨funext fun l => ?_, ?_, ?_⟩ <;> simp [U, filled, lacks_eq, c, secondKeys, scanKeys, World.weights]
  have src {i} (c : ¬(K.kind i).attends) (h s k) (hk : k < 4) : U ⟨.weight, i, "sources"⟩ [h, s, k] = limbOf (if s = 0 then 16256 else 0) k := by
    rw [← bit_limbs _ hk]; simp [U, filled, lacks_eq, c, headKeys]
  have split {i} (h : X.fixed i) (j) (lt : j < 2) {e} (he : Ok e) : Frame.splits (4 : ℕ) (X.Z.valueAt X.Z.rows (.mk fun _ => X.Z.made) j 0 (e X.Z.turn) (e pair) (e trig)) := by
    obtain ⟨rows, this⟩ := of_decide_eq_true cut h.1; have a : e X.Z.turn < X.Z.turns := Nat.lt_of_le_sub_one some (he _); have b : e pair ≤ 63 := he _; have c : e trig ≤ 1 := he _
    simp only [Frame.piecedBy, Frame.rowsSplit, Frame.columnsSplit, List.all_map, List.all_flatMap, List.all_eq_true, comp_def, id, Task.spawn, Bool.and_eq_true, List.mem_range] at this
    have := this j (by simp; omega) _ (List.length_pos_iff.2 rows) (e pair) (by omega) _ a
    generalize e trig = y at c; interval_cases y; exacts [Frame.splits_of le_rfl this.1, Frame.splits_of le_rfl this.2]
  have turn {i} (c : ¬(K.kind i).attends) (h : X.fixed i) (j) (lt : j < 2) (t p c u m) : U.weights i (turnKey j) [t, p, c, u, m] = limbOf (Frame.pieceOf (X.Z.valueAt X.Z.rows (.mk fun _ => X.Z.made) j 0 t p c) u % 2 ^ 16) m := by
    interval_cases j <;> simp [e, filled, lacks_eq, headKeys, turnKey, h.1, hZ, *]
  have set {i} (c : ¬(K.kind i).attends) (h : X.fixed i) (j) (lt : j < 2) : Among.Holds ⟨i, turnKey j, each [X.Z.turn, pair, trig, half], -(4 : ℕ), (4 : ℕ), 52⟩ U.weights := fun x he => by
    have := (of_decide_eq_true (split h j lt he)).1 (x half) (Nat.lt_succ_of_le (he _))
    exact ⟨_, this.1, this.2, fun m _ => by simp only [vals_each, List.map, List.cons_append, List.nil_append, turn c h j lt, Nat.mod_eq_of_lt this.1]⟩
  have zeroed {Q : Among} (h : U ⟨.weight, Q.layer, Q.key⟩ = 0) (r : Q.least ≤ 0 ∧ 0 ≤ Q.most) : Q.Holds (K.filled V.weights) := fun x _ => ⟨0, by norm_num, by simp [Among.has, Spec.limbed, limbOf]; omega, fun k _ => by
    rw [show K.filled V.weights Q.layer Q.key = 0 from h]; simp [limbOf]⟩
  have cells {i} (c : ¬(K.kind i).attends) : (∀ k, U ⟨.cell, i, "turn/hot"⟩ [0, k] = if k = 0 then 1 else 0) ∧ U ⟨.cell, i, "group/heard"⟩ = 0 := by constructor <;> simp [U, lacks_eq, c, headKeys, scanKeys]
  have still {i j} (c : ¬(K.kind i).attends) (f : X.Z.fixes = []) : U ⟨.weight, i, turnKey j⟩ = 0 := funext fun l => by unfold turnKey; split <;> simp [U, filled, lacks_eq, headKeys, c, f, hZ, sp.zero]
  have scanned {i} (c : ¬(K.kind i).scans) : (K.scan.once i).Hold U := fills i c U (fun ⟨a, b, k⟩ ⟨x, y, u⟩ => by cases x; cases y; have := sp.keys.1.1 u; simp [U, lacks_eq, this, c]) rfl
  have picked {i} (hi : i < K.Z.layers) (c : ¬(K.kind i).picks) : (K.experts.once i).Hold U := let ⟨_, _, f⟩ := (be i hi c).2; f U (fun n y => by have := y.2.2; rw [sp.keys.1.2] at this; cases this) rfl
  have at' (i key) : K.filled V.weights i key = U ⟨.weight, i, key⟩ := rfl
  have fr (c i) : ∀ key ∈ ["head/unused", "head/lines", "ends/odd", "turn/live", "turn/table", "turn/uses", "turn/still", "group/hot", "group/live", "group/reads", "width/live", "width/odd", "embedding/lines", "pin/unused", "pin/groups", "pin/rows"], K.gone ⟨c, i, key⟩ = false :=
    fun key m => free (by clear * - m; revert key; decide +kernel)
  simp only [List.forall_mem_cons] at fr; clear_value U
  refine ⟨List.forall_mem_append.2 ⟨fun x m => ?_, List.forall_mem_flatMap.2 fun i m => List.forall_mem_cons.2 ⟨?_, ?_⟩⟩, U, D', e, .all (List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 (.all (List.forall_mem_flatMap.2 fun i m => ?_))⟩)⟩
  · rcases List.mem_append.1 m with y | y; swap
    · obtain ⟨s, b, rfl⟩ := List.mem_map.1 y; exact old m (free (by clear * - b; revert s; simp [lastShapes, endShapes, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys]))
    obtain ⟨i, a, y⟩ := List.mem_flatMap.1 y; obtain ⟨s, b, rfl⟩ := List.mem_map.1 y; replace a := List.mem_range.1 a
    replace b : s ∈ Bf16.shapes X.Z i := by simpa [words, near] using b
    cases c : K.lacks ⟨.weight, i, s.1⟩; · exact old m (by rw [gone, c]; clear * - b lone; revert s; simp +contextual [Bf16.shapes, lone, or_imp])
    by_cases n : s.1 ∈ ["numbers2", "sources", "turn_q", "turn_k"]; swap
    · refine zeroed (by rw [(among_is ..).1, (among_is ..).2.1]; exact none c (by clear * - b n lone; revert s; simp +contextual [Bf16.shapes, lone, or_imp])) (by unfold Bf16.Whole.among; split_ifs <;> simp)
    have k : s = ("numbers2", each [number, piece]) ∨ s = ("sources", each [X.Z.head, X.Z.source]) ∨ ∃ j < 2, s = (turnKey j, each [X.Z.turn, pair, trig, half]) := by
      clear * - b n lone; revert s; simp [Bf16.shapes, lone, turnKey, Nat.lt_succ_iff, Nat.le_one_iff_eq_zero_or_eq_one]
    rcases k with rfl | rfl | ⟨j, lt, rfl⟩
    · have := old (lay a (s := ("numbers1", each [number, piece])) (by simp [Bf16.shapes])) (free (by decide)); have y := (two (i := i) (by simpa [lacks_eq, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys] using c)).1
      intro x o; simpa [Bf16.Whole.among, at', y, Among.has] using this x o
    · have y := src (i := i) (by simpa [lacks_eq, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys] using c)
      exact fun x o => ⟨if x X.Z.source = 0 then 16256 else 0, by split <;> norm_num, bit_has _ (by simp [Bf16.Whole.among]), fun k hk => by simpa [among_is, at'] using y _ _ k hk⟩
    have g : ¬(K.kind i).attends := by unfold turnKey at c; split at c <;> simpa [lacks_eq, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys] using c
    by_cases h : X.fixed i; · rw [among_turn h]; simpa [near, e] using set g h j lt
    refine zeroed ?_ (by unfold Bf16.Whole.among; split_ifs <;> simp)
    rw [(among_is ..).1, (among_is ..).2.1]; exact still g (by simpa [fixed, near] using h)
  · by_cases c : (K.kind i).attends; swap; · exact zeroed (none (by simp [lacks_eq, Plan.bits, headKeys, c]) (by simp [Plan.bits])) (by simp [Plan.bits])
    have y : (K.at i).bits i ∈ K.core.sets := mem_layers (List.mem_range.1 m) (List.mem_append_left _ (by rw [if_pos c]; exact .head _))
    have := sets _ (List.mem_append_right _ y); unfold Among.Holds at this ⊢; rwa [← filled_has (T := V.weights) (by simpa using hs _ y)] at this
  · have own (P) (y : P ∈ (K.at i).parts) : ∀ x ∈ P.sets i, x.Holds (K.filled V.weights) := fun x k => by
      have y : x ∈ K.core.sets := mem_layers (List.mem_range.1 m) (List.mem_append_right _ (List.mem_flatMap.2 ⟨P, y, k⟩))
      have := sets _ (List.mem_append_right _ y); unfold Among.Holds at this ⊢; rwa [← filled_has (T := V.weights) (by simpa using hs _ y)] at this
    refine List.forall_mem_flatMap.2 (List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩)
    · by_cases c : (K.kind i).scans; exacts [own _ (by simp [plan, c]), (bs i c).1]
    · by_cases c : (K.kind i).picks; exacts [own _ (by simp [plan, c]), (be i (List.mem_range.1 m) c).1]
  swap
  · have hi := List.mem_range.1 m; have L r (y) : Rules.Hold r U := R₂.of_all (mem_layers hi y)
    refine List.forall_mem_cons.2 ⟨fun x o => ⟨?_, nofun, nofun⟩, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩
    · have y := (L _ (.head _) x o).zero; unfold Plan.narrowed at y ⊢; dsimp only at y ⊢; split; swap; · nofun
      rename_i thin; rw [if_pos (by exact thin)] at y
      simp only [full, plan, Plan.parts, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall_mem_map, List.forall_mem_append] at y ⊢
      refine ⟨fun a k => ?_, fun a k => ?_⟩
      · by_cases c : (K.kind i).scans; · exact y.1 a (by simpa [c] using k)
        rw [Ex.val_mul, nil (by rw [sp.keys.2.1 a k]; exact none (by simp [lacks_eq, scanKeys, c]) (by simp))]; simp
      by_cases c : (K.kind i).picks; · exact y.2 a (by simpa [c] using k)
      have := sp.keys.2.2 a k; rw [Ex.val_mul, nil (none (by simp only [List.mem_cons, List.not_mem_nil, or_false] at this; rcases this with y | y <;> simp [y, lacks_eq, manyKeys, c]) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at this; rcases this with y | y <;> simp [y]))]; simp
    · by_cases c : (K.kind i).scans; · exact L _ (.tail _ (List.mem_map_of_mem (f := (·.once i)) (a := K.scan) (by simp [plan, c])))
      exact scanned c
    by_cases c : (K.kind i).picks; · exact L _ (.tail _ (List.mem_map_of_mem (f := (·.once i)) (a := K.experts) (by simp [plan, c])))
    exact picked hi c
  have norm {i key} (h : ((X.normOnce i key).without K.lacks).Hold V) (c : K.gone ⟨.weight, i, key⟩ = false ∧ K.gone ⟨.cell, i, key ++ "/limbs0"⟩ = false ∧ K.gone ⟨.cell, i, key ++ "/limbs1"⟩ = false) : (X.normOnce i key).Hold U :=
    entire h rfl (by simp +contextual [normOnce, Rules.names, Rules.all, room, up, add, Ex.names, Model.is, cn, or_imp, forall_and, c])
  refine .all (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨entire (R₁.part (.head _)) rfl ?_, List.forall_mem_map.2 fun i m => ?_⟩,
    List.forall_mem_cons.2 ⟨norm (R₁.part (by simp)) ⟨free (by decide), free (by decide), free (by decide)⟩, List.forall_mem_singleton.2 ?_⟩⟩)
  · simp +contextual [vocabularyOnce, Rules.names, add, Ex.names, datum, cn, or_imp, forall_and, fr]
  · have L := R₁.part (R := X.layerOnce i) (.tail _ (List.mem_append_left _ (List.mem_map_of_mem m)))
    have N := norm (L.part (.head _)) ⟨free (by decide), free (by decide), free (by decide)⟩
    refine .all (List.forall_mem_cons.2 ⟨N, List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨by rw [near]; exact fun _ _ => ⟨nofun, nofun, nofun⟩, List.forall_mem_singleton.2 ?_⟩⟩⟩⟩)
    · by_cases c : (K.kind i).halves; · exact norm (L.part (.tail _ (.head _))) ⟨has_of (.inl ⟨by decide, c⟩), has_of (.inl ⟨by decide, c⟩), has_of (.inl ⟨by decide, c⟩)⟩
      obtain ⟨a, b, d⟩ := two c
      exact fun x o => ⟨by simpa [normOnce, Rules.all, room, counted, a, b, d] using (N x o).zero, nofun, by simpa [normOnce, Rules.all, room, b, d] using (N x o).within⟩
    · by_cases c : (K.kind i).attends; · exact entire (L.part (.tail _ (.tail _ (.head _)))) rfl (by simpa [Rules.names, add, Ex.names, cn] using has_of (.inr (.inl ⟨by decide, c⟩)))
      refine fun x o => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩
      rw [Ex.val_sub, Ex.val_sum, sum_range_succ', sum_eq_zero fun j _ => by simp [counted, Ex.val_upTo, sum_range_succ, src c, limbOf]]
      simp only [counted, Ex.val_upTo, sum_range_succ, Ex.val_mul, Ex.val_num, Ex.val_leaf, vals_append, vals_each, List.map, update_self, vals_cons, vals_nil, Ix.val_num, List.cons_append, List.nil_append, Ex.val_one]
      rw [src c _ _ 0 (by norm_num), src c _ _ 1 (by norm_num), src c _ _ 2 (by norm_num), src c _ _ 3 (by norm_num), range_zero, sum_empty]; decide +kernel
    split; swap; · exact fun _ _ => ⟨nofun, nofun, nofun⟩
    rename_i h; by_cases c : (K.kind i).attends
    · have y := L.part (R := if X.fixed i then X.Z.turnRules i else {}) (by simp); rw [if_pos h] at y
      have k (j) : K.gone ⟨.weight, i, turnKey j⟩ = false := has_of (.inr (.inl ⟨by unfold turnKey; split <;> decide, c⟩))
      have hot : K.gone ⟨.cell, i, "turn/hot"⟩ = false := has_of (.inr (.inl ⟨by decide, c⟩))
      refine entire y (by unfold Frame.turnRules; split_ifs <;> rfl) ?_
      unfold Frame.turnRules; split_ifs <;> simp +contextual [Rules.names, Frame.turnRule, Frame.total, Frame.picked, Frame.hot, up, add, Ex.names, cn, or_imp, forall_and, k, hot, fr]
    refine Frame.row_meets (r := 0) (List.length_pos_iff.2 (of_decide_eq_true cut h.1).1) (D'.mono fun _ m => .tail _ (List.mem_append_left _ m)) (cells c).1 fun j lt x he => ?_
    obtain ⟨y, -, v, u⟩ := total_val (X := X) (W := U) (set c h j lt) le_rfl he
    obtain ⟨p, r⟩ := of_decide_eq_true (split h j lt he)
    have n (u) (lt' : u < 2) : numbers U.weights i (turnKey j) [x X.Z.turn, x pair, x trig, u] = Spec.limbed (limbOf (Frame.pieceOf (X.Z.valueAt X.Z.rows (.mk fun _ => X.Z.made) j 0 (x X.Z.turn) (x pair) (x trig)) u)) / 2 ^ 133 := by
      rw [numbers_eq]; congr 3; funext m; exact (turn c h j lt ..).trans (by rw [Nat.mod_eq_of_lt (p u lt').1])
    rw [n 0 two_pos, n 1 one_lt_two, ← add_div, ← Int.cast_add, r, div_eq_div_iff (by positivity) (by positivity)] at u
    obtain rfl : y = X.Z.valueAt X.Z.rows (.mk fun _ => X.Z.made) j 0 (x X.Z.turn) (x pair) (x trig) := by norm_cast at u; omega
    exact v.symm.dvd
  have S := R₁.part (R := X.strictOnce) (by simp)
  refine .all (List.forall_mem_cons.2 ⟨fun x o => ⟨?_, nofun, nofun⟩, List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 fun x o => ⟨?_, nofun, nofun⟩⟩⟩⟩)
  · have y := @one _ (S.part (.head _)); unfold Frame.routerRules at y ⊢; dsimp only at y ⊢; split; swap; · nofun
    rename_i r; rw [if_pos r] at y
    refine List.forall_mem_map.2 fun i m => ?_
    by_cases c : (K.kind i).gates; · exact y (List.mem_map_of_mem m) (by simpa [add, cn, or_imp, forall_and] using ⟨has_of (.inr (.inr ⟨by decide, c⟩)), has_of (.inr (.inr ⟨by decide, c⟩))⟩) x o
    rw [Ex.val_mul, nil (key := "router") (none (by simp [lacks_eq, c, gatedKeys]) (by simp))]; simp
  · have y := S.part (R := X.Z.groupRules) (by simp); unfold Frame.groupRules at y ⊢; split; swap; · exact fun _ _ => ⟨nofun, nofun, nofun⟩
    rename_i r; rw [if_pos r] at y
    refine .all (List.forall_mem_cons.2 ⟨entire (y.part (.head _)) rfl (by simp [Rules.names, Frame.counting, add, Ex.names, or_imp, forall_and, fr]), List.forall_mem_map.2 fun i m => ?_⟩)
    by_cases c : (K.kind i).attends
    · have g (a) : ∀ key ∈ ["group/heard", "sources", "o"], K.gone ⟨a, i, key⟩ = false := fun key m => has_of (.inr (.inl ⟨by clear * - m; revert key; decide, c⟩))
      simp only [List.forall_mem_cons] at g
      exact entire (y.part (.tail _ (List.mem_map_of_mem m))) rfl (by simp +contextual [Rules.names, Frame.groupLayer, Frame.heard, Frame.due, Frame.counting, near, add, Ex.names, cn, or_imp, forall_and, g, fr])
    have a := (cells c).2
    have b := none (i := i) (key := "o") (by simp [lacks_eq, c, headKeys]) (by simp)
    exact fun x o => ⟨by simp [Frame.groupLayer, Frame.heard, near, a, nil b], nofun, by simp [Frame.groupLayer, near, a]⟩
  · have y := S.part (R := X.Z.widthRules X.ends.word) (by simp); unfold Frame.widthRules at y ⊢; split; swap; · exact fun _ _ => ⟨nofun, nofun, nofun⟩
    rename_i r; rw [if_pos r] at y
    have live : K.gone ⟨.cell, 0, "width/live"⟩ = false := free (by decide)
    have first : K.gone ⟨.weight, 0, X.Z.firstNorm⟩ = false := by unfold Frame.firstNorm; split <;> exact free (by decide)
    have eq (x) (o : Ok x) (i key) (m : (i, key) ∈ X.Z.norms) (c : K.gone ⟨.weight, i, key⟩ = false) : prime ∣ (Frame.normTotals (i, key) - Frame.normTotals (0, X.Z.firstNorm)).val U x := by
      rw [Frame.norms_eq] at m; rcases List.mem_cons.1 m with m | m; · rw [m]; simp
      exact one y (by simp only [List.mem_append]; exact .inl (.inl (.inr (List.mem_map_of_mem m)))) (by simp [Frame.normTotals, add, Ex.names, cn, or_imp, forall_and, c, first]) x o
    refine fun x o => ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨fun a m => one y (by simp only [List.mem_append]; exact .inl (.inl (.inl m))) ?_ x o, List.forall_mem_map.2 fun ⟨i, key⟩ m => ?_⟩,
      List.forall_mem_flatMap.2 fun i hi => List.forall_mem_map.2 fun a m => ?_⟩, fun a m => one y (List.mem_append_right _ m) ?_ x o⟩, nofun, fun a m => ?_⟩
    · revert a; simp +contextual [Frame.live, datum, add, Ex.names, cn, or_imp, forall_and, live, first, fr]
    · replace m := List.mem_of_mem_tail m
      cases c : K.gone ⟨.weight, i, key⟩; · exact eq x o i key m c
      rcases Frame.mem_norms.1 m with ⟨hi, rfl | rfl⟩ | ⟨rfl, rfl⟩; · rw [free (by decide)] at c; cases c
      · have := eq x o i _ (Frame.mem_norms.2 (.inl ⟨hi, .inl rfl⟩)) (free (by decide))
        simpa [Frame.normTotals, counted, (two (i := i) (by simpa [gone, lacks_eq, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys] using c)).1] using this
      rw [free (by decide)] at c; cases c
    · have k : a.1 ∈ ["o", "down", "routed_down"] := by revert a; simp [Frame.adding, lone]
      cases c : K.lacks ⟨.weight, i, a.1⟩
      · exact one y (by simp only [List.mem_append]; exact .inl (.inr (List.mem_flatMap.2 ⟨i, hi, List.mem_map_of_mem m⟩))) (by
          have : K.gone ⟨.weight, i, a.1⟩ = false := by rw [gone, c]; revert k; generalize a.1 = s; revert s; simp
          simp [Frame.live, add, Ex.names, cn, or_imp, forall_and, live, this]) x o
      rw [Ex.val_mul, nil (none c (by revert k; generalize a.1 = s; revert s; simp))]; simp
    · revert a; simp +contextual [Frame.live, add, Ex.names, cn, or_imp, forall_and, live, fr]
    have := (y x o).within a (List.mem_filter.2 ⟨m, by cases List.mem_singleton.1 m; simp [(Bool.or_eq_false_iff.1 live).1]⟩); cases List.mem_singleton.1 m; rwa [same _ live]
  refine fun a m => one (S.part (R := X.Z.pinRules X.ends.word X.ends.lines) (by simp)) m ?_ x o
  have first : K.gone ⟨.weight, 0, X.Z.firstNorm⟩ = false := by unfold Frame.firstNorm; split <;> exact free (by decide)
  revert a; simp only [Frame.pinRules, Frame.layerPins, List.forall_mem_append, List.forall_mem_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun i m => ⟨?_, ?_⟩⟩ <;> split <;> rename_i c <;> try exact List.forall_mem_nil _
  · simp [add, Ex.names, fr]
  · simp [add, Ex.names, cn, first]
  · unfold Frame.unusedRule; dsimp only; split <;> simp [add, Ex.names, cn, or_imp, forall_and, fr]
  · simp [Frame.groupsRule, add, Ex.names, or_imp, forall_and, fr]
  · have g : (K.kind i).gates := by_contra fun g => by have := (kinds i (List.mem_range.1 m)).2.1 g; omega
    simpa [add, Ex.names, cn] using has_of (.inr (.inr ⟨by decide, g⟩))
  have g : (K.kind i).attends := by_contra fun g => c ((kinds i (List.mem_range.1 m)).2.2.1 g)
  simpa [Frame.picked, Frame.hot, add, Ex.names, or_imp, forall_and, fr] using has_of (.inr (.inl ⟨by decide, g⟩))
theorem _root_.KL.Bf16.nearest_idem (y : ℚ) : nearest (nearest y) = nearest y := by have := (nearest_is (nearest y)).2 _ (nearest_is y).1; simp at this; exact (sub_eq_zero.1 this).symm
/-- **The function by kinds is the function of all kinds**, on the filled weights. -/
theorem stream_eq (sp : K.Spare) (ok : K.ok B) (u) : ∀ i ≤ K.Z.layers, K.stream (numbers (K.filled T)) u i = K.full.stream (numbers (K.filled T)) u i
  | 0, _ => rfl
  | i + 1, hi => by
    have none {key} (c : K.lacks ⟨.weight, i, key⟩) (n : key ∉ ["all/tenants", "numbers2", "sources", "turn_q", "turn_k", "scan_numbers", "live"]) : numbers (K.filled T) i key = 0 := funext fun l => by
      rw [numbers_eq, (filled_spare c fun m => n (by revert m; simp; tauto)).trans (sp.zero _ _ fun m => n (by revert m; simp; tauto))]; simp [Spec.limbed]
    rw [stream, Plan.stream, stream_eq sp ok u i (by omega)]; generalize K.full.stream _ u i = x; generalize numbers (K.filled T) i = w at none
    have s (x t d) : further w (K.at i).mixers x t d = further w K.full.mixers x t d ∧ further w (K.at i).seconds x t d = further w K.full.seconds x t d := by
      simp only [plan, full]; constructor <;> split <;> first | rfl | (rename_i c; simp only [further, List.map, List.sum_cons, List.sum_nil, add_zero]; symm)
      exacts [(sp.idle ..).1 (none (by simp [lacks_eq, scanKeys, c]) (by simp)), (sp.idle ..).2 (none (by simp [lacks_eq, manyKeys, c]) (by simp)) (none (by simp [lacks_eq, manyKeys, c]) (by simp))]
    have a : K.middle (K.kind i) w x = K.full.middle w x := funext₂ fun t d => by
      rw [middle, mixed, Plan.middle, (s ..).1]; split; · rfl
      rw [show attended K.full.Z w x t d = 0 by simp [attended, line, none (key := "o") (by simp [lacks_eq, headKeys, *]) (by simp)]]
    have g (c : ¬(K.kind i).gates) (y d) : gatedSum K.full.Z w y d = 0 := by simp [gatedSum, line, none (key := "down") (by simp [lacks_eq, gatedKeys, c]) (by simp), none (key := "routed_down") (by simp [lacks_eq, gatedKeys, c]) (by simp)]
    rw [a]; funext t d; rw [added, Plan.added, ← (s ..).2]; split <;> rename_i c
    · rw [halved]; split; exacts [rfl, by rw [g ‹_›]]
    simp only [Kind.halves, Bool.or_eq_true, not_or] at c
    rw [g c.1, show further w (K.at i).seconds _ t d = 0 by simp [plan, c.2, further], add_zero, add_zero, Plan.middle]
    exact (nearest_idem _).symm
end KL.Bf16.Mix.Tight
