-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One world has a batch's short and long tensors. -/
import Dyadic.Unread
import KL.MixTenants
noncomputable section
open scoped Classical
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Roll
open Nemotron (each)
open Ends.Model (cell)
open Mix (ixVars exists_vals)
variable {X : Whole} {D : Data} {W W' : Spec.World} {w g : Tensors} {e : Env} {i : ℕ}
abbrev Valued (D : Data) (W : Spec.World) : Prop := ∀ q ∈ D, ∀ l, List.Forall₂ (· ≤ ·) l q.2.1 → W q.1 l = q.2.2 l
/-- **What is known ahead of all tables.** -/
structure Grounded (X : Whole) (D : Data) (W : Spec.World) : Prop where
  dated : ∃ V, Spec.Based D V ∧ ∀ n, n.kind ≠ .cell → n.kind ≠ .long → W n = V n
  (long : Valued X.late.longData W) (format : X.Format W.weights)
  limbs : ∀ q ∈ X.sets, ∀ l, List.Forall₂ (· ≤ ·) l (q.ixs.map (·.top)) →
    W ⟨.long, q.layer, q.key⟩ l = limbed fun h => W ⟨.weight, q.layer, q.key⟩ (l ++ [h])
def dataKeys := ["powers", "words", "route/ones", "route/starts", "route/ends", "route/shares"]
def weightKeys := ["gain1", "gain2", "q", "k", "v", "o", "numbers1", "numbers2", "turn_q", "turn_k", "sources", "router",
    "gate", "up",
  "down", "routed_gate", "routed_up", "routed_down", "dense", "heat", "far", "heard", "last/numbers", "last/gain",
      "embedding/lines",
  "head/lines", "head/unused"]
/-- The names that tables and stored tensors may take. -/
abbrev Free (n : Nm) : Prop := n.kind = .cell ∨ n.kind = .long ∧ n.key ∉ dataKeys ++ weightKeys
theorem among_eq (q) : (X.among i q).layer = i ∧ (X.among i q).key = q.1 ∧ (X.among i q).ixs = q.2 := by
  unfold Whole.among; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem forall_sets {P : ℕ → String → List Spec.Ix → Prop} : (∀ q ∈ X.sets, P q.layer q.key q.ixs) ↔
    (∀ i < X.Z.layers, ∀ q ∈ words X.Z i, P i q.1 q.2) ∧ ∀ q ∈ lastShapes X.Z ++ X.endShapes, P 0 q.1 q.2 := by
  simp only [Whole.sets, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, among_eq, List.mem_range]
theorem sets_are : ∀ q ∈ X.sets, q.key ∈ weightKeys ∧ (ixVars q.ixs).Nodup ∧ ∀ x ∈ q.ixs, x matches .on _ := by
  refine (forall_sets (P := fun _ k a => k ∈ weightKeys ∧ (ixVars a).Nodup ∧ ∀ x ∈ a, x matches .on _)).2 ⟨fun i _ => ?_, ?_⟩ <;>
    (try (simp only [words, shapes]; split_ifs)) <;> simp [farShapes, lastShapes, Whole.endShapes, weightKeys, ixVars, each,
      channel] <;>
    repeat' first | exact mt (congrArg Var.name) (by simp) | constructor
theorem data_keys : ∀ q ∈ X.late.longData, q.1.key ∈ dataKeys := by
  simp only [Whole.late, Whole.bodyLong, longData, Words.data, stepData, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_map,
    Bf16.powers, wordData, onSteps]; simp [dataKeys]
theorem Grounded.congr (h : Grounded X D W) (s : ∀ n, ¬Free n → W' n = W n) : Grounded X D W' :=
  ⟨h.1.imp fun _ => .imp_right fun u n a b => (s n (by simp [a, b])).trans (u n a b),
    fun q m l k => by rw [s _ (by simp [(longs X).kind q m, data_keys q m]), h.long q m l k],
    (funext₂ fun i k => (s ⟨.weight, i, k⟩ (by simp)).symm : W.weights = W'.weights) ▸ h.format,
    fun q m l k => by rw [s _ (by simp [(sets_are q m).1]), s _ (by simp), h.limbs q m l k]⟩
theorem owning_off {a n} (h : n.kind ≠ .own) : owning W a n = W n := funext fun _ => if_neg h
theorem valMinAbs_small (c : Direct.F) : 2 * |c.valMinAbs| < Spec.prime := by
  have := c.natAbs_valMinAbs_le; rw [Int.abs_eq_natAbs, prime_val]; generalize c.valMinAbs.natAbs = n at *
  unfold Readable.prime at this; omega
theorem based_owning (k : ∀ q ∈ D, q.1.kind = .data) (b : Spec.Based D W) (a) : Spec.Based D (owning W a) :=
  ⟨fun n l => by unfold owning; split; exacts [valMinAbs_small _, b.1 n l],
      fun q m => owning_off (n := q.1) (by simp [k q m]) ▸ b.2 q m⟩
theorem Grounded.owning (h : Grounded X D W) (k : ∀ q ∈ D, q.1.kind = .data) (a) : Grounded X D (owning W a) :=
  ⟨let ⟨_, b, u⟩ := h.1; ⟨_, based_owning k b a, fun n x y => by unfold Direct.owning; rw [u n x y]⟩,
    fun q m => owning_off (n := q.1) (by simp [(longs X).kind q m]) ▸ h.long q m, h.format, h.limbs⟩
theorem Grounded.valued (h : Grounded X D W) (k : ∀ q ∈ D, q.1.kind = .data) : Valued D W :=
  let ⟨_, b, u⟩ := h.1; fun q m => u q.1 (by simp [k q m]) (by simp [k q m]) ▸ b.2 q m
variable (X D w g) in
def floatWorld : Spec.World := fun n => if n.kind ≠ .long then baseWorld D w g 0 n else
  if a : ∃ q ∈ X.late.longData, q.1 = n then a.choose.2.2 else fun l => limbed fun h => w n.layer n.key (l ++ [h])
theorem floatWorld_weights : (floatWorld X D w g).weights = w := rfl
theorem floatWorld_guard : (floatWorld X D w g).guard = g := rfl
theorem floatWorld_cell {k} : floatWorld X D w g (cell k i) = 0 := rfl
theorem floatWorld_long : Valued X.late.longData (floatWorld X D w g) := fun q m l _ => by
  have a : ∃ x ∈ X.late.longData, x.1 = q.1 := ⟨q, m, rfl⟩
  rw [floatWorld, if_neg (by simp [(longs X).kind q m]), dif_pos a, (longs X).same _ a.choose_spec.1 q m a.choose_spec.2]
theorem floatWorld_limbs {k} (m : k ∈ weightKeys) (l) :
    floatWorld X D w g ⟨.long, i, k⟩ l = limbed fun h => w i k (l ++ [h]) := by
  rw [floatWorld, if_neg (by simp), dif_neg]
  exact fun ⟨x, u, v⟩ => (show ∀ k ∈ weightKeys, k ∉ dataKeys by decide) _ m (by simpa [v] using data_keys x u)
theorem grounded (c : Coherent D) (a : ∀ i k l, 2 * |w i k l| < Spec.prime) (b : ∀ i k l, 2 * |g i k l| < Spec.prime)
    (f : X.Format w) : Grounded X D (floatWorld X D w g) :=
  ⟨⟨_, baseWorld_based c a b, fun _ _ u => if_pos u⟩, floatWorld_long, f, fun q m l _ => floatWorld_limbs (sets_are q m).1 l⟩
theorem coherent (ok : X.ok) (L) : Coherent (X.late.data ++ X.B.layout L) :=
  (coherent_floats_behind ok ⟨0, 0, 0, fun _ => []⟩ L).mono (by intro x; simp only [List.mem_append]; tauto)

/-! ## Weights -/
namespace Grounded
variable (h : Grounded X D W)
include h
theorem weight {q} (m : q ∈ X.sets) {l} (k : List.Forall₂ (· ≤ ·) l (q.ixs.map (·.top))) :
    W ⟨.long, q.layer, q.key⟩ l / 2 ^ 133 = numbers W.weights q.layer q.key l := by rw [h.limbs q m l k]; rfl
theorem spelled : (∀ i < X.Z.layers, (spelledOut i (shapes X.Z i)).Hold W) ∧ (spelledOut 0 (lastShapes X.Z)).Hold W ∧
    (spelledOut 0 X.endShapes).Hold W := by
  have ⟨a, b⟩ := (forall_sets (P := fun i k x => ∀ e, Ok e → W ⟨.long, i, k⟩ (vals e x) = limbed fun h => W ⟨.weight, i,
      k⟩ (vals e x ++ [h]))).1
    fun q m e o => h.limbs q m _ (vals_le o (List.forall₂_refl _))
  refine ⟨fun i u e o => ?_, fun e o => ?_, fun e o => ?_⟩ <;> refine ⟨⟨nofun, nofun, nofun⟩, nofun, nofun,
      List.forall_mem_map.2 fun q m => ?_⟩
  exacts [a i u q (List.mem_append_left _ m) e o, b q (List.mem_append_left _ m) e o, b q (List.mem_append_right _ m) e o]
theorem bit {k x} (m : ⟨i, k, x, 0, 1, 0⟩ ∈ X.sets) (o : Ok e) : Grid 0 ((weights i k x).val W e) := by
  rw [weights, Bf16.long, Dy.val_leaf, h.limbs _ m _ (vals_le o (List.forall₂_refl _))]
  obtain u | u := (h.format.1 _ m).bit o ⟨rfl, rfl, rfl⟩ <;> erw [u]; exacts [⟨0, by simp⟩, ⟨1, by norm_num⟩]
theorem sources (lt : i < X.Z.layers) (e) : Ok e → Grid 0 ((weights i "sources" (each [X.Z.head, X.Z.source])).val W e) :=
  h.bit (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 lt, List.mem_map.2 ⟨("sources", each [X.Z.head,
      X.Z.source]), by simp [words, shapes], rfl⟩⟩))
theorem unused (e) : Ok e → Grid 0 ((weights 0 "head/unused" (each [X.ends.word])).val W e) :=
  h.bit (List.mem_append_right _ (List.mem_map.2 ⟨("head/unused", each [X.ends.word]), by simp [Whole.endShapes], rfl⟩))
end Grounded
/-- What the pages need of it. -/
structure Prior (X : Whole) (D : Data) (W : Spec.World) : Prop where
  dated : ∃ V, Spec.Based D V ∧ ∀ n, n.kind ≠ .cell → n.kind ≠ .long → W n = V n
  long : Valued X.late.longData W
  sources : ∀ i < X.Z.layers, ∀ e, Ok e → Grid 0 ((weights i "sources" (each [X.Z.head, X.Z.source])).val W e)
  unused : ∀ e, Ok e → Grid 0 ((weights 0 "head/unused" (each [X.ends.word])).val W e)
theorem Grounded.prior (h : Grounded X D W) : Prior X D W := ⟨h.1, h.2, fun _ => h.sources, h.unused⟩
theorem Prior.congr (h : Prior X D W) (s : ∀ n, ¬Free n → W' n = W n) : Prior X D W' :=
  have k {i k x e} (m : k ∈ weightKeys) : (weights i k x).val W' e = (weights i k x).val W e := by
    rw [weights, Bf16.long, Dy.val_leaf, s _ (by simp [m]), Dy.val_leaf]
  ⟨h.1.imp fun _ => .imp_right fun u n a b => (s n (by simp [a, b])).trans (u n a b),
    fun q m l k => by rw [s _ (by simp [(longs X).kind q m, data_keys q m]), h.long q m l k],
    fun i u e o => by rw [k (by decide)]; exact h.3 i u e o, fun e o => by rw [k (by decide)]; exact h.4 e o⟩
theorem blank_limbs {k} (m : k ∈ weightKeys) (l) : floatWorld X D 0 g ⟨.long, i, k⟩ l = 0 := by
  simp [floatWorld_limbs m, Spec.limbed]
theorem prior_blank (c : Coherent D) : Prior X D (floatWorld X D 0 0) :=
  have k {i k x e} (m : k ∈ weightKeys) : Grid 0 ((weights i k x).val (floatWorld X D 0 0) e) :=
    ⟨0, by rw [weights, Bf16.long, Dy.val_leaf, blank_limbs m]; simp⟩
  ⟨⟨_, baseWorld_based c (by simp [prime_val]) (by simp [prime_val]), fun _ _ u => if_pos u⟩, floatWorld_long,
    fun _ _ _ _ => k (by decide), fun _ _ => k (by decide)⟩
theorem holds_all {l : List Spec.Both} : (Spec.Both.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, fun h e o =>
  ⟨Ends.Model.all_at.2 (List.forall_mem_map.2 fun R m => (h R m e o).1),
      List.forall_mem_flatMap.2 (List.forall_mem_map.2 fun R m => (h R m e o).2.1),
    List.forall_mem_flatMap.2 (List.forall_mem_map.2 fun R m => (h R m e o).2.2),
      List.forall_mem_flatMap.2 (List.forall_mem_map.2 fun R m => (h R m e o).2.3)⟩⟩
/-- A layer's rules but for the limbs. -/
def layerParts [Reach] (Z : Bf16.Frame) (B : Batch) (i : ℕ) : List Spec.Both := let x := streamEx Z B i
  attentionRules Z B i x ++ (attentionPlates Z B i x).map (·.loose) ++ secondRules Z B i
theorem Grounded.exact_iff (h : Grounded X D W) (q : X.question ≠ 0) : X.exact.Hold W ↔
    ((normRules X.Z X.B 0 "last/norm" "last/numbers" (streamEx X.Z X.B X.Z.layers)).Hold W ∧
      ∀ i < X.Z.layers, ∀ R ∈ @layerParts X.B.reach X.Z X.B i, R.Hold W) ∧
    ((X.logitRule "chosen" X.ownLine (X.ends.atNext Whole.unused)).Hold W ∧ (exactly X.lookups).Hold W) ∧
    (∀ j < X.ends.turns, (X.turnExact j).Hold W) ∧
    (X.logitRule "clear" (X.lineOf "head/lines" (.num X.ends.clear)) (Whole.unused (.num X.ends.clear))).Hold W ∧
    ∀ i < X.Z.layers + 1, (X.probeExact i).Hold W := by
  simp +contextual only [Whole.exact, Whole.body, bodyRules, Whole.tokenExact, layerRules, layerParts, if_neg q, holds_all,
      List.cons_append,
    List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range, h.spelled.1, h.spelled.2, true_and,
      List.not_mem_nil,
    false_imp_iff, implies_true, and_true]

/-! ## To the goals of a batch, and back -/
theorem centred_eq {x} (h : 2 * |x| < Spec.prime) : centred x = x :=
  sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (centred_dvd x) (by have := centred_small x; have := abs_sub (centred x) x; omega))
theorem val_centred : ∀ (a : Spec.Ex) e, a.val (fun n l => centred (W n l)) e ≡ a.val W e [ZMOD Spec.prime]
  | .num _, _ | .tie .., _ => .rfl
  | .leaf .., _ => (Int.modEq_iff_dvd.2 (centred_dvd _)).symm
  | .add a b, e => (val_centred a e).add (val_centred b e)
  | .mul a b, e => (val_centred a e).mul (val_centred b e)
  | .sum _ a, _ => Int.ModEq.sum fun _ _ => val_centred a _
variable {b : Branch} {S : Arrays → Prop} (p : Plainly short b.rules) (k : ∀ q ∈ b.data, q.1.kind = .data)
include p k
/-- **Soundness.** Tables are small, stored tensors needn't be. -/
theorem Grounded.serves (h : Grounded X b.data W) (small : ∀ i key l, plain .cell key → 2 * |W (cell key i) l| < Spec.prime)
    (x : X.exact.Hold W) (r : ∀ a, S a → b.rules.Hold (Direct.owning W a)) :
    ServesIf (X.exact.Met X.late.longData) b W.weights W.guard S := by
  obtain ⟨V, B, u⟩ := h.1
  have same n (a : n.kind ≠ .long) (c : plain n.kind n.key) : (fun l => centred (W n l)) = W n := funext fun l => centred_eq <| by
    by_cases z : n.kind = .cell; · obtain ⟨_, _, _⟩ := n; cases z; exact small _ _ _ c
    exact u n z a ▸ B.1 n l
  refine ⟨fun n l => centred (W n l), funext₂ fun _ _ => same _ nofun rfl, funext₂ fun _ _ => same _ nofun rfl,
      fun a s => ⟨⟨based_owning k
    ⟨fun _ _ => centred_small _, fun q m l c => (congrFun (same q.1 (by simp [k q m]) (by rw [k q m]; rfl)) l).trans
      (h.valued k q m l c)⟩ a, fun e o => ?_⟩,
    (longs X).met (fun _ => owning_off) ⟨fun n => if n.kind = .long then W n else fun l => centred (W n l), ⟨fun _ c => if_neg c,
      fun q m => by rw [if_pos ((longs X).kind q m)]; exact h.long q m⟩,
      x.alike (fun n c => by split; exacts [rfl, same n ‹_› c]) Float.lets_exact.reads⟩⟩⟩
  rw [show Direct.owning _ a = fun n l => centred (Direct.owning W a n l) from funext₂ fun n l => by
    unfold Direct.owning; split; exacts [(centred_eq (valMinAbs_small _)).symm, rfl]]
  exact ⟨fun z m => Int.modEq_zero_iff_dvd.1 ((val_centred z e).trans (Int.modEq_zero_iff_dvd.2 ((r a s e o).zero z m))),
    fun q m j c => ((r a s e o).bits q m j c).imp (congrArg centred) (congrArg centred), fun q m => (p.3.1 q m).elim⟩
omit k in
/-- **The way back.** -/
theorem of_serves (h : ServesIf (Beyond X.late X.more) b w g S) (f : X.Format w) {a₀} (s : S a₀) : ∃ W : Spec.World,
    (W.weights = w ∧ W.guard = g) ∧ Grounded X b.data W ∧ (∀ n l, n.kind ≠ .long → 2 * |W n l| < Spec.prime) ∧
    (∀ a, X.exact.Hold (owning W a) ∧ X.more.Hold (owning W a)) ∧ ∀ a, S a → b.rules.Hold (owning W a) := by
  obtain ⟨V, rfl, rfl, h⟩ := h; obtain ⟨⟨B, -⟩, L, A, x, y⟩ := h _ s
  let W : Spec.World := fun n => if n.kind = .long ∧ ¬plain n.kind n.key then fun l => limbed fun h => V ⟨.weight, n.layer,
      n.key⟩ (l ++ [h]) else L n
  have u n (a : n.kind ≠ .long) : W n = owning V a₀ n := (if_neg (by simp [a])).trans (A.same n a)
  have v n (a : plain n.kind n.key) : W n = L n := if_neg (by simp [a])
  have ws : W.weights = V.weights := funext₂ fun i k => u ⟨.weight, i, k⟩ nofun
  refine ⟨W, ⟨ws, funext₂ fun i k => u ⟨.guard, i, k⟩ nofun⟩, ⟨⟨_, B, fun n _ => u n⟩, fun q m => ?_, ws ▸ f,
      fun q m l c => ?_⟩, fun n l a => u n a ▸ B.1 n l,
    fun a => ⟨(longs X).exact _ _ (fun _ => owning_off) (x.alike v Float.lets_exact.reads),
      (longs X).more _ _ (fun _ => owning_off) (y.alike v Float.lets_more.reads)⟩,
    fun a s => (h a s).1.2.alike (fun n c => funext fun l => ?_) p.only⟩
  · rw [v _ (by rw [(longs X).kind q m]; exact (show ∀ k ∈ dataKeys, plain .long k by decide) _ (data_keys q m))]
    exact A.data q m
  · by_cases z : plain .long q.key; swap; · rw [u ⟨.weight, _, _⟩ nofun]; exact congrFun (if_pos ⟨rfl, z⟩) l
    obtain ⟨e, o, rfl⟩ := exists_vals (sets_are q m).2.1 (sets_are q m).2.2 c
    rw [v _ z, v _ rfl]; clear c; revert q
    have body := x.of_all (.head _)
    refine (forall_sets (P := fun i k x => plain .long k → L ⟨.long, i, k⟩ (vals e x) = limbed fun h => L ⟨.weight, i,
      k⟩ (vals e x ++ [h]))).2
      ⟨fun i lt => List.forall_mem_append.2 ⟨fun q m _ => ?_, by split <;> simp [farShapes, Roll.plain]⟩,
        List.forall_mem_append.2 ⟨fun q m _ => ?_, fun q m _ => ?_⟩⟩
    exacts [((body.of_all (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 lt))))).of_all (.head _) e o).2.3 _
      (List.mem_map_of_mem m),
      (body.of_all (.head _) e o).2.3 _ (List.mem_map_of_mem m),
        ((x.of_all (.tail _ (.head _))).of_all (.head _) e o).2.3 _ (List.mem_map_of_mem m)]
  · unfold owning; split; · rfl
    rw [u n (of_decide_eq_true c), owning_off ‹_›]
omit p k
section
variable {E : Ends.Model} (small : ∀ n l, n.kind ≠ .long → 2 * |W n l| < Spec.prime) (o : Ok e)
include small o
/-- In a small world the stored tensors have their values. -/
theorem steps_exact (c : E.Cuts E.byCard) (d : ∃ V, Spec.Based E.data V ∧ ∀ n, n.kind ≠ .cell → n.kind ≠ .long → W n = V n)
    (k : ∀ q ∈ E.data, q.1.kind = .data) (hot : (E.hotRules E.byCard "token0" "token1" "token2" "token3").Hold W) :
    let z := E.steps - E.atToken fun v => .leaf ⟨.guard, 0, "safeguard/steps"⟩ [v, .on [E.pattern], .on [Ends.Model.state]]
    Spec.prime ∣ z.val W e → z.val W e = 0 := by
  obtain ⟨V, B, u⟩ := d
  obtain ⟨x, -, h⟩ := Ends.Model.hot (W := fun n => if n.kind = .long then 0 else
      W n) c ⟨fun n l => by split; exacts [by simp [prime_val], small n l ‹_›],
    fun q m => by rw [if_neg (by simp [k q m]), u _ (by simp [k q m]) (by simp [k q m])]; exact B.2 q m⟩
    (hot.alike (fun n c => if_neg (of_decide_eq_true c)) (Plainly.only (p := short) (by lets))) ⟨o, rfl, rfl, rfl⟩
  intro z; rw [Ex.val_sub, (h e ⟨o, rfl, rfl, rfl⟩).2 W (fun _ => rfl) _ fun _ _ _ _ _ _ => by simp, Ex.val_leaf, Ex.val_leaf]
  exact fun y => Int.eq_zero_of_abs_lt_dvd y ((abs_sub ..).trans_lt (lt_of_mul_lt_mul_left (a := 2)
    (by rw [mul_add, two_mul Spec.prime]; exact add_lt_add (small _ _ nofun) (small _ _ nofun)) zero_le_two))
omit o in
theorem noise_exact {j} (h : Bits ((E.noise j).bits W e) 15) : let z := E.noiseValue j - (E.noise j).number 0 15
    Spec.prime ∣ z.val W e → z.val W e = 0 := by
  intro z; rw [Ex.val_sub, Cell.val_number]; have := h.spell 0 15
  exact fun y => sub_eq_zero.2 (eq_of_small y (small _ _ nofun) (abs_le.2 (by omega)))
end

/-! ## Names are distinct -/
/-- Marks, the embedding, a layer's first norm, probe and rest, the last norm, the answers, and a turn of the head. -/
def group (key : String) : ℕ := let begins (l : List String) := l.any (·.toList <+: key.toList)
  if begins ["token", "safeguard/words", "safeguard/marks", "safeguard/st", "safeguard/judged", "safeguard/anew",
      "safeguard/after"] then 0
  else if key = "embedded" then 1 else if begins ["norm1"] then 2 else if key = "safeguard/sums" then 3 else
      if begins ["last/"] then 5
  else if begins ["safeguard/", "next", "ends/", "own_line", "head/"] then 6
  else if key = "score" ∨ begins ["noise", "ceiling", "margins"] then 7 else 4
def place (layers i : ℕ) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 5 => 3 * layers + 2 | 6 => 3 * layers + 3 | 7 => 3 * layers + 4 + i | c => 3 * i + c
def rank (layers : ℕ) (n : Nm) : ℕ := place layers n.layer (group n.key)
def named (i : ℕ) (k : List (Kind × String)) : List Nm := k.map fun q => ⟨q.1, i, q.2⟩
def Ranked (layers : ℕ) (names : List Nm) (ρ : ℕ) : Prop := names.Nodup ∧ ∀ n ∈ names, Free n ∧ rank layers n = ρ
theorem ranked {n} (k c) (h : k.Nodup ∧ ∀ q ∈ k, Free ⟨q.1, 0, q.2⟩ ∧ group q.2 = c := by
  decide +kernel) : Ranked n (named i k) (place n i c) :=
  ⟨h.1.map fun _ _ u => Prod.ext (congrArg Nm.kind u) (congrArg Nm.key u),
      List.forall_mem_map.2 fun q m => (h.2 q m).imp_right (congrArg _)⟩
theorem ranked_answers {n} (k) (h : k.Nodup ∧ ∀ q ∈ k, Free ⟨q.1, 0, q.2⟩ ∧ group q.2 = 6 := by decide +kernel) :
    Ranked n (cell "safeguard/sums" n :: named 0 k) (3 * n + 3) := have g : group "safeguard/sums" = 3 := by decide +kernel
  ⟨List.nodup_cons.2 ⟨fun m => let ⟨q, a, u⟩ := List.mem_map.1 m; by simpa [show q.2 = _ from congrArg Nm.key u,
      g] using (h.2 q a).2,
    (ranked (n := n) k 6 h).1⟩, List.forall_mem_cons.2 ⟨⟨.inl rfl, congrArg (place n n) g⟩, (ranked k 6 h).2⟩⟩
theorem Ranked.perm {n a b ρ} (h : Ranked n a ρ) (p : a.Perm b) : Ranked n b ρ :=
  ⟨p.nodup_iff.1 h.1, fun x m => h.2 x (p.symm.subset m)⟩
end Readable.Direct.Dy
