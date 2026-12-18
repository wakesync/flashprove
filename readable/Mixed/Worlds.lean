-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One world has the short and long tensors of a batch with all kinds. After Dyadic/Worlds. -/
import Dyadic.Worlds
import Mixed.Unread
import Mixed.DoorInside
noncomputable section
open scoped Classical
namespace Readable.Direct.Dy.Mixed
open KL KL.Spec KL.Bf16 KL.Bf16.Mix Roll
open Nemotron (each)
open Ends.Model (cell)
abbrev both (X : Bf16.Whole) (S : Sizes) : Mix.Whole := ⟨X, S.core X.Z⟩
variable {X : Bf16.Whole} {S : Sizes} {D : Data} {W W' : Spec.World} {w g : Tensors} {e : Env} {i : ℕ}
variable (X S) in
/-- The weights that the exact rules read. -/
def Spelt (P : ℕ → String → List Spec.Ix → Prop) : Prop :=
  (∀ i < X.Z.layers, ∀ q ∈ (S.plan X.Z).shapes i, P i q.1 q.2) ∧ ∀ q ∈ lastShapes X.Z ++ X.endShapes, P 0 q.1 q.2
theorem Spelt.imp {P Q} (h : Spelt X S P) (k : ∀ i a x, P i a x → Q i a x) : Spelt X S Q :=
  ⟨fun i u q m => k _ _ _ (h.1 i u q m), fun q m => k _ _ _ (h.2 q m)⟩
theorem Spelt.and {P Q} (h : Spelt X S P) (k : Spelt X S Q) : Spelt X S fun i a x => P i a x ∧ Q i a x :=
  ⟨fun i u q m => ⟨h.1 i u q m, k.1 i u q m⟩, fun q m => ⟨h.2 q m, k.2 q m⟩⟩
/-- **What is known ahead of all tables.** -/
structure Grounded (X : Bf16.Whole) (S : Sizes) (D : Data) (W : Spec.World) : Prop where
  dated : ∃ V, Spec.Based D V ∧ ∀ n, n.kind ≠ .cell → n.kind ≠ .long → W n = V n
  (long : Valued (both X S).late.longData W) (format : (both X S).Format W.weights)
  limbs : Spelt X S fun i k x => ∀ l, List.Forall₂ (· ≤ ·) l (x.map (·.top)) →
    W ⟨.long, i, k⟩ l = limbed fun h => W ⟨.weight, i, k⟩ (l ++ [h])
def dataKeys := "rank/ones" :: Dy.dataKeys
def weightKeys := Dy.weightKeys ++ ["awake", "scan_x", "scan_bc", "scan_z", "scan_step", "scan_out", "scan_gain", "scan_x_taps", "scan_x_bias",
  "scan_bc_taps", "scan_bc_bias", "scan_bias", "scan_skip", "scan_rate", "scan_numbers", "sorter", "latent_in", "shared_up", "picked_up",
  "shared_down", "picked_down", "latent_out", "bonus", "live", "scale", "lift", "latent_gain", "shared_gain"]
/-- The names that tables and stored tensors may take. -/
abbrev Free (n : Nm) : Prop := n.kind = .cell ∨ n.kind = .long ∧ n.key ∉ dataKeys ++ weightKeys
theorem sets_are : Spelt X S fun _ k a => k ∈ weightKeys ∧ (ixVars a).Nodup ∧ ∀ x ∈ a, x matches .on _ := by
  refine ⟨fun i _ => ?_, ?_⟩ <;> (try (simp only [Plan.shapes, shapes]; split_ifs)) <;>
    simp [lastShapes, Bf16.Whole.endShapes, weightKeys, Dy.weightKeys, ixVars, each, channel, Sizes.plan, Scan.part, Experts.part, Scan.shapes,
      Scan.matrices, Experts.shapes, Scan.channels, Scan.sides, Scan.heads', Experts.fellows, firstShapes, expertShapes, loneShapes] <;>
    repeat' first | exact mt (congrArg Var.name) (by simp) | constructor
theorem longs : Longs (both X S).late (both X S).more := mixLongs rfl
theorem long_eq : (both X S).late.longData = longData X.Z X.B ++ S.experts.longs X.Z X.B ++
    [wordData 20 0 20, wordData 28 0 28, wordData 28 17 11, wordData 12 0 12] := by
  show longData X.Z X.B ++ ([] ++ (S.experts.longs X.Z X.B ++ [])) ++ _ = _; simp
theorem data_keys : ∀ q ∈ (both X S).late.longData, q.1.key ∈ dataKeys := by
  simp only [long_eq, longData, Words.data, stepData, Experts.longs, Experts.ones, List.forall_mem_append, List.forall_mem_cons,
    List.forall_mem_map, Bf16.powers, wordData, onSteps]; simp [dataKeys, Dy.dataKeys]
theorem Grounded.congr (h : Grounded X S D W) (s : ∀ n, ¬Free n → W' n = W n) : Grounded X S D W' :=
  ⟨h.1.imp fun _ => .imp_right fun u n a b => (s n (by simp [a, b])).trans (u n a b),
    fun q m l k => by rw [s _ (by simp [longs.kind q m, data_keys q m]), h.long q m l k],
    (funext₂ fun i k => (s ⟨.weight, i, k⟩ (by simp)).symm : W.weights = W'.weights) ▸ h.format,
    (h.limbs.and sets_are).imp fun _ _ _ u l k => by rw [s _ (by simp [u.2.1]), s _ (by simp), u.1 l k]⟩
theorem Grounded.owning (h : Grounded X S D W) (k : ∀ q ∈ D, q.1.kind = .data) (a) : Grounded X S D (owning W a) :=
  ⟨let ⟨_, b, u⟩ := h.1; ⟨_, based_owning k b a, fun n x y => by unfold Direct.owning; rw [u n x y]⟩,
    fun q m => owning_off (n := q.1) (by simp [longs.kind q m]) ▸ h.long q m, h.format, h.limbs⟩
theorem Grounded.valued (h : Grounded X S D W) (k : ∀ q ∈ D, q.1.kind = .data) : Valued D W :=
  let ⟨_, b, u⟩ := h.1; fun q m => u q.1 (by simp [k q m]) (by simp [k q m]) ▸ b.2 q m
variable (X S D w g) in
def floatWorld : Spec.World := fun n => if n.kind ≠ .long then baseWorld D w g 0 n else
  if a : ∃ q ∈ (both X S).late.longData, q.1 = n then a.choose.2.2 else fun l => limbed fun h => w n.layer n.key (l ++ [h])
theorem floatWorld_cell {k} : floatWorld X S D w g (cell k i) = 0 := rfl
theorem floatWorld_long : Valued (both X S).late.longData (floatWorld X S D w g) := fun q m l _ => by
  have a : ∃ x ∈ (both X S).late.longData, x.1 = q.1 := ⟨q, m, rfl⟩
  rw [floatWorld, if_neg (by simp [longs.kind q m]), dif_pos a, longs.same _ a.choose_spec.1 q m a.choose_spec.2]
theorem floatWorld_limbs {k} (m : k ∈ weightKeys) (l) :
    floatWorld X S D w g ⟨.long, i, k⟩ l = limbed fun h => w i k (l ++ [h]) := by
  rw [floatWorld, if_neg (by simp), dif_neg]
  exact fun ⟨x, u, v⟩ => (show ∀ k ∈ weightKeys, k ∉ dataKeys by decide +kernel) _ m (by simpa [v] using data_keys x u)
theorem grounded (c : Coherent D) (a : ∀ i k l, 2 * |w i k l| < Spec.prime) (b : ∀ i k l, 2 * |g i k l| < Spec.prime)
    (f : (both X S).Format w) : Grounded X S D (floatWorld X S D w g) :=
  ⟨⟨_, baseWorld_based c a b, fun _ _ u => if_pos u⟩, floatWorld_long, f, sets_are.imp fun _ _ _ m l _ => floatWorld_limbs m.1 l⟩

/-! ## Weights -/
/-- The grids of the words that get short names. -/
def Coarse (X : Bf16.Whole) (W : Spec.World) : Prop := ∀ e, Ok e → Grid 0 ((weights 0 "head/unused" (each [X.ends.word])).val W e) ∧
  ∀ i < X.Z.layers, (Grid 0 ((weights i "sources" (each [X.Z.head, X.Z.source])).val W e) ∧ Grid 0 ((weights i "awake" (each [X.Z.head])).val W e)) ∧
    Grid 0 ((weights i "live" (each [Experts.turn])).val W e) ∧ Grid 70 ((weights i "lift" (each [Experts.inch])).val W e)
namespace Grounded
variable (h : Grounded X S D W)
include h
theorem spelled : (∀ i < X.Z.layers, (spelledOut i ((S.plan X.Z).shapes i)).Hold W) ∧ (spelledOut 0 (lastShapes X.Z)).Hold W ∧
    (spelledOut 0 X.endShapes).Hold W := by
  have ⟨a, b⟩ := h.limbs.imp (Q := fun i k x => ∀ e, Ok e → W ⟨.long, i, k⟩ (vals e x) = limbed fun h => W ⟨.weight, i, k⟩ (vals e x ++ [h]))
    fun _ _ _ u e o => u _ (vals_le o (List.forall₂_refl _))
  refine ⟨fun i u e o => ?_, fun e o => ?_, fun e o => ?_⟩ <;> refine ⟨⟨nofun, nofun, nofun⟩, nofun, nofun,
      List.forall_mem_map.2 fun q m => ?_⟩
  exacts [a i u q m e o, b q (List.mem_append_left _ m) e o, b q (List.mem_append_right _ m) e o]
theorem coarse : Coarse X W := fun e o => by
  have k {q : Among} (m : q ∈ X.sets ++ (S.core X.Z).sets) (u : q.unit ≤ 133) (l : W ⟨.long, q.layer, q.key⟩ (vals e q.ixs) =
      limbed fun h => W ⟨.weight, q.layer, q.key⟩ (vals e q.ixs ++ [h])) : Grid q.unit ((weights q.layer q.key q.ixs).val W e) := by
    obtain ⟨word, -, a, b⟩ := h.format.1 q m e o
    obtain ⟨z, c⟩ := Int.dvd_of_emod_eq_zero (of_decide_eq_true a).2.2
    refine ⟨z, ?_⟩
    rw [weights, Bf16.long, Dy.val_leaf, l.trans (show _ = Spec.limbed (limbOf word) from
      Finset.sum_congr rfl fun j m => congrArg _ (b j (Finset.mem_range.1 m))), c, show (2 : ℚ) ^ 133 = 2 ^ (133 - q.unit) * 2 ^ q.unit by
        rw [← pow_add, Nat.sub_add_cancel u]]
    push_cast; field_simp
  have l (x : List Spec.Ix) := vals_le (ixs := x) o (List.forall₂_refl _)
  have own {i q} (lt : i < X.Z.layers) (m : q ∈ (S.plan X.Z).bits i :: (S.plan X.Z).parts.flatMap (·.sets i)) : q ∈ X.sets ++ (S.core X.Z).sets :=
    List.mem_append_right _ (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 lt, m⟩))
  have many {i q} (lt : i < X.Z.layers) (m : q ∈ S.experts.shapes X.Z) := k (own lt (.tail _ (List.mem_flatMap.2
    ⟨S.experts.part X.Z, .tail _ (.head _), List.mem_map_of_mem m⟩))) (by show (Experts.span _).2.2 ≤ _; unfold Experts.span; split_ifs <;> simp)
    (h.limbs.1 i lt q (List.mem_append_right _ (.tail _ (List.mem_flatMap.2 ⟨S.experts.part X.Z, .tail _ (.head _), m⟩))) _ (l _))
  refine ⟨k (q := X.among 0 ("head/unused", each [X.ends.word])) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (by simp [Bf16.Whole.endShapes])))) (Nat.zero_le _) (h.limbs.2 ("head/unused", each [X.ends.word]) (by simp [Bf16.Whole.endShapes]) _ (l _)), fun i lt => ⟨⟨k
      (q := X.among i ("sources", each [X.Z.head, X.Z.source])) (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
        ⟨i, List.mem_range.2 lt, List.mem_map_of_mem (by simp [words, shapes, firstShapes])⟩))) (Nat.zero_le _)
      (h.limbs.1 i lt ("sources", each [X.Z.head, X.Z.source]) (List.mem_append_left _ (by simp [shapes, firstShapes, Sizes.plan])) _ (l _)),
      k (own lt (.head _)) (Nat.zero_le _) (h.limbs.1 i lt (_, _) (List.mem_append_right _ (.head _)) _ (l _))⟩,
    many (q := ("live", each [Experts.turn])) lt (by simp [Experts.shapes]), (many (q := ("lift", each [Experts.inch])) lt (by simp [Experts.shapes])).mono (p := 64)⟩⟩
end Grounded
/-- What the pages need of it. -/
structure Prior (X : Bf16.Whole) (S : Sizes) (D : Data) (W : Spec.World) : Prop where
  dated : ∃ V, Spec.Based D V ∧ ∀ n, n.kind ≠ .cell → n.kind ≠ .long → W n = V n
  (long : Valued (both X S).late.longData W) (coarse : Coarse X W)
theorem Grounded.prior (h : Grounded X S D W) : Prior X S D W := ⟨h.1, h.2, h.coarse⟩
theorem Prior.congr (h : Prior X S D W) (s : ∀ n, ¬Free n → W' n = W n) : Prior X S D W' :=
  have k {i k x e} (m : k ∈ weightKeys) : (weights i k x).val W' e = (weights i k x).val W e := by
    rw [weights, Bf16.long, Dy.val_leaf, s _ (by simp [m]), Dy.val_leaf]
  ⟨h.1.imp fun _ => .imp_right fun u n a b => (s n (by simp [a, b])).trans (u n a b),
    fun q m l k => by rw [s _ (by simp [longs.kind q m, data_keys q m]), h.long q m l k],
    fun e o => by simpa (disch := decide +kernel) only [k] using h.3 e o⟩
theorem blank_limbs {k} (m : k ∈ weightKeys) (l) : floatWorld X S D 0 g ⟨.long, i, k⟩ l = 0 := by
  simp [floatWorld_limbs m, Spec.limbed]
theorem prior_blank (c : Coherent D) : Prior X S D (floatWorld X S D 0 0) :=
  have k {i k x e p} (m : k ∈ weightKeys := by decide +kernel) : Grid p ((weights i k x).val (floatWorld X S D 0 0) e) :=
    ⟨0, by rw [weights, Bf16.long, Dy.val_leaf, blank_limbs m]; simp⟩
  ⟨⟨_, baseWorld_based c (by simp [prime_val]) (by simp [prime_val]), fun _ _ u => if_pos u⟩, floatWorld_long,
    fun _ _ => ⟨k, fun _ _ => ⟨⟨k, k⟩, k, k⟩⟩⟩
/-- A layer's rules but for the limbs. -/
def layerParts [Reach] (S : Sizes) (Z : Bf16.Frame) (B : Batch) (i : ℕ) : List Spec.Both :=
  let x := streamEx Z B i; let K := S.plan Z
  headRules Z B i x ++ S.scan.ruled Z B i x ++ (inner Z B i).rules (K.middleSum B i) :: gatedRules Z B i ++
    S.experts.rules Z B i (middles Z B i).value ++ [(outer Z B i).rules (K.addedSum B i)]
theorem Grounded.exact_iff (h : Grounded X S D W) (q : X.question ≠ 0) : (both X S).exact.Hold W ↔
    ((normRules X.Z X.B 0 "last/norm" "last/numbers" (streamEx X.Z X.B X.Z.layers)).Hold W ∧
      ∀ i < X.Z.layers, ∀ R ∈ @layerParts X.B.reach S X.Z X.B i, R.Hold W) ∧
    ((X.logitRule "chosen" X.ownLine (X.ends.atNext Whole.unused)).Hold W ∧ (exactly X.lookups).Hold W) ∧
    (∀ j < X.ends.turns, (X.turnExact j).Hold W) ∧
    (X.logitRule "clear" (X.lineOf "head/lines" (.num X.ends.clear)) (Whole.unused (.num X.ends.clear))).Hold W ∧
    ∀ i < X.Z.layers + 1, (X.probeExact i).Hold W := by
  have e : (both X S).exact = .all (.all (spelledOut 0 (lastShapes X.Z) :: normRules X.Z X.B 0 "last/norm" "last/numbers"
      (streamEx X.Z X.B X.Z.layers) :: (List.range X.Z.layers).map (@Plan.layerRules (S.plan X.Z) X.B · X.B.reach)) :: X.tokenExact ::
      (List.range X.ends.turns).map X.turnExact ++ if X.question = 0 then [] else X.logitRule "clear"
      (X.lineOf "head/lines" (.num X.ends.clear)) (Whole.unused (.num X.ends.clear)) :: (List.range (X.Z.layers + 1)).map X.probeExact) := rfl
  have l i : @Plan.layerRules (S.plan X.Z) X.B i X.B.reach = let _ := X.B.reach; let x := streamEx X.Z X.B i
      .all [spelledOut i ((S.plan X.Z).shapes i), .all (headRules X.Z X.B i x), .all [.all (S.scan.ruled X.Z X.B i x)],
        (inner X.Z X.B i).rules ((S.plan X.Z).middleSum X.B i), .all (gatedRules X.Z X.B i),
        .all [.all (S.experts.rules X.Z X.B i (middles X.Z X.B i).value)], (outer X.Z X.B i).rules ((S.plan X.Z).addedSum X.B i)] := rfl
  simp +contextual only [e, l, Bf16.Whole.tokenExact, layerParts, if_neg q, holds_all, List.cons_append,
    List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range, h.spelled.1, h.spelled.2, true_and,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, and_assoc]

/-! ## To the goals of a batch, and back -/
variable {b : Branch} {T : Arrays → Prop} (p : Plainly short b.rules) (k : ∀ q ∈ b.data, q.1.kind = .data)
include p k
/-- **Soundness.** Tables are small, stored tensors needn't be. -/
theorem Grounded.serves (h : Grounded X S b.data W) (small : ∀ i key l, plain .cell key → 2 * |W (cell key i) l| < Spec.prime)
    (x : (both X S).exact.Hold W) (r : ∀ a, T a → b.rules.Hold (Direct.owning W a)) :
    ServesIf ((both X S).exact.Met (both X S).late.longData) b W.weights W.guard T := by
  obtain ⟨V, B, u⟩ := h.1
  have same n (a : n.kind ≠ .long) (c : plain n.kind n.key) : (fun l => centred (W n l)) = W n := funext fun l => centred_eq <| by
    by_cases z : n.kind = .cell; · obtain ⟨_, _, _⟩ := n; cases z; exact small _ _ _ c
    exact u n z a ▸ B.1 n l
  refine ⟨fun n l => centred (W n l), funext₂ fun _ _ => same _ nofun rfl, funext₂ fun _ _ => same _ nofun rfl,
      fun a s => ⟨⟨based_owning k
    ⟨fun _ _ => centred_small _, fun q m l c => (congrFun (same q.1 (by simp [k q m]) (by rw [k q m]; rfl)) l).trans
      (h.valued k q m l c)⟩ a, fun e o => ?_⟩,
    longs.met (fun _ => owning_off) ⟨fun n => if n.kind = .long then W n else fun l => centred (W n l), ⟨fun _ c => if_neg c,
      fun q m => by rw [if_pos (longs.kind q m)]; exact h.long q m⟩,
      x.alike (fun n c => by split; exacts [rfl, same n ‹_› c]) (Blended.exact rfl).reads⟩⟩⟩
  rw [show Direct.owning _ a = fun n l => centred (Direct.owning W a n l) from funext₂ fun n l => by
    unfold Direct.owning; split; exacts [(centred_eq (valMinAbs_small _)).symm, rfl]]
  exact ⟨fun z m => Int.modEq_zero_iff_dvd.1 ((val_centred z e).trans (Int.modEq_zero_iff_dvd.2 ((r a s e o).zero z m))),
    fun q m j c => ((r a s e o).bits q m j c).imp (congrArg centred) (congrArg centred), fun q m => (p.3.1 q m).elim⟩
omit k in
/-- **The way back.** -/
theorem of_serves (h : ServesIf (Beyond (both X S).late (both X S).more) b w g T) (f : (both X S).Format w) {a₀} (s : T a₀) : ∃ W : Spec.World,
    (W.weights = w ∧ W.guard = g) ∧ Grounded X S b.data W ∧ (∀ n l, n.kind ≠ .long → 2 * |W n l| < Spec.prime) ∧
    (∀ a, (both X S).exact.Hold (owning W a) ∧ (both X S).more.Hold (owning W a)) ∧ ∀ a, T a → b.rules.Hold (owning W a) := by
  obtain ⟨V, rfl, rfl, h⟩ := h; obtain ⟨⟨B, -⟩, L, A, x, y⟩ := h _ s
  have ws : L.weights = V.weights := funext₂ fun i k => A.same ⟨.weight, i, k⟩ nofun
  have body := x.of_all (.head _)
  refine ⟨L, ⟨ws, funext₂ fun i k => A.same ⟨.guard, i, k⟩ nofun⟩, ⟨⟨_, B, fun n _ => A.same n⟩, A.data, ws ▸ f, (Spelt.and
      (P := fun i k x => ∀ e, Ok e → L ⟨.long, i, k⟩ (vals e x) = limbed fun h => L ⟨.weight, i, k⟩ (vals e x ++ [h]))
      ⟨fun i lt q m e o => ((body.of_all (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 lt))))).of_all (.head _) e o).2.3 _
        (List.mem_map_of_mem m), List.forall_mem_append.2 ⟨fun q m e o => (body.of_all (.head _) e o).2.3 _ (List.mem_map_of_mem m),
        fun q m e o => ((x.of_all (.tail _ (.head _))).of_all (.head _) e o).2.3 _ (List.mem_map_of_mem m)⟩⟩ sets_are).imp
      fun _ _ _ u l c => let ⟨e, o, v⟩ := exists_vals u.2.2.1 u.2.2.2 c; v ▸ u.1 e o⟩, fun n l a => A.same n a ▸ B.1 n l,
    fun a => ⟨longs.exact _ _ (fun _ => owning_off) x, longs.more _ _ (fun _ => owning_off) y⟩,
    fun a s => (h a s).1.2.alike (fun n c => funext fun l => ?_) p.only⟩
  unfold owning; split; · rfl
  rw [A.same n (of_decide_eq_true c), owning_off ‹_›]
omit p k

/-! ## Names are distinct -/
def Ranked (layers : ℕ) (names : List Nm) (ρ : ℕ) : Prop := names.Nodup ∧ ∀ n ∈ names, Free n ∧ rank layers n = ρ
theorem ranked {n} (k c) (h : k.Nodup ∧ ∀ q ∈ k, Free ⟨q.1, 0, q.2⟩ ∧ group q.2 = c := by decide +kernel) :
    Ranked n (named i k) (place n i c) := ⟨h.1.map fun _ _ u => Prod.ext (congrArg Nm.kind u) (congrArg Nm.key u),
  List.forall_mem_map.2 fun q m => (h.2 q m).imp_right (congrArg _)⟩
theorem ranked_answers {n} (k) (h : k.Nodup ∧ ∀ q ∈ k, Free ⟨q.1, 0, q.2⟩ ∧ group q.2 = 6 := by decide +kernel) :
    Ranked n (cell "safeguard/sums" n :: named 0 k) (3 * n + 3) := have g : group "safeguard/sums" = 3 := by decide +kernel
  ⟨List.nodup_cons.2 ⟨fun m => let ⟨q, a, u⟩ := List.mem_map.1 m; by simpa [show q.2 = _ from congrArg Nm.key u, g] using (h.2 q a).2,
    (ranked (n := n) k 6 h).1⟩, List.forall_mem_cons.2 ⟨⟨.inl rfl, congrArg (place n n) g⟩, (ranked k 6 h).2⟩⟩
end Readable.Direct.Dy.Mixed
