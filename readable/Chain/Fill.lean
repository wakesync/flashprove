-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What no table holds can be filled in by its definitions. -/
import Chain.HeldRules
import Chain.Defined
noncomputable section
namespace Readable.Chain
open KL KL.Spec KL.Far Finset
open Nemotron (tok each)
section
variable (P : Setting) (Z : Bf16.Frame) (B : Seats) (i j : ℕ)
abbrev Tied (W : World) : Prop := ∀ R ∈ (earlyRules P Z B i 0).drop 7, R.Hold W
def sideRules (s : Bf16.Site) (key floor : ℕ) : List Spec.Ex :=
  (hots P i s key).zero.drop P.code.rules.length ++ (ties P i s 0 0).plain.zero.take 2 ++ squares i s floor
def pushRules : List Spec.Ex := let f (key : String) := ofPush Z B i j key; let G := gate Z B i
  [f "pairs/d" - distance P Z B i j, f "pairs/gated" - G * f "pairs/d",
    f "pairs/b" - (f "pairs/gated" + .num ((P.push j).lift - 1 : ℕ) * G - .total ((P.serving j).map (Far.phi P Z B i · * G)))]
def scoreRules : List Spec.Ex := (defined P Z B i).zero.take ((links P Z B i).length + 5) ++ (tabled P Z B i).zero.take 1
def definitions : List Spec.Ex := sideRules P i (queries Z B i) 0 12 ++ sideRules P i (keys Z B i) 10 18 ++ scoreRules P Z B i ++
  pushRules P Z B (i / 128) (i % 128)
end
def definedKeys (total : Bool) : List String := let side (s : String) (l : List String) := l.map (s ++ "_codes/" ++ ·)
  ["q", "k"].flatMap (side · (["high_states", "low_states", "rank_states", "signed", "mantissa_states"] ++
    (if total then ["power_states", "below"] else []) ++ ["mantissa", "power", "scale", "top"])) ++
  side "k" ["looked"] ++ side "q" ((if total then ["stepped"] else []) ++ ["coarse", "fine"]) ++ side "k" ["ranks"] ++
  ["", "1", "0"].map ("pairs/gate" ++ ·) ++ ["pairs/s", "pairs/c", "pairs/low", "pairs/d", "pairs/gated", "pairs/b"]
def level (key : String) : ℕ := if key = "pairs/low" then 64 else if key ∈ ["pairs/b", "pairs/H"] then 63 else
  if key = "k_codes/ranks" then 22 else if key ∈ definedKeys true then (definedKeys true).idxOf key + 1 else 0
/-- Later pushes come first. -/
def fillRank (n : Nm) : ℕ := 512 * level n.key + (2 * (127 - n.layer % 128) + if n.key = "pairs/H" then 1 else 0)
theorem rank_lt {m n : Nm} (h : level m.key < level n.key) : fillRank m < fillRank n := by unfold fillRank; split_ifs <;> omega
variable {P : Setting} {Z : Bf16.Frame} {B : Seats} {Y : Far.Plan} {W V : World} {i j : ℕ}
theorem drop_laid {K : Far.Code} {t l} : (K.laid t ++ { zero := l } : Rules).zero.drop K.rules.length = l :=
    List.drop_left' (by simp [Far.Code.laid])
theorem defines {key ixs y} (h : Within (fillRank · < fillRank ⟨.cell, i, key⟩) (· ∈ varsOf ixs) y) :
    Defines fillRank i (.leaf ⟨.cell, i, key⟩ ixs - y) := ⟨rfl, h⟩
macro "opened" t:term : tactic => `(tactic| simp only [$t:term, sideRules, scoreRules, pushRules, hots, drop_laid, ties,
    tiesBy, Far.plain, squares,
  defined, tabled, links, Rules.all, part, cell, onPair, ofPush, gate, linked, Far.queries, Bf16.queries, Far.keys,
      Bf16.site, Far.codes,
  if_true, if_false, Bool.false_eq_true, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
  List.take_succ_cons, List.take_zero, List.append_nil, Nat.reduceAdd, stateAt, planeAt, Far.readAt, linkTable, products,
      sameSlot, inSquare,
  Far.later, ifAlive, living, Far.live, Far.picked, copies, hotAt, Far.phi, datum, Ex.sums_cons, Ex.sums_nil, coarse, digit,
      Far.rows])
macro "ranked" : tactic => `(tactic| (
  (repeat' with_reducible first | apply defines | refine List.forall_mem_cons.2 ⟨?_, ?_⟩ | exact List.forall_mem_nil _)
  within; all_goals first
  | ((with_reducible apply rank_lt); dsimp only; decide +kernel)
  | (simp [AllVars, varsOf, tok, each, Batch.token, Bf16.channel, pairIx, keyIx, Aff.vars, Aff.add, var, KL.num, shift,
      radix]; done) | skip))
theorem defined_keys : (definitions P Z B i).map (bothSides · |>.1) = definedKeys P.total := by
  cases t : P.total <;> unfold definitions <;> opened t <;> rfl
theorem defines_sides : ∀ z ∈ sideRules P i (queries Z B i) 0 12 ++ sideRules P i (keys Z B i) 10 18, Defines fillRank i z := by
  cases t : P.total <;> opened t <;> ranked
theorem defines_scores : ∀ z ∈ scoreRules P Z B i, Defines fillRank i z := by
  cases t : P.total <;> opened t <;> ranked
theorem defines_push (lt : j < 128) : ∀ z ∈ pushRules P Z B i j, Defines fillRank (128 * i + j) z := by
  unfold pushRules distance
  opened if_true; ranked
  rename_i z m; have : j < z ∧ z < 128 := by unfold Setting.serving at m; split_ifs at m <;> simp at m <;> omega
  simp [fillRank, level]; omega
theorem square_eq {s floor e} (h : ∀ z ∈ squares i s floor, ∀ e, Ok e → Spec.prime ∣ z.val W e) (o : Ok e) :
    ((square i s).val W e : Residue) = (squareOf i s floor).val W e := by
  simp only [square, squareOf, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul, Int.cast_sum, Int.cast_mul]
  refine sum_congr rfl fun a x => sum_congr rfl fun b y => ?_
  have o := (o.update (Nat.le_of_lt_succ (mem_range.1 x))).update (Nat.le_of_lt_succ (mem_range.1 y))
  rw [residue_sub (h _ (.head _) _ o), residue_sub (h _ (.tail _ (.head _)) _ o)]
theorem laid_iff {s key} : (hots P i s key).Hold W ↔ (P.code.laid (Far.codes i s)).Hold W ∧
    ∀ z ∈ (hots P i s key).zero.drop P.code.rules.length, ∀ e, Ok e → Spec.prime ∣ z.val W e := by
  rw [hots, drop_laid]
  exact ⟨fun h => ⟨fun e o => ⟨fun z m => (h e o).1 z (List.mem_append_left _ m), (h e o).2, nofun⟩,
    fun z m e o => (h e o).1 z (List.mem_append_right _ m)⟩,
    fun h e o => ⟨List.forall_mem_append.2 ⟨(h.1 e o).1, (h.2 · · e o)⟩, (h.1 e o).2, nofun⟩⟩
theorem bounding_iff (s : P.total = false → ∀ z ∈ squares i (queries Z B i) 12 ++ squares i (keys Z B i) 18, ∀ e,
    Ok e → Spec.prime ∣ z.val W e) :
    let R := bounding P Z B i
    Rules.Hold { R with zero := R.zero.extract 1 3 ++ limits P Z B i } W ↔ R.Hold W ∧ (sameCopies Z B i).plain.Hold W := by
  intro R
  have this e (o : Ok e) : (∀ z ∈ R.zero.extract 1 3 ++ limits P Z B i, Spec.prime ∣ z.val W e) ↔
      (∀ z ∈ R.zero, Spec.prime ∣ z.val W e) ∧ ∀ z ∈ (sameCopies Z B i).plain.zero, Spec.prime ∣ z.val W e := by
    cases t : P.total; swap; · simp [R, limits, bounding, t]
    have s := List.forall_mem_append.1 (s t); have a := square_eq s.1 o; have b := square_eq s.2 o
    have k (x : ℤ) : Spec.prime ∣ x ↔ (x : Residue) = 0 := by simpa using (residue_eq (y := 0)).symm
    simp only [R, limits, bounding, t, Bool.false_eq_true, if_false, List.extract, List.cons_append, List.nil_append,
        List.drop, List.take,
      List.forall_mem_cons, List.forall_mem_append, eq_true (s.1 · · e o), eq_true (s.2 · · e o), Nat.reduceSub]
    simp only [k, Ex.val_sub, Ex.val_add, Int.cast_sub, Int.cast_add, a, b]; tauto
  exact ⟨fun h => ⟨fun e o => ⟨((this e o).1 (h e o).1).1, (h e o).2, (h e o).3⟩, fun e o => ⟨((this e o).1 (h e o).1).2,
      nofun, nofun⟩⟩,
    fun h e o => ⟨(this e o).2 ⟨(h.1 e o).1, (h.2 e o).1⟩, (h.1 e o).2, (h.1 e o).3⟩⟩
theorem ties_iff {s least lift} : (ties P i s least lift).Hold W ↔
    (∀ z ∈ (ties P i s 0 0).plain.zero.take 2, ∀ e, Ok e → Spec.prime ∣ z.val W e) ∧
    ∀ z ∈ tying P i s least lift, ∀ e, Ok e → Spec.prime ∣ z.val W e := by
  have this e : (∀ z ∈ (ties P i s least lift).plain.zero, Spec.prime ∣ z.val W e) ↔
      (∀ z ∈ (ties P i s 0 0).plain.zero.take 2, Spec.prime ∣ z.val W e) ∧
          ∀ z ∈ tying P i s least lift, Spec.prime ∣ z.val W e := by
    have k (x : ℤ) : Spec.prime ∣ x ↔ (x : Residue) = 0 := by simpa using (residue_eq (y := 0)).symm
    cases t : P.total <;> simp +contextual [ties, tiesBy, Far.plain, tying, t, k, sub_eq_zero, and_assoc, -Lin.val_ex]
  exact ⟨fun h => ⟨fun z m e o => ((this e).1 (h e o).1.1).1 z m, fun z m e o => ((this e).1 (h e o).1.1).2 z m⟩,
    fun h e o => ⟨⟨(this e).2 ⟨(h.1 · · e o), (h.2 · · e o)⟩, nofun, nofun⟩, nofun, nofun, nofun⟩⟩
theorem exists_fill (ok : P.ok Z B) (k : Known P B Y W) : ∃ V, (∀ n, ¬Unkept n → V n = W n) ∧ Known P B Y V ∧ ∀ i,
    (Hot P Z B i V ∧ Weighted P Z B i V) ∧ ((heldRules P Z B i).Hold V → (needs P Z B i).Hold V) ∧
    ((tieRules P Z B i).Hold V → Tied P Z B i V) := by
  have keys : (definedKeys P.total).Nodup ∧ "pairs/H" ∉ definedKeys P.total ∧ ∀ key ∈ "pairs/H" :: definedKeys P.total,
    ["pairs/", "q_codes/", "k_codes/"].any (·.toList <+: key.toList) := by cases P.total <;> decide +kernel
  obtain ⟨V, rest, all⟩ := exists_defined fillRank (definitions P Z B) (fun _ => defined_keys) keys.1
    (fun i => List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨defines_sides, defines_scores⟩, by
      simpa only [Nat.div_add_mod] using defines_push (i := i / 128) (Nat.mod_lt i (by decide))⟩)
    (fun V n l => if n.kind = .cell ∧ n.key = "pairs/H" then truth (V { n with key := "pairs/b" } (l.take 7) = l.getD 7 0) else
      if n.kind = .long ∧ n.key = "pairs/seen" then ∑ g ∈ range Z.sources, onAt W n.layer (l.getD 0 0) (l.getD 3 0) g *
        W ((values Z B n.layer).name "value") (l.set 3 g) else W n l) fun V U n c => by
    funext l; split; swap; · rfl
    rw [c _ (by simp [fillRank, And.right ‹_›, level])]
  have same n (u : ¬Unkept n) : V n = W n := by
    have c (a : n.kind = .cell) (m) := u (by rw [Unkept, if_pos a]; exact keys.2.2 n.key m)
    refine ((if_neg fun a => c a.1 (.tail _ a.2)).mp (rest n)).trans (funext fun l => ?_)
    exact (if_neg fun a => c a.1 (by simp [a])).trans (if_neg fun a => u (by simp [Unkept, a]))
  have hot i l : V ⟨.cell, i, "pairs/H"⟩ l = truth (V ⟨.cell, i, "pairs/b"⟩ (l.take 7) = l.getD 7 0) :=
    (congrFun ((if_neg fun a => keys.2.1 a.2).mp (rest _)) l).trans (if_pos ⟨rfl, rfl⟩)
  have d i key : V ⟨.data, i, key⟩ = W ⟨.data, i, key⟩ := same _ (by simp [Unkept])
  have K : Known P B Y V := ⟨k.toFixed.of (fun i key l => ?_) d, by simpa only [d] using k.heated,
      by simpa only [d] using k.first,
    by simpa only [d] using k.earlier, fun p e o => (congrFun (d 0 "living") _).trans (k.living p e o)⟩
  swap
  · have := rest ⟨.cell, i, key⟩; split at this; · exact this l
    rw [this]; dsimp only; split
    · unfold truth; split <;> simp [Spec.prime_val]
    · simpa using k.small i key l
  have H i j e : (ofPush Z B i j "pairs/H" [.on [label P j]]).val V e = truth ((ofPush Z B i j "pairs/b").val V e = e (label
      P j)) := by
    simp [ofPush, onPair, cell, hot, pairIx, keyIx]
  refine ⟨V, same, K, fun i => ?_⟩
  have A := all i; simp only [definitions, sideRules, scoreRules, List.forall_mem_append] at A
  obtain ⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, ⟨k1, k2⟩, k3⟩, s1, s2⟩, -⟩ := A
  refine ⟨⟨fun j _ e _ u => (H ..).trans (if_pos u), fun e o => ⟨(s2 · · e o), nofun, nofun⟩,
    fun e o => ⟨⟨nofun, nofun, nofun⟩, List.forall_mem_singleton.2 ?_, nofun, nofun⟩⟩, fun h => .all ?_, fun h => ?_⟩
  · have := (if_neg (by simp)).mp (rest ⟨.long, i, "pairs/seen"⟩)
    have c : V ⟨.cell, i, "copies"⟩ = W _ := same _ (by simp [Unkept])
    have v : V ((values Z B i).name "value") = W _ := same _ (by simp [Unkept, Bf16.Site.name, values, Bf16.site])
    rw [Dy.val_sub, sub_eq_zero, seenAt, Bf16.long, Dy.val_leaf, this]
    simp [Bf16.Site.value, Bf16.Site.part, Dy.val_leaf, c, v, onAt, Nat.sub_add_cancel ok.1.2.2.2.2.1, Bf16.channel, sum_div,
        mul_div_assoc]
    simp [values, Bf16.site, Bf16.channel, Batch.card, Batch.slot]; rfl
  · simp only [List.forall_mem_cons]
    refine ⟨laid_iff.2 ⟨h.of_all (.head _), q1⟩, laid_iff.2 ⟨h.of_all (.tail _ (.head _)), k1⟩, ((bounding_iff fun _ =>
      List.forall_mem_append.2 ⟨q3, k3⟩).1 (h.of_all (.tail _ (.tail _ (.head _))))).1, .all (List.forall_mem_cons.2 ⟨fun e o =>
      ⟨fun z m => s1 z (by rwa [defined, Rules.all, List.flatMap_cons, List.take_left' (by simp)]) e o, nofun, nofun⟩,
      List.forall_mem_map.2 fun j m e o => ?_⟩), nofun⟩
    have lt : j < 128 := by have := List.mem_range.1 m; unfold Setting.pushes at this; split at this <;> omega
    have A := (List.forall_mem_append.1 (all (128 * i + j))).2
    rw [show (128 * i + j) / 128 = i by omega, show (128 * i + j) % 128 = j by omega] at A
    refine ⟨(List.forall_mem_append (l₁ := [_, _, _])).2 ⟨(A · · e o), List.forall_mem_singleton.2 ?_⟩, nofun,
        List.forall_mem_singleton.2 ?_⟩
    · rw [Ex.val_sub, Ex.val_mul, Ex.val_mul, H, truth]; split; swap; · simp
      simp [*, k.index j (List.mem_range.1 m) _ (o (label P j))]
    · dsimp only; rw [hot, truth]; split <;> simp
  · exact List.forall_mem_cons.2 ⟨ties_iff.2 ⟨q2, fun z m e o => (h e o).1 z (List.mem_append_left _ m)⟩,
      List.forall_mem_singleton.2 (ties_iff.2 ⟨k2, fun z m e o => (h e o).1 z (List.mem_append_right _ m)⟩)⟩
theorem held_of (n : (needs P Z B i).Hold W) (s : (sameCopies Z B i).Hold W) : (heldRules P Z B i).Hold W := by
  have b := n.of_all (.tail _ (.tail _ (.head _)))
  refine .all (List.forall_mem_cons.2 ⟨(laid_iff.1 (n.of_all (.head _))).1,
      List.forall_mem_cons.2 ⟨(laid_iff.1 (n.of_all (.tail _ (.head _)))).1,
    List.forall_mem_singleton.2 ((bounding_iff fun t z m e o => (b e o).1 z ?_).2 ⟨b, (s · · |>.1)⟩)⟩⟩)
  simp only [bounding, t, Bool.false_eq_true, if_false, List.append_assoc]; exact .tail _ (List.mem_append_right _ m)
theorem tie_of (t : Tied P Z B i W) : (tieRules P Z B i).Hold W := fun e o => ⟨List.forall_mem_append.2
  ⟨((ties_iff.1 (t _ (.head _))).2 · · e o), ((ties_iff.1 (t _ (.tail _ (.head _)))).2 · · e o)⟩, nofun, nofun⟩
theorem hot_of (ok : P.ok Z B) (k : Known P B Y W) (n : (needs P Z B i).Hold W) (h : (hotSums P Z B i).Hold W) :
    Hot P Z B i W := by
  intro j lt e o u; have m := List.mem_range.2 lt; have s := push_sizes ok lt
  have D := (n.of_all (.tail _ (.tail _ (.tail _ (.head _))))).of_all (.tail _ (List.mem_map_of_mem m))
  have z := (h e o).1 _ (List.mem_map_of_mem m); have le : e (label P j) ≤ _ - 1 := o _
  rw [Ex.val_sub, Ex.val_sum, sum_eq_single_of_mem (e (label P j)) (mem_range.2 (Nat.lt_add_one_of_le (o _))) fun x c ne => ?_,
    Function.update_eq_self] at z
  · exact eq_of_small z (k.small ..) (by simp)
  have c : x ≤ _ - 1 := Nat.le_of_lt_succ (mem_range.1 c)
  have A := D _ (o.update (v := label P j) c); have w := A.within _ (.head _)
  have y := A.zero _ (.tail _ (.tail _ (.tail _ (.head _))))
  have free : vals (Function.update e (label P j) x) (pairIx Z B) = vals e (pairIx Z B) := by
      simp [pairIx, keyIx, Batch.card, Batch.slot]
  simp only [ofPush, onPair, cell, Ex.val_sub, Ex.val_mul, Ex.val_leaf, vals_append, free, vals_cons, vals_nil, Ix.val_one,
    Function.update_self, k.index j lt x c] at w y u ⊢
  by_contra r; rw [show W _ _ = 1 by omega, u, one_mul, one_mul] at y
  have := Int.eq_zero_of_abs_lt_dvd y (by rw [Spec.prime_val, abs_lt]; omega); omega
theorem kept {key} (m : key ∈ ["copies", "rows", "q" ++ "_codes", "k" ++ "_codes", "keys", "q", "k"]) :
    ¬Unkept ⟨.cell, i, key⟩ := by
  rw [Unkept, if_pos rfl]; show ¬List.any _ (String.toList · <+: key.toList); revert key; decide +kernel
theorem kept_congr {R : Rules} (a : ∀ z ∈ R.zero, Within (¬Unkept ·) (fun _ => True) z) (b : ∀ q ∈ R.bits, ¬Unkept q.1.table)
    (c : R.within = []) (same : ∀ n, ¬Unkept n → V n = W n) (h : R.Hold W) : R.Hold V := fun e o =>
  ⟨fun z m => a z m V W e e same (fun _ _ => rfl) ▸ (h e o).1 z m, fun q m => by
    simpa only [Cell.bits, same _ (b q m)] using (h e o).2 q m, by simp [c]⟩
variable (same : ∀ n, ¬Unkept n → V n = W n)
include same
theorem held_congr : ((heldRules P Z B i).Hold V ↔ (heldRules P Z B i).Hold W) ∧ ((tieRules P Z B i).Hold V ↔
    (tieRules P Z B i).Hold W) := by
  have both {R} (a b c) : Rules.Hold R V ↔ R.Hold W := ⟨kept_congr a b c fun n u => (same n u).symm, kept_congr a b c same⟩
  refine ⟨both ?_ ?_ rfl, both ?_ nofun rfl⟩ <;> cases t : P.total <;> simp only [heldRules, tieRules, tying, limits,
      bounding, squareOf,
    sameCopies, sameInRequest, Far.Code.laid, t, Far.lift, reaches, Bf16.Site.form, Rules.all, List.flatMap_cons,
        List.flatMap_nil, if_true,
    if_false, Bool.false_eq_true, List.extract, List.cons_append, List.drop, List.take, Nat.reduceSub, Far.plain] <;> opened t <;>
    simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map] <;> (repeat' apply And.intro) <;> within
  all_goals first
    | (simp only [AllVars, or_true, implies_true]; done) | exact kept (by decide +kernel) | contradiction | simp [Unkept]
theorem pairs_congr [Far] {P : Pairs} : (P.Of V i ↔ P.Of W i) ∧ (P.Summed V i ↔ P.Summed W i) := by
  have c (key) (m : key ∈ _ := by simp) := same _ (kept (i := i) m)
  have l (key) (m : key ≠ "pairs/seen" := by decide +kernel) : V ⟨.long, i, key⟩ = W ⟨.long, i, key⟩ := same _ (by simpa [Unkept])
  constructor
  · unfold Pairs.Of Codes Cell.bits liveAt onAt farAt
    simp only [(held_congr same).1, Far.rows, Far.codes, Far.queries, Bf16.queries, Far.keys, Bf16.site, c "copies", c "rows",
      c ("q" ++ "_codes"), c ("k" ++ "_codes")]
  · unfold Pairs.Summed seenIn onAt
    simp only [Far.total, revived, mix, Bf16.long, Dy.leaf, Ex.val_leaf, c "copies", l "pairs/total", l "pairs/other",
        l "pairs/mix"]
    rw [same (Bf16.Site.name ..) (by simp [Unkept, Bf16.Site.name, values, Bf16.site])]
end Readable.Chain
