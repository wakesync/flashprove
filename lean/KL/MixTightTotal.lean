-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixTightTotal.lean: a frame by kinds is total. -/
import KL.MixTightBody
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix.Tight
open Finset Function Spec Ends Nemotron Dy
open Ints (Here)
variable {K : Tight} {B : Batch} {S : Starts} {L : World} {w : Layer} {i : ℕ} {k : Kind} {nb ne na : ℕ} {q : Manner} {sb : Bool} {U : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
/-- The tensor has these rows of each request. -/
def Rows (K : Tight) (B : Batch) (S : Starts) (L : World) (x : Dy) (U : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) : Prop := ∀ a s t e, Here B a s t e → x.val L e = U a s (B.start S a s t) (t - B.start S a s t) (e K.Z.d)
theorem Rows.back {x} (h : K.Rows B S L x U) (a s t r) (m : r ≤ t - B.start S a s t) (e) (H : Here B a s (B.start S a s t + r) e) : x.val L e = U a s (B.start S a s t) r (e K.Z.d) := by
  have := start_le (B := B) (L := S) (a := a) (s := s) (t := t); rw [h _ _ _ e H, start_between (t := t) (by omega) (by omega), Nat.add_sub_cancel_left]
theorem again {a s t e} (H : Here B a s t e) : let o := B.start S a s t; B.start S a s (o + (t - o)) = o ∧ Here B a s (o + (t - o)) e := by intro o; rw [Nat.add_sub_cancel' start_le]; exact ⟨rfl, H⟩
theorem big {y z : ℚ} {c c' : Bool} {P : Part} {V t d} (hy : Short y) (hz : |z| ≤ 2 ^ 272) (u : ∀ Q ∈ (if c' then [P] else []), |Q.update w V t d| ≤ 2 ^ 272) : |y + ((if c then z else 0) + further w (if c' then [P] else []) V t d)| ≤ 2 ^ 276 :=
  (add_le hy.2 (add_le (B := 2 ^ 272) (show _ ≤ (2 : ℚ) ^ 272 by split; exacts [hz, by simp]) ((further_le u).trans (by split <;> simp)))).trans (by norm_num)
theorem Forced.total (h : K.Forced B) : (∀ P ∈ (K.plan k).mixers, P.Total K.Z B "norm1" "numbers1" 547) ∧ ∀ P ∈ (K.plan k).seconds, P.Total K.Z B "norm2" "numbers2" 266 :=
  ⟨fun _ m => List.mem_singleton.1 (under.1 m) ▸ h.2.2.1, fun _ m => List.mem_singleton.1 (under.2 m) ▸ h.2.2.2⟩
variable (h : K.Forced B)
section
variable [Reach] (hw : Sized K.Z w) (hd : Switched w) (fit : ∀ P ∈ (K.plan k).parts, P.Fit w) (hU : ∀ a s o r d, Short (U a s o r d))
include h hw fit hU
theorem first_fill : FillAt i (K.firstTags k) fun L => ∀ W x, x.point = 133 → (K.plan k).Stage B S W L i w → K.Rows B S L x U → (∀ R ∈ K.firstRules B i k x, R.Hold L) ∧ ∀ R ∈ K.firstMore B i k x, R.Hold L := by
  let o := B.start S; let X a s t := U a s (o a s t) (t - o a s t); have z : K.Z.ok B := h.2.1.1; have p := (h.total (k := k)).1
  refine ((fill_if (Q := fun c L => ∀ W x, x.point = 133 → (K.plan k).Stage B S W L i w → K.Rows B S L x U → ∀ R ∈ (if c then headRules K.Z B i x else [normRules K.Z B i "norm1" "numbers1" x]) ++ if c then headMore K.Z B i x else [], R.Hold L)
    ((heads_fill S z hw (X := X) fun _ _ _ _ => hU ..).imp fun _ q W x y C => q W x y C.toSet C.woken)
    ((norm_fill (B := B) ⟨z.1, z.2.1⟩ "norm1" "numbers1" hw.norms.1 (X := X) fun _ _ _ _ => hU ..).imp fun _ q W x _ C r => List.forall_mem_singleton.2 (q W x C.long (C.weights ("numbers1", _) (by simp [Bf16.shapes, each])) r))).and
    ((fill_parts fun P n => (p P n).fill S w i X hw.toPlain (fit P (List.mem_append_left _ n)) fun _ _ _ _ => hU ..).and
      (k.stores.1.fill (Z := K.Z) (B := B) fun | [a, s, t, d] => K.mixed k w (U a s (o a s t)) (t - o a s t) d | _ => 0))).imp ?_
  rintro L ⟨hd, mx, md⟩ W x xp C hx
  replace hd := List.forall_mem_append.1 (hd W x xp C hx)
  replace mx P n := mx P n W x xp (C.ground P (List.mem_append_left _ n) _ _ _ (hd.1 _ (by split_ifs <;> exact .head _))) hx
  have two : ∀ R ∈ (K.firstRules B i k x).take 2, R.Hold L := List.forall_mem_cons.2 ⟨.all hd.1, List.forall_mem_singleton.2 (.all (List.forall_mem_map.2 (mx · · |>.1)))⟩
  have pt : 266 ≤ k.first.point ∧ ∀ P ∈ (K.plan k).mixers, (P.updateEx B i x).point ≤ k.first.point := by
    revert p; unfold Kind.first plan; dsimp only; split_ifs; exacts [fun p => ⟨by decide, fun P n => (p P n).point _ _ xp⟩, fun _ => ⟨le_rfl, nofun⟩]
  replace md e he := md _ _ _ e (K.mixedEx B i k x) (here he) (max_le (by omega) (max_le (by split; exacts [pt.1, Nat.zero_le _]) (further_point pt.2))) (mixed_sum h C (again (here he)).1 (hx.back _ _ _) (again (here he)).2 two)
    (big (hU ..) ((sum_le (A := 128 * (2 ^ 128 * 2 ^ 128)) (fun _ _ => sum_le (fun _ _ => mul_le (by split; exacts [(nearest_short _).2, by simp]) (hw.short ..).2) le_rfl) z.2.2.2.1.le).trans (by norm_num))
      fun P n => (p P n).size _ _ _ _ hw.toPlain (fit P (List.mem_append_left _ n)))
  refine ⟨List.forall_mem_append.2 ⟨two, List.forall_mem_singleton.2 (md · · |>.1)⟩, List.forall_mem_cons.2 ⟨.all ?_, List.forall_mem_cons.2 ⟨.all (List.forall_mem_map.2 (mx · · |>.2)),
    List.forall_mem_singleton.2 (md · · |>.2)⟩⟩⟩
  cases c : k.attends; · nofun
  simp only [c, if_true] at hd ⊢
  refine List.forall_mem_cons.2 ⟨fun e he => ⟨⟨nofun, nofun, nofun⟩, nofun, ?_, nofun⟩, hd.2⟩
  have y := zeros (hd.1 _ (List.mem_of_getElem? (i := 3) rfl) e he); have A : _ = w "awake" [e K.Z.head] ∧ _ := C.woken e he
  obtain ⟨g, -, n⟩ := hw.sources _ (Nat.lt_of_le_sub_one z.2.2.1 (he K.Z.head))
  simp only [plan] at A
  simp only [List.forall_mem_cons, val_sub, sub_eq_zero, A.1, C.weights ("sources", each [K.Z.head, K.Z.source]) (by simp [Bf16.shapes, plan]) e he, vals_each, List.map, n _ (Nat.lt_of_le_sub_one z.2.2.2.2.1 (he K.Z.source))] at y ⊢
  rw [y.2.2.1, y.2.2.2.2.2.2.1]; exact ⟨by split <;> simp, by rcases A.2 with c | c <;> simp [c], nofun⟩
include hd in
theorem second_fill : FillAt i (K.secondTags k) fun L => ∀ W x, x.point = 133 → (k.gates → x = (middles K.Z B i).value) → (K.plan k).Stage B S W L i w → K.Rows B S L x U →
    (∀ R ∈ K.secondRules B i k x, R.Hold L) ∧ ∀ R ∈ K.secondMore B i k x, R.Hold L := by
  let o := B.start S; let X a s t := U a s (o a s t) (t - o a s t); have z : K.Z.ok B := h.2.1.1; have p := (h.total (k := k)).2
  unfold secondTags; by_cases c : k.halves; swap
  · rw [if_neg c]; exact fill_none fun _ _ _ _ _ _ _ => by rw [secondRules, secondMore, if_neg c, if_neg c]; exact ⟨nofun, nofun⟩
  rw [if_pos c]
  refine ((fill_if (Q := fun c L => ∀ W x, (c → x = (middles K.Z B i).value) → (K.plan k).Stage B S W L i w → K.Rows B S L x U → ∀ R ∈ (if c then gatedRules K.Z B i else [normRules K.Z B i "norm2" "numbers2" x]) ++ if c then gatedMore K.Z B i else [], R.Hold L)
    ((gated_fill (h.1.2.2 i) z hw.toPlain hd (X := X) fun _ _ _ _ => hU ..).imp fun _ q W x y C r => q W C.toBasis (y rfl ▸ r))
    ((norm_fill (B := B) ⟨z.1, z.2.1⟩ "norm2" "numbers2" hw.norms.2 (X := X) fun _ _ _ _ => hU ..).imp fun _ q W x _ C r => List.forall_mem_singleton.2 (q W x C.long (C.weights ("numbers2", _) (by simp [Bf16.shapes, each])) r))).and
    ((fill_parts fun P n => (p P n).fill S w i X hw.toPlain (fit P (List.mem_append_right _ n)) fun _ _ _ _ => hU ..).and
      (k.stores.2.fill (Z := K.Z) (B := B) fun | [a, s, t, d] => K.halved k w (U a s (o a s t)) (t - o a s t) d | _ => 0))).imp ?_
  rintro L ⟨gt, sc, out⟩ W x xp y C hx
  replace gt := List.forall_mem_append.1 (gt W x y C hx)
  replace sc P n := sc P n W x xp (C.ground P (List.mem_append_right _ n) _ _ _ (gt.1 _ (by split_ifs with g; exacts [y g ▸ .head _, .head _]))) hx
  have two : ∀ R ∈ (K.secondRules B i k x).take 2, R.Hold L := by rw [secondRules, if_pos c]; exact List.forall_mem_cons.2 ⟨.all gt.1, List.forall_mem_singleton.2 (.all (List.forall_mem_map.2 (sc · · |>.1)))⟩
  have pt : 266 ≤ k.second.point ∧ ∀ P ∈ (K.plan k).seconds, (P.updateEx B i x).point ≤ k.second.point := by
    revert p; unfold Kind.second plan; dsimp only; split_ifs; exacts [fun p => ⟨by decide, fun P n => (p P n).point _ _ xp⟩, fun _ => ⟨le_rfl, nofun⟩]
  have n1 := z.2.2.2.2.2.2.1.le
  replace out e he := out _ _ _ e (K.halvedEx B i k x) (here he) (max_le (by omega) (max_le (by split; exacts [pt.1, Nat.zero_le _]) (further_point pt.2))) (halved_sum h C (again (here he)).1 (hx.back _ _ _) (again (here he)).2 c y two)
    (big (hU ..) ((add_le (sum_le (fun _ _ => mul_le (nearest_short _).2 (hw.short ..).2) n1) (sum_le (fun _ _ => mul_le (nearest_short _).2 (hw.short ..).2) n1)).trans (by norm_num))
      fun P n => (p P n).size _ _ _ _ hw.toPlain (fit P (List.mem_append_right _ n)))
  rw [secondRules, if_pos c] at two ⊢; rw [secondMore, if_pos c]
  exact ⟨List.forall_mem_append.2 ⟨two, List.forall_mem_singleton.2 (out · · |>.1)⟩, List.forall_mem_cons.2 ⟨.all gt.2, List.forall_mem_cons.2 ⟨.all (List.forall_mem_map.2 (sc · · |>.2)), List.forall_mem_singleton.2 (out · · |>.2)⟩⟩⟩
end
include h
/-- **The body is total.** -/
theorem total (t : K.tidy) (hB : B.broad) : K.core.Total (K.frame B nb ne na q sb) where
  reads := (of_decide_eq_true t).2.1.2
  plain q m := (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true t).2.2.2.1 q m)).1
  whole := h.1.2.2
  spare := ⟨fun _ => by simpa using (ok_is h.1.1).2.2.2.2.2.1.1, fun q m => (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true t).2.2.2.1 q m)).2⟩
  apart := (of_decide_eq_true t).1.2.2
  keys := List.forall_mem_append.2 ⟨by simp [core, Plan.core, longData, Words.data, powers, wordData, stepData, onSteps, or_imp, forall_and, -Prod.exists, -Prod.forall],
    List.forall_mem_flatMap.2 fun P m q u => List.mem_append_right _ (List.mem_flatMap.2 ⟨P, m, ((List.mem_append.1 m).elim (h.total.1 P · |>.keys) (h.total.2 P · |>.keys)) q u⟩)⟩
  point := by show (probedEx K.Z B K.Z.layers).point ≤ _; rw [probedEx, if_neg (lt_irrefl _)]; cases K.Z.layers <;> exact le_rfl
  grid w u i t c hu := by
    have s : Grid 133 (K.full.stream (numbers (K.filled w)) u i t c) := by cases i; exacts [hu .., (nearest_short _).1]
    show Grid _ (K.full.probed ..); unfold Plan.probed; split_ifs <;> exact (s.mul (q := 148) ⟨(_ : ℕ), rfl⟩).mul (q := 133) ⟨_, rfl⟩
  blank W l _ := by
    obtain ⟨-, ⟨n, -⟩, -, -, z⟩ := of_decide_eq_true t
    have l' (i) (m : i < K.Z.layers) := l.mono (b' := K.plainer i) fun _ u => mem_layers m u
    have p (i) (m : i < K.Z.layers) P (u : P ∈ (K.at i).parts) := ((List.mem_append.1 u).elim (h.total.1 P · |>.blank) (h.total.2 P · |>.blank)) W i ((l' i m).mono fun _ y => List.mem_append_right _ (List.mem_flatMap.2 ⟨P, u, y⟩))
    have sub (i) (c : i < K.Z.layers) := ((within (mem_seen c)).1.append (within (mem_seen c)).2).flatMap (·.onceKeys)
    refine ⟨all_layers fun i m => List.forall_mem_append.2 ⟨?_, List.forall_mem_flatMap.2 fun P u => (p i m P u).1⟩,
      (Fills.layers (Q := fun i V => i < K.Z.layers → _) fun i => if c : i < K.Z.layers then (Fills.list (fun P u => (p i c P u).2) (n.sublist (sub i c))).mono
        (fun _ y => ⟨y.1, y.2.1, (sub i c).subset y.2.2⟩) fun _ y _ => y else .none fun _ y => absurd y c).imp fun V y s =>
      .all (all_layers fun i m => List.forall_mem_cons.2 ⟨fun e _ => ⟨?_, nofun, nofun⟩, List.forall_mem_map.2 fun P u => y i m P u s⟩)⟩
    · split; swap; · nofun
      have : W.weights i "awake" = 0 := (l' i m).zero (List.mem_append_left _ (by rw [if_pos ‹_›]; exact .head _)) (by simp [Frame.head, Axis.limb])
      exact List.forall_mem_singleton.2 fun e _ => ⟨0, by norm_num, by simp [Plan.bits, Among.has, Spec.limbed, limbOf, this]⟩
    unfold Plan.narrowed; dsimp only; split; swap; · nofun
    refine List.forall_mem_map.2 fun x u => ?_
    obtain ⟨⟨_, _, _⟩, a, rfl, rfl, d⟩ := z i m x u
    have : V ⟨.weight, i, x.1⟩ = 0 := (congrFun₂ s ..).trans ((l' i m).zero a d)
    simp [Bf16.Whole.counted, this]
  fill S T u hS F hu := by
    obtain ⟨⟨n, n', -⟩, -, few, -⟩ := of_decide_eq_true t; letI := B.reach
    have f := h.whole F; let T' := K.filled T; have z : K.Z.ok B := h.2.1.1
    have O : Fitted K.Z T' := f.frame.fitted z few
    have same (i) (hi : i < K.Z.layers) : ∀ q ∈ K.full.shapes i, ∀ e, Ok e → trimmed T' i q.1 (vals e q.2) = numbers T' i q.1 (vals e q.2) := by
      have sets (q) (m : q ∈ K.full.bits i :: K.full.parts.flatMap (·.sets i)) := f.1 q (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, m⟩))
      refine List.forall_mem_append.2 ⟨(O.layers i hi).2, List.forall_mem_cons.2 ⟨fun e he => if_pos ?_, List.forall_mem_flatMap.2 fun P m q y e he => if_pos ?_⟩⟩
      · have := (sets _ (.head _)).number he; simp only [Plan.bits] at this; push_cast at this; rw [if_neg (by simp), abs_le]; constructor <;> linarith [this.1, this.2]
      have := (sets _ (.tail _ (List.mem_flatMap.2 ⟨P, m, List.mem_map_of_mem y⟩))).number he
      have z := ((List.mem_append.1 m).elim (List.mem_singleton.1 · ▸ h.2.2.1.small) (List.mem_singleton.1 · ▸ h.2.2.2.small) : ∀ q ∈ P.shapes, _) q y
      rw [if_neg z.1]; exact abs_le.2 ⟨le_trans (by exact_mod_cast z.2.1) this.1, this.2.trans (by exact_mod_cast z.2.2)⟩
    let R (i a s o) := K.stream (trimmed T') (fun r => u a s (o + r)) i
    have sh (i a s o t d) : Short (R i a s o t d) := by cases i; exacts [hu .., (short ..).2]
    refine (((weights_fill (i := 0) T (lastShapes K.Z)).and (norm_fill (B := B) ⟨z.1, z.2.1⟩ "last/norm" "last/numbers" O.last.1 fun a s t => sh K.Z.layers a s (B.start S a s t) (t - B.start S a s t))).fill n' |>.append
      ((Fill.all (fun i : Fin K.Z.layers => have c := mem_seen i.2; have y P m := (Plan.fits h.2.1 f i.2 (same i i.2)).2 P (under_parts (k := K.kind i) m)
        ((FillAt.longs _ (fun q x => Spec.limbed fun j => T' i q.1 (x ++ [j])) ((K.at i).shapes 0)).and ((first_fill (S := S) (i := i) h (O.layers i i.2).1.1 y (sh i)).and
          (second_fill (S := S) h (O.layers i i.2).1.1 ((O.layers i i.2).1.2 (h.1.2.2 i)) y (U := fun a s o => K.middle (K.kind i) (trimmed T' i) (R i a s o)) fun _ _ _ _ _ => (short ..).1))) (n _ c).of_append_right)
        fun _ _ _ a b => Fin.ext (a.1.symm.trans b.1)).mono (N' := Tagged (K.seen.flatMap K.layerTags)) (fun _ ⟨i, a⟩ => List.mem_flatMap.2 ⟨_, mem_seen i.2, a.2⟩) fun _ => id)
      fun _ a b => let ⟨k, c, d⟩ := List.mem_flatMap.1 b; List.disjoint_of_nodup_append (n k c) a d).mono (fun _ => id) ?_
    rintro L ⟨⟨lw, ln⟩, p⟩ W based b rfl h0
    have eq : L.weights = W.weights := funext₂ fun _ _ => b.same _ (by simp)
    have sz (i) : (K.at i).shapes 0 = (K.at i).shapes i := by simp [Plan.shapes, Bf16.shapes, plan, h.1.2.2]
    have C (i) (hi : i < K.Z.layers) := stage h hB hS based b F hi (same i hi) fun q m e he => by rw [same i hi q (under_shapes m) e he, weights, val_long, (p ⟨i, hi⟩).1 q (sz i ▸ m)]; rfl
    have step (i) (hi : i < K.Z.layers) (r : K.Rows B S L (streamEx K.Z B i) (R i)) := by
      have x := (p ⟨i, hi⟩).2.1 W _ (stream_point i) (C i hi) r
      have r' : K.Rows B S L _ fun a s o => K.middle (K.kind i) (trimmed T' i) (R i a s o) := fun _ _ _ _ H => middle_is h (C i hi) (again H).1 (r.back _ _ _) (again H).2 x.1
      have y := (p ⟨i, hi⟩).2.2 W _ rfl gated_reads (C i hi) r'
      exact And.intro (And.intro x y) (show K.Rows B S L (streamEx K.Z B (i + 1)) (R (i + 1)) from fun _ _ _ _ H => added_is h (C i hi) (again H).1 (r'.back _ _ _) (again H).2 rfl y.1)
    have all (i) (hi : i ≤ K.Z.layers) : K.Rows B S L (streamEx K.Z B i) (R i) := by
      induction i with
      | zero => exact fun a s t e H => (h0 a s t e H).trans (congrArg (u a s · _) (Nat.add_sub_cancel' start_le).symm)
      | succ i ih => exact (step i hi (ih (by omega))).2
    have q (i) (m : i < K.Z.layers) := (step i m (all i m.le)).1
    refine ⟨.all (List.forall_mem_cons.2 ⟨lw eq, List.forall_mem_cons.2 ⟨ln W _ ⟨b.same, fun q m => b.data q (List.mem_append_left _ m)⟩ (fun e he => (spelled_out b (lw eq) _ (.head _) e he).trans (by
        rw [O.last.2 e he, numbers_eq, numbers_eq, show T' 0 _ = _ from filled_has kept.2.1])) (all _ le_rfl), List.forall_mem_map.2 fun i m => have m := List.mem_range.1 m; .all (List.forall_mem_cons.2 ⟨fun e _ => ⟨⟨nofun, nofun, nofun⟩, nofun, nofun,
        List.forall_mem_map.2 fun x y => ?_⟩, List.forall_mem_append.2 ⟨(q i m).1.1, (q i m).2.1⟩⟩)⟩⟩),
      .all (List.forall_mem_cons.2 ⟨fun e he => ⟨⟨nofun, nofun, nofun⟩, nofun, List.forall_mem_singleton.2 (by have := h0 _ _ _ e (here he); dsimp only at this ⊢; rw [this]; exact_mod_cast (hu ..).2), nofun⟩,
        List.forall_mem_map.2 fun i m => .all (List.forall_mem_append.2 ⟨(q i (List.mem_range.1 m)).1.2, (q i (List.mem_range.1 m)).2.2⟩)⟩)⟩
    have y := List.mem_filter.1 y; refine (congrFun ((p ⟨i, m⟩).1 x (sz i ▸ y.1)) _).trans ?_
    have g : (!K.gone ⟨.weight, i, x.1⟩) = true := by
      have := (ok_is h.1.1).2.2.1; simp only [Both.reads, Bool.and_eq_true, List.all_eq_true] at this
      refine (this.2 (i, x) ?_).2
      simp only [core, Both.all, Exacts.all, layerRules, spelledOut, List.map_cons, List.map_map, List.flatMap_cons, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, comp_def]
      exact .inr (.inr ⟨_, ⟨i, m, rfl⟩, List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 y))⟩)
    simp only [T', filled_has (T := W.weights) (show K.gone ⟨.weight, i, x.1⟩ = false by simpa using g), b.same ⟨.weight, i, x.1⟩ (by simp)]; rfl
end KL.Bf16.Mix.Tight
