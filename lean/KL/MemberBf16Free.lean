-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Free.lean: lawful numbers pass the rules of the frame without menu, strict and pins. -/
import KL.MemberBf16Plain
set_option exponentiation.threshold 900
namespace KL.Bf16.Whole
open Finset Function Spec Nemotron
variable {X : Whole} {N : ℕ → Layer} {n k used row} {b : Tensors}
variable (X N b) in
/-- The given words are those of b, or 0 where the menu's rows come. -/
noncomputable def begun : Tensors := fun i key => if X.given key then if X.fixed i ∧ key ∈ ["turn_q", "turn_k"] then 0 else b i key else limbs (N i key)
theorem begun_own {key} (h : ¬X.given key) (i) : X.begun N b i key = limbs (N i key) := if_neg h
theorem own_keys {key} (h : key ∉ ["far", "heat", "turn_q", "turn_k"]) : ¬X.given key := by revert h; simp +contextual [given]
theorem among_free {i s} (n : ¬(X.fixed i ∧ s.1 ∈ ["turn_q", "turn_k"])) : X.lax.free.among i s = X.among i s := by
  unfold among; refine if_congr .rfl rfl (if_ctx_congr .rfl (fun c => ?_) fun _ => rfl)
  rw [show X.turnSet i s.1 = X.lax.free.turnSet i s.1 by unfold turnSet; rw [if_neg fun f => n ⟨f, c⟩, if_neg fun f : X.lax.free.fixed i => f.1 rfl]; rfl]
theorem word_keys {Z i s} (m : s ∈ words Z i) : (s.1 ∈ ["numbers1", "numbers2", "last/numbers"] → (s.1 = "numbers1" ∨ s.1 = "numbers2") ∧ s.2 = each [number, piece]) ∧ s.1 ≠ "head/unused" := by
  have : s ∈ firstShapes Z ∨ s ∈ expertShapes Z ∨ s ∈ loneShapes Z i ∨ s ∈ farShapes Z := by unfold words shapes at m; split_ifs at m <;> simp only [List.mem_append, List.not_mem_nil] at m <;> tauto
  clear m; rcases this with m | m | m | m <;> revert s <;> simp only [firstShapes, expertShapes, loneShapes, farShapes, List.forall_mem_cons] <;> simp
namespace Lawful
variable (L : X.Lawful N n k used row) (r : X.Ready)
include L r
theorem sets (F : X.Format b) : ∀ q ∈ X.lax.free.sets, q.Holds (X.begun N b) := by
  have one (i s) (m : X.among i s ∈ X.sets) (norm : s.1 ∈ ["numbers1", "numbers2", "last/numbers"] → (i, s.1) ∈ X.Z.norms ∧ s.2 = each [number, piece]) (last : s.1 = "head/unused" → i = 0 ∧ s.2 = each [X.ends.word]) :
      (X.lax.free.among i s).Holds (X.begun N b) := by
    by_cases g : X.given s.1
    · by_cases t : X.fixed i ∧ s.1 ∈ ["turn_q", "turn_k"]
      · refine fun e _ => ⟨0, by norm_num, ?_, fun j _ => by simp only [among_is, begun, if_pos g, if_pos t]; simp [limbOf]⟩
        rw [among, if_neg (by have := t.2; clear * - this; revert this; simp +contextual [or_imp]), if_pos t.2]; simp [Among.has, Spec.limbed, limbOf]
      · intro e he; simpa only [among_free t, among_is, begun, if_pos g, if_neg t] using F.1 _ m e he
    have o := begun_own (N := N) (b := b) g i; have f := L.finite i s.1
    unfold among; split_ifs with a c d h
    · rw [(norm a).2]; exact (L.norms _ (norm a).1).holds o f
    · have z : X.Z.fixes = [] := by by_contra z; exact g (.inr ⟨z, c⟩)
      rw [show X.lax.free.turnSet i s.1 = (7, 133) by unfold turnSet; rw [if_neg fun u : X.lax.free.fixed i => u.1 rfl]; exact if_neg fun u => r.bound u.1 z]
      exact holds_limbs o f le_rfl fun e _ => ⟨by simpa [abs_le] using L.turns z i _ c _, (f _).grid⟩
    · refine holds_bit o f fun e => ?_
      by_cases u : s.1 = "head/unused"; · rw [(last u).1, (last u).2, u, vals_each]; simp only [List.map, (L.tokens.2 _).1, Bit]; split <;> simp
      exact L.bits i _ (by revert g d; simp +contextual [given, u]) _
    · exact absurd (.inl (by simp [h])) g
    · exact holds_any o f
  refine List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun i hi => List.forall_mem_map.2 fun s m => ?_, List.forall_mem_map.2 fun s m => one 0 s (List.mem_append_right _ (List.mem_map_of_mem m)) ?_ ?_⟩
  · have lt : i < X.Z.layers := List.mem_range.1 hi
    replace m : s ∈ words X.Z i := m
    exact one i s (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, List.mem_map_of_mem m⟩)) (fun a => ((word_keys m).1 a).imp_left fun u => Frame.mem_norms.2 (.inl ⟨lt, u⟩)) (absurd · (word_keys m).2)
  all_goals clear * - m; revert s; simp [lastShapes, endShapes, Frame.mem_norms, -Prod.forall, or_imp, forall_and]
  all_goals rfl
theorem free (F : X.Format b) : X.lax.free.Format (X.begun N b) := by
  have S := L.sets r F; obtain ⟨-, W, D, rfl, R⟩ := F
  let U : World := fun n => if n.kind = .weight then X.begun N W.weights n.layer n.key else W n
  have sub : X.lax.free.onceData = X.onceData.take 1 := by rw [onceData, (lax_once rfl).2]; rfl
  have B : Based X.lax.free.onceData U := ⟨fun n l => by
      simp only [U, begun]; split_ifs; exacts [by simp [prime_val], D.small .., limbs_small .., D.small ..],
    sub ▸ List.forall_mem_singleton.2 (D.data _ (.head _))⟩
  obtain ⟨fill, h⟩ := (Fills.layers fun i => Fills.list (i := i) (k := fun key : String => [key ++ "/limbs0", key ++ "/limbs1"]) (L := ["numbers1", "numbers2", "last/numbers"])
    (fun key _ => fill_norm (X := X) (y := N i key)) (by decide +kernel)).world (D := X.lax.free.onceData) (sub ▸ List.forall_mem_singleton.2 (nomatch ·.1))
  obtain ⟨B, M, same, -⟩ := h U B
  have hw : (fill U).weights = X.begun N W.weights := funext₂ fun i key => same ⟨.weight, i, key⟩ (nomatch ·.1)
  generalize fill U = V at B M hw; clear h same
  have own (i key) (h : key ∉ ["far", "heat", "turn_q", "turn_k"]) : numbers V.weights i key = N i key := numbers_limbs (hw ▸ begun_own (own_keys h) i) (L.finite i key)
  have norm {i key} (m : (i, key) ∈ X.Z.norms) : (X.normOnce i key).Hold V := by
    have := Frame.mem_norms.1 m; exact M i key (by simp; tauto) (L.norms _ m) (own i key (by rcases this with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ <;> simp))
  have p := r.ok; have ln := r.few.2.2
  refine ⟨S, V, B, hw, .all (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨fun x he => ⟨?_, nofun, nofun⟩, List.forall_mem_map.2 fun i m => .all ?_⟩,
    List.forall_mem_cons.2 ⟨norm (by simp [Frame.mem_norms]), List.forall_mem_singleton.2 ((lax_once (X := X.lax.free) rfl).1 ▸ fun _ _ => ⟨nofun, nofun, nofun⟩)⟩⟩)⟩
  · show ∀ a ∈ X.vocabularyOnce.zero, _
    have un (x) : (counted 0 "head/unused" (each [X.ends.word]) 0).val V x ≡ if used ≤ x X.ends.word then 1 else 0 [ZMOD prime] := counted_if (by simp (disch := simp) only [own]; rw [vals_each]; exact (L.tokens.2 _).1)
    have s := (odd_sum X.ends.lines (X.ends.lines - used)).1; rw [← sum_range_reflect, ← sum_range_reflect (fun j => if j < _ then (1 : ℤ) else 0)] at s
    have top : X.ends.word.top + 1 = X.ends.lines := Nat.sub_add_cancel ln
    have flip (j) (m : j ∈ range X.ends.lines) : (counted 0 "head/unused" (each [X.ends.word]) 0).val V (update x X.ends.word j) ≡ if X.ends.lines - 1 - j < X.ends.lines - used then 1 else 0 [ZMOD prime] :=
      (un _).trans (by rw [update_self, if_congr (show used ≤ j ↔ X.ends.lines - 1 - j < X.ends.lines - used by have := mem_range.1 m; omega) rfl rfl])
    refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨counted_zero (by simp) ?_, List.forall_mem_singleton.2 ?_⟩⟩
    · rw [Ex.val_sub, Ex.val_mul, Ex.val_sum, Ex.val_sum, top]; refine Int.ModEq.dvd (.trans ((Int.ModEq.sum flip).mul (Int.ModEq.sum flip)) ?_); rw [← sq, ← s]
      refine .symm (Int.ModEq.sum fun j m => ?_); have lt := mem_range.1 m
      rw [Ex.val_mul, show (datum "ends/odd" [X.ends.word]).val V _ = 2 * (X.ends.lines - 1 - j : ℕ) + 1 from
        by have : V ⟨.data, 0, "ends/odd"⟩ [j] = 2 * ((X.ends.lines : ℤ) - j) - 1 := B.data _ (.head _) [j] (.cons (show j ≤ X.ends.lines - 1 by omega) .nil)
           simp [datum, this]; omega]
      exact (flip j m).mul_left _
    · simp (disch := simp) only [own]; simpa [L.tokens.1.ne'] using (L.tokens.2 0).1
    rw [Ex.val_mul]; by_cases u : used ≤ x X.ends.word
    exacts [(counted_zero le_rfl (by simp (disch := simp) only [own]; rw [vals_each]; exact (L.tokens.2 _).2 u _)).mul_left _, (Int.modEq_zero_iff_dvd.1 ((un x).trans (by rw [if_neg u]))).mul_right _]
  have hi : i < X.Z.layers := List.mem_range.1 m
  have head {e} (he : Ok e) : e X.Z.head < X.Z.heads := Nat.lt_of_le_sub_one p.2.2.1 (he _)
  have hot {key e} (he : Ok e) (a : ∀ g, numbers V.weights i key [e X.Z.head, g] = N i "sources" [e X.Z.head, g]) : (Ex.sum X.Z.source (counted i key (each [X.Z.head, X.Z.source]) 0)).val V e ≡ 1 [ZMOD prime] := by
    obtain ⟨g, lt, u⟩ := L.sources i hi _ (head he)
    refine (Int.ModEq.sum fun j _ => counted_if (p := j = g) (by simpa [u] using a j)).trans (by rw [sum_ite_eq', if_pos (by simp; omega)])
  refine List.forall_mem_cons.2 ⟨norm (by simp [Frame.mem_norms, hi]), List.forall_mem_cons.2 ⟨norm (by simp [Frame.mem_norms, hi]), List.forall_mem_cons.2
    ⟨fun e he => ⟨List.forall_mem_singleton.2 (Ex.val_sub .. ▸ (hot he fun _ => by simp (disch := simp) only [own]).symm.dvd), nofun, nofun⟩, List.forall_mem_cons.2 ⟨fun e he => ⟨?_, nofun, nofun⟩,
    List.forall_mem_singleton.2 (by rw [if_neg fun f : X.lax.free.fixed i => f.1 rfl]; exact fun _ _ => ⟨nofun, nofun, nofun⟩)⟩⟩⟩⟩
  show ∀ a ∈ (if X.Z.bound then X.hearing i ++ X.pins i else []), _
  split; swap; · nofun
  rename_i y
  refine List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩, fun a u => ?_⟩; rotate_right
  · rw [a.val_congr (W := W) e fun m v => ?_]
    · exact (((R.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem m)))).of_all (.tail _ (.tail _ (.tail _ (.head _))))) e he).zero a (by simp [y, u])
    have up (n f) : (Ex.upTo n f).names = (List.range n).flatMap fun k => (f k).names := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.names]
    have add (a b : Ex) : (a + b).names = a.names ++ b.names ∧ (a * b).names = a.names ++ b.names ∧ (a - b).names = a.names ++ b.names ∧ (1 : Ex).names = [] := ⟨rfl, rfl, rfl, rfl⟩
    have c : m.kind = .weight ∧ X.given m.key ∧ ¬(X.fixed m.layer ∧ m.key ∈ ["turn_q", "turn_k"]) := by
      have z := r.bound y; clear * - u v up add y z; revert a m; unfold pins; split <;> simp +contextual [counted, Ex.names, given, or_imp, forall_and, *]
    obtain ⟨_, j, key⟩ := m; cases c.1; exact (congrFun₂ hw j key).trans ((if_pos c.2.1).trans (if_neg c.2.2))
  all_goals rw [Ex.val_mul, Ex.val_sub, Ex.val_one]; obtain a | a := L.heard y i hi _ (head he)
  · obtain u | u := L.bits i "sources" (by simp) [e X.Z.head, e X.Z.source]
    exacts [(counted_zero (by simp) (by simp (disch := simp) only [own]; rw [vals_each]; exact (a _).trans u)).mul_right _, (counted_is (n := 1) (by simp) (by simp (disch := simp) only [own]; rw [vals_each]; simpa using u)).dvd.mul_left _]
  · exact (counted_zero (by simp) (by simp (disch := simp) only [own]; rw [vals_each]; exact a.1 _)).mul_right _
  · exact (hot he fun g => by simp (disch := simp) only [own]; rw [a]).dvd.mul_right _
  · exact (counted_zero le_rfl (by simp (disch := simp) only [own]; simpa [channel, vals, Ix.val] using a.2 ..)).mul_left _
end Lawful
/-- The pieces add up to the row's numbers. -/
theorem patched_laid (k : X.pieced) {i w} (h : X.fixed i) (lt : row i < X.Z.rows.length) : X.Z.Laid (numbers (X.patched row w) i) (row i) := fun t a p b c d j two => by
  have := (of_decide_eq_true k h.1).2
  simp only [Frame.piecedBy, Frame.rowsSplit, Frame.columnsSplit, List.all_map, List.all_flatMap, List.all_eq_true, comp_def, id, Task.spawn, Bool.and_eq_true, List.mem_range] at this
  have := this j (by simp; omega) _ lt p b _ a
  obtain ⟨u, q⟩ := of_decide_eq_true (show Frame.splits (if X.Z.bound ∧ j ≠ 0 then 2 else 4) (X.Z.valueAt X.Z.rows (.mk fun _ => X.Z.made) j (row i) t p c) by interval_cases c; exacts [Frame.splits_of le_rfl this.1, Frame.splits_of le_rfl this.2])
  have n (v) (lt : v < 2) : numbers (X.patched row w) i (turnKey j) [t, p, c, v] = Spec.limbed (limbOf (Frame.pieceOf (X.Z.valueAt X.Z.rows (.mk fun _ => X.Z.made) j (row i) t p c) v)) / 2 ^ 133 := by
    rw [numbers_eq, ← Nat.mod_eq_of_lt (u v lt).1]; congr 3; funext m; interval_cases j <;> simp [patched, h, turnKey]
  rw [n 0 two_pos, n 1 one_lt_two, ← add_div, ← Int.cast_add, q]; push_cast; ring
end KL.Bf16.Whole
