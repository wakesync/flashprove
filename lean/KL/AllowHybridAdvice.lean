-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowHybridAdvice.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.HybridOnce
/-! Weights within their bounds have advice that solves the one-time equations, at any sizes. -/
namespace KL.Super.Hybrid
open Finset Function Spec Super.Axis
open Nemotron (cell val_sums sumOver_ok Layer)
open Nemotron.Axis (limb tap home latent)
variable {W : World} {i : ℕ} {q : Weight} {e : Env}
def Solved (R : Rules) (W : World) : Prop := ∀ e, Ok e → ∀ a ∈ R.zero, prime ∣ a.val W e
theorem solved_all {l : List Rules} : Solved (.all l) W ↔ ∀ R ∈ l, Solved R W :=
  ⟨fun h R m e he a k => h e he a (List.mem_flatMap.2 ⟨R, m, k⟩), fun h e he a k => let ⟨R, m, k⟩ := List.mem_flatMap.1 k; h R m e he a k⟩
abbrev Advice := List (String × (List ℕ → ℤ))
def Spells (W : World) (i : ℕ) (x : String × (List ℕ → ℤ)) : Prop := ∀ k l, W ⟨.cell, i, x.1⟩ (k :: l) = x.2 l / 128 ^ k % 128
theorem digit_sum : ∀ (n : ℕ) (x : ℤ), 0 ≤ x → x < 128 ^ n → ∑ k ∈ range n, 128 ^ k * (x / 128 ^ k % 128) = x
  | 0, x, a, b => by simp at b ⊢; omega
  | n + 1, x, a, b => by
    have := digit_sum n (x / 128) (by omega) (by rw [pow_succ] at b; omega)
    rw [sum_range_succ', sum_congr rfl fun k _ => show (128 : ℤ) ^ (k + 1) * (x / 128 ^ (k + 1) % 128) = 128 * (128 ^ k * (x / 128 / 128 ^ k % 128)) by
      rw [Int.ediv_ediv_of_nonneg (by norm_num), pow_succ']; ring, ← mul_sum, this]
    simp; omega
theorem spelled_val {key f} (h : Spells W i (key, f)) (vs : List Var) (n) (b : 0 ≤ f (vs.map e) ∧ f (vs.map e) < 128 ^ n) :
    (Ex.upTo n fun k => .num (128 ^ k) * .leaf ⟨.cell, i, key⟩ (.num k :: Nemotron.each vs)).val W e = f (vs.map e) := by
  rw [Ex.val_upTo, ← digit_sum n _ b.1 b.2]; refine sum_congr rfl fun k _ => ?_
  simp only [Ex.val_mul, Ex.val_num, Ex.val_leaf, vals_cons, Ix.val_num, Nemotron.vals_each]; rw [h]
theorem room_solved {key f vs n} {a : Ex} (h : Spells W i (key, f)) (v : ∀ e, Ok e → a.val W e = f (vs.map e) ∧ 0 ≤ f (vs.map e) ∧ f (vs.map e) < 128 ^ n) :
    Solved (room ⟨.cell, i, key⟩ vs n a) W := fun e he => List.forall_mem_singleton.2 (by
  rw [Ex.val_sub, spelled_val h vs n (v e he).2, (v e he).1, sub_self]; exact dvd_zero _)
theorem along_nonneg {f : List ℕ → ℤ} (h : ∀ l, 0 ≤ f l) : ∀ vs l, 0 ≤ along vs f l
  | [], l => h l
  | v :: vs, l => show 0 ≤ ∑ j ∈ range (v.top + 1), along vs f (l ++ [j]) from sum_nonneg fun _ _ => along_nonneg h vs _
def Weight.slack (q : Weight) (v : Layer) (inputs : List Var) (cap : ℤ) (scale : List ℕ → ℤ) : String × (List ℕ → ℤ) :=
  ("super/" ++ q.key ++ "/limbs0", fun l => cap - volume (tops inputs) * along q.line (v q.key · ^ 2) l * scale l ^ 2)
theorem short_solved {inputs limbs c s} {cap scale : Ex} (ok : q.ok) (h : Spells W i (q.slack (W.weights i) inputs c s)) (vc : ∀ e, cap.val W e = c) (vs : ∀ e, scale.val W e = s (q.lines.map e))
    (small : c < 128 ^ limbs) (b : ∀ l, List.Forall₂ (· ≤ ·) l (tops q.lines) → volume (tops inputs) * along q.line (W.weights i q.key · ^ 2) l * s l ^ 2 ≤ c) :
    Solved (q.short i inputs cap scale limbs) W := room_solved h fun e he => by
  refine ⟨?_, sub_nonneg.2 (b _ (Nemotron.map_le he _)), (sub_le_self _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (along_nonneg (fun _ => sq_nonneg _) _ _)) (sq_nonneg _))).trans_lt small⟩
  simp only [Ex.val_sub, Ex.val_mul, ones_val, vc, vs]
  rw [val_sums, sumOver_ok (fun e _ => by rw [Ex.val_mul, val_matrix]) _ he, along, ← sumOver_line _ _ e _ (q.apart ok).2.1]; simp only [sq, ← mul_assoc]
def Weight.table (q : Weight) (v : Layer) : Advice :=
  (if q.range.limbs = 0 then [] else [(q.key ++ "/limbs0", fun l => v q.key l - q.least), (q.key ++ "/limbs1", fun l => q.most - v q.key l)]) ++ match q.bound with
  | .none => [] | .length most n inputs => [q.slack v inputs (most ^ 2 * n) 1]
  | .total most => [(q.key ++ "/limbs" ++ toString 0, fun l => |v q.key l|), (q.key ++ "/limbs" ++ toString 1, along q.line (|v q.key ·|)), (q.key ++ "/limbs" ++ toString 2, fun l => most - along q.line (|v q.key ·|) l)]
def Weight.roomy (q : Weight) : Bool := q.ok && match q.bound with | .total most => decide (most < 2 ^ 21 ∧ -2 ^ 21 < q.least ∧ q.most < 2 ^ 21) | _ => true
theorem Weight.solved (ok : q.roomy) (h : ∀ x ∈ q.table (W.weights i), Spells W i x) (b : q.Holds (W.weights i)) : Solved (q.once i) W := by
  obtain ⟨ok, more⟩ := Bool.and_eq_true_iff.1 ok
  have o := of_decide_eq_true ok; have a := q.apart ok
  obtain ⟨h, h'⟩ := List.forall_mem_append.1 h
  have lf (vs e) : (Ex.leaf ⟨.weight, i, q.key⟩ (Nemotron.each vs)).val W e = W.weights i q.key (vs.map e) := val_matrix ..
  refine solved_all.2 (List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩)
  · unfold Range.rules; dsimp only; split_ifs at h ⊢ with c; · exact fun _ _ => nofun
    have four : q.range.limbs = 4 := by revert c; simp only [Weight.range]; split <;> simp
    have l := abs_le.1 o.2.1; have m := abs_le.1 o.2.2.1
    rw [four]
    refine solved_all.2 (List.forall_mem_cons.2 ⟨room_solved (h _ (.head _)) fun e he => ?_, List.forall_mem_singleton.2 (room_solved (h _ (.tail _ (.head _))) fun e he => ?_)⟩) <;>
      (have := b.1 _ (Nemotron.map_le he _); simp only [Weight.range, Ex.val_sub, Ex.val_num, lf, true_and]; omega)
  have B := b.2
  rcases c : q.bound with _ | ⟨most, n, inputs⟩ | most <;> simp only [c] at h' B more ⊢
  · exact fun _ _ => nofun
  · refine short_solved ok (h' _ (.head _)) (fun _ => rfl) (fun _ => rfl) ?_ fun l hl => by simpa using B l hl
    generalize most ^ 2 * n = x
    have : x.toNat < 128 ^ ((x.toNat.log2 + 8) / 7) := Nat.lt_log2_self.trans_le (by rw [show 128 = 2 ^ 7 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact (Int.self_le_toNat x).trans_lt (by exact_mod_cast this)
  replace more := of_decide_eq_true more
  set r : Nemotron.Weight := ⟨q.key, q.lines, q.line, q.least, q.most, 0, .total most 3 3 none⟩
  have s (e) (he : Ok e) : (r.sizes i 3).val W e = |W.weights i q.key ((q.lines ++ q.line).map e)| :=
    spelled_val (h' _ (.head _)) (q.lines ++ q.line) 3 ⟨abs_nonneg _, abs_lt.2 (by have := b.1 _ (Nemotron.map_le he _); omega)⟩
  have v (e) (he : Ok e) : (Ex.sums q.line (r.sizes i 3) * r.scaleEx i none).val W e = along q.line (|W.weights i q.key ·|) (q.lines.map e) := by
    rw [Ex.val_mul, val_sums, sumOver_ok s _ he]; exact (mul_one _).trans (sumOver_line (|W.weights i q.key ·|) _ e _ a.2.1)
  have p (l) := along_nonneg (f := (|W.weights i q.key ·|)) (fun _ => abs_nonneg _) q.line l
  refine solved_all.2 (List.forall_mem_cons.2 ⟨fun e he => List.forall_mem_singleton.2 ?_, List.forall_mem_cons.2 ⟨room_solved (h' _ (.tail _ (.head _))) fun e he => ⟨v e he, p _, ?_⟩,
    List.forall_mem_singleton.2 (room_solved (h' _ (.tail _ (.tail _ (.head _)))) fun e he => ⟨by rw [Ex.val_sub]; exact congrArg _ (v e he), ?_⟩)⟩⟩)
  · rw [Ex.val_sub, Ex.val_mul, Ex.val_mul, s e he, show (r.leaf i).val W e = _ from lf (q.lines ++ q.line) e, abs_mul_abs_self, sub_self]; exact dvd_zero _
  all_goals have := B _ (Nemotron.map_le he q.lines); have := p (q.lines.map e); simp only [r]; omega
theorem list_solved {L : List Weight} (h : ∀ x ∈ L.flatMap (·.table (W.weights i)), Spells W i x) (K : Kept L (W.weights i)) (ok : L.all (·.roomy) = true := by same_terms) :
    Solved (.all (L.map (·.once i))) W :=
  solved_all.2 (List.forall_mem_map.2 fun q m => q.solved (List.all_eq_true.1 ok q m) (fun x k => h x (List.mem_flatMap_of_mem m k)) (K q m))
def Alike (v : Layer) (key : String) : Prop := ∀ j < 8, v (key ++ "_keep") [j] = v (key ++ "_keep") [0]
theorem kept_val (key e) : (matrix i (key ++ "_keep") [eighth] - Nemotron.weights i (key ++ "_keep") [.num 0]).val W e = W.weights i (key ++ "_keep") [e eighth] - W.weights i (key ++ "_keep") [0] := by
  rw [Ex.val_sub, val_matrix]; rfl
theorem kept_solved {key} (h : Alike (W.weights i) key) : Solved (kept i key) W := fun e he => List.forall_mem_singleton.2 (by
  rw [kept_val, h _ (Nat.lt_succ_of_le (he eighth)), sub_self]; exact dvd_zero _)
def floorTable (v : Layer) : Advice := [("floor/limbs0", fun l => let x := v "floor" l; x % 2 + 128 * (x / 2 % 2) + 128 ^ 2 * (x / 4 % 2) + 128 ^ 3 * (x / 8 % 2)),
  ("floor/limbs1", fun l => 32735 * 2 ^ (v "floor" l).toNat + v "skip" l), ("floor/limbs2", fun l => 32735 * 2 ^ (v "floor" l).toNat - v "skip" l)]
variable [Shape]
theorem floor_solved (h : ∀ x ∈ floorTable (W.weights i), Spells W i x) (K : Kept MambaRules.weights (W.weights i)) (E : MambaRules.Extra (W.weights i)) : Solved (MambaRules.once i) W := by
  have p {e} (he : Ok e) : ∃ n : ℕ, n ≤ 9 ∧ W.weights i "floor" [e group, e head] = n ∧ |W.weights i "skip" [e group, e head]| ≤ 32735 * 2 ^ n := by
    have x := E _ (he group) _ (he head)
    have y : W.weights i "floor" [e group, e head] ≤ 9 := ((K (upTo' "floor" MambaRules.heads 9) (by listed)).1 _ (Nemotron.map_le he MambaRules.heads)).2
    exact ⟨(W.weights i "floor" [e group, e head]).toNat, by omega, by omega, x.2⟩
  have f (e j) : (MambaRules.floorBit i j).val W e = _ := Eq.trans (by simp [MambaRules.floorBit, MambaRules.heads, cell]) (h _ (.head _) j [e group, e head])
  have m (key e) : (matrix i key MambaRules.heads).val W e = W.weights i key [e group, e head] := val_matrix ..
  have hs (e : Env) : MambaRules.heads.map e = [e group, e head] := rfl
  refine solved_all.2 (List.forall_mem_cons.2 ⟨fun e he => List.forall_mem_singleton.2 ?_, List.forall_mem_cons.2 ⟨room_solved (h _ (.tail _ (.head _))) fun e he => ?_,
    List.forall_mem_singleton.2 (room_solved (h _ (.tail _ (.tail _ (.head _)))) fun e he => ?_)⟩⟩) <;> obtain ⟨n, a, b, c⟩ := p he <;> rw [abs_le] at c <;>
    simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_upTo, m, f, hs, b, sum_range_succ] <;> generalize W.weights i "skip" [e group, e head] = s at c ⊢ <;> clear b <;>
    interval_cases n <;> simp <;> omega
end KL.Super.Hybrid
