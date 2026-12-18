-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Total.lean: the exact function's body is total. -/
import KL.Unseen
import KL.Bf16FillAttend
import KL.Bf16FillExperts
set_option exponentiation.threshold 900
namespace KL.Bf16
open Finset Function Spec Nemotron Dy
open Ints (Here)
variable {B : Batch} {Z : Frame} {i : ℕ} {w : Layer}

/-- The numbers, with 0 for those that no format allows. -/
def trimmed (T : Tensors) (i : ℕ) : Layer := fun key l => let x := numbers T i key l; if |x| ≤ if key ∈ ["turn_q", "turn_k"] then 7 else 2 ^ 128 then x else 0
/-- What the body needs of the format. -/
structure Fitted (Z : Frame) (T : Tensors) : Prop where
  layers : ∀ i < Z.layers, (Sized Z (trimmed T i) ∧ (Z.hidden i = 0 → Switched (trimmed T i))) ∧ ∀ q ∈ shapes Z i, ∀ e, Ok e → trimmed T i q.1 (vals e q.2) = numbers T i q.1 (vals e q.2)
  last : Normal Z (trimmed T 0 "last/numbers") ∧ ∀ e, Ok e → trimmed T 0 "last/numbers" (vals e (each [number, piece])) = numbers T 0 "last/numbers" (vals e (each [number, piece]))
def weightTags (l : List (String × List Ix)) : Tags := l.map fun q => (.long, q.1)
theorem weights_fill (T : Tensors) (l) : FillAt i (weightTags l) fun L => L.weights = T → (spelledOut i l).Hold L :=
  (FillAt.longs _ (fun q x => ∑ h ∈ range 4, 2 ^ (64 * h) * T i q.1 (x ++ [h])) l).imp fun _ a q _ _ => ⟨⟨nofun, nofun, nofun⟩, nofun, nofun, List.forall_mem_map.2 fun x m => by subst q; exact congrFun (a x m) _⟩
/-- Names alone count. -/
theorem weights_named (T : Tensors) (l) {l' : List (String × List Ix)} (h : l'.map (·.1) ⊆ l.map (·.1)) : FillAt i (weightTags l) fun L => L.weights = T → (spelledOut i l').Hold L :=
  (FillAt.longs _ (fun q x => ∑ h ∈ range 4, 2 ^ (64 * h) * T i q.1 (x ++ [h])) l).imp fun _ a q _ _ => ⟨⟨nofun, nofun, nofun⟩, nofun, nofun, List.forall_mem_map.2 fun x m => by
    subst q; obtain ⟨y, n, e⟩ := List.mem_map.1 (h (List.mem_map_of_mem m)); have := a y n; rw [e] at this; exact congrFun this _⟩
theorem shapes_named : (shapes Z i).map (·.1) ⊆ (firstShapes Z ++ expertShapes Z).map (·.1) := by unfold shapes; split <;> simp
def bodyTags : Tags := let Z : Frame := ⟨0, 0, 0, 0, 0, 0, 0, false, [], [], [], [], [], [], false, false, false⟩; (weightTags (lastShapes Z) ++ normTags "last/norm") ++ (weightTags (firstShapes Z ++ expertShapes Z) ++ (attentionTags ++ expertTags))
/-- **What the body owes for completeness**, under any layout. -/
theorem body_total [Reach] (hZ : Z.ok B) (hB : B.tiled) {S T} (hS : B.admits S) (F : Fitted Z T) {u : ℕ → ℕ → ℕ → ℕ → ℚ} (hu : ∀ a s t c, Short (u a s t c)) : Fill (Tagged bodyTags) fun L =>
    ∀ W, Based (bodyData B ++ B.layout S) W → Beside (longData Z B) W L → W.weights = T → (∀ a s t e, Here B a s t e → (streamEx Z B 0).val L e = u a s t (e Z.d)) → (bodyRules Z B).Hold L ∧ (bodyMore Z B).Hold L := by
  let R (i a s o) := stream Z (trimmed T) (fun r => u a s (o + r)) i
  have short (i a s o t d) : Short (R i a s o t d) := by cases i; exacts [hu .., finished_short ..]
  have n : bodyTags.Nodup := Spec.tags_apart 1000003 (by decide +kernel)
  unfold bodyTags at n
  refine (((weights_fill (i := 0) T (lastShapes Z)).and (norm_fill (B := B) ⟨hZ.1, hZ.2.1⟩ "last/norm" "last/numbers" F.last.1 fun a s t => short Z.layers a s (B.start S a s t) (t - B.start S a s t))).fill n.of_append_left |>.append
    (FillAt.layers (Q := fun i L => i < Z.layers → _) (fun i => if c : i < Z.layers then ((weights_named T _ (shapes_named (Z := Z) (i := i))).and ((attention_fill S hZ (F.layers i c).1.1 fun a s t => short i a s (B.start S a s t) (t - B.start S a s t)).and
      (second_fill hZ (F.layers i c).1.1.toPlain (F.layers i c).1.2 (X := fun a s t => middle Z (trimmed T i) (R i a s (B.start S a s t)) (t - B.start S a s t)) fun _ _ _ _ => nearest_short _))).imp fun _ p _ => p
      else fun _ => (Fills.none fun _ x => absurd x c).fill) n.of_append_right) fun _ a b => List.disjoint_of_nodup_append n a b).mono (fun _ => id) ?_
  rintro L ⟨⟨lw, ln⟩, p⟩ W based b rfl h0
  have same : L.weights = W.weights := funext₂ fun _ _ => b.same _ (by simp)
  have C (i) (hi : i < Z.layers) : Set Z B S W L i (trimmed W.weights i) := ⟨⟨hB, based.mono (List.subset_append_left ..), ⟨based.mono (List.subset_append_right ..), hS⟩, b.same⟩, hZ, b,
    fun q m e he => (spelled_out b ((p i hi).1 same) q m e he).trans ((F.layers i hi).2 q m e he).symm⟩
  have step (i) (hi : i < Z.layers) (h : ∀ a s t e, Here B a s t e → (streamEx Z B i).val L e = R i a s (B.start S a s t) (t - B.start S a s t) (e Z.d)) := by
    have x := List.forall_mem_append.1 ((p i hi).2.1 W _ (by cases i <;> rfl) (C i hi) h)
    have m (a s t e) (H : Here B a s t e) := middle_forced (C i hi) x.1 (X := R i a s (B.start S a s t)) (τ := t - B.start S a s t) (by rw [Nat.add_sub_cancel' start_le]) (fun r m e H => by
      have := start_le (B := B) (L := S) (a := a) (s := s) (t := t); rw [h _ _ _ e H, start_between (t := t) (by omega) (by omega), Nat.add_sub_cancel_left]) e (by rwa [Nat.add_sub_cancel' start_le])
    have y := List.forall_mem_append.1 ((p i hi).2.2 W (C i hi).toBasis m)
    exact And.intro (And.intro x y) fun a s t => second_forced (C i hi).toBasis y.1 (m a s t)
  have all (i) (hi : i ≤ Z.layers) : ∀ a s t e, Here B a s t e → (streamEx Z B i).val L e = R i a s (B.start S a s t) (t - B.start S a s t) (e Z.d) := by
    induction i with
    | zero => exact fun a s t e H => (h0 a s t e H).trans (congrArg (u a s · _) (Nat.add_sub_cancel' start_le).symm)
    | succ i ih => exact (step i hi (ih (by omega))).2
  have q (i) (m : i ∈ List.range Z.layers) := And.intro ((p i (List.mem_range.1 m)).1 same) (step i (List.mem_range.1 m) (all i (List.mem_range.1 m).le)).1
  refine ⟨.all (List.forall_mem_cons.2 ⟨lw same, List.forall_mem_cons.2 ⟨ln W _ b (fun e he => (spelled_out b (lw same) _ (.head _) e he).trans (F.last.2 e he).symm) (all _ le_rfl), List.forall_mem_map.2 fun i m => .all ?_⟩⟩),
    .all (List.forall_mem_cons.2 ⟨fun e he => ⟨⟨nofun, nofun, nofun⟩, nofun, List.forall_mem_singleton.2 (by rw [h0 _ _ _ e (here he)]; exact_mod_cast (hu ..).2), nofun⟩,
      List.forall_mem_map.2 fun i m => .all (List.forall_mem_append.2 ⟨(q i m).2.1.2, (q i m).2.2.2⟩)⟩)⟩
  exact List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨(q i m).1, (q i m).2.1.1⟩, (q i m).2.2.1⟩
end KL.Bf16
