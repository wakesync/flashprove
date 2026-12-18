-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarFillBody.lean: the body can be filled, in the first program on narrow layers. -/
import KL.FarFillNarrow
import KL.Bf16Total
namespace KL.Far
open Finset Function Spec Nemotron Bf16 Dy
open Ints (Here)
variable {P : Setting} {Z : Frame} {B : Seats}

/-- What the body needs of the format: w has the numbers, with 0 for those that no format allows. -/
structure Fitted (Z : Frame) (T : Tensors) (w : ℕ → Bf16.Layer) : Prop where
  layers : ∀ i < Z.layers, (Sized Z (w i) ∧ (Z.hidden i = 0 → Switched (w i))) ∧ ∀ q ∈ shapes Z i, ∀ e, Ok e → w i q.1 (vals e q.2) = numbers T i q.1 (vals e q.2)
  last : Normal Z (w 0 "last/numbers") ∧ ∀ e, Ok e → w 0 "last/numbers" (vals e (each [number, piece])) = numbers T 0 "last/numbers" (vals e (each [number, piece]))
def bodyMore (P : Setting) (Z : Frame) (B : Seats) : Both := .all ({ exact := { sized := [(streamEx Z B.toBatch 0, 2 ^ 128)] } } ::
  (List.range Z.layers).map fun i => .all (attentionMore P Z B i (streamEx Z B.toBatch i) ++ secondMore Z B.toBatch i))
def fullShapes (Z : Frame) := (firstShapes Z ++ expertShapes Z).filter (·.1 ≠ "sources") ++ farShapes Z
theorem shapes_named {i} : (shapes Z i).map (·.1) ⊆ (fullShapes Z).map (·.1) := by unfold shapes Bf16.shapes fullShapes; split <;> simp [farShapes]
def bodyTags : Tags := let Z : Frame := ⟨0, 0, 0, 0, 0, 0, 0, false, [], [], [], [], [], [], false, false, false⟩; (weightTags (lastShapes Z) ++ normTags "last/norm") ++ ((weightTags (fullShapes Z) ++ (attentionTags ++ expertTags)) ++ pushTags)
/-- The streams of all rows, the dead ones too. -/
def streams (P : Setting) (Z : Frame) (B : Seats) (Y : Plan) (w : ℕ → Bf16.Layer) (u : ℕ → ℕ → ℕ → ℕ → ℚ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ := Nat.rec u fun i X a s t => finished Z (w i) (middleAt P Z B Y (w i) X a s t) i
theorem narrow_view (ok : P.ok Z B) (flat : B.packed = false) {Y T w u U f band offset} (F : Fitted Z T w) (own : ∀ k < B.parts, B.owner Y (f + k) = f) (hu : ∀ t < B.length, ∀ d < Z.width, view B u f t d = U t d) {i} (hi : i < Z.layers) :
    Narrow Z B.rows (numbers T i) (stream Z B.rows (numbers T) U i) band offset B.length → Narrow Z B.rows (w i) (view B (streams P Z B Y w u i) f) band offset B.length := by
  refine (heads_congr ok (F.layers i hi).2 ?_).2 band offset
  induction i with
  | zero => exact hu
  | succ i ih =>
    refine fun t ht => finished_congr ok (F.layers i (by omega)).2 fun d hd => .trans ?_ ((heads_congr ok (F.layers i (by omega)).2 (ih (by omega))).1 t ht d hd)
    have o := own (t / B.rows) (Nat.div_lt_of_lt_mul (mul_comm B.parts _ ▸ ht))
    simp only [middleAt, middle, funext (mixedAt.eq_1 P Z B Y _ _ _ _ _ _), flat, Seats.part, Seats.request, ok.2.1.number_seat, o, Nat.add_sub_cancel_left, Nat.div_add_mod']; rfl
/-- **What the body owes for completeness**, under any layout. -/
theorem body_fill (ok : P.ok Z B) {Y T} {w : ℕ → Bf16.Layer} (a : B.admits Y) (F : Fitted Z T w) {u : ℕ → ℕ → ℕ → ℕ → ℚ} (hu : ∀ a s t c, Short (u a s t c))
    (t : P.total = false → ∀ i < Z.layers, Within P Z B Y (w i) (streams P Z B Y w u i)) :
    let R := streams P Z B Y w u; (∀ i a s t d, Short (R i a s t d)) ∧ Fill (Tagged bodyTags) fun L =>
    ∀ W, Based (bodyData P B ++ seatData P B Y) W → Beside (longData P Z B) W L → W.weights = T → (∀ a s t e, Here B.toBatch a s t e → (streamEx Z B.toBatch 0).val L e = u a s t (e Z.d)) →
      ((bodyRules P Z B).Hold L ∧ (bodyMore P Z B).Hold L) ∧ ∀ i ≤ Z.layers, ∀ a s t e, Here B.toBatch a s t e → (streamEx Z B.toBatch i).val L e = R i a s t (e Z.d) := by
  intro R
  have short (i a s t d) : Short (R i a s t d) := by cases i; exacts [hu .., finished_short ..]
  have any (i) (c : i < Z.layers) := attention_fill (i := i) ok a (F.layers i c).1.1 (short i) (t · i c)
  have n : bodyTags.Nodup := Spec.tags_apart 1000003 (by decide +kernel)
  unfold bodyTags at n
  have m := n.of_append_right.of_append_left; have apart {x} (p : x ∈ pushTags) (q : x ∈ weightTags (fullShapes Z) ++ (attentionTags ++ expertTags)) := List.disjoint_of_nodup_append n.of_append_right q p
  refine ⟨short, ((((weights_fill (i := 0) T (lastShapes Z)).and (norm_fill (B := B.toBatch) ⟨ok.1.1, ok.1.2.1⟩ "last/norm" "last/numbers" F.last.1 (short Z.layers))).fill n.of_append_left).and
    (Fill.all (N := fun i => Own i (weightTags (fullShapes Z) ++ (attentionTags ++ expertTags))) (Q := fun i L => i < Z.layers → _) (fun i => if c : i < Z.layers then
      ((((weights_named (i := i) T _ (shapes_named (Z := Z) (i := i))).and (second_fill ok.1 (F.layers i c).1.1.toPlain (F.layers i c).1.2 (X := middleAt P Z B Y (w i) (R i)) fun _ _ _ _ => nearest_short _)) (m.sublist ((List.sublist_append_right ..).append_left _))).and
        (any i c) fun x p q => q.elim (fun q => (List.mem_append.1 p.2).elim (fun p => List.disjoint_of_nodup_append m p (List.mem_append_left _ q.2)) fun p => List.disjoint_of_nodup_append m.of_append_right q.2 p)
          fun q => apart q.2 (((List.sublist_append_right ..).append_left _).subset p.2)).mono (fun x p => p.elim (fun p => .inl ⟨p.1, ((List.sublist_append_right ..).append_left _).subset p.2⟩)
          (Or.imp_left fun p => ⟨p.1, List.mem_append_right _ (List.mem_append_left _ p.2)⟩)) fun _ p _ => p
      else (Fills.none fun _ x => absurd x c).fill) fun i j x p q => by rcases p with p | p <;> rcases q with q | q; exacts [by omega, (apart q.2 p.2).elim, (apart p.2 q.2).elim, by omega])
    fun x p ⟨_, q⟩ => List.disjoint_of_nodup_append n p (q.elim (List.mem_append_left _ ·.2) (List.mem_append_right _ ·.2))).mono
    (fun x p => p.elim (List.mem_append_left _) fun ⟨_, q⟩ => List.mem_append_right _ (q.elim (List.mem_append_left _ ·.2) (List.mem_append_right _ ·.2))) ?_⟩
  rintro L ⟨⟨lw, ln⟩, p⟩ W based b rfl h0
  have same : L.weights = W.weights := funext₂ fun _ _ => b.same _ (by simp)
  have C (i) (hi : i < Z.layers) : Ground P Z B Y W L i (w i) := ⟨ok, a, (known based).beside b.same, b, fun q m e he => (spelled_out b ((p i hi).1.1 same) q m e he).trans ((F.layers i hi).2 q m e he).symm⟩
  have step (i) (hi : i < Z.layers) (h : ∀ a s t e, Here B.toBatch a s t e → (streamEx Z B.toBatch i).val L e = R i a s t (e Z.d)) := by
    have x := (p i hi).2 W _ (by cases i <;> rfl) (C i hi) h
    have y := List.forall_mem_append.1 ((p i hi).1.2 W (C i hi).basis x.2)
    exact And.intro (And.intro (List.forall_mem_append.1 x.1) y) fun a s t => second_forced (C i hi).basis y.1 (x.2 a s t)
  have all (i) (hi : i ≤ Z.layers) : ∀ a s t e, Here B.toBatch a s t e → (streamEx Z B.toBatch i).val L e = R i a s t (e Z.d) := by
    induction i with
    | zero => exact h0
    | succ i ih => exact (step i hi (ih (by omega))).2
  have q (i) (m : i ∈ List.range Z.layers) := And.intro ((p i (List.mem_range.1 m)).1.1 same) (step i (List.mem_range.1 m) (all i (List.mem_range.1 m).le)).1
  refine ⟨?_, all⟩
  exact ⟨.all (List.forall_mem_cons.2 ⟨lw same, List.forall_mem_cons.2 ⟨ln W _ ⟨b.same, fun q m => b.data q (List.mem_append_left _ (List.mem_append_left _ m))⟩ (fun e he => (spelled_out b (lw same) _ (.head _) e he).trans (F.last.2 e he).symm) (all _ le_rfl),
      List.forall_mem_map.2 fun i m => .all (List.forall_mem_cons.2 ⟨(q i m).1, List.forall_mem_append.2 ⟨(q i m).2.1.1, (q i m).2.2.1⟩⟩)⟩⟩),
    .all (List.forall_mem_cons.2 ⟨fun e he => ⟨⟨nofun, nofun, nofun⟩, nofun, List.forall_mem_singleton.2 (by rw [h0 _ _ _ e (here he)]; exact_mod_cast (hu ..).2), nofun⟩,
      List.forall_mem_map.2 fun i m => .all (List.forall_mem_append.2 ⟨(q i m).2.1.2, (q i m).2.2.2⟩)⟩)⟩
end KL.Far
