-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Pieces of rows, and what outputs say, in the words of KL.Far.Whole. -/
import Chain.MarksSeating
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
twinD Readable.Chain.inPiece Readable.Chain.judge Readable.Chain.totals
namespace Turns
open KL hiding parts
open Readable.Model hiding turns
open KL.Spec Readable.Chain Function
open Finset hiding card
attribute [-simp] spot_zero far_sizes far_spot
variable [M : Far]
local notation "S" => KL.Far.Whole.S far
class Pieced : Prop extends Lengthy where (lanes : 32 ∣ M.piece)
abbrev slotDict : Dict := [((S).slot, [slot]), ((S).card, [card])]
abbrev seatRows : Dict := [((S).slot, [slot]), ((S).card, [card]), ((S).row, position)]
abbrev inTurn : Axes := [few, pieceSpan, pos]
abbrev lineRows : Dict := [((S).card, [card]), (far.line, inTurn)]
abbrev pieceDict : Dict := ((S).word, embeddingLines) :: lineRows
instance : Name few "head_slot" := ⟨rfl, rfl, rfl⟩
instance : Name pieceSpan "piece_span" := ⟨rfl, rfl, rfl⟩
theorem map_heldAt {R T} [CommRing R] [CommRing T] (φ : R →+* T) {o c s f} : φ (heldAt o c s f) = heldAt (φ <| o ·) c s (φ <| f ·) := by
  simp only [heldAt, map_sum, apply_ite φ, map_mul, map_zero]
theorem map_lack {R T} [CommRing R] [CommRing T] (φ : R →+* T) {h o f i A d η} :
    φ (lack h o f i A d η) = lack (φ <| h ·) (φ <| o ·) (φ <| f ·) i A d η := by
  simp only [lack, apply_ite φ, map_sub, map_sumOn, map_heldAt, map_mul, map_sum]
variable [L : Pieced] {W : Spec.World} {e : Env} {j : ℕ} {z : Spec.Ex}
theorem seats_are : far.B.slots = M.slots ∧ far.B.rows = positions ∧ far.B.parts = parts ∧ positions = 32 * M.spans ∧ far.turns = turns := by
  have p : positions = 32 * M.spans := (mul_comm ..).trans rfl
  simp only [KL.Far.Whole.turns, L.seats, turns, p]; exact ⟨trivial, rfl, trivial, trivial, rfl⟩
theorem sizes_far : Sizes := have o := L.ok; have s := seats_are
  ⟨L.cards, L.slots, L.spans, by simpa only [L.seats, KL.Far.Seats.count, mul_comm] using o.2.2.1.2.2.2.2.2.2.1,
    s.2.1 ▸ o.2.2.2.2.2, L.lanes, o.2.2.2.2.1⟩
instance : Stands (S).card [card] 0 := inferInstanceAs (Stands batch.card _ _)
instance : Stands (S).slot [slot] 1 := ⟨rfl, by
  have := L.slots; show M.slots * 1 = far.B.slots - 1 + 1; rw [seats_are.1]; omega⟩
instance : Stands (S).row position 40 := ⟨rfl, by
  have := L.ok.2.2.1.rows_pos; have := seats_are.2.1; show positions = far.B.rows - 1 + 1; omega⟩
instance : Stands far.line inTurn 43 := ⟨rfl, by
  have := sizes_far.piece; show 1 * (M.piece / 32 * (32 * 1)) = M.piece - 1 + 1; omega⟩
instance : Stands (S).word embeddingLines 44 := ⟨rfl, by
  show Readable.volume (cutLines (2 ^ 18) M.cards 4) = M.cards * whole.blocks * whole.entries * 32 - 1 + 1
  simp only [whole, L.cards]; decide +kernel⟩
/-- The slot and row of a turn's line. -/
def moved (j : ℕ) (e : Env) : Env := update (update e (S).slot (j / steps)) (S).row (j % steps * M.piece + e far.line)
theorem place_eq {i} (h : i < M.piece) : j * M.piece + i = positions * (j / steps) + (j % steps * M.piece + i) ∧
    j % steps * M.piece + i < positions := by
  obtain ⟨⟨k, p⟩, -, q⟩ := sizes_far.piece; have := seats_are.2.2.2.1; have := L.spans
  have s : steps = k := by rw [steps, p, Nat.mul_div_cancel_left _ q]
  have : j % k < k := Nat.mod_lt _ (Nat.pos_of_mul_pos_left (a := M.piece) (by omega))
  rw [s, p]; exact ⟨by conv_lhs => rw [← Nat.div_add_mod j k]
                       ring, by nlinarith⟩
theorem _root_.Readable.Direct.Dy.Chunks.picked (h : Chunks W) (lt : j < turns) (o : Ok e) : Ok (moved j e) ∧ ∀ z, (far.picked j z).val W e = z.val W (moved j e) := by
  obtain ⟨_, A, -⟩ := h.laid; obtain ⟨a, b, c, d⟩ := A.inPiece o (seats_are.2.2.2.2 ▸ lt); obtain ⟨u, v⟩ := place_eq (j := j) c
  rw [← seats_are.2.1] at u v
  rw [show far.piece = M.piece from rfl, u, Nat.mul_add_div (by omega), Nat.div_eq_of_lt v, add_zero] at a d
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt v] at d
  exact ⟨(o.update (Nat.le_sub_one_of_lt a)).update (Nat.le_sub_one_of_lt v), d W⟩
theorem _root_.Readable.Direct.Dy.Chunks.held (h : Chunks W) (o : Ok e) {k f} (s : ∀ r p, Ok (update (update e far.client r) far.part p) →
    z.val W (update (update e far.client r) far.part p) = f p) : (far.held k z).val W e = heldAt (W ⟨.own, 0, k⟩) (e (S).card) (e (S).slot) f := by
  obtain ⟨V, A, same⟩ := h.laid; obtain ⟨c, t, -⟩ : e (S).card < M.cards ∧ e (S).slot < far.B.slots ∧ _ := A.spot o 0
  have some : 0 < clients := Nat.zero_lt_of_lt (A.chunk o).1; have few := A.seats.2.2.2.2.1; obtain ⟨a, -, b, -⟩ := seats_are
  refine sum_congr (congrArg _ (Nat.sub_add_cancel some)) fun r u => sum_congr (congrArg _ ((Nat.sub_add_cancel few).trans b)) fun p v => ?_
  rw [mem_range] at u v
  have := A.data.data _ (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _))))))
    [far.B.slots * e (S).card + e (S).slot, far.B.parts * r + p]
    (.cons (Nat.le_sub_one_of_lt (show _ < M.cards * _ by nlinarith)) (.cons (Nat.le_sub_one_of_lt (show _ < clients * _ by nlinarith)) .nil))
  rw [← s r p ((o.update (Nat.le_sub_one_of_lt u)).update (Nat.le_sub_one_of_lt (b ▸ v))), seated_at c (a ▸ t)]
  have n := Nat.div_mul_le_self (slotted.number (e (S).card) (e (S).slot)) parts
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.mul_add_div (Nat.zero_lt_of_lt t), Nat.mul_add_mod, Nat.div_eq_of_lt t, Nat.mod_eq_of_lt t,
    add_zero, ← same] at this
  simp [Ends.Model.size_eq t, Ends.Model.size_eq few, KL.Far.Whole.sizes (k := 0), this]
  rw [KL.Far.Whole.holder, KL.Far.Seats.part, request_eq, show far.packed = false from L.flat, if_neg Bool.false_ne_true, b, Nat.mul_div_cancel _ (b ▸ few), L.seats,
    mul_comm parts (_ / _), Nat.add_sub_cancel' n]; exact if_congr eq_comm rfl rfl
variable [Setting] {x : Both} {a : Tensor.V} {y : Atom.V}
def InPiece (j : ℕ) (y : Atom.V) : Prop := let l := List.range' (j * pieceSpan.size) pieceSpan.size
  Shows y ([few, pieceSpan] ++ [slot, span]) (fun η => if index [slot, span] η = l.getD (index [few, pieceSpan] η) 0 then 1 else 0) ∧
    l.length = Readable.volume [few, pieceSpan] ∧ ∀ i ∈ l, i < Readable.volume [slot, span]
omit [Setting] in
theorem inPiece_iff {η} (r : InRange η) : index [slot, span] η = (List.range' (j * pieceSpan.size) pieceSpan.size).getD (index [few, pieceSpan] η) 0 ↔
    j * M.piece + index inTurn η = positions * η slot + index position η := by
  obtain ⟨-, ⟨k, p⟩, q⟩ := sizes_far.piece
  have s : pieceSpan.size = k := by simp [pieceSpan, axis, p]
  have := r pieceSpan (by omega); have f : η few = 0 := Nat.lt_one_iff.1 (r few one_pos)
  rw [position_eq, seats_are.2.2.2.1, p]
  simp [index, s, f, s ▸ this, show pos.size = 32 from rfl, show span.size = M.spans from rfl, mul_assoc, mul_left_comm j]; omega
theorem InPiece.picked (p : InPiece j y) (P : Chunks x.W) (lt : j < turns) (z : Spec.Dy)
    (h : Equals x (((S).word, embeddingLines) :: seatRows) a (z.val x.W)) :
    Equals x pieceDict (Tensor.summed.V (y * a) [slot, span]) ((far.pickedDy j z).val x.W) := by
  refine .of (((p.1.2 _).mul h.has).summed (Names.nodup _) Names.bare) fun η e m => ?_
  obtain ⟨o, v⟩ := P.picked lt m.ok; have V := Dict.valid (((S).word, embeddingLines) :: seatRows)
  have off := Names.disjoint (embeddingLines ++ card :: inTurn) [slot, span]
  have some := index_lt m.range (A := [few, pieceSpan]) (by have := sizes_far.piece; show 0 < 1 * (M.piece / 32 * 1); omega)
  rw [rat_sumOn, sumOn_index (g := fun i => if i = _ then z.val x.W (moved j e) else 0) (Names.nodup _) m.range fun ξ r u => ?_, sum_ite_eq',
    if_pos (mem_range.2 (p.2.2 _ (List.getElem_mem (p.2.1 ▸ some)))), Dy.val, ← v]; · rfl
  have same {A : Axes} (s : A ⊆ embeddingLines ++ card :: inTurn) : index A ξ = index A η := index_congr fun a k => u a (off a (s k))
  rw [← List.getD_eq_getElem _ 0, ← same (by simp)]; split; swap; · simp
  obtain ⟨b, c⟩ := place_eq (j := j) (Nat.lt_of_le_sub_one sizes_far.piece.2.2 (m.ok far.line))
  have := (inPiece_iff r).1 ‹_›; rw [same (by simp), ← m.get (.tail _ (.tail _ (.head _))), b] at this
  replace := (digit_eq c (index_lt r (Nat.zero_lt_of_lt c))).1 this
  rw [one_mul]; refine h.2 ξ _ ⟨r, o, fun q k => ⟨?_, V.size q k⟩⟩
  revert q; simp [moved, this, same, m.get (.head _), m.get (.tail _ (.head _)), u card (off _ (by simp))]
theorem InPiece.row (p : InPiece j y) (P : Chunks x.W) (lt : j < turns) (z) (h : Is x seatRows a (z.val x.W)) :
    Is x pieceDict (Tensor.summed.V (y * a) [slot, span]) ((far.picked j z).val x.W) :=
  ((p.picked P lt (.whole z) ((h.mono (List.subset_cons_self ..)).equals.congr fun _ _ _ => (Dy.val_whole _).symm)).congr fun _ _ _ => Dy.val_whole _).is
theorem InPiece.gathered (p : InPiece j y) (h : Is x lineRows a (z.val x.W)) :
    Is x seatRows (Tensor.summed.V (y * a) [few, pieceSpan]) ((Spec.Ex.sum far.line (far.inPiece j * z)).val x.W) := by
  refine .of (((p.1.2 _).mul h.has).summed (Names.nodup _) Names.bare) fun η e m => ?_
  have off := Names.disjoint (card :: slot :: position) [few, pieceSpan]; obtain ⟨-, ⟨k, b⟩, c⟩ := sizes_far.piece
  have row := m.same _ (.tail _ (.tail _ (.head _))); have lane : η pos < 32 := m.range pos (by decide)
  let F l := if j * M.piece + l = positions * η slot + index position η then z.val x.W (update e far.line l) else 0
  rw [sumOn_index (g := fun i => (F (i * 32 + η pos) : Dya)) (Names.nodup _) m.range fun ξ r u => ?_, ← Int.cast_sum, Ex.val_sum,
    show far.line.top + 1 = k * 32 by show M.piece - 1 + 1 = _; omega, sum_congr (s₁ := range (k * 32)) rfl (g := F) fun l _ => ?_, ← KL.Far.sum_rows]
  · refine congrArg _ (sum_congr (by simp [few, pieceSpan, axis, b]) fun i _ => .symm (sum_eq_single_of_mem _ (mem_range.2 lane) fun t u ne => if_neg ?_))
    rw [mem_range] at u; rw [seats_are.2.2.2.1, position_eq, b, mul_left_comm, mul_assoc]; simp [index, show pos.size = 32 from rfl]; omega
  · simp [F, m.get (.head _), ← row.2, row.1, positions]; rfl
  have same {A : Axes} (s : A ⊆ card :: slot :: position) : index A ξ = index A η := index_congr fun a k => u a (off a (s k))
  have i : index inTurn ξ = index [few, pieceSpan] ξ * 32 + η pos := by
    rw [← u pos (off _ (by simp [position])), show inTurn = [few, pieceSpan] ++ [Model.pos] from rfl, index_append, index_one, mul_comm]; rfl
  have := ((m.mono (D := [_]) (by simp)).cons ((Dict.valid lineRows).reorder (.swap ..)) r fun a k => u a (by simp at k; simp [k])).mono
    (List.Perm.swap ..).subset
  simp [F, inPiece_iff r, ← i, same (A := position) (by simp), u slot (off _ (by simp)), h.2 _ _ this, -List.getD_eq_getElem?_getD]
/-- It reads neither the client nor the part. -/
def Still (z : Spec.Ex) : Prop := ∀ W e r p, Ok e → Ok (update (update e far.client r) far.part p) →
  z.val W (update (update e far.client r) far.part p) = z.val W e
theorem told_iff (P : Chunks x.W) (lt : j < turns) {key A d} (two : d ∈ [1, 2]) (s : Still z) (h : Is x pieceDict a ((far.picked j z).val x.W)) :
    (∀ η, InRange η → Vanishes (lack (x.own "number") (x.own key) (a.val x.θ) j A d η)) ↔
      x.Zero (far.told j key ([.on [(S).word]].take (d - 1)) z) := (Dict.valid pieceDict).forall_iff fun η e m => by
  obtain ⟨o, v⟩ := P.picked lt m.ok; have f : η few = 0 := Nat.lt_one_iff.1 (m.range few one_pos)
  have rows : (S).rows - 1 + 1 = positions := (Stands.size (v := (S).row)).symm
  rw [KL.Far.Whole.told, v, P.held o (f := fun p => z.val x.W (moved j e) - x.W ⟨.own, 0, key⟩ ([positions * p + (j % steps * M.piece +
    e far.line), e (S).word].take d)) fun r p k => ?_, ← cast_zero, ← eq_intCast (Int.castRingHom Dya), map_heldAt, lack, if_neg (by grind), h.2 η e m, v]
  · simp [moved, m.get (.head _), m.get (.tail _ (.head _)), m.get (.tail _ (.tail _ (.head _))), index, f, add_assoc]; rfl
  · rw [Ex.val_sub, s _ _ _ _ o k]; obtain rfl | rfl : d = 1 ∨ d = 2 := by simpa using two
    all_goals simp [moved, Ix.val_on, rows]
theorem totals_iff (P : Chunks x.W) {holder key A} {f : Place → Dya} (s : Still z) (h : ∀ η e, Match slotDict η e → sumOn A f η = z.val x.W e) :
    (∀ η, InRange η → Vanishes (lack (x.own holder) (x.own key) f j A 0 η)) ↔ x.Zero (far.totals holder key z) := (Dict.valid []).forall_iff fun η e m => by
  obtain ⟨_, B, -⟩ := P.laid
  have := Match.sumOn (E := [((S).card, [card]), ((S).slot, [slot])]) (D := []) (η := 0) (g := (far.held holder z).val x.W) (Dict.valid _)
    (f := fun ξ => heldAt (x.own holder) (ξ card) (ξ slot) fun _ => sumOn A f ξ) (fun ξ e k => by
      rw [P.held k.ok fun r p => s _ _ r p k.ok, ← eq_intCast (Int.castRingHom Dya), map_heldAt, h ξ e (k.mono (by simp)),
        k.one _ _ (.head _), k.one _ _ (.tail _ (.head _))]; rfl) ⟨.zero, m.ok, nofun⟩
  rw [lack, if_pos rfl, show sumOn [card, slot] _ 0 = _ from this, ← cast_zero, KL.Far.Whole.totals, Ex.val_sub, val_sums, Ex.val_sum,
    show far.client.top + 1 = clients from Nat.sub_add_cancel (Nat.zero_lt_of_lt (B.chunk m.ok).1)]
  simp [Both.own, sum_mul]
end Turns
end Readable.Direct.Dy
