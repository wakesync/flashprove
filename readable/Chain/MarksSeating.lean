-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Requests that take several slots: rows further back, and sums over a request. -/
import Chain.EndsFit
import KL.FarMove
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Chain Readable.Bfloat Bfloat Function Readable.Model Model
open Finset hiding card
@[denD] theorem den_seating [Setting] {ω a b c d d' e e' f f' g g' h h' i i' j j' k k' l} : den ω d d' → den ω e e' → den ω f f' → den ω g g' →
    den ω h h' → den ω i i' → den ω j j' → den ω k k' → den ω (Seating.mk a b c d e f g h i j k l) ⟨a, b, c, d', e', f', g', h', i', j', k', l⟩ :=
  fun d e f g h i j k => ⟨den_refl .., den_refl .., den_refl .., d, e, f, g, h, i, j, k, rfl, trivial⟩
twinD Readable.Chain.seating
variable [M : Far]
abbrev cardAt (n : ℕ) : Var := ⟨ends.cards - 1, n⟩
abbrev slotAt (n : ℕ) : Var := ⟨ends.slots - 1, n + 1⟩
abbrev rowAt (n : ℕ) : Var := ends.row (if n = 0 then 40 else n + 2)
@[simp] theorem spot_zero : cardAt 0 = ends.card ∧ slotAt 0 = ends.slot ∧ rowAt 0 = ends.row := ⟨rfl, rfl, rfl⟩
@[simp] abbrev put (n : ℕ) (e : Env) (c s r : ℕ) : Env := update (update (update e (cardAt n) c) (slotAt n) s) (rowAt n) r
@[simp] abbrev chunkAt (n : ℕ) (e : Env) : ℕ := slotted.number (e (cardAt n)) (e (slotAt n))
/-- The sum over the slots whose chunks have the property. -/
def overSlots {R : Type} [Ring R] (p : ℕ → Bool) (f : ℕ → ℕ → R) : R :=
  ∑ c ∈ range M.cards, ∑ s ∈ range M.slots, if p (slotted.number c s) then f c s else 0
/-- For the row at spot n, values of g at spot m. -/
def backBy (lag n m : ℕ) (g : Env → ℤ) (e : Env) : ℤ := let r := e (rowAt n)
  if lag ≤ r then g (put m e (e (cardAt n)) (e (slotAt n)) (r - lag))
  else overSlots (chunkAt n e = · + 1 ∧ chunkAt n e % Chain.parts ≠ 0) fun c s => g (put m e c s (ends.rows + r - lag))
def overBy (m : ℕ) (g : Env → ℤ) (e : Env) : ℤ :=
  overSlots (chunkAt 0 e / Chain.parts = · / Chain.parts) fun c s => ∑ r ∈ range ends.rows, g (put m e c s r)
abbrev Chunks (W : Spec.World) : Prop := Dated (far.data ++ far.layout default) W
variable [S : Lengthy] {W : Spec.World} {e : Env}
theorem near_eq : far.near = { whole with atOnce := 1, manner := far.near.manner } := by rw [KL.Far.Whole.near, S.seats]; rfl
@[simp] theorem far_sizes : far.S.cards = ends.cards ∧ far.S.slots = ends.slots ∧ far.S.rows = ends.rows ∧
    far.S.pattern = ends.pattern ∧ far.S.patterns = ends.patterns ∧ far.S.question = ends.question := by
  rw [KL.Far.Whole.S, near_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem far_spot (n) : far.card n = cardAt n ∧ far.slot n = slotAt n ∧ far.row n = rowAt n := by
  simp only [KL.Far.Whole.slot, KL.Far.Whole.row, Ends.Model.row, far_sizes]; exact ⟨rfl, trivial, trivial⟩
theorem seats_ok : slotted.ok := S.seats ▸ S.ok.2.2.1
theorem unprompted : M.terms.prompted = none ∧ M.terms.shut = 0 := ⟨congrArg (·.prompted) S.terms.symm, congrArg (·.shut) S.terms.symm⟩
theorem request_eq (c s) : far.B.request default c s = slotted.number c s / Chain.parts * Chain.parts := by
  simp [S.seats, KL.Far.Seats.request, KL.Far.Seats.owner, S.flat]
theorem ok_put (o : Ok e) {n c s r} (a : c ∈ range M.cards) (b : s ∈ range M.slots) (d : r ∈ range ends.rows) : Ok (put n e c s r) :=
  ((o.update (Nat.le_sub_one_of_lt (mem_range.1 a))).update (Nat.le_sub_one_of_lt (mem_range.1 b))).update (Nat.le_sub_one_of_lt (mem_range.1 d))
theorem spot_sum {n K a} {p : ℕ → ℕ → ℕ → Prop} [∀ c s r, Decidable (p c s r)] (o : Ok e)
    (h : ∀ c s r, Ok (put n e c s r) → Spec.Ex.val W K (put n e c s r) = if p c s r then 1 else 0) : (Spec.Ex.sums (far.spot n) (K * a)).val W e =
    ∑ c ∈ range M.cards, ∑ s ∈ range M.slots, ∑ r ∈ range ends.rows, if p c s r then a.val W (put n e c s r) else 0 := by
  simp only [KL.Far.Whole.spot, far_spot]
  refine sum_congr (congrArg _ (Nat.sub_add_cancel seats_ok.1)) fun _ u => sum_congr (congrArg _ (Nat.sub_add_cancel S.slots)) fun _ v =>
    sum_congr (congrArg _ (Nat.sub_add_cancel (Fit.rows (E := ends)))) fun _ w => (Ex.val_mul ..).trans ?_
  rw [h _ _ _ (ok_put o u v w), boole_mul]
namespace Chunks
variable (h : Chunks W)
include h
theorem laid : ∃ V, KL.Far.Whole.Laid far default V ∧ ∀ i k, W ⟨.data, i, k⟩ = V ⟨.data, i, k⟩ := let ⟨V, b, u⟩ := h
  ⟨V, ⟨S.ok, KL.Far.Seats.ok.fixed S.flat _, b⟩, fun _ _ => u _ nofun nofun⟩
theorem rowed [Mannered] : Rowed ends default W := Dy.rowed (Slotted.broad.admits S.flat _) <| h.imp fun _ => .imp_left (·.mono fun q m => by
  have : far.S.data = ends.data := by
    have := KL.Far.Whole.crossing_nil (S := ends) ⟨rfl, rfl, congrArg (·.test.window) S.terms.symm⟩
    rw [KL.Far.Whole.S, near_eq, Ends.Model.data, Ends.Model.data, this, KL.Far.Whole.crossing_nil]; rfl
  simp only [KL.Far.Whole.data, this, Batch.layout, S.flat, List.mem_append] at m ⊢; simp at m; simp [m])
variable (o : Ok e)
include o
theorem starts : far.starts.val W e = if chunkAt 0 e % Chain.parts = 0 then 1 else 0 := by
  obtain ⟨V, A, u⟩ := h.laid; have s := A.spot o 0; have := (A.pairs ⟨s.1, s.2.1⟩ ⟨s.1, s.2.1⟩).2.2
  rw [KL.Far.Seats.part, request_eq, S.seats, ← Nat.mod_eq_sub_div_mul] at this
  simpa [datum, u] using this
theorem back {lag n a} (l : lag = 1 ∨ lag = 2) (k : n = 0 ∨ n = 70) : (far.back lag a n).val W e = backBy lag n (n + 74) ((a (n + 74)).val W) e := by
  obtain ⟨V, A, u⟩ := h.laid; obtain ⟨c, s, r⟩ := A.spot o n; have ok := seats_ok
  rw [KL.Far.Whole.back, spot_sum (p := fun a b d => chunkAt n e / Chain.parts = slotted.number a b / Chain.parts ∧
    slotted.number a b * ends.rows + d + lag = chunkAt n e * ends.rows + e (rowAt n)) o fun a b d v => ?_]; swap
  · rw [(far.behind ..).val_congr (W := V) _ (by simp [KL.Far.Whole.behind, datum, u]), A.behind l v k rfl, request_eq, request_eq]
    obtain rfl | rfl := k <;> simp [S.seats, ok.2.2.2.2.1.ne'] <;> rfl
  simp only [S.seats, far_spot] at c s r; change _ < ends.rows at r
  have big : lag ≤ ends.rows := le_trans (by omega) (Nat.le_mul_of_pos_right 32 S.spans)
  have far {a d} (ne : chunkAt n e ≠ a) (m : d ∈ range ends.rows) := KL.Far.next_chunk ne r (mem_range.1 m) big
  unfold backBy; dsimp only; split
  · rw [sum_eq_single_of_mem _ (mem_range.2 c) fun a _ ne => sum_eq_zero fun b m => sum_eq_zero fun d v => if_neg fun z => ?_,
      sum_eq_single_of_mem _ (mem_range.2 s) fun b m ne => sum_eq_zero fun d v => if_neg fun z => ?_,
      sum_eq_single_of_mem (e (rowAt n) - lag) (mem_range.2 (by omega)) fun d _ ne => if_neg (by unfold chunkAt; omega), if_pos (by unfold chunkAt; omega)]
    all_goals have := (far (fun y => ne (by simp [(ok.number_inj s (mem_range.1 m)).1 y])) v).1 z.2; have := mem_range.1 v; omega
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases y : chunkAt n e = slotted.number a b; · rw [sum_eq_zero fun d _ => if_neg (by rw [y]; omega), if_neg (by rw [y]; simp)]
  rw [sum_eq_single_of_mem (ends.rows + e (rowAt n) - lag) (mem_range.2 (by omega)) fun d m ne => if_neg (by rw [far y m]; omega)]
  refine if_congr ?_ rfl rfl
  rw [far y (mem_range.2 (by omega)), decide_eq_true_eq, and_iff_left (by omega : _ - lag + lag = _), and_comm]
  exact and_congr_right fun z => by rw [z, Nat.succ_div, ne_eq, ← Nat.dvd_iff_mod_eq_zero]; simp
theorem overRows {a} : (far.overRows a).val W e = overBy 70 ((a 70).val W) e := by
  obtain ⟨V, A, u⟩ := h.laid
  rw [KL.Far.Whole.overRows, spot_sum (p := fun a b _ => chunkAt 0 e / Chain.parts = slotted.number a b / Chain.parts) o fun a b d v => ?_]
  · simp [overBy, overSlots]
  have s := A.spot v 0; have t := A.spot v 70
  simpa [datum, u, request_eq, seats_ok.2.2.2.2.1.ne'] using (A.pairs ⟨s.1, s.2.1⟩ ⟨t.1, t.2.1⟩).2.1
end Chunks
variable [Setting]
/-- What the seating is. -/
structure Chunked (Q : Seating.V) : Prop where
  axes : Q.names = [card] ∧ Q.rows = axis "part" Chain.parts :: position ∧ Q.apart = [] ∧ Q.parts = Chain.parts
  telling : ∀ x, Is x slotDict Q.telling fun e => if chunkAt 0 e % Chain.parts = 0 then 1 else 0
  byPosition : ∀ a, Q.byPosition a = a * Q.telling
  back : ∀ a lag, Makes (Q.back a lag) fun b => ∀ x D g, Dict.Clear (D ++ rowDict ends) → Is x (D ++ rowDict ends) a g →
    Is x (D ++ rowDict ends) b (backBy lag 0 0 g)
  total : ∀ a, Makes (Q.total a) fun b => ∀ x D g, Dict.Clear (D ++ rowDict ends) → Is x (D ++ rowDict ends) a g →
    Is x (D ++ rowDict ends) b (overBy 0 g)
/-- a has the values φ where the indices on N are those of η. -/
def Around (θ : Tabs F) (N : Axes) (η : Place) (a : Tensor.V) (φ : Place → F) : Prop :=
  a.Good ∧ ∀ ξ, InRange ξ → (∀ v ∈ N, ξ v = η v) → a.val θ ξ = φ ξ
namespace Around
omit M S
variable {θ N η a φ} {A B : Axes} (h : Around θ N η a φ)
include h
theorem congr {ψ} (e : ∀ ξ, InRange ξ → φ ξ = ψ ξ) : Around θ N η a ψ := ⟨h.1, fun ξ r u => (h.2 ξ r u).trans (e ξ r)⟩
theorem times {y : Atom.V} {ψ} (s : Shows y A ψ) : Around θ N η (y * a) fun ξ => ψ ξ * φ ξ :=
  ((s.2 θ).mul (.self h.1)).imp_right fun k ξ r u => (k ξ r).trans (congrArg _ (h.2 ξ r u))
variable {l} [named : Names A l] (off : ∀ v ∈ A, v ∉ N)
include named off
theorem summed (n : (l.map stem).Nodup := by decide +kernel) : Around θ N η (Tensor.summed.V a A) (sumOn A φ) :=
  ((Has.self h.1).summed (Names.nodup A n) Names.bare).imp_right fun k ξ r u => (k ξ r).trans <| sumOn_congr r fun ζ s w =>
    h.2 ζ s fun v m => (w v (off v · m)).trans (u v m)
theorem rename (b : Bare B) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) : Around θ N η (Tensor.rename.V a A B) fun ξ => φ (ξ ∘ newName A B) :=
  ((Has.self h.1).rename Names.bare b s).imp_right fun k ξ r u => (k ξ r).trans <| h.2 _ (fun w z => size_newName s w ▸ r _ (size_newName s w ▸ z))
    fun v m => (congrArg ξ ((newName_cases A B v).resolve_right fun z => off v (List.of_mem_zip z).1 m)).trans (u v m)
end Around
theorem index_position (ξ : Place) : index position ξ = 32 * ξ span + ξ Model.pos := by rw [position_eq]; simp [index]; exact .inl rfl
section
variable {x : Both} {D : Dict} {a b : Tensor.V} {g g' : Env → ℤ} (c : Dict.Clear (D ++ rowDict ends))
include c
theorem Dict.Clear.token : ∀ v ∈ [slot, card, span, Model.pos], v ∉ D.axes := fun v m k =>
  (List.nodup_append.1 (List.flatMap_append.subst c.1.nodup)).2.2 v k v m rfl
theorem Dict.Clear.off {A l} [N : Names A l] (h : ∀ s ∈ l.map stem, s ∈ scratch.map stem := by decide +kernel) : ∀ v ∈ A, v ∉ D.axes :=
  fun v m k => c.2 v (((List.sublist_append_left ..).flatMap _).subset k) (h _ (N.sub.subset (List.mem_map_of_mem m)))
theorem Is.via (h : Is x (D ++ rowDict ends) a g) {φ : (ℕ → ℕ → ℕ → F) → ℕ → ℕ → ℕ → F}
    (k : ∀ η G, Around x.θ D.axes η a (fun ξ => G (ξ card) (ξ slot) (32 * ξ span + ξ Model.pos)) →
      Around x.θ D.axes η b fun ξ => φ G (ξ card) (ξ slot) (32 * ξ span + ξ Model.pos))
    (s : ∀ e, φ (fun c s r => g (put 0 e c s r)) (e ends.card) (e ends.slot) (e ends.row) = g' e) : Is x (D ++ rowDict ends) b g' := by
  have p : ((ends.row, position) :: (ends.slot, [slot]) :: (ends.card, [card]) :: D).Perm (D ++ rowDict ends) :=
    .trans (.cons _ (List.perm_append_comm (l₁ := slotDict))) row_first.symm
  have V := c.1.reorder p
  have all η e (m : Match (D ++ rowDict ends) η e) := k η (fun c s r => g (put 0 e c s r)) ⟨h.1, fun ξ r u => by
    have n : Match D ξ e := ⟨r, m.ok, fun q y => have z := m.same q (List.mem_append_left _ y)
      ⟨z.1.trans (index_congr fun a k => (u a (List.mem_flatMap.2 ⟨q, y, k⟩)).symm), z.2⟩⟩
    simpa [index_position] using h.2 _ _ ((((n.cons V.tail.tail r fun _ _ => rfl).cons V.tail r fun _ _ => rfl).cons V r fun _ _ => rfl).mono p.symm.subset)⟩
  obtain ⟨_, m⟩ := c.1.place ok_zero
  refine ⟨(all _ _ m).1, fun η e m => ?_⟩
  rw [(all η e m).2 η m.range fun _ _ => rfl, ← s, ← m.row, index_position, ← m.one _ card (p.subset (by simp)), ← m.one _ slot (p.subset (by simp))]
end
omit [Setting] S in
theorem seated_at {c s} (a : c < M.cards) (b : s < M.slots) : seated[M.slots * c + s]! = slotted.number c s := by
  have : M.slots * c + s < M.cards * M.slots := by nlinarith
  simp [seated, this, Nat.mul_add_div (Nat.zero_lt_of_lt b), Nat.div_eq_of_lt b, Nat.mod_eq_of_lt b]; rfl
omit M S in
theorem sumOn_only {A : Axes} {f : Place → F} {η k c} (n : A.Nodup) (r : InRange η) (lt : k < Readable.volume A)
    (h : ∀ ξ, InRange ξ → (∀ a ∉ A, ξ a = η a) → f ξ = if index A ξ = k then c else 0) : sumOn A f η = c := by
  rw [sumOn_index (g := fun i => if i = k then c else 0) n r h]; simp [lt]
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.rename.V Tensor.V.val
theorem makes_seating : Makes Chain.seating.V Chunked := by
  let oc := cardAxis "other_card"; let os := axis "other_slot" M.slots
  have lt {ξ : Place} (r : InRange ξ) : ξ card < M.cards ∧ ξ slot < M.slots := ⟨r card seats_ok.1, r slot S.slots⟩
  have here (ξ : Place) : index [card, slot] ξ = M.slots * ξ card + ξ slot := by simp [index]; exact .inl rfl
  have between {y : Atom.V} {f : ℕ → ℕ → Bool} (s : Shows y ([card, slot] ++ [oc, os]) fun η => let i := index ([card, slot] ++ [oc, os]) η
      if f seated[i / Readable.volume [card, slot]]! seated[i % Readable.volume [card, slot]]! then 1 else 0)
      {θ D η a} (c : Dict.Clear (D ++ rowDict ends)) (G : ℕ → ℕ → ℕ → F)
      (h : Around θ D.axes η a fun ξ => G (ξ card) (ξ slot) (ξ (axis "earlier_pos" 32))) :
      Around θ D.axes η (Tensor.summed.V (y * Tensor.rename.V a [card, slot] [oc, os]) [oc, os]) fun ξ =>
        overSlots (f (slotted.number (ξ card) (ξ slot))) (G · · (ξ (axis "earlier_pos" 32))) := by
    refine (((h.rename (fun v m => c.token v (by simp at m ⊢; tauto)) Names.bare (by simp; exact ⟨rfl, rfl⟩)).times s).summed c.off).congr fun ξ r => ?_
    refine sum_congr rfl fun i a => sum_congr rfl fun j b => ?_
    have ne := Names.disjoint [card, slot, axis "earlier_pos" 32] [oc, os]; have ne' := Name.ne slot card
    have ne'' := Names.disjoint [axis "earlier_pos" 32] [card, slot]; have := Name.ne oc os
    have v : Readable.volume [oc, os] = Readable.volume [card, slot] := rfl
    have k : index [oc, os] (update (update ξ oc i) os j) = M.slots * i + j := by simp [index, this]; exact .inl rfl
    have small : M.slots * i + j < Readable.volume [card, slot] := by
      have := mem_range.1 a; have := mem_range.1 b; show _ < M.cards * (M.slots * 1); nlinarith
    simp only [List.forall_mem_cons, List.mem_cons, not_or] at ne ne''
    simp only [sumOn, index_append, v, k, here, Nat.mul_add_div (Nat.zero_lt_of_lt small), Nat.div_eq_of_lt small, Nat.mul_add_mod,
      Nat.mod_eq_of_lt small, seated_at (mem_range.1 a) (mem_range.1 b)]
    simp [ne, seated_at (lt r).1 (lt r).2, newName, List.lookup, beq_false_of_ne, ne', ne'', this, -List.getElem!_eq_getElem?_getD]
  refine (makes_marking Names.bare).bind fun one h => (makes_marking Names.bare).bind fun y hy => (makes_marking Names.bare).bind fun z hz =>
    .pure ⟨⟨rfl, rfl, rfl, rfl⟩, fun x => .shows h fun η e m => ?_, fun _ => rfl, fun a lag => ?_, fun a => .pure fun x D g c v => ?_⟩
  · rw [here, seated_at (lt m.range).1 (lt m.range).2, m.one _ card (.tail _ (.head _)), m.one _ slot (.head _)]; simp
  swap
  · refine v.via c (φ := fun G c s _ => overSlots (slotted.number c s / Chain.parts = · / Chain.parts) fun c s => ∑ r ∈ range ends.rows, G c s r)
      (fun η G u => between (f := (· / Chain.parts = · / Chain.parts)) hz c (fun c s _ => ∑ r ∈ range ends.rows, G c s r)
        ((u.summed fun v m => c.token v (.tail _ (.tail _ m))).congr fun ξ r => ?_)) fun e => by simp [overBy, overSlots]
    have far := Names.disjoint [card, slot] position
    exact volume_position ▸ sumOn_index (Names.nodup _) r fun ζ _ k => by rw [k _ (far _ (.head _)), k _ (far _ (by simp)), ← index_position]; rfl
  refine (makes_backInSlot (d := (· ends.row)) fun y x D _ s => .shows s fun η e m => ?_).bind fun along H => ?_
  · simp [index_append, m.row, axis, show η ⟨"lag1", 1, false, 0, []⟩ = 0 from Nat.lt_one_iff.1 (m.range _ Nat.one_pos)]
  split; · subst lag; exact .pure fun x D g c v => (H x D g c v).congr fun _ _ _ => by simp [backBy]
  let early := axis "earlier_pos" 32; let fst := axis "first1" 1; let lst := axis "last1" 1
  refine Makes.require.bind fun _ le => (makes_mapOf Names.bare rfl).bind fun u hu =>
    (makes_marking (A := [fst, Model.pos, lst, early]) Names.bare).bind fun w hw => (makes_mapOf Names.bare rfl).bind fun t ht => .pure fun x D g c v => ?_
  have le : lag ≤ 32 := of_decide_eq_true le
  have one {s} {ξ : Place} (r : InRange ξ) : ξ (axis s 1) = 0 := Nat.lt_one_iff.1 (r _ Nat.one_pos)
  have lanes {s} {ξ : Place} (r : InRange ξ) : ξ (axis s 32) < 32 := r _ (show 0 < 32 by decide)
  have pos := S.spans; have rows : ends.rows = 32 * M.spans := rfl
  let p (c s b : ℕ) : Bool := slotted.number c s = b + 1 ∧ slotted.number c s % Chain.parts ≠ 0
  refine ((H x D g c v).add (v.via c (φ := fun G c s r => if lag ≤ r then 0 else overSlots (p c s) (G · · (ends.rows + r - lag)))
    (g' := fun e => if lag ≤ e ends.row then 0 else backBy lag 0 0 g e) (fun η G k => ?_) fun e => ?_)).congr fun _ _ _ => ?_
  rotate_left; iterate 2 split <;> simp [backBy, overSlots, p, *]
  refine (((((between (f := fun a b => a = b + 1 ∧ a % Chain.parts ≠ 0) hy c (G · · <| 32 * (M.spans - 1) + ·) ((((k.times hu).summed
    fun v m => c.token v (by simp at m; simp [m])).congr (ψ := fun ξ => G (ξ card) (ξ slot) (32 * (M.spans - 1) + ξ Model.pos)) fun ξ r => ?_).rename
    (B := [early]) (fun v m => c.token v (by simp at m; simp [m])) Names.bare (by simp; rfl) |>.congr fun ξ r => ?_)).times hw).summed
    (A := [lst, early]) c.off).congr (ψ := fun ξ => if lag ≤ ξ Model.pos then 0 else
      overSlots (p (ξ card) (ξ slot)) (G · · (ends.rows + ξ Model.pos - lag))) fun ξ r => ?_).times ht).summed c.off |>.congr fun ξ r => ?_
  · refine sumOn_only (k := M.spans - 1) (Names.nodup _) r (show _ < M.spans * 1 by omega) fun ζ s u => ?_
    have far := Names.disjoint [card, slot, Model.pos] [span]
    rw [u _ (far card (by simp)), u _ (far slot (by simp)), u _ (far Model.pos (by simp)), index_one, index_one, one s]
    split <;> simp_all
  · rw [newName_one]; simp [Name.ne card Model.pos, Name.ne slot Model.pos, early]
  · refine sumOn_only (k := (32 + ξ Model.pos - lag) % 32) (Names.nodup _) r (Nat.mod_lt _ (by decide)) fun ζ s u => ?_
    have far := Names.disjoint [card, slot, Model.pos] [lst, early]
    have a : ζ early < 32 := lanes s
    have b : ζ Model.pos < 32 := lanes s
    have i : index [fst, Model.pos, lst, early] ζ = 32 * ζ Model.pos + ζ early := by simp [index, one s, fst, lst, early, Model.pos]; simp [axis]
    have j : index [lst, early] ζ = ζ early := by simp [index, one s, lst]
    rw [← u _ (far card (by simp)), ← u _ (far slot (by simp)), ← u _ (far Model.pos (by simp)), i, j, Nat.mul_add_div (by decide), Nat.mul_add_mod,
      Nat.div_eq_of_lt a, Nat.mod_eq_of_lt a]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | omega | (rw [one_mul, show _ + ζ early = ends.rows + ζ Model.pos - lag by omega]) | simp
  · refine sumOn_only (k := 0) (Names.nodup _) r Nat.one_pos fun ζ s u => ?_
    have far := Names.disjoint [card, slot, Model.pos, span] [fst]
    rw [index_one, index_one, one s, u _ (far card (by simp)), u _ (far slot (by simp)), u _ (far Model.pos (by simp)), u _ (far span (by simp))]
    by_cases j : ξ span = 0 <;> simp [j]; omega
end Readable.Direct.Dy
