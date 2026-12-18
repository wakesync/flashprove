-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The committed tensors' names in the rules (KL.Bf16), with the axes of each index, and what the stacks hold of them. -/
import Floats.Laid
namespace Readable.Bfloat
open KL Direct List
open Model hiding piece
variable [M : Bfloat]
def matrixGroups : List (String × List Axes) := let D := channels; let N := neurons; let held := [owner, expert]
  [("gain1", [D]), ("gain2", [D]), ("q", [heads, coordinates, D]), ("k", [[source], coordinates, D]),
    ("v", [[source], coordinates, D]), ("o", [D, heads, coordinates]), ("router", [experts, D]), ("gate", [N, D]), ("up", [N, D]),
    ("down", [D, N]), ("routed_gate", [held, D, N]), ("routed_up", [held, D, N]), ("routed_down", [held, N, D])]
def wordGroups : List (String × List Axes) := let two := [[quantity], [piece]]; let turn := [angles.take 2, pairs, [trig], [half]]
  [("numbers1", two), ("numbers2", two), ("turn_q", turn), ("turn_k", turn)] ++
  if !M.frame.bound then [("sources", [heads, [source]])]
  else [("heat", [[heat], [heatPiece]]), ("far", two), ("sources", [heads, [source]]), ("heard", [heads, [source]])]
def layerGroups := matrixGroups ++ wordGroups ++ [("dense", [[quantity], [piece]])]
def endGroups : List (String × List Axes) := [("embedding/lines", [ownedLines, channels]),
  ("head/lines", [embeddingLines, channels]), ("head/unused", [embeddingLines]),
  ("last/numbers", [[quantity], [piece]]), ("last/gain", [channels])]
/-- The model's tensors. -/
def booking : List (String × Spec.Nm × List Axes) := endGroups.map (fun q => (q.1, ⟨.weight, 0, q.1⟩, q.2)) ++
  (range layers).flatMap fun i => layerGroups.map fun q => (s!"layer{i}/{q.1}", ⟨.weight, i, q.1⟩, q.2)
def guardBooking : List (String × Spec.Nm × List Axes) :=
  [("safeguard/words", ⟨.guard, 0, "safeguard/words"⟩, [guardLines, probe :: channels]),
    ("safeguard/steps", ⟨.guard, 0, "safeguard/steps"⟩, [ownedLines, [pattern], [state]])]
theorem booked_end {q} (m : q ∈ endGroups) : (q.1, ⟨.weight, 0, q.1⟩, q.2) ∈ booking := mem_append_left _ (mem_map_of_mem m)
theorem booked_layer {i q} (h : i < layers) (m : q ∈ layerGroups) : (s!"layer{i}/{q.1}", ⟨.weight, i, q.1⟩, q.2) ∈ booking :=
  mem_append_right _ (mem_flatMap.2 ⟨i, mem_range.2 h, mem_map_of_mem m⟩)
theorem booked_kind : ∀ q ∈ booking, q.2.1.kind = .weight :=
  forall_mem_append.2 ⟨forall_mem_map.2 fun _ _ => rfl, forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 fun _ _ => rfl⟩
abbrev declared : List Shape := (oracles.map (·.2)).flatten
theorem matrix_axes : matrixGroups.map (fun q => (q.1, q.2.flatten)) =
    matrices.map fun q => (q.1.name, q.1.rows ++ q.1.columns) := by
  simp [matrixGroups, matrices, small]
theorem word_axes : wordGroups.map (fun q => (q.1, q.2.flatten)) = layerWords := by
  unfold wordGroups layerWords; cases M.frame.bound <;> simp [angles]
/-- The declared tensors are the booked ones, on the axes of their groups. -/
theorem mem_declared {name A} : (∃ x ∈ declared, x.name = name ∧ x.rows ++ x.columns = A) ↔
    ∃ q ∈ booking, q.1 = name ∧ q.2.2.flatten = A := by
  have e {α β : Type} (l : List α) (f : α → β) (P : β → Prop) : (∃ y ∈ l.map f, P y) ↔ ∃ x ∈ l, P (f x) := by simp
  have a (P : String → Axes → Prop) : (∃ q ∈ matrixGroups, P q.1 q.2.flatten) ↔ ∃ q ∈ matrices,
      P q.1.name (q.1.rows ++ q.1.columns) := by
    simpa only [e, eq_iff_iff] using congrArg (∃ q ∈ ·, P q.1 q.2) matrix_axes
  have b (P : String → Axes → Prop) : (∃ q ∈ wordGroups, P q.1 q.2.flatten) ↔ ∃ q ∈ layerWords, P q.1 q.2 := by
    simpa only [e, eq_iff_iff] using congrArg (∃ q ∈ ·, P q.1 q.2) word_axes
  have c {α : Type} (l : List (ℕ × α)) (x) : x ∈ ((l.map (·.1)).eraseDups.map
      fun n => (l.filter (·.1 = n)).map (·.2)).flatten ↔ x ∈ l.map (·.2) := by
    simp only [mem_flatten, mem_map, mem_eraseDups]
    exact ⟨fun ⟨_, ⟨_, _, e⟩, m⟩ => let ⟨q, u, v⟩ := mem_map.1 (e ▸ m :); ⟨q, mem_of_mem_filter u, v⟩,
      fun ⟨q, m, e⟩ => ⟨_, ⟨_, ⟨q, m, rfl⟩, rfl⟩, mem_map.2 ⟨q, mem_filter.2 ⟨m, by simp⟩, e⟩⟩⟩
  have d {α β : Type} (l : List α) (f : α → List β) (P : β → Prop) : (∃ y ∈ l.flatMap f, P y) ↔ ∃ x ∈ l, ∃ y ∈ f x, P y := by
    simp only [mem_flatMap]; tauto
  simp only [declared, oracles, booking, layerGroups, endGroups, map_cons, map_append, map_map, Function.comp_def,
      flatten_cons, flatten_append,
    cons_append, nil_append, append_nil, map_nil, flatten_nil, exists_mem_cons_iff, mem_append, or_and_right, exists_or, c, d, e,
    fun i : ℕ => a fun k B => s!"layer{i}/{k}" = name ∧ B = A, fun i : ℕ => b fun k B => s!"layer{i}/{k}" = name ∧ B = A,
    small, take_append_drop, and_or_left, ← append_assoc,
    not_mem_nil, false_and, exists_false, or_false, ← drop_one]
  exact or_congr_right (or_congr_right (or_congr_right (or_comm.trans or_assoc)))
theorem bare_booked : ∀ q ∈ booking ++ guardBooking, Bare q.2.2.flatten := by
  have this s n l : Bare (splitAxis s n l) := fun a m => by obtain ⟨_, _, rfl⟩ := mem_mapIdx.1 m; exact ⟨rfl, rfl⟩
  simp only [Bare] at *
  refine forall_mem_append.2 ⟨forall_mem_append.2 ⟨forall_mem_map.2 ?_, forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 ?_⟩,
      ?_⟩ <;>
    simp only [endGroups, layerGroups, matrixGroups, wordGroups, guardBooking] <;> cases M.frame.bound <;>
    simp +contextual only [forall_mem_cons, forall_mem_append, flatten_cons, channels, embeddingLines, ownedLines, cutLines,
        heads, coordinates, pairs,
      neurons, experts, angles, guardLines, fun s n l => eq_true (this s n l), true_and, tail_cons, Bool.not_true,
          Bool.not_false, if_true, List.take,
      cons_append, Bool.false_eq_true, if_false, flatten_nil, not_mem_nil, false_imp_iff, implies_true, and_true] <;>
    repeat' constructor
theorem bare_declared : ∀ x ∈ declared ++ guardOracle, Bare (x.rows ++ x.columns) := forall_mem_append.2
  ⟨fun x m => let ⟨q, a, _, b⟩ := mem_declared.1 ⟨x, m, rfl, rfl⟩; b ▸ bare_booked q (mem_append_left _ a), by
    simpa [guardBooking, guardOracle, ← append_assoc (take _ _)] using (forall_mem_append.1 bare_booked).2⟩
theorem booked_named (s : supported) (z : let Z := M.frame; 0 ∉ [Z.width, Z.heads, Z.sources, Z.neurons, Z.experts]) :
    ∀ q ∈ booking,
    (q.1, q.2.1, q.2.2.map volume ++ [4]) ∈ weightNames kinds [] := by
  have v {s n l} := volume_splitAxis (name := s) (n := n) (limits := l)
  simp only [supported, decide_eq_true_eq, append_eq_nil_iff] at s
  obtain ⟨-, -, ⟨⟨-, alone⟩, -⟩, -, -, -, -, -, -, -, cards, -, -, turns, -⟩ := s
  simp only [mem_cons, not_or, ne_comm (a := 0), ← Nat.one_le_iff_ne_zero] at z
  refine forall_mem_append.2 ⟨forall_mem_map.2 fun q m => named_end (q := (q.1, q.2.map volume)) ?_,
    forall_mem_flatMap.2 fun i h => forall_mem_map.2 fun q m => ?_⟩
  · revert q
    simp [endGroups, endSizes, channels, v, ownedLines, embeddingLines, cutLines, cardAxis, axis, quantity, piece,
      Outline.cards]
  suffices ∃ r ∈ kinds i, r.1 = q.1 ∧ r.2.map (·.top + 1) = q.2.map volume by
    obtain ⟨r, a, b, c⟩ := this; exact b ▸ c ▸ named_layer (mem_range.1 h) a
  revert q; unfold layerGroups wordGroups kinds Bf16.words Bf16.shapes
  rw [if_pos (by simp [Bf16.Frame.hidden, alone])]
  cases M.frame.bound <;>
  simp [matrixGroups, Bf16.farShapes, Bf16.channel, Spec.Ix.top, KL.volume, KL.tops, Nemotron.each,
      z, turns, Nat.mul_div_cancel' cards,
    channels, heads, coordinates, pairs, neurons, experts, angles, v, axis, source, side, expert, owner, cardAxis, quantity,
        piece, trig, half, heat,
    heatPiece, pos, Outline.cards]
/-- **What a batch or a commit proof reads** of tensor j of oracle i. -/
theorem booked_limbs (fit : Fit) {i j : ℕ} {o x k n gs} (ho : oracles[i]? = some o) (hx : o.2[j]? = some x)
    (hk : layout[i]? = some k) (m : (x.name, n, gs) ∈ booking)
    (named : (x.name, n, gs.map volume ++ [4]) ∈ weightNames kinds []) :
    x.rows ++ x.columns = gs.flatten ∧ ∀ w η, InRange η → ∀ l < 4, (weightsIn w n.layer n.key (gs.map (index · η) ++ [l]) : F) =
      limbsIn k o.2 M.cards run w j (index gs.flatten η) l := by
  have f := fitted fit.1
  have nd : (declared.map (·.name)).Nodup := by simpa [outline, declared, Function.comp_def] using f.all.nodup_iff.1 f.nodup
  obtain ⟨y, a, b, c⟩ := mem_declared.2 ⟨_, m, rfl, rfl⟩
  obtain rfl := inj_on_of_nodup_map nd a (mem_flatten.2 ⟨_, mem_map_of_mem (mem_of_getElem? ho), mem_of_getElem? hx⟩) b
  obtain ⟨v, r⟩ := limbs_read fit ho hx hk named
  refine ⟨c, fun w η s l lt => ?_⟩
  have p : ∀ {g : List Axes}, 0 < volume g.flatten → ∀ n ∈ g.map volume, 0 < n := fun {g} => by
    induction g with
    | nil => simp
    | cons A g ih =>
      simp only [flatten_cons, Direct.volume_append, CanonicallyOrderedAdd.mul_pos, map_cons, forall_mem_cons]
      exact .imp_right ih
  obtain ⟨u, e, -⟩ := groups_flat (g := gs) s
    (p (by rw [← show _ = gs.flatten from c, Direct.volume_append, ← v]; exact KL.volume_pos _))
  rw [r w _ u l lt, e]
theorem booked_guard (fit : guardFits) {j x n gs} (hx : guardOracle[j]? = some x) (m : (x.name, n, gs) ∈ guardBooking) :
    x.rows ++ x.columns = gs.flatten ∧ n = ⟨.guard, 0, x.name⟩ ∧ ∀ s η,
        InRange η → (guardIn s 0 x.name (gs.map (index · η)) : F) =
      s (guardLayout.entry 8 (2 ^ 20) j (volume x.columns) (index gs.flatten η)) := by
  have k s : GuardLays s fun name => let j := if name = "safeguard/words" then 0 else 1
      (s <| guardLayout.entry 8 (2 ^ 20) j (volume guardOracle[j]!.columns) ·) := by rintro (_ | _ | _) _ ⟨⟩ _ _ <;> rfl
  rcases j with _ | _ | _ <;> cases hx <;>
  simp only [guardBooking, mem_cons, Prod.mk.injEq, not_mem_nil, String.reduceEq, false_and, or_false,
    false_or, true_and] at m <;> obtain ⟨rfl, rfl⟩ := m
  · exact ⟨by simp, rfl, fun s _ => guard_booked fit (k s) (j := 0) rfl
      (by simp [guardSpots, guardOracle, probe, axis]; exact .inr rfl)⟩
  · exact ⟨by simp [← append_assoc], rfl, fun s _ => guard_booked fit (k s) (j := 1) rfl
      (by simp [guardSpots, guardOracle, state, axis]; exact .inl rfl)⟩
theorem names_apart : ∀ q ∈ booking, ∀ u ∈ guardBooking, q.1 ≠ u.1 := by
  refine forall_mem_append.2 ⟨by simp [endGroups, guardBooking],
    forall_mem_flatMap.2 fun i _ => forall_mem_map.2 fun q _ u m e => ?_⟩
  replace e := congrArg (·.toList.head?) e; revert u; simp [guardBooking, toString]
/-- The oracles of a batch, with their places. -/
def stock : List (List Shape × Kept) := (guardOracle, guardLayout) :: (oracles.map (·.2)).zip layout
/-- 0 behind a tensor's last entry. -/
noncomputable def cutOff (q : List Shape × Kept) (cards : ℕ) (x : ℕ → ℕ → ℕ → F) (part n l : ℕ) : F :=
  if n < cards * (q.2.tensors[part]!.rows * volume q.1[part]!.columns) then x part n l else 0
/-- What the rows w of weights and g of the safeguards hold of an oracle. -/
noncomputable def stocked (w g : Values) (q : List Shape × Kept) : Values :=
  held q.1.length (cutOff q M.cards (if q.2.stack = 0 then limbsIn q.2 q.1 M.cards run w else limbsIn q.2 q.1 8 (2 ^ 20) g))
theorem layout_stack : ∀ k ∈ layout, k.stack = 0 := forall_mem_map.2 (forall_mem_map.2 fun _ _ => rfl)
theorem guard_stack : guardLayout.stack = 1 := rfl
theorem bare_stock : ∀ q ∈ stock, ∀ y ∈ q.1, Bare (y.rows ++ y.columns) :=
  forall_mem_cons.2 ⟨fun y m => bare_declared y (mem_append_right _ m),
  fun _ m y u => bare_declared y (mem_append_left _ (mem_flatten.2 ⟨_, (of_mem_zip m).1, u⟩))⟩
theorem stock_at {q} (m : q ∈ (oracles.map (·.2)).zip layout) :
    ∃ i : ℕ, ∃ o ∈ oracles[i]?, o.2 = q.1 ∧ layout[i]? = some q.2 := by
  obtain ⟨i, e⟩ := getElem?_of_mem m; obtain ⟨a, c⟩ := getElem?_zip_eq_some.1 e
  obtain ⟨o, a, d⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans a); exact ⟨i, o, a, d, c⟩
theorem cutOff_eq (fit : Fit ∧ guardFits) {q y} {j : ℕ} (m : q ∈ stock) (h : q.1[j]? = some y) :
    0 < volume (y.rows ++ y.columns) ∧
    ∀ x n l, cutOff q M.cards x j n l = if n < volume (y.rows ++ y.columns) then x j n l else 0 := by
  suffices 0 < volume y.rows * volume y.columns ∧ volume y.rows = M.cards * q.2.tensors[j]!.rows by
    rw [Direct.volume_append]; exact this.imp_right fun e _ _ _ => by rw [cutOff, getElem!_def q.1, h, e, mul_assoc]
  rcases m with _ | ⟨_, m⟩
  · obtain ⟨⟨a, -⟩, ⟨c, -⟩, -⟩ := of_decide_eq_true fit.2
    have k x (m : x ∈ guardSpots) :
        0 < x.rows.prod * x.columns.prod ∧ x.rows.prod = M.cards * x.kept.tensors[x.number]!.rows := by
      obtain ⟨-, ⟨p, -⟩, ⟨r, -⟩, -⟩ := of_decide_eq_true (all_eq_true.1 a x (mem_append_left _ m))
      rw [← prod_append, show M.cards = 8 from c]
      exact ⟨prod_pos fun _ u => Nat.pos_of_ne_zero fun e => p (mem_append_left _ (e ▸ u)), r⟩
    rcases j with _ | _ | _ <;> cases h; exacts [k _ (.tail _ (.head _)), k _ (.head _)]
  · obtain ⟨i, o, a, d, c⟩ := stock_at m; obtain ⟨r, _, _, u⟩ := rows_cut fit.1 a (d ▸ h :) c
    exact ⟨(limbs_read fit.1 a (d ▸ h :) c u).1 ▸ KL.volume_pos _, r⟩
/-- **The commitments hold the function's tensors.** named is booked_named. -/
theorem stocked_reads (fit : Fit ∧ guardFits)
    (named : ∀ q ∈ booking, (q.1, q.2.1, q.2.2.map volume ++ [4]) ∈ weightNames kinds [])
    {q j x n gs} (m : q ∈ stock) (hx : q.1[j]? = some x) (w g) :
    ((x.name, n, gs) ∈ booking → x.rows ++ x.columns = gs.flatten ∧ q.2.stack = 0 ∧ ∀ η, InRange η → ∀ l < 4,
      weightsIn w n.layer n.key (gs.map (index · η) ++ [l]) = (stocked w g q [j, index gs.flatten η, l]).valMinAbs) ∧
    ((x.name, n, gs) ∈ guardBooking → x.rows ++ x.columns = gs.flatten ∧ q.2.stack = 1 ∧ n.kind = .guard ∧ ∀ η, InRange η →
      guardIn g n.layer n.key (gs.map (index · η)) = (stocked w g q [j, index gs.flatten η]).valMinAbs) := by
  have k {a b : F} (e : (a.valMinAbs : F) = b) : a.valMinAbs = b.valMinAbs := by rw [← e, ZMod.coe_valMinAbs]
  obtain ⟨pos, box⟩ := cutOff_eq fit m hx
  rcases m with _ | ⟨_, m⟩
  · refine ⟨fun b => absurd (names_apart _ b) ?_, fun b => ?_⟩
    · rcases j with _ | _ | _ <;> cases hx <;> simp [guardBooking]
    obtain ⟨u, rfl, v⟩ := booked_guard fit.2 hx b
    refine ⟨u, rfl, rfl, fun η r => k ((v g η r).trans ?_)⟩
    rw [stocked, held_first (List.getElem?_eq_some_iff.1 hx).1, box, if_pos (u ▸ index_lt r pos), if_neg nofun,
      limbsIn_zero, getElem!_def, hx]
  obtain ⟨i, o, a, d, c⟩ := stock_at m
  refine ⟨fun b => ?_, fun b => ?_⟩
  · obtain ⟨u, v⟩ := booked_limbs fit.1 a (d ▸ hx :) c b (named _ b); have z := layout_stack _ (of_mem_zip m).2
    refine ⟨u, z, fun η r l lt => k ((v w η r l lt).trans ?_)⟩
    rw [stocked, held_units.1, box, if_pos (u ▸ index_lt r pos), if_pos z, d]
  · obtain ⟨y, u, v, -⟩ := mem_declared.1 ⟨x, mem_flatten.2 ⟨_, (of_mem_zip m).1, mem_of_getElem? hx⟩, rfl, rfl⟩
    exact absurd v (names_apart _ u _ b)
end Readable.Bfloat
