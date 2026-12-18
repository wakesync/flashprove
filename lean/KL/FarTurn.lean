-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarTurn.lean: scores, clients and bit checks of the far ends, side by side with those of one long slot. -/
import KL.FarTwin
namespace KL.Far.Whole
open Finset Function Spec Ends
open Model (planes rowTables sum_one at_iff all_at lay)
variable {X : Whole} {P : Plan} {W V : World} {e e' : Env} {f k j : ℕ} {a b : Ex}
local notation "T" => lone X k
local notation:50 a " ≋ " b:51 => Same X W V f k 40 0 a b
/-- The world as the request of chunks from f on sees it. -/
def view (X : Whole) (W : World) (f : ℕ) : World := fun n l => let at' (d : ℕ) := let t := l.getD (d + 2) 0; l.take d ++ X.cardAt f t :: X.slotAt f t :: t % X.B.rows :: l.drop (d + 3)
  let turn (d : ℕ) := let t := l.getD (d + 2) 0; W (Model.cell n.key (X.placeOf f t / X.piece)) (l.take d ++ X.cardAt f t :: X.placeOf f t % X.piece :: l.drop (d + 3))
  if n.kind = .cell then if n.key ∈ rowTables then W n (at' 1) else if n.key = "safeguard/steps" then W n (at' 0) else if n.key = "score" then X.scored W f (l.getD 3 0) (l.headD 0)
    else if n.key = "noise" then turn 1 else if n.key = "noise#stored" then turn 0 else W n l
  else if n = ⟨.own, 0, "number"⟩ then (if l.headD 0 = 0 then W n [X.holder f] else 0) else if n.kind = .data ∧ n.key = "ends/back" then (if l.getD 1 0 = l.headD 0 - n.layer then 1 else 0)
  else if n.kind = .data ∧ n.key = "ends/inside" then (if n.layer ≤ l.headD 0 then 1 else 0) else W n l
theorem Laid.sees (A : Laid X P W) (f k) : Sees X W (X.view W f) f k := by
  refine ⟨⟨fun n l => ?_, fun q m => ?_⟩, by simp [view], fun key m i x y t l _ => funext fun p => by simp [planes, view, m], by simp [view, rowTables], fun l => funext fun p => by simp [planes, view, rowTables],
    by simp [planes, view, rowTables], fun x y t v _ => ⟨funext fun p => by simp [planes, view, rowTables], by simp [view, rowTables]⟩, by simp [view], fun key h => funext fun l => by simp [view, h]⟩
  · simp only [view, scored, planes]; split_ifs <;> first | exact A.data.1 .. | simp [prime_val]
  rcases List.mem_append.1 m with m | m
  · have z : q.1.kind = .data ∧ q.1.key ≠ "ends/back" ∧ q.1.key ≠ "ends/inside" := by
      rcases List.mem_append.1 m with m | m
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; simp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> simp
    intro l hl; rw [← A.known.data q (List.mem_append_left _ m) l hl, view]; simp only [z, reduceCtorEq, if_false, and_false]; rw [if_neg (by rintro g; simp [g] at z)]
  simp only [show (X.lone k).crossing = [] from crossing_nil, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> simp [view]
theorem holder_inj (A : Run X P W V f k) (c s) : X.holder (X.B.request P c s) = X.holder f ↔ X.B.request P c s = f := by
  refine ⟨fun h => ?_, congrArg _⟩
  have o := (A.run f (by have := A.room; omega)).2 (by have := A.room; omega)
  unfold holder at h; split_ifs at h with p; · exact h
  simp only [Seats.request, Seats.owner, show X.B.packed = X.packed from rfl, p, Bool.false_eq_true, if_false] at h o ⊢
  rw [Nat.mul_div_cancel _ A.seats.2.2.2.2.1] at h; rw [h, o]
namespace Run
variable (A : Run X P W V f k)
include A
theorem totals {W' holder key} (B : Laid X P W') (N : ∀ i, W' ⟨.own, 0, holder⟩ [i] = if i = X.holder f then 1 else 0) (he : Ok e) (F : ℕ → ℤ)
    (h : ∀ x, Ok x → (∀ v, Still v → x v = e v) → X.B.request P (x X.S.card) (x X.S.slot) = f → a.val W' x = F (X.B.part P (x X.S.card) (x X.S.slot))) :
    (X.totals holder key a).val W' e = ∑ i ∈ range k, F i - W' ⟨.own, 0, key⟩ [] := by
  obtain ⟨⟨c0, s0, -⟩, -, r0, -⟩ := A.seat (t := 0) (Nat.mul_pos A.room.1.1 A.seats.rows_pos)
  have lt := (B.chunk ((he.update (v := X.S.card) (Nat.le_sub_one_of_lt c0)).update (v := X.S.slot) (Nat.le_sub_one_of_lt s0))).1
  rw [Whole.totals, Ex.val_sub, ← A.inSlots, Ex.val_sum X.client, sum_one (v := X.client) (d := X.holder f) (g := fun _ => W' ⟨.own, 0, key⟩ []) (Nat.le_sub_one_of_lt (by simpa [r0] using lt)) (by simp [N])]
  refine congrArg (· - _) (sum_congr (by simp [Model.size_eq c0, sizes (k := 0)]) fun c hc => sum_congr (by simp [Model.size_eq s0, sizes (k := 0)]) fun s hs => ?_)
  have hc := mem_range.1 hc; have hs := mem_range.1 hs
  have g := (he.update (v := X.S.card) (Nat.le_sub_one_of_lt hc)).update (v := X.S.slot) (Nat.le_sub_one_of_lt hs)
  obtain ⟨l, p⟩ := B.chunk g
  rw [List.foldr_nil, p, N]; simp only [update_self, Nemotron.update_other (u := X.S.card) (v := X.S.slot) (by simp), holder_inj A] at l ⊢
  split_ifs with z; swap; · exact zero_mul _
  rw [one_mul, h _ ((g.update (Nat.le_sub_one_of_lt l)).update (Nat.le_sub_one_of_lt (A.seats.part_lt A.admits hc hs))) (fun v s => ?_) (by simpa using z)]; · simp
  simp [Still] at s
  rw [Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega)]
theorem summed (N : ∀ i, W ⟨.own, 0, "number"⟩ [i] = if i = X.holder f then 1 else 0) {key} (hk : key ≠ "number") (h : a ≋ b) (he : Ok e) :
    (X.totals "number" key (.sum X.S.row b)).val W e = ((T).told 0 key [] a (.sum (T).row)).val V e := by
  rw [A.loneTold he, N, if_pos rfl, one_mul, Ex.val_sub, Ex.val_leaf, A.own.2 _ hk, Ex.val_sum, show (T).row.top + 1 = k * X.B.rows from (Model.size_eq ((A.lt he 40).trans_eq sizes.2.2.2.symm)).trans sizes.2.2.2, ← sum_rows]
  refine A.totals A.toLaid N he _ fun x o still r => sum_congr (by simp [Model.size_eq A.seats.rows_pos, sizes (k := 0)]) fun t ht => ?_
  obtain ⟨y0, y1, y2, y3⟩ := A.row ⟨(A.spot o 0).1, (A.spot o 0).2.1, mem_range.1 ht⟩ r
  refine (h _ _ ⟨he.update (Nat.le_sub_one_of_lt (y0.trans_eq sizes.2.2.2.symm)), o.update (Nat.le_sub_one_of_lt (mem_range.1 ht)), fun v s => ?_, by simpa using y1, by simpa using y2, (update_self ..).trans (by simpa using y3)⟩).symm
  have := still v s; simp [Still] at s
  rwa [Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega)]
theorem gathered {b : ℕ → Ex} (h : ∀ j e e', X.Turn f k j e e' → a.val V e = (b j).val W e') : a ≋ X.gathered b := fun e e' o => by
  obtain ⟨c, s, r⟩ := o.at0; have p := A.place (A.lt o.ok 40); have l := Nat.mod_lt (X.placeOf f (e (T).row)) A.ok.2.2.2.2.1
  rw [h _ e (update e' X.line _) ⟨o.ok, o.ok'.update (Nat.le_sub_one_of_lt l), fun v m => by rw [← o.still v m]; simp [Still] at m; rw [Nemotron.update_other (by simp; omega)], by simpa using c, rfl, update_self ..⟩,
    Whole.gathered, Ex.val_upTo, sum_eq_single_of_mem _ (mem_range.2 p.2.2) fun j _ n => (Ex.val_sum ..).trans (sum_eq_zero fun i m => ?_)]
  · refine (sum_one (v := X.line) (g := fun i => (b _).val W (update e' X.line i)) (Nat.le_sub_one_of_lt l) fun i m => ?_).symm
    have : X.placeOf f (e (T).row) / X.piece * X.piece + i = X.placeOf f (e (T).row) ↔ i = X.placeOf f (e (T).row) % X.piece := by have := Nat.div_add_mod' (X.placeOf f (e (T).row)) X.piece; omega
    simp [s, r, Model.size_eq A.seats.rows_pos, sizes (k := 0), mul_comm X.B.rows, ← placeOf.eq_1, this]
  have : j * X.piece + i ≠ X.placeOf f (e (T).row) := fun g => n (by
    rw [← g, mul_comm, Nat.mul_add_div A.ok.2.2.2.2.1, Nat.div_eq_of_lt (show i < X.piece by have := mem_range.1 m; simp only at this; omega)]; rfl)
  simp [s, r, Model.size_eq A.seats.rows_pos, sizes (k := 0), mul_comm X.B.rows, ← placeOf.eq_1, this]
theorem padded : ((T).pad 0 ≋ X.pads.number 0 12) ∧ ((T).sign 0 3 ≋ X.pads.plane 12) := by
  constructor <;> intro e e' o <;> obtain ⟨c, s, r⟩ := o.at0 <;> have z := A.score (e (T).card) (e ((T).its 0)) _ (A.lt o.ok 40) <;>
    simp only [Cell.val_number, Cell.val_plane, Model.bits_eq, vals_cons, vals_nil, Ix.val_one, lone_eq, c, s, r]
  exacts [spell_congr fun i h => by rw [z _ (by omega), scored, if_neg (by omega), if_pos (by omega)]; congr 1; omega, z _ (by omega)]
theorem shares (N : ∀ i, W ⟨.own, 0, "number"⟩ [i] = if i = X.holder f then 1 else 0) (he : Ok e) : X.totalRules.zero.map (·.val W e) =
    [(T).told 0 "G" [] ((T).near 0 + (T).pad 0) (.sum (T).row), (T).told 0 "K" [] ((T).sign 0 1 + (T).sign 0 3) (.sum (T).row)].map (·.val V e) :=
  congrArg₂ (· :: [·]) (A.summed N (by simp) (.add (A.gathered fun _ _ _ o => (A.scores o).1.1) A.padded.1) he) (A.summed N (by simp) (.add (A.gathered fun _ _ _ o => (A.scores o).2.1 1 (by omega)) A.padded.2) he)
theorem unveil {W'} (B : Laid X P W') (same : ∀ n, n.kind ≠ .own → W' n = W n) (N : ∀ i, W' ⟨.own, 0, "reveal"⟩ [i] = if i = X.holder f then 1 else 0) (he : Ok e) : X.unveilRule.zero.map (·.val W' e) =
    [∑ b ∈ range X.S.flags, 2 ^ b * planes V (Model.cell "safeguard/verdict") [0, 0, 0, b] X.ends.verdictBits - W' ⟨.own, 0, "verdict"⟩ []] := by
  refine congrArg ([·]) ((A.totals B N he (fun i => if i = 0 then ∑ b ∈ range X.S.flags, 2 ^ b * planes V (Model.cell "safeguard/verdict") [0, 0, 0, b] X.ends.verdictBits else 0) fun x o _ r => ?_).trans (by rw [sum_ite_eq', if_pos (mem_range.2 A.room.1.1)]))
  obtain ⟨c, s, -⟩ : x X.S.card < _ ∧ x X.S.slot < _ ∧ _ := A.spot o 0
  obtain ⟨y0, y1, y2, -⟩ := A.row ⟨c, s, A.seats.rows_pos⟩ r
  simp only [Ex.val_mul, datum, Ex.val_leaf, Nemotron.vals_each, List.map, (B.pairs ⟨c, s⟩ ⟨c, s⟩).2.2, Ex.val_total, List.map_map, comp_def, sum_map_range]
  split_ifs with z; swap; · exact zero_mul _
  rw [z, zero_mul, zero_add] at y0 y1 y2
  simp only [A.tables "safeguard/verdict" (by simp [rowTables]) _ _ _ _ _ y0, ← y1, ← y2]; simp [planes, same]
theorem closing : (T).closing ≋ X.S.closing := by alike
theorem under (q : X.ends.ranked) : (T).under ≋ X.S.underFives := fun e e' o => by
  have l {e} (h : Ok e) : e (T).word < (T).lines := Nat.lt_of_le_sub_one (by obtain ⟨⟨-, -, -, -, -, a, -⟩, -, ⟨b, c, -⟩, -⟩ := A.fine; unfold Model.lines; positivity) (h _)
  rw [Model.under_val A.fine (l o.ok), ← o.still _ (by simp [Still])]; exact (Model.underFives_val (S := X.S) A.ok.1.cuts.2 o.ok' (Model.ranked_is q).2.2).symm
/-- A turn's rules and those of the long slot's one turn, but for the totals. -/
theorem turn (hj : j < X.turns) (o : X.Turn f k j e e') : let z := (T).scoring 0 ((T).noiseValue 0 - X.tied k)
    (z.take 3 ++ z.drop 5).map (·.val V e) = (X.turnRules j).zero.map (·.val W e') ∧ ((T).turnGuard 0 100).zero.map (·.val V e) = (X.turnGuard j).zero.map (·.val W e') := by
  obtain ⟨⟨s1, s2, s3, s4⟩, s5, s6, s7⟩ := A.scores o
  have cl : (T).closing ≋ X.S.closing := by alike
  have at' {a b} (h : a ≋ b) (e e') (l : X.Link f k 40 0 e e') (_ : X.Turn f k j e e') : ((T).picked 0 a).val V e = b.val W e' := (lonePicked l.ok a).trans (h e e' l)
  refine ⟨?_, ?_⟩
  · simp only [show (T).scoring 0 _ = [_, _, _, _, _, _, _, _, _, _] from rfl, turnRules, tells, List.take, List.drop, List.cons_append, List.nil_append, List.map, List.cons.injEq, and_true]
    exact ⟨by simp only [Ex.val_mul, Ex.val_sub, Ex.val_add, s1, s2, s5 2 (by omega)]; rfl, by simp only [Ex.val_mul, Ex.val_add, s2, s5 1 (by omega), s5 2 (by omega)], by simp only [Ex.val_sub, s7, Cell.val_number, s6],
      A.told hj o [] (.inl rfl) (by simp) (at' (.sub A.spelt.1 (by alike))), A.told hj o [] (.inl rfl) (by simp) (at' (.sub A.spelt.2 (.mul cl A.spelt.2))),
      A.told hj o [] (.inl rfl) (by simp) fun _ _ _ o => by simp only [Ex.val_add, (A.scores o).2.1 0 (by omega), (A.scores o).2.1 1 (by omega)], A.told hj o [] (.inl rfl) (by simp) fun _ _ _ o => (A.scores o).2.1 2 (by omega),
      A.told hj o [X.S.word] (.inr rfl) (by simp) fun _ _ l o => by
        rw [Ex.val_sub, Ex.val_sub, (A.scores o).2.2.2]; unfold tied ranking; dsimp only; split_ifs; exacts [by rw [Ex.val_add, Ex.val_add, (A.scores o).1.2.2.1, A.allClear.mul (A.under ‹_›) _ _ l], by rw [(A.scores o).1.2.2.1]]⟩
  simp only [Model.turnGuard, turnGuard, List.map, List.cons.injEq, and_true]
  exact ⟨by rw [Ex.val_mul, Ex.val_mul, Ex.val_add, s1, s4, add_zero, A.picked hj o A.allClear], by rw [Ex.val_sub, Ex.val_sub, Ex.val_add, Ex.val_add, s5 0 (by omega), s5 1 (by omega), A.picked hj o (b := X.S.judged) (by alike)],
    A.told hj o [] (.inl rfl) (by simp) (at' (by alike))⟩
end Run
end KL.Far.Whole
