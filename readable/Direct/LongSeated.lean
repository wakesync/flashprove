-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Requests that lie on all cards. -/
import Direct.LongFit
import Direct.Twins.Spread
import Direct.HeadRules
import Direct.SafeguardLay
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Long Function
open Finset hiding card
theorem sumOn_at {A : Axes} {f : Place → F} {η k c} (n : A.Nodup) (r : InRange η) (lt : k < Readable.volume A)
    (h : ∀ ξ, InRange ξ → (∀ a ∉ A, ξ a = η a) → f ξ = if index A ξ = k then c else 0) : sumOn A f η = c := by
  rw [sumOn_index (g := fun i => if i = k then c else 0) n r h]; simp [lt]
theorem newName_off {A B : Axes} {a} (h : a ∉ A) : newName A B a = a := by
  rw [newName, List.lookup_eq_none_iff.2 fun q u => by simpa using fun k : a = q.1 => h (k ▸ (List.of_mem_zip u).1)]; rfl
theorem map_earlier {A : Axes} (n : A.Nodup) (f : Axis → Axis) : A.map (newName A (A.map f)) = A.map f := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    obtain ⟨k, n⟩ := List.nodup_cons.1 n
    rw [List.map_cons, List.map_cons, ← ih n]; congr 1; · simp [newName]
    exact List.map_congr_left fun b m => by simp [newName, List.lookup_cons, beq_false_of_ne (show b ≠ a from fun e => k (e ▸ m)), ih n]
/-- A request lies on all cards. -/
class OnCards [M : Outline] (E : Ends.Model) [X : EndsFit E] : Prop where
  (cardAxes : X.cardAxes = []) (rowAxes : X.rowAxes = card :: position) (flat : E.packed = false) (shut : M.terms.shut = 0)
  (whole : Readable.volume M.spanAxes = M.spans) (spans : 0 < M.spans)
  earlier : Names (earlierAxes position) (scratch.extract 1 8)
instance [M : Model] {S P n} [T : LongSuits S P n] : OnCards (spreadEnds S P n) :=
  ⟨rfl, rfl, rfl, T.shut, (congrArg _ T.spanAxes).trans T.whole, T.eight.spans, T.position_long ▸ Names.wider (x := .of_eq
    (l := ["earlier_high", "earlier_in_chunk", "earlier_quarter0", "earlier_quarter1", "earlier_pos"])
    (by simp only [earlierAxes, cardSpans, Model.pos, axis, List.map, List.cons_append, List.nil_append]; decide +kernel)
    (List.forall_mem_map.2 fun _ _ => ⟨rfl, rfl⟩))⟩
section
variable [Setting] [M : Outline] {E : Ends.Model} [X : EndsFit E] [T : OnCards E] {x : Both} {D : Dict} {a : Tensor.V} {g : Env → ℤ} {η ξ ζ : Place} {e : Env} {A : Axes}
abbrev besides (E : Ends.Model) (D : Dict) : Dict := D ++ [(E.slot, [slot]), (E.card, [])]
omit [Setting] in
include T in
theorem OnCards.positions : positions = 32 * M.spans := by rw [Model.positions, position, volume_append, T.whole]; exact mul_comm ..
omit [Setting] in
theorem OnCards.rows : Readable.volume (card :: position) = E.rows :=
  (T.rowAxes ▸ X.rowListed.size (E.row, X.rowAxes) (by simp)).trans (Nat.sub_add_cancel X.rows)
omit [Setting] in
theorem rows_first : (D ++ rowDict E).Perm ((E.row, card :: position) :: besides E D) := by
  rw [rowDict, T.cardAxes, T.rowAxes]; show (D ++ ([_, _] ++ [_])).Perm _
  rw [← List.append_assoc]; exact List.perm_append_comm
/-- Indices that differ at most in the row and on axes that a seating sums over. -/
def Near (E : Ends.Model) (D : Dict) (η ξ : Place) : Prop := InRange ξ ∧ ∀ a ∈ (besides E D).axes, ξ a = η a
omit [Setting] in
theorem Near.step (c : Dict.Clear (D ++ rowDict E)) (h : Near E D η ξ) (r : InRange ζ) (u : ∀ a ∉ A, ζ a = ξ a)
    (s : ∀ a ∈ A, a ∈ card :: position ∨ stem a.name ∈ scratch.map stem) : Near E D η ζ := ⟨r, fun a m => (u a fun k => (s a k).elim
  (fun y => (List.nodup_append.1 (c.1.reorder rows_first.symm).nodup).2.2 a y a m rfl)
  (c.2 a ((rows_first.flatMap_right _).symm.subset (List.mem_append_right _ m)))).trans (h.2 a m)⟩
theorem Near.val (c : Dict.Clear (D ++ rowDict E)) (h : Near E D η ξ) (m : Match (D ++ rowDict E) η e) (v : Is x (D ++ rowDict E) a g) :
    a.val x.θ ξ = g (update e E.row (32 * M.spans * ξ card + index position ξ)) := by
  have m' : Match (besides E D) ξ e := ⟨h.1, m.ok, fun q y => have z := m.same q (rows_first.symm.subset (.tail _ y))
    ⟨z.1.trans (index_congr fun a k => (h.2 a (List.mem_flatMap.2 ⟨q, y, k⟩)).symm), z.2⟩⟩
  rw [v.2 _ _ ((m'.cons (c.1.reorder rows_first.symm) h.1 fun _ _ => rfl).mono rows_first.subset), index, ← positions, T.positions]
omit [Setting] in
theorem Match.spread (m : Match (D ++ rowDict E) η e) : e E.row = 32 * M.spans * η card + index position η ∧ index position η < 32 * M.spans := by
  have p := T.positions; have := T.spans
  rw [m.get (rows_first.symm.subset (.head _)), index, ← p]; exact ⟨rfl, index_lt m.range (by rw [← positions]; omega)⟩
omit [Setting] M X T in
theorem Names.scratch {l} [N : Names A l] {p : Axis → Prop} (h : ∀ s ∈ l.map stem, s ∈ scratch.map stem := by decide +kernel) :
    ∀ a ∈ A, p a ∨ stem a.name ∈ scratch.map stem := fun _ m => .inr (h _ (N.sub.subset (List.mem_map_of_mem m)))
omit M X T in
theorem InRange.renamed {B} (r : InRange ξ) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) : InRange (ξ ∘ Readable.newName A B) :=
  fun w z => size_newName s w ▸ r _ (size_newName s w ▸ z)
/-- On the card. -/
theorem makes_along {lag} : Makes (backInSlot.V id a lag) fun b => ∀ x D g, Dict.Clear (D ++ rowDict E) → Is x (D ++ rowDict E) a g →
    b.Good ∧ ∀ η e, Match (D ++ rowDict E) η e → b.val x.θ η = if lag ≤ index position η then g (update e E.row (e E.row - lag)) else 0 := by
  have := X.spans; have N : Names position _ := (inferInstance : Names (M.spanAxes ++ [Model.pos]) _); have K := T.earlier
  have size : ∀ q ∈ position.zip (earlierAxes position), q.1.size = q.2.size := fun q m => by
    rw [earlierAxes, ← List.map_prod_left_eq_zip] at m; obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; rfl
  refine (makes_mapOf Names.bare (by simp [positions, axis])).bind fun pick s => (makes_marking Names.bare).bind fun y t => .pure fun x D g c v => ?_
  have H := (((s.2 x.θ).mul (t.2 x.θ)).mul (v.has.rename Names.bare K.bare size)).summed (Names.nodup (axis "lag1" 1 :: earlierAxes position)) Names.bare
  refine ⟨H.1, fun η e m => (H.2 η m.range).trans ?_⟩
  obtain ⟨row, lt⟩ := m.spread; have vol := T.positions
  have ix ξ := index_map (A := position) (η := ξ) _ fun w _ => size_newName size w
  rw [earlierAxes, map_earlier (Names.nodup _), ← earlierAxes] at ix
  refine sumOn_at (k := index position η - lag) (Names.nodup _) m.range (by rw [volume_cons, (ix η).2, ← positions]; simp [axis]; omega) fun ξ r u => ?_
  have far := Names.disjoint (card :: position) (axis "lag1" 1 :: earlierAxes position)
  have z : ξ (axis "lag1" 1) = 0 := Nat.lt_one_iff.1 (r _ Nat.one_pos)
  rw [(Near.step c (Near.step c ⟨m.range, fun _ _ => rfl⟩ r u Names.scratch) (r.renamed size) (fun a k => congrArg ξ (newName_off k))
    fun a k => .inl (.tail _ k)).val c m v, ← (ix ξ).1, comp, newName_off (List.nodup_cons.1 (Names.nodup (card :: position))).1, u _ (far _ (.head _))]
  simp only [index_append, index, z, index_congr fun a k => u a (far a (.tail _ k)), vol, row]
  by_cases h : lag ≤ index position η <;> simp [h, lt, axis, Nat.add_sub_assoc]
  split_ifs with k; exacts [by rw [k], rfl]
/-- What the seating is. -/
structure SpreadOn (E : Ends.Model) [EndsFit E] (Q : Seating.V) : Prop where
  (axes : Q.names = [] ∧ Q.rows = card :: position ∧ Q.apart = [] ∧ Q.parts = 1) (seated : ∀ L, Seated E Q L)
  telling : ∀ θ, Has Q.telling θ fun η => if η card = 0 then 1 else 0
  received : ∀ t s names told, Q.received t s names told = ∑ c ∈ range M.cards, told c 0
theorem makes_spread : Makes spread.V (SpreadOn E) := by
  have p : position = M.spanAxes ++ [Model.pos] := rfl; have pos := T.spans; have := X.spans
  have N : Names position _ := (inferInstance : Names (M.spanAxes ++ [Model.pos]) _)
  refine (makes_knownOn Names.bare).bind fun one h => .pure ⟨⟨rfl, rfl, rfl, rfl⟩, fun L => ?_, h.2, fun _ _ _ _ => rfl⟩
  have first (a s j) : E.toBatch.first L a s j = 0 := if_neg (by simp [T.flat])
  have d (e) : depth E L e = e E.row := by simp [depth, Batch.start, first]
  have start {η e} (m : Match (rowDict E) η e) : e E.row = 0 ↔ η card = 0 ∧ index position η = 0 := by simp [(m.spread (D := [])).1, pos.ne']
  refine ⟨T.rows, fun {y k x} z s => .of ((h.2 _).mul (s.2 _)) fun η e m => ?_,
    (makes_marking Names.bare).bind fun y s => .pure fun x => (Is.ofNat.sub (.of ((h.2 _).mul (s.2 _)) (g := fun e =>
      if e E.row = 0 ∧ E.start.isSome then 1 else 0) fun η e m => ?_)).congr fun _ _ _ => by rw [d]; split <;> rfl,
    fun a lag => (makes_along (T := T)).bind fun along H => ?_, fun a => .pure fun x D g c v => ?_⟩
  · obtain rfl : k = 0 := z.elim id (·.trans ((congrArg (·.shut) X.terms).trans T.shut))
    simp [d, start m, ite_and]; split <;> simp
  · simp only [start m, show E.start = M.terms.start from congrArg (·.start) X.terms]; simp [ite_and]; split_ifs <;> simp
  swap
  · refine (((v.mono rows_first.subset).sum _ (c.1.reorder rows_first.symm)).mono fun _ k => rows_first.symm.subset (.tail _ k)).congr fun _ _ _ => ?_
    simp [Fellow, first, Nat.sub_add_cancel (Agrees.rows (E := E))]
  split
  · subst lag; exact .pure fun x D g c v => ⟨(H x D g c v).1, fun η e m => by simpa using (H x D g c v).2 η e m⟩
  let early := axis "earlier_pos" 32; let before := cardAxis "card_before"; let fst := axis "first1" 1; let lst := axis "last1" 1
  refine Makes.require.bind fun _ le => (makes_mapOf Names.bare rfl).bind fun u hu => (makes_marking Names.bare).bind fun w hw =>
    (makes_marking (A := [fst, Model.pos, lst, early]) Names.bare).bind fun y hy => (makes_mapOf Names.bare rfl).bind fun z hz => .pure fun x D g c v => ?_
  have le : lag ≤ 32 := of_decide_eq_true le
  have size : ∀ q ∈ [card, Model.pos].zip [before, early], q.1.size = q.2.size := by simp; exact ⟨rfl, rfl⟩
  refine .of ((Has.self (H x D g c v).1).add (((hz.2 _).mul (((hy.2 _).mul (((hw.2 _).mul (((((hu.2 _).mul v.has).summed (Names.nodup _) Names.bare)).rename
    Names.bare Names.bare size)).summed (Names.nodup [before]) Names.bare)).summed (Names.nodup [lst, early]) Names.bare)).summed (Names.nodup [fst]) Names.bare))
    fun η e m => ?_
  let G (j) : F := g (update e E.row j)
  have one {s} {ξ : Place} (r : InRange ξ) : ξ (axis s 1) = 0 := Nat.lt_one_iff.1 (r _ Nat.one_pos)
  have cut (ξ : Place) : index position ξ = 32 * index M.spanAxes ξ + ξ Model.pos := by rw [p, index_append]; simp [Model.pos, axis]
  have v1 ξ (k : Near E D η ξ) : sumOn M.spanAxes (fun ξ => (if index M.spanAxes ξ = [M.spans - 1].getD (index [lst] ξ) 0 then 1 else 0) * a.val x.θ ξ) ξ =
      G (32 * M.spans * ξ card + (32 * (M.spans - 1) + ξ Model.pos)) :=
    sumOn_at (k := M.spans - 1) (Names.nodup _) k.1 (by rw [T.whole]; omega) fun ζ r u => by
      have far := Names.disjoint [card, Model.pos] M.spanAxes
      rw [(k.step c r u fun a k => .inl (by simp [p, k])).val c m v, cut, u _ (far _ (by simp)), u _ (far _ (by simp)), index_one, one r]
      split <;> simp_all [G]
  have ne : Model.pos ≠ card := fun k => Names.disjoint [Model.pos] [card] (by decide +kernel) _ (.head _) (by simp [k])
  have cards {s} {ξ : Place} (r : InRange ξ) : ξ (cardAxis s) < 8 := X.cards ▸ r _ (show 0 < M.cards by rw [X.cards]; decide)
  have lanes {s} {ξ : Place} (r : InRange ξ) : ξ (axis s 32) < 32 := r _ (show 0 < 32 by decide)
  rw [(H x D g c v).2 η e m, sumOn_at (A := [fst]) (k := 0) (c := if η card ≠ 0 ∧ index position η < lag then G (e E.row - lag) else 0) (by simp) m.range Nat.one_pos
    fun ξ r u => ?_]
  · obtain ⟨row, lt⟩ := m.spread; rw [d]
    have : η card ≠ 0 → 32 ≤ e E.row := fun k => by have := Nat.mul_le_mul (Nat.mul_le_mul_left 32 pos) (Nat.pos_of_ne_zero k); omega
    by_cases k : η card = 0 <;> simp only [k, mul_zero, zero_add, ne_eq, not_true, not_false_iff, false_and, true_and, if_false, true_imp_iff] at row this ⊢
    · simp [row]
    · rw [if_pos (le.trans this)]; by_cases j : lag ≤ index position η <;> simp [j, G, not_le.1, not_lt.2]
  have k := Near.step c ⟨m.range, fun _ _ => rfl⟩ r u Names.scratch
  have far := Names.disjoint (card :: position) [fst]
  rw [m.spread.1, ← u _ (far _ (.head _)), ← index_congr fun a k => u a (far a (.tail _ k)), cut, index_one, one r, if_pos rfl,
    sumOn_at (A := [lst, early]) (k := (32 + ξ Model.pos - lag) % 32) (c := if ξ card ≠ 0 ∧ ξ Model.pos < lag then G (32 * M.spans * ξ card + ξ Model.pos - lag) else 0)
      (Names.nodup _) r (Nat.mod_lt _ (by decide)) fun ζ s u => ?_]
  · by_cases j : index M.spanAxes ξ = 0 <;> simp [j]; omega
  replace k := k.step c s u Names.scratch
  have far := Names.disjoint [card, Model.pos] [lst, early]
  rw [← u _ (far card (by simp)), ← u _ (far Model.pos (by simp)), sumOn_at (A := [before]) (k := ζ card - 1)
    (c := if ζ card = 0 then 0 else G (32 * M.spans * (ζ card - 1) + (32 * (M.spans - 1) + ζ early))) (by simp) s
    (by have := cards (s := "card") s; show _ < M.cards * 1; rw [X.cards]; exact (Nat.sub_le ..).trans_lt this) fun ω t u => ?_]
  · have a : ζ early < 32 := lanes s
    have b : ζ Model.pos < 32 := lanes s
    have i : index [fst, Model.pos, lst, early] ζ = 32 * ζ Model.pos + ζ early := by simp [index, one s, fst, lst, early, Model.pos]; simp [axis]
    have j : index [lst, early] ζ = ζ early := by simp [index, one s, lst]
    rw [i, j, Nat.mul_add_div (by decide), Nat.mul_add_mod, Nat.div_eq_of_lt a, Nat.mod_eq_of_lt a]
    obtain o | ⟨o, o'⟩ : ζ card = 0 ∨ ∃ o, ζ card = o + 1 := by cases ζ card <;> simp
    · simp [o]
    simp only [o', decide_eq_true_eq, ne_eq, Nat.succ_ne_zero, not_false_iff, true_and, if_false, Nat.add_sub_cancel, mul_add, mul_one]
    split_ifs <;> first | omega | (rw [one_mul]; congr 1; omega) | simp
  have far := Names.disjoint [card, early] [before]
  have a : ω before < 8 := cards t
  rw [v1 _ ((k.step c t u Names.scratch).step c (t.renamed size) (fun a k => congrArg ω (newName_off k)) fun a k => .inl (by simp [p] at k ⊢; tauto)),
    ← u _ (far card (by simp)), ← u _ (far early (by simp))]
  have i : index [card, cardAxis "card_before"] ω = 8 * ω card + ω before := by simp [index, before, cardAxis, X.cards]
  simp only [i, show Outline.cards = 8 from X.cards, index_one, comp, newName, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, beq_false_of_ne ne,
    Option.getD_some, decide_eq_true_eq]
  split_ifs <;> first | omega | simp [*]
end
abbrev Spreads [Setting] [Model] (S P n) [LongSuits S P n] (Q : Seating.V) : Prop := SpreadOn (spreadEnds S P n) Q
end Readable.Direct
