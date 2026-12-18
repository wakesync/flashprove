-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A layer's terms on tables. -/
import Chain.LinkMath
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset hiding card
open Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
variable {A A' : Axes} {u : Place → 𝔽}
theorem sumOn_two (n : (A ++ A').Nodup) {v : ℕ → ℕ → 𝔽} (e : ∀ ξ, InRange ξ → u ξ = v (index A ξ) (index A' ξ)) :
    sumOn (A ++ A') u 0 = ∑ i ∈ range (volume A), ∑ j ∈ range (volume A'), v i j := by
  obtain ⟨a, b, c⟩ := List.nodup_append.1 n
  exact sumOn_append.trans (sumOn_index a .zero fun ξ r _ => sumOn_index b r fun ξ' r' k => by
    rw [e _ r', index_congr (A := A) fun x m => k x (c x m x · rfl)])
theorem product_at : ∀ (l m : List ℕ) {i j}, i < l.length → j < m.length → (l ×ˢ m)[m.length * i + j]? = some (l[i]!, m[j]!)
  | _ :: _, m, 0, j, _, h => by simp [List.product_cons, List.getElem?_append_left, h]
  | _ :: l, m, i + 1, j, k, h => by
    rw [List.product_cons, List.getElem?_append_right (by simp [mul_add]; omega), List.length_map, show _ - _ = m.length * i + j by simp [mul_add]; omega,
      product_at l m (by simpa using k) h]; rfl
variable [Setting]
theorem sumOn_three (n : (A ++ A' ++ coordinates).Nodup) {v : ℕ → ℕ → List ℕ → 𝔽} (e : ∀ ξ, InRange ξ → u ξ = v (index A ξ) (index A' ξ) (coordinates.map ξ)) :
    sumOn (A ++ A' ++ coordinates) u 0 = ∑ i ∈ range (volume A), ∑ j ∈ range (volume A'), ∑ c ∈ coordSet, v i j c := by
  obtain ⟨a, b, c⟩ := List.nodup_append.1 n
  refine sumOn_append.trans (sumOn_two a fun ξ r => ?_)
  rw [← overAll_box, overAll_sizes (η := ξ) b]
  exact sumOn_congr r fun ξ' r' k => by rw [e _ r', index_congr (A := A) fun x m => k x (c x (by simp [m]) x · rfl),
    index_congr (A := A') fun x m => k x (c x (by simp [m]) x · rfl)]
abbrev whole (a : Tensor.V) : List TermV := (Tensor.summed.V a a.axes).terms
/-- The sum of all entries. -/
def SumsTo (a : Tensor.V) (x : Rider) : Prop := (∀ t ∈ whole a, t.Good) ∧ ∀ θ, owed θ (whole a) = x θ
theorem sums_of {a x} {v : _ → _} (h : ∀ θ, Has a θ (v θ)) (n : A.Nodup) (m : ∀ y, y ∈ a.axes ↔ y ∈ A) (e : ∀ θ, sumOn A (v θ) 0 = x θ) : SumsTo a x := by
  have p := (h 0).1.axes; have k θ := (h θ).summed p.1 p.2.1
  refine ⟨(k 0).1.terms, fun θ => ?_⟩
  rw [← e, ← sumOn_same p.1 n m, ← (k θ).2 _ .zero, Tensor.V.val, List.eq_nil_iff_forall_not_mem.2 fun _ z => and_not_self ((mem_summed p.2.1).1 z)]; rfl
theorem Laid.run {t : Grid.V} {w first n θ} (h : Laid t A w) (p : Proper A) (le : first + n ≤ w) :
    Has (Grid.number.V t (List.range' first n)) θ fun η => numberOn (t.at θ η) first n := by
  refine (has_form (p.of_sub (h.1.nodup_iff.2 p.1) h.1.subset) h.2.1 ⟨by simp, fun q => by split <;> simp⟩).congr fun η _ => ?_
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le le
  rw [h.2.2, e, sum_range_add, sum_range_add, sum_eq_zero fun p k => by simp [(mem_range.1 k).not_ge], sum_eq_zero (s := range m) fun p k => by simp,
    Rat.cast_zero, zero_add, add_zero, zero_add]
  refine sum_congr rfl fun k l => ?_
  have := (List.nodup_range' (s := first) (n := n)).idxOf_getElem k (by simpa using l); rw [List.getElem_range', one_mul] at this
  rw [if_pos (by simpa using l), this, show (2 ^ k : ℚ) = (2 ^ k : ℕ) by simp, Rat.cast_natCast]; simp
theorem has_added {θ} {l : List (Tensor.V × (Place → 𝔽))} (h : ∀ q ∈ l, q.1.axes ⊆ A ∧ Has q.1 θ q.2) :
    (added.V (l.map (·.1))).axes ⊆ A ∧ Has (added.V (l.map (·.1))) θ fun η => (l.map (·.2 η)).sum := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨nofun, Has.ofNat.congr (by simp)⟩
  | append_singleton l q ih =>
    obtain ⟨a, b⟩ := List.forall_mem_append.1 h; replace b := b q (.head _)
    rw [added.V, List.map_append, List.foldl_append]
    exact ⟨fun x m => (mem_add.1 m).elim ((ih a).1 ·) (b.1 ·), ((ih a).2.add b.2).congr (by simp)⟩
variable [M : Far]
local notation "len" => stripLength
local notation "N" => volume tokens
structure Seen.V.Fine (C : Seen.V) : Prop where
  near : ∀ a < strips, ∀ b < strips, C.near [a, b] = if b ≤ a then 1 else 0
  earlier : ∀ z ∈ stripSet, ∀ t < N, C.earlier [z.1, z.2.1, (stripOf t).1, (stripOf t).2.1] = if (z.sees t).Earlier then 1 else 0
  spread : ∀ x, Makes (C.spread x) fun a => (∀ y, y ∈ a.axes ↔ y ∈ [card, slot, span]) ∧
    ∀ θ, Has a θ fun η => let y := stripOf (index tokens η); x y.1 y.2.1 y.2.2
variable (f : Framed) {η : Place} {C : Seen.V} {t : ℕ}
include f
theorem token_at (h : t < N) : let y := stripOf t
    y ∈ stripSet ∧ y.number = t / len ∧ t / positions = 2 * y.1 + y.2.1 ∧ t % len ∈ range len := by
  obtain ⟨p, s, e⟩ := strip_number f
  simp only [(framed_volumes f).1, stripSet, mem_product, mem_range, f.cards, f.slots, stripOf, cardOf, e, p] at *
  rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, b] <;> omega
theorem token_index (r : InRange η) : let t := index tokens η
    t < N ∧ stripOf t = (η card, η slot, η span / (M.spans / strips)) ∧ index position η % len = t % len := by
  obtain ⟨p, s, -⟩ := strip_number f
  have a := r card; have b := r slot; have c := r span; have d := r pos
  have e : index position η = 32 * η span + η pos := by simp [position, Outline.spanAxes, index, pos, axis, span]; rfl
  have : index tokens η = 16384 * η card + (8192 * η slot + index position η) := by
    simp [tokens, index, show volume position = 8192 from p, slot, axis, Outline.slots, f.slots]
  simp only [(framed_volumes f).1, stripOf, cardOf, this, e, p, f.slots, f.spans, Prod.ext_iff]
  rw [show card.size = 8 from f.cards] at a; rw [show slot.size = 2 from f.slots] at b; rw [show span.size = 256 from f.spans] at c
  rw [show pos.size = 32 from rfl] at d
  rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, b] <;> omega
theorem near_iff {z} (m : z ∈ stripSet) (h : t < N) : let y := stripOf t; (z.sees t).Near ↔ z.1 = y.1 ∧ z.2.1 = y.2.1 ∧ y.2.2 ≤ z.2.2 := by
  obtain ⟨p, s, e⟩ := strip_number f
  simp only [(framed_volumes f).1, stripSet, mem_product, mem_range, f.cards, f.slots, stripOf, cardOf, e, p, Pair.Near, Strip.sees] at *
  rcases s with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, b] at * <;> omega
theorem makes_seen : Makes seen.V (·.Fine) := by
  obtain ⟨-, s, -⟩ := strip_number f
  have bare : Bare [card, slot, axis "strip" strips] := by simp [Bare, card, slot, cardAxis, axis]
  refine (makes_map (A := [span]) (B := [axis "strip" strips]) (v := (· / (M.spans / strips))) (by simp [Bare, span, axis])
    ⟨rfl, rfl, by simp, rfl, rfl, rfl, rfl⟩ rfl fun _ η _ => ?_).bind fun m h => makes_given_dense.bind fun a ha => makes_given_dense.bind fun b hb =>
      .pure ⟨fun i p j q => ?_, fun z m t lt => ?_, fun x => (makes_knownOn bare).bind fun y k => .pure ⟨fun v => ?_, fun θ => ?_⟩⟩
  · have : 0 < M.spans / strips := by rcases s with ⟨a, -⟩ | ⟨a, -⟩ <;> simp [a, f.spans]
    simp only [List.cons_append, List.nil_append, List.map, List.getElem!_cons_zero, List.getElem!_cons_succ, index_one]
    generalize M.spans / strips = n, η span = a, η (axis "strip" strips) = b at *
    rw [sum_eq_single_of_mem _ (mem_range.2 (Nat.mod_lt a this)) fun k m ne => if_neg fun e => ne (by rw [e, (cut_up (mem_range.1 m)).2])]
    exact if_congr ⟨fun e => by rw [e, (cut_up (Nat.mod_lt a this)).1], fun e => by rw [e, Nat.div_add_mod]⟩ rfl rfl
  · rw [ha.2 _ (.pair (Nat.le_sub_one_of_lt p) (Nat.le_sub_one_of_lt q))]
    have := below p q; rw [← sq] at this
    simp [KL.flat, KL.volume, tops, indicator, Nat.sub_add_cancel (Nat.zero_lt_of_lt p), mul_comm i, this, cut_up q, cast_signed]
  · obtain ⟨n, -, e, -⟩ := token_at f lt; have u := row_at f m (j := 0) (by rcases s with ⟨-, a⟩ | ⟨-, a⟩ <;> simp [a])
    simp only [Pair.Earlier, Strip.sees, e, show len * z.number / positions = _ from u.2.2.2]
    simp only [stripSet, mem_product, mem_range, f.cards, f.slots] at m n hb
    rw [hb.2 [_, _, _, _] (by simp [KL.In, tops]; omega), show KL.flat _ _ = 16 * (2 * z.1 + z.2.1) + (2 * (stripOf t).1 + (stripOf t).2.1) by
      simp [KL.flat, KL.volume, tops]; omega]
    have l : seated.length = 16 := by simp [seated, f.cards, f.slots]
    simp [Array.getD_eq_getD_getElem?, l ▸ product_at seated seated (i := 2 * z.1 + z.2.1) (j := 2 * (stripOf t).1 + (stripOf t).2.1) (by omega) (by omega), cast_signed, KL.Far.truth]
  · have ne : ∀ a ∈ [card, slot, span], a ≠ axis "strip" strips := by simp [card, slot, span, cardAxis, axis]
    rw [mem_summed (by simp [Bare, axis]), mem_mul, h.1, k.1]; have := ne v; simp at this ⊢; tauto
  refine (((k.2 θ).mul (h.2 θ)).summed (by simp) (by simp [Bare, axis])).congr fun η r => ?_
  have ne : ∀ a ∈ [card, slot, span], a ≠ axis "strip" strips := by simp [card, slot, span, cardAxis, axis]
  have i := token_index f r; have := (token_at f i.1).1; rw [i.2.1] at this ⊢
  simp only [List.forall_mem_cons, stripSet, mem_product, mem_range] at ne this
  simp [sumOn, Function.update_of_ne, ne, show (axis "strip" strips).size = strips from rfl, this]
variable (c : C.Fine) (w : OnPairs.V) (B : Bits)
include c
theorem seenBy_eq (h : t < N) (s) (a b : 𝔽) : let y := stripOf t; ∑ k ∈ range strips, (a * C.near [k, y.2.2] * onRowsAt s (y.1, y.2.1, k) +
    b * ∑ i ∈ range M.cards, ∑ j ∈ range M.slots, C.earlier [i, j, y.1, y.2.1] * onRowsAt s (i, j, k)) = a * seenAt s Pair.Near t + b * seenAt s Pair.Earlier t := by
  intro y; have m := (token_at f h).1; have m' := m; simp only [stripSet, mem_product] at m'
  rw [sum_add_distrib, seenAt, seenAt, sum_congr rfl fun z m => if_congr (near_iff f m h) rfl rfl,
    sum_congr (s₁ := stripSet) (f := fun z => if (z.sees t).Earlier then _ else _) rfl fun z m => by rw [← boole_mul, ← c.earlier z m t h]]
  simp only [stripSet, sum_product, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', m', if_true, ← mul_sum, mul_assoc]
  congr 2
  · exact sum_congr rfl fun k p => by rw [c.near k (mem_range.1 p) _ (mem_range.1 m'.2.2), boole_mul]
  · simp only [mul_sum]; sort_sums range M.cards, range M.slots, range strips; rfl
theorem keyWeight_eq (h : t < N) (a b k) : let y := stripOf t; let all := ∑ i ∈ range len, w.onKey [i]
    ∑ o ∈ range strips, C.near [y.2.2, o] * w.onKeyStrip [stripAt.V y.1 y.2.1 o] * all + B.far k * ∑ i ∈ range M.cards, ∑ j ∈ range M.slots,
      ∑ o ∈ range strips, C.earlier [y.1, y.2.1, i, j] * w.onKeyStrip [stripAt.V i j o] * all = ∑ key ∈ range N, w.keyWeight key * B.sees ⟨a, b, t, key⟩ k := by
  intro y all; obtain ⟨m, e, -, lt⟩ := token_at f h; have m' := m; simp only [stripSet, mem_product] at m'
  have this key := sees_at f m lt B a b key
  rw [e, Nat.div_add_mod] at this
  rw [sum_strips f, sum_congr (s₁ := stripSet) rfl fun z p => sum_congr rfl fun j q => by
    have r := row_at f p q
    rw [this, Bits.sees, OnPairs.V.keyWeight, r.1, r.2.1, if_congr (near_iff f m (row_lt f p q)) rfl rfl, ← boole_mul _ (B.far k), ← c.earlier _ m _ (row_lt f p q), r.2.2.1]]
  simp only [mul_right_comm _ (w.onKey _), ← mul_sum (range len), mul_add, add_mul, sum_add_distrib, stripSet, sum_product, ite_and, mul_ite, ite_mul,
    mul_zero, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, m', if_true, mul_sum _ _ (B.far k)]
  congr 1
  · exact sum_congr rfl fun o p => by rw [c.near _ (mem_range.1 m'.2.2) _ (mem_range.1 p)]; split <;> simp [all, y, Strip.number]
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold Strip.number; ring
omit c in
theorem makes_tops {r : Region.V} (fine : r.Fine) : Makes ((w.onTops.zip (Region.tops.V r)).mapM fun x => byPosition.V x.1 [] >>= fun y => pure (y * x.2))
    fun l => (added.V l).axes ⊆ tokens ++ heads ∧ ∀ θ, Has (added.V l) θ fun η =>
      (w.onTops.zipWith (· [index position η % len] * ·) (topsOf (r.rows.at θ η))).sum := by
  have P := (framed_proper f).of_sub ((framed_proper f).1.sublist (List.sublist_append_left ..)) (List.subset_append_left ..)
  have tops θ : ∃ l : List (Tensor.V × (Place → 𝔽)), Region.tops.V r = l.map (·.1) ∧ (∀ η, topsOf (r.rows.at θ η) = l.map (·.2 η)) ∧
      ∀ q ∈ l, q.1.axes ⊆ tokens ++ heads ∧ Has q.1 θ q.2 := by
    have h := fine.rows; unfold Region.tops.V topsOf; revert h; cases isTotal <;> intro h
    · exact ⟨[(_, _)], rfl, fun _ => rfl, List.forall_mem_singleton.2 ⟨fun x m => h.1.subset ((mem_sub.1 m).elim id id),
        List.range_eq_range' ▸ (h.run P (by decide)).sub (h.run P (by decide))⟩⟩
    · refine ⟨(List.range' 2 63).map fun l => (_, fun η => _), by rw [List.map_map, Function.comp_def, if_neg nofun], fun _ => by rw [List.map_map]; rfl, List.forall_mem_map.2 fun l m =>
        ⟨fun x m => h.1.subset ((mem_mul.1 m).resolve_right List.not_mem_nil), (h.run P ?_).mul .natCast⟩⟩
      have := List.mem_range'_1.1 m; simp only [if_true]; split <;> omega
  have all : ∀ l : List (LeafV × Tensor.V), Makes (l.mapM fun x => byPosition.V x.1 [] >>= fun y => pure (y * x.2)) (List.Forall₂ (fun x y => ∀ θ v,
      x.2.axes ⊆ tokens ++ heads ∧ Has x.2 θ v → y.axes ⊆ tokens ++ heads ∧ Has y θ fun η => x.1 [index position η % len] * v η) l) := fun l => by
    induction l with
    | nil => exact .pure .nil
    | cons x l ih =>
      rw [List.mapM_cons]; exact ((makes_byPosition f).bind fun y h => .pure fun θ v k => ⟨fun a m => (mem_mul.1 m).elim
        (fun m => by simp [tokens, (h.1 a).1 m]) (k.1 ·), (h.2 θ).mul k.2⟩).bind fun _ a => ih.bind fun _ b => .pure (.cons a b)
  refine (all _).mono fun ys h => (forall_and_left ..).1 fun θ => ?_
  obtain ⟨l, a, b, c⟩ := tops θ; simp only [a, b] at h ⊢; clear a b tops
  suffices ∃ k : List (Tensor.V × (Place → 𝔽)), ys = k.map (·.1) ∧ (∀ η, w.onTops.zipWith (· [index position η % len] * ·) (l.map (·.2 η)) = k.map (·.2 η)) ∧
      ∀ q ∈ k, q.1.axes ⊆ tokens ++ heads ∧ Has q.1 θ q.2 by obtain ⟨k, rfl, u, v⟩ := this; simpa only [u] using has_added v
  generalize w.onTops = xs at h
  induction xs generalizing l ys with
  | nil => cases h; exact ⟨[], rfl, fun _ => rfl, nofun⟩
  | cons x xs ih =>
    obtain _ | ⟨q, l⟩ := l; · cases h; exact ⟨[], rfl, fun _ => rfl, nofun⟩
    obtain _ | ⟨u, h⟩ := h; obtain ⟨k, rfl, a, b⟩ := ih _ l (fun q m => c q (.tail _ m)) h
    exact ⟨(_, _) :: k, rfl, fun η => congrArg _ (a η), List.forall_mem_cons.2 ⟨u θ _ (c q (.head _)), b⟩⟩
/-- What both sum-checks leave, and the rest. -/
def joinedAt (layer : ℕ) (s u v : Reduced.V) : List 𝔽 := let eq := Reduced.eq.V; let coef := Reduced.coef.V
  [∑ key ∈ range N, eq u 0 (cardOf key) * w.keyWeight key * (coef u 0 * seenAt s Pair.Near key + coef v 0 * seenAt s Pair.Earlier key) *
      overCodes true fun b e h l => eqCode u.weights.tail b e h l * keyCodes B s key b e h l,
    coef s 0 * ∑ z ∈ stripSet, ∑ x ∈ range M.frame.sources, ∑ c ∈ coordSet, overCodes false fun a d h l =>
      onRowsAt s z * eq s 3 x * onCoords s c * (eqCode (s.weights.drop 8) a d h l * queriesAt w B layer z x c a d h l),
    ∑ c ∈ range M.cards, B.far c * (coef v 1 * eq v 0 c), w.allPairs layer (fun x => B.gate x * w.base B x.head x.row),
    ∑ head ∈ range M.frame.heads, w.onLater [] * B.live 0 head * w.onHead layer head]
set_option maxHeartbeats 800000 in
theorem makes_join {r : Region.V} (fine : r.Fine) {layer s u v} (hs : CodeShaped (s.weights.drop 8) false) (hu : CodeShaped u.weights.tail true) :
    Makes (Region.join.V w C r layer s u v) fun l => l.length = 5 ∧ ∀ i < 5, SumsTo l[i]! fun θ => (joinedAt w (r.bits θ) layer s u v)[i]! := by
  have P := framed_proper f; have V := framed_volumes f
  have sub {A : Axes} (h : A.Sublist (tokens ++ heads ++ source :: coordinates)) := P.of_sub (P.1.sublist h) h.subset
  have H := sub (A := heads) (by simp); have S := sub (A := [source]) (by simp); have K := sub (A := coordinates) (((List.Sublist.refl _).cons _).trans (List.sublist_append_right ..))
  have one := sub (A := [card]) (by simp [tokens])
  have up {m : Direct.V Atom.V} {A v} (h : Makes m (Shows · A v)) : Makes (m >>= fun a => pure (a : Tensor.V)) fun a => a.axes = A ∧ ∀ θ, Has a θ v :=
    h.bind fun _ k => .pure k
  refine (up (makes_vectorOn H.2.1)).bind fun hd ⟨a₁, h₁⟩ => (up (makes_knownOn S.2.1)).bind fun sr ⟨a₂, h₂⟩ => (up (makes_knownOn K.2.1)).bind fun co ⟨a₃, h₃⟩ =>
    (c.spread _).bind fun _ ⟨a₄, h₄⟩ => (makes_byPosition f).bind fun _ ⟨a₅, h₅⟩ => (makes_looked f fine.k (by simp) (query := none) hu).bind fun _ ⟨a₆, h₆⟩ =>
    (c.spread _).bind fun _ ⟨a₇, h₇⟩ => (makes_looked f (List.append_assoc .. ▸ fine.q) (by simp) (query := some w) hs).bind fun _ ⟨a₈, h₈⟩ =>
    (c.spread _).bind fun _ ⟨b₁, g₁⟩ => (c.spread _).bind fun _ ⟨b₂, g₂⟩ => (makes_tops f w fine).bind fun _ ⟨b₃, g₃⟩ =>
    (makes_byPosition f).bind fun _ ⟨b₄, g₄⟩ => (makes_vectorOn one.2.1).bind fun _ ⟨b₅, g₅⟩ => (c.spread _).bind fun _ ⟨b₆, g₆⟩ =>
    (makes_knownOn (A := []) nofun).bind fun _ ⟨b₇, g₇⟩ => .pure ⟨rfl, ?_⟩
  have live := (fine.live.2 0).1
  have tk : tokens = [card, slot, span, pos] ∧ position = [span, pos] := ⟨rfl, rfl⟩
  replace h₁ θ := (h₁ θ).congr (g := fun η => w.onHead layer (index heads η)) fun η r => Sumcheck.held_one _ (index_lt r H.volume_pos)
  simp only [Nat.forall_lt_succ_left, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]
  refine ⟨sums_of (A := tokens ++ [source] ++ coordinates) (fun θ => (((h₄ θ).mul (h₅ θ)).mul ((h₂ θ).mul (h₃ θ))).mul (h₆ θ)) (sub (by simp)).1 (fun x => ?_) fun θ => ?_,
    sums_of (A := tokens ++ heads ++ coordinates) (fun θ => ((((h₇ θ).mul (h₁ θ)).mul (h₃ θ)).mul (((Has.self fine.picked.1).mul (h₂ θ)).summed S.1 S.2.1)).mul (h₈ θ))
      (sub (by simp)).1 (fun x => ?_) fun θ => ?_,
    sums_of (fun θ => (Has.self fine.far.1).mul (g₅ θ)) one.1 (fun x => ?_) fun θ => ?_,
    sums_of (A := tokens ++ heads) (fun θ => ((((g₆ θ).mul ((g₁ θ).add ((Has.self fine.far.1).mul (g₂ θ)))).mul ((g₃ θ).add (g₄ θ))).mul (.self live)).mul (h₁ θ))
      (sub (by simp)).1 (fun x => ?_) fun θ => ?_,
    sums_of (fun θ => ((g₇ θ).mul ((Has.self live).fix one)).mul (h₁ θ)) H.1 (fun x => ?_) fun θ => ?_⟩
  iterate 5
    · have p := @fine.picked.2 x; have q := @fine.far.2 x; have o := @fine.live.1 x; have z := @b₃ x
      simp only [mem_mul, mem_add, mem_summed S.2.1, mem_fix one.2.1, List.mem_append, List.mem_cons, List.not_mem_nil, List.getElem!_cons_zero, List.getElem!_cons_succ,
        a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, b₁, b₂, b₄, b₅, b₆, b₇, tk] at p q o z ⊢; clear * - p q o z; grind
    rotate_left
  all_goals simp only [joinedAt, List.getElem!_cons_zero, List.getElem!_cons_succ]; clear * - f c fine V sub H S one
  · apply Eq.trans
    · apply sumOn_three (sub (by simp)).1; intro ξ i
      rw [← (bits_at f fine θ i).2.1, (token_index f i).2.2, List.map_singleton, ← index_one (η := ξ) (a := source), ← flat_map' (A := coordinates)]
      generalize index tokens ξ = t, index [source] ξ = x, coordinates.map ξ = c; rfl
    refine sum_congr rfl fun t m => ?_; have k := token_at f (mem_range.1 m)
    rw [← seenBy_eq f c (mem_range.1 m), show stripAt.V _ _ _ = _ from k.2.1]; unfold onRowsAt; generalize (∑ _ ∈ range strips, _ : 𝔽) = y
    simp only [keyCodes, overCodes_set, mul_sum, volume_cons, volume_nil, mul_one, OnPairs.V.keyWeight, Option.isNone, Option.elim]
    change ∑ _ ∈ range M.frame.sources, _ = _
    sort_sums range M.frame.sources, coordSet, codeSet true
    exact sum_congr rfl fun _ _ => by unfold onCoords Reduced.eq.V stripOf; ring
  · apply Eq.trans
    · apply sumOn_three (sub (by simp)).1; intro ξ i
      rw [sumOn_index (g := fun x => (r.bits θ).on (cardOf (index tokens ξ)) (index heads ξ) x * Reduced.eq.V s 3 x) S.1 i fun ξ' i' e => by
        have n : source ∉ tokens ++ heads := fun m => (List.nodup_append.1 (sub (.refl _)).1).2.2 _ m _ (.head _) rfl
        have k {A} (h : A ⊆ tokens ++ heads) : index A ξ = index A ξ' := index_congr fun a m => (e a (by simp; rintro rfl; exact n (h m))).symm
        rw [k (by simp), k (A := heads) (by simp), (bits_at f fine θ i').2.2.2.2.2.2, index_one, (bits_at f fine θ i').2.2.2.1]; rfl,
        ← (bits_at f fine θ i).1, (token_index f i).2.2, ← flat_map' (A := coordinates)]
      generalize index tokens ξ = t, index heads ξ = x, coordinates.map ξ = c; rfl
    rw [sum_strips f, mul_sum, V.2.2.1]
    refine sum_congr rfl fun z m => (sum_congr rfl fun j h => by
      have := row_at f m h; simp only [this.2.1, this.2.2.1, show cardOf _ = z.1 from congrArg (·.1) this.2.2.1]; rfl).trans ?_
    simp only [queriesAt, overCodes_set, mul_sum, sum_mul, volume_cons, volume_nil, mul_one, Option.isNone, Option.elim, show source.size = M.frame.sources from rfl]
    generalize range len = J, range M.frame.heads = H, range M.frame.sources = S
    sort_sums S, coordSet, codeSet false, H, J
    exact sum_congr rfl fun _ _ => by unfold onCoords onRowsAt Strip.number; ring
  · rw [show M.cards = volume [card] from (mul_one _).symm]
    exact sumOn_index one.1 .zero fun ξ i _ => by rw [← (bits_at f fine θ i).2.2.2.2.1, index_one]
  · apply Eq.trans
    · apply sumOn_two (sub (by simp)).1; intro ξ i
      have := bits_at f fine θ i; rw [← this.2.2.1, ← this.2.2.2.2.1, ← this.2.2.2.2.2.1, ← this.2.2.2.2.2.2, (token_index f i).2.2]
      generalize index tokens ξ = t, index heads ξ = x; rfl
    rw [sum_comm, V.2.2.1]
    refine sum_congr rfl fun x _ => sum_congr rfl fun t m => ?_
    erw [keyWeight_eq f c w _ (mem_range.1 m) layer x]; rw [show stripAt.V _ _ _ = _ from (token_at f (mem_range.1 m)).2.1]
    simp only [mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by unfold Bits.gate OnPairs.V.base; ring
  · refine (sumOn_index H.1 .zero fun ξ i _ => ?_).trans (by rw [V.2.2.1])
    rw [sumOn_index (g := fun x => if x = 0 then (r.bits θ).live x (index heads ξ) else 0) one.1 i fun ξ' i' e => by
      rw [← (bits_at f fine θ i').2.2.2.2.2.1, index_one, index_congr (A := heads) fun a m => e a <| by
        simp; rintro rfl; exact (List.nodup_append.1 (sub (A := tokens ++ heads) (by simp)).1).2.2 _ (.head _) _ m rfl]]
    simp [show card.size = 8 from f.cards]
end Readable.Chain
