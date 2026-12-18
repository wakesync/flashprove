-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The map between whole requests at the ends and chunks in the layers (KL.Reach.spread). -/
import Direct.MenuZone
import Direct.LongSeated
import Direct.Cell
import Direct.Twins.MenuFarEnds
import KL.ReachBody
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu Function
open KL.Reach (Deal room)
open KL.Reach.Deal (cardOf slotOf chunk)
theorem sumOn_only {A : Axes} {f : Place → F} {η ζ c} (p : Proper A) (r : InRange η) (s : InRange ζ)
    (h : ∀ ξ, InRange ξ → (∀ a ∉ A, ξ a = η a) → f ξ = if ∀ a ∈ A, ξ a = ζ a then c else 0) : sumOn A f η = c :=
  sumOn_at p.1 r (index_lt s p.volume_pos) fun ξ t u => (h ξ t u).trans (if_congr ⟨index_congr, index_inj t s p.volume_pos⟩ rfl rfl)
theorem counted_idx : ∀ n ∈ [2, 4, 8, 16], let _ : Deal := ⟨n⟩; ∀ ρ < 16 / n, ∀ j < n,
    ((List.range 16).map fun i => Deal.request (i / 2) * n + chunk (i / 2) (i % 2)).idxOf (ρ * n + j) = 2 * cardOf ρ j + slotOf j := by decide +kernel
variable [Setting] [M : Outline] [K : Classy room] [D : Deal] [ok : Fact Deal.ok] {a : Tensor.V} {map : Atom.V} {θ : Tabs F} {η ξ : Place}
abbrev seatCard : Axis := cardAxis "seat_card"
abbrev wholeSlot : Axis := slot (M := Far.spread)
instance : Name Far.request "request" := ⟨rfl, rfl, rfl⟩
instance : Name Far.own "request_span" := ⟨rfl, rfl, rfl⟩
def spreadBy (map a : Tensor.V) : Tensor.V :=
  Tensor.rename.V (Tensor.summed.V (map * Tensor.rename.V a [card] [seatCard]) [seatCard, slot, span]) [Far.request] [wholeSlot]
def dealtBy (map a : Tensor.V) : Tensor.V := Tensor.summed.V (Tensor.rename.V map [card, seatCard] [seatCard, card] *
  Tensor.rename.V a [card, wholeSlot] [seatCard, Far.request]) [seatCard, Far.request, Far.own]
/-- Span o on card c of request ρ lies in span u of the slot (b, s). -/
def SeatedAt (c ρ o b s u : ℕ) : Prop := let σ := 32 * D.n * c + o; b = cardOf ρ (σ / 256) ∧ s = slotOf (σ / 256) ∧ u = σ % 256
def Deals (map : Atom.V) : Prop := map.reads = [] ∧ Shows map [card, Far.request, Far.own, seatCard, slot, span] fun η =>
  if SeatedAt (η card) (η Far.request) (η Far.own) (η seatCard) (η slot) (η span) then 1 else 0
def toLayers (η : Place) : Place := let σ := 32 * D.n * η card + η Far.own
  update (update (update η card (cardOf (η wholeSlot) (σ / 256))) slot (slotOf (σ / 256))) span (σ % 256)
def toEnds (η : Place) : Place := let σ := 256 * chunk (η card) (η slot) + η span
  update (update (update η card (σ / (32 * D.n))) wholeSlot (Deal.request (η card))) Far.own (σ % (32 * D.n))
include K ok
theorem seat_sizes : (card.size = 8 ∧ seatCard.size = 8 ∧ slot.size = 2 ∧ span.size = 256) ∧
    Far.request.size = 16 / D.n ∧ wholeSlot.size = 16 / D.n ∧ Far.own.size = 32 * D.n ∧ Readable.volume Far.seat = 16 := by
  have a := K.cards.2; have b : M.slots = 2 := K.slots.1.symm; have c : M.spans = 256 := K.spans.1.symm
  have v : Readable.volume Far.seat = 16 := by simp [Far.seat, card, cardAxis, slot, axis, a, b]
  refine ⟨⟨a, a, b, c⟩, v ▸ rfl, v ▸ rfl, ?_, v⟩
  show D.n * M.spans / M.cards = _; rw [a, c]; omega
theorem seat_range (r : InRange η) : (η card < 8 ∧ η seatCard < 8 ∧ η slot < 2 ∧ η span < 256) ∧
    D.n * η Far.request < 16 ∧ D.n * η wholeSlot < 16 ∧ η Far.own < 32 * D.n := by
  obtain ⟨⟨a, b, c, d⟩, e, f, g, -⟩ := seat_sizes
  have := r card; have := r seatCard; have := r slot; have := r span; have := r Far.request; have := r wholeSlot; have := r Far.own
  rcases ok.1 with h | h | h | h <;> simp only [h] at * <;> omega
omit K in
theorem seat_in {c ρ o} (h : c < 8 ∧ D.n * ρ < 16 ∧ o < 32 * D.n) : let j := (32 * D.n * c + o) / 256; j < D.n ∧ cardOf ρ j < 8 ∧ slotOf j < 2 := by
  intro j
  have : j < D.n := by unfold j; rcases ok.1 with k | k | k | k <;> simp only [k] at * <;> omega
  have := Deal.seated (ρ := ρ) ok.1 this; omega
theorem range_toLayers (r : InRange η) : InRange (toLayers η) := by
  obtain ⟨⟨a, -, c, d⟩, -⟩ := seat_sizes; have := seat_range r; have := seat_in ⟨this.1.1, this.2.2⟩
  exact ((r.update (by omega)).update (by omega)).update (by omega)
theorem range_toEnds (r : InRange η) : InRange (toEnds η) := by
  obtain ⟨⟨a, -⟩, -, f, g, -⟩ := seat_sizes; have := seat_range r
  have := Deal.chunk_lt (a := η card) (s := η slot) ok.1; have := Deal.request_lt (a := η card) ok.1 (by omega)
  refine ((r.update ?_).update ?_).update ?_ <;> rcases ok.1 with k | k | k | k <;> simp only [k] at * <;> omega
omit K in
theorem seated_iff {c ρ o b s u} (h : c < 8 ∧ D.n * ρ < 16 ∧ o < 32 * D.n) (g : s < 2 ∧ u < 256) : let σ := 256 * chunk b s + u
    SeatedAt c ρ o b s u ↔ c = σ / (32 * D.n) ∧ ρ = Deal.request b ∧ o = σ % (32 * D.n) := by
  intro σ; have z := Deal.seated (ρ := ρ) ok.1 (seat_in h).1; have y := Deal.seat (a := b) (s := s) ok.1 (by omega)
  refine ⟨fun ⟨p, q, t⟩ => ?_, fun ⟨p, q, t⟩ => ?_⟩
  · have : σ = 32 * D.n * c + o := by unfold σ; rw [p, q, z.2.1, t, Nat.div_add_mod]
    rw [this, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h.2.2, Nat.mod_eq_of_lt h.2.2, p, z.1]; exact ⟨rfl, rfl, rfl⟩
  · rw [SeatedAt, p, t, Nat.div_add_mod, q, show σ / 256 = chunk b s by omega, y.1, y.2]; exact ⟨rfl, rfl, by omega⟩
omit K ok in
theorem seat_apart : [card, Far.request, Far.own, seatCard, slot, span].Nodup ∧ [card, Far.request, Far.own, seatCard, wholeSlot, span].Nodup :=
  ⟨Names.nodup _, Names.nodup _⟩
theorem Deals.spread (h : Deals map) (G : a.Fair) (p : ∀ v m, a.Bears v m → v ∉ [card, slot, span]) (q : ∀ v ∈ a.axes, v ∉ [seatCard, Far.request]) :
    Val (spreadBy map a) θ (fun η => a.val θ (toLayers η)) ∧ ∀ v m, (spreadBy map a).Bears v m → a.Bears v m := by
  have s := seat_sizes; have n := seat_apart; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at n p q
  have A := (Val.self (θ := θ) G).rename (A := [card]) (B := [seatCard]) Names.bare Names.bare (by simp [s])
  have bears v m (k : ((map : Tensor.V) * Tensor.rename.V a [card] [seatCard]).Bears v m) : a.Bears v m := by
    obtain ⟨w, rfl, j⟩ := bears_rename Names.bare Names.bare ((bears_mul (h.2.2 θ).1.1 A.1 k).resolve_left ((h.2.2 θ).1.plain _ _))
    rwa [newName_off (by simp [p w m j])]
  have P : Proper [seatCard, slot, span] := ⟨Names.nodup _, Names.bare, by simp [s]⟩
  have size : ∀ z ∈ [Far.request].zip [wholeSlot], z.1.size = z.2.size := by simp [s]
  refine ⟨((((h.2.2 θ).val.mul' A (.inl (by simp [Tensor.reads.V, h.1]))).summed' P.1 P.2.1 fun _ _ v i _ m k => ?_).rename Names.bare Names.bare size).congr
    fun η r => ?_, fun v m k => ?_⟩
  · have := p v m (bears v m k.1); have := q v ((bears v m k.1).mem G); simp_all
  · have t := range_toLayers r
    refine sumOn_only (ζ := update (toLayers η) seatCard (toLayers η card)) P (.renamed r size) (t.update (by have := seat_range t; omega)) fun ξ x u => ?_
    have off v (y : v ∉ [seatCard, slot, span]) (z : v ≠ Far.request) : ξ v = η v := (u v y).trans (congrArg η (newName_off (by simp [z])))
    rw [ite_mul, one_mul, zero_mul, off card (by simp [n]) n.1.1.1, off Far.own (by simp [n]) (Ne.symm n.1.2.1.1), u Far.request (by simp [n])]
    refine if_ctx_congr (by simp [SeatedAt, toLayers, newName, n, Ne.symm n.1.2.2.2.1.1, Ne.symm n.1.2.2.2.1.2.1]) (fun y => val_congr fun v i => ?_) fun _ => rfl
    have := q v i
    by_cases c : v = card; · simp [c, newName, y seatCard]
    rw [comp, newName_off (by simp [c])]
    by_cases d : v ∈ [seatCard, slot, span]; · rw [y v d, update_of_ne this.1]
    rw [off v d this.2.1]; simp only [List.mem_cons, not_or] at d; simp [toLayers, c, d]
  · obtain ⟨w, rfl, j⟩ := bears_rename Names.bare Names.bare k; have k := bears _ _ ((bears_summed Names.bare).1 j).1
    rwa [newName_off (by simp [q w (k.mem G)])]
theorem Deals.dealt (h : Deals map) (G : a.Fair) (p : ∀ v m, a.Bears v m → v ∉ [card, wholeSlot, Far.own]) (q : ∀ v ∈ a.axes, v ∉ [seatCard, Far.request]) :
    Val (dealtBy map a) θ fun η => a.val θ (toEnds η) := by
  have s := seat_sizes; have n := seat_apart; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at n p q
  have A := (Val.self (θ := θ) G).rename (A := [card, wholeSlot]) (B := [seatCard, Far.request]) Names.bare Names.bare (by simp [s])
  have Y := (h.2.2 θ).rename (A := [card, seatCard]) (B := [seatCard, card]) Names.bare Names.bare (by simp [s])
  have P : Proper [seatCard, Far.request, Far.own] := ⟨Names.nodup _, Names.bare, fun v m => h.2.proper.2.2 v (by simp at m ⊢; tauto)⟩
  refine ((Y.val.mul' A (.inl (by simp [Tensor.reads.V, Tensor.rename.V, TermOf.renamed.V, h.1]))).summed' P.1 P.2.1 fun _ _ v i _ m k => ?_).congr fun η r => ?_
  · obtain ⟨w, rfl, j⟩ := bears_rename Names.bare Names.bare ((bears_mul Y.1.1 A.1 k.1).resolve_left (Y.1.plain _ _))
    have := p w m j; have := q w (j.mem G); rw [newName_off (by simp [*])] at i; simp_all
  have t := range_toEnds r; have z := seat_range t
  refine sumOn_only (ζ := update (update (toEnds η) seatCard (toEnds η card)) Far.request (toEnds η wholeSlot)) P r
    ((t.update (by omega)).update (s.2.1.trans s.2.2.1.symm ▸ t _ (s.2.1.trans s.2.2.1.symm ▸ P.2.2 _ (by simp)))) fun ξ x u => ?_
  have e {v} (k : v ∉ [card, seatCard]) : newName [card, seatCard] [seatCard, card] v = v := newName_off k
  have w := seat_range x; have o := n.2
  rw [ite_mul, one_mul, zero_mul]
  refine if_ctx_congr ?_ (fun y => val_congr fun v i => ?_) fun _ => rfl
  · simp only [comp]
    rw [e (v := Far.request) (by simp [n, Ne.symm n.1.1.1]), e (v := Far.own) (by simp [n, Ne.symm n.1.1.2.1]), e (Names.disjoint [slot] _ (by decide +kernel) _ (.head _)), e (Names.disjoint [span] _ (by decide +kernel) _ (.head _)),
      show newName [card, seatCard] [seatCard, card] card = seatCard by simp [newName],
      show newName [card, seatCard] [seatCard, card] seatCard = card by simp [newName, List.lookup_cons, beq_false_of_ne (Ne.symm n.1.1.2.2.1)],
      show _ ↔ _ from seated_iff ⟨w.1.2.1, w.2.1, w.2.2.2⟩ w.1.2.2, u card (by simp [n]), u slot (Names.disjoint [slot] _ (by decide +kernel) _ (.head _)), u span (Names.disjoint [span] _ (by decide +kernel) _ (.head _))]
    simp [toEnds, n, Ne.symm n.1.2.1.1, Ne.symm n.1.2.1.2.1, Ne.symm o.2.2.1.2.1]
  · have := q v i
    by_cases c : v = card; · simp [c, newName, y seatCard, Ne.symm n.1.2.1.2.1]
    by_cases d : v = wholeSlot; · simp [d, newName, List.lookup_cons, beq_false_of_ne (d ▸ c), y Far.request]
    rw [comp, newName_off (by simp [c, d])]
    by_cases f : v = Far.own; · rw [y v (by simp [f]), update_of_ne this.2.1, update_of_ne this.1]
    rw [u v (by simp [f, this])]; simp [toEnds, c, d, f]
theorem makes_deals : let source := [card, Far.request, Far.own]
    Makes (mapOf.V source [seatCard, slot, span] <| (List.range (Readable.volume source)).map fun i =>
      let spans := i / Readable.volume source.tail * Far.own.size + i % Far.own.size
      Far.counted.idxOf (i / Far.own.size % Far.request.size * D.n + spans / M.spans) * M.spans + spans % M.spans) Deals := by
  intro source; have b : Bare (source ++ [seatCard, slot, span]) := Names.bare
  refine (showsOn_mapOf b.sized).mono fun y h => ⟨h.1.1.2, (h.1.shows b).of fun p η r => if_congr ?_ rfl rfl⟩
  obtain ⟨⟨s₁, s₂, s₃, s₄⟩, s₅, -, s₆, s₇⟩ := seat_sizes; have w := seat_range r; have z := seat_in ⟨w.1.1, w.2.1, w.2.2.2⟩
  have lt : index source η < Readable.volume source := index_lt r (p.of_sub (Names.nodup _) (List.subset_append_left ..)).volume_pos
  have ρ : η Far.request < 16 / D.n := s₅ ▸ r _ (p.2.2 _ (by simp [source]))
  have i : index source η = 32 * D.n * (16 / D.n * η card + η Far.request) + η Far.own := by simp [source, index, s₅, s₆]; ring
  have c := counted_idx D.n (by simpa [Deal.ok] using ok.1) _ ρ _ z.1
  rw [bare_eq (Names.bare (A := source)), bare_eq (Names.bare (A := [seatCard, slot, span])), List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt]
  simp only [Option.map_some, Option.getD_some, source, List.tail_cons, volume_cons, volume_nil, mul_one, s₅, s₆, show M.spans = 256 from s₄, Far.counted, s₇, Far.chunk] at i ⊢
  rw [i, mul_comm (16 / D.n) (32 * D.n), ← Nat.div_div_eq_div_mul _ (32 * D.n), (cut_up w.2.2.2).1, (cut_up w.2.2.2).2, (cut_up ρ).1, (cut_up ρ).2, mul_comm (η card), c]
  simp only [index, volume_cons, volume_nil, s₃, s₄, SeatedAt]; omega
end Readable.Direct
