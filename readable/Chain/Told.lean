-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What clients of long requests are told, for soundness. -/
import Chain.Shares
import Chain.Lasting
import Prover.LongReaders
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open KL hiding State Ghost Drew
open Direct Model Finset Function
local notation "𝔽" => Direct.F
@[den] theorem den_nought [Setting] {ω} : den ω (0 : Ex) (0 : 𝔽) := den_zero
@[den] theorem den_modifyHead [Setting] {ω} {f : Ix → Ix} {g} {l : List Ix} {m : List ℕ} (a : den ω f g) (b : den ω l m) : den ω (l.modifyHead f) (m.modifyHead g) := by
  cases b; exacts [.nil, .cons (den_app a ‹_›) ‹_›]
twin_structure Told
twin inSlot tellTotals reveal combined Told.piece Told.step Told.all
variable [Setting] [Unclassed] [M : Far] (Q : Seating.V) (own : String → Own) (all : List Holder) (x : Told.V) (y : Output.V) (θ : Tabs 𝔽) (μ : Meanings)
def Said (o : Arrays) : Prop := ∀ p ∈ y.parts, ∀ η, InRange η → lack (o y.holder) (o p.1) (p.2.2.val θ) y.first y.groups.flatten p.2.1 η = 0
def Sayable : Prop := Tellable y.holder y.slots y.groups (y.parts.map fun p => (p.1, p.2.1)) ∧ ∀ p ∈ y.parts, p.2.2.Good
/-- Sizes, seating and the numbers of own arrays. -/
structure Tellers : Prop extends Sizes where
  seating : Q.names = [Model.card] ∧ Q.apart = [] ∧ Q.parts = Chain.parts
  numbers : ∀ k ∈ clientNames, 0 < (own k).number ∧ (own k).number < (own "verdict").number
/-- A client's check so far, with the masks m that are still to come. -/
def Told.V.rest (m : ℕ → Values) (h : Holder) : 𝔽 := let number := h (own "number").number
  (∑ r ∈ range clients, number [r]) * h 0 [] + (x.shares.map (· h.read)).sum - ∑ i ∈ Ico x.shares.length (turns + 1), shareOf number i (m i)
/-- Shares read the client's arrays only. -/
def Plain (u : (Own → LeafV) → 𝔽) : Prop := ∀ a b : Own → LeafV, (∀ k ∈ clientNames, (a (own k)).entry = (b (own k)).entry) → u a = u b
structure Told.V.Formed : Prop where
  shares : ∀ u ∈ x.shares, Plain own u
  count : if x.masks = [] then x.checks.length ≠ 1 else x.masks.length = turns + 1 ∧ x.checks.length = 1
def Told.V.Fixed (s : State) : Prop := x.Formed own ∧ ∀ q ∈ x.masks, q.1.Picks ∧ Even q.1.key ∧ s.Fixed q.1.key
/-- Who passes the checks, also the one to come, has T. -/
def Told.V.Gives (T : Holder → Prop) : Prop := ∀ h ∈ all, ∀ h' : Holder, h'.arrays own = h.arrays own → h' 0 = h 0 →
  (∀ c ∈ x.checks, Passes (own "verdict") c h') → (x.masks ≠ [] → x.rest own (x.masks[·]!.1.at μ) h = 0) → T h
variable {Q own all x y θ μ} {μ' : Meanings} {s s' : State} {T T' : Holder → Prop} {θ' : Tabs 𝔽} {o : Arrays}
theorem Said.congr (h : Said y θ o) (G : Sayable y) (e : ∀ p ∈ y.parts, ∀ i ∈ Tensor.reads.V p.2.2, θ i = θ' i) : Said y θ' o := fun p m => by
  rw [← show p.2.2.val θ = p.2.2.val θ' from funext fun _ => (G.2 p m).val_reads (e p m)]; exact h p m
theorem told_start : Told.V.Fixed own ⟨[], [], []⟩ s ∧ Told.V.Gives own all ⟨[], [], []⟩ μ fun _ => True :=
  ⟨⟨⟨nofun, by simp⟩, nofun⟩, fun _ _ _ _ _ _ _ => trivial⟩
theorem Told.V.Gives.mono (h : x.Gives own all μ T) (g : ∀ h, T h → T' h) : x.Gives own all μ T' := fun a b c d e f k => g _ (h a b c d e f k)
theorem Told.V.Formed.mem (h : x.Formed own) (n : x.masks ≠ []) {i} (lt : i < turns + 1) : x.masks[i]! ∈ x.masks := by
  rw [getElem!_pos x.masks i (lt.trans_eq ((if_neg n).mp h.count).1.symm)]; exact List.getElem_mem _
theorem Told.V.Fixed.later (h : x.Fixed own s) (k : ∀ i, Even i → s.Fixed i → s'.Fixed i ∧ μ' i = μ i) :
    x.Fixed own s' ∧ ∀ T, x.Gives own all μ T → x.Gives own all μ' T := by
  refine ⟨h.imp_right fun f q m => let ⟨a, b, c⟩ := f q m; ⟨a, b, (k _ b c).1⟩, fun T g a b c d e f z => g a b c d e f fun n => .trans ?_ (z n)⟩
  unfold Told.V.rest; refine congrArg (_ - ·) (sum_congr rfl fun i m => ?_)
  obtain ⟨-, b, c⟩ := h.2 _ (h.1.mem n (mem_Ico.1 m).2); simp only [SecretV.at, (k _ b c).2]
/-! ## Values and shares -/
variable {k : CoinV} {w : Vectors} {sent : LeafV} {m : Values} {t : Tensor.V} {h : Holder} {at' : ℕ → (Own → LeafV) → (ℕ → ℕ → 𝔽) → 𝔽}
omit [Setting] M in
theorem sum_mapIdx {α} (l : List α) (f : ℕ → α → 𝔽) : (l.mapIdx f).sum = (l.zipIdx.map fun p => f p.2 p.1).sum := by rw [List.mapIdx_eq_zipIdx_map]
omit [Setting] M in
theorem sum_list_comm {α} (S : Finset ℕ) (l : List α) (f : α → ℕ → 𝔽) : ∑ i ∈ S, (l.map (f · i)).sum = (l.map fun p => ∑ i ∈ S, f p i).sum := by
  induction l <;> simp [sum_add_distrib, *]
variable (own) in
def InSlot (holder : String) (at' : ℕ → (Own → LeafV) → (ℕ → ℕ → 𝔽) → 𝔽) : Prop :=
  ∀ s < M.slots, ∀ read f, at' s read f = ∑ c ∈ range M.cards, heldAt (read (own holder)) c s (f c)
def flatValue (y : Output.V) (k : ℕ → 𝔽) (θ : Tabs 𝔽) : Place → 𝔽 :=
  sumOn y.groups.flatten fun ζ => (y.parts.zipIdx.map fun p => k p.2 * p.1.2.2.val θ ζ).sum
def pieceValue (y : Output.V) (k : ℕ → 𝔽) (w : Vectors) (θ : Tabs 𝔽) : Place → 𝔽 := sumOn [pieceSpan, Model.pos] fun ζ =>
  (y.parts.zipIdx.map fun p => k p.2 * weighedPart w outer[0]! outer[1]! (p.1.2.2.val θ) p.1.2.1 ζ).sum
/-- What the holder lacks, under all coins. -/
def lacking (y : Output.V) (θ : Tabs 𝔽) (o : Arrays) (k : ℕ → 𝔽) (w : Vectors) : 𝔽 := (y.parts.zipIdx.map fun p => k p.2 *
  weighed w (y.groups.take p.1.2.1).flatten (lack (o y.holder) (o p.1.1) (p.1.2.2.val θ) y.first y.groups.flatten p.1.2.1)).sum
theorem Said.lacking (h : Said y θ o) (k w) : lacking y θ o k w = 0 := List.sum_eq_zero <| List.forall_mem_map.2 fun p m =>
  mul_eq_zero_of_right _ ((sumOn_congr .zero fun ξ r _ => by rw [h _ (List.fst_mem_of_mem_zipIdx m) ξ r, mul_zero]).trans sumOn_zero)
structure IsPiece (y : Output.V) : Prop where
  (holder : y.holder = "number") (slots : y.slots = few) (groups : y.groups = outer)
  parts : ∀ p ∈ y.parts, p.1 ∈ clientNames ∧ p.2.1 ∈ [1, 2] ∧ p.2.2.Good
structure IsTotal (y : Output.V) : Prop where
  (slots : y.slots = slot) (parts : ∀ p ∈ y.parts, p.2.1 = 0 ∧ p.2.2.Good)
  kind : if y.holder = "reveal" then y.groups = [] ∧ y.parts.map (·.1) = ["verdict"]
    else y.holder = "number" ∧ y.groups = [position] ∧ ∀ p ∈ y.parts, p.1 ∈ clientNames
theorem few_ne : few ≠ slot := by simp [few, slot, axis]
theorem Sayable.piece (G : Sayable y) (a : y.holder ≠ "reveal") (b : y.slots = few) : IsPiece y := by
  obtain ⟨u, v, z⟩ := G.1.resolve_left (a ·.1); replace z := z.resolve_right (few_ne <| b.symm.trans ·.1)
  rw [List.forall_mem_map] at v z; exact ⟨u, b, z.2.1, fun p m => ⟨.tail _ (List.mem_map.2 ⟨_, v p m, rfl⟩), z.2.2 p m, G.2 p m⟩⟩
theorem Sayable.total (G : Sayable y) (b : y.slots = slot) : IsTotal y := by
  obtain ⟨u, v, z⟩ | ⟨u, v, z⟩ := G.1
  · obtain ⟨p, e, z⟩ := List.map_eq_singleton_iff.1 z; have := G.2; rw [Prod.mk.injEq] at z
    exact ⟨b, by simp_all, by simp_all⟩
  replace z := z.resolve_left (few_ne <| ·.1.symm.trans b); rw [List.forall_mem_map] at v z
  exact ⟨b, fun p m => ⟨z.2.2 p m, G.2 p m⟩, (if_neg (by simp [u])).mpr ⟨u, z.2.1, fun p m => .tail _ (List.mem_map.2 ⟨_, v p m, rfl⟩)⟩⟩
theorem makes_flat (parts : ∀ p ∈ y.parts, p.2.1 = 0 ∧ p.2.2.Good) (e : (y.groups.headD []).diff (Output.told.V Q y) = y.groups.flatten)
    (n : Proper y.groups.flatten) : Makes (Output.combined.V Q y k []) fun t => ∀ θ, Has t θ (flatValue y k θ) := by
  unfold Output.combined.V; rw [e, List.zipWith_nil_right]
  refine (Makes.pure (Q := fun _ => True) trivial).bind fun _ _ => (Makes.mapM (l := y.parts.zipIdx) (R := fun q t => ∀ θ, Has t θ fun ζ =>
    k q.2 * q.1.2.2.val θ ζ) fun q m => (makes_knownOn (A := []) nofun).bind fun y u => .pure fun θ => (u.2 θ).mul ?_).bind
      fun ts u => .pure fun θ => (has_added (u.imp fun _ _ a => a θ)).summed n.1 n.2.1
  have := parts _ (List.fst_mem_of_mem_zipIdx m); rw [if_pos this.1]; exact .self this.2
variable (fit : Tellers Q own)
include fit
theorem Tellers.requests : requests.V Q = clients := by simp [requests.V, clients, fit.seating, Model.card, cardAxis]; rfl
theorem Tellers.told : Output.told.V Q y = [Model.card, y.slots] := by rw [Output.told.V, fit.seating.2.1]
theorem makes_inSlot {holder} : Makes (inSlot.V Q own holder) (InSlot own holder) := makes_given_pick.bind fun has u => .pure fun s lt read f => by
  have n : seated.length = M.slots * M.cards := by simp [seated, mul_comm]
  rw [fit.requests]; refine sum_congr rfl fun c a => sum_congr rfl fun r b => sum_congr rfl fun part d => ?_
  have e : clients * Chain.parts = _ := Nat.div_mul_cancel fit.parts; rw [mem_range] at a b d
  rw [u _ (by nlinarith) _ (by nlinarith)]; simp [eq_comm]
theorem IsTotal.proper (G : IsTotal y) : Proper (Model.card :: slot :: y.groups.flatten) ∧ y.groups.headD [] = y.groups.flatten := by
  have := G.kind; have p := (proper_piece fit.toSizes).2; split at this
  · rw [this.1]; exact ⟨p.of_sub (p.1.sublist (by simp)) (by simp), rfl⟩
  · simpa [this.2.1] using p
theorem IsTotal.makes (G : IsTotal y) : Makes (Output.combined.V Q y k []) fun t => ∀ θ, Has t θ (flatValue y k θ) := by
  obtain ⟨p, e⟩ := G.proper fit; have n := p.1; simp only [List.nodup_cons, List.mem_cons, not_or] at n
  exact makes_flat G.parts (by rw [e]; simp [fit.told, G.slots, List.erase_of_not_mem, n]) (p.of_sub n.2.2 (by simp))
theorem IsPiece.makes (G : IsPiece y) {vectors} (d : Drew y vectors w) : Makes (combined.V Q y k vectors) fun t => ∀ θ, Has t θ (pieceValue y k w θ) := by
  have p := (proper_piece fit.toSizes).1; have sub {A : Axes} (h : A.Sublist (few :: outer.flatten)) := p.of_sub (p.1.sublist h) h.subset
  have a := sub (A := outer[0]!) (by simp); have b := sub (A := embeddingLines) (.cons _ (List.sublist_flatten_of_mem (by simp))); have c := sub (A := inner[0]!) (by simp)
  unfold combined.V Drew at *; rw [G.groups] at d ⊢
  obtain _ | ⟨u, _ | ⟨v, _ | _⟩⟩ := vectors <;> try (simp at d; done)
  obtain ⟨d, e⟩ := List.cons.inj d
  simp only [List.zipWith, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine (makes_weights a.2.1 d fun _ => Has.natCast (n := 1)).bind fun row r => (makes_weights b.2.1 (List.cons.inj e).1 fun _ => Has.natCast (n := 1)).bind
    fun word z => ?_
  have part θ q (m : q ∈ y.parts) : Has (if q.2.1 = 1 then q.2.2 else Tensor.summed.V (word * q.2.2) embeddingLines) θ
      (weighedPart w [] embeddingLines (q.2.2.val θ) q.2.1) := by
    obtain ⟨-, l, g⟩ := G.parts q m; simp at l; obtain l | l := l <;> rw [l]
    exacts [(Has.self g).congr (by simp [weighedPart, onAxes]), (((z θ).mul (.self g)).summed b.1 b.2.1).congr (by simp [weighedPart, onAxes])]
  refine (makes_flat (List.forall_mem_map.2 fun q m => ⟨rfl, (part 0 q m).1⟩) (by simp) (sub (by simp))).bind fun _ g => .pure fun θ =>
    (((r θ).mul (g θ)).congr fun η i => ?_).summed c.1 c.2.1
  simp only [flatValue, List.flatten_nil, sumOn, List.zipIdx_map, List.map_map, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun q m => ?_); replace m := List.fst_mem_of_mem_zipIdx m
  have l := (G.parts _ m).2.1; have := (part θ _ m).2 η i; dsimp only [comp, Prod.map] at *; rw [this]
  simp at l; obtain l | l := l <;> simp [l, weighedPart, onAxes, mul_left_comm]
/-- **A piece's share.** -/
theorem IsPiece.share (G : IsPiece y) {a b c} (d : Drew y ((a :: b) :: c) w) (lt : y.first < turns) (has : Has t θ (pieceValue y k w θ))
    (said : SentAs t Model.card [few] sent θ m) (u : InSlot own "number" at') : at' (y.first / steps) h.read (fun card part => -sent [card, 0] +
      a card * (y.parts.mapIdx fun i p => k i * weighedBy.V (((y.groups.modifyHead List.tail).zip (b :: c)).take p.2.1)
        fun is => h.read (own p.1) (is.modifyHead (positions * part + y.first % steps * M.piece + ·))).sum) =
      -lacking y θ (h.arrays own) k w - shareOf (h (own "number").number) y.first m := by
  have p := (proper_piece fit.toSizes).1.1; have z := fit.piece
  rw [turns, Nat.mul_div_assoc _ z.1] at lt
  rw [u _ (Nat.div_lt_of_lt_mul (mul_comm M.slots _ ▸ lt)), shareOf, lacking, G.holder, List.map_congr_left fun q m => by
    rw [G.groups, ← piece_eq fit.toSizes (G.parts _ (List.fst_mem_of_mem_zipIdx m)).2.1, mul_sum], ← sum_list_comm, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun card lc => ?_
  have s := said _ (InRange.zero.update (v := Model.card) (mem_range.1 lc))
  have f : update (0 : Place) Model.card card few = 0 := update_of_ne (by simp [few, Model.card, cardAxis, axis]) ..
  rw [has.2 _ (InRange.zero.update (mem_range.1 lc)), pieceValue, sumOn_listSum] at s
  simp only [index_one, f, update_self, List.map, sumOn_smul] at s
  unfold Drew at d; rw [G.groups] at d; obtain ⟨d, e⟩ := List.cons.inj d; obtain ⟨d, d'⟩ := List.cons.inj d
  have own' n o : weighedBy.V (((y.groups.modifyHead List.tail).zip (b :: c)).take n) o = weighedOwn w (inner.take n) o := by
    rw [G.groups, List.zip, List.take_zipWith]
    exact weighedBy_eq (take_nodup (p.sublist (by simp))) (by rw [List.map_take, List.map_take]; exact congrArg _ (congrArg₂ _ d' e)) _
  simp only [if_pos (show _ < turns by rwa [turns, Nat.mul_div_assoc _ z.1]), ← heldAt_mul, ← heldAt_list, s, own', sum_mapIdx, d, sub_eq_add_neg,
    neg_eq_neg_one_mul (heldAt ..), ← heldAt_add, Holder.read, Holder.arrays]
  refine congrArg _ (funext fun part => ?_)
  simp only [mul_add, mul_left_comm (k _), neg_eq_neg_one_mul (w ..  * _), List.sum_map_add, List.sum_map_mul_left]; ring
/-- **The check of totals.** -/
theorem IsTotal.passes (G : IsTotal y) (size : k.size = y.parts.length) (has : Has t θ (flatValue y k θ)) (said : SentAs t Model.card [slot] sent θ m)
    (u : InSlot own y.holder at') {earlier : List _} (plain : ∀ u ∈ earlier, Plain own u) : Passes (own "verdict")
      ⟨own y.holder, 0, requests.V Q, if y.holder = "reveal" then k else default, fun read => (if y.holder = "reveal" then 0 else
        (∑ r ∈ range (requests.V Q), read (own y.holder) [r]) * (y.parts.mapIdx fun i p => k i * read (own p.1) []).sum) +
        (earlier.map (· read)).sum - ∑ s ∈ range M.slots, at' s read fun c _ => sent [c, s]⟩ h ↔
      (∑ r ∈ range clients, h (own y.holder).number [r]) * h 0 [] + (earlier.map (· h.read)).sum - shareOf (h (own y.holder).number) turns m =
        lacking y θ (h.arrays own) k w := by
  have ne : Model.card ≠ slot := by simp [slot, Model.card, cardAxis, axis]
  have told : ∑ s ∈ range M.slots, ∑ c ∈ range M.cards, heldAt (h (own y.holder).number) c s (fun _ => sent [c, s]) = lacking y θ (h.arrays own) k w +
      (∑ r ∈ range clients, h (own y.holder).number [r]) * (y.parts.zipIdx.map fun p => k p.2 * h (own p.1.1).number []).sum +
      shareOf (h (own y.holder).number) turns m := by
    rw [lacking, ← List.sum_map_mul_left, ← List.sum_map_add, List.map_congr_left fun q m => by
      rw [(G.parts _ (List.fst_mem_of_mem_zipIdx m)).1, mul_left_comm, ← mul_add]]
    simp only [weighed, lack, if_true, List.take_zero, List.flatten_nil, sumOn, onAxes, List.map_nil, List.prod_nil, one_mul, Holder.arrays, sub_add_cancel]
    simp only [mul_sum, ← heldAt_mul, shareOf, lt_irrefl, if_false, ← sum_list_comm, ← heldAt_list]
    refine sum_comm.trans (.trans (sum_congr rfl fun c a => .trans (sum_congr rfl fun s b => ?_) sum_add_distrib) sum_add_distrib)
    have r := (InRange.zero.update (v := Model.card) (mem_range.1 a)).update (v := slot) (mem_range.1 b); have := said _ r
    rw [has.2 _ r, flatValue, sumOn_listSum] at this
    simp only [index_one, update_self, update_of_ne ne, List.map, sumOn_smul, ← heldAt_add] at this ⊢; rw [this]
  have kept k (m : k ∈ clientNames) : (if 0 < (own k).number ∧ (own k).number < (own "verdict").number then own k else own y.holder) = own k :=
    if_pos (fit.numbers k m)
  simp only [Direct.Passes, OwnCheck.whole.V, OwnCheck.hold.V, ite_self, fit.requests, zero_add, sum_mapIdx]
  rw [List.map_congr_left fun v m => plain v m _ h.read fun k m => by rw [kept k m], sum_congr rfl fun s b => u s (mem_range.1 b) _ _, ← sub_eq_zero (b := lacking ..)]
  simp only [ite_self, Holder.read, told]; refine Eq.congr_left ?_
  have kind := G.kind; split at kind <;> rename_i bits
  · obtain ⟨p, e, n⟩ := List.map_eq_singleton_iff.1 kind.2
    simp [bits, e, n, size, CoinV.entry]; ring
  rw [if_neg bits, if_neg bits, if_pos (by rfl), List.map_congr_left fun p m => by rw [kept _ (kind.2.2 _ (List.fst_mem_of_mem_zipIdx m))]]; ring
theorem IsPiece.plain (G : IsPiece y) (lt : y.first < turns) (u : InSlot own "number" at') {f : ℕ → ℕ → 𝔽 → 𝔽} {g : ℕ → ℕ → _ → Values → 𝔽} :
    Plain own fun read => at' (y.first / steps) read fun card part => f card part (y.parts.mapIdx fun i p => g part i p (read (own p.1))).sum := by
  intro a b e; rw [turns, Nat.mul_div_assoc _ fit.piece.1] at lt
  simp only [u (_ / steps) (Nat.div_lt_of_lt_mul (mul_comm M.slots _ ▸ lt)), e _ (.head _), sum_mapIdx,
    fun part => List.map_congr_left fun p m => congrArg (g part p.2 p.1) (e _ (G.parts _ (List.fst_mem_of_mem_zipIdx (k := 0) m)).1)]
theorem IsPiece.said (G : IsPiece y) (fits : ∀ p ∈ y.parts, p.2.2.axes ⊆ few :: (y.groups.take p.2.1).flatten) (z : ∀ p ∈ y.parts, ∀ w,
    weighed w (y.groups.take p.2.1).flatten (lack (o y.holder) (o p.1) (p.2.2.val θ) y.first y.groups.flatten p.2.1) = 0) : Said y θ o := fun p m η r => by
  have a := (proper_piece fit.toSizes).1; have s := ((List.take_sublist p.2.1 outer).flatten).cons₂ few
  refine weighed_zero (G.groups ▸ a.of_sub (a.1.sublist s) s.subset) (fun ξ ζ e => ?_) (z p m) r
  have v := val_congr (θ := θ) fun v k => e v (fits p m k); have l := (G.parts p m).2.1; rw [G.groups] at e
  simp at l; obtain l | l := l <;> simp only [l] at e <;> simp only [lack, l, v, List.take, e Model.card (by simp),
    index_congr (A := [pieceSpan, Model.pos]) fun v k => e v (by simp at k ⊢; tauto)] <;> simp
  rw [index_congr fun v k => e v (by simp [k])]
omit fit
theorem IsTotal.said (G : IsTotal y) (z : ∀ k, lacking y θ o k w = 0) : Said y θ o := fun p m η _ => by
  simpa [(G.parts p m).1, weighed, sumOn, onAxes, lack] using zero_of_coins (l := y.parts) (v := fun p => weighed w (y.groups.take p.2.1).flatten
    (lack (o y.holder) (o p.1) (p.2.2.val θ) y.first y.groups.flatten p.2.1)) z p m
theorem rest_cons {u v} {m : ℕ → Values} (lt : x.shares.length < turns) (e : u h.read = -v - shareOf (h (own "number").number) x.shares.length (m x.shares.length)) :
    Told.V.rest own { x with shares := u :: x.shares } m h = x.rest own m h - v := by
  simp only [Told.V.rest, List.map_cons, List.sum_cons, e, List.length_cons, sum_eq_sum_Ico_succ_bot (lt.trans (Nat.lt_add_one _))]; ring
theorem wp_all [Judge] (h : x.Formed own) : wp (Told.all.V x) s fun cs s' => s' = s ∧ cs = x.checks ∧ cs.length = 2 ∧ x.masks = [] :=
  wp_bind (wp_require fun e => wp_pure ⟨rfl, rfl, of_decide_eq_true e, by_contra fun n => by simp [((if_neg n).mp h.count).2] at e⟩)
end Readable.Chain
