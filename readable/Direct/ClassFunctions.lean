-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The function of a class's key has the rules of its job. -/
import Direct.MenuFarFunction
import Direct.ClassLodges
import Direct.ClassRun
import Direct.ScanKeeps
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable
namespace Menu.Class
open KL KL.Spec KL.Bridge Direct Roll Model List
open KL.Menu (Depth)
abbrev limited' [Setting] : Axes := boundedOf "d0" 16 :: channelTail
theorem all_bare [Setting] : allChannels = bare limited' := (by decide +kernel : allChannels = axis "d0" 16 :: channelTail).trans rfl
theorem _root_.Readable.Direct.LaidOut.like [Setting] {K : Class} {A} : let _ := K.outline A; ∀ [Slotted] [Packing] {L Y}, SpansListed L → LaidOut L Y →
    (Sharing.seating.V Y).Like [card, span] position K.toSpans := by
  intro M _ _ L Y l y
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro t s lt _ (_ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩); funext told
  refine if_congr .rfl (Finset.sum_congr rfl fun i m => congrArg (· * _) ((y.listed _ a _ lt _ (Finset.mem_range.1 m) _ b).trans ?_)) rfl
  obtain ⟨u, v, w⟩ := slot_digits (a := _) lt (Finset.mem_range.1 m)
  erw [l _ ?_, u, v, w]; · rfl
  have := Finset.mem_range.1 m; have := Nat.mul_le_mul_left (M.slots * M.spans) (Nat.succ_le_of_lt a); have := Nat.mul_le_mul_left M.spans (Nat.succ_le_of_lt lt)
  show M.slots * M.spans * _ + (M.spans * _ + _) < card.size * (M.slots * (M.spans * 1)); simp only [List.getElem!_cons_zero]
  change _ < M.spans at *; change _ ≤ _ * card.size at *; nlinarith
variable [Setting] [d : Depth] {K : Class} {Y : Shapes} {Format : Tensors → Prop}
attribute [local instance] classReach superBounds Direct.packing
/-- The key's frame is the one that the text reads. -/
structure Framed (K : Class) : Prop where
  (picks : K.depth.picks = d.picks ∧ K.depth.grain = d.grain) (reach : K.reach = classReach) (cards : K.cards = 8)
  (layers : K.host.layers = KL.Menu.layers ∧ 0 < K.host.layers) (sizes : 1 < d.picks.2 ∧ 1 < 8192 / d.grain ∧ 0 < d.grain)
  made : K.host.ints ∧ K.host.super ∧ K.host.wide = (K.chunks == 0) ∧ K.host.kinds = [] ∧ K.host.blocks = 64 →
    d.parted ∧ d.ints ∧ d.super ∧ d.broad = !d.far ∧ d.kinds = [] ∧ d.blocks = 64 ∧ d.atOnce = 16
theorem Framed.functions [Fact Sane] (f : K.Framed) {B recv b vowed} (classy : Limit "d0" 16 → @Classy _ (K.outline limited') B) : let _ := K.books Y Format
    (let _ := K.outline limited'; ∀ [Classy B], d.parted ∧ d.ints ∧ d.super ∧ d.broad = !d.far ∧ d.kinds = [] ∧ d.blocks = 64 ∧ d.atOnce = 16 →
      K.terms.clamps = false → Limits' → AllBooked → Makes (function.V K (K.outline limited') classReach superBounds) fun z => K.Seats recv vowed z.2.2.1 z.2.2.2
        fun G T promised => ∀ oracles, ClassSchedulesBy G T b promised (schedule.V z.1 z.2.2.1 z.2.1 oracles)) → K.Functions Y recv b vowed := by
  intro _ h
  have e M : @Hybrid.bounds.V _ M K.depth = @Hybrid.bounds.V _ M d := by simp only [Hybrid.bounds.V, f.picks]
  unfold Functions bounds.V Under; simp only [e, f.reach]
  refine Makes.require.bind fun _ p => (@makes_streamChannels _ K.ends _).bind ?_
  rintro _ ⟨rfl, wide⟩; obtain ⟨a, b, c, u, v, -, w⟩ := of_decide_eq_true p
  let M := K.outline limited'; have := classy wide
  have lines : embeddingLines = cutLines (2 ^ 18) 8 11 := congrArg (cutLines _ · _) f.cards
  refine makes_bounds.bind ?_
  rintro _ ⟨rfl, lim⟩ n
  refine (Gives.bind (f := fun y => pure (limited', superBounds, y.1)) (gives_oracles (lines ▸ by unfold Bare; decide +kernel) f.layers.2 lim) fun y _ _ p => ?_ :)
  obtain ⟨-, lim, sized, booked⟩ := p
  refine .pure ?_; rintro rfl
  refine ⟨fun s m => ?_, h (f.made ⟨a, b, c, u, v⟩) (by simpa using w) ⟨lim.1, f.layers.1 ▸ lim.2, f.sizes⟩ (booked ..)⟩
  rw [stock, flatten_append, mem_append] at m; refine m.elim (fun m => (sized s m).1) fun m => Unmasked.fitted ?_
  simp only [flatten_singleton, guardOracle, mem_cons, not_mem_nil, or_false] at m
  have un : Unmasked (@channels K.ends) ∧ Unmasked (@embeddingLines K.ends) :=
    ⟨show Unmasked allChannels by unfold Unmasked; decide, show Unmasked (cutLines ..) by simp [Unmasked, cutLines, axis, Model.lane]⟩
  rcases m with rfl | rfl
  · simpa [Unmasked, guardLines, Model.probe, axis, or_imp, forall_and] using un.1
  · dsimp only; rw [← append_assoc, take_append_drop]
    simpa [Unmasked, ownedLines, cardAxis, pattern, state, axis, or_imp, forall_and] using fun v m => un.2 v (mem_of_mem_tail m)
theorem guards : @Guarded (K.books Y Format) K.ends := @Guarded.mk (K.books Y Format) K.ends (.head _) (.tail _ (.head _))
theorem ends_near (h : K.chunks = 0) : K.ends = @unbounded (K.outline limited') := by
  unfold ends; dsimp only; rw [if_neg (by omega), all_bare]; rfl
theorem ends_far (h : 0 < K.chunks) : K.ends = @Far.spread (K.outline limited') ⟨K.chunks⟩ := by
  unfold ends; dsimp only; rw [if_pos h, all_bare]; rfl
/-- **Shared slots.** -/
theorem Framed.near (f : K.Framed) (near : K.chunks = 0) (slots : 1 < K.slots) {L q W} : let B : Batch := ⟨8, K.slots, K.spans, true⟩
    let S := (KL.Menu.lined ⟨some K.cells⟩ Ends.oneSlot).at B q; let b := widened' S.branch (B.layout L); let _ := K.books Y b.Format
    KL.Menu.checked ⟨some K.cells⟩ B → KL.Menu.served ⟨some K.cells⟩ → B.broad → B.admits L → S.toTerms = K.terms → S.shares → K.terms.prompted = none →
    Coherent b.data → Sane → Booked.worded W → @SpansListed _ (K.outline limited') _ L →
    K.Functions Y K.toSpans b ((KL.Menu.linedHonest ⟨some K.cells⟩).promised B) := by
  intro B S b _ checked served broad admits terms ok plain data sane worded listed
  have : Fact Sane := ⟨sane⟩; have far := KL.Menu.checked.near checked
  have seats : K.spans = 32 ∨ K.spans = 128 ∨ K.spans = 256 := (show KL.Menu.seats B from (of_decide_eq_true checked).1).imp_right And.right
  refine f.functions (B := B) (fun w => @Classy.mk _ (_) _ ⟨f.cards.symm, f.cards⟩ ⟨rfl, slots⟩ ⟨rfl, by show 1 < K.spans; omega⟩ rfl rfl w) ?_
  rintro M _ ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ clamps lim booked; rw [far] at a₄
  have format {w} (h : b.Format w) : (KL.Menu.body (KL.Menu.families ⟨some K.cells⟩)).Format w := h.1.1
  have : Orderly := orderly_near (D := ⟨some K.cells⟩) (of_decide_eq_true checked).2.1 lim worded.1 (format worded.2) far
    (by simp [KL.Menu.families_near far, KL.Menu.nearby, *])
  refine (near_function near ⟨far, ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, checked, served, broad, congrArg (Spec.Batch.mk · _ _ _) f.cards.symm, admits, f.layers.1,
    congrArg (cutLines _ · _) f.cards, booked, fun _ h => .of h.2.1, fun _ h => format h.2.2,
    fun _ h => (KL.Menu.laced_near (B := B) far).1 ▸ (Ends.Model.shares.split ok admits h.1).2, a₇⟩ listed data (fun _ => id) terms ok ⟨plain, clamps, rfl⟩
    (ends_near near ▸ guards)).mono ?_
  rintro z ⟨-, X, e, y, h⟩
  unfold Seats names rows; dsimp only; rw [if_neg (by omega), if_neg (by omega), ends_near near, e]; rw [e] at h
  exact ⟨y.like listed, Fact.out, _, _, _, @LaidOut.hears _ unbounded _ _ _ _ y.bare, fun _ => id, h⟩
/-- **Several chunks.** -/
theorem Framed.far (f : K.Framed) (some : 0 < K.chunks) (room : K.slots = 2 ∧ K.spans = 256) {A W} (spans : A.spans / 256 = K.chunks) :
    let S := (KL.Menu.lined ⟨.some K.cells⟩ Ends.oneSlot).at A K.terms.toManner; let b := widened' S.branch []; let _ := K.books Y b.Format
    KL.Menu.reached ⟨.some K.cells⟩ A → S.toTerms = K.terms → S.ok → K.terms.prompted = none → Coherent b.data → Sane → Booked.worded W →
    K.Functions Y (fun _ _ _ _ told => ∑ c ∈ Finset.range 8, told c 0) b ((KL.Menu.linedHonest ⟨.some K.cells⟩).promised A) := by
  intro S b _ reached terms ok plain data sane worded
  have : Fact Sane := ⟨sane⟩; obtain ⟨far, whole, checked⟩ := of_decide_eq_true reached
  let N : Reach.Deal := ⟨K.chunks⟩; have deal : Reach.dealOf A = N := congrArg Reach.Deal.mk spans
  replace checked : Reach.checked K.cells := deal ▸ checked
  refine f.functions (B := Reach.room) (fun w => @Classy.mk _ (_) _ ⟨f.cards.symm, f.cards⟩ ⟨room.1.symm, room.1.ge⟩ ⟨room.2.symm, by show 1 < K.spans; omega⟩ rfl rfl w) ?_
  rintro M _ ⟨a₁, a₂, a₃, -, a₅, a₆, -⟩ clamps lim booked
  have fine : Reach.Deal.ok := (of_decide_eq_true checked).1.1
  have : Dealing := ⟨by simpa [Reach.Deal.ok] using fine⟩; have : Worded' := ⟨rfl⟩
  obtain rfl : A = farBatch := by
    obtain ⟨-, a, b, c, e⟩ := whole; obtain ⟨u, v, -⟩ := far_sizes; obtain ⟨_, _, _, _⟩ := A; dsimp only at *; subst a b
    rw [farBatch, u, v]; rcases fine with k | k | k | k <;> change K.chunks = _ at k <;> change Spec.Batch.mk _ _ _ _ = ⟨1, 16 / K.chunks, 8 * (32 * K.chunks), false⟩ <;> rw [k] at spans ⊢ <;> rw [spans] at e <;> congr <;> omega
  have : ClassSuits ⟨.some K.cells⟩ farBatch := ⟨terms, ⟨0, .inr ok⟩, by have := far_sizes.2.2.2; show 0 < 8 * _; omega, f.layers.1, a₆, a₁, clamps⟩
  have : Orderly := orderly_far (c := K.cells) (of_decide_eq_true checked).1.2.2 lim worded.1 ((lined_far far a₅ deal _).1.2.2 _ worded.2.1) far (by simp [Reach.families, *])
  unfold function.V; rw [if_pos some]
  refine (far_function far ⟨a₂, a₃, a₅⟩ checked ⟨whole, deal⟩ (.inr ⟨(of_decide_eq_true checked).1.2.1, .inr rfl⟩) booked data (fun _ => id) ok ⟨rfl, plain⟩
    (ends_far some ▸ guards)).mono ?_
  rintro z ⟨⟨q, hears⟩, h⟩; obtain ⟨⟨a, b, -, c⟩, -, -, r⟩ := q
  unfold Seats names rows; dsimp only; rw [if_pos some, if_pos some, ends_far some]
  exact ⟨⟨a, b, c, fun _ _ _ _ _ => funext fun _ => f.cards ▸ r ..⟩, Fact.out, _, _, _, hears, fun _ => id, h⟩
omit [Setting] d in
theorem framed {lines} (cards : K.cards = 8)
    (s : 0 < K.host.layers ∧ K.host.layers ≤ 64 ∧ 1 < K.slots ∧ K.host.picks = 24 ∧ (K.host.grain = 256 ∨ K.host.grain = 384)) :
    K.once.depth lines = K.depth lines ∧ @Framed (K.depth lines) K := by
  obtain ⟨⟨⟩, _, _, _, _, _, _ | n, _⟩ := K <;> obtain ⟨a, b, -, rfl, g⟩ := s <;> dsimp only at * <;>
    refine ⟨by simp [once, depth], @Framed.mk (_) _ ⟨rfl, rfl⟩ rfl cards ⟨show _ = min (_ - 1) 63 + 1 by dsimp only; omega, a⟩
      (show 1 < min (24 - 1) 23 + 1 ∧ 1 < 8192 / (128 * (_ / 128)) ∧ 0 < 128 * (_ / 128) by rcases g with rfl | rfl <;> decide) ?_⟩ <;>
    rintro ⟨rfl, rfl, w, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl, by first | rfl | exact w, rfl, rfl, by first | rfl | exact (by decide : min (1024 / 64) 64 = 16)⟩
omit d in
theorem spansListed [M : Outline] [Slotted] {T : Klv.Papers} {b} (fit : T.Fits b) (e : Setting.layout false = Klv.Papers.entries b) (B : slotBatch = packedBatch T)
    (n : 8 * M.slots * M.spans = T.slots) : SpansListed (Bridge.starts T b) := fun r lt => by
  have s : M.spans = T.spans := congrArg (·.spans) B; have t : M.slots = T.slots / T.spans / 8 := congrArg (·.slots) B
  replace lt : r < T.slots := lt.trans_eq (by rw [← n, ← Slotted.cards]; show M.cards * (M.slots * (M.spans * 1)) = _; ring)
  rw [B, s, t, first_entry T fit _ (Nat.mod_lt _ (s ▸ Slotted.spans)), Nat.div_add_mod, Nat.div_add_mod, if_pos lt, e]
  exact (Array.getElem!_eq_getD ..).symm
end Menu.Class
open KL KL.Klv KL.Bridge Direct Roll Menu.Class
theorem Inputs.functions {x : Inputs} {C lines passes K N L S Y d text Z} (k : x.ClassKeyed C lines passes K N L)
    (c : K.listing.blinded.ClassConstant N L S Y d text) (o : K.OfClass C Z) : let J := K.listing.blinded.job N L S Y; let _ := C.once.depth lines
    ∀ [Setting], C.Sets → let _ := C.books Z J.b.Format; C.Lodges Z L J.b.Format → ∀ u, C.Member Z L J.b.Format u →
      ∀ m, Setting.layout = J.lay m → C.Functions Z C.receiving { J.b with data := J.b.data ++ J.E m } J.H.promised := by
  obtain ⟨⟨-, one, -⟩, sizes, ⟨plain, -⟩, -, roomy, ⟨data, -⟩, -⟩ := c
  obtain ⟨same, f⟩ := framed (lines := lines) o.cards k.sizes.1; rw [same]
  have line := k.layout.1.trans k.kind.2.1; let _ := C.depth lines
  obtain rfl : S = KL.Menu.lined ⟨some C.cells⟩ Ends.oneSlot := by have := one.models; rw [Setup.models, line] at this; exact (List.cons.inj this).1.symm
  obtain rfl : Y = ⟨KL.Menu.linedHonest ⟨some C.cells⟩, KL.Menu.logit, KL.Menu.linedBlank ⟨some C.cells⟩⟩ := by
    have := one.honests; rw [line] at this; exact (List.cons.inj this).1.symm
  obtain ⟨_, opened⟩ := key_opened k.key
  have spans : K.spans = if x.packed then x.terms.rows / 32 else 1 := congrArg (·.spans) opened.is
  have terms : C.terms = x.terms := (menu_terms k.menu).1; replace plain : C.terms.prompted = none := o.terms ▸ plain
  let U := (K.listing.blinded.slim N).unfed; have u : U.terms = C.terms := o.terms
  have v : U.spans = K.spans := if_neg (by erw [o.terms, plain]; nofun)
  have facts {B} (z : sized U L B) := u ▸ z.2.1 _ (model_mem U L one.mem)
  have rows {B} (z : sized U L B) : x.terms.rows / 32 = B.spans := by rw [← terms, ← (facts z).1]; exact Nat.mul_div_cancel_left _ (by decide)
  have menu : C.chunks = 0 ∧ C.spans = x.terms.rows / 32 ∧ (C.depth lines).far = false ∨
      0 < C.chunks ∧ (C.slots = 2 ∧ C.spans = 256) ∧ C.chunks = x.terms.rows / 32 / 256 ∧ (C.depth lines).far := by
    have m := k.menu; have l := k.kind.2.1; unfold menu at m; split at m <;> cases m; · exact .inl ⟨rfl, rfl, rfl⟩
    rename_i e; rw [e, Menu.Class.depth] at l; split at l; · cases l
    exact .inr ⟨Nat.pos_of_ne_zero ‹_›, ⟨rfl, rfl⟩, rfl, by unfold Menu.Class.depth; rw [if_neg ‹_›]; rfl⟩
  revert sizes roomy data; unfold Key.job
  cases e : K.listing.blinded.shared <;> intro sizes roomy data
  · obtain ⟨⟨-, z, -⟩, -⟩ := flat_facts _ _ sizes; have suits := line ▸ z.1
    obtain ⟨a, -, far⟩ | ⟨a, b, c, far⟩ := menu
    · have one : K.spans = 1 := k.formed.spans.2.2.2.1 (by
        have p : K.listing.blinded.terms.prompted = none := o.terms ▸ plain
        have := Key.kind (K := K.listing.blinded) (N := N) (H := Roll.listing K N) (A := K.asides N L (flatJob U L (KL.Menu.lined ⟨none⟩ Ends.oneSlot) ⟨KL.Menu.linedHonest ⟨none⟩, 0, []⟩) (pairMeaning U L))
        simpa [e, p, Key.papers, Key.thin, Key.papersBy] using this)
      have := (of_decide_eq_true (Bool.and_eq_true_iff.1 (Ends.Lineup.suits_ok suits (.inl far))).1).1
      rw [k.kind.1, a, if_pos (by rfl), rows z] at spans; unfold KL.Menu.seats at this; omega
    rw [receiving, if_pos a]; intro _ _ _ _ _ l w member m _
    have := f.far (Y := Z) a b (A := unshared U L) (W := Spec.ofWeights (weightsAt L w)) (by rw [c, rows z]; rfl)
    rw [← u] at this
    exact this (Ends.Lineup.far_suits suits far) (u ▸ (facts z).1) (u ▸ (facts z).2.2) (u ▸ plain) (data m) (l.sane w member).1 (l.worded w member _ rfl)
  obtain ⟨⟨-, broad, n, -, z, admits⟩, -⟩ := packed_sizes _ _ sizes; have suits := line ▸ z.1
  obtain ⟨a, b, far⟩ | ⟨-, -, -, far⟩ := menu; swap
  · cases (of_decide_eq_true (Ends.Lineup.far_suits suits far)).2.1.2.2.1
  have p : C.spans = U.spans := b.trans (rows z)
  have slots : U.slots = 8 * C.slots * C.spans := o.slots.trans (by
    have : C.ends = C.outline Menu.allChannels := by unfold Menu.Class.ends; dsimp only; rw [if_neg (by omega)]; rfl
    unfold Menu.Class.names; dsimp only; rw [if_neg (by omega), this]; show C.slots * (C.cards * (C.spans * 1)) = _; rw [o.cards]; ring)
  have B : packedBatch U = ⟨8, C.slots, C.spans, true⟩ := by
    have : 0 < C.spans := p ▸ broad.2.2.2.1
    rw [packedBatch, slots, ← p, Nat.mul_div_cancel _ this, Nat.mul_div_cancel_left _ (by decide)]
  rw [receiving, if_neg (by omega)]; intro _ _ _ _ _ l w member m lay
  have := f.near (Y := Z) a k.sizes.1.2.2.1 (L := Bridge.starts U m.1) (q := U.terms.toManner) (W := Spec.ofWeights (weightsAt L w))
  rw [← B] at this
  exact this (Bool.and_eq_true_iff.1 (Ends.Lineup.suits_ok suits (.inr rfl))).1 (KL.Menu.fulfilled.near (of_decide_eq_true (line ▸ roomy.1 :)).1 far) broad (admits m)
    (u ▸ (facts z).1) (u ▸ (facts z).2.2) plain (data m) (l.sane w member).1 (l.worded w member _ rfl)
    (@spansListed _ (C.outline limited') (@Slotted.mk (_) rfl o.cards (zero_lt_one.trans k.sizes.1.2.2.1) (broad.2.2.2.1.trans_eq p.symm)) _ _ m.2 (congrFun lay false)
      (by rw [B, ← o.cards]; rfl) slots.symm)
end Readable
