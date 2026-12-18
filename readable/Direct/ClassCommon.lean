-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The common rules of a class and the format of its ends, from what the text states. -/
import Direct.ClassPieces
import Direct.ClassEnds
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok)
open KL.Menu (Depth)
local notation "up" m => StateT.lift (StateT.lift m)
variable [Setting] [Depth] (c : KL.Ints.Cells) (i : ℕ)
open KL.Menu (rooms broadPairs turnRooms turnRanges turning)
open KL.Llama (cA)
local notation "𝔽" => Direct.F
variable [Fact Sane] [M : Outline] [Stating] [R : Menu.Reach] [B : Hybrid.Bounds] {c i H weight} (r : Ready H weight c) {θ} {W : KL.Spec.World} (k : knows H [] θ W)
  (lt : i < KL.Menu.layers) {a : Tensor.V}
include r
omit r in
theorem within_two {key n a b} {x : Var} (all : KL.Menu.tokens = 2 ^ 18) (top : x.top + 1 = n) (ne : x.name ≠ 44) : (∀ e, Ok e →
    a ≤ W ⟨.weight, 0, key⟩ [e KL.Menu.line, e x] ∧ W ⟨.weight, 0, key⟩ [e KL.Menu.line, e x] ≤ b) ↔ Within W key n a b :=
  ⟨fun h v l j m => by simpa [ne, ne.symm] using h (update (update 0 KL.Menu.line v) x j) ((Ok.update (fun _ => Nat.zero_le _) (by simp; omega)).update (by omega)),
    fun h e he => h _ (by have := he KL.Menu.line; simp at this; omega) _ (by have := he x; omega)⟩
include k
/-- What holds by the words, by the masks of the lines, and by the rules on switches. -/
theorem both_hold (s : ∀ i < KL.Menu.layers, ∀ a ∈ KL.Menu.layerOnce served i, Nought a W) : ∀ a ∈ KL.Menu.both served, Nought a W := by
  obtain ⟨⟨p1, p2⟩, ⟨v1, v2⟩, wide, all⟩ := r.lines; have f := r.filing; have t := k.2.1; obtain ⟨_, _, _, -, u⟩ := r.sizes
  have bit {i place family kind} (h : Switching W i place family kind) : Nought (KL.Menu.bitRule (.leaf ⟨.weight, i, "mask/" ++ family ++ "/" ++ kind⟩ [.on [KL.Menu.unit]])) W :=
    fun e he => by rcases h.2 with h | h <;> simp [KL.Menu.bitRule, show e KL.Menu.unit = 0 from Nat.le_zero.1 (he _), h]
  simp only [KL.Menu.both, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range]
  refine ⟨⟨fun m o => masks_hold f t u m o _ (.head _), fun | 0, _ => ?_ | i + 1, lt => ?_⟩, fun i lt => ?_, ?_⟩
  · simpa [KL.Menu.switches, served, usual, lean, KL.Menu.Family.key] using fun q m => bit (switching_start f t q m)
  · have x q m z o := bit (switching_layer f t (i := i) (by omega) q m z o)
    cases far : Depth.far <;> simp only [kinds, far, List.forall_mem_cons, String.reduceAppend, List.cons_append, List.nil_append, if_true] at x <;>
      simp [KL.Menu.switches, served, usual, lean, KL.Menu.Family.key, KL.Menu.skips, far, x]
  · have x : ∀ F ∈ served, ∀ q ∈ F.parts, (q.2 = [q.1] ∨ ∃ a b, q.2 = [a, b]) ∧ ∃ y ∈ kinds, y.1 = F.name ∧ q.1 :: q.2 ⊆ y.2 := by
      cases far : Depth.far <;> simp [served, usual, lean, kinds, far, -Prod.forall, -Prod.exists]
    simp only [KL.Menu.Family.inside, List.forall_mem_flatMap, List.forall_mem_map]
    intro F m q o z j e he; obtain ⟨x, y, a, b, d⟩ := x F m q o
    have v z (j : z ∈ q.1 :: q.2) : ((F.switch (i + 1) z).val W e : 𝔽) = 0 ∨ ((F.switch (i + 1) z).val W e : 𝔽) = 1 := (b ▸ switching_layer f t lt y a z (d j)).2
    have := s i lt _ (.tail _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨F, m, .tail _ (List.mem_append_left _ (List.mem_map_of_mem o))⟩))) e he
    have two : (2 : 𝔽) ≠ 0 := by decide +kernel
    obtain x | ⟨_, _, x⟩ := x <;> simp only [x, List.mem_cons, List.not_mem_nil, or_false] at v j this <;> simp [KL.Menu.Family.partOf] at this ⊢ <;> grind
  have ends := r.ends; simp only [List.forall_mem_cons, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons, List.map_nil] at ends; obtain ⟨emb, head, -⟩ := ends
  have u1 := (List.forall_mem_append.1 p1.2.1.unmasked).1; have u2 := (List.forall_mem_append.1 p2.2.1.unmasked).1; rw [Unmasked.bare u1] at emb; rw [Unmasked.bare u2] at head
  have a := masking_model f t (.head _); have b := masking_model f t (.tail _ (.head _)); rw [wide] at emb head p1 p2
  have low η (i : InRange η) : let C := boundedOf "d0" 16 :: channelTail; (index channelTail η < 512 ∧ η (axis "d0" 16) < 16) ∧
      index (bare C) η = 512 * η (axis "d0" 16) + index channelTail η ∧ index (bare (boundedOf "head_byte" 3 :: C)) η = 8192 * η (axis "head_byte" 3) + index (bare C) η :=
    ⟨⟨index_lt (A := channelTail) i (by decide), i _ (by decide)⟩, congrArg (· * _ + _) (show volume channelTail = 512 by decide), congrArg (· * _ + _) volumes.1⟩
  have x := (all_both (P := fun v j => ¬Lit "d0" (j / 512) → W _ [v, j] = 0) p1).1 fun η i o => ((emb.val θ W k).2 η i).1.2 fun l => o (by
    obtain ⟨_, _, _⟩ := low η i; rw [show _ / 512 = η (axis "d0" 16) by omega]; exact (l _ (List.mem_append_right _ (.head _)) _ (.head _) :))
  have y := (all_both (P := fun v j => ¬(Lit "d0" (j % 8192 / 512) ∧ Lit "head_byte" (j / 8192)) → W _ [v, j] = 0) p2).1 fun η i o => ((head.val θ W k).2 η i).1.2 fun l => o (by
    obtain ⟨_, _, _⟩ := low η i
    rw [show _ / 512 = η (axis "d0" 16) by omega, show _ / 8192 = η (axis "head_byte" 3) by omega]
    exact ⟨(l _ (List.mem_append_right _ (.tail _ (.head _))) _ (.head _) :), (l _ (List.mem_append_right _ (.head _)) _ (.head _) :)⟩)
  simp only [List.forall_mem_cons, Nought, ← forall_and, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  intro e he; have : e KL.Menu.line ≤ KL.Menu.tokens - 1 := he _; have : e KL.Menu.channel ≤ 8191 := he _; have : e KL.Menu.byte ≤ 2 := he _
  have a := (a.star (e KL.Menu.channel) (by omega)).trans (a.bound.word (by omega)); have b := (b.star (e KL.Menu.byte) (by omega)).trans (b.bound.word (by omega))
  replace x := x (e KL.Menu.line) (by omega) (e KL.Menu.channel) (volumes.1 ▸ by omega)
  replace y := y (e KL.Menu.line) (by omega) (8192 * e KL.Menu.byte + e KL.Menu.channel) (volumes.2 ▸ by omega)
  rw [show _ % 8192 = e KL.Menu.channel by omega, show _ / 8192 = e KL.Menu.byte by omega] at y; simp only [String.reduceAppend, Nat.div_one] at a b
  by_cases Lit "d0" (e KL.Menu.channel / 512) <;> by_cases Lit "head_byte" (e KL.Menu.byte) <;>
    simp [KL.Menu.lines, KL.Menu.wide, KL.Menu.bytes, KL.Menu.Mask.on, KL.Menu.Mask.name, *]
attribute [local instance high] Depth.reach
omit r k in
def allRooms := rooms served ++ (turnRooms "" [cA] ++ turnRooms "wide/" broadPairs)
omit k in
theorem Ready.plain : Depth.plus = false ∧ Depth.fixed := by
  obtain ⟨_, _, _, -, u⟩ := r.sizes; have := u.made.1; revert this; generalize ‹Depth› = d; obtain ⟨_ | _ | _ | _⟩ := d <;> simp [Depth.parted, Depth.plus, Depth.fixed, Depth.least]
theorem all_rooms_pass : (Rules.all (allRooms.map (·.rules 0))).Passes [] W.weights ↔ ∀ q ∈ allRooms, Roomy q W := by
  let g : Group := { asks := allRooms.map (Cutting.ask [] Once.unmasked ·) }
  have ok : allRooms.all (Cutting.fits [] Once.unmasked ·) ∧ Apart [] 0 [g] := by
    simp only [g, allRooms, rooms, KL.Menu.lines, KL.Menu.line, r.lines.2.2.2, served]; generalize Depth.reach = R
    obtain ⟨_ | _⟩ := R <;> cases Depth.far <;> exact ⟨by same_terms, by same_terms, by same_terms⟩
  rw [passes_iff (gs := (·.casesOn [g] fun _ => [])) (fun U => ?_) (fun | 0 => ok.2 | _ + 1 => .nil) nofun k.1]
  · refine ⟨fun h => ?_, fun h => fun | 0 => List.forall_mem_singleton.2 ⟨W, ⟨k.1, rfl⟩, zeros_hold.2 nofun, by simpa only [g, List.forall_mem_map, met_plain]⟩ | _ + 1 => nofun⟩
    simpa only [g, List.forall_mem_map, met_plain] using ((Group.some_iff (ok.2.each g (.head _)) rfl k.1 nofun).1 (h 0 g (.head _))).2
  refine ((unmasked_iff (P := []) (by simp [Rules.all, Room.rules, room])).trans (Cutting.rooms_iff ok.1)).trans ?_
  exact ⟨fun h => fun | 0 => List.forall_mem_singleton.2 ⟨zeros_hold.2 nofun, h⟩ | _ + 1 => nofun, fun h => (h 0 g (.head _)).2⟩
theorem words_hold : (∀ q ∈ KL.Menu.numbers, Rules.Hold { within := [(⟨.weight, 0, "model/" ++ q.1⟩, [.on [KL.Menu.unit]], 0, 2 ^ q.2 - 1)] } W) ∧
    (∀ x ∈ turnRanges "" [cA], (x.rules 0).Hold W) ∧ ∀ x ∈ turnRanges "wide/" broadPairs, (x.rules 0).Hold W := by
  have num key (m : key ∈ modelNumbers) := @Reads.within _ _ _ _ [.on [KL.Menu.unit]] _ _ (k.2.1.numeral m).1 ((k.2.1.numeral m).2 (by simp)) k.1.small
  refine ⟨fun q m => ?_, ?_⟩
  · simp only [KL.Menu.numbers, r.plain.1] at m
    refine num _ (List.mem_append_left _ ?_) ?_ ⟨?_, rfl⟩ <;> revert q <;> decide +kernel
  have one {name shape swap n least most} {ixs : List KL.Spec.Ix} (h : Reads W n (.flat name shape swap) ∧ (Reading.flat name shape swap).Kept) (x : name.toList.take 5 ≠ "mask/".toList ∧
    wordRange name = (least, most) ∧ (-2 ^ 126 ≤ least ∧ most ≤ 2 ^ 126) ∧ shape = ixs.map (·.top + 1)) := h.1.within (h.2 x.1) k.1.small x.2.1 x.2.2
  have reads q a := And.intro (fun p b => k.2.1.turns q a p b _ (.head _)) fun p b => k.2.1.turns q a p b _ (.tail _ (.head _))
  simp only [turns, longest, turnRanges, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_cons (p := fun _ : _ × _ => _), String.reduceAppend] at reads ⊢
  generalize Depth.reach = R at reads ⊢; obtain ⟨-, a, b, d, -⟩ := reads
  refine ⟨⟨fun p m => one (a.1 p m) ?_, fun p m => one (d.1 p m) ?_, fun p m => one (b.1 p m) ?_, nofun⟩, fun p m => one (a.2 p m) ?_, fun p m => one (d.2 p m) ?_,
    fun p m => one (b.2 p m) ?_, nofun⟩ <;> revert p <;> obtain ⟨_ | _⟩ := R <;> decide +kernel
theorem ends_iff {b : Batch} (eight : b.cards = 8) : EndsFormat (KL.Menu.lined ⟨some c⟩ b) W.weights ↔ Within W "embedding/lines" 8192 (-Menu.embedded) (2 ^ 22 + 32639) ∧ Within W "head/lines" 24576 (-2 ^ 14) (2 ^ 14 - 1) ∧
    (∀ x < 2 ^ 18, 0 ≤ W ⟨.weight, 0, "head/unused"⟩ [x] ∧ W ⟨.weight, 0, "head/unused"⟩ [x] ≤ 1) ∧ (W ⟨.weight, 0, "head/unused"⟩ [0] : 𝔽) = 0 := by
  obtain ⟨_, _, _, -, u⟩ := r.sizes
  have gain := hold_one.1 ((words_hold r k).1 ("gain", 7) (by simp [KL.Menu.numbers])) 0 fun _ => Nat.zero_le _
  simp only [EndsFormat, KL.Ends.Model.Format, KL.Ends.Model.Short, KL.Ends.Model.lines, KL.Ends.Model.channels, KL.Ends.Model.inputs, KL.Ends.Model.gain, KL.Ends.Model.cap, KL.Menu.lined,
    KL.Ends.Model.narrowed, Body.narrowed, KL.Menu.entire, KL.Menu.laced, KL.Menu.body, KL.Menu.model, KL.Ends.Model.ofPair, r.lines.2.2.2, eight, u.made, r.plain.1, if_true, true_and, true_imp_iff]
  exact ⟨fun h => ⟨fun x l => (h x l).2.1, fun x l j m => ((h x l).2.2 j m).imp_right And.left, fun x l => (h x l).1.1, congrArg Int.cast ((h 0 (by decide)).1.2.1 (.inl rfl))⟩,
    fun ⟨a, b, d, z⟩ x l => ⟨⟨d x l, fun o => by
      obtain rfl := o.resolve_right (by omega); exact zero_of_le (Cutting.cast_nil.2 z) (le_trans (by decide) (d 0 l).1) ((d 0 l).2.trans (by decide)), fun o => by omega⟩,
      a x l, fun j m => ⟨(b x l j m).1, (b x l j m).2, gain, by simp⟩⟩⟩
theorem common_split {U} (t : Twin [] W U) : let V := ofWeights W.weights
    let Z h vs := let B := KL.Menu.both' h vs "within_" [.num 0]; [B.1 * (B.1 - KL.Ints.pow2 46), B.2, (KL.Menu.both' h vs "span_" [.num 0]).2]
    (KL.Menu.common served).Hold U ↔ (CommonSwitches c W.weights ∧ Within V "head/lines" 24576 (-2 ^ 14) (2 ^ 14 - 1) ∧
    (∀ x < 2 ^ 18, 0 ≤ V ⟨.weight, 0, "head/unused"⟩ [x] ∧ V ⟨.weight, 0, "head/unused"⟩ [x] ≤ 1) ∧ (∀ a ∈ Z "" [cA], Nought a V) ∧ (∀ a ∈ Z "wide/" broadPairs, Nought a V) ∧
    (Depth.far = false → ∀ i < KL.Menu.layers, Windowed i W.weights)) ∧ (Rules.all (allRooms.map (·.rules 0))).Hold U := by
  intro V Z; have all := r.lines.2.2.2; obtain ⟨_, _, _, -, u⟩ := r.sizes; have v : knows H [] θ V := k.plain
  have same {X : Rules} (x : X.reads [] []) : X.Hold U ↔ X.Hold V := by rw [← passes_plain x t.1, t.2]; exact passes_plain x v.1
  have y := k.twin t; have x := words_hold r y; have m := masks_hold r.filing y.2.1 u; have z := both_hold r y
  have nought {l} (h : Rules.reads [] [] { zero := l }) : (∀ a ∈ l, Nought a U) ↔ ∀ a ∈ l, Nought a V := by rw [← zeros_hold, same h, zeros_hold]
  have turn h vs (k : ∀ x ∈ turnRanges h vs, (x.rules 0).Hold U) : (turning h vs).Hold U ↔ (∀ a ∈ Z h vs, Nought a V) ∧ ∀ q ∈ turnRooms h vs, (q.rules 0).Hold U := by
    rw [turning, every_holds, List.forall_mem_cons, zeros_hold, nought rfl, List.forall_mem_append, List.forall_mem_map, List.forall_mem_map, and_iff_right k]
  have window i : (KL.Menu.windowed KL.Menu.shortest (i + 1)).Hold U ↔ Windowed i W.weights := (same rfl).trans (passes_plain rfl v.1).symm
  have layer i : (∀ a ∈ KL.Menu.layerOnce served i, Nought a U) ↔ _ := nought (by unfold KL.Menu.layerOnce served; cases Depth.far <;> split <;> same_terms)
  have bit : Rules.Hold { within := [(⟨.weight, 0, "head/unused"⟩, [.on [KL.Menu.line]], 0, 1)] } U ↔ ∀ x < 2 ^ 18, 0 ≤ V ⟨.weight, 0, "head/unused"⟩ [x] ∧ V ⟨.weight, 0, "head/unused"⟩ [x] ≤ 1 :=
    (same rfl).trans (hold_one.trans ⟨fun h x l => by simpa using h (update 0 KL.Menu.line x) (Ok.update (fun _ => Nat.zero_le _) (by simp; omega)),
      fun h e he => by simpa using h _ (by have := he KL.Menu.line; simp at this; omega)⟩)
  rw [KL.Menu.common, every_holds, List.forall_mem_cons, hold_parts, List.forall_mem_cons, List.forall_mem_cons, bit, same rfl, hold_one, CommonSwitches,
    ← nought (l := firstRules) rfl, ← within_two (x := KL.Menu.inputs) (n := 24576) all rfl nofun]
  replace m := fun q o a (i : a ∈ q.rules) => m q o a (.tail _ i)
  simp only [layer] at z
  cases far : Depth.far <;> simp only [allRooms, every_holds, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range, layer, KL.Menu.positions, r.plain.2, u.families,
    if_true, List.forall_mem_singleton, turn _ _ x.2.1, vals_cons, vals_nil, Ix.val_one, firstRules, eq_true x.1, eq_true m] <;>
    simp only [far, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false, List.forall_mem_cons (p := fun _ : Rules => _), List.forall_mem_map, List.mem_range,
      turn _ _ x.2.2, window, reduceCtorEq, List.not_mem_nil] <;> tauto
theorem common_passes {b : Batch} (eight : b.cards = 8) : let w := W.weights
    (KL.Menu.common (KL.Menu.families ⟨some c⟩)).Passes [] w ∧ EndsFormat (KL.Menu.lined ⟨some c⟩ b) w ↔
      CommonEnds c w ∧ CommonSwitches c w ∧ (Depth.far = false → ∀ i < KL.Menu.layers, Windowed i w) := by
  obtain ⟨_, _, _, -, u⟩ := r.sizes; have met := all_rooms_pass r k.plain; have ends : EndsFormat _ W.weights ↔ _ := ends_iff r k.plain eight
  have whole : (KL.Menu.common served).Passes [] W.weights ↔ _ ∧ _ :=
    ⟨fun ⟨U, a, b, h⟩ => ((common_split r k ⟨a, b⟩).1 h).imp_right fun h => met.1 ⟨U, a, b, h⟩, fun h => let ⟨U, a, b, o⟩ := met.2 h.2; ⟨U, a, b, (common_split r k ⟨a, b⟩).2 ⟨h.1, o⟩⟩⟩
  simp only [common_usual u, whole, ends, CommonEnds, EndsAt, Turning, allRooms, List.forall_mem_append]; tauto
end Readable.Menu.Said
