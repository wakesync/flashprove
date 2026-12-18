-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ends of a class whose requests share slots. -/
import Direct.MenuEndsOf
import Direct.MenuKinds
import Direct.SharingTold
import KL.Lineup
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu Function
open KL.Menu (Depth)
variable [Setting] [M : Outline] {B : Batch} {L : Starts} {Y : Sharing.V}
instance [K : Classy B] : Slotted := ⟨K.spanAxes, K.cards.2, zero_lt_one.trans K.slots.2, zero_lt_one.trans K.spans.2⟩
instance [K : Classy B] : @Slotted nearOutline := have K : Slotted := inferInstance; @Slotted.mk nearOutline K.spanAxes K.cards K.slots K.spans
omit M in
theorem Match.moved {D η e v a k} (m : Match D η e) (V : D.Valid) (i : (v, [a]) ∈ D) (lt : k < a.size) : Match D (update η a k) (update e v k) := by
  have p := List.perm_cons_erase i
  simpa using ((m.mono fun _ u => List.mem_of_mem_erase u).cons (V.reorder p.symm) (m.range.update lt)
    fun b n => update_of_ne (by simpa using n) ..).mono p.subset
theorem LeadsTo.public {y τ a} (h : LeadsTo y τ) (r : Tensor.reads.V a = []) : Tensor.reads.V (Sharing.read.V y a) = [] := by
  obtain ⟨u, e, k⟩ := h.plain; have ax := h.shows.1
  refine List.eq_nil_iff_forall_not_mem.2 fun i m => ?_
  obtain ⟨_, m, f, x, z⟩ := mem_reads.1 m; obtain ⟨s, m', rfl⟩ := List.mem_map.1 m
  have none {b : Tensor.V} {A C} (r : Tensor.reads.V b = []) : ∀ s ∈ (Tensor.rename.V b A C).terms, ∀ f ∈ s.factors, i ∉ f.1.reads := by
    simp only [Tensor.rename.V, TermOf.renamed.V, List.forall_mem_map]
    exact fun s m f x z => List.not_mem_nil (r ▸ mem_reads.2 ⟨s, m, f, x, z⟩)
  have one := none (b := y) (A := y.axes.drop 3) (C := [listedAxis]) (by simp [Tensor.reads.V, u])
  have two := none (A := [span]) (C := [listedAxis]) r
  obtain ⟨g, x, e⟩ : ∃ g ∈ s.factors, i ∈ g.1.reads := by
    obtain ⟨g, x', rfl⟩ := List.mem_map.1 x
    refine (List.mem_append.1 x').elim (⟨g, ·, z⟩) fun x => ?_
    obtain ⟨_, -, x⟩ := List.mem_filterMap.1 x; split at x <;> cases x; cases z
  obtain ⟨t, φ, c, ⟨p, -⟩ | ⟨-, p⟩, -⟩ | p := mul_cases (Sharing.onto.V y listedAxis) (Tensor.rename.V a [span] [listedAxis])
  · obtain ⟨_, q, p⟩ := form?_some p; cases k.symm.trans ((congrArg (·.terms.head!.factors.head!.1.kind) p).trans q)
  · have := axes_of_number p; rw [List.eq_nil_iff_forall_not_mem] at this
    exact this _ (List.mem_eraseDups.2 (List.mem_map_of_mem (show card ∈ y.axes by simp [ax, spans])))
  have o : Tensor.reads.V (Sharing.onto.V y listedAxis) = [] := by simp [Tensor.reads.V, Sharing.onto.V, Tensor.rename.V, TermOf.renamed.V, u]
  replace m : s ∈ (Sharing.onto.V y listedAxis * Tensor.rename.V a [span] [listedAxis]).terms := m'; rw [p] at m
  simp only [united, o, ne_eq, not_true, false_and, and_false, if_false, List.mem_flatMap, List.mem_map] at m
  obtain ⟨s₁, m₁, s₂, m₂, rfl⟩ := m
  refine (List.mem_append.1 x).elim (one _ m₁ _ · e) fun x => ?_
  obtain ⟨g, x', rfl⟩ := List.mem_map.1 x; exact two _ m₂ _ x' e
theorem valid_share [Lined] [Mannered] {E} [EndsFit E] : Dict.Valid ((E.channel, channels) :: ([(E.which, [Model.probe])] ++ rowDict E)) := Dict.valid _
variable [P : Packing]
theorem LaidOut.bare (h : LaidOut L Y) : LaidOut (M := nearOutline) L Y :=
  @LaidOut.mk _ nearOutline _ _ _ (@LeadsTo.mk _ nearOutline _ _ h.first.1 h.first.2 h.first.3)
    (@LeadsTo.mk _ nearOutline _ _ h.depth.1 h.depth.2 h.depth.3) h.listed
variable [K : Classy B]
theorem LaidOut.seated' (h : LaidOut L Y) (e : B.packed = P.packed) : Seated' B L (Sharing.seating.V Y) := by
  have first : B.first L = slotBatch.first L := by funext a s j; simp only [Batch.first, e]
  have o := Other.of listedAxis
  refine ⟨fun {x D a f} u V s n => .of (h.depth.read' u.has n) fun η e m => ?_, fun a n => ⟨fun v m => ?_, fun v m => ?_, h.depth.public⟩,
    fun _ => (makes_once' Names.bare).bind fun y t => .pure (And.intro (fun _ m => t.1.1 ▸ m)
      fun φ k => (t.2 φ fun θ => (k θ).val).2), fun {y ψ} s => ?_⟩
  · have at' {v a} (i : (v, [a]) ∈ tokDict B) : e v = η a := (m.get (s i)).trans index_one
    rw [u.2 _ _ (m.moved V (s (show (B.span, [span]) ∈ tokDict B by simp)) (h.depth.lt m.range)), fromFirst, first,
      at' (v := B.span) (a := span) (by simp), at' (v := B.card) (a := card) (by simp), at' (v := B.slot) (a := slot) (by simp)]
  · refine (mem_summed o.bare).2 ⟨mem_mul.2 ?_, by simpa using fun e : v = listedAxis => n v m (e ▸ Name.same)⟩
    by_cases c : v = span
    · exact .inl (by simp [Sharing.onto.V, Tensor.rename.V, h.depth.shows.1, spans, c, (Other.of entryAxis).span, bare_eq Names.bare])
    · exact .inr ((mem_rename Names.bare o.bare).2 ⟨v, m, by simp [newName, beq_false_of_ne c]⟩)
  · obtain ⟨m, c⟩ := (mem_summed o.bare).1 m; have e := Other.of entryAxis
    rcases mem_mul.1 m with i | i
    · rw [Sharing.onto.V, h.depth.shows.1] at i
      obtain ⟨w, j, rfl⟩ := (mem_rename (A := [entryAxis]) Names.bare o.bare).1 i
      by_cases k : w = entryAxis <;> simp [newName, beq_false_of_ne, k, spans, tokens, position_eq] at c j ⊢; tauto
    · obtain ⟨w, j, rfl⟩ := (mem_rename Names.bare o.bare).1 i
      by_cases k : w = span <;> simp [newName, beq_false_of_ne, k, j] at c ⊢
  have b : Bare (card :: slot :: [row, fold]) := fun v m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  refine Makes.bind (Makes.bind (makes_marking Names.bare) fun z t => (makes_once' b).mono fun w k => And.intro k.1 (k.2 _ fun θ => Has.val ?_))
    fun _ t => .pure (And.intro (fun _ m => t.1.1 ▸ m) t.2.2)
  have k := Other.of keySpan; have pos := zero_lt_one.trans K.spans.2
  have := ((s.2 θ).mul (h.first.read t (by simp only [List.forall_mem_cons, span, keySpan, spanAxis, axis]; simp; decide +kernel))).summed
    (A := [span, keySpan]) (Names.nodup _) Names.bare
  refine ⟨this.1, fun η r => (this.2 η r).trans (sumOn_congr r fun ξ q _ => ?_)⟩
  have lt : ξ keySpan < M.spans := q _ pos
  simp [index, k.span.symm, k.size, Nat.mul_add_div pos, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt, first]
omit M P K in
theorem gain_word {x : Both} (h : x.Reads ⟨.weight, 0, "model/gain"⟩ (.flat "model/gain" [1])) :
    (x.W ⟨.weight, 0, "model/gain"⟩ [0] : F) = wordOf "model/gain" 0 := h [0] (.cons Nat.one_pos .nil)
end Readable.Direct
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu Function
open KL.Menu (Depth)
variable [Setting] [Booked] [M : Outline] [Worded'] [P : Packing] {S : Ends.Model} [K : Classy S.toBatch] [@InSlots nearOutline _ S]
  [@Mannered nearOutline] [@Topped nearOutline _ S] [Gained S] [@Guarded _ nearOutline] [Limit "head_byte" 3] {H : Known}
abbrev nearText (turns : List (ℕ × Axis)) : Menu.Ends.V := ⟨nearOutline, turns, id, pure, pure, [], []⟩
theorem moves_near {turns} (out : S.body.outName = ⟨.cell, layers, "head/input"⟩) (probed : ∀ i, S.body.probedName i = ⟨.cell, i, "stream/x"⟩) :
    Moves (B := S.toBatch) (ns := M.slots) (nw := M.spans) (ax := M.spanAxes) (nearText turns) S H embedded (fun _ => True) (fun _ => True)
      (fun _ => True) (fun _ _ => True) (S.body.cappedEx S.toBatch) := by
  have t : Bare tokens := Names.bare; obtain ⟨c, -⟩ := broad_inputs (B := S.toBatch)
  refine ⟨fun y _ => .last (.made (.pure (Q := (· = y)) rfl) fun _ e => .pure (e ▸ .nil fun _ => And.right)),
    fun y _ => .last (.made (.pure (Q := (· = y)) rfl) fun _ e => .pure (e ▸ out ▸ .nil fun _ => And.right)), fun _ _ => .nil fun _ _ => trivial,
    fun i le y _ => Does.past (.pure (.nil fun x h => ⟨fun w live _ n s => ?_, fun caps k => ?_⟩))⟩
  · rw [probed]
    exact Is.share (M := nearOutline) rfl le n s (h.2.entire (.row (M := nearOutline) (by simp) (.one (.head _) .nil)) t.unmasked c.2) (.head _)
      (valid_share (M := nearOutline))
  · have p : Proper (Readable.bare tokens) := by rw [bare_eq t]; exact (Dict.valid (Seats.dict S.toBatch)).axes.of_sub (Names.nodup _) tok_axes.symm.subset
    have := (Val.self (θ := x.θ) k.1.1).named p t.unmasked.fitted (fun v m _ => (bare_eq t).symm ▸ k.2.1 m) (name := "caps")
    exact ⟨⟨this.1, fun _ _ u => t.unmasked.bounds ((bears_named p).1 u)⟩, fun η e m => (this.2 η m.range).trans (by
      dsimp only; rw [ind_pos t.unmasked.alive.many, one_mul]; exact k.1.2 η e m ⟨trivial, fun _ _ => trivial⟩)⟩
/-- **Requests that share slots.** -/
theorem ended_near {turns L Y} (out : S.body.outName = ⟨.cell, layers, "head/input"⟩) (probed : ∀ i, S.body.probedName i = ⟨.cell, i, "stream/x"⟩)
    (inputs : S.inputs = 3 * 8192) (book : EndsBooked) (laid : LaidOut L Y) (all : M.unshown = [] ∧ M.terms.prompted = none)
    (base : ∀ x, H x → Ends.Model.Shared S L x.W ∧ x.Reads ⟨.weight, 0, "model/gain"⟩ (.flat "model/gain" [1]))
    (cut : turns = Model.turns S.atOnce S.fewer) : Ended (nearText turns) (Sharing.seating.V Y) S.toBatch
      (ending (ns := M.slots) (nw := M.spans) (ax := M.spanAxes) S embedded (fun _ => True) (fun _ => True) (fun _ => True) fun _ _ => True)
      H (·.Rowed (M := nearOutline)) (·.Shared (M := nearOutline) L) inputByte (S.body.cappedEx S.toBatch) :=
  ended_of inputs book (LaidOut.seated (M := nearOutline) laid.bare) all.2 (fun x a => ⟨.shared (base x a).1, gain_word (base x a).2⟩) cut
    (fun a lt s => s.shared_iff (M := nearOutline) (base _ a).1 lt) (fun a => unveil_shared (M := nearOutline) (base _ a).1 all) (moves_near out probed)
end Readable.Direct
