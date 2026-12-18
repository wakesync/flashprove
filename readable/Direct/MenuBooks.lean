-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The weights that a class declares have the names and masks of the rules. -/
import Direct.MenuFit
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
variable [Setting] {α β : Type} {A C : Axes} {layer family kind : String} {i : ℕ}
/-- m leaves the state as it is. -/
def Still (m : RV α) (Q : α → Prop) : Prop := ∀ r n, Gives (m r) n fun y _ => y.2 = r ∧ Q y.1
namespace Still
variable {m : RV α} {Q Q' : α → Prop}
theorem pure {y} (h : Q y) : Still (pure y) Q := fun _ _ => .pure ⟨rfl, h⟩
theorem bind {k : α → RV β} {R} (h : Still m Q) (g : ∀ y, Q y → Still (k y) R) : Still (m >>= k) R := fun r n =>
  (h r n).bind fun y n' _ q => q.1 ▸ g _ q.2 y.2 n'
theorem mono (h : Still m Q) (g : ∀ y, Q y → Q' y) : Still m Q' := fun r n => (h r n).mono fun _ _ _ => .imp_right (g _)
theorem lift {m : V α} (h : Makes m Q) : Still (StateT.lift m) Q := fun _ n => (h n).bind fun _ _ _ q => .pure ⟨rfl, q⟩
theorem flatMapM {L : List α} {f : α → RV (List β)} {P : α → List β → Prop} (h : ∀ y ∈ L, Still (f y) (P y)) :
    Still (L.flatMapM f) fun z => ∃ zs, List.Forall₂ P L zs ∧ z = zs.flatten := by
  induction L with
  | nil => exact pure ⟨[], .nil, rfl⟩
  | cons y L ih =>
    rw [List.flatMapM_cons]
    exact (h y (.head _)).bind fun z p => (ih fun y m => h y (.tail _ m)).bind fun _ ⟨zs, q, e⟩ => pure ⟨z :: zs, .cons p q, e ▸ rfl⟩
theorem does [Booked] (h : Still m Q) : Does m fun y l => l = [] ∧ Q y := fun r n _ => (h r n).mono fun _ _ le q => ⟨[], q.1 ▸ .nil le, rfl, q.2⟩
end Still
theorem Makes.map' {m : V α} {Q} (h : Makes m Q) (φ : α → β) : Makes (m >>= fun y => Pure.pure (φ y)) fun z => ∃ y, Q y ∧ z = φ y := h.bind fun y q => .pure ⟨y, q, rfl⟩
theorem sized_append : Sized (A ++ C) ↔ Sized A ∧ Sized C := by simp only [Sized, fitted_append, List.forall_mem_append]; tauto
theorem sized_cons {a} (h : Sized [a]) (g : Sized A) : Sized (a :: A) := (sized_append (A := [a])).2 ⟨h, g⟩
theorem sized_bounded {name n mask} [h : Limit mask n] : Sized [boundedOf name n mask] := ⟨by simpa [Fitted, boundedOf, axis] using h.fits, by simp [boundedOf, axis]⟩
theorem groupsOf_bare {cut} : (Menu.groupsOf cut A).map Readable.bare = Menu.groupsOf cut (Readable.bare A) := by
  obtain ⟨l, s⟩ := cut
  have : Readable.bare (swapped s A) = swapped s (Readable.bare A) := by
    cases s; · rfl
    obtain _ | ⟨_, _ | _⟩ := A <;> rfl
  simp only [Menu.groupsOf, ← this]; generalize swapped s A = A
  induction l generalizing A with
  | nil => rfl
  | cons k l ih => simp [List.splitLengths_cons, ih, Readable.bare, List.map_take, List.map_drop]
variable [M : Outline]
theorem sized_laidOn [h : Switch layer family kind] (s : Sized A) : Sized (laidOn (kindView layer family kind) A) := by
  have k a (m : a ∈ laidOn (kindView layer family kind) A) : a ∈ A ∨ ∃ b ∈ A, a = { b with masks := b.masks ++ [switchOf (kindView layer family kind) b.size] } := by
    unfold laidOn at m; extract_lets j at m
    by_cases lt : j < A.length
    · exact (List.mem_or_eq_of_mem_set m).imp_right fun e => ⟨_, show A[j]! ∈ A by rw [getElem!_pos A j lt]; exact List.getElem_mem _, e⟩
    · exact .inl (by rwa [List.set_eq_of_length_le (by omega)] at m)
  refine ⟨fun a m => ?_, fun a m => ?_⟩ <;> obtain j | ⟨b, j, rfl⟩ := k a m
  exacts [s.1 a j, List.forall_mem_append.2 ⟨s.1 b j, List.forall_mem_singleton.2 (h.fits.switched one_pos rfl).1⟩, s.2 a j, s.2 b j]
/-- The shapes are those of the list, with masks that fit. -/
def Lists (layer family : String) (L : WeightList) (ws : List Model.Shape) : Prop := (∀ x ∈ ws, Sized (x.rows ++ x.columns)) ∧
  ∀ q ∈ L, ∃ x ∈ ws, x.name = s!"{layer}/{family}/{q.1}" ∧ x.rows ++ x.columns = laidOn (kindView layer family q.2.1) q.2.2.2
theorem Lists.of {L} {K : List (Menu.View × String × Axes × Axes × ℕ)} {path : String → String} (p : ∀ key, path key = s!"{layer}/{family}/{key}")
    (s : ∀ k ∈ K, Sized (laidOn k.1 (k.2.2.1 ++ k.2.2.2.1)))
    (h : (L.map fun q => (kindView layer family q.2.1, q.1, q.2.2.2)) ⊆ K.map fun k => (k.1, k.2.1, k.2.2.1 ++ k.2.2.2.1)) :
    Lists layer family L (K.map fun k => kindShape k.1 (path k.2.1) k.2.2.1 k.2.2.2.1 k.2.2.2.2) :=
  ⟨List.forall_mem_map.2 fun k m => (List.take_append_drop ..).symm ▸ s k m, fun q m => by
    obtain ⟨k, j, e⟩ := List.mem_map.1 (h (List.mem_map_of_mem m)); obtain ⟨a, b, c⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
    exact ⟨_, List.mem_map_of_mem j, by rw [← b]; exact p _, by rw [← a, ← c]; exact List.take_append_drop ..⟩⟩
variable [Depth] {B : Batch} [S : Classy B] [Fact Sane] [Menu.Reach]
local macro "bound" : tactic => `(tactic| repeat (refine makes_bounded.bind ?_; rintro _ ⟨e, _⟩; subst e))
include S
theorem sized_channels : Sized channels := by
  have := S.wide; rw [S.channels]; exact sized_cons sized_bounded (Bare.sized (by unfold Bare; decide))
/-- Lists of axes whose masks fit. -/
local macro "sized" : tactic => `(tactic| repeat' first
  | with_reducible first | exact sized_channels | refine sized_append.2 ⟨?_, ?_⟩ | exact sized_nil
  | (apply sized_cons; · first | exact sized_bounded | exact Bare.sized (List.forall_mem_singleton.2 ⟨rfl, rfl⟩)) | exact Bare.sized Names.bare
  | exact Bare.sized (by unfold Bare Hybrid.plain; simp [axis]))
theorem makes_ints : Makes (Integer.declared.V i) fun ws => Lists s!"layer{i}" "ints" (intsWeights s!"layer{i}") ws ∧
    (∀ q ∈ modelMasks.extract 2 6, Limit q.2.1 q.2.2.1) ∧ ∀ q ∈ layerMasks.extract 1 3, Limit (s!"layer{i}" ++ "/" ++ q.1) q.2 := by
  unfold Integer.declared.V; generalize s!"layer{i}" = layer
  have a : Makes Integer.axles.V fun X => X = intsAxles ∧ Limit "query" 16 ∧ Limit "head0" 8 ∧ Limit "expert0" 16 := by
    rw [Integer.axles.V, S.cards.2]; bound; exact .pure ⟨rfl, ‹_›, ‹_›, ‹_›⟩
  have b : Makes Integer.routed.V fun X => X = intsRouted ++ inGroup ∧ Limit "routed0_groups" 64 := by
    simp only [Integer.routed.V, inParts.V, List.mapM_cons, List.mapM_nil]; bound; exact .pure ⟨rfl, ‹_›⟩
  have c : Makes (Integer.dense.V layer) fun X => X = intsDense layer ++ inGroup ∧ Limit (layer ++ "/dense") 4 ∧ Limit (layer ++ "/dense_groups") 64 :=
    makes_parts.bind fun _ e => .pure (by simp only [e.1, intsDense, toString, String.append_assoc] at e ⊢; exact ⟨rfl, e.2⟩)
  refine a.bind ?_; rintro _ ⟨rfl, _, _, _⟩; refine c.bind ?_; rintro _ ⟨rfl, _, _⟩; refine b.bind ?_; rintro _ ⟨rfl, _⟩
  iterate 2 refine makes_view.bind ?_; rintro _ ⟨rfl, _ : Switch layer "ints" _⟩
  refine (congrArg (Makes · _) (List.mapM_pure (f := fun k : Menu.View × String × Axes × Axes × ℕ => kindShape k.1 _ k.2.2.1 k.2.2.2.1 k.2.2.2.2))).mpr (.pure ⟨.of (fun _ => rfl) ?_ (List.Subset.refl _), ?_, ?_⟩)
  · simp only [List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons, intsAxles, Axles.queries, Axles.keys, intsHeads, intsExperts, intsDense, intsRouted, Menu.coded]
    repeat' with_reducible first | apply And.intro | apply sized_laidOn | exact List.forall_mem_nil _
    all_goals sized
  · simp [modelMasks, *]
  · simp [layerMasks, String.append_assoc, *]
theorem makes_wide : Makes (Broad.declared.V i) fun ws => Lists s!"layer{i}" "wide" (wideWeights s!"layer{i}") ws ∧
    (∀ q ∈ modelMasks.drop 14, Limit q.2.1 q.2.2.1) ∧ ∀ q ∈ layerMasks.drop 3, Limit (s!"layer{i}" ++ "/" ++ q.1) q.2 := by
  unfold Broad.declared.V; generalize s!"layer{i}" = layer
  have a : Makes Broad.axles.V fun X => X = wideAxles ∧ Limit "wide_head0" 32 ∧ Limit "wide_expert" 32 := by
    rw [Broad.axles.V, S.cards.2]; bound; exact .pure ⟨rfl, ‹_›, ‹_›⟩
  have b : Makes Broad.routed.V fun X => X = boundedOf "wide_group" 64 :: inGroup ∧ Limit "wide_group" 64 := by bound; exact .pure ⟨rfl, ‹_›⟩
  have c : Makes (Broad.dense.V layer) fun X => X = wideDense layer ++ inGroup ∧ Limit (layer ++ "/wide/dense") 4 ∧ Limit (layer ++ "/wide/dense_groups") 64 :=
    makes_parts.bind fun _ e => .pure (by simp only [e.1, wideDense, toString, String.append_assoc] at e ⊢; exact ⟨rfl, e.2⟩)
  refine a.bind ?_; rintro _ ⟨rfl, _, _⟩; refine c.bind ?_; rintro _ ⟨rfl, _, _⟩
  refine Makes.bind (Q := fun _ => Limit (layer ++ "/wide/chosen") 8) (makes_bounded.bind fun _ h => .pure h.2) fun _ _ => b.bind ?_; rintro _ ⟨rfl, _⟩
  iterate 4 refine makes_view.bind ?_; rintro _ ⟨rfl, _ : Switch layer "wide" _⟩
  refine (congrArg (Makes · _) (List.mapM_pure (f := fun k : Menu.View × String × Axes × Axes × ℕ => kindShape k.1 _ k.2.2.1 k.2.2.2.1 k.2.2.2.2))).mpr (.pure ⟨.of (fun _ => rfl) ?_ ?_, ?_, ?_⟩)
  · simp only [List.map, List.cons_append, List.nil_append, List.forall_mem_cons, wideAxles, Axles.queries, Axles.keys, wideDense, Menu.coded]
    repeat' with_reducible first | apply And.intro | apply sized_laidOn | exact List.forall_mem_nil _
    all_goals sized
  · simp only [wideWeights, blockWeights, List.map, List.cons_append, List.nil_append, List.cons_subset, List.nil_subset, and_true]
    repeat' constructor
  · simp [modelMasks, *]
  · simp [layerMasks, String.append_assoc, *]
omit S in
/-- The bytes of the hybrid family's weights. -/
def Bytes (i : ℕ) (ws : List Model.Shape) : Prop := ∀ q ∈ ((superWeights (B := superBounds) s!"layer{i}").map (·.1)).zip [1, 2, 3, 1, 2, 3, 1, 1, 1, 1, 3, 3, 3, 1,
  1, 2, 2, 2, 2, 3, 2, 1, 3, 2, 2, 1, 1, 2, 1, 2, 2, 2, 3, 1, 2, 2, 3, 3, 2, 3], (s!"layer{i}/super/{q.1}", 8 * q.2) ∈ ws.map fun x => (x.name, x.bits)
theorem still_super (b : ∀ q ∈ modelMasks.extract 6 14, Limit q.2.1 q.2.2.1) : Still (Hybrid.declared.V (B := superBounds) i) fun ws =>
    Lists s!"layer{i}" "super" (superWeights (B := superBounds) s!"layer{i}") ws ∧ Limit (s!"layer{i}" ++ "/bytes") 3 ∧ Bytes i ws := by
  refine (Still.lift makes_bounded).bind ?_; rintro _ ⟨rfl, bytes⟩
  let φ (k : Menu.View × String × Axes × Axes × ℕ) := kindShape k.1 s!"layer{i}/super/{k.2.1}" k.2.2.1 k.2.2.2.1 k.2.2.2.2
  refine (Still.flatMapM (P := fun y z => Switch s!"layer{i}" "super" y.1 ∧ z = (y.2.map (kindView s!"layer{i}" "super" y.1, ·)).map φ) fun y _ =>
    (Still.lift makes_view).bind ?_).mono ?_
  · rintro _ ⟨rfl, w⟩; exact (congrArg (Still · _) (List.mapM_pure (f := fun q => φ (_, q)))).mpr (.pure ⟨w, by rw [List.map_map]; rfl⟩)
  rintro _ ⟨zs, h, rfl⟩
  replace bytes : Limit (s!"layer{i}" ++ "/bytes") 3 := by simpa only [toString, String.append_assoc] using bytes
  simp only [modelMasks, List.extract, List.drop, List.take, List.forall_mem_cons] at b
  obtain ⟨_, _, _, _, _, _, _, _, -⟩ := b
  obtain _ | ⟨⟨_, rfl⟩, _ | ⟨⟨_, rfl⟩, _ | ⟨⟨_, rfl⟩, _ | ⟨⟨_, rfl⟩, _ | ⟨⟨_, rfl⟩, ⟨⟩⟩⟩⟩⟩⟩ := h
  rw [List.flatten_cons, List.flatten_cons, List.flatten_cons, List.flatten_cons, List.flatten_singleton]; simp only [← List.map_append (f := φ)]
  refine ⟨.of (fun _ => by simp [toString, String.append_assoc]) ?_ ?_, bytes, fun _ m => List.mem_map_of_mem (f := fun q : String × ℕ => (s!"layer{i}/super/{q.1}", 8 * q.2)) m⟩
  · simp only [List.map, List.cons_append, List.nil_append, List.forall_mem_cons, Hybrid.mixerHeads, Hybrid.featureAxes, Hybrid.D, Hybrid.queries, Hybrid.expertAxes,
      Hybrid.routedNeurons, Hybrid.sharedNeurons, Hybrid.Bounds.group, Hybrid.Bounds.member, Hybrid.Bounds.keyHead, Hybrid.Bounds.query, Hybrid.Bounds.expert,
      Hybrid.Bounds.neuron, Hybrid.Bounds.shared]
    repeat' with_reducible first | apply And.intro | apply sized_laidOn | exact List.forall_mem_nil _
    all_goals sized
  · have c := S.channels; clear * - c; cases M; dsimp only [Outline.channels] at c; subst c; exact List.Subset.refl _
omit S in
def Declares (i : ℕ) (ws : List Model.Shape) : Prop :=
    (Lists s!"layer{i}" "ints" (intsWeights s!"layer{i}") ws ∧ Lists s!"layer{i}" "super" (superWeights (B := superBounds) s!"layer{i}") ws ∧
      Lists s!"layer{i}" "wide" (wideWeights s!"layer{i}") ws) ∧
    (∀ q ∈ modelMasks.drop 2, Limit q.2.1 q.2.2.1) ∧ (∀ q ∈ layerMasks, Limit (s!"layer{i}" ++ "/" ++ q.1) q.2) ∧ Bytes i ws
theorem still_declared (b : ∀ q ∈ modelMasks.extract 6 14, Limit q.2.1 q.2.2.1) : Still (@Menu.declared.V _ _ superBounds i) (Declares i) :=
  (Still.lift makes_ints).bind fun _ x => (still_super b).bind fun _ y => (Still.lift makes_wide).bind fun _ z => .pure <|
    have s := List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨x.1.1, y.1.1⟩, z.1.1⟩
    ⟨⟨⟨s, fun q m => (x.1.2 q m).imp fun _ => .imp_left fun j => by simp [j]⟩, ⟨s, fun q m => (y.1.2 q m).imp fun _ => .imp_left fun j => by simp [j]⟩,
      s, fun q m => (z.1.2 q m).imp fun _ => .imp_left fun j => by simp [j]⟩,
    List.forall_mem_append.2 ⟨x.2.1, List.forall_mem_append.2 ⟨b, z.2.1⟩⟩,
    List.forall_mem_cons.2 ⟨String.append_assoc.symm ▸ y.2.1, List.forall_mem_append.2 ⟨x.2.2, z.2.2⟩⟩, fun q m => List.map_subset _ (fun _ j => by simp [j]) (y.2.2 q m)⟩
theorem still_quiet [Hybrid.Bounds] : Still (Menu.declared.V i) fun _ => True :=
  (Still.lift makes_ints).bind fun _ _ => Still.bind (Q := fun _ => True) ((Still.lift makes_bounded).bind fun _ _ =>
    (Still.flatMapM (P := fun _ _ => True) fun y _ => (Still.lift makes_view).bind fun m _ => (congrArg (Still · _) (List.mapM_pure
      (f := fun q : String × Axes × Axes × ℕ => kindShape m _ q.2.1 q.2.2.1 q.2.2.2))).mpr (.pure trivial)).mono fun _ _ => trivial)
    fun _ _ => (Still.lift makes_wide).bind fun _ _ => .pure trivial
theorem makes_bounds : Makes Hybrid.bounds.V fun b => b = superBounds ∧ ∀ q ∈ modelMasks.extract 6 14, Limit q.2.1 q.2.2.1 := by
  simp only [Hybrid.bounds.V, S.cards.2, inParts.V, List.mapM_cons, List.mapM_nil]; bound; exact .pure ⟨rfl, by simp_all [modelMasks]⟩
omit S in
theorem Lists.booked {ws ws' L lead first cuts has Format κ j} (h : Lists s!"layer{i}" family L ws) (s : ws ⊆ ws') (lt : i < layers) (a : (family, lead, first, cuts) ∈ families)
    (e : j = i + first) (k : ∀ key ∈ L.map (·.1), κ key = lead ++ key)
    (c : (L.map fun q => some q.2.2.1) = L.map fun q => (cuts.lookup q.1).map (Menu.groupsOf · q.2.2.2)) :
    @BookedAt _ _ (classBooks ws' has Format) κ s!"layer{i}" family j L := fun q m => by
  obtain ⟨x, w, n, u⟩ := h.2 q m; obtain ⟨cut, p, g⟩ := Option.map_eq_some_iff.1 (List.map_inj_left.1 c q m).symm
  exact ⟨x, s w, cut, n, e ▸ k _ (List.mem_map_of_mem m) ▸ booked_layer lt a (mem_of_lookup p), u.symm, by rw [groupsOf_bare, bare_laidOn, ← groupsOf_bare, g]⟩
theorem still_oracles' (lines : embeddingLines.length = 5 ∧ Bare embeddingLines) (some : 0 < layers) (b : ∀ q ∈ modelMasks.extract 6 14, Limit q.2.1 q.2.2.1) :
    Still (@oracles.V _ _ superBounds) fun y => Limited ∧ (∀ x ∈ y.flatMap (·.2), Sized (x.rows ++ x.columns)) ∧
      ∀ has Format, @AllBooked _ _ _ (classBooks (y.flatMap (·.2)) has Format) ∧ (∀ i < layers, Bytes i (y.flatMap (·.2))) ∧
        [("embedding/lines", 24), ("head/lines", 16), ("head/unused", 8)] ⊆ (y.flatMap (·.2)).map fun x => (x.name, x.bits) := by
  unfold oracles.V
  have lag key : lag key ≤ 4 := by unfold lag; split_ifs <;> omega
  refine Still.bind (Still.flatMapM (P := fun i (z : List (ℕ × Model.Shape)) => Declares i (z.map (·.2)) ∧ ∀ p ∈ z, p.1 < (layers + 5) / 2) fun i m => ?_) ?_
  · refine (still_declared (i := i) b).bind fun ws q => .pure ⟨by simpa [Function.comp_def] using q, List.forall_mem_map.2 fun x _ => ?_⟩
    have := List.mem_range.1 m; have := lag (x.name.drop s!"layer{i}/".length).toString; dsimp only; split; · omega
    rw [max_lt_iff]; omega
  rintro _ ⟨zs, h, rfl⟩
  have inputs : Makes headInputs.V fun A => A = boundedOf "head_byte" 3 :: channels ∧ Limit "head_byte" 3 := by bound; exact .pure ⟨rfl, ‹_›⟩
  refine (Still.lift (inputs.map' _)).bind ?_
  rintro _ ⟨_, ⟨rfl, head⟩, rfl⟩
  have len := h.length_eq; rw [List.length_range] at len
  replace h i (lt : i < layers) : Declares i (zs[i].map (·.2)) ∧ ∀ p ∈ zs[i], p.1 < (layers + 5) / 2 := by simpa using h.get (i := i) (by simpa) (len ▸ lt)
  refine .pure ⟨⟨List.forall_mem_cons.2 ⟨S.wide, List.forall_mem_cons.2 ⟨head, (h 0 some).1.2.1⟩⟩, fun i lt => (h i lt).1.2.2.1⟩, ?_, fun has Format => ?_⟩
  · rw [List.flatMap_append, List.forall_mem_append]; constructor
    · have := lines.2.sized; have o : Sized ownedLines := Bare.sized (List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, fun a m => lines.2 a (List.mem_of_mem_tail m)⟩)
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.forall_mem_cons, ← List.append_assoc, List.take_append_drop, ← List.drop_one]
      exact ⟨sized_append.2 ⟨o, sized_channels⟩, sized_append.2 ⟨this, sized_cons sized_bounded sized_channels⟩, this, nofun⟩
    · simp only [List.forall_mem_flatMap, List.forall_mem_map, List.mem_filter, List.mem_flatten]
      rintro k - p ⟨⟨z, m, j⟩, -⟩; obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
      exact (h i (len ▸ lt)).1.1.1.1 _ (List.mem_map_of_mem j)
  generalize e : List.flatMap _ _ = ws
  have sub i (lt : i < layers) : zs[i].map (·.2) ⊆ ws := List.forall_mem_map.2 fun p m => e ▸ List.mem_flatMap.2
    ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 ((h i lt).2 p m))),
      List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_flatten.2 ⟨_, List.getElem_mem _, m⟩, by simp⟩)⟩
  have c := S.channels; obtain ⟨_, _, _, _, _, E⟩ : ∃ a b c d e, embeddingLines = [a, b, c, d, e] := by
    obtain ⟨l, -⟩ := lines; revert l; rcases embeddingLines with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> simp
  have ends {x} := (congrArg (x ∈ ·) e).mp
  let _ := classBooks ws has Format
  refine ⟨⟨fun i lt => (h i lt).1.1.1.booked (sub i lt) lt (.head _) rfl (by simp) ?_,
    fun i lt => (h i lt).1.1.2.1.booked (sub i lt) lt (.tail _ (.head _)) (by omega) (by simp) ?_,
    fun i lt => (h i lt).1.1.2.2.booked (sub i lt) lt (.tail _ (.tail _ (.head _))) rfl (by
      rw [show List.map _ _ = ["q", "k", "v", "first_k", "first_v", "o", "gate", "up", "down", "router", "routed_gate", "routed_up", "routed_down", "second_o",
        "second_down"] from rfl]; decide +kernel) ?_,
    ⟨_, ends (.head _), _, rfl, booked_end (.head _), by rw [← List.append_assoc, List.take_append_drop], by rw [ownedLines, E, c]; rfl⟩,
    ⟨_, ends (.tail _ (.head _)), _, rfl, booked_end (.tail _ (.head _)), by rw [← List.append_assoc, List.take_append_drop], by rw [E, c]; rfl⟩,
    ⟨_, ends (.tail _ (.tail _ (.head _))), _, rfl, booked_end (.tail _ (.tail _ (.head _))), by rw [E]; rfl, by rw [E]; rfl⟩⟩,
    fun i lt q m => List.map_subset _ (sub i lt) ((h i lt).1.2.2.2 q m), e ▸ List.subset_append_left ..⟩
  all_goals generalize s!"layer{i}" = layer; clear * - c; cases M; dsimp only [Outline.channels] at c; subst c; rfl
theorem still_oracles (lines : embeddingLines.length = 5 ∧ Bare embeddingLines) (some : 0 < layers) (b : ∀ q ∈ modelMasks.extract 6 14, Limit q.2.1 q.2.2.1) :
    Still (@oracles.V _ _ superBounds) fun y => Limited ∧ (∀ x ∈ y.flatMap (·.2), Sized (x.rows ++ x.columns)) ∧
      ∀ has Format, @AllBooked _ _ _ (classBooks (y.flatMap (·.2)) has Format) := (still_oracles' lines some b).mono fun _ h => ⟨h.1, h.2.1, (h.2.2 · · |>.1)⟩
theorem gives_oracles (lines : embeddingLines.length = 5 ∧ Bare embeddingLines) (some : 0 < layers) (b : ∀ q ∈ modelMasks.extract 6 14, Limit q.2.1 q.2.2.1) {r n} :
    Gives (@oracles.V _ _ superBounds r) n fun y _ => y.2 = r ∧ Limited ∧ (∀ x ∈ y.1.flatMap (·.2), Sized (x.rows ++ x.columns)) ∧
      ∀ has Format, @AllBooked _ _ _ (classBooks (y.1.flatMap (·.2)) has Format) := still_oracles lines some b r n
end Readable.Direct
