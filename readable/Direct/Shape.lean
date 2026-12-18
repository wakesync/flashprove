-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes of the function differ by their names, and stand for the variables of its rules (KL.Ten). -/
import Direct.Match
import Protocol.Shape
namespace Readable.Direct
set_option linter.unusedSimpArgs false
open KL KL.Spec Model

/-- A name without the size that it may end in; names that never meet are one. -/
def stem (s : String) : List Char :=
  match ["plane", "head_slot", "listed_span", "limb", "gauge", "entry", "chunks", "pairs"].find? (·.toList <+: s.toList) with
  | some p => if p = "entry" ∧ s = "entry0" then s.toList else p.toList
  | none => if s = "two" then "three".toList else if "dense".toList <+: s.toList then "neurons".toList ++ s.toList.drop 5 else s.toList
class Name (a : Axis) (s : outParam String) : Prop where
  (same : stem a.name = stem s) (bare : a.copy = 0 ∧ a.masks = [])
class Names (A : Axes) (l : outParam (List String)) : Prop where
  (sub : (A.map (stem ·.name)).Sublist (l.map stem)) (bare : Bare A)
variable {A B : Axes} {l k : List String}
instance (priority := low) {s n} : Name (axis s n) s := ⟨rfl, rfl, rfl⟩
instance : Names [] [] := ⟨.slnil, nofun⟩
instance {a s} [x : Name a s] [y : Names A l] : Names (a :: A) (s :: l) :=
  ⟨by simpa [x.same] using y.sub, List.forall_mem_cons.2 ⟨x.bare, y.bare⟩⟩
instance [x : Names A l] [y : Names B k] : Names (A ++ B) (l ++ k) :=
  ⟨by simpa using x.sub.append y.sub, List.forall_mem_append.2 ⟨x.bare, y.bare⟩⟩
theorem Names.of_sub [x : Names A l] (h : B.Sublist A) : Names B l := ⟨(h.map _).trans x.sub, fun a m => x.bare a (h.subset m)⟩
theorem Names.of_eq (h : A.map (stem ·.name) = l.map stem) (b : Bare A) : Names A l := ⟨h ▸ .refl _, b⟩
theorem Names.nodup (A) [x : Names A l] (h : (l.map stem).Nodup := by decide +kernel) : A.Nodup := (h.sublist x.sub).of_map _
theorem Names.disjoint (A B) [Names A l] [Names B k] (h : ((l ++ k).map stem).Nodup := by decide +kernel) : ∀ a ∈ A, a ∉ B :=
  fun a m n => (List.nodup_append.1 (Names.nodup (A ++ B) h)).2.2 a m a n rfl
theorem Name.of_stem (p : String) {n} (s : String) (h : ∀ s, stem (p ++ s) = stem p := by intro; simp [stem]) :
    Name (axis (p ++ s) n) p := ⟨h s, rfl, rfl⟩
/-- The variable has that number, and as many indices as the axes. -/
class Stands (v : Var) (A : Axes) (n : outParam ℕ) : Prop where
  (name : v.name = n) (size : Readable.volume A = v.top + 1)
class Listed (D : Dict) (vars : outParam (List ℕ)) (l : outParam (List String)) : Prop where
  (vars : (D.map (·.1.name)).Sublist vars) (names : Names D.axes l) (size : ∀ q ∈ D, Readable.volume q.2 = q.1.top + 1)
instance : Listed [] [] [] := ⟨.slnil, ⟨.slnil, nofun⟩, nofun⟩
instance {v n D vs} [x : Stands v A n] [Names A l] [y : Listed D vs k] : Listed ((v, A) :: D) (n :: vs) (l ++ k) :=
  have := y.names; ⟨by simpa [x.name] using y.vars, inferInstanceAs (Names (A ++ D.axes) _), List.forall_mem_cons.2 ⟨x.size, y.size⟩⟩
instance {D E us vs} [x : Listed D us l] [y : Listed E vs k] : Listed (D ++ E) (us ++ vs) (l ++ k) :=
  have := x.names; have := y.names
  ⟨by simpa using x.vars.append y.vars, by rw [Dict.axes, List.flatMap_append]; exact inferInstanceAs (Names (D.axes ++ E.axes) _),
    List.forall_mem_append.2 ⟨x.size, y.size⟩⟩
theorem Dict.valid (D : Dict) {vs} [x : Listed D vs l] (h : vs.Nodup ∧ (l.map stem).Nodup := by decide +kernel) : D.Valid :=
  have := x.names
  ⟨List.Nodup.of_map (·.name) (by simpa [Function.comp_def] using h.1.sublist x.vars), Names.nodup _ h.2, x.names.bare, x.size⟩

theorem largestDivisor_dvd {n limit} (h : 0 < limit) : largestDivisor n limit ∣ n := Nat.findGreatest_spec (P := (· ∣ n)) h (one_dvd n)
theorem largestDivisor_eq {n limit} (h : limit ∣ n) : largestDivisor n limit = limit := Nat.findGreatest_eq h
theorem volume_splitAxis {name n limits} (h : ∀ x ∈ limits, 0 < x) : Readable.volume (splitAxis name n limits) = n := by
  have (l : List ℕ) (f : ℕ → String) : Readable.volume (l.mapIdx fun i size => axis (f i) size) = l.prod := by
    induction l generalizing f with
    | nil => rfl
    | cons x l ih => rw [List.mapIdx_cons, volume_cons, ih fun i => f (i + 1)]; rfl
  rw [splitAxis, this]
  induction limits with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons, List.prod_cons, List.prod_cons, ← mul_assoc, Nat.div_mul_cancel (largestDivisor_dvd (h x (by simp)))]
    exact ih fun y m => h y (by simp [m])
macro "names_of" : term => `(Names.of_eq (by simp only [splitAxis, cutLines, Model.lane, axis, List.mapIdx_cons, List.mapIdx_nil, List.foldr, List.map, List.take, List.drop]; try decide +kernel)
  (by simp [Bare, splitAxis, cutLines, Model.lane, axis, List.mapIdx_cons]))
instance : Name lane "v_lane" := ⟨rfl, rfl, rfl⟩
instance : Name pos "pos" := ⟨rfl, rfl, rfl⟩
instance : Name probe "probe" := ⟨rfl, rfl, rfl⟩
instance : Name state "pattern_state" := ⟨rfl, rfl, rfl⟩
instance : Name three "three" := ⟨rfl, rfl, rfl⟩
instance : Name pair "pair" := ⟨rfl, rfl, rfl⟩
instance : Names coordinate ["c0", "c1"] := by unfold coordinate; exact names_of
instance : Stands Spec.pos [pos] 3 := ⟨rfl, rfl⟩
instance : Stands Llama.pA [pair] 13 := ⟨rfl, rfl⟩
instance : Stands Llama.cA coordinate 14 := ⟨rfl, volume_splitAxis (by simp)⟩
section
variable [M : Outline]
instance {s} : Name (cardAxis s) s := ⟨rfl, rfl, rfl⟩
instance : Name card "card" := ⟨rfl, rfl, rfl⟩
instance : Name owner "owner" := ⟨rfl, rfl, rfl⟩
instance : Name slot "slot" := ⟨rfl, rfl, rfl⟩
instance : Name span "span" := ⟨rfl, rfl, rfl⟩
instance : Name piece "piece" := ⟨rfl, rfl, rfl⟩
instance : Name pattern "pattern" := ⟨rfl, rfl, rfl⟩
instance : Names guardLines ["guard_share", "guard_line"] := by unfold guardLines; infer_instance
abbrev spanNames := ["span", "high", "in_chunk", "quarter0", "quarter1", "request_span"]
/-- How the tokens of the text are those of the batch B. -/
class Seats (B : Batch) where
  (dict : Dict) (groups : List Axes)
  listed : Listed dict [1, 0, 2, 3] ("slot" :: "card" :: spanNames ++ ["pos"])
  spells : Spells dict B.token groups
  axes : groups.flatten.Perm tokens
  spans : Names M.spanAxes spanNames
attribute [instance] Seats.listed
omit M in
theorem Names.wider [x : Names A l] (h : l.Sublist k := by decide +kernel) : Names A k := ⟨x.sub.trans (h.map _), x.bare⟩
/-- The lines of the head, and the names of the other axes of the ends. -/
class Lined where
  head : Axes
  stream : Names channels ["part", "d0", "d1", "d2", "d3", "d4", "d"]
  embedding : ∃ b p e, embeddingLines = [axis "v_part" M.cards, axis "v_block" b, axis "v_piece" p, axis "v_entry" e, Model.lane]
  names : Names head ["h_group", "h_block", "h_piece", "h_entry", "v_part", "v_block", "v_piece", "v_entry", "v_lane"]
  shape : ∃ a b c d, head = [a, b, c, d, Model.lane] ∧ a.isCard = false
attribute [instance] Lined.stream Lined.names
abbrev headAxes [Lined] : Axes := Lined.head
instance [x : Lined] : Names embeddingLines ["v_part", "v_block", "v_piece", "v_entry", "v_lane"] := by
  obtain ⟨_, _, _, e⟩ := x.embedding; rw [e]; infer_instance
omit M in
/-- Whether requests share slots. -/
class Packing where
  packed : Bool
abbrev slotBatch [P : Packing] : Batch := ⟨M.cards, M.slots, M.spans, P.packed⟩
/-- A request lies in a slot of a card. -/
class Slotted : Prop where
  (spanAxes : M.spanAxes = [span]) (cards : M.cards = 8) (slots : 0 < M.slots) (spans : 0 < M.spans)
variable [S : Slotted]
theorem position_eq : position = [span, pos] := congrArg (· ++ [Model.pos]) S.spanAxes
instance : Names position ["span", "pos"] := by rw [position_eq]; infer_instance
@[reducible] def seatsOf (B : Batch) (h : B.cards = M.cards ∧ B.slots = M.slots ∧ B.spans = M.spans) : Seats B where
  dict := [(B.slot, [slot]), (B.card, [card]), (B.span, [span]), (Spec.pos, [pos])]
  groups := [[card], [slot], position]
  listed :=
    have : Stands B.card [card] 0 := ⟨rfl, by simp [Batch.card, card, cardAxis, S.cards, h]⟩
    have : Stands B.slot [slot] 1 := ⟨rfl, by have := S.slots; simp [Batch.slot, slot, axis, h]; omega⟩
    have : Stands B.span [span] 2 := ⟨rfl, by have := S.spans; simp [Batch.span, span, axis, h]; omega⟩
    have x : Listed [(B.slot, [slot]), (B.card, [card]), (B.span, [span]), (Spec.pos, [pos])] _ _ := inferInstance
    ⟨x.vars, x.names.wider, x.size⟩
  spells := position_eq ▸ .one (by simp) (.one (by simp) (.two (A := [span]) (B := [pos]) (by simp) (by simp) .nil))
  axes := by simp [tokens]
  spans := by rw [S.spanAxes]; exact .wider
end
variable [M : Model]
instance : Packing := ⟨M.packed⟩
instance : Ten.Settings := M.settings
instance : Name Model.query "query" := ⟨rfl, rfl, rfl⟩
instance : Name share "share" := ⟨rfl, rfl, rfl⟩
instance : Names channels ["part", "d0", "d1", "d2", "d3", "d4"] := by simp only [channels]; exact names_of
instance : Names embeddingLines ["v_part", "v_block", "v_piece", "v_entry", "v_lane"] := by simp only [embeddingLines]; exact names_of
instance : Names expert ["expert0", "expert1"] := by unfold expert; exact names_of
instance : Names headLines ["h_group", "h_block", "h_piece", "h_entry", "v_lane"] := by unfold headLines; infer_instance
instance : Lined := ⟨headLines, .wider, ⟨_, _, _, rfl⟩, .wider, _, _, _, _, rfl, rfl⟩
instance {L H} : Names ((neurons L H).take 2) ["neurons0", "neurons1"] := by unfold neurons; split <;> exact names_of
instance {L H} : Names ((neurons L H).drop 2) ["neurons2", "neurons3"] := by unfold neurons; split <;> exact names_of
instance {K} : Names ((features K).take 1) ["three"] := by cases K <;> exact Names.of_eq (by rfl) (by simp [Bare, features, three, axis, Ten.Coding.features])
instance {K} : Names ((features K).drop 1) ["part", "d0", "d1", "d2", "d3", "d4"] := Names.of_sub (A := channels) (List.drop_sublist (K.parts.length - 1) _)
theorem volume_halfChannels : Readable.volume (channels.drop 1) = dims.width / 2 := by
  simp only [channels, List.drop]; exact volume_splitAxis (by simp; split <;> simp)
instance : Stands Ten.channel channels 6 := ⟨rfl, by
  have := volume_halfChannels; have := Ten.Dims.sizes.1; rw [Ten.channel_size]
  show Readable.volume (axis "part" 2 :: channels.drop 1) = dims.width; simp only [volume_cons, axis] at *; omega⟩
instance : Stands Ten.gA [Model.query] 11 := ⟨rfl, by simp [Ten.gA_size, -Ten.gA_top]; rfl⟩
instance {K : Ten.Coding} : Stands K.axis ((features K).take 1) 7 := ⟨rfl, by cases K <;> rfl⟩
instance {K : Ten.Coding} : Stands K.column ((features K).drop 1) 6 := ⟨rfl, by
  have a := volume_halfChannels; have b := Stands.size (v := Ten.channel) (A := channels); have := Ten.Dims.sizes.1
  cases K <;> first | exact b | exact a.trans (by simp only [Ten.Coding.column_top, Ten.Coding.columns] at *; omega)⟩
/-- One request a slot of a card, or requests that share slots: spans and heads are cut as in the class's defaults. -/
class Short : Prop where
  (spanAxes : M.spanAxes = [span]) (heads : M.heads = splitAxis "head" dims.heads [2, 2]) (rows : M.rows = 256) (turned : M.turned = false)
  (cards : M.cards = 8) (slots : 0 < M.slots) (spans : 0 < M.spans) (experts : 8 ∣ dims.experts)
abbrev batch : Batch := ⟨M.cards, M.slots, M.spans, M.packed⟩
/-- Heads and experts, by tokens. -/
class Parted : Prop where
  names : Names heads ["home", "head0", "head1", "head2", "own0", "own1", "own2"]
  (size : Readable.volume heads = dims.heads) (cards : M.cards = 8) (experts : 8 ∣ dims.experts)
attribute [instance] Parted.names
section
variable [S : Parted]
instance : Stands Ten.hA heads 12 := ⟨rfl, S.size.trans Ten.hA_size.symm⟩
theorem volume_experts {a : Axis} (h : a.size = M.cards) : Readable.volume (a :: expert) = Ten.expert.top + 1 := by
  rw [volume_cons, expert, volume_splitAxis (by simp), Ten.expert_size, h, S.cards]; exact Nat.mul_div_cancel' S.experts
instance : Stands Ten.expert (share :: expert) 15 := ⟨rfl, volume_experts rfl⟩
instance : Stands Ten.expert (owner :: expert) 15 := ⟨rfl, volume_experts rfl⟩
end
variable [S : Short]
instance : Slotted := ⟨S.spanAxes, S.cards, S.slots, S.spans⟩
instance : Parted := have : Names heads ["head0", "head1", "head2"] := by rw [S.heads]; exact names_of
  ⟨.wider, by rw [S.heads]; exact volume_splitAxis (by simp), S.cards, S.experts⟩
instance : Stands batch.card [card] 0 := ⟨rfl, by simp [Batch.card, card, cardAxis, Outline.cards, S.cards]⟩
instance : Stands batch.slot [slot] 1 := ⟨rfl, by have := S.slots; simp [Batch.slot, slot, axis, Outline.slots]; omega⟩
instance : Stands batch.span [span] 2 := ⟨rfl, by have := S.spans; simp [Batch.span, span, axis, Outline.spans]; omega⟩
instance : Seats batch := seatsOf batch ⟨rfl, rfl, rfl⟩
end Readable.Direct
