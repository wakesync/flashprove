-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- State space blocks on requests within a slot: axes, earlier tokens and windows. -/
import Direct.MenuMambaMarks
import Direct.MenuFit
import Direct.Sharing
import KL.MambaSums
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Function Finset
open KL.Menu (Depth)
open KL.Super.Hybrid (head Source more)
open Nemotron (tok cell)
open Nemotron.Axis (keyspan)
open Scan (windowAt)
variable [Setting] [M : Outline]
variable [Depth] (B : Batch) [C : Classy B] (i : ℕ) (s : @Source)
attribute [local instance] superBounds SuperCut.cut
def toKey (v : Var) : Var := if v = B.span then keyspan B else if v = Spec.pos then Nemotron.Axis.key else v
theorem toKey_other {v : Var} (h : v.name ≠ 2 ∧ v.name ≠ 3) : toKey B v = v := by unfold toKey; rw [if_neg, if_neg] <;> rintro rfl <;> simp at h
theorem toKey_text : toKey B B.span = keyspan B ∧ toKey B Spec.pos = Nemotron.Axis.key := ⟨if_pos rfl, (if_neg fun c => absurd (congrArg (·.name) c) (by simp)).trans (if_pos rfl)⟩
include C in
theorem text_near : text = [span, pos] := C.position
include C in
theorem moved_near : moved = newName [span, pos] [keySpan, Model.key] := by rw [moved, text_near B]; rfl
variable {B} (h : B.spans = 32 ∨ B.spans = 128 ∨ B.spans = 256)
@[reducible] def geoNear : @Geo _ _ _ _ (near B i s) C := by
  refine @Geo.mk _ _ _ _ (near B i s) C (nearKeys B) (toKey B) rfl ?_ ?_ ⟨rfl, rfl⟩ ?_ rfl rfl ?_ (fun v => ?_) (fun v n => toKey_other B (by simp_all)) ?_
    (fun fs e n => ?_) (fun fs => ?_) (List.cons_ne_nil _ _)
  · have : positions = 32 * B.spans := by simp [positions, C.position, span, Model.pos, axis, C.spans.1, mul_comm]
    show (max (1 * positions) 1024 - 1).size = 10 + more B ∧ more B ≤ 7 ∧ (false = false → more B ≤ 3)
    rw [this, more]; rcases h with h | h | h <;> rw [h] <;> decide
  · exact ⟨.cons_cons _ (List.nil_sublist _), Names.wider (A := [axis "group" 8]) (l := ["group"]), by simp; rfl⟩
  · have x : Listed (nearKeys B) _ _ := inferInstance
    exact ⟨x.vars.trans (by decide), x.names.wider, x.size⟩
  · rw [text_near B]; exact ⟨Names.wider (l := ["span", "pos"]), rfl⟩
  · unfold toKey; split_ifs <;> simp [*]
  · have a {u s} [Name u s] (k : stem s ≠ stem "span" ∧ stem s ≠ stem "pos" := by decide +kernel) : moved u = u := by
      rw [moved_near B]; simp [newName, List.lookup, beq_false_of_ne (Name.ne u span k.1), beq_false_of_ne (Name.ne u pos k.2)]
    have b : moved span = keySpan ∧ moved pos = Model.key := by
      rw [moved_near B]; simp [newName, List.lookup, beq_false_of_ne (Name.ne pos span)]
    show ∀ y ∈ (Super.Hybrid.group, [axis "group" 8]) :: tokDict B, _ ∈ nearKeys B ++ (Super.Hybrid.group, [axis "group" 8]) :: tokDict B
    simp [a (u := axis "group" 8), a (u := slot), a (u := card), b, toKey_text, toKey_other]
  · have : ∀ v ∈ fs, toKey B v = v := fun v m => toKey_other B (by have := n v m; simp_all)
    show vals e (Nemotron.earlier B (Super.Hybrid.group :: fs)) = vals _ (tok B (Super.Hybrid.group :: fs))
    simp +contextual [Nemotron.earlier, tok, Batch.token, Nemotron.each, vals, toKey_text, toKey_other, Ix.val, radix, Aff.val, num, this]
  · show Spec.varsOf (Nemotron.earlier B (Super.Hybrid.group :: fs)) ⊆ [keyspan B, _] ++ Spec.varsOf (tok B (Super.Hybrid.group :: fs))
    frees [Nemotron.earlier, Free.token]
theorem closedNear (step : s.step.free ⊆ Spec.varsOf (tok B [])) : @Closed _ (near B i s) := by
  refine @Closed.mk _ (near B i s) (fun key fs => ?_) ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, fun k => ?_⟩
  all_goals simp only [tv, Scene.B, Scene.g, Scene.w, Scene.x, Scene.z, Scene.bc, Scene.step, Scene.back, Scene.opening, Scene.numbered, Scene.past, Scene.ahead, Scene.keys, tapped, KL.Mamba.known, KL.Mamba.recentInside, KL.Mamba.lastInside, KL.Mamba.past, Super.MambaRules.opening, Spec.starts, Batch.reads, Super.matrix,
    Super.timesCoded, Super.times, Super.Hybrid.MambaRules.channels, Super.Hybrid.MambaRules.states, Super.Hybrid.MambaRules.heads, Super.Hybrid.MambaRules.ahead,
    Super.Hybrid.MambaRules.marksAt, Source.features, List.map]
  all_goals (try split_ifs) <;> frees [Free.token, Nemotron.earlier]
variable {i s} [Booked] {K : Masks} {Z : Zone} {H : Known} {L : Starts} {Y : Sharing.V} {m : Menu.View} {w : String → Tensor.V} {b : Behind.V} {features : Atom.V}
/-- The taps of a convolution. -/
def Recent (K : Masks) (H : Known) (b : Behind.V) : Prop := ∀ x, H x → Is x ((Nemotron.Axis.tap, [tap]) :: nearKeys B ++ Seats.dict B) b.recent
  ((K.sums (KL.Mamba.known "mamba/recent" [[Nemotron.Axis.tap, B.span, Spec.pos], [keyspan B, Nemotron.Axis.key]] * KL.Mamba.recentInside B)).val x.W)
section
variable [Slotted] (first : LeadsTo Y.first (B.first L)) {A : Axes} {back : ℕ → ℕ} (q : Bare A)
include first q
omit [Booked] q in
theorem makes_starts : Makes (Sharing.starts.V Y) (Shows · spans fun η => if η span = target (B.first L) η then 1 else 0) := by
  have o := Other.of (spanAxis "listed_span")
  refine (makes_mapOf (A := [span]) (List.forall_mem_append.2 ⟨Names.bare, o.bare⟩) (by simp [span, axis])).bind fun y s => makes_once (fun θ =>
    (((first.onto o).mul (s.2 θ)).summed (List.nodup_singleton _) o.bare).congr fun η r => ?_) (by unfold spans; exact Names.bare)
  have lt : η span < M.spans := r span Slotted.spans
  simp [sumOn, target, update_of_ne o.card, update_of_ne o.slot, update_of_ne o.span, o.size, lt]
omit [Booked] in
theorem makes_before : Makes (beforeStart.V Y A back) (Shows · (Model.card :: slot :: A ++ position) fun η =>
    (if η span = target (B.first L) η then 1 else 0) * if η Model.pos < back (index A η) then 1 else 0) :=
  (makes_starts first).bind fun y s => (makes_marking (List.forall_mem_append.2 ⟨q, Names.bare⟩)).bind fun z t => makes_once (fun θ => ((s.2 θ).mul (t.2 θ)).congr fun η r => by
    have : η Model.pos < 32 := r Model.pos (by decide)
    simp [index_append, show Model.pos.size = 32 from rfl, Nat.mul_add_div, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this])
    (List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, List.forall_mem_append.2 ⟨q, Names.bare⟩⟩⟩)
omit [Booked] in
theorem makes_looking : Makes (lookingBack.V Y A back) fun a => ∀ θ, Has a θ fun η => (if index keys η = index position η - back (index A η) then 1 else 0) *
    (1 - (if η span = target (B.first L) η then 1 else 0) * if η Model.pos < back (index A η) then 1 else 0) :=
  (makes_before first q).bind fun y s => (makes_once (fun θ => (Has.ofNat (n := 1)).sub (s.2 θ)) s.proper.2.1).bind fun z t =>
    (makes_mapOf (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨q, Names.bare⟩, Names.bare (A := [keySpan, Model.key])⟩) (by simp [positions])).bind fun u w =>
    .pure fun θ => ((w.2 θ).mul (t.2 θ)).congr fun η r => by
      have p := w.proper.volume_pos; rw [volume_append] at p; replace p := Nat.pos_of_mul_pos_right p
      have lt := index_lt r p; rw [volume_append] at p lt; have q := index_lt r (Nat.pos_of_mul_pos_left p)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, positions, List.getElem?_range lt, Option.map_some, Option.getD_some, Nat.cast_one]
      rw [index_append, Nat.mul_add_mod, Nat.mod_eq_of_lt q, Nat.mul_add_div (Nat.zero_lt_of_lt q), Nat.div_eq_of_lt q, add_zero]; rfl
end
include h in
theorem broad : B.broad := by
  have a := C.cards; have b := C.slots; have := B.longest_is; unfold Batch.broad; omega
theorem makes_behind (first : LeadsTo Y.first (B.first L)) (packed : B.packed)
    (d : ∀ x, H x → Based (Super.Hybrid.MambaRules.data B) x.W ∧ Lays B L x.W) :
    Makes (behind.V Y) fun b => ∀ i s (K : Masks), K.Lacks [35] → @Behinds _ _ _ _ (near B i s) C (geoNear i s h) K H b ∧ Recent (B := B) K H b := by
  have : Slotted := ⟨C.spanAxes, C.cards.2, zero_lt_one.trans C.slots.2, zero_lt_one.trans C.spans.2⟩
  refine (makes_looking first Names.bare).bind fun r R => (makes_looking first (A := []) nofun).bind fun l U =>
    (makes_before first (A := []) nofun).bind fun o O => .pure fun i s K no => ?_
  have n : positions = 32 * B.spans := by simp [positions, C.position, span, Model.pos, axis, C.spans.1, mul_comm]
  have starts x (k : H x) e (o : Ok e) : (K.sums (Spec.starts B)).val x.W e = if e B.span = B.first L (e B.card) (e B.slot) (e B.span) then 1 else 0 := by
    have p : e Spec.pos ≤ 31 := o _
    rw [show K.sums (Spec.starts B) = Spec.starts B by rw [Spec.starts, Masks.sums_sum, Masks.masked_none (no.find (by simp [Batch.listed]))]; rfl,
      val_starts (broad h) (d x k).2 o packed, Batch.start, show Nemotron.row B e / 32 = e B.span by unfold Nemotron.row; omega]
    exact if_congr (by omega) rfl rfl
  have data x (k : H x) := KL.Mamba.data_val (B := B) ⟨(d x k).1.small, fun q m => (d x k).1.data q (List.mem_append_left _ m)⟩
  have tokens {D η e} (m : Match D η e) (s : Seats.dict B ⊆ D) : (e B.card = η Model.card ∧ e B.slot = η slot ∧ e B.span = η span ∧ e Spec.pos = η Model.pos) ∧
      η span < B.spans ∧ η Model.pos < 32 := ⟨⟨by simpa using m.get (s (.tail _ (.head _))), by simpa using m.get (s (.head _)),
    by simpa using m.get (s (.tail _ (.tail _ (.head _)))), by simpa using m.get (s (.tail _ (.tail _ (.tail _ (.head _)))))⟩,
    C.spans.1 ▸ m.range span (zero_lt_one.trans C.spans.2), m.range Model.pos (by decide)⟩
  have keyed {D η e} (m : Match D η e) (s : nearKeys B ⊆ D) : (e (keyspan B) = η keySpan ∧ e Nemotron.Axis.key = η Model.key) ∧ η keySpan < B.spans ∧ η Model.key < 32 :=
    ⟨⟨by simpa using m.get (s (.head _)), by simpa using m.get (s (.tail _ (.head _)))⟩, C.spans.1 ▸ m.range keySpan (zero_lt_one.trans C.spans.2), m.range Model.key (by decide)⟩
  refine ⟨@Behinds.mk _ _ _ _ (near B i s) C (geoNear i s h) _ _ _ (fun x k => .of (U _) fun η e m => ?_) (fun x k => .shows O fun η e m => ?_)
    ((makes_counting Names.bare).bind fun y Y => .pure fun x k => .shows Y fun η e m => ?_), fun x k => .of (R _) fun η e m => ?_⟩
  · obtain ⟨⟨a, b, c, p⟩, _, _⟩ := tokens m fun _ j => List.mem_append_right _ (.tail _ j); obtain ⟨⟨u, v⟩, _, _⟩ := keyed m (List.subset_append_left ..)
    simp only [Scene.back, KL.Mamba.lastInside, packed, if_true, Masks.sums_mul, Masks.sums_sub, Ex.val_mul, Ex.val_sub, starts x k e m.ok, KL.Mamba.known, Masks.sums_leaf]
    have := (data x k).2.2.1 (32 * η span + η Model.pos) (by omega) (32 * η keySpan + η Model.key) (by omega)
    simp [show keys = [keySpan, Model.key] from rfl, C.position, index, show Model.pos.size = 32 from rfl, show Model.key.size = 32 from rfl, a, b, c, p, u, v, this, target]
  · obtain ⟨⟨a, b, c, p⟩, _, _⟩ := tokens m fun _ j => .tail _ j
    simp only [Scene.opening, Super.MambaRules.opening, packed, if_true, Masks.sums_mul, Ex.val_mul, starts x k e m.ok]
    simp [a, b, c, p, target]
  · obtain ⟨⟨a, b, c, p⟩, _, _⟩ := tokens m fun _ j => .tail _ j
    have := (data x k).2.2.2.2.2.2.2.2.1 (η span) (by omega) (η Model.pos) (by omega)
    simp [Scene.numbered, KL.Mamba.known, C.position, index, show Model.pos.size = 32 from rfl, c, p, this]
  · obtain ⟨⟨a, b, c, p⟩, _, _⟩ := tokens m (by part_of); obtain ⟨⟨u, v⟩, _, _⟩ := keyed m (by part_of)
    have t : e Nemotron.Axis.tap = η tap := by simpa using m.get (.head _)
    have : η tap < 4 := m.range tap (by decide)
    simp only [KL.Mamba.recentInside, packed, if_true, Masks.sums_mul, Masks.sums_sub, Ex.val_mul, Ex.val_sub, starts x k e m.ok, KL.Mamba.known, Masks.sums_leaf]
    have := (data x k).1 (32 * B.spans * η tap + (32 * η span + η Model.pos)) (by apply Nat.le_sub_one_of_lt; nlinarith) (32 * η keySpan + η Model.key) (by omega)
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)] at this
    simp [show keys = [keySpan, Model.key] from rfl, C.position, index, show Model.pos.size = 32 from rfl, show Model.key.size = 32 from rfl, a, b, c, p, u, v, t, target]
    rw [show Ix.val e (.on [Nemotron.Axis.tap, B.span, Spec.pos]) = 32 * B.spans * η tap + (32 * η span + η Model.pos) by
      simp [Ix.val_on, val_radix_cons, KL.volume, KL.tops, c, p, t, Nat.sub_add_cancel (show 1 ≤ B.spans by omega)]; exact .inl (mul_comm ..), show x.W _ _ = _ from this,
      show 32 * η span + η Model.pos + (η tap + 0) - 3 = 32 * η span + η Model.pos - (3 - η tap) by omega]
    generalize η tap = q at *; interval_cases q <;> simp [Finset.sum_range_succ] <;> split_ifs <;> simp
theorem marking_near [Kit K] (d : ∀ x, H x → Based (Super.Hybrid.MambaRules.data B) x.W) : letI := near B i s; letI := geoNear i s h
    ∀ [Zn Z] [Kinded Z m], Marking K Z H m i := by
  intro _ _
  have no : K.find Nemotron.Axis.mark = none := Kit.lacks.find (by simp)
  have count x (k : H x) := (KL.Mamba.data_val (B := B) ⟨(d x k).small, fun q m => (d x k).data q (List.mem_append_left _ m)⟩).2.2.2.2.2.2.2.2.2.2
  have B' := fun {z : Spec.Ex} (e : ∀ v, v ∈ z.free ↔ v ∈ Spec.varsOf (tok B [Super.Hybrid.group, head, KL.Super.Axis.edge])) =>
    (Exactly.tok (B := B) (fun q j k => (Kit.lacks (K := K)) q j (by simp at k ⊢; omega)) [(Super.Hybrid.group, gA), (head, hA), edgeD] fun _ => .rfl).congr e
  have ne v : (v = B.card ∨ v = B.slot ∨ v = B.span ∨ v = Spec.pos) ∨ v = Super.Hybrid.group ∨ v = head ∨ v = Super.Axis.edge → v ≠ Nemotron.Axis.mark := by
    rintro ((rfl | rfl | rfl | rfl) | rfl | rfl | rfl) <;> exact fun c => absurd (congrArg (·.name) c) (by simp)
  by_cases w : M.spans ≤ 32
  · have m : more B = 0 := if_pos (C.spans.1 ▸ w)
    have e : edgeDigits = [("high", 32, [keySpan], List.range M.spans), ("low", 1, [Model.key], List.range 32)] := by rw [edgeDigits, if_pos w]; rfl
    refine @marking_of _ _ _ _ _ _ (near B i s) C (geoNear i s h) _ _ _ _ _ _ _ 2 _ _ (by simp [e]) (by simp [markFields, e, offset, List.range_succ]) (by simp [markFields, e, offset])
      (by simp only [Scene.marks, Super.Hybrid.MambaRules.marksTab, m, if_true]; rfl) ?_ fun x η k o => ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨⟨.sub rfl, B' ?_⟩, .sub rfl, B' ?_⟩ <;> free_simp [Free.token, Super.Hybrid.MambaRules.marksAt, Super.Hybrid.MambaRules.heads, KL.Mamba.known, List.map,
        Super.MambaRules.age, Super.MambaRules.length, Super.Hybrid.MambaRules.own, Super.MambaRules.stateAt] <;> intro v <;> have := ne v <;> grind
    · simp only [Masks.sums_sub, Masks.sums_sum, Masks.masked_none no, Ex.val_sub, Ex.val_sum, e]
      refine ⟨congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) rfl, congrArg₂ _ (Finset.sum_congr rfl fun j lt => ?_) (by simp only [Scene.edges, Scene.m, m, Masks.sums_sub, Ex.val_sub]; rfl)⟩
      · simp [List.range_succ, show Hybrid.far = false from rfl]; rfl
      · simp [List.range_succ, KL.Mamba.known, count x k j (Nat.le_of_lt_succ (Finset.mem_range.1 lt))]; exact .inl rfl
  · have m : more B ≠ 0 ∧ min (more B) 1 = 1 := by have := C.spans.1; have := Super.Hybrid.more_is (B := B); omega
    have e : edgeDigits = [("upper", 1024, [spanDigits[0]!], List.range spanDigits[0]!.size), ("high", 32, [spanDigits[1]!], List.range 32), ("low", 1, [Model.key], List.range 32)] := by
      rw [edgeDigits, if_neg w]; rfl
    refine @marking_of _ _ _ _ _ _ (near B i s) C (geoNear i s h) _ _ _ _ _ _ _ 3 _ _ (by simp [e]) (by simp [markFields, e, offset, List.range_succ]) (by simp [markFields, e, offset])
      (by simp only [Scene.marks, Super.Hybrid.MambaRules.marksTab, m, if_false]; rfl) ?_ fun x η k o => ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨⟨.sub rfl, B' ?_⟩, .sub rfl, B' ?_⟩ <;> free_simp [Free.token, Super.Hybrid.MambaRules.marksAt, Super.Hybrid.MambaRules.heads, KL.Mamba.known, List.map,
        Super.MambaRules.age, Super.MambaRules.length, Super.Hybrid.MambaRules.own, Super.MambaRules.stateAt] <;> intro v <;> have := ne v <;> grind
    · simp only [Masks.sums_sub, Masks.sums_sum, Masks.masked_none no, Ex.val_sub, Ex.val_sum, e]
      refine ⟨congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) rfl, congrArg₂ _ (Finset.sum_congr rfl fun j lt => ?_) (by simp only [Scene.edges, Masks.sums_sub, Ex.val_sub]; rfl)⟩
      · simp [List.range_succ, show Hybrid.far = false from rfl, add_assoc]; rfl
      · simp [List.range_succ, KL.Mamba.known, count x k j (Nat.le_of_lt_succ (Finset.mem_range.1 lt)), add_assoc]; exact .inl rfl
end Readable.Direct.Mamba
