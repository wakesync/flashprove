-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes of the function differ by their names, and stand for the variables of its rules (KL.Bf16). -/
import Dyadic.Match
import Protocol.Floats.Ends
import KL.Bf16Ends
namespace Readable.Direct.Dy
set_option linter.unusedSimpArgs false
open KL KL.Spec Readable.Model Model

/-- A name without the size that it may end in; names that never meet are one. -/
def stem (s : String) : List Char :=
  match ["plane", "head_slot", "listed_span", "limb", "gauge", "entry", "word"].find? (·.toList <+: s.toList) with
  | some p => p.toList
  | none => s.toList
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
macro "names_ofD" : term => `(Names.of_eq (by simp only [splitAxis, cutLines, Model.lane, axis, List.mapIdx_cons, List.mapIdx_nil, List.foldr, List.map, List.take, List.drop]; try decide +kernel)
  (by simp [Bare, splitAxis, cutLines, Model.lane, axis, List.mapIdx_cons]))
instance : Name lane "v_lane" := ⟨rfl, rfl, rfl⟩
instance : Name pos "pos" := ⟨rfl, rfl, rfl⟩
instance : Name probe "probe" := ⟨rfl, rfl, rfl⟩
instance : Name state "pattern_state" := ⟨rfl, rfl, rfl⟩
instance : Stands Spec.pos [pos] 3 := ⟨rfl, rfl⟩
section
variable [M : Outline]
instance {s} : Name (cardAxis s) s := ⟨rfl, rfl, rfl⟩
instance : Name card "card" := ⟨rfl, rfl, rfl⟩
instance : Name owner "owner" := ⟨rfl, rfl, rfl⟩
instance : Name slot "slot" := ⟨rfl, rfl, rfl⟩
instance : Name span "span" := ⟨rfl, rfl, rfl⟩
instance : Name pattern "pattern" := ⟨rfl, rfl, rfl⟩
instance : Names guardLines ["guard_share", "guard_line"] := by unfold guardLines; infer_instance
abbrev spanNames := ["span", "high", "in_chunk", "quarter0", "quarter1"]
/-- How the tokens of the text are those of the batch B. -/
class Seats (B : Batch) where
  (dict : Dict) (groups : List Axes)
  listed : Listed dict [1, 0, 2, 3] ("slot" :: "card" :: spanNames ++ ["pos"])
  spells : Spells dict B.token groups
  axes : groups.flatten.Perm tokens
  spans : Names M.spanAxes spanNames
attribute [instance] Seats.listed
end
open Readable.Bfloat Bfloat
instance : Name side "side" := ⟨rfl, rfl, rfl⟩
instance : Name other "other" := ⟨rfl, rfl, rfl⟩
instance : Name key "key" := ⟨rfl, rfl, rfl⟩
instance : Name quantity "number" := ⟨rfl, rfl, rfl⟩
instance : Name Bfloat.piece "piece" := ⟨rfl, rfl, rfl⟩
instance : Name trig "trig" := ⟨rfl, rfl, rfl⟩
instance : Name Bfloat.half "half" := ⟨rfl, rfl, rfl⟩
instance : Name bitLane "bit" := ⟨rfl, rfl, rfl⟩
instance : Names pairs ["c0", "c1", "c2"] := by unfold pairs; exact names_ofD
instance : Names coordinates ["c0", "c1", "c2", "side"] := inferInstanceAs (Names (pairs ++ [side]) (_ ++ [_]))
instance : Stands Bf16.pair pairs 8 := ⟨rfl, volume_splitAxis (by simp)⟩
instance : Stands Bf16.side [side] 9 := ⟨rfl, rfl⟩
instance : Stands Bf16.other [other] 10 := ⟨rfl, rfl⟩
instance : Stands Bf16.trig [trig] 11 := ⟨rfl, rfl⟩
instance : Stands Bf16.half [Bfloat.half] 12 := ⟨rfl, rfl⟩
instance : Stands Bf16.number [quantity] 15 := ⟨rfl, rfl⟩
instance : Stands Bf16.piece [Bfloat.piece] 18 := ⟨rfl, rfl⟩
instance : Stands Bf16.lane [bitLane] 21 := ⟨rfl, rfl⟩
def wordAxis (n : ℕ) : Axis := axis s!"word{n}" n
instance {n} : Name (wordAxis n) "word" := .of_stem "word" (toString n)
instance {n} : Stands (Bf16.word (n + 1)) [wordAxis (n + 1)] 20 := ⟨rfl, mul_one _⟩
variable [M : Bfloat]
def seats : Axes := splitAxis "seat" (roundUp (Readable.volume experts) 128) [4, 32]
instance : Names channels ["d0", "d1", "d2", "d3"] := by simp only [channels]; exact names_ofD
instance : Names embeddingLines ["v_part", "v_block", "v_piece", "v_entry", "v_lane"] := by simp only [embeddingLines]; exact names_ofD
instance : Names Bfloat.heads ["h0", "h1", "h2"] := by unfold Bfloat.heads; exact names_ofD
instance : Names Bfloat.neurons ["n0", "n1", "n2"] := by unfold Bfloat.neurons; exact names_ofD
instance : Names seats ["seat0", "seat1", "seat2"] := by unfold seats; exact names_ofD
instance : Name source "source" := ⟨rfl, rfl, rfl⟩
instance : Name Bfloat.expert "expert" := ⟨rfl, rfl, rfl⟩
instance : Names experts ["holder", "expert"] := by unfold experts; infer_instance
instance : Name tile "tile" := ⟨rfl, rfl, rfl⟩
instance : Name keySpan "keyspan" := ⟨rfl, rfl, rfl⟩
abbrev batch : Batch := ⟨M.cards, M.slots, M.spans, M.packed⟩
class Short : Prop where
  (supported : supported) (frame : M.frame.ok batch) (cards : M.cards = 8) (slots : 0 < M.slots) (spans : 0 < M.spans)
omit M in
theorem Names.wider [x : Names A l] (h : l.Sublist k := by decide +kernel) : Names A k := ⟨x.sub.trans (h.map _), x.bare⟩
variable [S : Short]
theorem Short.spanAxes : Outline.spanAxes = [span] := rfl
theorem stands_split {n k name l} (h : 0 < n) (g : ∀ x ∈ l, 0 < x := by simp) : Stands ⟨n - 1, k⟩ (splitAxis name n l) k :=
  ⟨rfl, (volume_splitAxis g).trans (Nat.sub_add_cancel h).symm⟩
instance : Stands M.frame.d channels 6 := stands_split S.frame.1
instance : Stands M.frame.head Bfloat.heads 7 := stands_split S.frame.2.2.1
instance : Stands M.frame.neuron Bfloat.neurons 14 := stands_split S.frame.2.2.2.2.2.1
instance : Stands M.frame.source [source] 13 := ⟨rfl, (mul_one _).trans (Nat.sub_add_cancel S.frame.2.2.2.2.1).symm⟩
theorem volume_experts {a : Axis} (h : a.size = M.cards) : Readable.volume [a, Bfloat.expert] = M.frame.experts := by
  simpa [h, Bfloat.expert, axis] using Nat.mul_div_cancel' (of_decide_eq_true S.supported).2.2.2.2.2.2.2.2.2.2.1
instance : Stands M.frame.expert experts 16 := ⟨rfl, (volume_experts rfl).trans (Nat.sub_add_cancel S.frame.2.2.2.2.2.2.2.1).symm⟩
instance : Stands M.frame.expert [owner, Bfloat.expert] 16 := ⟨rfl, (volume_experts rfl).trans (Nat.sub_add_cancel S.frame.2.2.2.2.2.2.2.1).symm⟩
instance : Stands M.frame.seat seats 17 := ⟨rfl, by
  have := S.frame.2.2.2.2.2.2.2.1; rw [seats, volume_splitAxis (by simp), experts, volume_experts rfl]; simp [roundUp, ceilDiv]; omega⟩
instance : Stands batch.card [card] 0 := ⟨rfl, by simp [Batch.card, card, cardAxis, Outline.cards, S.cards]⟩
instance : Stands batch.slot [slot] 1 := ⟨rfl, by have := S.slots; simp [Batch.slot, slot, axis, Outline.slots]; omega⟩
instance : Stands batch.span [span] 2 := ⟨rfl, by have := S.spans; simp [Batch.span, span, axis, Outline.spans]; omega⟩
theorem position_eq : position = [span, pos] := congrArg (· ++ [Model.pos]) S.spanAxes
instance : Names position ["span", "pos"] := by rw [position_eq]; infer_instance
instance : Seats batch where
  dict := [(batch.slot, [slot]), (batch.card, [card]), (batch.span, [span]), (Spec.pos, [pos])]
  groups := [[card], [slot], position]
  listed := have x : Listed [(batch.slot, [slot]), (batch.card, [card]), (batch.span, [span]), (Spec.pos, [pos])] _ _ := inferInstance
    ⟨x.vars, ⟨x.names.sub.trans (List.Sublist.map _ (by decide +kernel)), x.names.bare⟩, x.size⟩
  spells := position_eq ▸ .one (by simp) (.one (by simp) (.two (A := [span]) (B := [pos]) (by simp) (by simp) .nil))
  axes := by simp [tokens]
  spans := ⟨by rw [show Outline.spanAxes = _ from S.spanAxes]; exact .cons_cons _ (List.nil_sublist _), by
    rw [show Outline.spanAxes = _ from S.spanAxes]; exact Names.bare⟩
end Readable.Direct.Dy
