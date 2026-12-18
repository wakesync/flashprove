-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Functions on grades as tables, so that the gauge's states are data. -/
import Gauge.Advice.World
namespace Readable.Advised
class Frozen (β : Type) (δ : outParam Type) where (take : β → δ) (make : δ → β)
export Frozen (take make)
def blanks (n : ℕ) : List Unit := .replicate n ()
def values (l : List ℕ) : Values := fun x => l.getD x.length top
def only (n k : ℕ) : Values := values (.replicate n top ++ [k])
def table (f : Values) : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].map (f <| blanks ·)
def zeros : List ℕ := .replicate 20 0
def onZeros (l : List ℕ) : Values → Values := fun x => if table x = zeros then values l else fun _ => top
def onZero (k : ℕ) : (Unit → ℕ) → ℕ := fun x => if x () = 0 then k else top
def ahead (n : ℕ) : State := { choices := {}, work := 0, named := 2 ^ 31 - n }
def counted {β} (v : V β) : ℕ := match v (ahead (2 ^ 31)) with | .ok _ e => e.made | .error .. => 0
/-- A second run leaves just the room that the first took. -/
def outcome {β} (v : V β) : Option (β × ℕ × ℕ) := match v (ahead (counted v)) with
  | .ok b e => if e.made = counted v then some (b, e.known, e.made) else none | .error .. => none
def giving {β γ} (f : γ → β) (x : Option (γ × ℕ × ℕ)) : V β := x.elim V.fail fun y e =>
  if e.late.isSome = false ∧ e.named ≤ 2 ^ 31 - y.2.2 then .ok (f y.1) (e.gain y.2.1 y.2.2) else .error () e
def onPlaces (x : Option (ℕ × ℕ × ℕ)) : ℕ → V (Unit → Unit → Unit → ℕ) := fun n => if n = 0 then giving (fun k _ _ _ => k) x else V.fail
def onPoint (x : ℕ × Option (ℕ × ℕ × ℕ)) : ℕ → List ℕ → V ℕ := fun n r => if n = 0 ∧ r = .replicate x.1 0 then giving id x.2 else V.fail
def atPoint (w : ℕ → List ℕ → V ℕ) (n : ℕ) : ℕ × Option (ℕ × ℕ × ℕ) := (n, outcome (w 0 (.replicate n 0)))
instance : Frozen ℕ ℕ := ⟨id, id⟩
instance {β δ} [Frozen β δ] : Frozen (Unit → β) δ := ⟨(take <| · ()), fun d _ => make d⟩
instance : Frozen Values (List ℕ) := ⟨table, values⟩
instance : Frozen (List Unit → Unit) Unit := ⟨fun _ => (), fun _ _ => ()⟩
instance : Frozen (Values → Values) (List ℕ) := ⟨(table <| · (values zeros)), onZeros⟩
instance : Frozen ((Unit → ℕ) → ℕ) ℕ := ⟨(· fun _ => 0), onZero⟩
instance : Frozen (ℕ → V (Unit → Unit → Unit → ℕ)) (Option (ℕ × ℕ × ℕ)) := ⟨fun f => (outcome (f 0)).map fun y => (y.1 () () (), y.2), onPlaces⟩
instance : Frozen (ℕ → List ℕ → V ℕ) (ℕ × Option (ℕ × ℕ × ℕ)) := ⟨fun w => (((List.range 64).map (atPoint w)).find? (·.2.isSome)).getD default, onPoint⟩
variable [Setting] {ω : World}
class Freezes (α : Type) {β δ : outParam Type} [Sem α β] [outParam (Frozen β δ)] : Prop where
  ok : ∀ {ω} {a : α} {b}, den ω a b → den ω a (make (take b))
instance : Freezes Ex := ⟨id⟩
instance : Freezes ExE := ⟨id⟩
instance {α β δ} [Sem α β] [Frozen β δ] [Freezes α] : Freezes (Ix → α) := ⟨fun h _ le _ _ d => Freezes.ok (h _ le _ _ d)⟩
omit [Setting] in
theorem blanks_eq (l : List Unit) : blanks l.length = l := List.ext_getElem (by simp [blanks]) fun _ _ _ => rfl
omit [Setting] in
theorem values_table (f : Values) (l) : values (table f) l = f l ∨ values (table f) l = top := by
  rw [values, ← blanks_eq l, blanks, List.length_replicate]; generalize l.length = n
  iterate 20 obtain _ | n := n; · exact .inl rfl
  exact .inr rfl
theorem Graded.most {b a} : Graded b ω a top := nofun
theorem Graded.tabled {b a} {f : Values} {l} (h : Graded b ω a (f l)) : Graded b ω a (values (table f) l) := (values_table f l).elim (· ▸ h) (· ▸ .most)
instance : Freezes (List Ix → Ex) := ⟨fun h _ le _ _ d => Graded.tabled (h _ le _ _ d)⟩
instance : Freezes (List Ix → ExE) := ⟨fun h _ le _ _ d => Graded.tabled (h _ le _ _ d)⟩
instance : Freezes (List Ix → Ix) := ⟨fun _ _ _ _ _ _ => trivial⟩
theorem den_arity {f : List Ix → Ex} {g} (n) (h : den ω f g) : den ω f (only n (g (blanks n))) := fun _ le _ l d => by
  obtain lt | rfl | lt := lt_trichotomy l.length n
  exacts [by simpa [only, values, List.getElem?_append, lt] using! Graded.most, by simpa [only, values, blanks_eq] using h _ le _ _ d,
    by rw [only, values, List.getD_eq_default _ _ (by simpa)]; exact Graded.most]
instance : Freezes ((List Ix → Ex) → List Ix → Ex) := ⟨fun h _ le _ x d => by
  show den _ _ (ite ..); split; swap; · exact fun _ _ _ _ _ => Graded.most
  exact Freezes.ok (h _ le _ _ (‹table x = zeros› ▸ Freezes.ok d))⟩
instance : Freezes ((Ix → Ex) → Ex) := ⟨fun h _ le _ x d => by
  show den _ _ (ite ..); split; exacts [h _ le _ _ fun _ l _ _ e => ‹x () = 0› ▸ d _ l _ _ e, Graded.most]⟩
theorem den_stops {α β} [Sem α β] {m : W α} : den ω m V.fail := fun _ _ _ _ _ _ _ _ => nofun
theorem den_giving {α β γ} [Sem α β] {m : W α} {v} {f : γ → β} (g : β → γ) (h : den ω m v) (k : ∀ ω (a : α) b, den ω a b → den ω a (f (g b))) :
    den ω m (giving f ((outcome v).map fun y => (g y.1, y.2))) := by
  unfold outcome; split; swap; · exact den_stops
  split; swap; · exact den_stops
  intro _ le _ _ means z _ _ run c; simp only [giving, Option.map, Option.elim] at run; split at run <;> cases run
  obtain ⟨_, i, n, l, d, rfl, m⟩ := h _ le _ _ means _ _ _ ‹_› ⟨c.1.trans ‹_ ∧ _›.1, c.2.trans (by have := ‹_ ∧ _ ≤ _ - _›.2; have := ‹_ = counted v›; dsimp only [ahead] at *; omega)⟩
  exact ⟨_, i, n, l, k _ _ _ d, by simp [State.gain, ahead], m⟩
instance : Freezes (LeafE → W (Ix → Ix → Ix → ExE)) := ⟨fun h _ le _ _ d => by
  show den _ _ (ite ..); split; exacts [den_giving (f := fun k _ _ _ => k) (· () () ()) (h _ le _ _ (‹_ = 0› ▸ d)) fun _ _ _ => id, den_stops]⟩
theorem den_onPoint {w : LeafE → List CoinE → W LeafE} {v} (n) (h : den ω w v) : den ω w (onPoint (atPoint v n)) := fun _ le _ _ d ω l x r e => by
  unfold onPoint; split; swap; · exact den_stops
  obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
  simpa using! den_giving (f := id) id (h _ le _ _ d _ l _ _ e) fun _ _ _ => id
end Readable.Advised
