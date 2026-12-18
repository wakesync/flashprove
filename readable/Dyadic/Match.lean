-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Indices on the text's axes against those on the variables of a function's rules (KL.Spec). -/
import Direct.Match
namespace Readable.Direct.Dy
open Finset Function KL KL.Spec
variable {A B : Axes} {η ξ : Place} {e : Env} {v : Var}

/-- Which axes a variable stands for. -/
abbrev Dict := List (Var × Axes)
def Dict.axes (D : Dict) : Axes := D.flatMap (·.2)
structure Match (D : Dict) (η : Place) (e : Env) : Prop where
  (range : InRange η) (ok : Ok e)
  same : ∀ q ∈ D, e q.1 = index q.2 η ∧ Readable.volume q.2 = q.1.top + 1
structure Dict.Valid (D : Dict) : Prop where
  (vars : (D.map (·.1)).Nodup) (nodup : D.axes.Nodup) (bare : Bare D.axes)
  size : ∀ q ∈ D, Readable.volume q.2 = q.1.top + 1
variable {D E : Dict}
theorem Match.mono (h : Match E η e) (s : D ⊆ E) : Match D η e := ⟨h.range, h.ok, fun q m => h.same q (s m)⟩
theorem Match.get (h : Match D η e) (m : (v, A) ∈ D) : e v = index A η := (h.same _ m).1
theorem Dict.Valid.sub (h : E.Valid) (s : D.Sublist E) : D.Valid :=
  ⟨h.vars.sublist (s.map _), h.nodup.sublist (s.flatMap _), fun a m => h.bare a ((s.flatMap _).subset m), fun q m => h.size q (s.subset m)⟩
theorem Dict.Valid.tail (h : Dict.Valid ((v, A) :: D)) : D.Valid := h.sub (List.sublist_cons_self ..)
theorem Dict.Valid.head (h : Dict.Valid ((v, A) :: D)) : A.Nodup := (List.nodup_append.1 h.nodup).1
theorem Match.cons (h : Match D η e) (V : Dict.Valid ((v, A) :: D)) (r : InRange ξ) (u : ∀ a ∉ A, ξ a = η a) :
    Match ((v, A) :: D) ξ (update e v (index A ξ)) := by
  have s := V.size _ List.mem_cons_self; have lt := index_lt (A := A) r (by simp_all)
  refine ⟨r, fun w => ?_, List.forall_mem_cons.2 ⟨⟨update_self .., s⟩, fun q m => ⟨?_, (h.same q m).2⟩⟩⟩
  · by_cases c : w = v
    · subst c; simp at s ⊢; omega
    · simpa [c] using h.ok w
  · rw [update_of_ne fun c => (List.nodup_cons.1 V.vars).1 (List.mem_map.2 ⟨q, m, c⟩), (h.same q m).1]
    exact index_congr fun a x => (u a fun y => (List.nodup_append.1 V.nodup).2.2 a y a (List.mem_flatMap.2 ⟨q, m, x⟩) rfl).symm
theorem Dict.Valid.env (V : D.Valid) (r : InRange η) : ∃ e, Match D η e := by
  induction D with
  | nil => exact ⟨0, r, fun _ => Nat.zero_le _, by simp⟩
  | cons q D ih => obtain ⟨e, h⟩ := ih V.tail; exact ⟨_, h.cons V r fun _ _ => rfl⟩
theorem Dict.Valid.place (V : D.Valid) (ok : Ok e) : ∃ η, Match D η e := by
  induction D with
  | nil => exact ⟨0, .zero, ok, by simp⟩
  | cons q D ih =>
    obtain ⟨η, h⟩ := ih V.tail
    obtain ⟨ξ, r, u, x⟩ := exists_index V.head h.range (i := e q.1) (by have := V.size q (by simp); have := ok q.1; omega)
    exact ⟨ξ, by simpa [x] using h.cons V r u⟩
/-- What agrees at matching indices holds at all indices on both sides or on neither. -/
theorem Dict.Valid.forall_iff (V : D.Valid) {P : Place → Prop} {Q : Env → Prop} (h : ∀ η e, Match D η e → (P η ↔ Q e)) :
    (∀ η, InRange η → P η) ↔ ∀ e, Ok e → Q e :=
  ⟨fun p e ok => let ⟨η, m⟩ := V.place ok; (h η e m).1 (p η m.range), fun q η r => let ⟨e, m⟩ := V.env r; (h η e m).2 (q e m.ok)⟩
theorem Match.sumOn {R} [CommRing R] {f : Place → R} {g : Env → ℤ} (V : (E ++ D).Valid) (h : ∀ η e, Match (E ++ D) η e → f η = g e)
    (m : Match D η e) : sumOn E.axes f η = (summed (E.map (·.1)) g e : ℤ) := by
  induction E generalizing D η e with
  | nil => exact h η e m
  | cons q E ih =>
    have p : (q :: E ++ D).Perm (E ++ q :: D) := List.perm_middle.symm
    have V' : Dict.Valid (E ++ q :: D) := ⟨(p.map _).nodup_iff.1 V.vars, (p.flatMap_right _).nodup_iff.1 V.nodup,
      fun a x => V.bare a ((p.flatMap_right _).mem_iff.2 x), fun x y => V.size x (p.mem_iff.2 y)⟩
    have U : Dict.Valid (q :: D) := V'.sub (List.sublist_append_right ..)
    simp only [Dict.axes, List.flatMap_cons, List.map_cons, summed, sumOn_append, Int.cast_sum, ← U.size q (by simp)]
    exact sumOn_index U.head m.range fun ξ r u => ih V' (fun η e x => h η e (x.mono p.subset)) (m.cons U r u)

/-- The indices of a rule's tensor are those on these groups of axes. -/
def Spells (D : Dict) (ixs : List Spec.Ix) (groups : List Axes) : Prop := ∀ η e, Match D η e → vals e ixs = groups.map (index · η)
theorem Match.radix (m : Match D η e) (s : E ⊆ D) : (radix (E.map (·.1))).val e = index E.axes η ∧
    KL.volume (KL.tops (E.map (·.1))) = Readable.volume E.axes := by
  induction E with
  | nil => exact ⟨rfl, rfl⟩
  | cons q E ih =>
    obtain ⟨a, b⟩ := ih fun x y => s (by simp [y]); obtain ⟨c, d⟩ := m.same q (s (by simp))
    simp only [Dict.axes, List.flatMap_cons, List.map_cons, index_append, volume_append, val_radix_cons, ← c, d] at a b ⊢
    rw [a, ← b]; exact ⟨by ring, by simp [KL.volume, KL.tops]⟩
theorem Spells.nil : Spells D [] [] := fun _ _ _ => rfl
theorem Spells.one {ixs gs} (m : (v, A) ∈ D) (h : Spells D ixs gs) : Spells D (.on [v] :: ixs) (A :: gs) := fun η e x => by
  simp [h η e x, x.get m]
theorem Spells.run {ixs gs vs} (E : Dict) (s : E ⊆ D) (a : vs = E.map (·.1)) (b : A = E.axes) (h : Spells D ixs gs) :
    Spells D (.on vs :: ixs) (A :: gs) := fun η e x => by simp only [vals_cons, List.map_cons, h η e x, a, b, Ix.val_on, (x.radix s).1]
theorem Spells.two {ixs gs w} (m : (v, A) ∈ D) (n : (w, B) ∈ D) (h : Spells D ixs gs) : Spells D (.on [v, w] :: ixs) ((A ++ B) :: gs) :=
  .run [(v, A), (w, B)] (by simp [m, n]) rfl (by simp [Dict.axes]) h
theorem Spells.zero {ixs gs} (h : Spells D ixs gs) : Spells D (.num 0 :: ixs) ([] :: gs) := fun η e x => by simp [h η e x]
theorem Spells.append {a b g h} (x : Spells D a g) (y : Spells D b h) : Spells D (a ++ b) (g ++ h) := fun η e m => by
  simp [x η e m, y η e m]
theorem Spells.mono {ixs gs} (h : Spells D ixs gs) (s : D ⊆ E) : Spells E ixs gs := fun η e m => h η e (m.mono s)
end Readable.Direct.Dy
