-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a class's batch take what the log takes. -/
import Direct.MenuEnded
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model List
variable [Setting] [Booked] {l l' : Log} {ps : List Planned.V} {r₀ r : Relation.V} {n₀ : ℕ} {α β : Type}
theorem Since.past {ids P R} {m : RV α} {f : α → RV β} {y : Atom.V} {k g} (h : Past ids m P) (old : .kept y k g ∈ l) (s : ids ⊆ y.reads)
    (go : ∀ a l' s, P a l' → Since r₀ n₀ (l ++ l') s (f a) R) : Since r₀ n₀ l r (m >>= f) R := fun n a b => by
  have low {r n l s m} (b : Steps r n l s m) (old : .kept y k g ∈ l) : ∀ i ∈ y.reads, i < m := by
    induction b with
    | nil => cases old
    | cons le p q ih => rcases mem_cons.1 old with rfl | old; exacts [fun i u => (p.1.2 i u).trans_le q.le, ih old]
  exact (h r n a fun i u => low b old i (s u)).bind fun _ n' _ ⟨_, x, q⟩ => go _ _ _ q n' (fun w z => a w (x.weights z)) (b.append x)
theorem Since.then'' {P R} {m : RV α} {f : α → RV β} (h : Does m P) (g : ∀ a l' s, P a l' → Since r₀ n₀ (l ++ l') s (f a) R) :
    Since r₀ n₀ l r (m >>= f) R := .does h fun a l' s p _ => g a l' s p
theorem Since.assoc' {γ S} {m : RV α} {k : α → RV β} {g : β → RV γ} (h : Since r₀ n₀ l r (m >>= k >>= g) S) :
    Since r₀ n₀ l r (m >>= fun a => k a >>= g) S := h
theorem Since.foldlM {k : β → α → RV β} {xs : List α} {y} (I : ℕ → β → Log → Prop) (start : I 0 y l)
    (h : ∀ i z, xs[i]? = some z → ∀ y l r, I i y l → Since r₀ n₀ l r (k y z) fun y l _ => I (i + 1) y l) :
    Since r₀ n₀ l r (xs.foldlM k y) fun y l _ => I xs.length y l := by
  induction xs generalizing I y l r with
  | nil => exact .pure start
  | cons z xs ih => rw [foldlM_cons]; exact (h 0 z rfl y l r start).bind fun y l r p => ih (fun i => I (i + 1)) p fun i => h (i + 1)

variable (H : Known) (tabs : List Tab) (rank : Nm → ℕ)
/-- The log says R with names of ranks under ρ, in these stages. -/
structure Going (l : Log) (ρ : ℕ) (R : Known) (ps : List Planned.V) : Prop where
  told : ∃ names, Says H l names R tabs ∧ names.Nodup ∧ ∀ n ∈ names, n.kind = .cell ∧ rank n < ρ
  (taken : Taken' l ps) (flat : ∀ x ∈ ps, x.lasting = [])
variable {H tabs rank} {K P R R' : Known} {ρ ρ' : ℕ}
theorem Taken'.more (h : Taken' l ps) (g : ∀ v ∈ l', v.closing = [] ∧ v.due = []) : Taken' (l ++ l') ps :=
  ⟨by rw [← h.1.1, ← h.1.2]; simp [flatMap_eq_nil_iff.2 fun v m => (g v m).1, flatMap_eq_nil_iff.2 fun v m => (g v m).2],
    fun t m => let ⟨p, ts, a, b⟩ := h.2 t m; ⟨p, ts, mem_append_left _ a, b⟩⟩
theorem Event.Inside.takes {v : Event} (h : v.Inside) : v.closing = [] ∧ v.due = [] := by cases v <;> first | exact h.elim | exact ⟨rfl, rfl⟩
namespace Going
theorem congr (h : Going H tabs rank l ρ R ps) (le : ρ ≤ ρ') (e : ∀ x, R x ↔ R' x) : Going H tabs rank l ρ' R' ps :=
  let ⟨n, x, y, z⟩ := h.told; ⟨⟨n, x.mono (fun _ => id) .rfl (fun x _ => e x) fun _ => id, y, fun k m => (z k m).imp_right (·.trans_le le)⟩, h.2, h.3⟩
theorem tell {names tabs'} (h : Going H tabs rank l ρ R ps) (t : Tells K l' names R' tabs' P) (k : Knows H l K) (u : tabs' ⊆ tabs)
    (n : names.Nodup ∧ ∀ n ∈ names, n.kind = .cell ∧ rank n = ρ') (le : ρ ≤ ρ') (s : ∀ v ∈ l', v.closing = [] ∧ v.due = []) :
    Going H tabs rank (l ++ l') (ρ' + 1) (fun x => R x ∧ R' x) ps ∧ Knows H (l ++ l') P := by
  obtain ⟨_, x, y, z⟩ := h.told
  refine ⟨⟨⟨_, x.append (t.1.mono k .rfl (fun _ _ => .rfl) u), nodup_append.2 ⟨y, n.1, ?_⟩, forall_mem_append.2 ⟨fun k m => ?_, fun k m => ?_⟩⟩,
    h.2.more s, h.3⟩, fun x m => have m := Known.after_append.1 m; t.2 x ⟨k x m.1, m.2⟩⟩
  · rintro k m _ m' rfl; have := z k m; have := n.2 k m'; omega
  · exact (z k m).imp_right (by omega)
  · exact (n.2 k m).imp_right (by omega)
/-- A part without names. -/
theorem rules (h : Going H tabs rank l ρ R ps) (t : Tells K l' [] R' [] P) (k : Knows H l K) (s : ∀ v ∈ l', v.closing = [] ∧ v.due = []) :
    Going H tabs rank (l ++ l') ρ (fun x => R x ∧ R' x) ps := by
  obtain ⟨_, x, y⟩ := h.told
  exact ⟨⟨_, (x.append (t.1.mono k .rfl (fun _ _ => .rfl) (nil_subset _))).mono (fun _ => id) (by simp) (fun _ _ => .rfl) fun _ => id, y⟩, h.2.more s, h.3⟩
theorem declared {keys i tabs'} (h : Going H tabs rank l ρ R ps) (t : Declared K keys i R' tabs' P l') (k : Knows H l K) (u : tabs' ⊆ tabs)
    (n : ∀ key ∈ keys, rank ⟨.cell, i, key⟩ = ρ') (le : ρ ≤ ρ') : Going H tabs rank (l ++ l') (ρ' + 1) (fun x => R x ∧ R' x) ps ∧ Knows H (l ++ l') P :=
  let ⟨a, _, b, c⟩ := t
  h.tell c k u ⟨b.1, fun ⟨_, _, _⟩ m => by obtain ⟨rfl, rfl, e⟩ := b.2 _ m; exact ⟨rfl, n _ e⟩⟩ le fun v m => (a v m).takes
theorem skip {ps'} (h : Going H tabs rank l ρ R ps) (s : Taken' (l ++ l') ps') (f : ∀ x ∈ ps', x.lasting = [])
    (p : ∀ y ∈ l', y.name = none ∧ y.Laid ∧ y.Good ∧ ∀ x, y.Holds x := by simp [Event.name, Event.Laid, Event.Good, Event.Holds, Event.Kept, Event.At]) :
    Going H tabs rank (l ++ l') ρ R ps' := by
  have t : Tells (H.after l) l' [] (fun _ => True) tabs fun _ => True := by
    clear s; induction l' with
    | nil => exact .nil fun _ _ => trivial
    | cons y v ih => exact (ih fun y m => p y (by simp [m])).skip (p y (by simp))
  obtain ⟨n, x, y⟩ := h.told
  exact ⟨⟨n, (x.append t.1).mono (fun _ => id) (by simp) (by simp) fun _ => id, y⟩, s, f⟩
theorem hashed {among ts} (h : Going H tabs rank l ρ R ps) : Going H tabs rank (l ++ [.hashed among ts]) ρ R ps :=
  h.skip (h.2.more (by simp [Event.closing, Event.due])) h.3
theorem weights (h : Going H tabs rank l ρ R ps) (g : ∀ v ∈ l', ∃ w, v = .weight w) : Going H tabs rank (l ++ l') ρ R ps :=
  h.skip (h.2.more fun v m => by obtain ⟨_, rfl⟩ := g v m; exact ⟨rfl, rfl⟩) h.3 fun v m => by
    obtain ⟨_, rfl⟩ := g v m; simp [Event.name, Event.Laid, Event.Good, Event.Holds, Event.Kept, Event.At]
theorem take {p : Planned.V} (h : Going H tabs rank l ρ R ps) (e : p.lasting = []) (g : ∀ t ∈ p.hashed, ∃ q ts, .hashed q ts ∈ l ∧ t ∈ ts) :
    Going H tabs rank (l ++ [.taken p.closing p.due]) ρ R (ps ++ [p]) :=
  h.skip ⟨by simp only [Log.closings, Log.dues, closings, flatMap_append, ← h.2.1.1, ← h.2.1.2]; exact ⟨rfl, rfl⟩, fun t m => by
    rw [flatMap_append, mem_append, flatMap_singleton, e, nil_append] at m
    obtain ⟨q, ts, a, b⟩ := m.elim (h.2.2 t) (g t); exact ⟨q, ts, mem_append_left _ a, b⟩⟩ (forall_mem_append.2 ⟨h.3, by simpa⟩)
variable {T : Menu.Timetable.V}
theorem stage {kept coming own} (h : Going H tabs rank l ρ R T.stages) : Since r₀ n₀ l r (Menu.Timetable.stage.V T kept coming own) fun U l' _ =>
    (l ⊆ l' ∧ outputs U.stages = outputs T.stages ++ own) ∧ Going H tabs rank l' ρ R U.stages :=
  .then'' .takeUnhashed fun ts _ _ ⟨e, _⟩ => .get <| .then'' .take fun y _ _ ⟨e', _⟩ => .pure <| by
    subst e e'
    exact ⟨⟨fun _ m => mem_append_left _ (mem_append_left _ m), flatMap_append.trans (congrArg _ (append_nil _))⟩, h.hashed.take (p := ⟨_, _, _, _, _, _⟩) rfl fun t m => ⟨_, ts, mem_append_right _ mem_cons_self, mem_sortBy.1 m⟩⟩
theorem farStages {far counts} (h : Going H tabs rank l ρ R T.stages) : Since r₀ n₀ l r (Menu.Timetable.farStages.V T far counts) fun U l' _ =>
    (l ⊆ l' ∧ outputs U.stages = outputs T.stages) ∧ Going H tabs rank l' ρ R U.stages := by
  unfold Menu.Timetable.farStages.V; split; · exact .pure ⟨⟨fun _ => id, rfl⟩, h⟩
  exact .get <| .foldlM (fun _ (U : Menu.Timetable.V) l' => (l ⊆ l' ∧ outputs U.stages = outputs T.stages) ∧ Going H tabs rank l' ρ R U.stages) ⟨⟨fun _ => id, rfl⟩, h⟩
    fun _ _ _ U l' _ ⟨⟨a, b⟩, c⟩ => .then'' .take fun y _ _ ⟨e, _⟩ => .pure <| by
      subst e; exact ⟨⟨fun _ m => mem_append_left _ (a m), flatMap_append.trans ((append_nil _).trans b)⟩,
        c.take (p := ⟨_, _, _, _, _, _⟩) rfl fun _ m => (not_mem_nil m).elim⟩
end Going
/-- The last stage takes all tables. -/
theorem Since.takeAll {oracles S} {f : _ → RV β} (go : ∀ y s, s.tables = [] → Since r₀ n₀ (l ++ [.taken y.1 y.2]) s (f y) S) :
    Since r₀ n₀ l r (take.V (r.tables.map (·.toGrid)) oracles >>= f) S := .does .take fun y _ s ⟨e, a, _⟩ ⟨_, _, b⟩ => by
  subst e; obtain _ | ⟨-, ⟨ids, p, ⟨-, c⟩, d, -, rfl⟩, _ | _⟩ := b
  rw [d] at c; rw [d, found_ids (fun y : Ruled.V => y.toGrid.table.id) c] at a
  exact go y _ (filter_eq_nil_iff.2 fun t m => by simpa [a] using ⟨t, m, rfl⟩)
end Readable.Direct
