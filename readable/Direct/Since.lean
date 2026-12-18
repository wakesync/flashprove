-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Scheduled read against all that was declared before, and the sites whose clamps wait for their stage. -/
import Direct.Tells
import Direct.Clamped
import Direct.Twins.Safeguard
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model List
variable [Setting] {r s : Relation.V} {n k : ℕ} {l l' : Log} {t u : Grid.V} {c c' : Noted}
theorem Steps.above {a g} (h : Steps r n l s k) (m : .table t a g ∈ l) : n ≤ t.table.id := by
  induction h with
  | nil => cases m
  | cons le p _ ih => rcases mem_cons.1 m with rfl | m; exacts [p.1.1, le.trans (ih m)]
/-- A number belongs to one table. -/
def Single (l : Log) : Prop := ∀ t a g u b h, .table t a g ∈ l → .table u b h ∈ l → t.table.id = u.table.id → t = u ∧ a = b
theorem Steps.single (h : Steps r n l s k) : Single l := by
  induction h with
  | nil => exact fun _ _ _ _ _ _ x => (not_mem_nil x).elim
  | cons le p q ih =>
    intro t a g u b h x y e
    rcases mem_cons.1 x with rfl | x' <;> rcases mem_cons.1 y with y | y
    · cases y; exact ⟨rfl, rfl⟩
    · have := q.above y; have := p.1.2; omega
    · subst y; have := q.above x'; have := p.1.2; omega
    · exact ih _ _ _ _ _ _ x' y e
theorem Steps.clamps (h : Steps r n l s k) (p : Clamps l c) : s.clamps = c ++ r.clamps := by
  induction h generalizing c with
  | nil => cases p; rfl
  | @cons _ _ v _ _ _ _ _ _ q _ ih =>
    cases v
    case clamps => obtain ⟨a, b, x, y, rfl⟩ := p; rw [ih y, q.2, x, q.1, append_assoc]
    case hashed | taken | spent => cases p
    case table => rw [ih p, q.2.2]
    case entry => obtain ⟨_, -, -, rfl⟩ := q; exact ih p
    case rule | ruled => obtain ⟨_, rfl⟩ := q; exact ih p
    case own | whole => rw [ih p, q.2.2]
    case last => cases q; exact ih p
    all_goals rw [ih p, q.2]

section
variable [Booked] (r₀ : Relation.V) (n₀ : ℕ) {α β : Type}
/-- Behind the log l, in the state r, m lengthens the log to one that meets Q. -/
def Since (l : Log) (r : Relation.V) (m : RV α) (Q : α → Log → Relation.V → Prop) : Prop := ∀ n, Shaped r → Steps r₀ n₀ l r n →
  Gives (m r) n fun y n' => ∃ all, (Shaped y.2 ∧ Steps r₀ n₀ all y.2 n') ∧ Q y.1 all y.2
variable {r₀ n₀} {m : RV α} {f : α → RV β} {Q : α → Log → Relation.V → Prop} {R : β → Log → Relation.V → Prop}
namespace Since
theorem pure {a} (h : Q a l r) : Since r₀ n₀ l r (pure a) Q := fun _ a b => .pure ⟨l, ⟨a, b⟩, h⟩
theorem bind (h : Since r₀ n₀ l r m Q) (g : ∀ a l r, Q a l r → Since r₀ n₀ l r (f a) R) : Since r₀ n₀ l r (m >>= f) R :=
  fun n a b => (h n a b).bind fun _ n' _ ⟨_, x, q⟩ => g _ _ _ q n' x.1 x.2
theorem mono {Q'} (h : Since r₀ n₀ l r m Q) (g : ∀ a l r, Q a l r → Q' a l r) : Since r₀ n₀ l r m Q' :=
  fun n a b => (h n a b).mono fun _ _ _ ⟨l, x, q⟩ => ⟨l, x, g _ _ _ q⟩
theorem single (h : Single l → Since r₀ n₀ l r m Q) : Since r₀ n₀ l r m Q := fun n a b => h b.single n a b
theorem does {P} (h : Does m P) (g : ∀ a l' s, P a l' → (∃ n k, Steps r n l' s k) → Since r₀ n₀ (l ++ l') s (f a) R) :
    Since r₀ n₀ l r (m >>= f) R := fun n a b => (h r n a).bind fun _ n' _ ⟨_, x, q⟩ =>
  g _ _ _ q ⟨_, _, x⟩ n' (fun w z => a w (x.weights z)) (b.append x)
/-- The same, where only the clamps matter. -/
theorem then' {P} (h : Does m P) (g : ∀ a l' s, P a l' → (∀ c, Clamps l' c → s.clamps = c ++ r.clamps) →
    Since r₀ n₀ (l ++ l') s (f a) R) :
    Since r₀ n₀ l r (m >>= f) R := does h fun a l' s p ⟨_, _, x⟩ => g a l' s p fun _ => x.clamps
theorem made {m : V α} {P} (h : Makes m P) (g : ∀ a, P a → Since r₀ n₀ l r (f a) R) : Since r₀ n₀ l r (StateT.lift m >>= f) R :=
  does (.lift h) fun a _ _ ⟨e, p⟩ ⟨_, _, x⟩ => by subst e; cases x; simpa using g a p
theorem pure_bind {a} (h : Since r₀ n₀ l r (f a) R) : Since r₀ n₀ l r (Pure.pure a >>= f) R := h
theorem assoc {γ} {g : β → RV γ} {S} (h : Since r₀ n₀ l r (m >>= fun a => f a >>= g) S) : Since r₀ n₀ l r (m >>= f >>= g) S := h
theorem get {f : Relation.V → RV β} (h : Since r₀ n₀ l r (f r) R) : Since r₀ n₀ l r (StateT.get >>= f) R := h
theorem forIn {k : α → β → RV (ForInStep β)} {xs : List α} {y} (I : ℕ → β → Log → Relation.V → Prop) (start : I 0 y l r)
    (h : ∀ i z, xs[i]? = some z → ∀ y l r, I i y l r → Since r₀ n₀ l r (k z y) fun o l r => ∃ y, o = .yield y ∧ I (i + 1) y l r) :
    Since r₀ n₀ l r (forIn xs y k) (I xs.length) := by
  induction xs generalizing I y l r with
  | nil => exact pure start
  | cons z xs ih =>
    rw [forIn_cons]; refine (h 0 z rfl y l r start).bind ?_
    rintro _ l r ⟨y, rfl, p⟩; exact ih (fun i => I (i + 1)) p fun i => h (i + 1)
end Since
end

/-- The stages ahead of each layer's own, and the order of the digits in which a site's clamps are counted. -/
class Timed where
  (ahead : ℕ → ℕ) (order : ℕ × ℕ → List Var)
variable [Booked] [M : Model] [Timed] (B : Batch) [Seats B]
/-- The stages of n layers, but for those behind a layer's own, and the stage that closes a site. -/
def begun (n : ℕ) : ℕ := ((range n).map (Timed.ahead · + 1)).sum
def stageOf (q : ℕ × ℕ) : ℕ := if q.2 = 0 then begun q.1 - 1 else begun q.1 + 1
def markOf (q : ℕ × ℕ) : Spec.Ex := Every.markOn M.settings q.1 (Every.tally M.settings Timed.order q) B q.2
def Halves (g : List Axes) (i k : ℕ) (t : Grid.V) (planes : List Tensor.V) : Prop := Does (halvings.V t planes) fun y l =>
  (l = [] ∧ y.axes ⊆ tokens) ∧ ∀ x, Spread x ⟨.cell, i, siteKey k⟩ g t → Is x (Seats.dict B) y ((markOf B (i, k)).val x.W)
/-- The table of a site, and what is noted of it. -/
def CountsAt (l : Log) (i k : ℕ) (t : Grid.V) (c : Noted) : Prop := ∃ g, .table t ⟨.cell, i, siteKey k⟩ g ∈ l ∧
  if (Ten.site M.settings i k).base = 1 then c = [] else ∃ planes, c = [(t.table.id, planes)] ∧ Halves B g i k t planes
abbrev Sites := List (ℕ × ℕ)
/-- The tables are those of these sites, whose notes are in c, and idle ones. -/
inductive Tagged (l : Log) (c : Noted) : List Grid.V → Sites → Prop
  | nil : Tagged l c [] []
  | idle {t ts qs} : Idle l t → Tagged l c ts qs → Tagged l c (t :: ts) qs
  | site {t ts q qs d} : q.2 < 3 → CountsAt B l q.1 q.2 t d → d ⊆ c → Tagged l c ts qs → Tagged l c (t :: ts) (q :: qs)
def Only (l : Log) (c : Noted) : Prop := ∀ y ∈ c, ∃ i, ∃ j < 3, ∃ t d, CountsAt B l i j t d ∧ y ∈ d
def tablesAt (w : List Closing.V) (j : ℕ) : List Grid.V := ((w.map (·.tables))[j]?).getD []
/-- From stage k on, each stage closes the sites of its word. -/
def Waits (l : Log) (c : Noted) (k : ℕ) (w : List Closing.V) (qs : Sites) : Prop :=
  ∀ j, Tagged B l c (tablesAt w j) (qs.filter (stageOf · = k + j))
variable {B} {ts us : List Grid.V} {qs ps : Sites} {w w' : List Closing.V}
theorem CountsAt.mono {i j} (h : CountsAt B l i j t c) (s : l ⊆ l') : CountsAt B l' i j t c := h.imp fun _ => .imp_left (s ·)
omit [Setting] [Booked] M in
theorem begun_succ : begun (n + 1) = begun n + (Timed.ahead n + 1) := by simp [begun, range_succ]
theorem Tagged.mono (h : Tagged B l c ts qs) (a : l ⊆ l') (b : c ⊆ c') : Tagged B l' c' ts qs := by
  induction h with
  | nil => exact .nil
  | idle p _ ih => exact .idle (p.mono a) ih
  | site x p y _ ih => exact .site x (p.mono a) (fun _ m => b (y m)) ih
theorem Tagged.append (h : Tagged B l c ts qs) (g : Tagged B l c us ps) : Tagged B l c (ts ++ us) (qs ++ ps) := by
  induction h with
  | nil => exact g
  | idle p _ ih => exact .idle p ih
  | site x p y _ ih => exact .site x p y ih
theorem Tagged.idles (h : ∀ t ∈ ts, Idle l t) : Tagged B l c ts [] := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .idle (h t (by simp)) (ih fun t m => h t (by simp [m]))
theorem CountsAt.id {i j y} (h : CountsAt B l i j t c) (m : y ∈ c) : y.1 = t.table.id := by
  have := h.choose_spec.2; split at this
  · simp [this] at m
  · obtain ⟨_, rfl, -⟩ := this; rw [mem_singleton.1 m]
theorem CountsAt.busy {i j} (S : Single l) (h : CountsAt B l i j t c) (p : Idle l u) : t.table.id ≠ u.table.id := fun e => by
  obtain ⟨a, g, x, y⟩ := p; rw [← (S _ _ _ _ _ _ h.choose_spec.1 x e).2] at y; simp only [siteKey] at y; split_ifs at y <;>
    simp at y
theorem CountsAt.same {i j i' j'} (S : Single l) (h : CountsAt B l i j t c) (p : CountsAt B l i' j' u c') (a : j < 3) (b : j' < 3)
    (e : t.table.id = u.table.id) : t = u ∧ i = i' ∧ j = j' := by
  obtain ⟨x, y⟩ := S _ _ _ _ _ _ h.choose_spec.1 p.choose_spec.1 e; injection y with _ y z
  exact ⟨x, y, by interval_cases j <;> interval_cases j' <;> simp [siteKey] at z ⊢⟩
theorem Tagged.apart {q : ℕ × ℕ} (S : Single l) (h : Tagged B l c ts qs) (a : q.2 < 3) (p : CountsAt B l q.1 q.2 t c') (n :
    q ∉ qs) :
    t.table.id ∉ ts.map (·.table.id) := by
  induction h with
  | nil => simp
  | idle x _ ih => simpa [p.busy S x] using ih n
  | site x y _ _ ih =>
    rw [mem_cons, not_or] at n; rw [map_cons, mem_cons, not_or]
    exact ⟨fun e => n.1 (Prod.ext (p.same S y a x e).2.1 (p.same S y a x e).2.2), ih n.2⟩
theorem Tagged.filter (S : Single l) (h : Tagged B l c ts qs) (g : Tagged B l c us ps) (n : ∀ q ∈ ps, q ∉ qs) :
    Tagged B l (c.filter (·.1 ∉ ts.map (·.table.id))) us ps := by
  induction g with
  | nil => exact .nil
  | idle p _ ih => exact .idle p (ih n)
  | site x p y _ ih => exact .site x p (fun z m => mem_filter.2 ⟨y m, decide_eq_true (p.id m ▸ h.apart S x p (n _ (by simp)))⟩)
                         (ih fun q m => n q (by simp [m]))
abbrev counts (q : ℕ × ℕ) : Bool := (Ten.site M.settings q.1 q.2).base ≠ 1
/-- The notes that are found for the tables. -/
theorem Tagged.found (S : Single l) (o : Only B l c) (h : Tagged B l c ts qs) :
    Forall₂ (fun y q => q.2 < 3 ∧ counts q ∧ CountsAt B l q.1 q.2 y.1 [(y.1.table.id, y.2)])
      (ts.filterMap fun t => (c.lookup t.table.id).map (t, ·)) (qs.filter counts) := by
  have mem {i x} (e : c.lookup i = some x) : (i, x) ∈ c := by obtain ⟨_, _, rfl, -⟩ := lookup_eq_some_iff.1 e; simp
  induction h with
  | nil => exact .nil
  | @idle t _ _ p _ ih =>
    cases e : c.lookup t.table.id with
    | none => simpa [e] using ih
    | some x => obtain ⟨_, _, -, _, _, y, z⟩ := o _ (mem e); exact absurd (y.id z).symm (y.busy S p)
  | @site t _ q _ d a p b _ ih =>
    cases e : c.lookup t.table.id with
    | none =>
      have := p.choose_spec.2; split at this
      · simpa [e, *] using ih
      · obtain ⟨x, rfl, -⟩ := this; simpa using lookup_eq_none_iff.1 e _ (b mem_cons_self)
    | some x =>
      obtain ⟨_, _, a', _, _, y, z⟩ := o _ (mem e); obtain ⟨rfl, rfl, rfl⟩ := p.same S y a a' (y.id z)
      have := y.choose_spec.2; split at this
      · simp [this] at z
      · obtain ⟨x, rfl, -⟩ := this; cases mem_singleton.1 z
        rw [filterMap_cons_some (by rw [e]; rfl), filter_cons_of_pos (by simpa)]; exact .cons ⟨a, by simpa, y⟩ ih
theorem Only.mono (h : Only B l c) (a : l ⊆ l') (b : c' ⊆ c) : Only B l' c' :=
  fun y m => let ⟨i, j, x, t, d, p, q⟩ := h y (b m); ⟨i, j, x, t, d, p.mono a, q⟩
theorem CountsAt.only {i j} (p : CountsAt B l i j t c) (a : j < 3 := by decide) : Only B l c := fun _ m => ⟨i, j, a, t, _, p, m⟩
/-- By stage, the tables with their sites. -/
theorem Waits.of {all tags} (e : w.map (·.tables) = all) (h : Forall₂ (Tagged B l c) all tags)
    (p : ∀ j, qs.filter (stageOf · = k + j) = tags[j]?.getD [] := by
      rintro (_ | _ | _ | _ | j) <;> simp [stageOf, begun_succ, List.filter_cons] <;> omega) : Waits B l c k w qs := fun j => by
  rw [tablesAt, e, p]; clear e p; induction h generalizing j with
  | nil => exact .nil
  | cons a _ ih => cases j; exacts [a, ih _]
theorem Waits.mono (h : Waits B l c k w qs) (a : l ⊆ l') (b : c ⊆ c') : Waits B l' c' k w qs := fun j => (h j).mono a b
omit [Booked] M [Timed] in
theorem tablesAt_beside {j} : tablesAt (beside.V w w') j = tablesAt w j ++ tablesAt w' j := by
  simp only [tablesAt, beside.V, getElem?_map, getElem?_zipWithAll]; cases w[j]? <;> cases w'[j]? <;>
    first | rfl | exact (append_nil _).symm
theorem Waits.beside (h : Waits B l c k w qs) (g : Waits B l c k w' ps) : Waits B l c k (beside.V w w') (qs ++ ps) :=
  fun j => by rw [tablesAt_beside, filter_append]; exact (h j).append (g j)
theorem Waits.next (S : Single l) (h : Waits B l c k w qs) : Waits B l (c.filter (·.1 ∉ (tablesAt w 0).map (·.table.id)))
    (k + 1) w.tail qs :=
  fun j => by
    have := (h 0).filter S (h (j + 1)) (by simp; omega)
    rwa [show k + (j + 1) = k + 1 + j by omega, show tablesAt w (j + 1) = tablesAt w.tail j by simp [tablesAt]] at this
theorem Waits.tail (h : Waits B l c k w qs) : Waits B l c (k + 1) w.tail qs := fun j => by
  have := h (j + 1); rwa [show k + (j + 1) = k + 1 + j by omega, show tablesAt w (j + 1) = tablesAt w.tail j by
    simp [tablesAt]] at this
end Readable.Direct
