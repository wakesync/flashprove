-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Runs read against all that was declared before, and the stages that they plan. -/
import Dyadic.Planned
import Dyadic.Declares
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List Readable.Bfloat Bfloat
variable [Setting] {l l' : Log} {ps : List Plan.V}
def Event.batch : Event → List Tensor.V | .batched d _ => d | _ => []
structure Logged (l : Log) (ps : List Plan.V) : Prop where
  (tables : l.closings = closings ps) (due : l.dues = ps.flatMap (·.due)) (exact : l.flatMap (·.batch) = ps.flatMap (·.exact))
  sites : ∀ p ∈ ps, .batched p.exact p.sites ∈ l ∧ ∃ a b, .hashed a p.ahead ∈ l ∧ .hashed b p.behind ∈ l
theorem Logged.append (h : Logged l ps) (g : ∀ v ∈ l', v.closing = [] ∧ v.due = [] ∧ v.batch = []) : Logged (l ++ l') ps :=
  ⟨by rw [← h.1, Log.closings, flatMap_append, flatMap_eq_nil_iff.2 (g · · |>.1), append_nil],
    by rw [← h.2, Log.dues, flatMap_append, flatMap_eq_nil_iff.2 (g · · |>.2.1), append_nil],
    by rw [← h.3, flatMap_append, flatMap_eq_nil_iff.2 (g · · |>.2.2), append_nil], fun p m => let ⟨a, _, _, b, c⟩ := h.4 p m
    ⟨mem_append_left _ a, _, _, mem_append_left _ b, mem_append_left _ c⟩⟩
theorem Alters.facts {s s'} (h : Alters s l s') : (∀ a, a ∈ l.flatMap (·.batch) ∨ a ∈ s'.exact ↔ a ∈ s.exact ∨ .exact a ∈ l) ∧
    (∀ y, y ∈ s'.all ↔ .site y ∈ l ∨ y ∈ s.all) ∧ (∃ more, s'.named = more ++ s.named ∧ ∀ a ∈ more, .named a ∈ l) ∧ s'.copies = s.copies ∧
    ∀ d ys, .batched d ys ∈ l → ys ⊆ s'.all := by
  induction h with
  | nil a => simp [a.1, a.2]
  | @cons s v u l s' a _ ih =>
    obtain ⟨a, b, c, d⟩ := a; obtain ⟨e, f, ⟨more, g, o⟩, i, j⟩ := ih
    refine ⟨fun z => ?_, fun y => ?_, ⟨_, g.trans (c ▸ (append_assoc ..).symm), forall_mem_append.2 ⟨fun y m => .tail _ (o y m), by cases v <;> simp⟩⟩, i.trans d, fun z ys m => (mem_cons.1 m).elim (fun q y k => ?_) (j z ys)⟩
    · rw [flatMap_cons, mem_append, or_assoc, e, ← Array.mem_toList_iff, ← Array.mem_toList_iff (xs := s.exact)]
      cases v <;> first | (rw [← a.1.mem_iff]; simp [Event.batch, or_assoc]) | (rw [a]; simp [Event.batch, or_assoc])
    · rw [f, b]; cases v <;> simp [or_left_comm, or_assoc]
    · subst q; exact (f y).2 (.inr (b ▸ a.2 k))
variable [Booked] {α β : Type} {m : XV α} {k : α → XV β} {S : β → Log → Sites.V → Relation.V → Prop}
/-- Behind the log l, m lengthens it to one that meets Q. -/
def After (l : Log) (m : XV α) (Q : α → Log → Sites.V → Relation.V → Prop) : Prop := ∀ s r n, Cached s → Shaped r →
  Gives (m s r) n fun y n' => ∃ l', (Steps r n l' y.2 n' ∧ Alters s l' y.1.2 ∧ Cached y.1.2) ∧ Q y.1.1 (l ++ l') y.1.2 y.2
namespace After
theorem pure {y} (h : ∀ s r, S y l s r) : After l (pure y) S := fun _ _ _ c _ => .pure ⟨[], ⟨.nil le_rfl, .same nofun, c⟩, by simp [h]⟩
theorem bind {Q : α → Log → Prop} (h : After l m fun y l _ _ => Q y l) (g : ∀ y l, Q y l → After l (k y) S) : After l (m >>= k) S :=
  fun s r n c p => (h s r n c p).bind fun y n' _ ⟨_, a, q⟩ => (g _ _ q y.1.2 y.2 n' a.2.2 fun w z => p w (a.1.weights z)).mono
    fun _ _ _ ⟨_, b, p⟩ => ⟨_, ⟨a.1.append b.1, a.2.1.append b.2.1, b.2.2⟩, append_assoc .. ▸ p⟩
theorem then' {P} (h : Declares m P) (g : ∀ y l', P y l' → After (l ++ l') (k y) S) : After l (m >>= k) S :=
  bind (Q := fun y u => ∃ l', u = l ++ l' ∧ P y l') (fun s r n c p => (h s r n c p).mono fun _ _ _ ⟨u, a, q⟩ => ⟨u, a, u, rfl, q⟩)
    fun y _ ⟨u, e, q⟩ => e ▸ g y u q
theorem quiet {P : α → Prop} (h : Declares m fun y l => l = [] ∧ P y) (g : ∀ y, P y → After l (k y) S) : After l (m >>= k) S :=
  then' h fun y _ ⟨e, p⟩ => by simpa [e] using g y p
theorem assoc {γ} {i : γ → XV α} {m : XV γ} (h : After l (m >>= fun y => i y >>= k) S) : After l ((m >>= i) >>= k) S := h
theorem forIn {f : α → β → XV (ForInStep β)} {xs : List α} {y} (I : ℕ → β → Log → Prop) (start : I 0 y l)
    (h : ∀ i z, xs[i]? = some z → ∀ y l, I i y l → After l (f z y) fun o l _ _ => ∃ y, o = .yield y ∧ I (i + 1) y l) :
    After l (forIn xs y f) fun y l _ _ => I xs.length y l := by
  induction xs generalizing I y l with
  | nil => exact pure fun _ _ => start
  | cons z xs ih => rw [forIn_cons]; exact (h 0 z rfl y l start).bind fun _ _ ⟨_, e, p⟩ => e ▸ ih (I <| · + 1) p fun i => h (i + 1)
end After
theorem Declares.plan {more behind os last held} : Declares (plan.V more behind os last held) fun p l => p.outputs = os ∧
    ∃ a b c, l = [.spent a, .hashed b p.behind, .hashed c p.ahead] ++ [.taken p.closing p.due, .batched p.exact p.sites] := fun s r n c h => by
  have sites (ts : List Grid.V) (s r n) : Gives ((ts.flatMapM sitesOf.V : XV _) s r) n fun y _ => y.1.1 ⊆ s.all ∧ y.1.2 = s ∧ y.2 = r := by
    induction ts with
    | nil => exact .pure (by simp)
    | cons t ts ih =>
      rw [flatMapM_cons]; exact ih.bind fun _ _ _ q => .pure ⟨append_subset.2 ⟨fun _ m => mem_of_mem_filter (mem_sortBy.1 m), q.1⟩, q.2⟩
  refine (sites _ _ r n).bind ?_; rintro ⟨⟨ys, _⟩, _⟩ _ le ⟨sub, rfl, rfl⟩
  have steps ws ts : Does (do let o ← spend.V ws; let b ← takeUnhashed.V behind; let a ← takeUnhashed.V fun _ => true; return (o, b, a, ← take.V ts o))
      fun z l => l = [.spent ws, .hashed behind z.2.1, .hashed (fun _ => true) z.2.2.1] ++ [.taken z.2.2.2.1 z.2.2.2.2] :=
    .one .spend fun _ _ => .one .takeUnhashed fun _ _ => .one .takeUnhashed fun _ _ => .one .take fun _ _ => .pure rfl
  refine (steps _ _ _ _ h).bind (f := fun y => Pure.pure ((Plan.V.mk y.1.2.2.2.1 ys y.1.2.2.2.2 _ y.1.2.2.1 y.1.2.1 y.1.1 _ _ _ os last, _), y.2)) ?_
  rintro y _ _ ⟨l, a, rfl⟩; refine .pure ⟨_, ?_, rfl, (s.waiting.head! ++ more).weights, behind, fun _ => true, append_assoc _ [_] [_]⟩
  refine ⟨(a.earlier le).append (.cons le_rfl ⟨trivial, rfl⟩ (.nil le_rfl)), (Alters.same (by simp [Event.Alters])).append (.cons ?_ (.same (by simp))), c⟩
  exact ⟨⟨by rw [partition_eq_filter_filter]; exact filter_append_perm .., sub⟩, rfl, rfl, rfl⟩
/-- The log says R with names of ranks under ρ, in these stages, and K is known behind it. -/
structure Sofar (N : Nm → Prop) (time : Nm → ℕ) (H : Known) (l : Log) (ρ : ℕ) (R K : Known) (ps : List Plan.V) : Prop where
  told : ∃ names, Says H l names R [] ∧ names.Nodup ∧ ∀ n ∈ names, N n ∧ time n < ρ
  (logged : Logged l ps) (knows : ∀ x, H.after l x → K x)
def Timed (N : Nm → Prop) (time : Nm → ℕ) (names : List Nm) (ρ : ℕ) : Prop := names.Nodup ∧ ∀ n ∈ names, N n ∧ time n = ρ
variable {H R R' K K' : Known} {ρ ρ' : ℕ} {N : Nm → Prop} {time : Nm → ℕ}
theorem Sofar.nil : Sofar N time H [] 0 (fun _ => True) (fun _ => True) [] := ⟨⟨_, .nil, .nil, nofun⟩, ⟨rfl, rfl, rfl, nofun⟩, fun _ _ => trivial⟩
variable (h : Sofar N time H l ρ R K ps)
include h
theorem Sofar.congr (le : ρ ≤ ρ') (e : ∀ x, H x → (R x ↔ R' x)) (f : ∀ x, H x → K x → K' x) : Sofar N time H l ρ' R' K' ps :=
  let ⟨n, x, y, z⟩ := h.told
  ⟨⟨n, x.mono (fun _ => id) .rfl e fun _ => id, y, fun k m => (z k m).imp_right (·.trans_le le)⟩, h.2, fun x a => f x a.1 (h.3 x a)⟩
theorem Sofar.add {names P ps'} (t : Tells K' l' names R' [] P) (a : ∀ x, H x → K x → K' x) (n : Timed N time names ρ') (le : ρ ≤ ρ')
    (s : Logged (l ++ l') ps') : Sofar N time H (l ++ l') (ρ' + 1) (fun x => R x ∧ R' x) (fun x => K x ∧ P x) ps' := by
  obtain ⟨old, x, y, z⟩ := h.told; have k x (u : H.after l x) := a x u.1 (h.3 x u)
  exact ⟨⟨_, x.append (t.1.mono k .rfl (fun _ _ => .rfl) fun _ => id), nodup_append.2 ⟨y, n.1, fun u p v q e => by
      have := (z u p).2; rw [e, (n.2 v q).2] at this; omega⟩, forall_mem_append.2 ⟨fun u p => (z u p).imp_right (by omega),
      fun u p => (n.2 u p).imp_right (by omega)⟩⟩, s, fun x m => have m := Known.after_append.1 m; ⟨h.3 x m.1, t.2 x ⟨k x m.1, m.2⟩⟩⟩
theorem Sofar.tell {C names P} (t : Yields K' m C names R' P) (a : ∀ x, H x → K x → K' x) (n : Timed N time names ρ') (le : ρ ≤ ρ')
    (go : ∀ y l, C y → Sofar N time H l (ρ' + 1) (fun x => R x ∧ R' x) (fun x => K x ∧ P y x) ps → After l (k y) S) : After l (m >>= k) S :=
  .then' t fun y _ q => go y _ q.1 (h.add q.2.2 a n le (h.2.append fun v u => by have := q.2.1 v u; cases v <;> trivial))
theorem Sofar.weight {name n g} {k : _ → XV β} (b : Booked.float name n g) (go : ∀ (w : Atom.V) l, (w : Tensor.V).Good → w.axes = g.flatten →
    Sofar N time H l ρ R (fun x => K x ∧ Titled x n g 133 w) ps → After l (k w) S) : After l (StateT.lift (weight.V name) >>= k) S := .then'
  (Yields.last (H := fun _ => True) (.weight b fun w G a => .pure (C := fun w : Atom.V => (w : Tensor.V).Good ∧ w.axes = g.flatten) ⟨G, a⟩ fun _ => And.right))
  fun w _ q => go w _ q.1.1 q.1.2 <| let ⟨n, x, y⟩ := h.told
    ⟨⟨n, (x.append (q.2.2.1.mono (fun _ _ => trivial) .rfl (fun _ _ => .rfl) fun _ => id)).mono (fun _ => id) (by simp) (by simp) fun _ => id, y⟩,
      h.2.append fun v u => by have := q.2.1 v u; cases v <;> trivial,
      fun x m => have m := Known.after_append.1 m; ⟨h.3 x m.1, q.2.2.2 x ⟨trivial, m.2⟩⟩⟩
theorem Sofar.skip {ps'} (p : Tells (fun _ => True) l' [] (fun _ => True) [] fun _ => True) (s : Logged (l ++ l') ps') :
    Sofar N time H (l ++ l') ρ R K ps' := let ⟨n, x, y⟩ := h.told
  ⟨⟨n, (x.append (p.1.mono (fun _ _ => trivial) .rfl (fun _ _ => .rfl) fun _ => id)).mono (fun _ => id) (by simp) (by simp) fun _ => id, y⟩,
    s, fun x m => h.3 x (Known.after_append.1 m).1⟩
local macro "idle" : term => `(⟨rfl, trivial, trivial, fun _ => ⟨trivial, fun _ _ => trivial⟩⟩)
theorem Sofar.hash {p} {k : _ → XV β} (go : ∀ y l, Sofar N time H l ρ R K ps → After l (k y) S) : After l (StateT.lift (takeUnhashed.V p) >>= k) S :=
  .then' (.lift (Does.takeUnhashed.mono fun _ _ q => ⟨q, by simp [q.1, Event.Alters]⟩)) fun y _ q =>
    q.1 ▸ go y _ (h.skip (.skip idle (.nil fun _ _ => trivial)) (h.2.append (by simp [Event.closing, Event.due, Event.batch])))
theorem Sofar.plan {more behind os last held} {k : _ → XV β} (go : ∀ p l, p.outputs = os → Sofar N time H l ρ R K (ps ++ [p]) → After l (k p) S) :
    After l (plan.V more behind os last held >>= k) S := .then' .plan fun p _ ⟨o, _, _, _, e⟩ => e ▸ go p _ o (h.skip
  (.skip idle (.skip idle (.skip idle (.skip idle (.skip idle (.nil fun _ _ => trivial))))))
  ⟨by simp [← h.2.1, Event.closing, Log.closings, closings], by simp [← h.2.2, Event.due, Log.dues], by simp [← h.2.3, Event.batch],
    forall_mem_append.2 ⟨fun q m => let ⟨a, _, _, b, c⟩ := h.2.4 q m; ⟨mem_append_left _ a, _, _, mem_append_left _ b, mem_append_left _ c⟩,
      forall_mem_singleton.2 ⟨by simp, _, _, mem_append_right _ (.tail _ (.tail _ (.head _))), mem_append_right _ (.tail _ (.head _))⟩⟩⟩)
end Readable.Direct.Dy
