-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The gauge: a copy of the text that keeps a grade of each array. 0: it rests on coins alone; 1: on messages; d + 1: it has the degree d in the words. -/
import Protocol.BinaryField
import Protocol.Hiding.Rerun
namespace Readable.Gauge
open KL
class Setting where parameters : Parameters
def top : ℕ := 1000
def Computed (i : ℕ) : Prop := 2 ^ 44 ≤ i ∧ i % 16 = 0
def Masks (i : ℕ) : Prop := 2 ^ 40 ≤ i ∧ i % 8 = 7
instance (i) : Decidable (Computed i) := inferInstanceAs (Decidable (_ ∧ _))
instance (i) : Decidable (Masks i) := inferInstanceAs (Decidable (_ ∧ _))
def fixedGrade (i : ℕ) : ℕ := if i = wordsNumber ∨ Masks i then 2 else if 2 ^ 25 ≤ i ∧ i < 2 ^ 34 then 1 else 0
variable [Setting]
/-- The grades of the first arrays that were computed. -/
structure World [Setting] where (size : ℕ) (computed : ℕ → ℕ)
def World.old (ω : World) (i : ℕ) : Prop := (i < 2 ^ 38 ∨ 2 ^ 44 ≤ i ∧ i % 8 = 0) ∧ (Computed i → i < 2 ^ 44 + 16 * ω.size)
def World.grade (ω : World) (i : ℕ) : ℕ := if Computed i then ω.computed i else fixedGrade i
instance : Preorder World where
  le a b := a.size ≤ b.size ∧ ∀ i, a.old i → b.grade i = a.grade i
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, fun i a => (g.2 i ⟨a.1, fun c => by have := a.2 c; have := h.1; omega⟩).trans (h.2 i a)⟩
def World.Has (ω : World) (n i : ℕ) : Prop := ω.old i ∧ ω.grade i ≤ n
theorem World.Has.mono {ω ω' : World} {n n' i} (h : ω.Has n i) (le : ω ≤ ω') (g : n ≤ n' := by rfl) : ω'.Has n' i :=
  ⟨⟨h.1.1, fun c => by have := h.1.2 c; have := le.1; omega⟩, (le.2 i h.1).trans_le (h.2.trans g)⟩
/-- Or a mask, or the stand-in for a half. -/
def World.Reads (ω : World) (n i : ℕ) : Prop := ((i = 2 ^ 40 + 6 ∨ Masks i) ∨ ω.old i) ∧ ω.grade i ≤ n
theorem World.Has.reads {ω : World} {n i} (h : ω.Has n i) : ω.Reads n i := ⟨.inr h.1, h.2⟩
theorem World.Reads.later {ω ω' : World} {n i} (h : ω.Reads n i) (le : ω ≤ ω') : ω'.grade i = ω.grade i :=
  h.1.elim (fun _ => have : ¬Computed i := by unfold Computed Masks at *; omega
    (if_neg this).trans (if_neg this).symm) (le.2 i)
theorem World.Reads.mono {ω ω' : World} {n n' i} (h : ω.Reads n i) (le : ω ≤ ω') (g : n ≤ n' := by rfl) : ω'.Reads n' i :=
  ⟨h.1.imp_right (Has.mono ⟨·, le_rfl⟩ le |>.1), (h.later le).trans_le (h.2.trans g)⟩
theorem World.half (ω : World) : ω.grade (2 ^ 40 + 6) = 0 := (if_neg (by decide)).trans (by decide)
theorem World.mask (ω : World) {i} (h : i = wordsNumber ∨ Masks i) : ω.grade i = 2 := (if_neg (by unfold Computed Masks wordsNumber at *; omega)).trans (if_pos h)

class Sem (α : Type) (β : outParam Type) where
  den : World → α → β → Prop
  mono : ∀ {ω ω' a b}, ω ≤ ω' → den ω a b → den ω' a b
export Sem (den)
/-- Types that mean themselves. -/
class Plain (α : Type)
instance {α} [Plain α] : Sem α α := ⟨fun _ a b => a = b, fun _ h => h⟩
instance : Plain ℕ := {}
instance : Plain ℤ := {}
instance : Plain Bool := {}
instance : Plain PUnit := {}
instance : Plain ℚ := {}
instance : Plain String := {}
instance : Plain ℚ≥0 := {}
instance : Plain Parameters := {}
instance : Plain Use := {}
instance : Plain Veil := {}
instance : Plain Own := {}
instance : Plain Made := {}
instance : Plain Main.Given := {}
section
variable {α β α' β' : Type} [Sem α β] [Sem α' β']
instance : Sem (α → α') (β → β') :=
  ⟨fun ω f g => ∀ ω', ω ≤ ω' → ∀ a b, den ω' a b → den ω' (f a) (g b), fun h g _ h' => g _ (h.trans h')⟩
instance : Sem (α × α') (β × β') := ⟨fun ω a b => den ω a.1 b.1 ∧ den ω a.2 b.2, fun h g => ⟨Sem.mono h g.1, Sem.mono h g.2⟩⟩
instance : Sem (List α) (List β) := ⟨fun ω => List.Forall₂ (den ω), fun h g => g.imp fun _ _ => Sem.mono h⟩
instance : Sem (Array α) (Array β) := ⟨fun ω a b => den ω a.toList b.toList, Sem.mono⟩
instance : Sem (Option α) (Option β) := ⟨fun ω => Option.Rel (den ω), fun h g => by cases g <;> constructor; exact Sem.mono h ‹_›⟩
instance {κ} [BEq κ] [Hashable κ] : Sem (Std.HashMap κ α) (κ → Option β) := ⟨fun ω a b => ∀ k, den ω a[k]? (b k), fun h g k => Sem.mono h (g k)⟩
end
/-- Types whose values mean just themselves. -/
class Same (α : Type) [Sem α α] : Prop where
  iff : ∀ {ω} {a b : α}, den ω a b ↔ a = b
instance {α} [Plain α] : Same α := ⟨Iff.rfl⟩
section
variable {α β : Type} [Sem α α] [Sem β β] [Same α] [Same β]
instance : Same (α → β) := ⟨fun {ω f g} => ⟨fun h => funext fun a => Same.iff.1 (h ω le_rfl a a (Same.iff.2 rfl)),
  fun e _ _ _ _ h => Same.iff.2 (congr e (Same.iff.1 h))⟩⟩
instance : Same (α × β) := ⟨(and_congr Same.iff Same.iff).trans Prod.ext_iff.symm⟩
instance : Same (List α) := ⟨fun {ω a b} => by
  rw [← List.forall₂_eq_eq_eq]; exact ⟨.imp fun _ _ => Same.iff.1, .imp fun _ _ => Same.iff.2⟩⟩
instance : Same (Array α) := ⟨(Same.iff (α := List α)).trans Array.toList_inj⟩
instance : Same (Option α) := ⟨fun {ω a b} => ⟨fun h => by cases h; exacts [congrArg _ (Same.iff.1 ‹_›), rfl],
  by rintro rfl; cases a; exacts [.none, .some (Same.iff.2 rfl)]⟩⟩
end
instance : Sem Ix Unit := ⟨fun _ _ _ => True, fun _ => id⟩
def World.degree (ω : World) : Factor → ℕ
  | (.leaf i, _) => ω.grade i - 1 | (.power i, e :: _) => (ω.grade i - 1) * e.most | _ => 0
/-- Over the prime, or in the binary field. -/
def World.Within (ω : World) (binary : Bool) (n : ℕ) (t : KL.Term) : Prop := if binary then
  ∀ f ∈ t.fs, (∀ i ∈ f.1.ids, ¬Masks i) ∧ ∀ i ∈ f.1.ids ++ f.1.names.map (·.2), ω.Has n (i / 8)
  else (∀ f ∈ t.fs, ∀ i ∈ f.1.ids, ω.Reads n i) ∧ (t.fs.map ω.degree).sum ≤ n - 1
theorem World.degree_later {ω ω' : World} {f : Factor} {n} (le : ω ≤ ω') (h : ∀ i ∈ f.1.ids, ω.Reads n i) : ω'.degree f = ω.degree f := by
  unfold degree; split <;> first | rfl | rw [(h _ (.head _)).later le]
theorem World.Within.mono {ω ω' : World} {b n n' t} (h : ω.Within b n t) (le : ω ≤ ω') (g : n ≤ n' := by rfl) : ω'.Within b n' t := by
  cases b
  · exact ⟨fun f a i c => (h.1 f a i c).mono le g, by
      rw [List.map_congr_left fun f a => degree_later le (h.1 f a)]; exact h.2.trans (by omega)⟩
  · exact fun f a => (h f a).imp_right fun u i c => (u i c).mono le g
def Graded (binary : Bool) (ω : World) (a : Ex) (n : ℕ) : Prop := n < top → ∀ j, ∀ t ∈ (a j).1, ω.Within binary n t
theorem Graded.mono {b ω ω' a n n'} (h : Graded b ω a n) (le : ω ≤ ω') (g : n ≤ n' := by rfl) : Graded b ω' a n' :=
  fun u j t m => (h (g.trans_lt u) j t m).mono le g
instance : Sem Ex ℕ := ⟨Graded false, fun le h => h.mono le⟩
instance : Sem ExE ℕ := ⟨Graded true, fun le h => h.mono le⟩
abbrev Values := List Unit → ℕ
structure ArrV where (shape : List ℕ) (entry : Values)
instance : CoeFun ArrV fun _ => Values := ⟨ArrV.entry⟩
def ArrV.grade (a : ArrV) : ℕ := a (a.shape.map fun _ => ())
instance : Sem Arr ArrV := ⟨fun ω a b => a.shape = b.shape ∧ den ω a.entry b.entry, fun h g => ⟨g.1, Sem.mono h g.2⟩⟩
structure LeafV where (shape : List ℕ) (grade : ℕ)
instance : Sem Leaf LeafV := ⟨fun ω a b => a.shape = b.shape ∧ (b.grade < top → ω.Has b.grade a.id), fun h g => ⟨g.1, (g.2 · |>.mono h)⟩⟩
instance : Sem LeafE ℕ := ⟨fun ω a n => ¬Masks a.id ∧ (n < top → ω.Has n (a.id / 8)), fun h g => ⟨g.1, (g.2 · |>.mono h)⟩⟩
instance : Sem CoinE ℕ := ⟨fun ω a n => n < top → ω.Has n (a.name.2 / 8), fun h g => (g · |>.mono h)⟩
structure WordV where (n rows : ℕ)
instance : Sem Codeword WordV := ⟨fun _ a b => a.n = b.n ∧ a.rows = b.rows, fun _ => id⟩
abbrev CoinV := ℕ
instance : Sem Coin CoinV := ⟨fun _ a n => a.size = n, fun _ => id⟩
instance : Sem Cover ℕ := ⟨fun ω a n => n < top → ∀ o z, a.record = .answers o z → ω.Has n z, fun h g u o z e => (g u o z e).mono h⟩
structure SecretV where (key : ℕ) (shape : List ℕ) (entry : Values → Values) (stop : ℕ)
instance : Sem Secret SecretV := ⟨fun ω a b => a.key = b.key ∧ a.shape = b.shape ∧ den ω a.entry b.entry ∧ a.stop = b.stop,
  fun h g => ⟨g.1, g.2.1, Sem.mono h g.2.2.1, g.2.2.2⟩⟩
abbrev TagV := Tag
instance : Plain Tag := {}
instance : Plain Picked := {}
instance : Plain CopyRows := {}

/-- What control reads of the transcript, and the grades of the running claim. -/
structure State where
  choices : Assoc String (List (List ℕ))
  (count runs known : ℕ := 0) (unread sharedLine : Option ℕ := none) (opened handed : Bool := false)
  (terms : Assoc (ℕ × ℕ) ℕ := {}) (reached : Assoc ℕ ℕ := {})
abbrev V := EStateM Unit State
def V.fail {β} : V β := throw ()
def World.Fits (ω : World) : Step → Prop
  | .define id _ body => ω.old id ∧ ∀ t ∈ body, ω.Within false (ω.grade id) t
  | .ghost id g => ω.Has 1 id ∧ ∀ i ∈ g.ids, ω.Has (ω.grade id) i
  | .send id _ | .query id .. => 2 ^ 25 ≤ id ∧ id < 2 ^ 34
  | _ => True
def rests (steps : List Step) (i : ℕ) : Prop := i ∈ (dependent steps {(wordsNumber, 1)}).2
structure Means (ω : World) (s : Transcript) (e : State) : Prop where
  parameters : s.toParameters = Setting.parameters
  plain : s.late = none ∧ s.advice = false ∧ s.modulus = none ∧ s.classed
  same : s.choices = e.choices ∧ s.count = e.count ∧ s.runs = e.runs ∧ s.unread = e.unread ∧ s.sharedLine = e.sharedLine ∧ s.opened = e.opened ∧
    s.reached = e.reached
  size : ω.size ≤ s.names.size
  known : ∀ a ∈ s.known, den ω a e.known
  terms : List.Forall₂ (fun p q => p.1 = q.1 ∧ ∀ w ∈ p.2, ∀ ω', ω ≤ ω' → ∀ x, den ω' x (fun _ => 0) → den ω' (w x) q.2) s.terms.toList e.terms.toList
  steps : ∀ x ∈ s.steps, ω.Fits x
  /-- Grades from 2 on come from the words, in order. -/
  tight : (∀ i, 2 ≤ ω.grade i → ¬Masks i → rests s.steps.toList i) ∧ ∀ pre id vs body post, s.steps.toList = pre ++ .define id vs body :: post →
    ∀ i ∈ ids body, 2 ≤ ω.grade i → rests pre i
  defined : ∀ k (vs : List Var) (ts : List KL.Term) id, s.defined[(k, vs, ts)]? = some id → ∀ ω', ω ≤ ω' → ∀ n, (∀ t ∈ ts, ω'.Within (k != 0) n t) → ω'.Has n id
  data : ∀ q ∈ s.data, 2 ^ 44 ≤ q.1 ∧ q.1 % 16 = 8
  read : (∀ c ∈ s.checks, ∀ i ∈ ids c.terms, ω.Reads 1 i) ∧ (∀ q ∈ s.fed, ω.Has 1 q.2.1.id) ∧ (∀ q ∈ s.covers, ∀ o z, q.2 = .answers o z → ω.Has 1 z) ∧
    (∀ t ∈ s.tosses, ∀ q ∈ t.made, ω.Has 1 q.1) ∧ ∀ v ∈ s.record.vouched, ∀ x ∈ v.read.flatten, ω.Has 0 x.id
  inputs : (e.handed → s.delegated.isSome) ∧ ∀ q ∈ s.delegated, 2 ^ 25 ≤ q.2.inputs[0]! ∧ q.2.inputs[0]! < 2 ^ 34
/-- The tests that read definitions. -/
def tests : List String := ["the degree in the words", "words are read", "a bare message rests on secrets"]
/-- No test begins so. -/
def Apart (p : String) : Prop := ∀ t ∈ tests, ¬p.toList <+: t.toList
instance (p) : Decidable (Apart p) := inferInstanceAs (Decidable (∀ t ∈ tests, _))
omit [Setting] in
theorem Apart.append {p} (h : Apart p) (q) : Apart (p ++ q) := fun t m u => h t m ((String.toList_append ▸ List.prefix_append ..).trans u)
omit [Setting] in
theorem Apart.other {p} (h : Apart p) : p ∉ tests := fun m => h p m List.prefix_rfl

variable {β : Type}
/-- A monad of the text and its twin. -/
class MonadSem (m : Type → Type) (m' : outParam (Type → Type)) [Monad m] [outParam (Monad m')] where
  sem (α β) [Sem α β] : Sem (m α) (m' β)
  pure {α β} [Sem α β] {ω a b} : den ω a b → (sem α β).den ω (pure a) (pure b)
  bind {α β α' β'} [Sem α β] [Sem α' β'] {ω x y f g} : (sem α β).den ω x y →
    (∀ ω', ω ≤ ω' → ∀ a b, den ω' a b → (sem α' β').den ω' (f a) (g b)) → (sem α' β').den ω (x >>= f) (y >>= g)
instance (priority := low) {m m' α} [Monad m] [Monad m'] [MonadSem m m'] [Sem α β] : Sem (m α) (m' β) := MonadSem.sem α β
/-- If the gauge runs, the text runs within its grades, or stops at another test. -/
def Acts {α} [Sem α β] (ω : World) (m : P α) (v : V β) : Prop := ∀ ω', ω ≤ ω' → ∀ s e b e', Means ω' s e → v e = .ok b e' →
  match m s with | .ok a s' => ∃ ω'', ω' ≤ ω'' ∧ den ω'' a b ∧ Means ω'' s' e' | .error why _ => why ∉ tests
instance : MonadSem P V where
  sem _ _ := ⟨Acts, fun h g _ h' => g _ (h.trans h')⟩
  pure h ω' le s e b e' means run := by cases run; exact ⟨_, le_rfl, Sem.mono le h, means⟩
  bind {_ _ _ _ _ _ _ x y f g} h k ω' le s e b e' means run := by
    simp only [bind, EStateM.bind] at run ⊢
    split at run; swap; · cases run
    have := h _ le _ _ _ _ means ‹_›
    cases u : x s <;> rw [u] at this; swap; · exact this
    obtain ⟨ω₂, l, d, m⟩ := this; have := k _ (le.trans l) _ _ d _ le_rfl _ _ _ _ m run
    dsimp only; split <;> rename_i v <;> rw [v] at this; exacts [this.imp fun _ => .imp_left l.trans, this]
theorem den_unasked {ω : World} (t : Bool) {why} (h : why ∉ tests) : den ω (require t why) (pure () : V Unit) := fun ω _ _ _ _ _ m u => by
  cases u; cases t; exacts [h, ⟨ω, le_rfl, rfl, m⟩]
def State.gain (e : State) (k : ℕ) : State := { e with known := max e.known k }
/-- Steps that only write: a run of the gauge from any state serves. -/
def Writes {α} [Sem α β] (ω : World) (m : W α) (v : V β) : Prop := ∀ ω', ω ≤ ω' → ∀ s e, Means ω' s e → ∀ z b z', v z = .ok b z' →
  ∃ ω'' k, ω' ≤ ω'' ∧ den ω'' (m s.toWritten).1 b ∧ z' = z.gain k ∧ Means ω'' { s with toWritten := (m s.toWritten).2 } (e.gain k)
theorem Writes.acts {α} [Sem α β] {ω} {m : W α} {v} (h : Writes ω m v) : Acts ω (monadLift m) v :=
  fun _ le _ _ _ _ means run => let ⟨ω, _, l, d, e, m⟩ := h _ le _ _ means _ _ _ run; ⟨ω, l, d, e ▸ m⟩
/-- It neither reads nor changes the state. -/
def Still (v : V β) : Prop := ∀ z b z', v z = .ok b z' → z' = z ∧ ∀ e, v e = .ok b e
theorem Acts.writes {α} [Sem α β] {ω} {m : W α} {v} (still : Still v) (h : Acts ω (monadLift m) v) : Writes ω m v := fun _ le _ e means _ _ _ run =>
  let ⟨ω, l, d, m⟩ := h _ le _ _ _ _ means ((still _ _ _ run).2 e); ⟨ω, 0, l, d, by simp [State.gain, (still _ _ _ run).1], by simpa [State.gain] using m⟩
instance : MonadSem W V where
  sem _ _ := ⟨Writes, fun h g _ h' => g _ (h.trans h')⟩
  pure h := Acts.writes (fun _ _ _ u => by cases u; exact ⟨rfl, fun _ => rfl⟩) (MonadSem.pure (m := P) h)
  bind {_ _ _ _ _ _ _ x y f g} h k ω' le s e means z b z' run := by
    simp only [bind, EStateM.bind] at run
    split at run; swap; · cases run
    obtain ⟨_, i, l, d, rfl, m⟩ := h _ le _ _ means _ _ _ ‹_›
    obtain ⟨_, j, l', d', rfl, m'⟩ := k _ (le.trans l) _ _ d _ le_rfl _ _ m _ _ _ run
    exact ⟨_, max i j, l.trans l', d', by simp [State.gain], by simpa [State.gain] using! m'⟩
instance {m m' σ σ'} [Monad m] [Monad m'] [MonadSem m m'] [Sem σ σ'] : MonadSem (StateT σ m) (StateT σ' m') where
  sem α β := inferInstanceAs (Sem (σ → m (α × σ)) (σ' → m' (β × σ')))
  pure h _ le _ _ d := MonadSem.pure ⟨Sem.mono le h, d⟩
  bind h g _ le _ _ d := MonadSem.bind (h _ le _ _ d) fun _ le' _ _ e => g _ (le.trans le') _ _ e.1 _ le_rfl _ _ e.2
instance : MonadSem Id Id := ⟨fun _ _ h => h, id, fun h g => g _ le_rfl _ _ h⟩
end Readable.Gauge
