-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The gauge of advice: a copy of the text that keeps a grade of each array, a set of bits. Bit 0: nothing is known.
Bit 1: it has a reading, which fields other than the prime's take. Bit r + 2: it is linear in what rests on section r of the advice. -/
import Protocol.BinaryField
import Protocol.Program
import Protocol.Sumcheck
namespace Readable.Advised
open KL
class Setting where parameters : Parameters
def top : ℕ := 1
def Among (a b : ℕ) : Prop := a ||| b = b
namespace Among
variable {a b c : ℕ}
theorem refl : Among a a := Nat.or_self a
theorem trans (h : Among a b) (g : Among b c) : Among a c := by unfold Among at *; rw [← g, ← Nat.or_assoc, h]
theorem left : Among a (a ||| b) := by rw [Among, ← Nat.or_assoc, Nat.or_self]
theorem right : Among b (a ||| b) := Nat.or_comm .. ▸ left
theorem zero : Among 0 a := Nat.zero_or a
theorem or (h : Among a c) (g : Among b c) : Among (a ||| b) c := by unfold Among at *; rw [Nat.or_assoc, g, h]
theorem le (h : Among a b) : a ≤ b := h ▸ Nat.left_le_or
theorem bit (h : Among a b) (u : a.testBit c) : b.testBit c := by rw [← h, Nat.testBit_or, u]; rfl
theorem even (h : Among a b) (u : b % 2 = 0) : a % 2 = 0 := by have := h.bit (c := 0); simp only [Nat.testBit_zero, decide_eq_true_eq] at this; omega
theorem power : Among (2 ^ a) b ↔ b.testBit a := ⟨(·.bit Nat.testBit_two_pow_self), fun h => Nat.eq_of_testBit_eq fun i => by
  rw [Nat.testBit_or, Nat.testBit_two_pow]; obtain rfl | e := eq_or_ne a i <;> simp [*]⟩
end Among
theorem four {n : ℕ} : n % 4 = 0 ↔ n % 2 = 0 ∧ ¬n.testBit 1 := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
/-- Steps over other fields read this number as a held array, or as none. -/
def Viewed (i : ℕ) : Prop := i % 8 ∈ [5, 6] ∨ isHeld (i / 8)
def Plainly (n i : ℕ) : Prop := isHeld i ∨ n.testBit 1 ∧ 2 ^ 40 ≤ i ∧ i % 8 ≠ 0 ∧ Viewed (i - 2 ^ 40)
theorem Plainly.mono {n n' i} (h : Plainly n i) (g : Among n n') : Plainly n' i := h.imp_right (.imp_left g.bit)
def advising (f : Factor) : Bool := f.1.ids.any isAdvised
variable [Setting]
/-- The grades of the first advised arrays, and whether they are sections. -/
structure World [Setting] where (size : ℕ) (grade : ℕ → ℕ × Bool)
instance : Preorder World where
  le a b := a.size ≤ b.size ∧ ∀ k < a.size, b.grade k = a.grade k
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, fun k a => (g.2 k (a.trans_le h.1)).trans (h.2 k a)⟩
def World.Is (ω : World) (i : ℕ) (x : ℕ × Bool) : Prop := ∃ k < ω.size, k < 2 ^ 32 ∧ i = 2 ^ 41 + 8 * k ∧ ω.grade k = x
theorem World.Is.mono {ω ω' : World} {i x} (h : ω.Is i x) (le : ω ≤ ω') : ω'.Is i x :=
  let ⟨k, a, b, c, d⟩ := h; ⟨k, a.trans_le le.1, b, c, (le.2 k a).trans d⟩
def World.Rests (ω : World) (n i : ℕ) : Prop := 4 ≤ n ∧ ∃ x, ω.Is i x ∧ Among x.1 n
theorem World.Rests.mono {ω ω' : World} {n n' i} (h : ω.Rests n i) (le : ω ≤ ω') (g : Among n n') : ω'.Rests n' i :=
  ⟨h.1.trans g.le, h.2.imp fun _ => .imp (·.mono le) (·.trans g)⟩
def World.Fit (ω : World) (n : ℕ) (f : Factor) : Prop := (∀ k ∈ f.1.names, Viewed k.2) ∧
  ∀ i ∈ f.1.ids, Plainly n i ∨ f.1 = .power (2 ^ 40 + 6) ∧ f.2 ≠ [] ∨ f.1 = .leaf i ∧ ω.Rests n i
theorem World.Fit.mono {ω ω' : World} {n n' f} (h : ω.Fit n f) (le : ω ≤ ω') (g : Among n n') : ω'.Fit n' f :=
  h.imp_right fun h i m => (h i m).imp (·.mono g) (.imp_right (.imp_right (·.mono le g)))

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
/-- Over the prime and drawn primes, or in the binary field. -/
def World.Within (ω : World) (binary : Bool) (n : ℕ) (t : KL.Term) : Prop :=
  if binary then ∀ f ∈ t.fs, ∀ i ∈ f.1.ids ++ f.1.names.map (·.2), Viewed i else (∀ f ∈ t.fs, ω.Fit n f) ∧ t.fs.countP advising ≤ 1
theorem World.Within.mono {ω ω' : World} {b n n' t} (h : ω.Within b n t) (le : ω ≤ ω') (g : Among n n' := by exact .refl) : ω'.Within b n' t := by
  cases b; exacts [h.imp_left fun h f m => (h f m).mono le g, h]
def Graded (binary : Bool) (ω : World) (a : Ex) (n : ℕ) : Prop := n % 2 = 0 → ∀ j, ∀ t ∈ (a j).1, ω.Within binary n t
theorem Graded.mono {b ω ω' a n n'} (h : Graded b ω a n) (le : ω ≤ ω') (g : Among n n' := by exact .refl) : Graded b ω' a n' :=
  fun u j t m => (h (g.even u) j t m).mono le g
instance : Sem Ex ℕ := ⟨Graded false, fun le h => h.mono le⟩
instance : Sem ExE ℕ := ⟨Graded true, fun le h => h.mono le⟩
abbrev Values := List Unit → ℕ
structure ArrV where (shape : List ℕ) (entry : Values)
instance : CoeFun ArrV fun _ => Values := ⟨ArrV.entry⟩
def ArrV.grade (a : ArrV) : ℕ := a (a.shape.map fun _ => ())
instance : Sem Arr ArrV := ⟨fun ω a b => a.shape = b.shape ∧ den ω a.entry b.entry, fun h g => ⟨g.1, Sem.mono h g.2⟩⟩
structure LeafV where (shape : List ℕ) (grade : ℕ) (root : Bool)
instance : Sem Leaf LeafV := ⟨fun ω a b => a.shape = b.shape ∧ (b.grade % 2 = 0 → Plainly b.grade a.id ∨ ω.Rests b.grade a.id) ∧ (b.root → ω.Is a.id (b.grade, true)),
  fun h g => ⟨g.1, (g.2.1 · |>.imp_right (·.mono h .refl)), (g.2.2 · |>.mono h)⟩⟩
instance : Sem LeafE ℕ := ⟨fun _ a n => n % 2 = 0 → Viewed a.id, fun _ => id⟩
instance : Sem CoinE ℕ := ⟨fun _ a n => n % 2 = 0 → Viewed a.name.2, fun _ => id⟩
structure WordV where (n rows : ℕ)
instance : Sem Codeword WordV := ⟨fun _ a b => a.n = b.n ∧ a.rows = b.rows, fun _ => id⟩
abbrev CoinV := ℕ
instance : Sem Coin CoinV := ⟨fun _ a n => a.size = n ∧ Viewed a.name.2, fun _ => id⟩
def covering : ℕ × Covered → Option ℕ | (_, .answers _ z) | (_, .late z) => some z | _ => none
instance : Sem Cover ℕ := ⟨fun _ a n => n = 0 → ∀ z ∈ covering (0, a.record), isHeld z, fun _ => id⟩
structure SecretV where (key : ℕ) (shape : List ℕ) (entry : Values → Values) (stop : ℕ)
instance : Sem Secret SecretV := ⟨fun ω a b => a.key = b.key ∧ a.shape = b.shape ∧ den ω a.entry b.entry ∧ a.stop = b.stop,
  fun h g => ⟨g.1, g.2.1, Sem.mono h g.2.2.1, g.2.2.2⟩⟩
abbrev TagV := Tag
instance : Plain Tag := {}
instance : Plain Picked := {}
instance : Plain CopyRows := {}

abbrev TermsV := Assoc (ℕ × ℕ) ℕ
/-- What control reads of the transcript; the grades of public terms, of those that read only sections, and of terms on secrets;
the number of sections, and bounds on those of advised and of all arrays. -/
structure State where
  (choices : Assoc String (List (List ℕ))) (work : ℕ)
  (count runs known pushed roots made named : ℕ := 0) (unread sharedLine : Option ℕ := none) (opened : Bool := false)
  (terms : TermsV := {}) (reached : Assoc ℕ ℕ := {}) (late : Option (Bool × List TermsV) := none)
abbrev V := EStateM Unit State
def V.fail {β} : V β := throw ()
def World.Form (ω : World) (n : ℕ) (w : (List Ix → Ex) → Ex) : Prop := ∀ ω', ω ≤ ω' → ∀ x, den ω' x (fun _ => 0) → den ω' (w x) n
def World.Weighs (ω : World) (a : Terms) (b : TermsV) : Prop := List.Forall₂ (fun p q => p.1 = q.1 ∧ ∀ w ∈ p.2, ω.Form q.2 w) a.toList b.toList
theorem World.Weighs.mono {ω ω' : World} {a b} (h : ω.Weighs a b) (le : ω ≤ ω') : ω'.Weighs a b := h.imp fun _ _ => .imp_right fun h w c _ l => h w c _ (le.trans l)
def World.Claims (ω : World) (k p : ℕ) (t : KL.Term) : Prop :=
  ω.Within false k t ∨ ω.Within false p t ∧ ∀ f ∈ t.fs, ∀ i ∈ f.1.ids, isAdvised i → ∃ n, ω.Is i (n, true)
def World.Claimed (ω : World) (k p : ℕ) (l : Array Ex) : Prop :=
  p % 4 = 0 ∧ den ω (total l.toList) (k ||| p) ∧ (k % 2 = 0 → ∀ t ∈ (total l.toList 0).1, ω.Claims k p t)
theorem World.Claimed.mono {ω ω' : World} {k k' p l} (h : ω.Claimed k p l) (le : ω ≤ ω') (g : Among k k' := by exact .refl) : ω'.Claimed k' p l :=
  h.imp_right <| .imp (Graded.mono · le ((g.trans .left).or .right)) fun h u t c => (h (g.even u) t c).imp (·.mono le g) (.imp (·.mono le) fun h f a i b c => (h f a i b c).imp fun _ => (·.mono le))
def World.Lags (ω : World) (x : Late) (y : Bool × List TermsV) : Prop :=
  x.third = y.1 ∧ isHeld x.q.id ∧ List.Forall₂ (fun p q => den ω p.1 ⟨[], 0, false⟩ ∧ ω.Weighs p.2 q) x.older y.2
/-- What was written reads held arrays only. -/
structure Clean (s : Written) : Prop where
  (steps : ∀ x ∈ s.steps, ∀ i ∈ x.reads, isHeld i) (index : ∀ x ∈ s.indexSteps, ∀ i ∈ x.reads, isHeld i) (checks : ∀ c ∈ s.checks, ∀ i ∈ ids c.terms, isHeld i)
  (fed : ∀ q ∈ s.fed, isHeld q.2.1.id) (covers : ∀ q ∈ s.covers, ∀ z ∈ covering q, isHeld z) (delegated : ∀ q ∈ s.delegated, ∀ i ∈ q.2.outputs :: q.2.inputs, isHeld i)
  (defined : ∀ (k : ℕ × List Var × List KL.Term) id, s.defined[k]? = some id → isHeld id) (data : ∀ q ∈ s.data, isHeld q.1)
/-- A section has a bit of its own, and a definition reads earlier arrays. -/
def World.Advises (ω : World) (roots k : ℕ) : Option Arr → Prop
  | none => ∃ r < roots, ω.grade k = (2 ^ (r + 2), true) ∧ ∀ j < k, ω.grade j ≠ ω.grade k
  | some a => (ω.grade k).2 = false ∧ (ω.grade k).1 % 4 = 0 ∧ ∀ is : List Ix, is.length = a.shape.length → Graded false ⟨k, ω.grade⟩ (a is) (ω.grade k).1
structure Means (ω : World) (s : Transcript) (e : State) : Prop where
  parameters : s.toParameters = { Setting.parameters with work := e.work }
  plain : s.advice = true ∧ s.direct = false ∧ s.share = 0 ∧ s.classed = false
  same : s.choices = e.choices ∧ s.count = e.count ∧ s.runs = e.runs ∧ s.unread = e.unread ∧ s.sharedLine = e.sharedLine ∧ s.opened = e.opened ∧
    s.reached = e.reached
  sizes : ω.size = s.advised.size ∧ s.advised.size ≤ e.made ∧ s.advised.size ≤ e.named ∧ s.names.size ≤ e.named ∧ s.data.size ≤ e.named
  runs : ∀ t ∈ s.tosses, t.runs.size ≤ e.named
  known : ω.Claimed e.known e.pushed s.known
  terms : ω.Weighs s.terms e.terms
  late : Option.Rel ω.Lags s.late e.late
  modulus : s.modulus.isSome = e.late.isSome ∧ ∀ q ∈ s.modulus, isHeld q.id ∧ q.id ≠ 0
  clean : Clean s.toWritten
  advised : ∀ k x, s.advised[k]? = some x → ω.Advises e.roots k x

variable {β : Type}
/-- A monad of the text and its twin. -/
class MonadSem (m : Type → Type) (m' : outParam (Type → Type)) [Monad m] [outParam (Monad m')] where
  sem (α β) [Sem α β] : Sem (m α) (m' β)
  pure {α β} [Sem α β] {ω a b} : den ω a b → (sem α β).den ω (pure a) (pure b)
  bind {α β α' β'} [Sem α β] [Sem α' β'] {ω x y f g} : (sem α β).den ω x y →
    (∀ ω', ω ≤ ω' → ∀ a b, den ω' a b → (sem α' β').den ω' (f a) (g b)) → (sem α' β').den ω (x >>= f) (y >>= g)
instance (priority := low) {m m' α} [Monad m] [Monad m'] [MonadSem m m'] [Sem α β] : Sem (m α) (m' β) := MonadSem.sem α β
/-- If gauge and text run, the text keeps within its grades. -/
def Acts {α} [Sem α β] (ω : World) (m : P α) (v : V β) : Prop := ∀ ω', ω ≤ ω' → ∀ s e b e', Means ω' s e → v e = .ok b e' →
  ∀ a s', m s = .ok a s' → ∃ ω'', ω' ≤ ω'' ∧ den ω'' a b ∧ Means ω'' s' e'
instance : MonadSem P V where
  sem _ _ := ⟨Acts, fun h g _ h' => g _ (h.trans h')⟩
  pure h ω' le s e b e' means run _ _ u := by cases run; cases u; exact ⟨_, le_rfl, Sem.mono le h, means⟩
  bind {_ _ _ _ _ _ _ x y f g} h k ω' le s e b e' means run _ _ u := by
    simp only [bind, EStateM.bind] at run u
    split at run; swap; · cases run
    split at u; swap; · cases u
    obtain ⟨ω₂, l, d, m⟩ := h _ le _ _ _ _ means ‹_› _ _ ‹_›
    exact (k _ (le.trans l) _ _ d _ le_rfl _ _ _ _ m run _ _ u).imp fun _ => .imp_left l.trans
theorem den_unasked {ω : World} (t : Bool) {why} : den ω (require t why) (pure () : V Unit) := fun ω _ _ _ _ _ m u _ _ v => by
  cases u; cases t <;> cases v; exact ⟨ω, le_rfl, rfl, m⟩
def State.gain (e : State) (k n : ℕ) : State := { e with known := e.known ||| k, made := e.made + n, named := e.named + n }
/-- Steps that only write: a run of the gauge serves from any state in a like field with more arrays. -/
def Writes {α} [Sem α β] (ω : World) (m : W α) (v : V β) : Prop := ∀ ω', ω ≤ ω' → ∀ s e, Means ω' s e → ∀ z b z', v z = .ok b z' →
  e.late.isSome = z.late.isSome ∧ e.named ≤ z.named →
  ∃ ω'' k n, ω' ≤ ω'' ∧ den ω'' (m s.toWritten).1 b ∧ z' = z.gain k n ∧ Means ω'' { s with toWritten := (m s.toWritten).2 } (e.gain k n)
theorem Writes.acts {α} [Sem α β] {ω} {m : W α} {v} (h : Writes ω m v) : Acts ω (monadLift m) v := fun _ le _ _ _ _ means run _ _ u => by
  cases u; obtain ⟨ω, _, _, l, d, e, m⟩ := h _ le _ _ means _ _ _ run ⟨rfl, le_rfl⟩; exact ⟨ω, l, d, e ▸ m⟩
omit [Setting] in
theorem State.gain_zero (e : State) : e.gain 0 0 = e := by simp [gain]
instance : MonadSem W V where
  sem _ _ := ⟨Writes, fun h g _ h' => g _ (h.trans h')⟩
  pure h ω' le s e m z _ _ u _ := by cases u; exact ⟨ω', 0, 0, le_rfl, Sem.mono le h, z.gain_zero.symm, e.gain_zero.symm ▸ m⟩
  bind {_ _ _ _ _ _ _ x y f g} h k ω' le s e means z b z' run c := by
    simp only [bind, EStateM.bind] at run
    split at run; swap; · cases run
    obtain ⟨_, i, n, l, d, rfl, m⟩ := h _ le _ _ means _ _ _ ‹_› c
    obtain ⟨_, j, o, l', d', rfl, m'⟩ := k _ (le.trans l) _ _ d _ le_rfl _ _ m _ _ _ run ⟨c.1, Nat.add_le_add_right c.2 n⟩
    exact ⟨_, i ||| j, n + o, l.trans l', d', by simp [State.gain, Nat.or_assoc, add_assoc], by simpa [State.gain, Nat.or_assoc, add_assoc] using! m'⟩
instance {m m' σ σ'} [Monad m] [Monad m'] [MonadSem m m'] [Sem σ σ'] : MonadSem (StateT σ m) (StateT σ' m') where
  sem α β := inferInstanceAs (Sem (σ → m (α × σ)) (σ' → m' (β × σ')))
  pure h _ le _ _ d := MonadSem.pure ⟨Sem.mono le h, d⟩
  bind h g _ le _ _ d := MonadSem.bind (h _ le _ _ d) fun _ le' _ _ e => g _ (le.trans le') _ _ e.1 _ le_rfl _ _ e.2
instance : MonadSem Id Id := ⟨fun _ _ h => h, id, fun h g => g _ le_rfl _ _ h⟩
end Readable.Advised
