-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the values of the text mean: a relation to plain values, which holds on in all later worlds. -/
import Direct.Hidden
import KL.Enforce
import KL.GhostRun
import Dyadic.Ring
noncomputable section
namespace Readable.Direct
open KL Function FlashProve FlashProve.Compiler

abbrev F := ZMod prime
abbrev Values := List ℕ → F
/-- What the verifier holds, the strings behind the coins, the values of summation variables, and what it doesn't see (yet). -/
structure Point where
  (τ : Leaves F) (ρ : Coins F) (raw : KL.Name → ℕ → ℕ) (e : Env) (hid : Leaves F)
class Setting where
  ground : Ground prime
  parameters : Parameters
  /-- The arrays at the start; those that are shown, and the oracles with their sizes. -/
  (start : Leaves F) (shown : Set ℕ) (words : Set (ℕ × ℕ × ℕ))
  plain : ∀ i ∈ shown, ¬isAdvised i
  /-- Proofs treat a class's words as shown, and hold for all their values. -/
  worded : parameters.share ≠ 0 → wordsNumber ∈ shown
  dom : 0 ∈ shown ∧ start 0 = domLeaf ground
  /-- The fixed random string by run, the circuits' files, the batch's layout, what will be noted, and the index's rows. -/
  (string : ℕ → ℕ → ℕ) (files : ℕ → ByteArray) (layout : Bool → Array ℕ) (future : List ℕ → List ℕ) (rows : ℕ)
/-- What steps may read. -/
inductive Seen
  | leaf (id : ℕ) | coin (k : KL.Name) (n : ℕ) | var (v : Var) | word (id n rows : ℕ) | made (id : ℕ) (how : Made) | sealed (id : ℕ) | picked (id : ℕ) | tied (id : ℕ)
variable [Setting]
def classed : Bool := Setting.parameters.share != 0
/-- No class. -/
class Unclassed : Prop where out : classed = false
def Seen.first : Seen → Prop
  | .leaf i => i ∈ Setting.shown | .word i n rows => (i, n, rows) ∈ Setting.words | _ => False
def Point.Begins (x : Point) : Prop := (∀ i ∈ Setting.shown, x.τ i = Setting.start i) ∧ ∀ q ∈ Setting.words, x.hid q.1 = Setting.start q.1
/-- What a tag stands for, in each ring. -/
structure Note where
  (p : Values → Values) (exact : (List ℕ → Dya) → List ℕ → Dya := 0) (mod : ∀ q, (List ℕ → ZMod q) → List ℕ → ZMod q := 0)
/-- What is known of a run so far. Variables from level on are unused. -/
structure World where
  level : ℕ
  has : Point → Prop
  free : ∀ x v i, level ≤ v.name → has x → has { x with e := update x.e v i }
  base : ∀ x, has x → x.Begins
  seen : Seen → Prop
  first : ∀ a, a.first → seen a
  tags : ℕ → Option Note
  /-- So many arrays are advised. Points have their values, though the verifier hasn't. -/
  advised : ℕ
instance : Preorder World where
  le a b := a.level ≤ b.level ∧ (∀ x, b.has x → a.has x) ∧ (∀ x, a.seen x → b.seen x) ∧ ∀ n, ∀ x ∈ a.tags n, x ∈ b.tags n
  le_refl _ := ⟨le_rfl, fun _ => id, fun _ => id, fun _ _ => id⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, fun x a => h.2.1 x (g.2.1 x a), fun x a => g.2.2.1 x (h.2.2.1 x a), fun n x a => g.2.2.2 n x (h.2.2.2 n x a)⟩
def World.bare : World := ⟨0, Point.Begins, fun _ _ _ _ => id, fun _ => id, Seen.first, fun _ => id, fun _ => none, 0⟩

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
variable {α β α' β' : Type} [Sem α β] [Sem α' β']
instance : Sem (α → α') (β → β') :=
  ⟨fun ω f g => ∀ ω', ω ≤ ω' → ∀ a b, den ω' a b → den ω' (f a) (g b), fun h g _ h' => g _ (h.trans h')⟩
instance : Sem (α × α') (β × β') := ⟨fun ω a b => den ω a.1 b.1 ∧ den ω a.2 b.2, fun h g => ⟨Sem.mono h g.1, Sem.mono h g.2⟩⟩
instance : Sem (List α) (List β) := ⟨fun ω => List.Forall₂ (den ω), fun h g => g.imp fun _ _ => Sem.mono h⟩
instance : Sem (Array α) (Array β) := ⟨fun ω a b => den ω a.toList b.toList, Sem.mono⟩
instance : Sem (Option α) (Option β) := ⟨fun ω => Option.Rel (den ω), fun h g => by cases g <;> constructor; exact Sem.mono h ‹_›⟩
instance {κ} [BEq κ] [Hashable κ] : Sem (Std.HashMap κ α) (κ → Option β) := ⟨fun ω a b => ∀ k, den ω a[k]? (b k), fun h g k => Sem.mono h (g k)⟩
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
instance : Sem Ix ℕ := ⟨fun ω a n => (∀ v ∈ a.vars, v.name < ω.level ∧ ω.seen (.var v)) ∧ ∀ x, ω.has x → a.val x.e = n,
  fun h g => ⟨fun v m => ⟨(g.1 v m).1.trans_le h.1, h.2.2.1 _ (g.1 v m).2⟩, fun x m => g.2 x (h.2.1 x m)⟩⟩
/-- The number of an array itself. -/
def Real (i : ℕ) : Prop := i < 2 ^ 34 ∨ 2 ^ 44 ≤ i ∧ i % 8 = 0
def Advised (i : ℕ) : Prop := Setting.parameters.lazy ∧ isAdvised i
instance (i) : Decidable (Advised i) := inferInstanceAs (Decidable (_ ∧ _))
def Seen.advised : Seen → Prop | .leaf i => Advised i | _ => False
/-- Perhaps an advised one. -/
def Itself (i : ℕ) : Prop := i < 2 ^ 34 ∨ 2 ^ 44 ≤ i ∧ i % 8 = 0 ∨ Advised i
theorem Real.itself {i} (h : Real i) : Itself i := h.imp_right .inl
theorem Real.not {i} (h : Real i) : ¬Advised i := fun g => by have := of_decide_eq_true g.2; unfold Real at h; omega
theorem Itself.range {i} (h : Itself i) : i < 2 ^ 34 ∨ 2 ^ 41 ≤ i ∧ i % 8 = 0 := h.imp_right (·.elim (by omega) fun g => by have := of_decide_eq_true g.2; omega)
instance (i) : Decidable (Itself i) := inferInstanceAs (Decidable (_ ∨ _))
/-- How terms are read in a ring: arrays, coins, and the factors that may occur. -/
structure Reading (R : Type) where
  (T : Leaves F → Leaves R) (C : Leaves F → Coins F → Coins R)
  H : (Seen → Prop) → Factor → Prop
  mono : ∀ {a b f}, (∀ x, (∀ v, x ≠ .var v) → a x → b x) → H a f → H b f
  tie : ∀ {a b is}, H a (.tie b, is)
/-- Terms that were made between the levels j and k. -/
def Tidy (H : Factor → Prop) (seen : Seen → Prop) (j k : ℕ) (ts : List KL.Term) : Prop :=
  j ≤ k ∧ ∀ t ∈ ts, (∀ f ∈ t.fs, H f) ∧ (∀ v ∈ t.bound, j ≤ v.name) ∧ ∀ v ∈ t.vars, v.name < k ∧ (v ∈ t.bound ∨ seen (.var v))
def Reads {R} [CommRing R] (I : Reading R) (ω : World) (a : Ex) (c : R) : Prop := ∀ j, ω.level ≤ j →
  Tidy (I.H ω.seen) ω.seen j (a j).2 (a j).1 ∧ ∀ x, ω.has x → sumT (I.T x.τ) x.e (a j).1 (I.C x.τ x.ρ) = c
theorem Reads.mono {R} [CommRing R] {I : Reading R} {ω ω' a x} (h : ω ≤ ω') (g : Reads I ω a x) : Reads I ω' a x := fun j m =>
  (g j (h.1.trans m)).imp (.imp_right fun u t c => ⟨fun f d => I.mono (fun _ _ => h.2.2.1 _) ((u t c).1 f d), (u t c).2.1,
    fun v d => ((u t c).2.2 v d).imp_right (.imp_right (h.2.2.1 _))⟩) fun u x m => u x (h.2.1 x m)
/-- Readings of late claims. No definition over the prime has them, if a run ends well. -/
def Reread (seen : Seen → Prop) (i : ℕ) : Prop := Setting.parameters.lazy ∧ 2 ^ 40 ≤ i ∧ (i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 5) ∧ seen (.leaf ((i - 2 ^ 40) / 8))
/-- Over the prime. Masks are words or 0, and the missing coin is a half; definitions and checks don't keep these factors (settled). -/
def overP : Reading F where
  T τ i := if Itself i then τ i else if i % 8 = 7 then if classed then τ wordsNumber else 0 else ints τ 2⁻¹ (i - 2 ^ 40)
  C _ ρ k := if k = noCoin then fun _ => 2⁻¹ else ρ k
  H seen f := (∃ c, f = (.power (2 ^ 40 + 6), [num c])) ∨ (∃ i, 2 ^ 40 ≤ i ∧ i % 8 = 7 ∧ f.1 = .leaf i) ∨
    (∀ i ∈ f.1.ids, Itself i ∧ seen (.leaf i) ∨ Reread seen i) ∧ ∀ k ∈ f.1.names, k = noCoin ∨ ∃ n, seen (.coin k n)
  mono h := .imp_right (.imp_right (.imp (fun g i m => (g i m).imp (.imp_right (h _ nofun)) (.imp_right (.imp_right (.imp_right (h _ nofun))))) fun g k m => (g k m).imp_right (.imp fun _ => h _ nofun)))
  tie := .inr (.inr ⟨nofun, nofun⟩)
instance : Sem Ex F := ⟨Reads overP, Reads.mono⟩

structure ArrV where
  shape : List ℕ
  entry : List ℕ → F
instance : CoeFun ArrV fun _ => List ℕ → F := ⟨ArrV.entry⟩
instance : Sem Arr ArrV := ⟨fun ω a b => a.shape = b.shape ∧ den ω a.entry b.entry, fun h g => ⟨g.1, Sem.mono h g.2⟩⟩
/-- how says how it is made of random strings, if it is. -/
structure LeafV extends ArrV where
  how : Option Made := none
instance : CoeFun LeafV fun _ => List ℕ → F := ⟨(·.entry)⟩
instance : Sem Leaf LeafV := ⟨fun ω a b => a.shape = b.shape ∧ (Itself a.id ∧ ω.seen (.leaf a.id) ∧ ∀ m ∈ b.how, ω.seen (.made a.id m)) ∧
    ∀ x, ω.has x → x.τ a.id = b.entry,
  fun h g => ⟨g.1, ⟨g.2.1.1, h.2.2.1 _ g.2.1.2.1, fun m a => h.2.2.1 _ (g.2.1.2.2 m a)⟩, fun x m => g.2.2 x (h.2.1 x m)⟩⟩
instance : Sem Positions LeafV := ⟨fun ω a b => den ω a.toLeaf b ∧ b.how = placing a.among.1 a.among.2 a.cell, fun h g => ⟨Sem.mono h g.1, g.2⟩⟩
instance : Sem TiedLeaf LeafV := ⟨fun ω a b => den ω a.toLeaf b ∧ ω.seen (.tied a.id), fun h g => ⟨Sem.mono h g.1, h.2.2.1 _ g.2⟩⟩
/-- An oracle, with its word on (position, row). -/
structure WordV extends Codeword where
  word : Values
instance : Sem Codeword WordV := ⟨fun ω a b => (a = b.toCodeword ∧ (a.id = indexWord → a.index)) ∧ (0 < a.n → ω.seen (.word a.id a.n a.rows) ∧ ∀ x, ω.has x → x.hid a.id = b.word),
  fun h g => ⟨g.1, fun m => ⟨h.2.2.1 _ (g.2 m).1, fun x a => (g.2 m).2 x (h.2.1 x a)⟩⟩⟩
structure SealedV extends ArrV where id : ℕ
instance : Sem Sealed SealedV := ⟨fun ω a b => a.leaf.shape = b.shape ∧ (a.leaf.id < 2 ^ 34 ∧ b.id = a.leaf.id) ∧
    (b.shape ≠ [] → ω.seen (.sealed b.id) ∧ ∀ x, ω.has x → x.hid b.id = b.entry),
  fun h g => ⟨g.1, g.2.1, fun m => ⟨h.2.2.1 _ (g.2.2 m).1, fun x a => (g.2.2 m).2 x (h.2.1 x a)⟩⟩⟩
instance : Sem Picked (Option Values) := ⟨fun ω a b => ∀ v ∈ b, ω.seen (.picked a.id) ∧ ∀ x, ω.has x → x.hid a.id = v,
  fun h g v m => ⟨h.2.2.1 _ (g v m).1, fun x a => (g v m).2 x (h.2.1 x a)⟩⟩
inductive CoverV | masked | bare | solved | answers (oracle : ℕ) (points : List ℕ → F) | late (q : List ℕ → F)
def Records (ω : World) : Covered → CoverV → Prop
  | .masked, .masked | .bare, .bare | .solved, .solved => True
  | .answers o z, .answers o' v => o' = o ∧ ω.seen (.leaf z) ∧ ∀ x, ω.has x → x.τ z = v
  | .late z, .late v => True ∧ ω.seen (.leaf z) ∧ ∀ x, ω.has x → x.τ z = v
  | _, _ => False
instance : Sem Cover CoverV := ⟨fun ω a => Records ω a.record, fun {_ _ a b} h g => by
  generalize a.record = c at *; cases c <;> cases b <;> first | exact g | exact ⟨g.1, h.2.2.1 _ g.2.1, fun x m => g.2.2 x (h.2.1 x m)⟩⟩
structure CoinV where
  size : ℕ
  raw : ℕ → ℕ
  val : ℕ → F := coinOf prime ∘ raw
def CoinV.entry (k : CoinV) (i : ℕ) : F := k.val (if k.size = 1 then 0 else i)
instance : CoeFun CoinV fun _ => ℕ → F := ⟨CoinV.entry⟩
instance : Sem Coin CoinV := ⟨fun ω a b => a.size = b.size ∧ (a.size = 0 ∧ a.name = noCoin ∧ b.val = (fun _ => 2⁻¹) ∨
    a.name ≠ noCoin ∧ ω.seen (.coin a.name a.size) ∧ ∀ x, ω.has x → x.raw a.name = b.raw ∧ x.ρ a.name = b.val),
  fun h g => ⟨g.1, g.2.imp_right fun u => ⟨u.1, h.2.2.1 _ u.2.1, fun x m => u.2.2 x (h.2.1 x m)⟩⟩⟩
structure SecretV where
  key : ℕ
  shape : List ℕ
  entry : (List ℕ → F) → List ℕ → F
  stop : ℕ := 0
instance : Sem Secret SecretV := ⟨fun ω a b => a.key = b.key ∧ a.shape = b.shape ∧ den ω a.entry b.entry ∧ a.stop = b.stop,
  fun h g => ⟨g.1, g.2.1, Sem.mono h g.2.2.1, g.2.2.2⟩⟩
structure TagV where
  (number : Option ℕ) (meant : Values → Values)
instance : Sem Tag TagV := ⟨fun ω a b => a.number = b.number ∧ ∀ n ∈ a.number, ∃ x ∈ ω.tags n, x.p = b.meant, fun h g => ⟨g.1, fun n m => (g.2 n m).imp fun _ => .imp_left (h.2.2.2 n _)⟩⟩
end Readable.Direct
