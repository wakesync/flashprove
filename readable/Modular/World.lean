-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the values of the text mean in another ring. -/
import Modular.Base
noncomputable section
namespace Readable.Direct.Mod
open KL Function
variable [Setting]
abbrev Values := List ℕ → F
class Sem (α : Type) (β : outParam Type) where
  den : World → α → β → Prop
  mono : ∀ {ω ω' a b}, ω ≤ ω' → den ω a b → den ω' a b
export Sem (den)
instance {α} [Plain α] : Sem α α := ⟨fun _ a b => a = b, fun _ h => h⟩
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
@[reducible] def Sem.of (α : Type) {β} [Direct.Sem α β] : Sem α β := ⟨Direct.den, Direct.Sem.mono⟩
@[reducible] def Sem.out (α : Type) {β} [Sem α β] : Direct.Sem α β := ⟨den, Sem.mono⟩
instance : Sem Ix ℕ := .of Ix
instance : Sem Ex F := ⟨Reads (overZ F late), Reads.mono⟩
structure ArrV where
  shape : List ℕ
  entry : List ℕ → F
instance : CoeFun ArrV fun _ => List ℕ → F := ⟨ArrV.entry⟩
instance : Sem Arr ArrV := ⟨fun ω a b => a.shape = b.shape ∧ den ω a.entry b.entry, fun h g => ⟨g.1, Sem.mono h g.2⟩⟩
/-- raw has the entries as the verifier holds them. -/
structure LeafV extends ArrV where
  (how : Option Made := none) (raw : Direct.Values)
instance : CoeFun LeafV fun _ => List ℕ → F := ⟨(·.entry)⟩
def LeafV.held (x : LeafV) : Direct.LeafV := ⟨⟨x.shape, x.raw⟩, x.how⟩
def LeafV.of (x : Direct.LeafV) : LeafV := ⟨⟨x.shape, fun l => (x l).valMinAbs⟩, x.how, x⟩
instance : Sem Leaf LeafV := ⟨fun ω a b => Direct.den ω a b.held ∧ b = .of b.held, fun h g => ⟨Direct.Sem.mono h g.1, g.2⟩⟩
theorem den_of {ω} {a : Leaf} {b} (h : Direct.den ω a b) : den ω a (LeafV.of b) := ⟨h, rfl⟩
instance : Sem Cover CoverV := .of _
structure CoinV where
  size : ℕ
  raw : ℕ → ℕ
  val : ℕ → F := fun i => if i < size then lateCoin (raw i) else 0
def CoinV.entry (k : CoinV) (i : ℕ) : F := k.val (if k.size = 1 then 0 else i)
instance : CoeFun CoinV fun _ => ℕ → F := ⟨CoinV.entry⟩
instance : Sem Coin CoinV := ⟨fun ω a b => a.size = b.size ∧ (a.size = 0 ∧ a.name = noCoin ∧ b.val = (fun _ => oneHalf) ∨
    late ∧ ω.seen (.leaf (a.name.2 / 8)) ∧ ∀ x, ω.has x → coinsAt (ints x.τ oneHalf) a.name = b.val),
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
instance : Sem Tag TagV := ⟨fun ω a b => a.number = b.number ∧ ∀ n ∈ a.number, Tagged ω n b.meant, fun h g => ⟨g.1, fun n m => (g.2 n m).mono h⟩⟩
/-- A monad of the text and its twin. -/
class MonadSem (m : Type → Type) (m' : outParam (Type → Type)) [Monad m] [outParam (Monad m')] where
  sem (α β) [Sem α β] : Sem (m α) (m' β)
  pure {α β} [Sem α β] {ω a b} : den ω a b → (sem α β).den ω (pure a) (pure b)
  bind {α β α' β'} [Sem α β] [Sem α' β'] {ω x y f g} : (sem α β).den ω x y →
    (∀ ω', ω ≤ ω' → ∀ a b, den ω' a b → (sem α' β').den ω' (f a) (g b)) → (sem α' β').den ω (x >>= f) (y >>= g)
instance (priority := low) {m m' α β} [Monad m] [Monad m'] [MonadSem m m'] [Sem α β] : Sem (m α) (m' β) := MonadSem.sem α β
instance {m m' σ σ'} [Monad m] [Monad m'] [MonadSem m m'] [Sem σ σ'] : MonadSem (StateT σ m) (StateT σ' m') where
  sem α β := inferInstanceAs (Sem (σ → m (α × σ)) (σ' → m' (β × σ')))
  pure h _ le _ _ d := MonadSem.pure ⟨Sem.mono le h, d⟩
  bind h g _ le _ _ d := MonadSem.bind (h _ le _ _ d) fun _ le' _ _ e => g _ (le.trans le') _ _ e.1 _ le_rfl _ _ e.2
instance : MonadSem Id Id := ⟨fun _ _ h => h, id, fun h g => g _ le_rfl _ _ h⟩
def V.sameAll (as bs : List ℕ) : F := if as = bs then 1 else 0
end Readable.Direct.Mod
