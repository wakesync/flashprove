-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsRooms.lean: up to 32 programs of one function, of any lengths, total or first, on one commitment to the weights and one to the safeguard: the check of their plans. -/
import KL.ToldHush
import KL.IndexTwoZk
import KL.IndexMet
import KL.RoomsShare
namespace KL.Cards.Rooms
open KL.Klv KL.Bridge KL.Ends KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
/-- The claims of N on the formats of M. -/
def _root_.KL.Klv.Meaning.atop (M N : Meaning) : Meaning := { N with Format := M.Format, Shaped := M.Shaped }
/-- What an index says of the second word: the names of its string, and the claims on it with their rows. -/
def _root_.KL.Index.onWord (I : Index) : Index := { labels := I.labels, carried := I.carried, spare := I.spare }
/-- The texts, names, proofs of matrices and plans of a program. A first program may refuse a batch. -/
structure Kit where
  papers : Papers
  proofs : Run.Proofs
  lineup : Lineup
  (once batch : List Named)
  plans : Scrolls
  first : Bool
  further : Option Says.Further
/-- What all share: the one-time programs, the layout, and what these programs read of index and kinds of matrices (Papers.common, onceKinds). -/
structure Hull where
  (model guard : Half)
  layout : Layout
  index : Index
  kinds : Run.Kinds
def Kit.within (k : Kit) (G : Hull) : Papers := { k.papers with model := G.model, guard := G.guard }
def Kit.set (k : Kit) (G : Hull) : Bridge.Setup := ⟨G.layout, k.lineup⟩
/-- **The check of one program's plans**, for one branch: card 8's for a total program; for a first one, its plans are honest, its fill serves, and the way back holds at weights that hush it. The same holds under a further statement. -/
def passing (T : Papers) (proofs : Run.Proofs) (laid : Bridge.Setup) (once batch : List Named) (X : Scrolls) (most : ℕ) (shared first : Bool) (further : Option Says.Further) : Bool := let U := T.unfed; let P := X.core T.pair
  T.model.part.rules.length = 1 ∧ (if let some F := further then (if first then decide (honest T X proofs most ∧ P.fills T.pair X.fills ∧ ¬shared ∧ F.hushBack U laid P once batch = []) else F.planned T laid once batch proofs X shared most) else decide <| if first then honest T X proofs most ∧ P.fills T.pair X.fills ∧ ¬shared ∧ hushBack U laid P once batch = []
    else (if shared then Thin.Packed.planned T proofs laid once batch X most else Thin.planned T proofs laid once batch X most : Bool) : Bool)
/-- It gives whether the program is first, the tapes' sizes, the places read, and what the batch takes as true beside the index's claims. -/
def drafted (most : ℕ) (G : Hull) (k : Kit) : Option (Bool × List ℕ × ℕ × List Claim) := let T := k.within G; let H := k.plans.plans T.pair
  if passing T k.proofs (k.set G) k.once k.batch k.plans most (!T.lists.isEmpty) k.first k.further then some (k.first, [H.slots, H.size, H.guard.slots, H.guard.size], H.opens, (k.plans.fills.getD 0 {}).knows.filter (· ∉ G.index.here.claims)) else none
/-- Program 0 is total and reads the most places; all tapes have one size, and its fill serves all. -/
def fitting (l : List (Bool × List ℕ × ℕ × List Claim)) : Bool := ∀ x ∈ l.head?, ¬x.1 ∧ ∀ y ∈ l, y.2.1 = x.2.1 ∧ y.2.2.1 ≤ x.2.2.1 ∧ y.2.2.2 ⊆ x.2.2.2
theorem firm {S : Spun HashCore.F128.p128} {a b} (c : S.Vouched a b) (s) : (S.at s).Firm := ⟨c.passes, c.settled s, (Spun.settled c s).2, (c.forces s).2.2⟩
variable {n : ℕ} (G : Hull) (K : Fin (n + 1) → Kit)
abbrev plans (i : Fin (n + 1)) : PairPlans := (K i).plans.plans ((K i).within G).pair
/-- Each program's plans passed, and they fit. -/
def Planned (most : ℕ) : Prop := ∃ d : Fin (n + 1) → _, (∀ i, drafted most G (K i) = some (d i)) ∧ fitting (List.ofFn d)
variable {G K}
theorem Planned.sizes {most} (ok : Planned G K most) : ¬(K 0).first ∧ ∀ i, ((plans G K i).fit (plans G K 0) = plans G K i ∧ (plans G K i).opens ≤ (plans G K 0).opens ∧ ((K i).plans.fills.getD 0 {}).knows.filter (· ∉ G.index.here.claims) ⊆ ((K 0).plans.fills.getD 0 {}).knows.filter (· ∉ G.index.here.claims)) ∧
    passing ((K i).within G) (K i).proofs ((K i).set G) (K i).once (K i).batch (K i).plans most (!(K i).papers.lists.isEmpty) (K i).first (K i).further := by
  obtain ⟨d, each, fit⟩ := ok
  simp only [drafted, Option.ite_none_right_eq_some, Option.some.injEq] at each
  have := of_decide_eq_true fit (d 0) (by simp [List.ofFn_succ])
  simp only [List.forall_mem_ofFn_iff, ← (each _).2, List.cons.injEq] at this
  refine ⟨this.1, fun i => ⟨⟨?_, (this.2 i).2⟩, (each i).1⟩⟩
  obtain ⟨e1, e2, e3, e4, -⟩ := (this.2 i).1; rw [PairPlans.fit, ← e1, ← e2, ← e3, ← e4]
end KL.Cards.Rooms
