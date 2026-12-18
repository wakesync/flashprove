-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Life

/-! The simulator of a fleet simulates the same fleet with any other tables. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Star
variable {R Tail : Type} [Fintype Tail] [Nonempty Tail]

end FlashProve.Compiler.Kits

namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted FlashProve.Compiler.Kits
variable {p : ℕ} [Big p]

namespace Troupe
variable {I : Type} (C : Troupe p I) (f : C.Filling) (N : ℕ) (L : PairLinks) (K : I → PairLinks) (first : C.Mode) (blank blank' x : C.Secrets)
  (admits : C.Mode → List ClientRequest → Prop) (trees batches : ℕ)

def livesSide : ∀ link, (C.lives N L K first blank trees batches link).Side C.Secrets
  | false => C.lifeSide f N first blank blank' (· = x) admits trees batches false
  | true => (C.atLink L K).lifeSide ⟨f.W.atLink C.S, f.tables, f.verdict⟩ N first blank blank' (· = x) admits trees batches true

variable {C f L K} {w b n g ε}

theorem livesSide_word (k : (C.refilled f).Steady w b n g ε) (link c t s) : let A := C.livesSide f N L K first blank blank' x admits trees batches link
    A.word c x t s = (C.stamp c).word t ((C.refilled f).rows c x s) ∧ A.answer c x t s = (C.stamp c).answer t ((C.refilled f).rows c x s) := by
  have := (lives_word (C := C.refilled f) (L := L) (K := K) N first blank' trees batches k link c).2 x t s
  cases link <;> exact this

theorem livesSide_admits (link) : let A := C.livesSide f N L K first blank blank' x admits trees batches link
    A.bare.Valid x ∧ ∀ m l, admits m l → A.admits ((C.carried N L K first blank trees batches link).1 m) l := by
  cases link <;> exact ⟨rfl, fun _ _ => id⟩

set_option maxHeartbeats 1000000 in
theorem livesSide_run (yes : C.S.passes ∧ (Spun.atLink C.S).passes) (budget : LinkBudget) (link) : let c := C.carried N L K first blank trees budget.batches link
    (Life.graft _ (C.livesSide f N L K first blank blank' x admits trees budget.batches link)).IsCopy
      (((C.refilled f).node L first blank' trees budget).narrow (· = x) admits) x (some x) link c.1 c.2.2 c.2.2 ((C.refilled f).written N) := by
  have own (C : Troupe p I) (first blank x admits) : let c := C.carried N L K first blank trees budget.batches link
      ((C.lives N L K first blank trees budget.batches link).narrow (· = c.2.1 x) fun m => admits (c.1.symm m)).IsCopy
        ((C.node L first blank trees budget).narrow (· = x) admits) x (c.2.1 x) link c.1 c.2.2 c.2.2 (C.written N) ∨ ¬(C.S.passes ∧ (Spun.atLink C.S).passes) :=
    or_not_of_imp fun yes => lives_run N first blank trees yes budget x link _ _ _ _
  have := (own (C.refilled f) first blank' x admits).resolve_right (not_not.2 yes)
  refine Life.IsCopy.graft ?_
  cases link <;> exact this
end Troupe

namespace Fleet
variable (F : Fleet p) (f : ∀ i, (F.C i).Filling)

abbrev refilled : Fleet p := { F with C := fun i => (F.C i).refilled (f i) }

variable (blank blank' x : F.Secrets) (admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop)

abbrev side (e) : ((F.sites blank).life e).Side (F.C (F.split e).1).Secrets := let i := (F.split e).1
  (F.C i).livesSide (f i) F.size (F.L i) (F.K i) (F.first i) (blank i) (blank' i) (x i) (admits i) (2 ^ 26) (F.budget i).batches ((F.split e).2.1 != 0)

abbrev grafted : Sites ℕ (Slot p F.size) :=
  { F.sites blank with
    life := fun e => ((F.sites blank).life e).graft (F.side f blank blank' x admits e)
    node := fun i => (((F.refilled f).sites blank').node i).narrow (· = x i) (admits i)
    write := ((F.refilled f).sites blank').write }

variable {F f blank x} (ready : F.Ready) (ready' : (F.refilled f).Ready) (k : (F.refilled f).Tied x)
include ready ready' k

theorem grafted_tied : (F.grafted f blank blank' x admits).Tied fun e => some (x (F.split e).1) := fun e c t g => by
  obtain ⟨a, b, d⟩ := ready.alike (F.split e).1 c; have r := k (F.split e).1 c
  simp only [sites, a, Option.elim]
  dsimp only at r
  generalize F.find _ 0 = o; obtain ⟨o, u⟩ := o; rw [← u] at b d r
  simp only [Troupe.livesSide_word _ _ _ _ _ _ _ _ (ready'.steady _).1.1 _ c, (Troupe.lives_form _ _ _ _ _ _ _ _ _ c).2.1.1, b, r]
  cases c; exacts [⟨rfl, rfl⟩, by rw [d rfl]; exact ⟨rfl, rfl⟩]

variable (k' : F.Tied blank) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
  (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
include k' size room

theorem grafted_matched : (F.grafted f blank blank' x admits).Matched fun e => some (x (F.split e).1) := fun τ z => by
  refine ⟨fun j s => let o := F.owner j; ((F.C o.1).stamp o.2).shift ((F.sites blank).lists τ j).flatten (digestBytes (z j))
    (((F.C o.1).refilled (f o.1)).rows o.2 (x _) s) ((F.C o.1).rows o.2 (blank _) s), fun e c => ?_⟩
  obtain ⟨a, b, d⟩ := ready.alike (F.split e).1 c
  obtain ⟨⟨u, v, w⟩, word⟩ := Troupe.lives_word (L := F.L _) (K := F.K _) F.size (F.first _) (blank _) (2 ^ 26) (F.budget _).batches (ready.steady (F.split e).1).1.1 ((F.split e).2.1 != 0) c
  have few := (Nat.add_le_add_right (few_places (F := F) (blank := blank) τ _) 2).trans (room (F.base (F.split e).1 c)); have r := k (F.split e).1 c; have r' := k' (F.split e).1 c
  rw [show (F.grafted f blank blank' x admits).lists τ = (F.sites blank).lists τ from rfl]
  generalize (F.sites blank).lists τ = lists at few ⊢
  dsimp only at r r'
  simp only [sites, a, ← b, ← r, ← r', (Troupe.lives_form _ _ _ _ _ _ _ _ _ c).2.1, Option.elim] at few ⊢
  refine ⟨fun g => ?_, fun s t => ?_⟩
  · cases c; exacts [by simp only [Troupe.rows, cond_false], by rw [(F.find _ 0).2, d rfl]]
  simp only [Troupe.livesSide_word _ _ _ _ _ _ _ _ (ready'.steady _).1.1 _ c]
  rw [(word ..).1, (word ..).2]
  exact Stamp.kept _ t _ few u v (w.trans (size ..))

end Fleet
end KL
