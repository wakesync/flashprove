-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardLink.lean: links renew both serving copies. Their plans and provers, and the honest side after a link beside that of the links as one-time proofs. -/
import KL.LinkZk
import KL.GuardForm
import KL.GuardNear
import KL.GuardWork
import KL.GuardComplete
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat

def Pair.atLink (S : Pair) : Pair := { S with toPrograms := S.toPrograms.atLink, guard := S.guard.atLink }
/-- The plans of both links. -/
structure PairLinks where
  (model guard : Links)
  opens : ℕ
def PairPlans.atLink (S : Pair) (H : PairPlans) (L : PairLinks) : PairPlans := { H with toPlans := H.toPlans.atLink S.toPrograms L.model, guard := H.guard.atLink S.guard L.guard }
/-- **The kernel's yes to the honest side of links.** -/
noncomputable def PairLinks.passes (S : Pair) (H : PairPlans) (L : PairLinks) : Bool := (H.atLink S L).passes S.atLink ∧ ∀ g : Bool,
  asked ((S.side g).link false).moves given ≤ L.opens ∧ ∀ q ∈ (if g then L.guard else L.model).view.answers, q.2.1 = given → q.1 = givenAns
theorem Pair.side_atLink (S : Pair) (g) : S.atLink.side g = (S.side g).atLink := by
  cases g <;> simp [side, atLink, Programs.alone, Programs.atLink, Programs.word, Programs.codeAt]
theorem Pair.atLink_passes {S : Pair} (yes : S.passes) (some : ∀ g, 0 < (S.side g).once.rules.length) : S.atLink.passes :=
  decide_eq_true ((of_decide_eq_true yes).imp_left fun a g => S.side_atLink g ▸ Programs.atLink_accepts (a g) (some g))

noncomputable section
open scoped Classical
/-- The salts of anchors and seals from the first table, all others from the second. -/
def mergeBoth (a b : Salts) : Salts := fun i => if i.1 % 4 = 0 then a i else b i
theorem mergeBoth_update (a b : Salts) (i x y) : mergeBoth (update a i x) (update b i y) = update (mergeBoth a b) i (if i.1 % 4 = 0 then x else y) := funext fun j => by
  by_cases e : j = i
  · subst e; simp [mergeBoth]
  · simp only [mergeBoth, update_of_ne e]
theorem mergeBoth_table {length} : ∀ l, ((tableOver length l).bind fun a => (tableOver length l).map (mergeBoth a)) = tableOver length l
  | [] => by
    rw [tableOver, PMF.pure_bind, PMF.pure_map]
    exact congrArg _ (funext fun _ => ite_self _)
  | i :: l => by
    rw [tableOver]
    conv_rhs => rw [← mergeBoth_table l]
    simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, mergeBoth_update]
    refine congrArg _ (funext fun a => (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun b => ?_)))
    by_cases e : i.1 % 4 = 0 <;> simp only [e, if_true, if_false, PMF.bind_const]
def upper (s : Salts) : Salts := fun index => s (4 + index.1, index.2)
theorem mergeBoth_low {N : Type} (held : Held N) (a b : Salts) : held.salted (mergeBoth a b) = held.salted (mergeSalts a b) ∧ held.salted (upper (mergeBoth a b)) = held.salted (mergeSalts (upper a) (upper b)) :=
  ⟨Held.salted_congr _ fun n lt _ => by interval_cases n <;> rfl, Held.salted_congr _ fun n lt _ => by interval_cases n <;> simp [upper, mergeBoth, mergeSalts]⟩

namespace Guarded
variable {p : ℕ} [Big p] (S : Guarded p) (H : PairPlans) (W : S.Witnesses) (L : PairLinks) (first : S.Mode) (trees : ℕ)
def atLink : Guarded p := { S with toPair := S.toPair.atLink }
abbrev after : PairPlans := H.atLink S.toPair L
def Witnesses.atLink : S.atLink.Witnesses :=
  ⟨⟨W.model.branch, W.model.once, nofun, nofun, W.model.blank, nofun, nofun⟩, ⟨W.safe.branch, W.safe.once, nofun, nofun, W.safe.blank, nofun, nofun⟩, W.batch, W.admits, W.verdict⟩
def renewBoth (a b : S.Both H) : S.Both H := (renew a.1 b.1, renew a.2 b.2)
/-- **The provers of the links**: copies behind fresh tails, and the plans on the fresh tapes with the given words' tails. -/
def linkers (x : S.Secrets) (drawn fresh : S.Both H) : Iop.LinkProver ℕ × Iop.LinkProver ℕ :=
  (⟨fun _ _ => column S.model.rows (S.model.wordOf (S.model.tailOf _ fresh.1 1) x.1.1), fun _ => S.atLink.model.attemptOnce (S.atLink.plansOf (S.after H L) false) (W.atLink S).model false x.1 (renew drawn.1 fresh.1)⟩,
    ⟨fun _ _ => column S.safe.rows (S.safe.wordOf (S.safe.tailOf _ fresh.2 1) x.2.1), fun _ => S.atLink.safe.attemptOnce (S.atLink.plansOf (S.after H L) true) (W.atLink S).safe false x.2 (renew drawn.2 fresh.2)⟩)
/-- The compiled honest side, with tables of salts for so many trees. -/
abbrev dressed := (S.customs H W S.bareKinds id id first false).honest.laidOut (S.laidAll H S.bareKinds id) (S.even H W S.bareKinds id id first) trees (2 ^ 35)
abbrev dressedTypes : ServiceTypes := { S.honestKinds H S.bareKinds id with Randomness := S.Both H × Salts }
abbrev firstAt (mode : S.Mode) := ((S.bitChecked.at (T := S.honestKinds H S.bareKinds id) mode).dress (S.laidAll H S.bareKinds id mode)).salted
def laterIn (layout layout' : Iop.SchemeLayout ℕ) : LinkStrategies (T := S.dressedTypes H) (S.firstAt H) S.Secrets fun _ => S.Reel H × Salts where
  links mode := (S.bitChecked.at (T := S.honestKinds H S.bareKinds id) mode).links (S.laidAll H S.bareKinds id mode)
  Fresh := S.Both H × Salts
  draw := withSalts (CodeToy.uniform (S.Both H)) trees (2 ^ 35) 32
  provers _ x r _ fresh := let l := S.linkers H W L x r.1 fresh.1
    (l.1.laidOut (S.model.scheme.dress S.model.schemeLayout).copy.2 layout fresh.2, l.2.laidOut (S.guardScheme.dress S.guardLayout).copy.2 layout' (upper fresh.2))
  strategy mode x r fresh := (S.dressed H W first trees).strategy mode x (S.renewBoth H r.1 fresh.1, r.2)
/-- **The links**: fresh tapes and salts, the provers of the links in the layouts, and batches on the new copies. -/
abbrev later := S.laterIn H W L first trees S.model.schemeLayout S.guardLayout
theorem side_layout (g second) : ((S.atLink.side g).tossesOf false ((S.side g).link second).moves) = (S.side g).tossesOf false ((S.side g).link second).moves := by
  rw [show S.atLink.side g = _ from S.toPair.side_atLink g, Programs.tossesOf, Programs.atLink_start]; rfl
def both (r : (S.Both H × Salts) × S.Both H × Salts) : S.Both H × Salts := (S.renewBoth H r.1.1 r.2.1, mergeBoth r.1.2 r.2.2)
variable (number : ℕ)

theorem renewBoth_uniform : ((PMF.uniformOfFintype (S.Both H)).bind fun a => (PMF.uniformOfFintype _).map (S.renewBoth H a)) = PMF.uniformOfFintype _ := by
  conv_rhs => rw [uniform_pair, ← renew_uniform, ← renew_uniform (slots := (S.plansOf H true).slots)]
  simp only [uniform_pair, PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, renewBoth]
  exact congrArg _ (funext fun a => PMF.bind_comm _ _ _)

/-- What the committers hold, before salts. -/
abbrev tries (R : System p) (P : Plans) (V : Witness R) (w : R.Weights) (coins : SetupCoins) (t : R.Drawn P) : Attempts ℕ (Bytes × (ℕ → Bytes)) := fun second => ([0, second.toUInt8], .answer [dom] [0] false
  ((R.attemptOnce P V false w t second (digestBytes coins.point)).dress (R.layoutOf false (R.offline second).moves) 0 0 0 true))
end Guarded
end
end KL
