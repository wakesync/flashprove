-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProvePartialInterpreter
import KL.FinalWholeRead
import Proofs.Catalog.OneSafeguard
import Proofs.Catalog.Together
import Proofs.Core.Bridge

/-! What the wider check gives, and the provers for partial length variants. -/

noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Long
open Statements Proofs.Front Proofs.Core

abbrev wide (data : ProverDescription) (V : ParsedVerifierDescription) : ParsedProverDescription V := fun i => withCommonTape (data.programs i)

theorem gives [KL.Final.Intake] {files data marks A V} (is : Is files V) (passes : flashProveExtendedProverCheck files data marks = some A) : let T i := (V.contents i).schedules
    V.rooms.Planned (wide data V) (fun i => marks i) ∧ (∃ n, V.Usable (wide data V 0) A.batches n ∧ A.links = min n (2 ^ 15)) ∧
      ((V.contents 0).layout.lineup matches .menu .. ∨ KL.Bridge.pairOnto (T 0) (V.contents 0).layout = []) ∧ ∀ i, ∃ j : Fin (V.last + 1), (T j).terms = (T i).terms ∧ marks j = false := by
  obtain ⟨version, last, raw, data'⟩ := files
  obtain rfl : V.last = last := is.1
  unfold flashProveExtendedProverCheck at passes
  obtain o | rfl := KL.Final.Intake.either ‹_›
  · rw [o] at passes
    obtain ⟨F, k, rfl⟩ := Option.map_eq_some_iff.1 passes
    obtain ⟨e, y⟩ := Option.filter_eq_some_iff.1 k
    obtain rfl := Option.some.inj (e.symm.trans (parsed_eq is))
    obtain ⟨a, b, c, d, -, e⟩ := (KL.Door.ok (d := KL.Final.Intake.door) y :) V is
    exact ⟨a, ⟨_, Checkers.usable V b c d, rfl⟩, e⟩
  rw [KL.Final.shut_cond] at passes
  obtain ⟨l, runs, first⟩ := Option.bind_eq_some_iff.1 passes
  obtain ⟨runs, agree⟩ := Option.filter_eq_some_iff.1 runs
  obtain ⟨summaries, each, rfl⟩ := all_some runs
  obtain ⟨a, b, -, k⟩ := Proved.summariesGiveProverDescription V raw (Is.read is) (fun i => data.programs i) (fun i => marks i) summaries each (Bool.and_eq_true_iff.1 agree)
  rw [List.ofFn_succ, List.head?_cons] at first
  cases first
  exact ⟨a, ⟨_, b, rfl⟩, (k 0).1, fun i => (k i).2.1⟩

theorem renews [KL.Final.Intake] {files data marks A V} (is : Is files V) (passes : flashProveExtendedProverCheck files data marks = some A) {n m} (few : n ≤ A.links) (short : m ≤ A.batches) :
    AllowsLinks (V.contents 0).schedules (wide data V 0) n m := by
  obtain ⟨-, ⟨k, ⟨-, -, ⟨a, ⟨b, c⟩, d⟩, -⟩, e⟩, -⟩ := gives is passes
  rw [← e] at b c
  exact ⟨a, ⟨few.trans b, (Nat.mul_le_mul_right _ few).trans c⟩, short.trans d⟩

/-- The partial prover description of a condition of fitting. -/
def plansOf {V : ParsedVerifierDescription} {X} {marks : ℕ → Bool} (accepted : V.rooms.Planned X fun i => marks i) (Fits : V.iop.Provability) : PartialProverDescription V where
  contents := X
  isPartial i := marks i
  accepted := accepted
  Fits x p texts := V.iop.Admitted p (withoutScores texts) ∧ (marks p.1 → ∃ requests, Fits x p requests ∧ texts = requests.map fun r => (r.score :: r.prompt, r.output))
  admitted _ _ _ := And.left
  total _ _ _ total a := ⟨a, fun h => absurd (total.symm.trans h) Bool.false_ne_true⟩

/-- The specified provers at the chosen description. -/
def Spec'd (V : ParsedVerifierDescription) (data : ProverDescription) (marks : ℕ → Bool) (own : Set V.iop.Secrets) (Fits : V.iop.Provability) (H : HonestProvers V.iop) : Prop :=
  ∃ (T : Tables V) (alone classes : _), H = T.provers (wide data V) alone classes ∧ ∀ x ∈ own, T.AreWitnesses (wide data V) x fun p texts =>
    V.iop.Admitted p (withoutScores texts) ∧ (marks p.1 → ∃ requests, Fits x p requests ∧ texts = requests.map fun r => (r.score :: r.prompt, r.output))

/-- A property of an interpretation with provers is proved at the chosen description. -/
theorem at_chosen [KL.Final.Intake] {files V} (chose : Chosen files V) (data marks)
    {φ : ∀ I : KeyedIOP ProverDescription, (Set I.iop.Secrets → I.iop.Provability → Set (HonestProvers I.iop)) → Prop}
    (k : φ (bare files V) (Spec'd V data marks)) : φ (translate files) (flashProveExtendedTranslator.provers files data marks) := by
  suffices ∀ I (X : Set I.iop.Secrets → I.iop.Provability → Set (HonestProvers I.iop)), I = bare files V → (∀ a b c, c ∈ X a b ↔ ∃ (own : Set V.iop.Secrets) (Fits : V.iop.Provability) (H : _),
      a ≍ own ∧ b ≍ Fits ∧ c ≍ H ∧ Spec'd V data marks own Fits H) → φ I X from this _ _ chose.bare fun a b c =>
    ⟨fun ⟨V', e, own, F, T, al, cl, u, v, w, z⟩ => by cases e.symm.trans chose; exact ⟨own, F, _, u, v, w, T, al, cl, rfl, z⟩,
      fun ⟨own, F, _, u, v, w, T, al, cl, e, z⟩ => ⟨V, chose, own, F, T, al, cl, u, v, e ▸ w, z⟩⟩
  rintro _ X rfl e
  obtain rfl : X = Spec'd V data marks := funext₂ fun a b => Set.ext fun c => (e a b c).trans ⟨fun ⟨_, _, _, u, v, w, z⟩ => by cases u; cases v; cases w; exact z, fun z => ⟨a, b, c, .rfl, .rfl, .rfl, z⟩⟩
  exact k

/-- Checked descriptions fix nothing of the weights, or have some. -/
theorem unfixed_or (pp : SeparatedParameters flashProveChecker flashProveTranslator) {V} (is : Is pp.description V) : V.FixNothing ∨ Nonempty V.iop.Weights :=
  (says_of pp.passes is).committable

end Proofs.Extra.Long
