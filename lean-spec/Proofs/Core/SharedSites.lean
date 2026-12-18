-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HidesPick
import Proofs.Core.Queries
import Proofs.Front.Sites

/-! Co-committed services are sites that fit. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Core.Shared
open Statements Proofs.Front Proofs.Sites KL.Klp.Rooms

variable [KL.Final.Intake] (z : SharedParameters flashProveChecker flashProveTranslator) (V : Fin (z.last + 1) → ParsedVerifierDescription)

abbrev plans (i) : ParsedProverDescription (V i) := used (z.member i).description (z.member i).proverDescription (V i)
abbrev interps (i : Fin (z.last + 1)) : KeyedIOP ProverDescription := interp (z.member i).description (V i) (z.member i).separators

structure Facts : Prop where
  chose : ∀ i, Core.Chosen (z.member i).description (V i)
  tells : ∀ i, Says (z.member i).onTensors (z.member i).shapes (V i)
  passes : ∀ i, (plans z V i).Passes
  unfixed : ∀ i, (V i).FixNothing
  planned : ∀ i, (V i).rooms.Planned (plans z V i) fun _ => false
  renews : ∀ i, AllowsLinks ((V i).contents 0).schedules (plans z V i 0) (z.member i).chosen.links (z.member i).chosen.batches
  forms : ∀ i j, commitmentForm ((V i).contents 0).schedules false = commitmentForm ((V j).contents 0).schedules false
  few : ∑ i, ((z.member i).chosen.links + 1) ≤ 2 ^ 16
  room : ∀ i g, let s j := stack ((V j).contents 0).schedules (some (plans z V j 0)) g
    (s i).only ∧ (∑ j with numbers z.last j g = numbers z.last i g, ((s j).once + (z.member j).chosen.links * (s j).link)) + 2 ≤ (s i).form.1.1.reach (s i).form.1.2.2.1
  written : ∀ i j, writtenForm ((V i).contents 0) false = writtenForm ((V j).contents 0) false
  label : ∀ i, (z.member i).separators.label = (z.member 0).separators.label

variable {z V}

theorem Facts.interpret (k : Facts z V) : (fun i => (z.member i).translated) = interps z V := funext fun i => (k.chose i).interpret _

/-- The title of the weights' part. -/
abbrev titleOf (d : VerifierDescription) := d.parsed.map fun F => (d.raw 0).statement.map (partTitle (F 0).toFiles false)

attribute [local irreducible] checkBeside writtenForms partTitle VerifierDescription.parsed in
theorem check_gives : checkBeside (.ofFn fun i => ((z.member i).description, (z.member i).proverDescription, (z.member i).chosen.links)) ∧
    ∀ i j, writtenForms (z.member i).description false = writtenForms (z.member j).description false ∧
      titleOf (z.member i).description = titleOf (z.member j).description := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 z.passes
  simp only [List.all_eq_true, List.forall_mem_ofFn_iff, decide_eq_true_eq, beq_iff_eq] at b
  exact ⟨a, b⟩

variable (z) in
theorem facts : ∃ V, Facts z V := by
  choose V chose tells using fun i => reads (z.member i).toSeparatedParameters
  have is i := (chose i).is
  obtain ⟨line, runs, yes⟩ := beside_lines _ _ _ (check_gives (z := z)).1
  obtain ⟨few, forms, room⟩ := beside_gives (T := fun i => ((V i).contents 0).schedules) (X := fun i => plans z V i 0) (fun i g =>
    (first_side (is i) (runs i) g).trans (stack_used ..)) yes
  have give i := plans_give (is i) (z.member i).proverPasses
  have allows i := Front.renews (is i) (z.member i).proverPasses (z.member i).covered.1.1 (z.member i).covered.1.2
  refine ⟨V, chose, tells, fun i => (give i).1, fun i => (give i).2.1, fun j => ?_, allows, forms, few, room, fun i j => ?_, fun i => ?_⟩
  · have read (c : Fin ((V j).last + 1)) : ∃ raw : RawVerifierDescription, raw.ReadAs ((V j).variant c) :=
      ⟨_, by simpa only [Fin.val_cast, Fin.ofNat_val_eq_self] using (is j).2 (c.cast (congrArg (· + 1) (is j).1))⟩
    obtain ⟨⟨U, ⟨X, part, accepted, _⟩, _⟩, a, b, -, d⟩ := Proved.setupsAreCoServices (V j) read ((Proved.witnessesExist _ _ (give j).1).2.2.1 (give j).2.1) _ (give j).1 _ (allows j)
    obtain rfl : part = fun _ => false := funext d
    have move {U W : ParsedVerifierDescription} (a : U = W) {X : ParsedProverDescription U} {Y : ParsedProverDescription W} (b : X ≍ Y) (c : U.rooms.Planned X fun _ => false) :
        W.rooms.Planned Y fun _ => false := by subst a; cases b; exact c
    exact move a b accepted
  · rw [← form_eq (is i), ← form_eq (is j)]; exact (check_gives.2 i j).1
  · have := z.oneLabel i
    rw [SeparatedParameters.iop, SeparatedParameters.iop, SeparatedParameters.translated, SeparatedParameters.translated, (chose i).tools, (chose 0).tools] at this
    exact this

variable (k : Facts z V) (tables : ∀ i, Tables (V i)) (alone : ∀ i, List Token × List Token → (V i).iop.BatchLayout)

abbrev siteOf (i : Fin (z.last + 1)) : CoService := ⟨V i, ⟨plans z V i, fun _ => false, k.planned i, fun _ p texts => (V i).iop.Admitted p (withoutScores texts), fun _ _ _ => id, fun _ _ _ _ => id⟩,
  (z.member i).chosen, k.renews i, alone i⟩

theorem formsAlike (i g j g') (e : numbers z.last i g = numbers z.last j g') : g = g' ∧ (siteOf k alone i).form g = (siteOf k alone j).form g := by
  obtain ⟨rfl, same⟩ := numbers_eq e
  cases g
  exacts [⟨rfl, k.forms i j⟩, ⟨rfl, same rfl ▸ rfl⟩]

abbrev coOf : CoServices := ⟨z.last + 1, siteOf k alone, 0, fun _ => tables, z.last + 2, numbers z.last, numbers_named _, formsAlike k alone⟩

variable (z V) in
abbrev publicOf : PublicCoServices := ⟨z.last + 1, z.last + 2, V, plans z V, fun i => (z.member i).chosen, numbers z.last⟩

theorem public_eq : (coOf k tables alone).publicPart = publicOf z V := rfl

theorem fit : (coOf k tables alone).Fit := by
  refine ⟨k.few, fun i => ⟨(z.member i).covered.2, fun g => ?_⟩⟩
  obtain ⟨only, le⟩ := k.room i g
  exact ⟨by cases g <;> exact @of_decide_eq_true _ (_) only, le_of_eq_of_le (congrArg (· + 2) (Finset.sum_congr rfl fun j _ => opens_eq (siteOf k alone j) g)) le⟩

theorem quiet (s : (coOf k tables alone).Secrets) : s.Quiet := fun _ _ => nofun

theorem hasQuiet (s : (coOf k tables alone).Secrets) : (publicOf z V).HasQuietSecrets := ⟨_, s, rfl, quiet k tables alone s⟩

def labellings : (publicOf z V).Labellings := ⟨fun i => (z.member i).separators, fun i j g e => by
  cases g
  exacts [(k.label i).trans (k.label j).symm, by obtain rfl := (numbers_eq (n := z.last) (i := i) (j := j) (g' := true) e).2 rfl; rfl]⟩

/-- These joint secrets have witnesses and one array of weights. -/
def Held (y : ∀ i, (V i).iop.Secrets) : Prop := ∀ i, (tables i).AreWitnesses (plans z V i) (y i) ∧ arrayOf (y i).1.1 = arrayOf (y 0).1.1

def secretsOf {y} (held : Held (z := z) tables y) (levels : Fin (z.last + 1) → ClientRequest → List ℕ) : (coOf k tables alone).Secrets where
  own := y
  scoresToTry := levels
  tied _ i j g e := by
    cases g
    · exact funext fun _ => (held i).2.trans (held j).2.symm
    · obtain rfl := (numbers_eq (n := z.last) (i := i) (j := j) (g' := true) e).2 rfl; rfl
  areWitnesses _ i := (held i).1

/-- The joint provers of these tables. -/
abbrev jointOf (levels : Fin (z.last + 1) → ClientRequest → List ℕ) : JointProvers fun i => (interps z V i).iop :=
  let S := coOf k tables alone
  ⟨fun i => ((tables i).provers (plans z V i) (alone i) (levels i)).labelled (z.member i).separators, _, S.draw,
    fun shared i => withShared (S.member i).offline (V i).format (shared ∘ numbers z.last i)⟩

variable (z) in
/-- SharedParameters.provers, for any protocols. -/
def joint (P : Fin (z.last + 1) → HolographicProtocol) (secrets : Set (∀ i, (P i).Secrets)) : Set (JointProvers P) :=
  {J | ∃ (V : Fin (z.last + 1) → ParsedVerifierDescription) (own : ∀ i, Set (V i).iop.Secrets) (setup : ∀ i, ProverSetup (V i) (own i)),
    (∀ i, Core.Chosen (z.member i).description (V i) ∧ ∀ c, (setup i).description c = plans z V i c) ∧
    (∀ x ∈ secrets, ∃ y : ∀ i, (V i).iop.Secrets, x ≍ y ∧ ∀ i, y i ∈ own i ∧ arrayOf (y i).1.1 = arrayOf (y 0).1.1) ∧
    let program i g := oneTimeProgramOf ((V i).variant 0) ((setup i).description 0) g false ((V i).IsWeights, (V i).IsSafeguard)
    let cells := Finset.univ.sup fun i => max (program i false).cells (program i true).cells
    J ≍ ({ provers i := (setup i).provers.labelled (z.member i).separators
           Shared := Fin (z.last + 2) → RandomTape × Salts
           draw := inOrder fun _ => drawShared cells
           use shared i := withShared (program i) (V i).format fun g => shared (if g then i.succ else 0) } :
      JointProvers fun i => (V i).iopWith (z.member i).separators)}

theorem provers_eq (secrets) : z.provers secrets = joint z (fun i => (z.member i).iop) secrets := by
  choose V chose _ using fun i => reads (z.member i).toSeparatedParameters
  unfold SharedParameters.provers SeparatedParameters.iop SeparatedParameters.translated
  dsimp only [flashProveTranslator, jointProvers]
  revert secrets
  have e : (fun i => translate (z.member i).description) = fun i => bare (z.member i).description (V i) := funext fun i => (chose i).bare
  suffices ∀ I : Fin (z.last + 1) → KeyedIOP ProverDescription, (I = fun i => bare (z.member i).description (V i)) → ∀ secrets : Set (∀ i, ((I i).under (z.member i).separators).iop.Secrets),
      {J | ∃ J₀ ∈ ({J | ∃ (V : Fin (z.last + 1) → ParsedVerifierDescription) (own : ∀ i, Set (V i).iop.Secrets) (setup : ∀ i, ProverSetup (V i) (own i)),
        (∀ i, Core.Chosen (z.member i).description (V i) ∧ ∀ c, (setup i).description c = plans z V i c) ∧
        (∀ x ∈ secrets, ∃ y : ∀ i, (V i).iop.Secrets, x ≍ y ∧ ∀ i, y i ∈ own i ∧ arrayOf (y i).1.1 = arrayOf (y 0).1.1) ∧
        let program i g := oneTimeProgramOf ((V i).variant 0) ((setup i).description 0) g false ((V i).IsWeights, (V i).IsSafeguard)
        let cells := Finset.univ.sup fun i => max (program i false).cells (program i true).cells
        J ≍ ({ provers i := (setup i).provers, Shared := Fin (z.last + 2) → RandomTape × Salts, draw := inOrder fun _ => drawShared cells
               use shared i := withShared (program i) (V i).format fun g => shared (if g then i.succ else 0) } : JointProvers fun i => (V i).iop)} : Set (JointProvers fun i => (I i).iop)),
        J = { J₀ with provers i := (J₀.provers i).under (z.member i).separators }} = joint z (fun i => ((I i).under (z.member i).separators).iop) secrets from this _ e
  rintro _ rfl secrets
  ext J
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨U, own, setup, a, b, c⟩, rfl⟩
    obtain rfl : U = V := funext fun i => Option.some.inj (Eq.trans (Eq.symm (a i).1) (chose i))
    cases eq_of_heq c; exact ⟨U, own, setup, a, b, .rfl⟩
  · rintro ⟨U, own, setup, a, b, c⟩
    obtain rfl : U = V := funext fun i => Option.some.inj (Eq.trans (Eq.symm (a i).1) (chose i))
    cases eq_of_heq c; exact ⟨_, ⟨U, own, setup, a, b, .rfl⟩, rfl⟩

/-- What a member of joint is. Each of its provers is specified for its own description. -/
theorem joint_gives {secrets} {J : JointProvers fun i => (interps z V i).iop} (m : J ∈ joint z _ secrets) :
    ∃ tables alone levels, J = jointOf k tables alone levels ∧ (∀ x ∈ secrets, Held (z := z) tables x) ∧
      ∀ x ∈ secrets, ∀ i, ∃ y ∈ (interps z V i).provers (z.member i).proverDescription {x i}, y.1 = J.provers i := by
  obtain ⟨U, own, setup, a, b, c⟩ := m
  obtain rfl : U = V := funext fun i => Option.some.inj (Eq.trans (Eq.symm (a i).1) (k.chose i))
  have same i : (setup i).description = plans z U i := funext (a i).2
  cases eq_of_heq c
  refine ⟨fun i => (setup i).tables, fun i => (setup i).alone, fun i => (setup i).scoresToTry, ?_, fun x m i => ?_, fun x m i => ?_⟩
  · exact congrArg (fun X : ∀ i, ParsedProverDescription (U i) =>
      let program i g := oneTimeProgramOf ((U i).variant 0) (X i 0) g false ((U i).IsWeights, (U i).IsSafeguard)
      (⟨fun i => ((setup i).tables.provers (X i) (setup i).alone (setup i).scoresToTry).labelled (z.member i).separators, _,
        inOrder fun _ : Fin (z.last + 2) => drawShared (Finset.univ.sup fun i => max (program i false).cells (program i true).cells),
        fun shared i => withShared (program i) (U i).format fun g => shared (if g then i.succ else 0)⟩ : JointProvers fun i => (U i).iopWith (z.member i).separators)) (funext same)
  all_goals obtain ⟨y, e, h⟩ := b x m; cases eq_of_heq e
  · exact ⟨same i ▸ (setup i).areWitnesses _ (h i).1, (h i).2⟩
  · exact ⟨_, ⟨{ setup i with areWitnesses := fun _ e => e ▸ (setup i).areWitnesses _ (h i).1 }, (a i).2, rfl⟩, rfl⟩

/-- The indexer and the service, for any interpretations. -/
abbrev indexOf (z : SharedParameters flashProveChecker flashProveTranslator) (I : Fin (z.last + 1) → KeyedIOP ProverDescription) :=
  allIndexers fun i => ((I i).forSpec (z.member i).onTensors (pure true)).index
abbrev batchProverOf (z : SharedParameters flashProveChecker flashProveTranslator) (I : Fin (z.last + 1) → KeyedIOP ProverDescription) :=
  openJoint I (z.member · |>.onTensors) (fun _ => pure true) (z.member · |>.chosen)

theorem index_eq : z.index = indexOf z fun i => (z.member i).translated := rfl

omit k in
theorem all_each {h} : ∀ {n} {α : Fin n → Type} {f : ∀ i, DeterministicAlgorithm (Option (α i))} {keys}, (allIndexers f).evaluate h = some keys →
    ∀ i, (f i).evaluate h = some (keys i)
  | 0, _, _, _, _ => fun i => i.elim0
  | n + 1, _, f, keys, e => by
    simp only [allIndexers, DeterministicAlgorithm.evaluate_bind] at e
    cases c : (f 0).evaluate h <;> rw [c] at e
    · cases e
    simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at e
    obtain ⟨rest, u, rfl⟩ := Option.map_eq_some_iff.1 e
    exact Fin.cases c (all_each u)

omit k in
theorem toRandomized_bind {α β : Type} (f : α → DeterministicAlgorithm β) : ∀ a : DeterministicAlgorithm α, (a >>= f).toRandomized = a.toRandomized >>= fun x => (f x).toRandomized
  | .done _ => rfl
  | .query q next => congrArg (RandomizedAlgorithm.query q) (funext fun d => toRandomized_bind f (next d))

omit k in
theorem all_few {a} : ∀ {n} {α : Fin n → Type} {f : ∀ i, DeterministicAlgorithm (Option (α i))}, (∀ i, (f i).toRandomized.QueryBound a) →
    (allIndexers f).toRandomized.QueryBound (n * a)
  | 0, _, _, _ => by simp only [allIndexers]; trivial
  | n + 1, _, f, u => by
    rw [allIndexers, show (n + 1) * a = a + (n * a + 0) by ring, toRandomized_bind]
    refine At.bound_bind (u 0) fun | none => trivial | some _ => ?_
    dsimp only
    rw [toRandomized_bind]
    exact At.bound_bind (all_few fun i => u i.succ) fun _ => trivial

omit k in
variable (z) in
theorem index_few : z.index.toRandomized.QueryBound (2 ^ 71) := by
  obtain ⟨V, k⟩ := facts z
  have : z.last + 1 ≤ 2 ^ 16 := by
    refine le_trans ?_ k.few
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun i => (z.member i).chosen.links + 1) 1 fun _ _ => Nat.le_add_left ..
  exact Keys.bound_mono (all_few fun i => (Honest.generate_few _).bound) (by omega)

end Proofs.Core.Shared
