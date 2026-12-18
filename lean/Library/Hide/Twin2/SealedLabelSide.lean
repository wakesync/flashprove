-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealedLabelSide.lean: the label side. A bit check, and the whole experiment: the drafted world of the service's cut maker (Hide/Twin2/Cut) lies under the
run with labels of the sealed world (Hide/Twin2/SealedBatch); each step is an equality of laws once the salts in the kept drafts are forgotten.
Premises: Honest.Form (fresh salts, quiet draws, slots), room for the batches, bit checks asked only if the sealed world answers them. Says nothing on how often the cut aborts.
-/
import Hide.Twin2.SealedLabel
import Hide.Twin2.Sim

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin HashCore.Hide.Twin2

private theorem lawfulROA : LawfulMonad RandomizedOracleAlgorithm := LawfulMonad.mk' _
  (id_map := fun {_} x => by
    show x.bind .done = x
    induction x with
    | done _ => rfl
    | query x k ih => exact congrArg _ (funext ih)
    | sample b k ih => exact congrArg _ (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun {_ _ _} x f g => by
    show (x.bind f).bind g = x.bind fun a => (f a).bind g
    induction x with
    | done _ => rfl
    | query x k ih => exact congrArg _ (funext ih)
    | sample b k ih => exact congrArg _ (funext ih))

theorem lawOf_then {α β : Type} (x : RandomizedOracleAlgorithm α) (f : α → RandomizedOracleAlgorithm β) : lawOf (x >>= f) = (lawOf x).bind fun a => lawOf (f a) :=
  run_bind _ f x

/-- Salts drawn along a list, as one law of functions. -/
theorem lawOf_mapM_salts {α : Type} : ∀ (l : List α), l.Nodup →
    lawOf (l.mapM fun _ => drawBytes 32) = (draws (unif Salt) l).map fun σ => l.map fun a => salt32 (σ a)
  | [], _ => by
    have := lawfulROA
    rw [List.mapM_nil]
    simp only [draws, PMF.pure_map]
    rfl
  | a :: l, nd => by
    have := lawfulROA
    have nd := List.nodup_cons.1 nd
    rw [List.mapM_cons, lawOf_then, lawOf_draw32]
    simp only [lawOf_then, lawOf_mapM_salts l nd.2, draws, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, List.map_cons, Function.update_self,
      map_update_off nd.1 _ _ (fun _ s => salt32 s)]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun σ => PMF.bind_pure_comp _ _)

theorem drawList_salts (count : ℕ) : lawOf (drawList count 32) =
    (draws (unif Salt) (List.range count)).map fun σ slot => ((List.range count).map fun a => salt32 (σ a)).getD slot [] := by
  unfold drawList
  rw [lawOf_then, lawOf_mapM_salts _ List.nodup_range, PMF.bind_map]
  exact PMF.bind_pure_comp _ _

theorem getD_ranged {β : Type} {count slot : ℕ} (lt : slot < count) (f : ℕ → β) (d : β) : ((List.range count).map f).getD slot d = f slot := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some]

/-- A loop of openings. -/
theorem idealF_opens {ι : Type} (at_ : ℕ → Option ι) (x : ℕ → Salt → BitString) (l : ℕ → Digest) (count : ℕ) (some_ : ∀ slot < count, ∃ i, at_ slot = some i) (T : Ans) :
    idealF (eachG (fun slot => opnAt (at_ slot) (x slot) (l slot)) (List.range count)) T =
      (draws (unif Salt) (List.range count)).map fun σ => ((List.range count).map σ, add T ((List.range count).map fun slot => (x slot (σ slot), l slot))) := by
  rw [idealF_each_draws (q := unif Salt) (fits := fun _ => True) (g := fun _ s => s) (d := default) (e := fun slot s => [(x slot s, l slot)]) _ _ List.nodup_range]
  · simp only [if_true]
    refine congrArg (PMF.map · _) (funext fun σ => congrArg (fun entries => (_, add T entries)) ?_)
    exact (List.map_eq_flatMap ..).symm
  · intro slot mem T _
    obtain ⟨i, e⟩ := some_ slot (List.mem_range.1 mem)
    rw [e]
    exact idealF_opn i _ _ T
  · intro _ _ _ h
    exact absurd trivial h

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (asks : ℕ) (secrets : Secrets) (batches : ℕ)

/-- The salts of a bit check, on a table: two lists of drawn salts, no question. -/
theorem salts_run (draft : Draft (OutcomeOf protocol)) (table : Table) :
    ((tailer honest).salts draft).answeredBy Table.answer table =
      (draws (unif Salt) (List.range (protocol draft.outcome.1).slots)).bind fun σ => (draws (unif Salt) (List.range (protocol draft.outcome.1).slots)).map fun τ =>
        ((fun slot => ((List.range (protocol draft.outcome.1).slots).map fun a => salt32 (σ a)).getD slot [],
          (List.range (protocol draft.outcome.1).slots).map fun slot => (tagged 26 (salt32 (τ slot) ++ littleEndian 32 0), (draft.slot slot).nameSeal)), table) := by
  show ((drawList _ 32).bind fun salts => (drawList _ 32).bind fun unshown => .done (salts, (List.range (protocol draft.outcome.1).slots).map fun slot =>
    (tagged 26 (unshown slot ++ littleEndian 32 0), (draft.slot slot).nameSeal))).answeredBy Table.answer table = _
  rw [answeredBy_quiet_bind _ (drawList_quiet _ _), drawList_salts, PMF.bind_map]
  refine congrArg _ (funext fun σ => ?_)
  simp only [Function.comp_def]
  rw [answeredBy_quiet_bind _ (drawList_quiet _ _), drawList_salts, PMF.bind_map]
  refine Eq.trans (congrArg _ (funext fun τ => ?_)) (PMF.bind_pure_comp _ _)
  show PMF.pure _ = PMF.pure _
  refine congrArg (fun points => PMF.pure ((_, points), table)) (List.map_congr_left fun slot mem => ?_)
  simp only [getD_ranged (List.mem_range.1 mem)]

/-- **A bit check.** -/
theorem label_part {admits sizes} (form : honest.Form admits sizes) (values : Table)
    (s : DraftedState (Kept × T.Randomness) (OutcomeOf protocol) Report) (i : ℕ) (ask : Unit) (room : s.1.2.2.length ≤ batches) :
    (((draftedA (tailer honest) (serviceCut honest secrets asks) values (fun mode => (protocol mode).slots) (protocol honest.first).slots).part s i ask).run.map
        (Option.map fun x => (x.1, forget x.2))) =
      ((ranWorld (sealedWorld honest asks true secrets batches sizes.slots) labelRun values).part (forget s) i ask).run := by
  simp only [draftedA, ranWorld, sealedWorld, sealedPart, labelRun, OptionT.run, OptionT.mk, forget, List.getElem?_map, bitCheckStep]
  rcases hr : s.2[i]? with _ | later
  · simp only [idealF, PMF.pure_map]
    exact PMF.pure_map _ _
  · rcases hd : s.1.2.2[i]? with _ | ⟨draft, _ | files⟩
    · simp only [Option.map_none, idealF, PMF.pure_map]
      show PMF.map _ (PMF.map _ (PMF.pure _)) = _
      rw [PMF.pure_map, PMF.pure_map]
      rfl
    · simp only [Option.map_some]
      have lt : i < batches := by have := (List.getElem?_eq_some_iff.1 hd).1; omega
      have at_ : ∀ kind, ∀ slot < (protocol (blankDraft draft).outcome.1).slots, ∃ j, (ix i slot kind : Option (Ix batches sizes.slots)) = some j :=
        fun kind slot h => ix_exists lt (h.trans_le (form.slots draft.outcome.1).2) kind
      show PMF.map _ (PMF.map _ (PMF.bind _ _)) = _
      rw [salts_run, idealF_bind, idealF_opens _ _ _ _ (at_ 2), PMF.bind_bind, PMF.map_bind, PMF.map_bind, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun σ => ?_)
      simp only [Function.comp_def]
      rw [idealF_bind, idealF_opens _ _ _ _ (at_ 1), PMF.bind_map, PMF.bind_map, PMF.map_bind, PMF.map_bind, PMF.map_bind]
      refine congrArg _ (funext fun τ => ?_)
      have same : opened (tailer honest) (protocol honest.first).slots draft (fun slot => ((List.range (protocol draft.outcome.1).slots).map fun a => salt32 (σ a)).getD slot []) later =
          opened (tailer honest) (protocol honest.first).slots (blankDraft draft) (fun slot => salt32 (((List.range (protocol (blankDraft draft).outcome.1).slots).map σ).getD slot default)) later :=
        List.map_congr_left fun slot mem => by
          have inside : slot < (protocol draft.outcome.1).slots := List.mem_range.1 mem
          simp only [getD_ranged inside, getD_ranged (count := (protocol (blankDraft draft).outcome.1).slots) inside]
          rfl
      simp only [Function.comp_def, idealF, PMF.pure_map, same]
      show PMF.map _ (PMF.map _ (PMF.pure _)) = _
      rw [PMF.pure_map, PMF.pure_map]
      refine congrArg (fun x => PMF.pure (some x)) (Prod.ext rfl (Prod.ext ?_ ?_))
      · show SealedState.mk _ (List.map _ (List.set _ _ _)) _ = _
        rw [List.map_set]
      · show programAll _ _ = add (add _ _) _
        rw [programAll_eq, List.map_append, add_append]
        refine congrArg₂ add (congrArg _ ?_) ?_
        · simp only [opened, List.map_map]
          refine List.map_congr_left fun slot mem => ?_
          simp only [Function.comp_def, getD_ranged (count := (protocol (blankDraft draft).outcome.1).slots) (List.mem_range.1 mem)]
          rfl
        · rw [List.map_map]
          rfl
    · simp only [Option.map_some, idealF, PMF.pure_map]
      show PMF.map _ (PMF.map _ (PMF.pure _)) = _
      rw [PMF.pure_map, PMF.pure_map]
      rfl

theorem underA_of_eq {α : Type} {p q : PMF (Option α)} (e : p = q) : UnderA p q := e ▸ UnderA.refl p

theorem of_map_ne {α β : Type} {p : PMF α} {f : α → β} {b : β} (h : (p.map f) b ≠ 0) : ∃ a ∈ p.support, f a = b :=
  (PMF.mem_support_map_iff ..).1 (show b ∈ (p.map f).support from h)

/-- Step by step. -/
theorem label_steps {admits sizes} (form : honest.Form admits sizes) (live : Bool) (values : Table) :
    StepsUnderA (draftedA (tailer honest) (serviceCut honest secrets asks) values (fun mode => (protocol mode).slots) (protocol honest.first).slots)
      (ranWorld (sealedWorld honest asks live secrets batches sizes.slots) labelRun values) forget (fun n s => s.1.2.2.length + n ≤ batches) (fun _ => True) (live = true) where
  draw _ := UnderA.refl _
  query n s _ input := underA_of_eq (by
    show PMF.map _ (PMF.map _ (Table.answer s.1.1 input)) = PMF.map _ ((askL s.1.1 input).bind fun z => PMF.pure (some (z.1, (forget s).1), z.2))
    rw [AtStart.answer_eq, PMF.map_comp, PMF.map_bind]
    simp only [PMF.pure_map]
    exact (PMF.bind_pure_comp _ _).symm)
  queried n s h input x hx := by
    obtain ⟨a, -, e⟩ := of_map_ne hx
    obtain rfl := Option.some.inj e
    exact h
  batch n s h b _ := underA_of_eq (label_batch honest asks secrets batches form live values _ s b (by omega))
  batched n s h b _ x hx := by
    obtain ⟨o, -, e⟩ := of_map_ne hx
    cases o with
    | none => cases e
    | some made =>
      obtain rfl := Option.some.inj e
      show (s.1.2.2 ++ [_]).length + n ≤ batches
      rw [List.length_append, List.length_singleton]
      omega
  part on n s h i ask := by
    subst on
    exact underA_of_eq (label_part honest asks secrets batches form values s i ask (by omega))
  parted _ n s h i ask x hx := by
    simp only [draftedA, OptionT.run, OptionT.mk, bitCheckStep] at hx
    rcases hr : s.2[i]? with _ | later
    · rw [hr] at hx
      obtain rfl := Option.some.inj ((PMF.mem_support_pure_iff _ _).1 (show some x ∈ (PMF.pure _).support from hx))
      exact h
    · rw [hr] at hx
      obtain ⟨made, mem, e⟩ := of_map_ne hx
      obtain rfl := Option.some.inj e
      rcases hd : s.1.2.2[i]? with _ | ⟨draft, _ | files⟩
      · rw [hd] at mem
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 mem
        exact h
      · rw [hd] at mem
        obtain ⟨z, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 mem
        show (s.1.2.2.set i _).length + n ≤ batches
        rw [List.length_set]
        exact h
      · rw [hd] at mem
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 mem
        exact h

/-- **The label side.** The drafted world of the cut maker lies under the run with labels of the sealed world. -/
theorem label_side {admits sizes} (form : honest.Form admits sizes) (live : Bool) (values : Table)
    (scheduler : ServiceView (proofsOnly T.Mode (List ProofFiles) Report) → Option (Batch T.Mode))
    (adversary : Commitment → List ProofFiles → Adversary (proofsOnly T.Mode (List ProofFiles) Report)) (count queries parts : ℕ) (le : count ≤ batches)
    (bounded : ∀ c p, (adversary c p).Bounded queries parts 0) (lv : 0 < parts → live = true) :
    UnderA ((draftedA (tailer honest) (serviceCut honest secrets asks) values (fun mode => (protocol mode).slots) (protocol honest.first).slots).experiment
        scheduler adversary count).run
      ((ranWorld (sealedWorld honest asks live secrets batches sizes.slots) labelRun values).experiment scheduler adversary count).run := by
  refine (label_steps honest asks secrets batches form live values).experiment (fun _ _ _ => trivial) adversary count queries parts bounded lv (underA_of_eq ?_) ?_
  · show PMF.map _ (PMF.map _ (tabled (RandomizedOracleAlgorithm.bind _ _) values)) = PMF.map _ (idealF (G.bind _ _) values)
    rw [tabled_bind, idealF_bind, idealF_emb, PMF.map_bind, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun randomness => ?_)
    erw [tabled_bind, idealF_bind, idealF_emb, PMF.map_bind, PMF.map_bind, PMF.bind_bind]
    refine congrArg _ (funext fun kept => ?_)
    show PMF.bind (PMF.pure _) _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_bind, PMF.pure_map]
    exact PMF.pure_map _ _
  · intro x hx
    obtain ⟨a, -, e⟩ := of_map_ne hx
    obtain rfl := Option.some.inj e
    simpa using le

end FlashProve.Compiler.Twin2.Seals
