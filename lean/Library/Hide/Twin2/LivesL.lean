-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LivesL.lean: one honest side for the batches of all lives. The provers of batches after a link are provers of the protocol without links (Face/CompilerLinkService), so
the current link's randomness may stand beside that of the commitments: Honest.lives. Its Honest.Form follows from Honest.Form and Honest.FormLinks. It speaks of batches
only: the links themselves, what Honest.Small says of batches after a link (FormLinks.after) and that the setup's salts are apart from the later provers (FormLinks.saltsBefore) are not in it.
-/
import Face.HidesLinks

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)
  (later : LinkStrategies protocol Secrets Tape)

/-- The types of a service whose randomness holds the current link's, if there is one. -/
abbrev livesTypes : ServiceTypes := { T with Randomness := Option later.Fresh × T.Randomness }

/-- **The honest side in lives.** It starts without a link; the commitments don't read the link; a batch after a link is proved by the later provers. If no link is allowed, by the first. -/
def _root_.FlashProve.Compiler.Honest.lives (links : ℕ) : Honest (T := livesTypes later) protocol Secrets Tape Report :=
  { honest with
    committers := fun mode secrets both => honest.committers mode secrets both.2
    strategy := fun mode secrets both tape requests =>
      match both.1 with
      | some fresh => if 1 ≤ links then later.strategy mode secrets both.2 fresh tape requests else honest.strategy mode secrets both.2 tape requests
      | none => honest.strategy mode secrets both.2 tape requests
    sample := honest.sample.bind fun randomness => .done (none, randomness) }

theorem lawOf_lives (links : ℕ) : lawOf (honest.lives later links).sample = (lawOf honest.sample).map fun randomness => (none, randomness) := by
  show (honest.sample.bind fun randomness => RandomizedOracleAlgorithm.done ((none : Option later.Fresh), randomness)).run _ = (honest.sample.run _).map _
  generalize honest.sample = a
  induction a with
  | done a => exact (PMF.pure_map _ _).symm
  | query x k ih => exact ih _
  | sample b k ih =>
    simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run, PMF.map_bind]
    exact congrArg _ (funext ih)

theorem quiet_then {α β : Type} (f : α → β) : ∀ a : RandomizedOracleAlgorithm α, a.QueryBound 0 → (a.bind fun x => .done (f x)).QueryBound 0
  | .done _, _ => trivial
  | .query _ _, h => h.elim
  | .sample _ k, h => fun d => quiet_then f (k d) (h d)

theorem mem_lives {links : ℕ} {both : Option later.Fresh × T.Randomness} (mem : both ∈ (lawOf (honest.lives later links).sample).support) :
    both.1 = none ∧ both.2 ∈ (lawOf honest.sample).support := by
  rw [lawOf_lives, PMF.support_map] at mem
  obtain ⟨r, mem, rfl⟩ := mem
  exact ⟨rfl, mem⟩

/-- **Its form.** -/
theorem form_lives {admits sizes} {links : ℕ} (form : honest.Form admits sizes) (formLinks : honest.FormLinks later links admits sizes) :
    (honest.lives later links).Form admits sizes where
  draws := ⟨quiet_then _ _ form.draws.1, form.draws.2⟩
  oneRelease mode secrets both := form.oneRelease mode secrets both.2
  slots := form.slots
  offline secrets string coins starts both mem := form.offline secrets string coins starts both.2 (mem_lives honest later mem).2
  online := by
    rintro ⟨secrets, string, batch, coins, life, randomness⟩ runs tape mem
    obtain ⟨rfl, inside⟩ := mem_lives honest later runs.2.2.1
    exact form.online ⟨secrets, string, batch, coins, randomness⟩ ⟨runs.1, runs.2.1, inside, runs.2.2.2⟩ tape mem
  saltsOffline secrets string coins i replace resalts := by
    have fresh := form.saltsOffline secrets string coins i replace resalts
    unfold FreshIn at fresh ⊢
    rw [lawOf_lives, PMF.map_comp, PMF.bind_map]
    exact fresh
  saltsOnline mode secrets both requests length replace resalts := by
    obtain ⟨life, randomness⟩ := both
    cases life with
    | none => exact form.saltsOnline mode secrets randomness requests length replace resalts
    | some fresh =>
      by_cases one : 1 ≤ links
      · have back : ∀ (replace' : Bytes → (later.after mode).Prover → (later.after mode).Prover), Protocol.Prover.Resalts length replace' →
            (∀ salt (p : (protocol mode).Prover), let q := replace' salt ⟨p.copy, p.free, p.seat, p.attempts⟩
              (⟨q.copy, q.free, q.seat, q.attempts⟩ : (protocol mode).Prover) = replace salt p) →
            FreshIn (lawOf (honest.seededTape mode)) (fun tape => (later.strategy mode secrets randomness fresh tape requests, honest.slot tape)) length
              fun salt both => (replace salt both.1, both.2) := fun replace' resalts' same => by
          have fresh' := (formLinks.after 1 ⟨le_rfl, one⟩).saltsOnline mode secrets (randomness, fresh) requests length replace' resalts'
          unfold FreshIn at fresh' ⊢
          have := congrArg (PMF.map fun both : (later.after mode).Prover × (ℕ → ℕ) =>
            ((⟨both.1.copy, both.1.free, both.1.seat, both.1.attempts⟩ : (protocol mode).Prover), both.2)) fresh'
          rw [PMF.map_comp, PMF.map_bind] at this
          refine this.trans (congrArg _ (funext fun tape => ?_))
          rw [PMF.map_comp]
          exact congrArg (PMF.map · _) (funext fun salt => Prod.ext (same salt _) rfl)
        have goal : FreshIn (lawOf (honest.seededTape mode)) (fun tape => (later.strategy mode secrets randomness fresh tape requests, honest.slot tape)) length
            fun salt both => (replace salt both.1, both.2) := by
          cases resalts with
          | seat slot inside _ change mem => exact back _ (Protocol.Prover.Resalts.seat (protocol := later.after mode) slot inside _ change mem) fun _ _ => rfl
          | proof oracle place => exact back _ (Protocol.Prover.Resalts.proof (protocol := later.after mode) oracle place) fun _ _ => rfl
        simpa only [Honest.lives, one, if_true] using goal
      · simpa only [Honest.lives, one, if_false] using form.saltsOnline mode secrets randomness requests length replace resalts

end FlashProve.Compiler.Twin2
