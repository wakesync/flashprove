-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkSeals.lean: the service's side with links at the compiler's linking service (Face/HidesLinks). A link is written as the whole release after the link, kept (wholeLink); the service
that keeps its current release, over the honest side in lives (Hide/Twin2/LivesL), shows what Honest.linkingService shows. So the drafted world of the cut maker in lives, with these links,
has on every event at most the probability of the linking service within its budget, at prescribed hash values, plus sealError.
It says nothing on how often the cut aborts, nor of what links show. About definitions, not programs.
-/
import Hide.Twin2.SealsL
import Hide.Twin2.LivesL
import Hide.Twin2.SealLaws

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin HashCore.Hide.Twin2

/-! ## 1. A wrapped world on a table -/

section lazy
variable {I : Interface} {LinkFile : Type}

theorem tabled_then {A B : Type} (x : RandomizedOracleAlgorithm A) (f : A → B) (t : Table) : tabled (x >>= fun a => pure (f a)) t = (tabled x t).map fun z => (f z.1, z.2) := by
  show tabled (x.bind fun a => .done (f a)) t = _
  rw [tabled_bind, ← PMF.bind_pure_comp]
  rfl

theorem lazy_pair {A A' B B' E : Type} (x : RandomizedOracleAlgorithm (A × A')) (t : Table) (f : A × A' → B × B') (h : B × B' × Table → E) (g : A × A' × Table → E)
    (e : ∀ a t', h ((f a).1, (f a).2, t') = g (a.1, a.2, t')) :
    ((tabled x t).map fun z => (z.1.1, z.1.2, z.2)).map g = ((tabled (x >>= fun a => pure (f a)) t).map fun z => (z.1.1, z.1.2, z.2)).map h := by
  rw [tabled_then, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun z => (e z.1 z.2).symm)

theorem lazy_pure {B B' E : Type} (b : B × B') (t : Table) (h : B × B' × Table → E) :
    ((tabled (pure b : RandomizedOracleAlgorithm (B × B')) t).map fun z => (z.1.1, z.1.2, z.2)).map h = PMF.pure (h (b.1, b.2, t)) := by
  show ((PMF.pure (b, t)).map _).map _ = _
  rw [PMF.pure_map, PMF.pure_map]

/-- A link's program on the table. -/
def lazyLink (W : World RandomizedOracleAlgorithm I) (link : W.State → ℕ → RandomizedOracleAlgorithm (LinkFile × W.State)) (s : W.State × Table) (number : ℕ) :
    PMF (LinkFile × W.State × Table) := (tabled (link s.1 number) s.2).map fun z => (z.1.1, z.1.2, z.2)

/-- Wrapped and run on a table, or run on a table and wrapped. -/
theorem lazy_withLinks (W : World RandomizedOracleAlgorithm I) (link : W.State → ℕ → RandomizedOracleAlgorithm (LinkFile × W.State)) (budget : LinkBudget) (T₀ : Table)
    (scheduler adversary) (count : ℕ) :
    ((W.withLinks link budget).lazy T₀).experiment scheduler adversary count =
      ((W.lazy T₀).withLinks (lazyLink W link) budget).experiment scheduler adversary count := by
  refine FlashProve.Grading.experiment_along ((W.lazy T₀).withLinks (lazyLink W link) budget)
    ((W.withLinks link budget).lazy T₀) (fun s => (s.1.1, s.1.2, s.2)) ?_ ?_ (fun _ => rfl) ?_ scheduler ?_ adversary count
  · refine (pmf_then _ _).trans ?_
    show ((tabled W.start T₀).map _).map _ = ((tabled (W.start >>= fun a => pure (a.1, a.2.1, ([] : List Served), a.2.2)) T₀).map _).map _
    rw [tabled_then, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  · rintro ⟨⟨turns, s⟩, t⟩ x
    refine (pmf_then _ _).trans ?_
    exact lazy_pair (W.query s x) t _ _ _ fun _ _ => rfl
  · rintro ⟨⟨turns, s⟩, t⟩ i ask
    show _ = ((tabled ((W.withLinks link budget).part (turns, s) i ask) t).map _).map _
    cases c : batchAt turns i with
    | none =>
      rw [withLinks_part_none (W.lazy T₀) (lazyLink W link) budget (turns, s, t) c, withLinks_part_none W link budget (turns, s) c]
      refine Eq.trans ?_ (lazy_pure _ t _).symm
      rfl
    | some batch =>
      rw [law_part (W.lazy T₀) (lazyLink W link) budget (turns, s, t) c, withLinks_part W link budget (turns, s) c]
      exact lazy_pair (W.part s batch ask) t _ _ _ fun _ _ => rfl
  · rintro - ⟨move, members⟩ - ⟨⟨turns, s⟩, t⟩
    show _ = ((tabled ((W.withLinks link budget).batch (turns, s) ⟨move, members⟩) t).map _).map _
    by_cases allowed : budget.Allows turns move
    · cases move with
      | none =>
        rw [law_link (W.lazy T₀) (lazyLink W link) budget (turns, s, t) members allowed, withLinks_link W link budget (turns, s) members allowed]
        exact lazy_pair (link s _) t _ _ _ fun _ _ => rfl
      | some mode =>
        rw [law_batch (W.lazy T₀) (lazyLink W link) budget (turns, s, t) members allowed, withLinks_batch W link budget (turns, s) members allowed]
        exact lazy_pair (W.batch s _) t _ _ _ fun _ _ => rfl
    · rw [withLinks_refused (W.lazy T₀) (lazyLink W link) budget (turns, s, t) members allowed, withLinks_refused W link budget (turns, s) members allowed]
      refine Eq.trans ?_ (lazy_pure _ t _).symm
      rfl

/-- The real world of a linking service at prescribed values. -/
theorem linking_values (service : LinkingService I LinkFile) (budget : LinkBudget) (T₀ : Table) (scheduler adversary) (count : ℕ) :
    ProbWithValues T₀ ((service.within budget).world.experiment scheduler adversary count) =
      eventProbability (((service.toService.world.lazy T₀).withLinks (lazyLink service.toService.world service.link) budget).experiment scheduler adversary count) := by
  rw [service_withLinks, AtStart.values_lrun, lazy_experiment (W := service.toService.world.withLinks service.link budget) (fun _ => rfl), lazy_withLinks]
  rfl

end lazy

/-! ## 2. The link as a whole release -/

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)
  (later : LinkStrategies protocol Secrets Tape) (secrets : Secrets)

/-- **A link**: its randomness, then the release after the link, which is kept. -/
def wholeLink : LinkProgram (livesTypes later) (List ProofFiles) := fun state number =>
  later.draw.bind fun fresh => (keepAt (honest.afterLink later number fresh) honest.first secrets state.2.2).asExperimentStep.bind fun kept =>
    .done ((published (protocol honest.first).model.copies kept).2, kept, some fresh, state.2.2)

theorem quiet_leaf {α β : Type} {f : α → RandomizedOracleAlgorithm β} : ∀ a : RandomizedOracleAlgorithm α, (a.bind f).QueryBound 0 → ∃ x, (f x).QueryBound 0
  | .done x, h => ⟨x, h⟩
  | .query _ _, h => h.elim
  | .sample _ k, h => quiet_leaf (k 0) (h 0)

theorem quiet_head {α β : Type} {f : α → RandomizedOracleAlgorithm β} : ∀ a : RandomizedOracleAlgorithm α, (a.bind f).QueryBound 0 → a.QueryBound 0
  | .done _, _ => trivial
  | .query _ _, h => h.elim
  | .sample _ k, h => fun d => quiet_head (k d) (h d)

theorem always_then {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → RandomizedOracleAlgorithm β} (k : ∀ a, P a → (f a).Always Q) :
    ∀ x : RandomizedOracleAlgorithm α, x.Always P → (x.bind f).Always Q
  | .done _, h => k _ h
  | .query _ n, h => fun d => always_then k (n d) (h d)
  | .sample _ n, h => fun d => always_then k (n d) (h d)

/-- Of what is kept only the release's questions can hold a salt. -/
theorem touches_keep {Weights : Type} (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) {c : ℕ}
    (bound : (protocol.release committers).asExperimentStep.QueryBound c) : Touches (keep protocol committers).asExperimentStep c := by
  unfold keep
  rw [step_bind]
  refine Touches.bind (c' := 0) (P := fun _ => True) (fun both _ => Touches.of_asksOnly (Calm.asksOnly (Q := fun _ => True) ?_)) (Touches.of_queryBound bound) (calm_any _).always
  refine (Calm.mapM (Q := fun _ => True) fun piece _ => (Calm.hash (sealKey_other (by decide) (by decide) piece)).imp fun _ _ => trivial).bind fun string _ => ?_
  exact Calm.bind (Q := fun _ => True) ((Calm.mapM (Q := fun _ => True) fun file _ => (Calm.hash (sealKey_other (by decide) (by decide) file)).imp fun _ _ => trivial).bind
    fun _ _ => Calm.pure trivial) fun hashes _ => Calm.pure trivial

theorem wholeLink_fits {admits sizes} {links : ℕ} (formLinks : honest.FormLinks later links admits sizes) {string : List Bytes} (starts : honest.Starts secrets string) :
    LinksFit (wholeLink honest later secrets) (fun state => state.2.2 ∈ (lawOf honest.sample).support) links sizes.start := by
  intro state number good one le
  have form := formLinks.after number ⟨one, le⟩
  have quiet : later.draw.QueryBound 0 := by
    obtain ⟨x, h⟩ := quiet_leaf honest.sample form.draws.1
    exact quiet_head _ h
  refine ⟨?_, always_then (P := fun _ => True) (fun fresh _ => always_then (fun kept quiet => by exact ⟨quiet, good⟩) _ (quiet_keep _ _).always) _
    (Always.imp (fun _ _ => trivial) (always_support _ quiet))⟩
  have := Touches.bind (c' := sizes.start) (f := fun fresh => (keepAt (honest.afterLink later number fresh) honest.first secrets state.2.2).asExperimentStep.bind fun kept =>
      RandomizedOracleAlgorithm.done ((published (protocol honest.first).model.copies kept).2, kept, some fresh, state.2.2))
    (P := fun fresh => fresh ∈ (lawOf later.draw).support) (fun fresh mem => ?_) (Touches.of_queryBound quiet) (always_support _ quiet)
  · rwa [Nat.zero_add] at this
  · have both : (state.2.2, fresh) ∈ (lawOf (honest.atLink later number).sample).support := by
      show _ ∈ (lawOf (honest.sample.bind fun r => later.draw.bind fun f => .done (r, f))).support
      simp only [lawOf_bind, PMF.mem_support_bind_iff]
      exact ⟨_, good, _, mem, by simp [lawOf, RandomizedOracleAlgorithm.run]⟩
    have bound := (form.offline secrets string (fun _ => ⟨default, default, default⟩) starts _ both).1
    exact Touches.bind (c' := 0) (P := fun _ => True) (fun _ _ => by trivial) (touches_keep _ _ (queryBound_head _ _ _ bound)) (calm_any _).always

/-! ## 3. The linking service that keeps its release -/

/-- A batch from what is kept reads nothing of the one-time proofs. -/
theorem proveFrom_after (mode : T.Mode) (kept : Kept) (prover : (protocol mode).Prover) (name : ℕ → Bytes) :
    proveFrom (later.after mode) kept ⟨prover.copy, prover.free, prover.seat, prover.attempts⟩ name = proveFrom (protocol mode) kept prover name := by
  have names : copyNames (later.after mode) = copyNames (protocol mode) := by
    simp only [copyNames, LinkStrategies.after, Protocol.via, Committed.via, Option.map_map]
    rfl
  have guard : (later.after mode).safeguard.isSome = (protocol mode).safeguard.isSome := by
    simp only [LinkStrategies.after, Protocol.via, Option.isSome_map]
  simp only [proveFrom, writeBatchFrom, writeRest, Protocol.seals, names, guard]

variable (links : ℕ)

/-- keptService in lives, with wholeLink. -/
def keptLinking : LinkingService (proofsOnly T.Mode (List ProofFiles) Report) (List ProofFiles) :=
  { keptService (honest.lives later links) secrets with
    link := fun state number => (wholeLink honest later secrets (state.1, state.2.1) number).bind fun made => .done (made.1, made.2.1, made.2.2, state.2.2) }

/-- What is kept is the release of the current life. -/
def KeptNow (h : Hash) (turns : List Served) (kept : Kept) (both : Option later.Fresh × T.Randomness) : Prop :=
  match both.1 with
  | none => kept = (keepAt honest honest.first secrets both.2).evaluate h
  | some fresh => 1 ≤ turns.count .link ∧ turns.count .link ≤ links ∧
    kept = (keepAt (honest.afterLink later (turns.count .link) fresh) honest.first secrets both.2).evaluate h

theorem run_bind' {α β : Type} (h : Hash) (a : RandomizedOracleAlgorithm α) (f : α → RandomizedOracleAlgorithm β) : (a.bind f).run h = (a.run h).bind fun x => (f x).run h :=
  FlashProve.Compiler.Twin2.run_bind h f a

theorem run_done {α : Type} (h : Hash) (a : α) : (RandomizedOracleAlgorithm.done a).run h = PMF.pure a := rfl

theorem kept_state (h : Hash) (state : (keptLinking honest later secrets links).State) (mode requests) :
    ∀ r ∈ (((keptLinking honest later secrets links).batch state mode requests).run h).support, r.2.2.1 = state.1 ∧ r.2.2.2.1 = state.2.1 := by
  obtain ⟨kept, both, bitChecks⟩ := state
  intro r mem
  simp only [keptLinking, keptService, FlashProve.Compiler.Twin2.run_bind, step_run, PMF.pure_bind, run_pure] at mem
  obtain ⟨tape, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
  rw [PMF.support_pure, Set.mem_singleton_iff] at mem
  subst mem
  exact ⟨rfl, rfl⟩

theorem batch_run {admits sizes} (small : honest.Small admits sizes) (formLinks : honest.FormLinks later links admits sizes) (h : Hash) (turns : List Served) (kept : Kept)
    (life : Option later.Fresh) (randomness : T.Randomness) (bitChecks) (inv : KeptNow honest later secrets links h turns kept (life, randomness)) (mode requests) :
    ((honest.linkingService later secrets).batch (life.map (turns.count .link, ·), randomness, bitChecks) mode requests).run h =
      (((keptLinking honest later secrets links).batch (kept, (life, randomness), bitChecks) mode requests).run h).map fun r =>
        (r.1, r.2.1, life.map (turns.count .link, ·), randomness, r.2.2.2.2) := by
  cases life with
  | none =>
    simp only [KeptNow] at inv
    simp only [Honest.linkingService, Service.linking, keptLinking, Option.map_none, Option.elim, run_bind', run_done, Honest.service, keptService,
      FlashProve.Compiler.Twin2.run_bind, step_run, PMF.pure_bind, run_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    congr 1; funext tape
    rw [inv, ← keepAt_first honest small mode, Strategies.prove, prove_evaluate]
    rfl
  | some fresh =>
    obtain ⟨one, le, inv⟩ := inv
    have same : keepAt (honest.afterLink later (turns.count .link) fresh) mode secrets randomness =
        keepAt (honest.afterLink later (turns.count .link) fresh) honest.first secrets randomness :=
      congrArg (fun both : Σ protocol : Protocol T.Weights Safeguard Verdict, protocol.Committers => keep both.1 both.2)
        ((formLinks.after _ ⟨one, le⟩).oneRelease mode secrets (randomness, fresh))
    have allowed : 1 ≤ links := one.trans le
    simp only [Honest.linkingService, Service.linking, keptLinking, Option.map_some, Option.elim, run_bind', run_done, Honest.service, keptService,
      FlashProve.Compiler.Twin2.run_bind, step_run, PMF.pure_bind, run_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    congr 1; funext tape
    have files : ((honest.afterLink later (turns.count .link) fresh).prove mode secrets randomness tape (requests.map fun request => (request.prompt, request.output))
        fun _ => littleEndian 32 0).evaluate h = (proveFrom (protocol mode) kept ((honest.lives later links).strategy mode secrets (some fresh, randomness) tape
          (requests.map fun request => (request.prompt, request.output))) fun _ => littleEndian 32 0).evaluate h := by
      simp only at inv
      rw [inv, ← same, Strategies.prove, prove_evaluate]
      simp only [Honest.lives, allowed, if_true]
      exact congrArg (·.evaluate h) (proveFrom_after later mode _ _ _)
    rw [files]
    rfl

theorem link_run (h : Hash) (current) (kept : Kept) (life : Option later.Fresh) (randomness : T.Randomness) (bitChecks) (number : ℕ) :
    ((honest.linkingService later secrets).link (current, randomness, bitChecks) number).run h =
      (((keptLinking honest later secrets links).link (kept, (life, randomness), bitChecks) number).run h).map fun r =>
        (r.1, r.2.2.1.1.map (number, ·), r.2.2.1.2, r.2.2.2) := by
  simp only [Honest.linkingService, Service.linking, keptLinking, wholeLink, run_bind', run_done, FlashProve.Compiler.Twin2.run_bind, step_run, PMF.pure_bind, run_pure,
    PMF.map_bind, PMF.pure_map, PMF.bind_bind]
  congr 1; funext fresh
  simp only [Strategies.release, keepAt, keep, evaluate_bind, evaluate_pure, published, bare]
  rfl

theorem link_state (h : Hash) (kept : Kept) (both : Option later.Fresh × T.Randomness) (bitChecks) (number : ℕ) :
    ∀ r ∈ (((keptLinking honest later secrets links).link (kept, both, bitChecks) number).run h).support, ∃ fresh, r.2.2.1 = (some fresh, both.2) ∧
      r.2.1 = (keepAt (honest.afterLink later number fresh) honest.first secrets both.2).evaluate h := by
  intro r mem
  simp only [keptLinking, wholeLink, run_bind', run_done, step_run, PMF.pure_bind, PMF.bind_bind] at mem
  obtain ⟨fresh, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
  rw [PMF.support_pure, Set.mem_singleton_iff] at mem
  subst mem
  exact ⟨fresh, rfl, rfl⟩

theorem keptNow_turn {h : Hash} {turns : List Served} {kept both} (inv : KeptNow honest later secrets links h turns kept both) {turn : Served} (ne : turn ≠ .link) :
    KeptNow honest later secrets links h (turns ++ [turn]) kept both := by
  have : (turns ++ [turn]).count .link = turns.count .link := by simp [List.count_append, ne]
  simpa only [KeptNow, this] using inv

/-- **Under every hash function the two linking services show the same.** -/
theorem linking_run {admits sizes} (budget : LinkBudget) (small : honest.Small admits sizes) (formLinks : honest.FormLinks later budget.links admits sizes) (h : Hash)
    (scheduler adversary) (count : ℕ) :
    (((honest.linkingService later secrets).within budget).world.experiment scheduler adversary count).run h =
      (((keptLinking honest later secrets budget.links).within budget).world.experiment scheduler adversary count).run h := by
  refine experiment_run h ((honest.linkingService later secrets).within budget) ((keptLinking honest later secrets budget.links).within budget)
    (fun t => (t.1, t.2.2.1.1.map (t.1.count .link, ·), t.2.2.1.2, t.2.2.2))
    (fun t => KeptNow honest later secrets budget.links h t.1 t.2.1 t.2.2.1) ?_ ?_ ?_ ?_ ?_ ?_ scheduler adversary count
  · simp only [LinkingService.within, Honest.linkingService, Service.linking, keptLinking, Honest.lives, Honest.service, keptService, run_bind', run_done,
      FlashProve.Compiler.Twin2.run_bind, step_run, PMF.pure_bind, run_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    congr 1; funext randomness
    simp only [Strategies.release, keepAt, keep, evaluate_bind, evaluate_pure, published, bare]
    rfl
  · intro r mem
    simp only [LinkingService.within, keptLinking, Honest.lives, keptService, run_bind', run_done, FlashProve.Compiler.Twin2.run_bind, step_run, PMF.pure_bind, run_pure,
      PMF.bind_bind] at mem
    obtain ⟨randomness, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
    rw [PMF.support_pure, Set.mem_singleton_iff] at mem
    subst mem
    rfl
  · rintro ⟨turns, kept, ⟨life, randomness⟩, bitChecks⟩ inv move requests
    by_cases allowed : budget.Allows turns move
    · cases move with
      | none =>
        simp only [LinkingService.within, allowed, if_true, FlashProve.Compiler.Twin2.run_bind, run_pure, PMF.map_bind, PMF.pure_map]
        erw [link_run honest later secrets budget.links h _ kept life randomness bitChecks, PMF.bind_map]
        refine congrArg _ (funext fun r => ?_)
        simp [List.count_append]
        rfl
      | some mode =>
        simp only [LinkingService.within, allowed, if_true, FlashProve.Compiler.Twin2.run_bind, run_pure, PMF.map_bind, PMF.pure_map]
        erw [batch_run honest later secrets budget.links small formLinks h turns kept life randomness bitChecks inv, PMF.bind_map]
        refine bind_same_on fun r mem => ?_
        obtain ⟨file, package, kept', both', bitChecks'⟩ := r
        obtain ⟨-, e⟩ := kept_state honest later secrets budget.links h _ mode requests _ mem
        simp only at e
        subst e
        simp [List.count_append]
        rfl
    · simp only [LinkingService.within, allowed, if_false, run_pure, PMF.pure_map]
      simp [List.count_append]
  · rintro ⟨turns, kept, ⟨life, randomness⟩, bitChecks⟩ inv move requests r mem
    by_cases allowed : budget.Allows turns move
    · cases move with
      | none =>
        simp only [LinkingService.within, allowed, if_true, FlashProve.Compiler.Twin2.run_bind, run_pure] at mem
        obtain ⟨x, hx, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
        rw [PMF.support_pure, Set.mem_singleton_iff] at mem
        subst mem
        obtain ⟨fresh, e, e'⟩ := link_state honest later secrets budget.links h kept (life, randomness) bitChecks _ x hx
        have c : (turns ++ [Served.link]).count .link = turns.count .link + 1 := by simp [List.count_append]
        have lt : turns.count .link < budget.links := allowed
        simp only [KeptNow, e, c]
        exact ⟨by omega, lt, e'⟩
      | some mode =>
        simp only [LinkingService.within, allowed, if_true, FlashProve.Compiler.Twin2.run_bind, run_pure] at mem
        obtain ⟨x, hx, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
        rw [PMF.support_pure, Set.mem_singleton_iff] at mem
        subst mem
        obtain ⟨e, e'⟩ := kept_state honest later secrets budget.links h _ mode requests x hx
        simp only [e, e']
        exact keptNow_turn honest later secrets budget.links inv (by simp)
    · simp only [LinkingService.within, allowed, if_false, run_pure, PMF.support_pure] at mem
      subst mem
      exact keptNow_turn honest later secrets budget.links inv (by simp)
  · rintro ⟨turns, kept, ⟨life, randomness⟩, bitChecks⟩ inv i ask
    simp only [LinkingService.within]
    cases batchAt turns i with
    | none => simp only [Option.elim, run_pure, PMF.pure_map]
    | some batch =>
      simp only [Option.elim, Honest.linkingService, Service.linking, keptLinking, Honest.service, keptService, run_bind', run_done, FlashProve.Compiler.Twin2.run_bind,
        run_pure, PMF.pure_bind, PMF.pure_map]
  · rintro ⟨turns, kept, ⟨life, randomness⟩, bitChecks⟩ inv i ask r mem
    simp only [LinkingService.within] at mem
    cases c : batchAt turns i with
    | none =>
      rw [c] at mem
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 mem
      exact inv
    | some batch =>
      rw [c] at mem
      simp only [Option.elim, keptLinking, keptService, FlashProve.Compiler.Twin2.run_bind, run_pure, PMF.pure_bind, PMF.support_pure] at mem
      subst mem
      exact inv

theorem lazyLink_eq : lazyLink (keptLinking honest later secrets links).toService.world (keptLinking honest later secrets links).link =
    realLink (Report := Report) (wholeLink honest later secrets) := by
  funext t number
  show (tabled (RandomizedOracleAlgorithm.bind _ _) t.2).map _ = _
  rw [tabled_bind, PMF.map_bind, realLink, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun z => PMF.pure_map _ _)

/-- The linking service at prescribed values is the kept service in lives on a table, wrapped with wholeLink. -/
theorem linking_kept {admits sizes} (budget : LinkBudget) (small : honest.Small admits sizes) (formLinks : honest.FormLinks later budget.links admits sizes) (values : Table)
    (scheduler adversary) (count : ℕ) :
    ProbWithValues values (((honest.linkingService later secrets).within budget).world.experiment scheduler adversary count) =
      eventProbability ((((keptService (honest.lives later budget.links) secrets).world.lazy values).withLinks (realLink (wholeLink honest later secrets)) budget).experiment
        scheduler adversary count) := by
  have := linking_values (keptLinking honest later secrets budget.links) budget values scheduler adversary count
  rw [lazyLink_eq honest later secrets budget.links] at this
  refine Eq.trans ?_ this
  funext event
  simp only [ProbWithValues, linking_run honest later secrets budget small formLinks]

/-- **The hop on seals, with links, at the letters of the compiler's theorem**: valid secrets, any prescribed values that hold at most n salts (small_string: none at the values of a string). The
string is not tied to the values: it only serves the bound on the release's questions. The setup and each link count as a release. -/
theorem cut_le_linking {sizes : ProverSizes} (limits : Limits T.Mode) (budget : LinkBudget) (form : honest.Form limits.admits sizes)
    (formLinks : honest.FormLinks later budget.links limits.admits sizes)
    (bitChecks : limits.parts = 0 ∨ (protocol honest.first).safeguard.isSome)
    (valid : honest.Valid secrets) {string : List Bytes} (pieces : Coins (protocol honest.first).randomString.length string) (values : Table) (n : ℕ)
    (few : HashCore.ZK.Small sealKey values n) (run : Run ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)) limits.withLinks)
    (event : Set (ServiceView ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)))) :
    massOn (((draftedA (tailer (honest.lives later budget.links)) (serviceCut (honest.lives later budget.links) secrets sizes.batch) values (fun mode => (protocol mode).slots)
        (protocol honest.first).slots).withLinks (draftedLink (wholeLink honest later secrets)) budget).experiment run.scheduler run.adversary run.batchCount).run event ≤
      ProbWithValues values (((honest.linkingService later secrets).within budget).world.experiment run.scheduler run.adversary run.batchCount) event +
        sealError limits.batches sizes.slots (n + (limits.queries + (budget.links + 1) * sizes.start + limits.batches * sizes.batch)) := by
  have h := cut_le_links (honest.lives later budget.links) (wholeLink honest later secrets) secrets values budget limits (form_lives honest later form formLinks) bitChecks
    sizes.start sizes.start
    (fun both mem => (form.offline secrets string (fun _ => ⟨default, default, default⟩) ⟨.inl valid, pieces⟩ both.2 (mem_lives honest later mem).2).1)
    _ (wholeLink_fits honest later secrets formLinks ⟨.inl valid, pieces⟩)
    (fun both mem => Always.imp (fun _ _ => (mem_lives honest later mem).2) (calm_any _).always) n few run event
  rw [linking_kept honest later secrets budget form.toSmall formLinks,
    show limits.queries + (budget.links + 1) * sizes.start = limits.queries + sizes.start + budget.links * sizes.start by ring]
  exact h

/-- The values of a string hold no salt. -/
theorem small_string (names string : List Bytes) : HashCore.ZK.Small sealKey (stringValues names string) 0 := by
  have := small_values names string []
  simpa [List.lookup] using this

end FlashProve.Compiler.Twin2.Seals
