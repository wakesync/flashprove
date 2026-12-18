-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WholeBridge.lean: several services with links in one view, read as one argument of the primitive. After KL/LinkBridge. -/
import KL.LinkTop
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open CommitAndProve Function
namespace VerifiableInference.WithLinks
variable {Ix X W PP IVK ISK Pf K : Type}
/-- **Order and quota, kit by kit**: InTurn, among the sessions of the instance's kit. -/
def InTurns (kit : X → K) (copy : X → ℕ) (budget : K → LinkBudget) (sessions : List (X × Pf)) (x : X) : Prop := InTurn copy (budget (kit x)) (sessions.filter (kit ·.1 = kit x)) x
/-- IsZKCPArgUnderQuota, with an order and a quota for each kit. -/
structure IsZKCPArgUnderQuotas (R : IndexedRelation Ix X W PP) (A : Argument 256 Ix X W IVK ISK Pf) (E : Extractor 256 Ix X W IVK Pf) (S : CommitAndProve.Simulator 256 PP IVK X Pf) (kit : X → K) (copy : X → ℕ) (budget : K → LinkBudget)
    (α : ℝ≥0∞) (ε ζ : ℕ → ℕ → ℝ≥0∞) : Prop where
  completeness : HasCompletenessError R A α
  indexBinding : HasIndexBindingWith R A E ε
  indexPrivacy : ∀ (i : Ix) (Z : ViewEnv 256 IVK X W Pf), Z.IsValid R i → (∀ v x w, Z v = some (x, w) → InTurns kit copy budget v.sessions x) → PrivacyFor R A S ζ i Z

/-- How turns of a service are read as sessions: one request a batch. -/
structure Desk (J : Interface) (K X Pf : Type) where
  link : K → J.Mode
  linkOf : J.Mode → Option K
  kit : X → K
  copy : X → ℕ
  mode : X → J.Mode
  request : X → ClientRequest
  id : Commitment → J.Published → Commitment
  proof : J.Published → X → J.BatchFile → Option J.Package → Pf
  back : (K → ℕ) → Option ClientRequest → X
namespace Desk
variable {J : Interface} {Now Later : Type} (D : Desk J K X Pf)
/-- **The simulator**: that of the service. It makes a link when an instance names a later copy of its kit, and is told the same at all links and at all batches. -/
def simulator (sim : ServiceSimulator J Now Later) (links : ℕ) (atLink atBatch : Now) : CommitAndProve.Simulator 256 Unit Commitment X Pf where
  St := J.Published × (K → ℕ) × sim.State
  init _ proofs := (sim.start (proofs + links)).map fun started => (D.id started.1 started.2.1, started.2.1, 0, started.2.2)
  answer s input := (sim.query s.2.2 input).map fun out => (out.1, s.1, s.2.1, out.2)
  prove s x := (if s.2.1 (D.kit x) < D.copy x then (sim.batch s.2.2 (D.link (D.kit x)) [] atLink).map (·.2.2) else PMF.pure s.2.2).bind fun state =>
    (sim.batch state (D.mode x) [D.request x] atBatch).map fun made => (D.proof s.1 x made.1 (some (made.2.1 0)), s.1, update s.2.1 (D.kit x) (D.copy x), made.2.2)

abbrev bump (j : K → ℕ) (k : K) : K → ℕ := update j k (j k + 1)
abbrev batch (x : X) : Batch J.Mode := ⟨D.mode x, [(D.request x, true)]⟩
def seen (pub : J.Published) (j : K → ℕ) (shown : Shown J) : X × Pf := let x := D.back j (shown.2.2.head?.map (·.1)); (x, D.proof pub x shown.2.1 (shown.2.2.head?.map (·.2)))
def adversary (pub : J.Published) : AdvVerifier 256 X Pf → ℕ → (K → ℕ) → Adversary J
  | .halt, _, _ => .stop
  | .query input next, n, j => .query input fun answer => adversary pub (next answer) n j
  | .sample bound next, n, j => .sample bound fun draw => adversary pub (next draw) n j
  | .request _, 0, _ => .stop
  | .request next, n + 1, j => .nextBatch fun shown => (D.linkOf shown.1).elim (adversary pub (next (D.seen pub j shown).1 (D.seen pub j shown).2) n j)
      fun k => .nextBatch fun shown => adversary pub (next (D.seen pub (bump j k) shown).1 (D.seen pub (bump j k) shown).2) n (bump j k)
def tally (view : ServiceView J) : (K → ℕ) × List (X × Pf) :=
  view.batches.foldl (fun sum shown => (D.linkOf shown.1).elim (sum.1, sum.2 ++ [D.seen view.published sum.1 shown]) fun k => (bump sum.1 k, sum.2)) (0, [])
def view (view : ServiceView J) : CommitAndProve.View 256 Commitment X Pf := ⟨D.id view.commitment view.published, (D.tally view).2, view.queryLog, view.randomSamples⟩
def scheduler (Z : ViewEnv 256 Commitment X Unit Pf) (v : ServiceView J) : Option (Batch J.Mode) :=
  (Z (D.view v)).map fun xw => if (D.tally v).1 (D.kit xw.1) < D.copy xw.1 then ⟨D.link (D.kit xw.1), []⟩ else D.batch xw.1
theorem bounded (pub) : ∀ (V : AdvVerifier 256 X Pf) (n j) (q q' p k : ℕ), V.QueryBound q → q ≤ q' → (D.adversary pub V n j).Bounded q' p k
  | .halt, _, _, _, _, _, _, _, _ => by rw [adversary]; trivial
  | .query _ _, _, _, 0, _, _, _, h, _ => h.elim
  | .query _ next, n, j, q + 1, q', p, k, h, le => by rw [adversary]; exact ⟨by omega, fun answer => bounded pub (next answer) n j q _ p k (h answer) (by omega)⟩
  | .sample _ next, n, j, q, _, p, k, h, le => by rw [adversary]; exact fun draw => bounded pub (next draw) n j q _ p k (by cases q <;> exact h draw) le
  | .request _, 0, _, _, _, _, _, _, _ => by rw [adversary]; trivial
  | .request next, n + 1, j, q, _, p, k, h, le => by
    rw [adversary]; intro shown; dsimp only
    cases D.linkOf shown.1
    exacts [bounded pub (next _ _) n _ q _ p _ (by cases q <;> exact h _ _) le, fun _ => bounded pub (next _ _) n _ q _ p _ (by cases q <;> exact h _ _) le]
structure Marks : Prop where
  link : ∀ k, D.linkOf (D.link k) = some k
  mode : ∀ x, D.linkOf (D.mode x) = none
  back : ∀ j x, j (D.kit x) = D.copy x → D.back j (some (D.request x)) = x
variable [Fintype K] (budget : K → LinkBudget) (N : ℕ) (pub : J.Published)
def spare (j : K → ℕ) : ℕ := ∑ k, ((budget k).links - j k)
theorem spare_bump {j k} (lt : j k < (budget k).links) : spare budget (bump j k) + 1 = spare budget j := by
  unfold spare
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_congr rfl fun i m => by rw [bump, update_of_ne (Finset.ne_of_mem_erase m)], bump, update_self]; omega
/-- Between two sessions: each kit has made j links and served b batches since the last; n sessions and "left" turns remain. -/
structure Stands (l : List (X × Pf)) (j b : K → ℕ) (n left : ℕ) : Prop where
  last : ∀ k, ((l.filter (D.kit ·.1 = k)).getLast?.map (D.copy ·.1)).getD 0 = j k
  count : ∀ k, b k ≤ (l.filter (D.kit ·.1 = k)).countP (D.copy ·.1 = j k)
  length : l.length + n = N
  left : n + spare budget j ≤ left
variable (ok : X → Prop) (U : World PMF J) (S : CommitAndProve.Simulator 256 PP Commitment X Pf)
/-- A world moves as a prover with a state of law ν. -/
structure Follows (Holds : U.State → PMF S.St → (K → ℕ) → (K → ℕ) → Prop) : Prop where
  draw : ∀ m, U.draw m = PMF.uniformOfFintype _
  answers : ∀ σ ν j b q, Holds σ ν j b → ∃ next : _ → PMF S.St, ν.bind (S.answer · q) = (U.query σ q).bind (fun out => (next out).map (out.1, ·)) ∧ ∀ out ∈ (U.query σ q).support, Holds out.2 (next out) j b
  links : ∀ σ ν j b x, Holds σ ν j b → D.copy x = j (D.kit x) + 1 → D.copy x ≤ (budget (D.kit x)).links → ∃ (F : Type) (μ : PMF F) (f : F → _) (next : F → PMF S.St), U.batch σ ⟨D.link (D.kit x), []⟩ = μ.map f ∧
    ν.bind (S.prove · x) = μ.bind (fun a => (next a).bind (S.prove · x)) ∧ ∀ a ∈ μ.support, (f a).1.1 = D.link (D.kit x) ∧ Holds (f a).2 (next a) (bump j (D.kit x)) (update b (D.kit x) 0)
  proves : ∀ σ ν j b x, Holds σ ν j b → D.copy x = j (D.kit x) → b (D.kit x) < (budget (D.kit x)).batches → ok x → ∃ next : _ → PMF S.St,
    ν.bind (S.prove · x) = (U.batch σ (D.batch x)).bind (fun out => (next out).map (D.proof pub x out.1.2.1 (out.1.2.2.head?.map (·.2)), ·)) ∧
    ∀ out ∈ (U.batch σ (D.batch x)).support, (out.1.1 = D.mode x ∧ out.1.2.2.head?.map (·.1) = some (D.request x)) ∧ Holds out.2 (next out) j (bump b (D.kit x))
variable {D budget N pub ok U S} {Z : ViewEnv 256 Commitment X Unit Pf} (marks : D.Marks) (valid : ∀ v x w, Z v = some (x, w) → ok x)
  (keeps : ∀ v x w, v.sessions.length < N → Z v = some (x, w) → InTurns D.kit D.copy budget v.sessions x)
include marks valid keeps
theorem steps {Holds} (F : D.Follows budget pub ok U S Holds) : ∀ (V : AdvVerifier 256 X Pf) (n left : ℕ) (v : ServiceView J) (σ ν j b), Holds σ ν j b → v.published = pub → (D.tally v).1 = j → D.Stands budget N (D.tally v).2 j b n left →
    (U.steps (D.scheduler Z) (D.adversary pub V n j) left v σ).map D.view = ν.bind (idealLoop S Z V n (D.view v))
  | .halt, _, _, _, _, _, _, _, _, _, _, _ => by
    rw [adversary, World.steps]; exact (PMF.pure_map _ _).trans ((PMF.bind_const _ _).symm.trans (congrArg _ (funext fun _ => by rw [idealLoop])))
  | .request _, 0, _, _, _, _, _, _, _, _, _, _ => by
    rw [adversary, World.steps]; exact (PMF.pure_map _ _).trans ((PMF.bind_const _ _).symm.trans (congrArg _ (funext fun _ => by rw [idealLoop])))
  | .query q k, n, left, v, σ, ν, j, b, holds, p, t, at' => by
    obtain ⟨next, law, each⟩ := F.answers σ ν j b q holds
    rw [adversary, World.steps, show idealLoop S Z (.query q k) n (D.view v) = fun s => _ from funext fun s => by rw [idealLoop], ← PMF.bind_bind, law, PMF.bind_bind]
    refine (PMF.map_bind ..).trans (ProofService.bind_congr_support _ fun out mem => ?_)
    rw [PMF.bind_map]
    exact steps F (k out.1) n left { v with queryLog := v.queryLog ++ [(q, out.1)] } out.2 _ j b (each out mem) p t at'
  | .sample m k, n, left, v, σ, ν, j, b, holds, p, t, at' => by
    rw [adversary, World.steps, show idealLoop S Z (.sample m k) n (D.view v) = fun s => _ from funext fun s => by rw [idealLoop], PMF.bind_comm, F.draw]
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun r => steps F (k r) n left { v with randomSamples := v.randomSamples ++ [r.val] } σ ν j b holds p t at'))
  | .request k, n + 1, left, v, σ, ν, j, b, holds, p, t, at' => by
    obtain ⟨left, rfl⟩ : ∃ l, left = l + 1 := ⟨left - 1, by have := at'.left; omega⟩
    rw [show idealLoop S Z (.request k) (n + 1) (D.view v) = fun s => _ from funext fun s => by rw [idealLoop]]
    cases chosen : Z (D.view v) with
    | none => rw [adversary, World.steps, scheduler, chosen]; exact (PMF.pure_map _ _).trans (PMF.bind_const _ _).symm
    | some xw =>
      obtain ⟨x, w⟩ := xw
      obtain ⟨order, few, quota⟩ := keeps _ _ _ (by have := at'.length; show (D.tally v).2.length < N; omega) chosen
      let after (out : Pf × S.St) := idealLoop S Z (k x out.1) n { D.view v with sessions := (D.view v).sessions ++ [(x, out.1)] } out.2
      have serve (left) (v' : ServiceView J) (σ ν j' b') (next : Shown J → Adversary J) (holds : Holds σ ν j' b') (same : D.view v' = D.view v) (p' : v'.published = pub) (t' : (D.tally v').1 = j') (now : D.copy x = j' (D.kit x))
          (other : ∀ i ≠ D.kit x, j' i = j i ∧ b' i = b i) (le : b' (D.kit x) ≤ (((D.tally v).2).filter (D.kit ·.1 = D.kit x)).countP (D.copy ·.1 = D.copy x)) (room : n + spare budget j' ≤ left)
          (goes : ∀ shown, D.linkOf shown.1 = none → next shown = D.adversary pub (k (D.seen pub j' shown).1 (D.seen pub j' shown).2) n j') :
          (U.steps (D.scheduler Z) (.nextBatch next) (left + 1) v' σ).map D.view = (ν.bind (S.prove · x)).bind after := by
        have list : (D.tally v').2 = (D.tally v).2 := congrArg (·.sessions) same
        obtain ⟨ν', law, each⟩ := F.proves σ ν j' b' x holds now (le.trans_lt quota) (valid _ _ _ chosen)
        rw [World.steps, scheduler, same, chosen, Option.map_some, if_neg (by rw [t', ← now]; exact lt_irrefl _), law, PMF.bind_bind]
        refine (PMF.map_bind ..).trans (ProofService.bind_congr_support _ fun out mem => ?_)
        obtain ⟨⟨m, r⟩, holds⟩ := each out mem
        have no : D.linkOf out.1.1 = none := m ▸ marks.mode x
        have is : D.seen pub j' out.1 = (x, D.proof pub x out.1.2.1 (out.1.2.2.head?.map (·.2))) := by rw [seen, r, marks.back _ _ now.symm]
        have u : D.tally { v' with batches := v'.batches ++ [out.1] } = (j', (D.tally v).2 ++ [D.seen pub j' out.1]) := by
          rw [← list, ← t', ← p']; simp only [tally, List.foldl_append, List.foldl_cons, List.foldl_nil, no, Option.elim]
        rw [is] at u
        rw [PMF.bind_map]; dsimp only; rw [goes _ no, is]
        refine (steps F _ n left { v' with batches := v'.batches ++ [out.1] } out.2 _ j' _ holds p' (by rw [u]) ?_).trans (congrArg _ (funext fun s => congrArg (idealLoop S Z _ n · s) ?_))
        · rw [u]
          refine ⟨fun i => ?_, fun i => ?_, by have := at'.length; simp; omega, room⟩ <;> by_cases e : D.kit x = i
          · subst e; simp [now]
          · simpa [e, (other i (Ne.symm e)).1] using at'.last i
          · subst e; simpa [← now] using le
          · simpa [e, other i (Ne.symm e), update_of_ne (Ne.symm e)] using at'.count i
        · rw [view, u, ← same]; simp only [view, list]
      have last := at'.last (D.kit x)
      rw [adversary]; dsimp only; rw [← PMF.bind_bind]
      rcases order with e | e <;> replace e := e.trans (by rw [show ((((D.view v).sessions.filter (D.kit ·.1 = D.kit x)).getLast?.map (D.copy ·.1)).getD 0 = _) from last])
      · exact serve left v σ ν j b _ holds rfl p t e (fun _ _ => ⟨rfl, rfl⟩) (e ▸ at'.count _) (by have := at'.left; omega) fun shown no => by rw [no]; rfl
      · obtain ⟨_, μ, f, next, a, law, each⟩ := F.links σ ν j b x holds e few
        have more := spare_bump budget (j := j) (k := D.kit x) (by omega)
        obtain ⟨left, rfl⟩ : ∃ l, left = l + 1 := ⟨left - 1, by have := at'.left; omega⟩
        rw [World.steps, scheduler, chosen, Option.map_some, if_pos (by rw [t]; dsimp only; omega), law, PMF.bind_bind]
        dsimp only; rw [a]
        refine (congrArg (PMF.map _) (PMF.bind_map ..)).trans ((PMF.map_bind ..).trans (ProofService.bind_congr_support _ fun c mem => ?_))
        have yes : D.linkOf (f c).1.1 = some (D.kit x) := (each c mem).1 ▸ marks.link _
        have u : D.tally { v with batches := v.batches ++ [(f c).1] } = (bump j (D.kit x), (D.tally v).2) := by
          rw [← t]; simp only [tally, List.foldl_append, List.foldl_cons, List.foldl_nil, yes, Option.elim]
        have := serve left { v with batches := v.batches ++ [(f c).1] } (f c).2 _ _ _ _ (each c mem).2 (by rw [view, u]; rfl) p (by rw [u]) (by rw [bump, update_self, e])
          (fun i n => ⟨update_of_ne n .., update_of_ne n ..⟩) (by rw [update_self]; exact Nat.zero_le _) (by have := at'.left; omega) fun _ _ => rfl
        simp only [Function.comp_def, yes, Option.elim]
        exact this
omit valid keeps [Fintype K] marks
theorem ideal {sim : ServiceSimulator J Now Later} {leak count links atLink atBatch} (told : (∀ k, ∃ l, leak ⟨D.link k, []⟩ = PMF.pure (atLink, l)) ∧ ∀ x, ok x → ∃ l, leak (D.batch x) = PMF.pure (atBatch, l)) :
    D.Follows budget pub ok (sim.world leak count) (D.simulator sim links atLink atBatch) fun σ ν j _ => ν = PMF.pure (pub, j, σ.1) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · rintro σ _ j b q rfl
    refine ⟨fun out => PMF.pure (pub, j, out.2.1), ?_, fun _ _ => rfl⟩
    simp only [simulator, ServiceSimulator.world, PMF.pure_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]; rfl
  · rintro σ _ j b x rfl e -
    obtain ⟨l, a⟩ := told.1 (D.kit x)
    refine ⟨_, sim.batch σ.1 (D.link (D.kit x)) [] atLink, fun y => ((_, y.1, []), y.2.2, σ.2 ++ [l]), fun y => PMF.pure (pub, bump j (D.kit x), y.2.2), ?_, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    · simp only [ServiceSimulator.world, a, bind, pure, PMF.pure_bind]; rfl
    · simp only [simulator, PMF.pure_bind, e, Nat.lt_succ_self, if_true, bump, update_self, update_idem, lt_self_iff_false, if_false, PMF.bind_map, Function.comp_def]
  · rintro σ _ j b x rfl e - yes
    obtain ⟨l, a⟩ := told.2 x yes
    have law : (sim.world leak count).batch σ (D.batch x) = (sim.batch σ.1 (D.mode x) [D.request x] atBatch).map fun y => ((D.mode x, y.1, [(D.request x, y.2.1 0)]), y.2.2, σ.2 ++ [l]) := by
      simp only [ServiceSimulator.world, a, bind, pure, PMF.pure_bind]; rfl
    refine ⟨fun out => PMF.pure (pub, j, out.2.1), ?_, fun out mem => ?_⟩
    · simp only [law, simulator, PMF.pure_bind, e, update_eq_self, lt_self_iff_false, if_false, PMF.pure_map]; exact .symm ((PMF.bind_map ..).trans rfl)
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (law ▸ mem); exact ⟨⟨rfl, rfl⟩, rfl⟩
/-- The honest prover under one hash function, with its key for a state. -/
def honest (A : Argument 256 Ix X Unit Commitment ISK Pf) (i : Ix) (h : Hash) : CommitAndProve.Simulator 256 Unit Commitment X Pf :=
  ⟨ISK, fun _ _ => (A.C i).run h, fun key q => PMF.pure (h q, key), fun key x => ((A.P key x ()).run h).map (·, key)⟩
theorem real_eq (A : Argument 256 Ix X Unit Commitment ISK Pf) (i h key) : ∀ (V : AdvVerifier 256 X Pf) n v, (realLoop A Z key V n v).run h = idealLoop (honest A i h) Z V n v key
  | .halt, _, _ | .request _, 0, _ => by rw [realLoop, idealLoop]; rfl
  | .query q k, n, v => by rw [realLoop, idealLoop]; exact .symm ((PMF.pure_bind ..).trans (real_eq A i h key _ n _).symm)
  | .sample m k, n, v => by rw [realLoop, idealLoop]; exact congrArg _ (funext fun r => real_eq A i h key _ n _)
  | .request k, n + 1, v => by
    rw [realLoop, idealLoop]
    rcases Z v with _ | ⟨x, ⟨⟩⟩; · rfl
    exact (CommitAndProve.run_bind ..).trans (.symm ((PMF.bind_map ..).trans (congrArg _ (funext fun π => (real_eq A i h key _ n _).symm))))
variable [Fintype K]
include marks keeps in
/-- **Zero knowledge of the services is privacy of the argument**, for N sessions in order and quota, at N turns and one for each link. -/
theorem privacy {R : IndexedRelation Ix X Unit Unit} {A : Argument 256 Ix X Unit Commitment ISK Pf} {i} (valid : Z.IsValid R i) {service : Service J} {sim : ServiceSimulator J Now Later} {leak limits atLink atBatch} {ζ : ℝ≥0∞} {q}
    {V : Commitment → AdvVerifier 256 X Pf} (few : ∀ c, (V c).QueryBound q) (hides : ZeroKnowledgeBy sim service leak limits ζ) (within : N + ∑ k, (budget k).links ≤ limits.batches ∧ q ≤ limits.queries)
    (admitted : (∀ k, limits.admits (D.link k) []) ∧ ∀ x, R.rel i x () → limits.admits (D.mode x) [D.request x])
    (told : (∀ k, ∃ l, leak ⟨D.link k, []⟩ = PMF.pure (atLink, l)) ∧ ∀ x, R.rel i x () → ∃ l, leak (D.batch x) = PMF.pure (atBatch, l)) (keys : Hash → service.State → PMF ISK)
    (starts : ∀ h, (A.C i).run h = (service.start.run h).bind fun y => (keys h y.2.2).map (D.id y.1 y.2.1, ·))
    (real : ∀ h, ∀ y ∈ (service.start.run h).support, ∃ Holds, D.Follows budget y.2.1 (R.rel i · ()) (service.world.at h) (honest A i h) Holds ∧ Holds y.2.2 (keys h y.2.2) 0 0) :
    let S := D.simulator sim (∑ k, (budget k).links) atLink atBatch
    SD (fun T => Pr (realExp A V Z i N) fun _ => T) (fun T => prob (idealExp R S V Z i N) T) ≤ ζ ∧ prob (idealExp R S V Z i N) {v | ¬ v.trace.Consistent} = 0 := by
  intro S
  let run : Run J limits :=
    { scheduler := D.scheduler Z
      adversary := fun c pub => D.adversary pub (V (D.id c pub)) N 0
      batchCount := N + ∑ k, (budget k).links
      fits := fun view batch chosen => by
        obtain ⟨xw, picked, rfl⟩ := Option.map_eq_some_iff.1 chosen
        split; exacts [admitted.1 _, admitted.2 _ (valid _ _ _ picked)]
      bounded := fun _ _ => D.bounded _ _ _ _ q _ _ 0 (few _) within.2
      few := within.1 }
  have first : D.Stands budget N [] 0 0 N run.batchCount := ⟨fun _ => rfl, fun _ => Nat.zero_le _, Nat.zero_add _, le_rfl⟩
  obtain ⟨distant, consistent⟩ := hides run
  have ideal : ((sim.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount).map D.view = idealExp R S V Z i N := by
    refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (PMF.bind_map ..).symm))
    exact (steps (ok := (R.rel i · ())) marks valid keeps (ideal told) _ N _ ⟨y.1, y.2.1, [], [], [], []⟩ (y.2.2, []) _ 0 0 rfl rfl rfl first).trans (PMF.pure_bind ..)
  have real (h) : ((service.world.experiment run.scheduler run.adversary run.batchCount).mapResult D.view).run h = (realExp A V Z i N).run h := by
    rw [RandomizedOracleAlgorithm.run_mapResult, World.experiment_at]
    show PMF.map _ ((service.start.run h).bind _) = ((A.C i).bind _).run h
    rw [CommitAndProve.run_bind, PMF.map_bind, starts, PMF.bind_bind]
    refine ProofService.bind_congr_support _ fun y mem => ?_
    obtain ⟨Holds, a, b⟩ := real h y mem
    rw [PMF.bind_map]
    exact (steps (ok := (R.rel i · ())) marks valid keeps a _ N _ ⟨y.1, y.2.1, [], [], [], []⟩ y.2.2 _ 0 0 b rfl rfl first).trans (congrArg _ (funext fun key => (real_eq A i h key ..).symm))
  have real' : Prob ((service.world.experiment run.scheduler run.adversary run.batchCount).mapResult D.view) = fun T => Pr (realExp A V Z i N) fun _ => T := by
    funext T
    rw [Prob_eq_Pr]
    simp only [Pr, PrCoins, RandomizedOracleAlgorithm.run_toCommitAndProve, real]
  refine ⟨?_, ?_⟩
  · have := (statisticalDistance_images_le _ _ D.view).trans distant
    rwa [real', ideal] at this
  · rw [← ideal]; exact (eventProbability_map _ _ _).trans consistent
include marks keeps in
/-- The simulator's answers agree if those of the service's simulator do. -/
theorem consistent {R : IndexedRelation Ix X Unit Unit} {i} (valid : Z.IsValid R i) {sim : ServiceSimulator J Now Later} {leak atLink atBatch q} {V : Commitment → AdvVerifier 256 X Pf} (few : ∀ c, (V c).QueryBound q)
    (told : (∀ k, ∃ l, leak ⟨D.link k, []⟩ = PMF.pure (atLink, l)) ∧ ∀ x, R.rel i x () → ∃ l, leak (D.batch x) = PMF.pure (atBatch, l)) (agrees : ∀ limits, sim.AnswersConsistently leak limits) :
    prob (idealExp R (D.simulator sim (∑ k, (budget k).links) atLink atBatch) V Z i N) {v | ¬ v.trace.Consistent} = 0 := by
  let run : Run J ⟨fun _ _ => True, N + ∑ k, (budget k).links, q, 0⟩ := ⟨D.scheduler Z, fun c pub => D.adversary pub (V (D.id c pub)) N 0, _, fun _ _ _ => trivial, fun _ _ => D.bounded _ _ _ _ q _ _ 0 (few _) le_rfl, le_rfl⟩
  refine Eq.trans (congrArg (prob · _) (.symm ?_)) ((eventProbability_map _ D.view _).trans (agrees _ run))
  refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (PMF.bind_map ..).symm))
  exact (steps (ok := (R.rel i · ())) marks valid keeps (ideal told) _ N _ ⟨y.1, y.2.1, [], [], [], []⟩ (y.2.2, []) _ 0 0 rfl rfl rfl ⟨fun _ => rfl, fun _ => Nat.zero_le _, Nat.zero_add _, le_rfl⟩).trans (PMF.pure_bind ..)
end Desk
end VerifiableInference.WithLinks
