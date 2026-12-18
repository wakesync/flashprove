-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WholeCore.lean: services with links on common masters as one argument, and its privacy from their zero knowledge. After KL/LinkCore. -/
import KL.WholeBridge
import KL.KitsFleet
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Whole
open Kits hiding marks
open VerifiableInference Ride Star Function WithLinks CommitAndProve
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {Report N X Ix Pf : Type} {m : ℕ} (node : Fin (m + 1) → Node Report) (draw : RA N) (write : ∀ i, N → (node i).T.Randomness → (node i).T.Randomness)
/-- The services, each begun with the common draw written over its own. -/
def beside (x : ∀ i, (node i).Secrets) : Service (nodes node) := together (I := Ride.Linked Unit Report) draw (fun i => (node i).service (x i)) fun i ν => outset (node i) (x i) (write i ν)
abbrev Keys : Type := ∀ i, (node i).Secrets × (node i).T.Randomness × List (node i).later.Fresh
/-- **The committer** begins as the services do, and draws the randomness of all their links. -/
def commitAll (x : ∀ i, (node i).Secrets) : RA (Commitment × Keys node) := (beside node draw write x).start.bind fun begun =>
  (each fun i => drawMany (node i).later.draw (node i).budget.links).bind fun ahead => .done ((begun.2.1 0).1, fun i => (x i, (begun.2.2.1 i).2.2.1, ahead i))
variable (seat : ClientRequest → Σ i, (node i).T.Mode) (wrap : (Σ i, (node i).T.Mode) → ProofFiles × LinkFiles → Pf)
/-- **The prover** is that of the service that the request picks, on the copy with this number. -/
def proveAt (key : Keys node) (request : ClientRequest) (copy : ℕ) : RA Pf := let place := seat request
  ((node place.1).honest.proveOnCopy (node place.1).later place.2 (key place.1) copy [(request.prompt, request.output)] 0).bind fun files => .done (wrap place files)
variable (ask : X → ClientRequest) (copy : X → ℕ) (join : ClientRequest → ℕ → X)
def argument (rule : HashRule) (secrets : Ix → ∀ i, (node i).Secrets) (V : Commitment → X → Pf → OracleAlgorithm 256 Bool) : Argument 256 Ix X Unit Commitment (Keys node) Pf where
  C i := ((commitAll node draw write (secrets i)).underRule rule).toCommitAndProve
  P key x _ := ((proveAt node seat wrap key (ask x) (copy x)).underRule rule).toCommitAndProve
  V := V
/-- A session is a batch of one request; its proof is the client's file beside the files of batch and setup. -/
def desk : Desk (nodes node) (Fin (m + 1)) X Pf where
  link i := ⟨i, none⟩
  linkOf move := move.2.elim (some move.1) fun _ => none
  kit x := (seat (ask x)).1
  copy := copy
  mode x := ⟨_, some (seat (ask x)).2⟩
  request := ask
  id _ published := (published 0).1
  proof published x file own := let place := seat (ask x); wrap place (withSetup (published place.1).2 ((file.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)) (own.join.bind (·.2)))
  back made request := let words := request.getD ⟨0, [], []⟩; join words (made (seat words).1)
section
variable (A : Node Report) (x : A.Secrets)
/-- First proofs and links carry their marks, and all modes have one setup. -/
structure Plainly : Prop where
  zero : ∀ mode r, Marked (A.honest.committers mode x r).model.attempts 0
  one : ∀ mode r n fresh, Marked (A.later.provers mode x r n fresh).1.attempts 1
  setup : ∀ mode h r empty, let made := ((A.protocol mode).release (A.honest.committers mode x r)).evaluate h; let own := ((A.honest.release A.honest.first x r).evaluate h).2.headD empty
    own.weights = made.1.weightsFile ∧ own.safeguardWeights = made.2.weightsFile
variable {A x}
theorem Plainly.once_eq (k : Plainly A x) {mode p o} (related : A.honest.relation x mode p o) (number h r ahead copy) :
    ((once A x (linkAt ahead copy) r mode [⟨number, p, o⟩]).run h).map (fun y => withSetup ((A.honest.release A.honest.first x r).evaluate h).2 y.1.1 (y.2.1 0).2) = (A.honest.proveOnCopy A.later mode (x, r, ahead) copy [(p, o)] 0).run h := by
  unfold Honest.proveOnCopy; dsimp only
  rcases linkAt ahead copy with _ | ⟨n, fresh⟩
  all_goals
    simp only [once, serve, Option.elim, bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun tape => congrArg PMF.pure ((congrArg (withSetup _ _) (if_pos ⟨(p, o), rfl, related⟩)).trans ((congrArg (besideSetup _) (Protocol.proved_shared ..).symm).trans ?_)))
  · exact KL.Spun.beside_zero (KL.files_mark.1 (k.zero mode r))
  · refine (KL.Spun.beside_one (KL.files_mark.1 (k.one mode r n fresh))).trans (Eq.trans ?_ (congrArg (·.1) (proveAfter_eq ..)).symm)
    rw [(k.setup mode h r _).1, (k.setup mode h r _).2]; rfl
end
variable {node draw write seat wrap ask copy join}
theorem mem_beside {x h y} (u : y ∈ ((beside node draw write x).start.run h).support) : ∃ ν ∈ (draw.run h).support, ∃ a : ∀ i, _, (∀ i, a i ∈ ((outset (node i) (x i) (write i ν)).run h).support) ∧
    (∀ i, let r := (a i).2.2.2.2.1; let made := ((node i).honest.release (node i).honest.first (x i) r).evaluate h; a i = (made.1, made.2, [], none, r, [])) ∧ y = (default, fun i => ((a i).1, (a i).2.1), fun i => (a i).2.2, []) := by
  obtain ⟨ν, d, u⟩ := mem_bind u; obtain ⟨a, s, rfl⟩ := mem_map_run u
  refine ⟨ν, d, a, mem_each s, fun i => ?_, rfl⟩
  obtain ⟨r, -, v⟩ := mem_bind (mem_each s i :); obtain ⟨z, w, v⟩ := mem_map_run v
  rw [run_step, PMF.mem_support_pure_iff] at w; rw [v, w]; exact rfl
variable {rule : HashRule} {secrets : Ix → ∀ i, (node i).Secrets} {V} {R : IndexedRelation Ix X Unit Unit}
/-- Keys and proofs of the honest side. -/
theorem complete (passes : ∀ i x, R.rel i x () → ∀ h, ∀ ν ∈ (draw.run (rule.on h)).support, ∀ a : ∀ j, _, (∀ j, a j ∈ ((outset (node j) (secrets i j) (write j ν)).run (rule.on h)).support) → let place := seat (ask x); let A := node place.1
      ∀ ahead, (∀ f ∈ ahead, f ∈ (A.later.draw.run (rule.on h)).support) → ∀ π ∈ ((A.honest.proveOnCopy A.later place.2 (secrets i _, (a _).2.2.2.2.1, ahead) (copy x) [((ask x).prompt, (ask x).output)] 0).run (rule.on h)).support,
      (V (a 0).1 x (wrap place π)).run h = PMF.pure true) : HasCompletenessError R (argument node draw write seat wrap ask copy rule secrets V) 0 := by
  refine WithLinks.complete fun i x _ ok h key u π made => ?_
  replace u : key ∈ ((commitAll node draw write (secrets i)).run (rule.on h)).support := run_underRule h _ ▸ RandomizedOracleAlgorithm.run_toCommitAndProve .. ▸ u
  replace made : π ∈ ((proveAt node seat wrap key.2 (ask x) (copy x)).run (rule.on h)).support := run_underRule h _ ▸ RandomizedOracleAlgorithm.run_toCommitAndProve .. ▸ made
  obtain ⟨y, v, u⟩ := mem_bind u; obtain ⟨ahead, w, rfl⟩ := mem_map_run u; obtain ⟨ν, d, a, b, -, rfl⟩ := mem_beside v; obtain ⟨π, s, rfl⟩ := mem_map_run made
  exact passes i x ok h ν d a b _ (OnCopies.mem_draws (OnCopies.run_drawMany .. ▸ mem_each w _)) π s
theorem marks (returns : ∀ x, join (ask x) (copy x) = x) : (desk node seat wrap ask copy join).Marks := ⟨fun _ => rfl, fun _ => rfl, fun _ x e => (congrArg (join _) e).trans (returns x)⟩
/-- **Privacy of n sessions in order and quota.** -/
theorem hidesAll {i : Ix} (plain : ∀ j, Plainly (node j) (secrets i j)) (returns : ∀ x, join (ask x) (copy x) = x) {limits : Limits (nodes node).Mode} {leak}
    (links : ∀ j, limits.admits ⟨j, none⟩ [] ∧ ∃ l, leak ⟨⟨j, none⟩, []⟩ = PMF.pure (none, l))
    (rel : ∀ x, R.rel i x () → let place := seat (ask x); let request := ask x
      (node place.1).honest.relation (secrets i _) place.2 request.prompt request.output ∧ limits.admits ⟨_, some place.2⟩ [request] ∧ ∃ l, leak ⟨⟨_, some place.2⟩, [(request, true)]⟩ = PMF.pure (some ([true], [0]), l))
    {Z : ViewEnv 256 Commitment X Unit Pf} (valid : Z.IsValid R i) {n q ζ} (keeps : ∀ v x w, v.sessions.length < n → Z v = some (x, w) → InTurns (fun x => (seat (ask x)).1) copy (fun j => (node j).budget) v.sessions x)
    {U : Commitment → AdvVerifier 256 X Pf} (asks : ∀ c, (U c).QueryBound q) {sim : ServiceSimulator (nodes node) (Option (List Bool × List ℕ)) (Option (List Report))}
    (zk : ZeroKnowledgeBy sim ((beside node draw write (secrets i)).underRule rule) leak limits ζ) (within : n + ∑ j, (node j).budget.links ≤ limits.batches ∧ q ≤ limits.queries) :
    let A := argument node draw write seat wrap ask copy rule secrets V; let S := (desk node seat wrap ask copy join).simulator sim (∑ j, (node j).budget.links) none (some ([true], [0]))
    SD (fun E => Pr (realExp A U Z i n) fun _ => E) (fun E => prob (idealExp R S U Z i n) E) ≤ ζ ∧ prob (idealExp R S U Z i n) {v | ¬ v.trace.Consistent} = 0 := by
  intro A S
  let G (made : ∀ j, List (node j).later.Fresh) (c : Fin (m + 1) → ℕ) j := (drawMany (node j).later.draw ((node j).budget.links - c j)).bind fun rest => .done (made j ++ rest)
  let keys h (ρ : ∀ j, (node j).T.Randomness) made c : PMF (Keys node) := ((each (G made c)).run h).map fun ahead j => (secrets i j, ρ j, ahead j)
  refine Desk.privacy (marks returns) keeps valid asks zk within ⟨fun j => (links j).1, fun x ok => (rel x ok).2.1⟩
    ⟨fun j => (links j).2, fun x ok => (rel x ok).2.2⟩ (fun h σ => keys (rule.on h) (fun j => (σ.1 j).2.2.1) (fun _ => []) 0) (fun h => ?_) fun h y u => ?_
  · refine (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans ((run_underRule ..).trans ((Ride.run_bind ..).trans (congrArg₂ PMF.bind (run_underRule ..).symm (funext fun y => (run_map ..).trans ?_))))
    simp only [keys]; rw [each_map (g := G (fun _ => []) 0) (fun _ => id) fun j => run_map .., PMF.map_comp, PMF.map_comp]; rfl
  obtain ⟨-, -, a, -, form, rfl⟩ := mem_beside (run_underRule h _ ▸ u :)
  have turn σ b : (((beside node draw write (secrets i)).underRule rule).world.at h).batch σ b = ((turnAt _ (secrets i b.mode.1) (fun _ => (node _).later.draw) (σ.1 _) b.mode.2 (b.members.map (·.1))).run (rule.on h)).map fun y =>
      ((b.mode, y.1, (b.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, y.2.1 member.2)), update σ.1 _ y.2.2, σ.2 ++ [b.mode.1]) :=
    (OnCopies.world_ruled ..).trans ((run_map ..).trans ((congrArg (PMF.map _) (run_map ..)).trans ((PMF.map_comp ..).trans (by rw [turn_eq]; rfl))))
  let ρ j := (a j).2.2.2.2.1
  let Q j (s : ((node j).service (secrets i j)).State) (made : List (node j).later.Fresh) (c b : ℕ) := s.1.count .link = c ∧ OnCopies.since s.1 = b ∧ made.length = c ∧ (∀ rest, s.2.1 = linkAt (made ++ rest) c) ∧ s.2.2.1 = ρ j
  refine ⟨fun σ ν c b => ∃ made, ν = keys (rule.on h) ρ made c ∧ ∀ j, Q j (σ.1 j) (made j) (c j) (b j), ⟨fun _ => PMF.bind_pure _, fun σ ν c b q k => ⟨fun _ => ν, .symm ((PMF.pure_bind ..).trans rfl), fun out u => ?_⟩, ?_, ?_⟩,
    fun _ => [], rfl, fun j => by dsimp only; rw [form j]; exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩⟩
  · cases (PMF.mem_support_pure_iff ..).1 u; exact k
  · rintro σ _ c b x ⟨made, rfl, k⟩ e few
    generalize (desk node seat wrap ask copy join).kit x = j at e few ⊢
    obtain ⟨count, -, long, -, same⟩ := k j
    have allows : (node j).budget.Allows (σ.1 j).1 (none : Option (node j).T.Mode) := count.trans_lt (by omega)
    refine ⟨_, (node j).later.draw.run (rule.on h), fun f => ((⟨j, none⟩, some (.inr ((renewal _ (secrets i j) (σ.1 j).2.2.1 (c j + 1) f).evaluate (rule.on h)).2), []), update σ.1 j ((σ.1 j).1 ++ [.link], some (c j + 1, f), (σ.1 j).2.2), σ.2 ++ [j]),
      fun f => keys (rule.on h) ρ (update made j (made j ++ [f])) (Desk.bump c j), ?_, ?_, fun f _ => ⟨rfl, _, rfl, fun l => ?_⟩⟩
    · rw [turn]; simp only [desk, turnAt, if_pos allows, Option.elim, count, Ride.run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map]; rfl
    · rw [← PMF.bind_bind]; congr 1
      refine Eq.trans (congrArg (PMF.map _) ?_) (PMF.map_bind ..); rw [each_first (g := G made c) j fun _ _ => rfl, funext fun f => each_first (f := G (update made j (made j ++ [f])) (Desk.bump c j)) (g := G made c) j fun l n => by simp only [G, Desk.bump, ne_eq, n, not_false_eq_true, update_of_ne], ← PMF.bind_bind]
      congr 1
      simp only [G, update_self, show (node j).budget.links - c j = (node j).budget.links - (c j + 1) + 1 by omega, drawMany, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, List.append_assoc, List.singleton_append]
    · by_cases n : l = j; swap; · simpa only [Desk.bump, ne_eq, n, not_false_eq_true, update_of_ne] using k l
      subst n; simp only [update_self]
      exact ⟨by simpa using count, OnCopies.since_link _, by simpa using long, fun rest => by simp [linkAt, ← long], same⟩
  · rintro σ _ c b x ⟨made, rfl, k⟩ e lt ok
    have related := (rel x ok).1
    have prover (key) : (Desk.honest A i h).prove key x = ((proveAt node seat wrap key (ask x) (copy x)).run (rule.on h)).map (·, key) := congrArg (PMF.map _) ((RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (run_underRule ..))
    simp only [prover, turn, desk, proveAt] at e lt ⊢
    generalize seat (ask x) = place at e lt related ⊢; obtain ⟨j, mode⟩ := place
    obtain ⟨count, since, long, now, same⟩ := k j
    have allows : (node j).budget.Allows (σ.1 j).1 (some mode) := since.trans_lt lt
    simp only [turnAt, if_pos allows, Option.elim, run_map, PMF.map_comp]
    refine ⟨fun _ => keys (rule.on h) ρ made c, ?_, fun out u => ?_⟩
    · refine .symm ((PMF.bind_map ..).trans ((PMF.bind_comm ..).trans (bind_on fun key u => .symm ?_)))
      obtain ⟨ahead, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; obtain ⟨rest, -, w⟩ := mem_map_run (mem_each v j)
      dsimp only; rw [← (plain j).once_eq related (ask x).nonce, w, e, ← now, ← same, PMF.map_comp, same]
      refine congrArg (PMF.map · _) (funext fun y => ?_)
      simp only [comp_def]; rw [form j]; rfl
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    refine ⟨⟨rfl, rfl⟩, made, rfl, fun l => ?_⟩
    by_cases n : l = j; swap; · simpa only [comp_def, Desk.bump, ne_eq, n, not_false_eq_true, update_of_ne] using k l
    subst n; simp only [comp_def, update_self]
    exact ⟨by simpa using count, since ▸ OnCopies.since_batch _, long, now, same⟩
end FlashProve.Compiler.Whole
