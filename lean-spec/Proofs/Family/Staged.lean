-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.InSteps
import Proofs.Family.ClosedRunning
import Proofs.Family.Coupled

/-! The provider of batches runs in step with the batch prover. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs.Family.Staged
open Statements Proofs.Steps Proofs.Serves Proofs.Prover Proofs.Writer Proofs.Core Proofs.Core.At Coupled DeterministicAlgorithm
variable {P : HolographicProtocol} {R : IndexedRelation} {spec : R.Spec} {model : P.Weights → R.Model} {constraints : P.Safeguard → R.Constraints} {request : R.Request → ProofRequest}
  {H : HonestProvers P} {join : H.Tape → H.Tape → H.Tape} {V : P.Secrets → ProofRequest → Prop} {unwire : ProofRequest → R.Request} {bound : ChosenProofBound}

abbrev Shown := ((Commitment × Bytes) × Bytes) × (Commitment × Bytes) × Bytes
variable (P) in
/-- The latest headers and proofs. -/
def shown (c : Publication) : Shown := (P.weights.split c.1 (c.2.weights.link.getD c.2.weights.commitString), P.safeguard.split c.2.safeguardCommitment (c.2.safeguard.link.getD c.2.safeguard.commitString))
def along {α β γ} (f : β → γ) (x : Option (α × List (ℕ × β))) : Option (α × List (ℕ × γ)) := x.map (Prod.map id (List.map (Prod.map id f)))
def answer (c : Publication) : DisclosedStep P → StepAnswer → Shown ⊕ (Bytes × Bytes × Bytes) × List (Bytes × Bytes)
  | none, a => .inl (shown P (c.1, a.1))
  | some _, a => .inr ((a.1.weights.copy, a.1.safeguard.copy, a.1.batch), a.2)

variable (H join model constraints request spec V unwire) in
structure Fit : Prop where
  joins : Joins H join
  steady : ∀ x ρ ρ', (H.committers x ρ ρ').1.randomness = (H.committers x ρ none).1.randomness ∧ (H.committers x ρ ρ').2.randomness = (H.committers x ρ none).2.randomness
  blank : ¬P.WellFormed [0] []
  valid : ∀ w g r, R.IsValid spec (model w) (constraints g) r → V (w, g) (request r) ∧ unwire (request r) = r
  back : ∀ x r, V x r → request (unwire r) = r

/-- The published digests are those of all renewals, and the copies are the latest. -/
def Kept (h : Hash) (c : Publication) (t : H.Memory) : Prop :=
  (∀ ρ' fresh, let made := (H.commitOutputs t.1 t.2.1.1 ρ' t.2.1.2 fresh).evaluate (ruledHash h); made.1.commitment = c.1 ∧ made.2.commitment = c.2.safeguardCommitment) ∧
    t.2.2.2.2.weights.copy = t.2.2.2.1.1.copy ∧ t.2.2.2.2.safeguard.copy = t.2.2.2.1.2.copy

theorem ruled {β} (h) (a : DeterministicAlgorithm β) : (withWorkFallback a).run h = PMF.pure (a.evaluate (ruledHash h)) := by rw [withWorkFallback, run_toRandomized, evaluate_workRuled]

variable (k : Fit spec model constraints request H join V unwire)
attribute [local irreducible] drawSalts withWorkFallback
include k in
theorem kept_start {x h} : ∀ s ∈ ((H.startBatchProver x).run h).support, Kept h s.1 s.2 ∧ s.2.2.2.2.2 = s.1.2 ∧ s.1.2.weights.link = none ∧ s.1.2.safeguard.link = none := by
  intro s m
  obtain ⟨ρ, -, m⟩ := mem_bind.1 m
  obtain ⟨salts, -, m⟩ := mem_bind.1 m
  obtain ⟨_, mf, m⟩ := mem_bind.1 m
  obtain rfl := mem_ruled.1 mf
  obtain rfl := mem_pure.1 m
  refine ⟨⟨fun ρ' fresh => ?_, rfl, rfl⟩, rfl, rfl, rfl⟩
  have a := release_commitments H x h ρ ρ' salts fresh; have b := release_commitments H x h ρ none salts salts
  rw [(k.steady ..).1, (k.steady ..).2] at a
  exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
theorem kept_step {keys h c t x u own} (i : Kept h c t) : ∀ r ∈ (((P.batchProver V H bound own).prove keys t x u).run h).support, Kept h c r.2 ∧ shown P (c.1, r.2.2.2.2.2) = shown P (c.1, r.1.1) ∧
    x.elim (r.1.1.safeguardCommitment = c.2.safeguardCommitment) fun _ => r.2 = t := by
  obtain ⟨y, ⟨ρ, salts⟩, ρ', made, published⟩ := t
  intro r m
  obtain _ | ⟨p, l⟩ := x <;> obtain ⟨τ, -, m⟩ := mem_bind.1 m <;> obtain ⟨fresh, -, m⟩ := mem_bind.1 m <;> obtain ⟨_, ml, m⟩ := mem_bind.1 m <;> obtain rfl := mem_pure.1 m
  · exact ⟨⟨i.1, rfl, rfl⟩, rfl, mem_ruled.1 ml ▸ (i.1 ..).2⟩
  · exact ⟨i, rfl, rfl⟩

def follows (bound N) : Follows (shown P) (along request) answer (P.batchProver V H bound .univ) ((P.batchProvider (spec := spec) (model := model) (constraints := constraints) (request := request) H join).stateful bound) N where
  T := H.Memory
  a := id
  b t := (t.1, t.2.1, t.2.2.1, t.2.2.2.1)
  e := along unwire
  secrets s := ⟨s.1, trivial⟩
  witness x u := x.elim [] fun _ => u.map (·.elim ⟨[], [], 0, 0⟩ request)
  Inv := Kept
  Fine keys := ∀ p, (keys.2 p).1.1 = p
  start := by
    rintro keys ⟨⟨w, g⟩, _⟩ h
    refine ⟨_, (PMF.map_id _).symm, ?_, fun r m => (kept_start k r m).1⟩
    dsimp only [BatchArgument.Provider.stateful, HolographicProtocol.batchProvider, HolographicProtocol.compileBatches, BatchArgument.Published]
    simp only [Option.isSome_none, HolographicProtocol.batchProver, HonestProvers.startBatchProver, RandomizedAlgorithm.run_bind, ruled, RandomizedAlgorithm.run_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_drawSalts, id, HonestProvers.commitOutputs, evaluate_bind, evaluate_pure]
    generalize indices _ _ = l
    conv_rhs => rw [← k.joins.law h, ← table_mixed 32 l]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, k.joins.model, release_mixed]
    refine congrArg _ (funext fun ρ => (PMF.bind_comm ..).trans (congrArg _ (funext fun ρ' => congrArg _ (funext fun a => congrArg _ (funext fun b => ?_)))))
    simp only [show ∀ x : ℕ × ℕ × ℕ, mixed a b (4 + x.1, x.2) = b (4 + x.1, x.2) from fun _ => if_neg (Nat.not_lt.2 (Nat.le_add_right ..)), ite_apply]
    rfl
  step := by
    rintro ⟨⟨w, g⟩, _⟩ l x u - ⟨a, b⟩
    have a := Without.admits_map (x := along request x) (along unwire) (by rintro (_ | _) <;> rfl) (by cases x <;> rfl) a
    obtain _ | ⟨p, d⟩ := x
    · refine ⟨⟨a, fun _ => rfl, nofun⟩, rfl, fun keys fine h c ⟨y, ⟨ρ, salts⟩, ρ', made, published⟩ i => ⟨_, (PMF.map_id _).symm, ?_, fun r m => (kept_step i r m).1⟩⟩
      dsimp only [BatchArgument.Provider.stateful, HolographicProtocol.batchProvider, HolographicProtocol.compileBatches, BatchArgument.Published]
      simp only [HolographicProtocol.batchProver, along, Option.map_none, RandomizedAlgorithm.run_bind, ruled, RandomizedAlgorithm.run_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, id, show ∀ a b, _ = c.1 from fun a b => (i.1 a b).1]
      rfl
    obtain ⟨⟨formed, fits⟩, valid, placed⟩ := b p d rfl
    refine ⟨⟨a, nofun, ?_⟩, ?_, fun keys fine h c ⟨y, ⟨ρ, salts⟩, ρ', made, published⟩ i => ⟨_, (PMF.map_id _).symm, ?_, fun r m => (kept_step i r m).1⟩⟩
    · rintro _ _ ⟨⟩
      refine ⟨by rw [Option.elim_some, List.map_map]; exact (congrArg (P.Admitted p) (List.map_congr_left fun | none, _ => rfl | some _, _ => rfl)).mp fits, List.forall_mem_map.2 ?_, fun i r m => ?_⟩
      · rintro (_ | r) m; exacts [(if_neg k.blank).mpr rfl, (if_pos (formed r m)).mpr (k.valid _ _ _ (valid r m)).1]
      · obtain ⟨⟨_, r⟩, o, ⟨⟩⟩ := List.mem_map.1 m
        exact ⟨List.getElem?_map.trans (congrArg _ (placed _ r o)), formed r (List.mem_of_getElem? (placed _ r o))⟩
    · refine congrArg (fun d => some (p, d)) (List.map_map.trans ((List.map_congr_left fun y m => ?_).trans (List.map_id _)))
      exact Prod.ext rfl (k.valid _ _ _ (valid _ (List.mem_of_getElem? (placed _ _ m)))).2
    · dsimp only [BatchArgument.Provider.stateful, HolographicProtocol.batchProvider, HolographicProtocol.compileBatches, BatchArgument.Published]
      have e : (u.map (·.elim ⟨[], [], 0, 0⟩ request)).map (fun r => (r.score :: r.prompt, r.output)) = u.map (·.elim ([0], []) fun r => ((request r).score :: (request r).prompt, (request r).output)) :=
        List.map_map.trans (List.map_congr_left fun | none, _ => rfl | some _, _ => rfl)
      simp only [HolographicProtocol.batchProver, along, Option.map_some, Prod.map, Option.elim_some, e, RandomizedAlgorithm.run_bind, ruled, RandomizedAlgorithm.run_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, id, answer, List.map_map, show published.weights.copy = _ from i.2.1, show published.safeguard.copy = _ from i.2.2]
      rw [fine p]; rfl

theorem made {h keys} (m : P.generateKeys.evaluate h = some keys) (p) : (keys.2 p).1.1 = p ∧ (keys.2 p).2.1 = p := by
  rw [HolographicProtocol.generateKeys, evaluate_bind] at m; cases m; exact ⟨rfl, rfl⟩

abbrev staged (spec : R.Spec) (model constraints request) (H : HonestProvers P) (join) := P.batchProvider (spec := spec) (model := model) (constraints := constraints) (request := request) H join
include k in
theorem hides {S c N ε} (z : HidesAfter (P.batchProver V H bound .univ) S c P.generateKeys N ε) :
    HidesAfter ((staged spec model constraints request H join).stateful bound) (simulator (shown P) (along request) answer S) c P.generateKeys N ε :=
  (follows k bound N).hides (fun _ _ m p => (made m p).1) z

theorem slot {key t u h} : ∀ r ∈ (((staged spec model constraints request H join).prove key t u).run h).support, ∀ i < 2 ^ 32, slotNumber (r.1.2 i).1 = i := by
  obtain ⟨p, index⟩ := key; obtain ⟨y, ⟨ρ, salts⟩, ρ', made⟩ := t
  intro r m i lt
  iterate 2 obtain ⟨_, -, m⟩ := mem_bind.1 m
  obtain ⟨_, b, m⟩ := mem_bind.1 m
  obtain rfl := mem_pure.1 m
  dsimp only; rw [slotNumber, mem_ruled.1 b, proveBatch_slot, number_four lt]

theorem far (o new : Salts) : (fun i : ℕ × ℕ × ℕ => (if 4 + i.1 < 4 then o else new) (4 + i.1, i.2)) = fun i => new (4 + i.1, i.2) := funext fun _ => by rw [if_neg (by omega)]
theorem few {links} (c : Keys.Cheap H links) (old : (P.provider (spec := spec) (model := model) (constraints := constraints) (request := request) H join).QueryBound (2 ^ 55)) :
    let Y := staged spec model constraints request H join; links → Y.QueryBound (2 ^ 55) := by
  refine fun l => ⟨old.1, fun key ⟨w, first, o, made⟩ g => ?_, fun ⟨y, ⟨ρ, salts⟩, _⟩ => ?b, fun ⟨p, index⟩ ⟨y, ⟨ρ, salts⟩, ρ', made⟩ u => ?_⟩
  case b => exact Keys.bound_after c.linkTape fun τ => Keys.bound_after (Keys.bound_salts _) fun s => Keys.bound_before (Keys.bound_mono (c.release _ _ _ _ _ fun _ => l) (by norm_num)) fun _ => Keys.bound_pure ..
  · refine bound_unmap (fun r => (r.1, r.2.1, r.2.2.1.1, (fun i => r.2.2.1.2 (4 + i.1, i.2) : Salts), r.2.2.2.2)) _ ?_
    refine Eq.mpr (congrArg (RandomizedAlgorithm.QueryBound · _) ?_) (old.2.1 key (w, first, o, made) g)
    refine (map_bind ..).trans (bind_congr fun _ => (map_bind ..).trans (bind_congr fun new => (map_bind ..).trans (bind_congr fun _ => (map_pure ..).trans ?_)))
    dsimp only; rw [far o new]; rfl
  · exact Keys.bound_after (c.batchTape p) fun τ => Keys.bound_after (Keys.bound_salts _) fun s => Keys.bound_before (Keys.bound_mono (c.batch ..) (by norm_num)) fun _ => Keys.bound_pure ..

/-- The row on commitments, from the provider of single requests. -/
theorem commits {h key w first o made g z} (m : z ∈ (((staged spec model constraints request H join).commitConstraints key (w, first, o, made) g).run h).support) :
    let Y := P.provider (spec := spec) (model := model) (constraints := constraints) (request := request) H join
    ∃ s, (z.1, s) ∈ ((Y.commitConstraints key (w, first, o, made) g).run h).support ∧ Y.constraintsOpening s = (staged spec model constraints request H join).constraintsOpening z.2 := by
  obtain ⟨ρ, a, m⟩ := mem_bind.1 m
  obtain ⟨new, b, m⟩ := mem_bind.1 m
  obtain ⟨x, c, m⟩ := mem_bind.1 m
  obtain rfl := mem_pure.1 m
  refine ⟨_, mem_bind.2 ⟨ρ, a, mem_bind.2 ⟨new, b, mem_bind.2 ⟨x, c, mem_pure.2 rfl⟩⟩⟩, ?_⟩
  exact congrArg (fun s => (_, _, s)) (far o new).symm

theorem linked {Secret} {S : Encoding Secret} {g h C} {own : SecretStrings} (some : own.link.isSome) (pass : (Check.at (ruledHash h) (S.checkStrings g (P.drawString.evaluate (ruledHash h)) C own)).isSome) :
    let x := S.split C (own.link.getD own.commitString); (S.verify g true P.drawString own.key x.1 x.2).evaluate h = true := by
  obtain ⟨link, e⟩ := Option.isSome_iff_exists.1 some
  rw [checkFiles_eq] at pass; dsimp only at pass; split at pass; swap; · cases pass
  next y => rw [e]; exact verify_split_iff.2 (y.2.2 link e)

attribute [local irreducible] HolographicProtocol.verifyRequest Encoding.verify HolographicProtocol.checkAll in
include k in
theorem complete (old : (P.provider (spec := spec) (model := model) (constraints := constraints) (request := request) H join).Complete)
    (pass : ∀ hash, ∀ keys ∈ P.generateKeys.evaluate hash, ∀ n j (session : (P.batchProver V H bound .univ).Session n j), ∀ view ∈ ((session.real keys).run hash).support,
      P.DisclosedPass session.secrets.val hash keys.commitKeys keys.indexKey view) : (staged spec model constraints request H join).Complete bound := fun h keys mk => by
  refine ⟨fun w g own C π ⟨_, _, _, _⟩ m C' π' s' m' => ?_, fun n j session view m earlier step a pre => ?_⟩
  · obtain ⟨s, u, e⟩ := commits m'
    have := (old h keys mk).1 w g own C π _ m C' π' s u
    rw [e] at this; exact this
  let F := follows k bound j
  obtain ⟨v, mv, rfl⟩ := F.support session le_rfl (fun p => (made mk p).1) m
  obtain ⟨l', pre', e⟩ := List.prefix_map_iff.1 pre
  obtain ⟨l, _, rfl, rfl, e'⟩ := List.map_eq_append_iff.1 e.symm
  obtain ⟨⟨x, strings, own⟩, rfl, ⟨⟩⟩ := List.map_eq_singleton_iff.1 e'
  let last (c : Publication) (l : List (DisclosedStep P × StepAnswer)) := (l.filterMap fun y => (answer c y.1 y.2).getLeft?).getLastD (shown P c)
  have good := trace (F.below session) (Inv := fun c l t => Kept h c t ∧ last c l = shown P (c.1, t.2.2.2.2))
    (Good := fun c l x a => x.elim (a.1.safeguardCommitment = c.2.safeguardCommitment) fun y => last c l = shown P (c.1, a.1) ∧ ∀ z ∈ y.2, request (unwire z.2) = z.2)
    (fun s m => let y := kept_start k s m; ⟨y.1, y.2.1 ▸ rfl⟩) (fun c l x u t fair i r m => by
      obtain ⟨a, b, d⟩ := kept_step i.1 r m
      cases x
      · exact ⟨d, a, by simp [last, answer, b]⟩
      · obtain rfl : r.2 = t := d
        obtain ⟨-, all, at'⟩ := fair.2.2 _ _ rfl
        exact ⟨⟨i.2.trans b, fun z m => k.back _ _ ((if_pos (at' _ _ m).2).mp (all _ (List.mem_of_getElem? (at' _ _ m).1)))⟩, a, .trans (by simp [last, answer]) i.2⟩) v mv l x _ pre'
  obtain ⟨named, each⟩ := (pass h keys mk n j _ v mv).2 x strings own (pre'.subset (by simp))
  obtain ⟨a, b⟩ := Prod.mk.inj named
  obtain _ | ⟨p, d⟩ := x
  · obtain ⟨u, u', y⟩ := each
    simp only [evaluate_decides, Check.at_bind, Check.at_liftM, Option.bind_some] at y
    have y₁ := Option.isSome_of_isSome_bind y
    obtain ⟨_, z⟩ := Option.isSome_iff_exists.1 y₁
    rw [z, Option.bind_some] at y
    have one := linked u y₁; have two := linked u' (Option.isSome_of_isSome_bind y)
    rw [a] at one; rw [b, ← show strings.safeguardCommitment = _ from good] at two
    refine (evaluate_bind ..).trans ((evaluate_bind ..).trans (Bool.and_eq_true_iff.2 ⟨(evaluate_bind ..).trans ?_, (evaluate_bind ..).trans ?_⟩))
    exacts [Bool.and_eq_true_iff.2 ⟨decide_eq_true rfl, one⟩, Bool.and_eq_true_iff.2 ⟨decide_eq_true (Eq.symm good), two⟩]
  · have now : (List.filterMap (fun y => y.2.getLeft?) (l.map fun y => (F.e y.1, answer v.key y.1 y.2))).getLastD (shown P v.key) = shown P (v.key.1, strings) := by rw [List.filterMap_map]; exact good.1
    erw [now]
    refine List.forall₂_map_left_iff.2 ((List.forall₂_and_left _ _).2 ⟨good.2, each.2⟩ |>.imp fun ⟨i, r⟩ ⟨client, opening⟩ ⟨e, _, y⟩ => ?_)
    have := ((Proved.checkAllInSteps ..).1 y).2.2.2.2
    rw [← each.1, ← show request (unwire r) = r from e] at this
    show (P.verifyRequest (keys.2 p).2.1 _ _ _ _ _).evaluate h = true
    rw [(made mk p).2]; exact this
end Proofs.Family.Staged
