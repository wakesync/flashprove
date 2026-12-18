-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedRootSteps.lean: batches under a pinned root hide after given answers, fall to the games on digests of single requests, and hold one request at each place. No files are named. After KL/PickedRootWraps, PickedPinnedFalls and ArchBatchRootSound. -/
import KL.ArchBatchPickedKeyed
import KL.ArchBatchRootHides
import KL.ArchBatchRootSound
import KL.PickedPinnedFalls
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Rooted
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted Given
open CommitAndProve (BatchOf OracleAlgorithm Trace)
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open KL.Picked (FallsByKey Forged madePinned)
open Keyed.Proof.Sound Indexed.Proof
open Keyed.Kits (Seals Outers)
open Keyed.Kits.Root (Twinned KitFiles checkOwn commitKeys)
open InBatches.Kits (budgetOf)
open InBatches.Kits.Proof (Brief brief_of)
open KL.Keyed.InBatches.Rooted.Proof
local notation "Det" => DeterministicOracleAlgorithm
attribute [local irreducible] endRule
variable {K : Keyed.Kits} {R : K.Root} {Key : Type} {T : Steps R} {l : QueryLog}
section
open _root_.KL.Keyed.InBatches.Rooted.Proof.Hides
open KL.Keyed.InBatches.Proof.Hides (members_eq asks_short)
open KL.Keyed.InBatches.Loop (bounded)
variable {key : Key → K.Place} {Q : Relation Key R.Rows K.Safeguards (BatchOf Asked) Unit} {links N : K.Kit → ℕ} {turns count most parts each : ℕ} {admits : R.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
  {tells : R.Rows → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : R.BySlot} {error : ℝ≥0∞}
/-- Rooted.hidesBy, after given answers. -/
theorem directAt {P : R.Provider} {S : R.Rows → K.Safeguards → Service R.slotFace} (few : turns ≤ count ∧ count * each ≤ parts)
    (image : ∀ w s V Z, CommitAndProve.Preprocessing.Fair Q.withLinks (directLinked T P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (links kit) (N kit) turns) w s Z → ∀ hash,
      (realExp (directLinked T P key) w s V Z).run hash = (((S w s).world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u))
    (asked : ∀ w s name batch, Q.holds name w s batch → Q.takes name batch → (admits w s _ (key name).2 (batch.requests.map Asked.client) ∧ batch.length ≤ each) ∧ InBatches.Told (tells w s (key name).1) (key name).2 batch)
    (hides : ∀ w s, Hidden l inner.perAsk (S w s) (Keyed.Proof.Dealing.leak (tells w s)) (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) : let kit name := (key name).1
    HidesAt l Q.withLinks (directLinked T P key) (byGroup kit turns fun kit => renewing (links kit) (N kit) turns) ((directSimulator T P key inner count).linked kit) fun queries => if queries ≤ most then error else 1 := by
  intro _ w s t V Z fair bound
  dsimp only; split; swap; · exact Under.one
  let F := rebuilt V Z
  let run : Run R.slotFace (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits w s kit · requests)) count most parts) := ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map (rooted R key).batch = some batch from mem)
      · rfl
      · exact (congrArg (admits w s _ _) (members_eq ..)).mpr (asked w s name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.1,
    fun _ _ => bounded (each := each) _ Z (fun v x chosen => ⟨fewer Z fair few.1 v x chosen, by
      obtain ⟨name, _ | batch⟩ := x; · exact Nat.zero_le _
      exact (asks_short batch).trans (asked w s name batch ((fair _ _ chosen).1 batch rfl) ((fair _ _ chosen).2.1 batch rfl)).1.2⟩) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› (few.2.trans le_self_add), le_rfl⟩
  have once := (hides w s run).2
  dsimp only at once
  erw [ideal_eq V Z fair few.1 fun n b x y => (asked w s n b x y).2, Keyed.Proof.Hides.repeating_experiment _ _ _ _ once]
  exact (hides w s).under run _ (image w s V Z fair)
end
variable {first each turns : ℕ} {links N : K.Kit → ℕ} {Q : Relation Key R.Rows K.Safeguards (BatchOf Asked) Unit}
attribute [local irreducible] realExp idealExp in
theorem sealedAt {X : K.Seals} {P : R.Provider} {key : Key → X.Place} {index : Det (Key → Paths.Indexed X.Tag)} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (X.pasted place made heads proof) each Any)
    {S : ((directBatches T P (Kits.tagged X key)).linkingByKey (directLinks T P (Kits.tagged X key))).Simulator Unit} {ζ}
    (below : HidesAt l (withTags X.Tag Q).withLinks (directLinked T P (Kits.tagged X key)) (budgetOf (fun name => (Kits.tagged X key name).1) turns links N) (S.linked _) ζ) :
    HidesAt l Q.withLinks (sealedLinked T X P key index endRule) (budgetOf (fun name => (key name).1) turns links N) ((sealedSimulator T P X key index S).linked _) fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  obtain ⟨brief, brief'⟩ := brief_of short
  intro model guard t V Z fair bound
  rw [ideal_same endRule plainly]
  exact Under.ruled (fun h e => real_same brief brief' e.symm model guard V Z) (HidesAt.wraps (X := wraps T P key brief turns) (carries brief) (simulates brief S) below model guard t V Z fair bound)
variable {Y : K.Outers} {compare : Twinned Y} {P : R.Providers Y.Made} {key : Key → Y.seals.Place} {index : Det (Key → Paths.Indexed Y.Tag)}
  {rows : Commitment → QueryLog → Option R.Rows} {safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards} {inner : Trace 256 → R.BySlot} {count : ℕ}
variable (T compare P key index rows safeguards inner count) in
/-- **Rooted.batched**, with a simulator for each list of earlier queries. -/
def after : BatchedAfter 256 Key R.Rows K.Safeguards Asked Unit K.Kit := let X l := batched T compare P key index rows safeguards (inner l) count
  ⟨own T compare P key index, ownLinks T compare P key index, ownBatches T compare P key index, (X []).extractor, fun l => (X l).simulator⟩
theorem ownAt {n m} (short : FewAlg index first Any ∧ ∀ place made heads proof, FewAlg (Y.seals.pasted place made heads proof) each Any) (makes : FewAlg Y.make n Any)
    (pastes : ∀ kit (made own : Bool → Paths.Indexed Y.Tag), let M := K.modes kit; let keys := (Y.outer kit).keys made
      (∀ c π, FewAlg (Once.pasted M.model M.randomString (keys.1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted (K.part kit) M.randomString (keys.2, own true) c π) m Any) {ζ}
    (hidden : HidesAt l (withTags Y.Tag Q).withLinks (directLinked T (P.behind Y.make) (Kits.tagged Y.seals key)) (budgetOf (fun name => (Kits.tagged Y.seals key name).1) turns links N) ((directSimulator T _ _ (inner l) count).linked _) ζ) :
    HidesAt l Q.withLinks (ownLinked T compare P key index) (budgetOf (fun name => (key name).1) turns links N) (((after T compare P key index rows safeguards inner count).simulator l).linked _)
      fun q => ζ (q + (n + 2 * (n + (K.last + 1) * m)) + turns * each + first) + stuckAt l + stuckAt l :=
  HidesAt.relays (X := relays T compare P key index) (fun f => ⟨_, runs f⟩) (pinning _) (CommitKeys.ByKey.hidesAt (O := ahead T compare P key index) (fun f => ⟨_, below_run f⟩)
    (Keyed.Kits.Root.pastesFew (T := R) (compare := compare) (P := P) (key := Kits.zero key) (index := index) makes pastes) (sealedAt (X := Y.seals) (key := key) short hidden))
theorem plain {n} (plain : index.underRule endRule = index) (few : FewAlg index first Any) (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make) : Coinless (first + n) (own T compare P key index).index :=
  (Keyed.Kits.Root.plain (T := R) (compare := compare) (P := P) (key := Kits.zero key) plain few once).map _
theorem afterBlind : (after T compare P key index rows safeguards inner count).Blind := fun l => ownBlind (rows := rows) (safeguards := safeguards) (inner := inner l)
open KL.Keyed.Kits.Outers.Own (modelOf safeguardOf) in
open KL.Keyed.Kits.Outers.Own.Proof (checkAt_iff) in
/-- **One request at each place.** -/
theorem afterApart {n} (slotted : ∀ kit mode, Slotted ((K.modes kit).at (Y.place kit mode))) (few : ∀ kit mode sealed cs files kept, Few (((Y.outer kit).inner.key mode sealed).batch cs files kept) n Any) (small : n ≤ 2 ^ 50) :
    (after T compare P key index rows safeguards inner count).Apart Asked.Same (2 ^ 51) := by
  intro (vk : Keyed.Kits.Root.OwnKey Y) c c' (link : Option Link) (shared : (KitFiles × Bytes) × Shared) one other place apart
  let kit := vk.1.1.1.1.1; let m := (modelOf kit [shared.1.1.digest] shared.1.1.file).1; let g := (safeguardOf kit c' shared.1.2).1; let heads := link.map (·.1)
  refine ⟨⟨pairCheck _ (sharedCheck (K.part kit) (Y.outer kit).inner (vk.1.1.1.1.2, vk.1.1.2.1) vk.1.1.2.2 (m.1, heads.elim m.2 (·.1)) (g.1, heads.elim g.2 (·.2)) shared.2) one other,
    few_le (few_pair (slotted _ _) (few_shared (few _) ..) ..) (by omega), fun _ _ _ _ good run logged => apart (pair_same (slotted _ _) good run logged place)⟩, fun hash => ?_⟩
  intro passes a b
  have k (x : Asked × Own) (yes : passes x) : Check.at (endRule.on hash) (checkOwn compare (scored vk x.1.score) c c' shared.1 link x.1.request (proofFor shared.2 x.2)) = some () := by
    cases link <;> exact isSome_unit.1 ((PMF.mem_support_pure_iff ..).1 ((congrArg (true ∈ PMF.support ·) (run_decides ..)).mp yes)).symm
  exact passes_pair (checkAt_iff.1 (request_of (k one a))).2 (checkAt_iff.1 (request_of (k other b))).2
/-- **A client's check is that of a single request**, under the key that has the request's score. -/
theorem afterFalls {Sh U V W Z most loud all Ok Alone Other Other' Bad S provedBy} {Rel : Relation (Key × ℕ) R.Rows K.Safeguards Request Unit} {Q : Relation Key R.Rows K.Safeguards Asked Sh}
    (right : ∀ name r s (x : Asked), Rel.holds (name, x.score) r s x.request → Q.holds name r s x)
    (k : FallsByKey (U := U) (V := V) (W := W) (X := Z) (madePinned compare P (fun name : Key × ℕ => (key name.1, name.2)) (index.bind fun made => .done (made ·.1)) rows safeguards provedBy S) Rel (fun name => (key name.1).1) most loud all Ok Alone Other Other' Bad) :
    FallsByKey ((after T compare P key index rows safeguards inner count).one Sh) Q (fun name => (key name).1) most loud all Ok Alone Other Other' Bad := by
  obtain ⟨Held, step, keysOf, e, pays, name, few, ⟨⟨a, ka⟩, b, kb⟩, ⟨⟨c, kc⟩, d, kd⟩, f, kf⟩ := k
  let key' (name : Key × ℕ) := (key name.1, name.2); let I : Det (Key × ℕ → Paths.Indexed Y.Tag) := index.bind fun made => .done (made ·.1)
  let A := (Keyed.Kits.Root.pins compare P key' I).argument
  let down (keys : A.Keys) : (own T compare P key index).Keys := (keys.1, fun name => ((name, (keys.2 (name, 0)).1.2), (keys.2 (name, 0)).2))
  have same : (own T compare P key index).index = A.index.bind fun o => .pure (o.map down) := by
    rw [own_index, show A.index = _ from KL.Picked.index_pinned]
    refine Eq.trans ?_ (CommitAndProve.Preprocessing.Proof.bind_assoc ..).symm
    simp only [I, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
  refine ⟨Held, step, fun made => (keysOf made).map down, same.trans ((congrArg (OracleAlgorithm.bind · _) e).trans (CommitAndProve.Preprocessing.Proof.bind_assoc ..)), pays, name, few, ⟨⟨a, ?_⟩, b, ?_⟩, ⟨⟨c, ?_⟩, d, ?_⟩,
    fun made cm cm' log x => f made cm cm' log ((x.1, x.2.2.1.elim 0 (·.score)), x.2.1, x.2.2.1.map (·.request), x.2.2.2), ?_⟩ <;>
    intro hash ok made m keys n <;> obtain ⟨keys, u, rfl⟩ := Option.map_eq_some_iff.1 n
  exacts [ka hash ok made m keys u, kb hash ok made m keys u, kc hash ok made m keys u, kd hash ok made m keys u, by
    rintro cm cm' log ⟨name, π, request, proof⟩ yes no
    have honest : some keys ∈ (A.index.run hash).support := by
      erw [e, CommitAndProve.run_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨made, m, (PMF.mem_support_pure_iff ..).2 u.symm⟩
    erw [KL.Picked.index_pinned, CommitAndProve.run_bind, run_reading, PMF.pure_bind] at honest
    obtain rfl := Option.some.inj ((PMF.mem_support_pure_iff ..).1 honest)
    refine kf hash ok made m _ u cm cm' log _ ?_ fun ⟨w, i, s, j, y⟩ => no ⟨w, i, s, j, by rintro x rfl; exact right _ _ _ _ (y _ rfl)⟩
    rw [Once.Proof.both_eq, show I.evaluate _ = _ from through_evaluate_bind ..] at yes ⊢
    obtain _ | r := request <;> obtain _ | ⟨_ | _, _⟩ := proof <;> exact yes]
end KL.Keyed.InBatches.Rooted
