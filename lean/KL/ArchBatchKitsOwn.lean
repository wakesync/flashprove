-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKitsOwn.lean: batches for kits where commitments are digests: all properties, from those below and the game on digests. After KL/KeyedGOwnByKitProof and KL/ArchBatchSecure. -/
import KL.ArchBatchKitsWrap
import KL.ArchBatchPlaces
import KL.ArchBatchMoved
noncomputable section
namespace KL.Keyed.InBatches.Kits
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted MeasureTheory
open CommitAndProve (OracleAlgorithm prob BatchOf allMarked run_eachMarked allMarked_mono allMarked_mem)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound
open Keyed.Kits (Seals Outers)
open KL.Keyed.Kits.Outers (Held)
open KL.Keyed.Kits.Outers.Own (Digests VerifierKey modelDigest masterDigest modelOf safeguardOf checkModelAt checkSafeguardAt checkAt)
open KL.Keyed.Kits.Outers.Own.Proof (checkAt_iff eachGiven_iff master_ofFn cut_joined someFile)
open KL.Keyed.Kits.Outers.Own.ByKit (checkLink joined_iff lastStep_iff)
open KL.Keyed.InBatches.Proof (batchStep batchStep_iff linked_run)
local notation "Det" => DeterministicOracleAlgorithm
attribute [local irreducible] endRule
variable {K : Keyed.Kits} {Key : Type} (Y : K.Outers) (provider : Y.Made → K.Provider) (key : Key → Y.seals.Place) (index : Det (Key → Paths.Indexed Y.Tag))
abbrev ownLinked := ((ownBatches Y provider key index).linkingByKey (ownLinks Y provider key index)).argument fun name => (key name).1
namespace Proof
/-- The keys without links, from the indexes of batches and of commit proofs. -/
def ownKeys (made : (Key → Paths.Indexed Y.Tag) × Y.Made) : (own Y provider key index).Keys :=
  Outers.Own.keys Y provider (zero key) index ((Y.ahead provider (zero key) index).keys (Seals.Proof.keys Y.seals _ (zero key) index endRule made.1) (Y.keysOf made.2))
def relays : Relays (aheadLinked Y provider key index) (ownLinked Y provider key index) where
  keys below := Argument.Keys.withGroups (A := (ownBatches Y provider key index).argument) (fun name => (key name).1) (Outers.Own.keys Y provider (zero key) index (below.1, fun name => ((below.2 name).1.2, (below.2 name).2.2)))
  published p := (([(p.1.1 0).1], (some <| Outers.Own.joined (K := K) p.1.1 p.1.2 ·)), .ofFn fun master => (p.2.1 (K.keeper master)).1, (some <| Outers.Own.joined (K := K) p.2.1 p.2.2 ·))
  proof p name := Sum.map id (Prod.map id fun π => (((Outers.Own.joined (K := K) p.1.1 p.1.2 (key name).1, Outers.Own.joined (K := K) p.2.1 p.2.2 (key name).1), π.1), π.2))
  state p s := (s.1, (Outers.Own.joined (K := K) p.1.1 p.1.2, Outers.Own.joined (K := K) p.2.1 p.2.2), s.2)
variable {Y provider key index} {h : Hash}
abbrev scored (vk : VerifierKey Y) (score : ℕ) : VerifierKey Y := ⟨((vk.1.1.1, score), vk.1.2), vk.2⟩
/-- What step 7 with links says. -/
def ownStep (h : Hash) (keys : Held K × Held K) (kit : K.Kit) (vk : VerifierKey Y) (c c' : Digests) : Option (BatchOf Asked) → Link ⊕ (Option Link × ((Bytes × Bytes) × Shared) × List Own) → Bool
  | none, .inl link => (Check.at h (checkLink keys kit c c' link)).isSome
  | some batch, .inr (none, π) => allMarked (fun r o => (Check.at h (checkAt (scored vk r.score) c c' none r.request (π.1.1, proofFor π.1.2 o))).isSome) batch.marked π.2
  | some batch, .inr (some link, π) => (Check.at h (checkLink keys kit c c' link)).isSome && allMarked (fun r o => (Check.at h (checkAt (scored vk r.score) c c' (some link.1) r.request (π.1.1, proofFor π.1.2 o))).isSome) batch.marked π.2
  | _, _ => false
theorem ownStep_iff {keys kit} {vk : VerifierKey Y} {c c' batch link π} : ownStep h keys kit vk c c' (some batch) (.inr (link, π)) = true ↔ (∀ l ∈ link, Check.at h (checkLink keys kit c c' l) = some ()) ∧
    allMarked (fun r o => (Check.at h (checkAt (scored vk r.score) c c' (link.map (·.1)) r.request (π.1.1, proofFor π.1.2 o))).isSome) batch.marked π.2 := by
  cases link
  · exact ⟨fun k => ⟨nofun, k⟩, And.right⟩
  · simp only [ownStep, Bool.and_eq_true, isSome_unit, Option.mem_def, Option.some.injEq, forall_eq', Option.map_some]
theorem run_own (f : Hash) (keys kit vk c c') : ∀ batch π, ((ownLinked Y provider key index).verify ((keys, kit), vk) c c' batch π).run f = .pure (ownStep (endRule.on f) (fun kit => (keys.1.2 kit).1, fun kit => (keys.2.2 kit).1) kit vk c c' batch π)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => linked_run (run_eachMarked (fun _ _ => run_decides ..) ..)
  | none, .inr _ | some _, .inl _ => rfl
theorem own_index : (own Y provider key index).index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (ownKeys Y provider key index made)) := by
  simp only [own, Outers.Own.argument, CommitKeys.argument, Seals.argumentBy, Outers.ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem own_run (f) : (own Y provider key index).index.run f = .pure (some (ownKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f)))) := by
  rw [own_index]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl
variable (Y provider key index) in
def allKeys (made : (Key → Paths.Indexed Y.Tag) × Y.Made) : (ownLinked Y provider key index).Keys := Argument.Keys.withGroups (A := (ownBatches Y provider key index).argument) (fun name => (key name).1) (ownKeys Y provider key index made)
theorem index_eq : (ownLinked Y provider key index).index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (allKeys Y provider key index made)) :=
  (congrArg (OracleAlgorithm.bind · _) own_index).trans (CommitAndProve.Preprocessing.Proof.bind_assoc ..)
variable (Y provider key index) in
def aheadKeys (made : (Key → Paths.Indexed Y.Tag) × Y.Made) : (aheadLinked Y provider key index).Keys :=
  Argument.Keys.withGroups (A := (ahead Y provider key index).argument) (fun name => (key name).1) ((ahead Y provider key index).keys (Seals.Proof.keys Y.seals (Y.serving provider) (zero key) index endRule made.1) (Y.keysOf made.2))
theorem ahead_index : (aheadLinked Y provider key index).index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (aheadKeys Y provider key index made)) := by
  simp only [LinkingByKey.argument, CommitKeys.argument, Batching.argument, sealed, Seals.argumentBy, ahead, Outers.ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem prove_eq (f ck kit) (pk : (Y.seals.Place × ℕ) × Paths.Indexed Y.Tag) (files s batch) : ((ownLinked Y provider key index).prove ((ck, kit), pk) (s.1, files, s.2) (some batch)).run f =
    (((aheadLinked Y provider key index).prove ((ck, kit), pk) s (some batch)).run f).map fun o => (Sum.map id (Prod.map id fun π => (((files.1 pk.1.1.1, files.2 pk.1.1.1), π.1), π.2)) o.1, o.2.1, files, o.2.2) := by
  refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) (CommitAndProve.run_bind ..)))).trans (Eq.symm ?_))
  refine (congrArg (PMF.map _) ((CommitAndProve.run_bind ..).trans (congrArg (PMF.bind · _) (CommitAndProve.run_bind ..)))).trans ?_
  simp only [OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
theorem runs (f) : (relays Y provider key index).Runs f (aheadKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f))) := by
  refine ⟨?_, ?_, fun model guard => ?_, fun p s name request => ?_⟩
  · rw [ahead_index]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl
  · rw [index_eq]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl
  · simp only [Argument.commits, LinkingByKey.argument, Batching.argument, own, Outers.Own.argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (CommitAndProve.run_bind ..)).trans ((PMF.bind_bind ..).trans (Eq.symm ((congrArg (PMF.map _) (CommitAndProve.run_bind ..)).trans ((PMF.map_bind ..).trans ?_)))))
      exact congrArg _ (funext fun _ => (PMF.pure_map ..).trans (Eq.symm ((PMF.pure_bind ..).trans rfl)))
    · exact prove_eq f _ (key name).1 (zero key name, _) _ s _
def relaySimulates (S : (aheadLinks Y provider key index).Simulator Unit) : (relays Y provider key index).Simulates (S.linked _) ((ownSimulator Y provider key index S).linked _) where
  state p s := (s.1, (Outers.Own.joined (K := K) p.1.1 p.1.2, Outers.Own.joined (K := K) p.2.1 p.2.2), s.2)
  start := by
    simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  answer _ _ _ := by simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp]; rfl
  prove _ _ x shown := by obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [LinkingByKey.Simulator.linked, ownSimulator, PMF.map_comp] <;> rfl
theorem scored_iff {vk : VerifierKey Y} {score c c'} {link : Option Link} {request files proof} : Check.at h (checkAt (scored vk score) c c' (link.map (·.1)) request (files, proof)) = some () ↔
    let kit := vk.1.1.1.1; let model := (modelOf kit c files.1).1; let guard := (safeguardOf kit c' files.2).1
    (Check.at h (checkModelAt kit vk.2.1 c files.1) = some () ∧ Check.at h (checkSafeguardAt kit vk.2.2 c' files.2) = some ()) ∧
    Check.at h (Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (vk.1.1.1.2, vk.1.2.1) vk.1.2.2 score (model.1, link.elim model.2 (·.1.1)) (guard.1, link.elim guard.2 (·.1.2)) request proof) = some () := by
  cases link <;> exact checkAt_iff
attribute [local irreducible] checkAt Indexed.checkRequest
/-- What passes below passes on digests, with the joined files. -/
theorem relayed {keys : Held K × Held K} {vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes} {c c' : Digests} {files : Bytes × Bytes} {model guard : Sealed × Bytes} : let kit := vk.1.1.1
    modelOf kit c files.1 = model → safeguardOf kit c' files.2 = guard → Check.at h (checkModelAt kit (keys.1 kit) c files.1) = some () → Check.at h (checkSafeguardAt kit (keys.2 kit) c' files.2) = some () → ∀ batch π,
    batchStep h (fun m g l => Once.checkLinks (K.part kit) (keys.1 kit, keys.2 kit) m g l.1 l.2) (fun m g r => Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (vk.1.1.2, vk.2.1) vk.2.2 r.score m g r.request) model.1 guard.1 batch π →
      ownStep h keys kit ⟨vk, keys.1 kit, keys.2 kit⟩ c c' batch (Sum.map id (Prod.map id fun π => ((files, π.1), π.2)) π) := by
  rintro kit rfl rfl u v batch π yes
  match batch, π, yes with
  | none, .inl _, yes => exact yes
  | some _, .inr (link, _), yes =>
    obtain ⟨x, y⟩ := batchStep_iff.1 yes
    refine ownStep_iff.2 ⟨x, allMarked_mono (fun r o k => ?_) _ _ y⟩
    exact isSome_unit.2 (scored_iff.2 ⟨⟨u, v⟩, isSome_unit.1 k⟩)
theorem relay_passes (f : Hash) (ck : (Unit × Y.CommitKey) × Unit × Y.CommitKey) (vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes) {c c' : Digests} {files : Bytes × Bytes} {model guard : K.Kit → Sealed} {π π' : K.Kit → Bytes} : let kit := vk.1.1.1; let h := endRule.on f
    modelOf kit c files.1 = (model kit, π kit) → safeguardOf kit c' files.2 = (guard kit, π' kit) → Check.at h (checkModelAt kit (ck.1.2 kit).1 c files.1) = some () → Check.at h (checkSafeguardAt kit (ck.2.2 kit).1 c' files.2) = some () → ∀ batch proof,
    CommitAndProve.Preprocessing.Passes f ((aheadLinked Y provider key index).verify ((ck, kit), vk) model guard batch proof) →
      CommitAndProve.Preprocessing.Passes f ((ownLinked Y provider key index).verify ((ck, kit), ⟨vk, (ck.1.2 kit).1, (ck.2.2 kit).1⟩) c c' batch (Sum.map id (Prod.map id fun π => ((files, π.1), π.2)) proof)) := fun e e' u v _ _ yes =>
  (Indexed.Proof.passes_iff (run_own f ck ..)).2 (relayed (keys := (fun kit => (ck.1.2 kit).1, fun kit => (ck.2.2 kit).1)) e e' u v _ _ ((Indexed.Proof.passes_iff (run_ahead f ck vk ..)).1 yes))
theorem opens_eq (keeps : ∀ master, K.guardOf (K.keeper master) = master) (f names model guard) :
    ((ownLinked Y provider key index).opens ((relays Y provider key index).keys names).1 model guard).run f = ((aheadLinked Y provider key index).opens names.1 model guard).run f := by
  simp only [Argument.opens, LinkingByKey.argument, Batching.argument, own, Outers.Own.argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, master_ofFn]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun x => congrArg (PMF.bind · _) ?_)))
  simp only [CommitKeys.argument, sealed, Seals.argumentBy, Keyed.Kits.argument, keeps]
end Proof
open KL.Keyed.InBatches.Kits.Proof
attribute [local irreducible] checkAt Indexed.checkRequest
variable {Y provider key index}
section
variable {R : Relation Key K.Model K.Safeguards (Option (BatchOf Asked)) (Option Unit)} {budget}
theorem ownServes (keeps : ∀ master, K.guardOf (K.keeper master) = master) {α} (below : Completeness R (aheadLinked Y provider key index) budget α) : Completeness R (ownLinked Y provider key index) budget α := by
  refine Relays.completeness below fun f => ⟨_, runs f, opens_eq keeps f _, fun p => ?_⟩
  intro q keys a b
  replace a := Outers.Proof.model_iff.1 (CommitKeys.decides_iff.1 a); replace b := Outers.Proof.safeguards_iff.1 (CommitKeys.decides_iff.1 b)
  have e kit : modelOf kit q.1.1 (Outers.Own.joined (K := K) p.1.1 p.1.2 kit) = (p.1.1 kit, p.1.2 kit) := cut_joined (a kit).1 (Once.Proof.under_iff.1 (a kit).2).1.2
  have d kit : masterDigest q.2.1 (K.guardOf kit) = (p.2.1 kit).1 := (congrFun (master_ofFn _) _).trans (b kit).1.symm
  have e' kit : safeguardOf kit q.2.1 (Outers.Own.joined (K := K) p.2.1 p.2.2 kit) = (p.2.1 kit, p.2.2 kit) := cut_joined (d kit).symm (Once.Proof.under_iff.1 (b kit).2).1.2
  have u kit : Check.at (endRule.on f) (checkModelAt kit (keys.1.1.2 kit).1 q.1.1 (Outers.Own.joined (K := K) p.1.1 p.1.2 kit)) = some () := by rw [checkModelAt, e]; exact (a kit).2
  have v kit : Check.at (endRule.on f) (checkSafeguardAt kit (keys.1.2.2 kit).1 q.2.1 (Outers.Own.joined (K := K) p.2.1 p.2.2 kit)) = some () := by rw [checkSafeguardAt, e']; exact (b kit).2
  refine ⟨⟨CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact u kit⟩), CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact v kit⟩)⟩, fun name request π yes => ?_⟩
  exact relay_passes f keys.1 (zero key name, _, _) (e _) (e' _) (u _) (v _) _ _ yes
theorem ownHides {S : (aheadLinks Y provider key index).Simulator Unit} {ζ} (below : ZeroKnowledge R (aheadLinked Y provider key index) budget (S.linked _) ζ) :
    ZeroKnowledge R (ownLinked Y provider key index) budget ((ownSimulator Y provider key index S).linked _) ζ := Relays.zeroKnowledge (fun f => ⟨_, runs f⟩) (relaySimulates S) below
end
section
variable {model safeguards}
/-- Games on the commitments are those of single requests. -/
theorem sameGame {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} : let E := Outers.Own.extractor Y provider (zero key) index model safeguards
    CheatsAtMost (Outers.Own.ByKit.linked Y provider (zero key) index) (LinkingByKey.extractor _ _ E) judge Wrong ε → CheatsAtMost (ownLinked Y provider key index) (LinkingByKey.extractor _ _ ⟨E.model, E.safeguards⟩) judge Wrong ε := fun k a b St c p x y => by
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (k a b St c p x y)
  exact congrArg (Outers.Own.ByKit.linked Y provider (zero key) index).index.withTrace.bind (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl)
theorem ownBinding {β} : let E := Outers.Own.extractor Y provider (zero key) index model safeguards
    Binding (Outers.Own.ByKit.linked Y provider (zero key) index) (LinkingByKey.extractor _ _ E) β → Binding (ownLinked Y provider key index) (LinkingByKey.extractor _ _ ⟨E.model, E.safeguards⟩) β :=
  fun k => ⟨(sameGame k.1 :), (sameGame k.2 :), (sameGame k.3 :), (sameGame k.4 :)⟩
variable {takes e e' Valid IsVerdict} {ε : ℕ → ℝ≥0∞} (joins : K.JoinsAlone e e' model safeguards) (honest : Y.Honest takes)
  (game : OnDigests ((Once.both index Y.make).underRule endRule) (fun h (c : K.Told) log (x : Σ kit, Y.Brought kit) => Y.WrongAt takes e e' Valid IsVerdict h x.1 (K.under c x.1) log x.2) ε)
  (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {R : Relation Key K.Model K.Safeguards Asked Unit} {room}
  (right : ∀ name w s (r : Asked), let kit := (key name).1; let m := (key name).2; let x := r.score :: r.words
    Valid kit m (K.weights w kit) x r.reply → (∀ b ∈ r.bits, IsVerdict kit m (K.weights w kit) (K.safeguard s kit) x r.reply b) → R.holds name w s r)
  (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((Y.outer (key name).1).inner.take ((key name).2, made.tag) made.sealed) = some ())
include joins honest game has right taken in
attribute [local irreducible] ownStep in
/-- **Soundness**: each marked request is right. -/
theorem ownSound : let E := Outers.Own.extractor Y provider (zero key) index model safeguards
    Soundness (R.inBatches room fun _ _ _ _ => ()).withLinks (ownLinked Y provider key index) (LinkingByKey.extractor _ _ ⟨E.model, E.safeguards⟩) fun a b => ε (a + b) := by
  refine Indexed.Proof.cheats_of index_eq (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (run_own ..)) fun a b St committer prover few few' => ?_
  let sent (c : (Digests × Digests × ((Key → Paths.Indexed Y.Tag) × Y.Made) × St) × QueryLog)
      (x : Key × ((K.Kit → Option Bytes) × (K.Kit → Option Bytes)) × Option (BatchOf Asked) × (Link ⊕ (Option Link × ((Bytes × Bytes) × Shared) × List Own))) : Σ kit, Y.Brought kit :=
    let made := c.1.2.2.1; let kit := (key x.1).1; let mine := made.1 x.1
    if bad : ∃ y : Option Link × ((Bytes × Bytes) × Shared) × Asked × Own, (∃ batch ∈ x.2.2.1, ∃ parts, x.2.2.2 = .inr (y.1, y.2.1, parts) ∧ ∃ i : ℕ, (∃ m ∈ batch.marked[i]?, m.1 = y.2.2.1) ∧ parts[i]? = some y.2.2.2) ∧
        ¬∃ w ∈ model (modelDigest c.1.1) c.2, ∃ s ∈ safeguards (masterDigest c.1.2.1) c.2, R.holds x.1 w s y.2.2.1 then let y := bad.choose; let proof := proofFor y.2.1.2 y.2.2.2
      ⟨kit, .inr (y.2.2.1.score :: y.2.2.1.words, y.2.2.1.reply, (((key x.1).2, mine.tag), (Y.outer kit).pack (key x.1).2 mine.sealed (made.2 kit), whole (modelOf kit c.1.1 y.2.1.1.1) (safeguardOf kit c.1.2.1 y.2.1.1.2) proof, linkFiles y.1), proof.evidence)⟩
    else if model (modelDigest c.1.1) c.2 = none then someFile made.2 false x.2.1.1 else someFile made.2 true x.2.1.2
  refine le_trans (lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (game a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (modelDigest c.1, masterDigest c.2.1)) sent).2
  rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨e₀, yes, wrong⟩
  simp only [Bool.and_eq_true, isSome_unit] at yes
  obtain rfl : made = _ := e₀.trans (Once.Proof.both_eq ..)
  change ¬∃ w ∈ model (modelDigest cm) log, ∃ s ∈ safeguards (masterDigest cm') log, ∀ r ∈ request, ∀ m ∈ BatchOf.marked r, R.holds name w s m.1 at wrong
  generalize HashRule.on endRule hash = h at yes ⊢
  let Lost (x : Σ kit, Y.Brought kit) := Y.WrongAt takes e e' Valid IsVerdict h x.1 (K.under (modelDigest cm, masterDigest cm') x.1) log x.2
  change Lost (dite ..)
  split <;> rename_i bad
  · obtain ⟨⟨batch, rfl, parts, e₁, i, ⟨m, sits, is⟩, mine⟩, no⟩ := bad.choose_spec
    generalize bad.choose = y at *
    obtain ⟨link, shared, asked, part⟩ := y
    obtain rfl : proof = _ := e₁
    obtain ⟨linked, last⟩ := ownStep_iff.1 yes.2
    obtain ⟨_, o, last⟩ := allMarked_mem last i m sits
    obtain rfl := Option.some.inj (mine.symm.trans o); subst is
    let kit := (key name).1; let made := Y.make.evaluate h
    have ok : (Y.outer kit).Honest h (made kit) := by dsimp only [made]; rw [Outers.Proof.make_eq]; exact (honest ..).1
    obtain ⟨-, -, client, bits⟩ := (joined_iff (keys := (fun j => ((Y.outer j).keys (made j)).1, fun j => ((Y.outer j).keys (made j)).2)) (vk := ((key name, m.1.score), (index.evaluate h name).tag, (index.evaluate h name).sealed))
      (proof := (shared.1, proofFor shared.2 part)) has (taken h name) (ok.own (_, _) _ (taken h name))).1 (lastStep_iff.2 ⟨linked, isSome_unit.1 last⟩)
    refine ⟨⟨rfl, isSome_unit.1 client⟩, fun ⟨w, u, g, v, x, y⟩ => ?_⟩
    obtain ⟨w, u', rfl⟩ := joins.weights _ _ _ w u; obtain ⟨s, v', rfl⟩ := joins.safeguard _ (masterDigest cm') _ g v
    exact no ⟨w, u', s, v', right _ _ _ _ x fun b m => y b (bits b m)⟩
  split; · exact Outers.Own.Proof.noModel (Valid := Valid) (IsVerdict := IsVerdict) joins honest yes.1.1 ‹_›
  obtain ⟨w, u⟩ := Option.ne_none_iff_exists'.1 ‹_›
  refine Outers.Own.Proof.noSafeguards (Valid := Valid) (IsVerdict := IsVerdict) joins honest yes.1.2 (Option.eq_none_iff_forall_ne_some.2 fun s v => wrong ⟨w, u, s, v, ?_⟩)
  rintro batch rfl m mem
  obtain _ | ⟨link, shared, parts⟩ := proof; · unfold ownStep at yes; cases yes.2
  obtain ⟨i, sits⟩ := List.mem_iff_getElem?.1 mem
  obtain ⟨part, o, -⟩ := allMarked_mem (ownStep_iff.1 yes.2).2 i m sits
  by_contra no
  refine bad ⟨(link, shared, m.1, part), ⟨batch, rfl, parts, rfl, i, ⟨m, sits, rfl⟩, o⟩, fun ⟨w', u', s', v', k⟩ => no ?_⟩
  cases u.symm.trans u'; cases v.symm.trans v'; exact k
end

/-! ## One request at each place -/

section
variable {model safeguards inner count} {first n : ℕ} (slotted : ∀ kit mode, Slotted ((K.modes kit).at (Y.place kit mode))) (short : FewAlg (Once.both index Y.make) first Any)
  (few : ∀ kit mode sealed cs files kept, Few (((Y.outer kit).inner.key mode sealed).batch cs files kept) n Any) (small : first ≤ 2 ^ 53 + 2 ^ 50 ∧ n ≤ 2 ^ 50)
include slotted short few small
theorem pairs {Answer : Type} (heads : Answer → Option (Bytes × Bytes)) (read : Answer → Key × ((Bytes × Bytes) × Shared) × (Asked × Own) × Asked × Own) : let X := batched Y provider key index model safeguards inner count
    CheatsAtMost X.argument X.extractor (fun keys c c' x => let z := read x; let check (one : Asked × Own) := decides (checkAt (scored (keys.2 z.1).2 one.1.score) c c' (heads x) one.1.request (z.2.1.1, proofFor z.2.1.2 one.2))
      (check z.2.2.1).bind fun a => (check z.2.2.2).bind fun b => .pure (a && b)) (fun _ _ x => let z := read x; placeOf z.2.2.1.2 = placeOf z.2.2.2.2 ∧ ¬z.2.2.1.1.Same z.2.2.2.1) fun a b => Final.indexedError (a + b) := by
  intro X
  let check h (made : (Key → Paths.Indexed Y.Tag) × Y.Made) c c' x (one : Asked × Own) := let z := read x
    (Check.at (endRule.on h) (checkAt (scored ((ownKeys Y provider key index made).2 z.1).2 one.1.score) c c' (heads x) one.1.request (z.2.1.1, proofFor z.2.1.2 one.2))).isSome
  refine Indexed.Proof.cheats_of (A := X.argument) own_index (tells := fun h made c c' x => check h made c c' x (read x).2.2.1 && check h made c c' x (read x).2.2.2) (fun hash made cm cm' x => linked_run (run_decides ..)) fun a b St committer prover u v => ?_
  refine le_trans (le_trans (lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (rareAfter short u (fun c => v c.2.2)
    (fun c x => let z := read x; let kit := (key z.1).1; let made := c.2.2.1.1 z.1; let m := (modelOf kit c.1 z.2.1.1.1).1; let g := (safeguardOf kit c.2.1 z.2.1.1.2).1
      pairCheck _ (sharedCheck (K.part kit) (Y.outer kit).inner ((key z.1).2, made.tag) made.sealed (m.1, (heads x).elim m.2 (·.1)) (g.1, (heads x).elim g.2 (·.2)) z.2.1.2) z.2.2.1 z.2.2.2) (fun _ _ => few_pair (slotted _ _) (few_shared (few _) ..) ..)
    (fun x => let z := read x; placeOf z.2.2.1.2 = placeOf z.2.2.2.2 ∧ ¬z.2.2.1.1.Same z.2.2.2.1) fun _ _ _ _ _ good run logged bad => bad.2 (pair_same (slotted _ _) good run logged bad.1)))
    ((add_le_add (collision_mono (by omega)) le_rfl).trans (Final.Keyed.Proof.opensWithin (first := 2 ^ 54) le_rfl (a + b)))
  rintro z ⟨-, yes, bad⟩
  replace yes := (Bool.and_eq_true ..).mp yes
  exact ⟨passes_pair (checkAt_iff.1 (isSome_unit.1 yes.1)).2 (checkAt_iff.1 (isSome_unit.1 yes.2)).2, bad⟩
theorem sameAtEachPlace : let X := batched Y provider key index model safeguards inner count; X.batching.SameAtEachPlace X.extractor Asked.Same fun a b => Final.indexedError (a + b) :=
  pairs slotted short few small (fun _ => none) id
theorem sameOnLinks : let X := batched Y provider key index model safeguards inner count; X.batching.SameOnLinks X.linking X.extractor Asked.Same fun a b => Final.indexedError (a + b) :=
  pairs slotted short few small (fun x : (Bytes × Bytes) × _ => some x.1) Prod.snd
end
theorem ownBlind {model safeguards inner count} : (batched Y provider key index model safeguards inner count).simulator.toSimulator.ReadsOnly BatchOf.marked := fun _ _ _ _ _ e => by
  simp only [batched, ownSimulator, aheadSimulator, CommitKeys.simulatorByKey, sealedSimulator, directSimulator, e]
theorem ownGivesKeys : (own Y provider key index).GivesKeys := fun f => by
  rw [CommitAndProve.PrCoins, own_run, CommitAndProve.prob_pure]; exact if_neg nofun
end KL.Keyed.InBatches.Kits
