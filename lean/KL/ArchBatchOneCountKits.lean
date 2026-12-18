-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchOneCountKits.lean: batches for kits with one count. Step 5 reads all kits' files, and a link renews all kits. No line-up is named. After KL/KeyedOnceKitsGame and KL/ArchBatchKitsOwn. -/
import KL.ArchBatchOneCountStep
import KL.ArchBatchKitsOwn
import KL.ArchRequestSecure
noncomputable section
namespace KL.Keyed.InBatches.OneCount
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted MeasureTheory
open CommitAndProve (OracleAlgorithm prob BatchOf allMarked run_eachMarked allMarked_mono allMarked_mem eachMarked)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound Keyed.Proof.OneGame
open Keyed.Kits (Seals Outers)
open KL.Keyed.Kits.Outers (Held checkLinks checkModel checkSafeguards)
open KL.Keyed.InBatches.Proof (linked_run)
open KL.Keyed.InBatches.Kits (aheadLinks aheadLinked aheadSimulator)
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Keyed.Kits} {Key : Type} (Y : K.Outers) (provider : Y.Made → K.Provider) (key : Key → Y.seals.Place) (home : ∀ kit, Y.Mode kit) (index : Det (Key × Option K.Kit → Paths.Indexed Y.Tag))
/-- Names for the links of single kits. They serve the proofs; no key is given out for them. -/
def wide (name : Key × Option K.Kit) : Y.seals.Place := name.2.elim (key name.1) fun kit => ⟨kit, home kit⟩
abbrev lower := (Kits.ahead Y provider (wide Y key home) index).argument
def row : AtOnce.Row Key K.Kit ((Bytes × Bytes) × Bytes × Bytes) ((K.Kit → Bytes × Bytes) × (K.Kit → Bytes × Bytes)) :=
  ⟨fun name => (key name).1, 0, (List.finRange K.last).map Fin.succ, List.finRange_succ ▸ List.nodup_finRange _, fun kit => List.finRange_succ ▸ List.mem_finRange kit, default, fun held => ((held · |>.1), (held · |>.2)), fun w kit => (w.1 kit, w.2 kit), fun _ => rfl⟩
/-- **The argument**: that of Outers.named, with the score from the request. The state also counts the links. -/
def argument : Argument 256 Key K.Model K.Safeguards Asked := let A := Kits.sealed Y.seals (Y.serving provider) (wide Y key home) index endRule
  { AtOnce.counted (lower Y provider key home index) fun pk st batch => ((lower Y provider key home index).prove pk st.2 batch).bind fun o => .pure (o.1, st.1, o.2) with
    Proof := Keyed.Proof
    prove := fun pk st asked => (A.prove pk st.2 asked).bind fun o => .pure (o.1, st.1, o.2)
    verify := A.verify }
def batching : Batching (argument Y provider key home index) :=
  ⟨Shared, Own, fun pk st requests => ((Kits.belowBatches Y provider (wide Y key home) index).prove pk st.2 requests).bind fun o => .pure (o.1, st.1, o.2), proofFor, placeOf⟩
def stepSix : let A := lower Y provider key home index; A.ProverKey → ℕ × A.State → BatchOf Asked → OracleAlgorithm 256 (A.Proof × ℕ × A.State) := (batching Y provider key home index).argument.prove
def checkAll (ck : (Unit × Y.CommitKey) × Unit × Y.CommitKey) (model safeguard : K.Kit → Sealed) (link proof : K.Kit → Bytes × Bytes) : OracleAlgorithm 256 Bool :=
  decides (checkLinks (fun kit => (ck.1.2 kit).1, fun kit => (ck.2.2 kit).1) model safeguard link proof)
def checkOn (vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes) (model safeguard : K.Kit → Sealed) (link : K.Kit → Bytes × Bytes) (asked : Asked) (proof : Keyed.Proof) : OracleAlgorithm 256 Bool := let now := Seals.onLink (model, safeguard) link
  decides (Y.seals.checkAt ((vk.1.1, asked.score), vk.2) now.1 now.2 asked.request proof)
abbrev checkEach (vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes) (model safeguard : K.Kit → Sealed) (link : K.Kit → Bytes × Bytes) (batch : BatchOf Asked) (π : Shared × List Own) : OracleAlgorithm 256 Bool :=
  eachMarked (fun asked own => checkOn Y vk model safeguard link asked (proofFor π.1 own)) batch.marked π.2
abbrev whole := AtOnce.linking (aheadLinks Y provider (wide Y key home) index) (row Y key) (stepSix Y provider key home index) (checkAll Y) (checkEach Y)
/-- **A link** renews the kits one after the other. -/
def linking : Linking (argument Y provider key home index) := ⟨K.Kit → Bytes × Bytes, K.Kit → Bytes × Bytes, (whole Y provider key home index).renew, checkAll Y, checkOn Y⟩
def batched (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (inner : K.BySlot) (count : ℕ) : Batched 256 Key K.Model K.Safeguards Asked Unit :=
  let S := AtOnce.simulator (row Y key) (stepSix Y provider key home index) (checkAll Y) (checkEach Y) (aheadSimulator Y provider (wide Y key home) index inner count)
  ⟨argument Y provider key home index, linking Y provider key home index, batching Y provider key home index,
    ⟨fun _ sealed => model (sealed 0).1, fun _ sealed => safeguards fun master => (sealed (K.keeper master)).1⟩, ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩⟩

/-! ## Proofs -/

attribute [local irreducible] endRule
variable {Y provider key home index}
theorem below_eq : (row Y key).below = fun name => (wide Y key home name).1 := funext fun | (_, none) => rfl | (_, some _) => rfl
theorem long : (row Y key).all.length = K.last + 1 := by simp [row]
variable (Y provider key home index) in
def keysAt (made : (Key × Option K.Kit → Paths.Indexed Y.Tag) × Y.Made) : (argument Y provider key home index).Keys :=
  ((((), (Y.keysOf made.2).1), (), (Y.keysOf made.2).2), fun name => let own := made.1 (name, none); ((Kits.zero key name, own), Kits.zero key name, own.tag, own.sealed))
theorem index_eq : (argument Y provider key home index).index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (keysAt Y provider key home index made)) := by
  simp only [argument, AtOnce.counted, CommitKeys.argument, Batching.argument, Kits.sealed, Seals.argumentBy, Kits.ahead, Outers.ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem index_run (f) : (argument Y provider key home index).index.run f = .pure (some (keysAt Y provider key home index ((Once.both index Y.make).evaluate (endRule.on f)))) := by
  rw [index_eq]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl
variable (Y provider key home index) in
def allKeys (made : (Key × Option K.Kit → Paths.Indexed Y.Tag) × Y.Made) : (whole Y provider key home index).argument.Keys := Argument.Keys.withCommitKeys (A := argument Y provider key home index) (keysAt Y provider key home index made)
theorem linked_index : (whole Y provider key home index).argument.index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (allKeys Y provider key home index made)) :=
  (congrArg (OracleAlgorithm.bind · _) index_eq).trans (CommitAndProve.Preprocessing.Proof.bind_assoc ..)
theorem steady (f) : ∃ k, (lower Y provider key home index).index.run f = .pure (some k) := ⟨_, CommitKeys.index_run (Kits.Proof.below_run f)⟩
theorem proves (f pk n s r) : (stepSix Y provider key home index pk (n, s) r).run f = (((lower Y provider key home index).prove pk s r).run f).map fun o => (o.1, n, o.2) := by
  refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (CommitAndProve.run_bind ..)).trans (Eq.symm ((congrArg (PMF.map _) (CommitAndProve.run_bind ..)).trans ?_)))
  simp only [OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
section
variable {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit} {links N turns : ℕ}
theorem serves {α} (below : Completeness (AtOnce.named R).withLinks (aheadLinked Y provider (wide Y key home) index) (Kits.budgetOf (fun name => (wide Y key home name).1) (turns * (K.last + 1)) (fun _ => links) fun _ => N) α) :
    Completeness R.withLinks (whole Y provider key home index).argument (renewing links N turns) α := by
  refine AtOnce.completeness (A := lower Y provider key home index) (L := aheadLinks Y provider (wide Y key home) index) (X := row Y key) (prove := (stepSix Y provider key home index)) (check := checkAll Y) (on := checkEach Y) proves steady (fun f ck c c' w k => ?_) (fun f k e name c c' w r π => ?_) (below_eq (home := home)) long below
  · exact CommitKeys.decides_iff.2 (at_forM.2 fun kit _ => CommitKeys.decides_iff.1 (k kit))
  · obtain rfl := Option.some.inj (Once.Proof.pure_inj (e.symm.trans (CommitKeys.index_run (Kits.Proof.below_run f))))
    exact id
theorem hides {inner count ζ} (below : ZeroKnowledge (AtOnce.named R).withLinks (aheadLinked Y provider (wide Y key home) index) (Kits.budgetOf (fun name => (wide Y key home name).1) (turns * (K.last + 1)) (fun _ => links) fun _ => N)
      ((aheadSimulator Y provider (wide Y key home) index inner count).linked _) ζ) :
    ZeroKnowledge R.withLinks (whole Y provider key home index).argument (renewing links N turns) (AtOnce.simulator (L := aheadLinks Y provider (wide Y key home) index) (row Y key) (stepSix Y provider key home index) (checkAll Y) (checkEach Y) (aheadSimulator Y provider (wide Y key home) index inner count)).linked ζ :=
  AtOnce.zeroKnowledge (A := lower Y provider key home index) (L := aheadLinks Y provider (wide Y key home) index) (X := row Y key) (prove := (stepSix Y provider key home index)) (check := checkAll Y) (on := checkEach Y) proves steady (below_eq (home := home)) long below
end
variable {model : Commitment → QueryLog → Option K.Model} {safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards}
variable (Y provider key home index model safeguards) in
abbrev found : Extractor (whole Y provider key home index).argument := ⟨fun _ sealed => model (sealed 0).1, fun _ sealed => safeguards fun master => (sealed (K.keeper master)).1⟩
/-- Games on the commitments are those of single requests. -/
theorem bound {other : Y.Made → K.Provider} {inner count β} (k : let N := Y.named other (Kits.zero (wide Y key home)) index model safeguards inner count; Binding N.linking.argument (N.linking.extractor N.extractor) β) :
    Binding (whole Y provider key home index).argument (found Y provider key home index model safeguards) β := by
  let N := Y.named other (Kits.zero (wide Y key home)) index model safeguards inner count
  have same {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} (k : CheatsAtMost N.linking.argument (N.linking.extractor N.extractor) (fun keys => judge (keys.1, fun name => keys.2 (name, none))) Wrong β) :
      CheatsAtMost (whole Y provider key home index).argument (found Y provider key home index model safeguards) judge Wrong β := fun a b St c p x y => by
    refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (k a b St (fun keys => c (keys.1, fun name => keys.2 (name, none))) p (fun _ => x _) y)
    unfold Argument.withKeysAndTrace
    erw [linked_index, Outers.Proof.index_eq (Y := Y) (provider := other) (key := Kits.zero (wide Y key home)) (index := index), CommitAndProve.Preprocessing.Proof.withTrace_map, CommitAndProve.Preprocessing.Proof.withTrace_map, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.bind_assoc]
    rfl
  exact ⟨same k.1, same k.2, same k.3, same k.4⟩
section
variable {takes e e'} {Valid : ∀ kit, Y.Named kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, Y.Named kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop} {ε : ℕ → ℝ≥0∞} (joins : K.Joins e e' model safeguards) (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit))
  {Holds : Y.seals.Place → K.Model → List Token → List Token → Prop} {Tells : Y.seals.Place → K.Model → K.Safeguards → List Token → List Token → ℕ → Prop} {Admits : Y.seals.Place → List ClientRequest → Prop}
  (valid : ∀ kit m w x y, Valid kit m (K.weights w kit) x y → Holds ⟨kit, m.1.1⟩ w x y) (right : ∀ kit m w s x y v, IsVerdict kit m (K.weights w kit) (K.safeguard s kit) x y v → Tells ⟨kit, m.1.1⟩ w s x y v)
include joins has valid right
attribute [local irreducible] Outers.Proof.lastStep Once.Proof.lastStep in
/-- As Outers.rarely_wrong, where the request that is played follows the log. -/
theorem rarely {P D St Answer : Type} {pre : Det P} (game : Y.GameAt takes e e' Valid IsVerdict K.under pre ε)
    {committer : P → OracleAlgorithm 256 (D × St)} {prover : D × St → OracleAlgorithm 256 Answer} {a b : ℕ} (few : ∀ p, (committer p).QueryBound a) (few' : ∀ c, (prover c).QueryBound b)
    (cm cm' : D × St → K.Kit → Sealed) (brought : D × St → Answer → (Y.Tag × Bytes) × Y.Made) (place : Answer → Y.seals.Place) (files : Answer → (K.Kit → Bytes) × (K.Kit → Bytes))
    (told : (D × St) × QueryLog → Answer → Asked × Option (Keyed.Kits.Proof.Links K) × Keyed.Proof)
    {event : Hash → Set (((D × St) × QueryLog) × Answer)} (sub : ∀ hash, ∀ z ∈ event hash, let h := endRule.on hash; let y := brought z.1.1 z.2; let x := told z.1 z.2; let mode := (place z.2).2; let Z := Y.outer (place z.2).1
      let keys : Held K × Held K := (fun kit => ((Y.outer kit).keys (y.2 kit)).1, fun kit => ((Y.outer kit).keys (y.2 kit)).2); let all := Z.pack mode y.1.2 (y.2 (place z.2).1); let c := Keyed.Kits.Proof.told (cm z.1.1) (cm' z.1.1)
      ((∀ kit, Check.at h (takes kit (y.2 kit)) = some ()) ∧ Check.at h (Z.inner.take (mode, y.1.1) y.1.2) = some () ∧ Z.own mode all = y.1.2 ∧ Z.once mode all = Z.keys (y.2 (place z.2).1) ∧ Check.at h (Z.take mode all) = some ()) ∧
      (Check.at h (checkModel keys.1 (cm z.1.1) (files z.2).1) = some () ∧ Check.at h (checkSafeguards keys.2 (cm' z.1.1) (files z.2).2) = some ()) ∧
      ∀ w ∈ model c.1 z.1.2, ∀ s ∈ safeguards c.2 z.1.2, Outers.Proof.lastStep Y h keys ((place z.2, x.1.score), y.1) (cm z.1.1) (cm' z.1.1) (some x.1.request) (.inr x.2) = true ∧ ¬(relation id Holds Tells Admits).holds (place z.2) w s x.1) :
    ∫⁻ hash, prob (stages hash (pre.asExperimentStep.toCommitAndProve.bind committer) prover) (event hash) ∂uniformRandomOracle ≤ ε (a + b) := by
  let Fails (c : (D × St) × QueryLog) (y : K.Kit × Bool) : Prop := bif y.2 then e' y.1 (cm' c.1 (K.leader y.1)).1 c.2 = none else e y.1 (cm c.1 0).1 c.2 = none
  let sent (c : (D × St) × QueryLog) (z : Answer) : Σ kit, ((Bool → Paths.Indexed Y.Tag) × Bool × Bytes) ⊕ OneGame.Asked (Y.Named kit) := let x := told c z; let u := brought c.1 z
    if ∃ y, Fails c y then let y := Classical.epsilon (Fails c); ⟨y.1, .inl (u.2 y.1, y.2, bif y.2 then (cm' c.1 y.1).2 ++ (files z).2 y.1 else (cm c.1 y.1).2 ++ (files z).1 y.1)⟩ else let kit := (place z).1
      ⟨kit, .inr (askedOf ((((place z).2, u.1.1), (Y.outer kit).pack (place z).2 u.1.2 (u.2 kit)), x.1.score) (cm c.1 kit, (files z).1 kit) (cm' c.1 kit, (files z).2 kit) x.1.request (Sound.given (Keyed.Kits.Proof.narrow kit (.inr x.2))))⟩
  refine (GameOn.rare game few few' (fun c => Keyed.Kits.Proof.told (cm c) (cm' c)) sent).sub fun hash ⟨c, z⟩ m => ?_
  obtain ⟨⟨ok, taken, packed⟩, ⟨once, once'⟩, rest⟩ := sub hash _ m
  replace once := Outers.Proof.model_iff.1 once; replace once' := Outers.Proof.safeguards_iff.1 once'
  simp only [evaluate_underRule]
  generalize HashRule.on endRule hash = h at ok taken packed once once' rest
  let Lost (x : Σ kit, ((Bool → Paths.Indexed Y.Tag) × Bool × Bytes) ⊕ OneGame.Asked (Y.Named kit)) := let d := K.under (Keyed.Kits.Proof.told (cm c.1) (cm' c.1)) x.1
    lost (e x.1) (e' x.1) (Valid x.1) (IsVerdict x.1) d c.2 (x.2.map (·.2) id) ((Y.answer takes x.1 d x.2).evaluate h)
  change Lost (sent c z)
  by_cases some : ∃ y, Fails c y
  · refine (congrArg Lost (if_pos some)).mpr ?_
    have no := Classical.epsilon_spec some
    dsimp only
    generalize Classical.epsilon (Fails c) = y at no
    obtain ⟨kit, _ | _⟩ := y
    · exact ⟨Outers.Proof.alone_yes (ok kit) (by have := Once.Proof.loneFile (once kit).2; rwa [(once kit).1] at this), no⟩
    · exact ⟨Outers.Proof.alone_yes (ok kit) (by have := Once.Proof.loneFile (once' kit).2; rwa [(once' kit).1] at this), no⟩
  obtain ⟨w, u, all⟩ := joins.allWeights (cm c.1 0).1 c.2 fun kit no => some ⟨(kit, false), no⟩
  obtain ⟨s, v, all'⟩ := joins.allSafeguards (fun j => (cm' c.1 (K.keeper j)).1) c.2 fun kit no => some ⟨(kit, true), no⟩
  obtain ⟨last, wrong⟩ := rest w u s v
  refine (congrArg Lost (if_neg some)).mpr ?_
  dsimp only at taken packed once once' last wrong ⊢
  let kit := (place z).1; let x := told c z
  have k := Outers.Proof.asked_bad (takes := takes) (e := e) (e' := e') (Valid := Valid) (IsVerdict := IsVerdict) (log := c.2) (seals := (brought c.1 z).2 kit) (r := x.1.request) (π := Keyed.Kits.Proof.narrow kit (.inr x.2)) (scoreClass := x.1.score) (has kit)
    (model := (cm c.1 kit, (files z).1 kit)) (safeguard := (cm' c.1 kit, (files z).2 kit)) packed ⟨(once kit).2, (once' kit).2⟩ taken (Outers.Proof.lastStep_at last) fun ⟨w', a', s', b', x, y⟩ => by
    dsimp only at a' b'; rw [(once kit).1, all] at a'; rw [(once' kit).1] at b'; cases a'; cases b'.symm.trans (all' kit)
    exact wrong ⟨valid _ _ _ _ _ x, fun bits m => right _ _ _ _ _ _ _ (y bits m)⟩
  dsimp only at k; rw [(once kit).1, (once' kit).1] at k; exact k
omit joins has valid right in
variable (Y) in
/-- What step 7 with links says. -/
def allStep (h : Hash) (keys : Held K × Held K) (vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes) (model safeguard : K.Kit → Sealed) : Option (BatchOf Asked) → Keyed.Kits.Proof.Links K ⊕ (Option (Keyed.Kits.Proof.Links K) × Shared × List Own) → Bool
  | none, .inl link => (Check.at h (checkLinks keys model safeguard link.1 link.2)).isSome
  | some batch, .inr (none, π) => allMarked (fun r o => (Check.at h (Y.seals.checkAt ((vk.1.1, r.score), vk.2) model safeguard r.request (proofFor π.1 o))).isSome) batch.marked π.2
  | some batch, .inr (some link, π) => let now := Seals.onLink (model, safeguard) link.1
    (Check.at h (checkLinks keys model safeguard link.1 link.2)).isSome && allMarked (fun r o => (Check.at h (Y.seals.checkAt ((vk.1.1, r.score), vk.2) now.1 now.2 r.request (proofFor π.1 o))).isSome) batch.marked π.2
  | _, _ => false
omit joins has valid right in
theorem run_all (f : Hash) (ck vk c c') : ∀ batch π, ((whole Y provider key home index).argument.verify (ck, vk) c c' batch π).run f = .pure (allStep Y (endRule.on f) (fun kit => (ck.1.2 kit).1, fun kit => (ck.2.2 kit).1) vk c c' batch π)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => linked_run (run_eachMarked (fun _ _ => run_decides ..) ..)
  | none, .inr _ | some _, .inl _ => rfl
omit joins has valid right in
theorem oneOf {h keys vk c c'} {batch : BatchOf Asked} {link shared parts} (yes : allStep Y h keys vk c c' (some batch) (.inr (link, shared, parts)) = true) (i : ℕ) (m) (sits : m ∈ batch.marked[i]?) :
    ∃ o ∈ parts[i]?, Outers.Proof.lastStep Y h keys ((vk.1.1, m.1.score), vk.2) c c' (some m.1.request) (.inr (link, proofFor shared o)) = true := by
  cases link
  · exact allMarked_mem yes i m sits
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 yes
    exact (allMarked_mem b i m sits).imp fun _ k => ⟨k.1, Bool.and_eq_true_iff.2 ⟨a, k.2⟩⟩
attribute [local irreducible] Outers.Proof.lastStep in
/-- **Soundness for all marked clients at once**, at the error of one. -/
theorem sound (honest : Y.Honest takes) (game : Y.GameAt takes e e' Valid IsVerdict K.under ((Once.both index Y.make).underRule endRule) ε)
    (taken : ∀ hash name, let made := index.evaluate hash (name, none); Check.at hash ((Y.outer (key name).1).inner.take ((key name).2, made.tag) made.sealed) = some ()) :
    Soundness (batchRelation key Holds Tells Admits).withLinks (whole Y provider key home index).argument (found Y provider key home index model safeguards) fun a b => ε (a + b) := by
  refine Indexed.Proof.cheats_of (A := (whole Y provider key home index).argument) linked_index (fun hash made _ _ x => run_acceptsAll (A := (whole Y provider key home index).argument) hash (run_decides ..) (run_decides ..) (run_all hash (allKeys Y provider key home index made).1 ((allKeys Y provider key home index made).2 x.1).2.2 ..)) fun a b St committer prover few few' => ?_
  let Bad (c c' : K.Kit → Sealed) (log : QueryLog) (x : Key × ((K.Kit → Bytes) × (K.Kit → Bytes)) × Option (BatchOf Asked) × (Keyed.Kits.Proof.Links K ⊕ (Option (Keyed.Kits.Proof.Links K) × Shared × List Own))) (y : Asked × Option (Keyed.Kits.Proof.Links K) × Keyed.Proof) : Prop :=
    (∃ batch ∈ x.2.2.1, ∃ shared parts, x.2.2.2 = .inr (y.2.1, shared, parts) ∧ ∃ i : ℕ, ∃ m ∈ batch.marked[i]?, m.1 = y.1 ∧ ∃ o ∈ parts[i]?, y.2.2 = proofFor shared o) ∧
      ∀ w ∈ model (c 0).1 log, ∀ s ∈ safeguards (fun master => (c' (K.keeper master)).1) log, ¬(relation id Holds Tells Admits).holds (key x.1) w s y.1
  refine rarely (Admits := Admits) joins has valid right game (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) (fun c x => (((c.2.2.1.1 (x.1, none)).tag, (c.2.2.1.1 (x.1, none)).sealed), c.2.2.1.2)) (key ·.1) (·.2.1)
    (fun c x => @Classical.epsilon _ ⟨(⟨0, [], [], none⟩, none, proofFor ⟨[], [], []⟩ ([], []))⟩ (Bad c.1.1 c.1.2.1 c.2 x)) ?_
  rintro hash ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨e₀, yes, wrong⟩
  simp only [Bool.and_eq_true, isSome_unit] at yes
  obtain rfl : made = _ := e₀.trans (Once.Proof.both_eq ..)
  have ok kit : (Y.outer kit).Honest _ (Y.make.evaluate (endRule.on hash) kit) ∧ Check.at _ (takes kit (Y.make.evaluate (endRule.on hash) kit)) = some () := Outers.Proof.making_eq (Y := Y) _ kit ▸ honest _ kit
  refine ⟨⟨(ok · |>.2), taken _ name, (ok _).1.own (_, _) _ (taken _ name)⟩, yes.1, fun w u s v => ?_⟩
  have some : ∃ y, Bad cm cm' log (name, (π, π'), request, proof) y := by
    by_contra none
    refine wrong ⟨w, u, s, v, ?_⟩
    rintro batch rfl m mem
    obtain _ | ⟨link, shared, parts⟩ := proof; · cases yes.2
    obtain ⟨i, sits⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨o, has, -⟩ := oneOf yes.2 i m sits
    by_contra no
    refine none ⟨(m.1, link, proofFor shared o), ⟨batch, rfl, shared, parts, rfl, i, m, sits, rfl, o, has, rfl⟩, fun w' u' s' v' k => no ?_⟩
    cases u.symm.trans u'; cases v.symm.trans v'; exact k
  have spec := Classical.epsilon_spec some
  dsimp only
  revert spec; generalize @Classical.epsilon _ ⟨some.choose⟩ (Bad cm cm' log (name, (π, π'), request, proof)) = y
  obtain ⟨asked, link, one⟩ := y
  rintro ⟨⟨batch, rfl, shared, parts, e₁, i, m, sits, is, o, mine, e₂⟩, no⟩
  refine ⟨?_, no w u s v⟩
  dsimp only at e₁ is e₂; subst e₁ is e₂
  obtain ⟨_, o', last⟩ := oneOf yes.2 i m sits
  cases mine.symm.trans o'; exact last
end
section
variable {inner count} {first n : ℕ} (slotted : ∀ kit mode, Slotted ((K.modes kit).at (Y.place kit mode))) (short : FewAlg (Once.both index Y.make) first Any)
  (few : ∀ kit mode sealed cs files kept, Few (((Y.outer kit).inner.key mode sealed).batch cs files kept) n Any) (small : first ≤ 2 ^ 53 + 2 ^ 50 ∧ n ≤ 2 ^ 50)
include slotted short few small
theorem pairs {Answer : Type} (heads : Answer → Seals.Heads K → Seals.Heads K) (read : Answer → Key × Shared × (Asked × Own) × Asked × Own) : let X := batched Y provider key home index model safeguards inner count
    CheatsAtMost X.argument X.extractor (fun keys c c' x => let z := read x; let vk := (keys.2 z.1).2; let now := heads x (c, c'); let check (one : Asked × Own) := decides (Y.seals.checkAt ((vk.1.1, one.1.score), vk.2) now.1 now.2 one.1.request (proofFor z.2.1 one.2))
      (check z.2.2.1).bind fun a => (check z.2.2.2).bind fun b => .pure (a && b)) (fun _ _ x => let z := read x; placeOf z.2.2.1.2 = placeOf z.2.2.2.2 ∧ ¬z.2.2.1.1.Same z.2.2.2.1) fun a b => Final.indexedError (a + b) := by
  intro X
  let check h (made : (Key × Option K.Kit → Paths.Indexed Y.Tag) × Y.Made) c c' x (one : Asked × Own) := let z := read x; let now := heads x (c, c'); let own := made.1 (z.1, none)
    (Check.at (endRule.on h) (Y.seals.checkAt ((key z.1, one.1.score), own.tag, own.sealed) now.1 now.2 one.1.request (proofFor z.2.1 one.2))).isSome
  refine Indexed.Proof.cheats_of (A := X.argument) index_eq (tells := fun h made c c' x => check h made c c' x (read x).2.2.1 && check h made c c' x (read x).2.2.2) (fun hash made cm cm' x => linked_run (run_decides ..)) fun a b St committer prover u v => ?_
  refine le_trans (le_trans (lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (rareAfter short u (fun c => v c.2.2)
    (fun c x => let z := read x; let kit := (key z.1).1; let made := c.2.2.1.1 (z.1, none); let now := heads x (c.1, c.2.1)
      pairCheck _ (sharedCheck (K.part kit) (Y.outer kit).inner ((key z.1).2, made.tag) made.sealed (now.1 kit) (now.2 kit) z.2.1) z.2.2.1 z.2.2.2) (fun _ _ => few_pair (slotted _ _) (few_shared (few _) ..) ..)
    (fun x => let z := read x; placeOf z.2.2.1.2 = placeOf z.2.2.2.2 ∧ ¬z.2.2.1.1.Same z.2.2.2.1) fun _ _ _ _ _ good run logged bad => bad.2 (pair_same (slotted _ _) good run logged bad.1)))
    ((add_le_add (collision_mono (by omega)) le_rfl).trans (Final.Keyed.Proof.opensWithin (first := 2 ^ 54) le_rfl (a + b)))
  rintro z ⟨-, yes, bad⟩
  replace yes := (Bool.and_eq_true ..).mp yes
  exact ⟨passes_pair (isSome_unit.1 yes.1) (isSome_unit.1 yes.2), bad⟩
theorem places : let X := (batched Y provider key home index model safeguards inner count).byKey; let ε a b := Final.indexedError (a + b)
    X.batching.SameAtEachPlace X.extractor Asked.Same ε ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same ε :=
  ⟨pairs (inner := inner) (count := count) slotted short few small (fun _ => id) id, pairs (inner := inner) (count := count) slotted short few small (fun (x : (K.Kit → Bytes × Bytes) × _) heads => Seals.onLink heads x.1) Prod.snd⟩
end
/-- **All four**, from the steps with links by kit. -/
theorem secure {R : Relation Key K.Model K.Safeguards (BatchOf Asked) Unit} {links N turns inner count α β ε ζ} (few : N ≤ turns) : let A := aheadLinked Y provider (wide Y key home) index
    let budget := Kits.budgetOf (fun name => (wide Y key home name).1) (turns * (K.last + 1)) (fun _ => links) fun _ => N; let B := (whole Y provider key home index).argument; let E := found Y provider key home index model safeguards
    Completeness (AtOnce.named R).withLinks A budget α → Binding B E β → Soundness R.withLinks B E ε → ZeroKnowledge (AtOnce.named R).withLinks A budget ((aheadSimulator Y provider (wide Y key home) index inner count).linked _) ζ →
    (batched Y provider key home index model safeguards inner count).named.Secure R N links turns α β ε ζ := fun a b c d => .of_linked few ⟨serves a, b, c, hides d⟩
theorem faithful {Room} {room : Key → Room} {at' : Room → Key} {inner count} (alike : ∀ h name, index.evaluate h (at' (room name), none) = index.evaluate h (name, none)) :
    (RoomKeys.unnamed (A := (batched Y provider key home index model safeguards inner count).byKey.argument) (room := room) (Index := Paths.Indexed Y.Tag) (Seal := Y.Tag × Bytes) at' (Kits.zero key) (.refl _) (.refl _)).Faithful :=
  KL.Arch.Proof.faithful_of fun f => ⟨_, index_run f, fun name => congrArg (fun made : Paths.Indexed Y.Tag => ((Kits.zero key name, made), Kits.zero key name, made.tag, made.sealed)) (by
    have e := congrArg Prod.fst (Once.Proof.both_eq index Y.make (endRule.on f))
    exact (congrFun e _).trans ((alike ..).trans (congrFun e (name, none)).symm))⟩
theorem blind {inner count} : (batched Y provider key home index model safeguards inner count).simulator.toSimulator.ReadsOnly BatchOf.marked := fun _ _ _ _ _ e => by
  simp only [batched, AtOnce.simulator, aheadSimulator, CommitKeys.simulatorByKey, Kits.sealedSimulator, Kits.directSimulator, e]
theorem givesKeys : (argument Y provider key home index).GivesKeys := fun f => by
  rw [CommitAndProve.PrCoins, index_run, CommitAndProve.prob_pure]; exact if_neg nofun
end KL.Keyed.InBatches.OneCount
