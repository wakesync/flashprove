-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsKeysOwn.lean: the steps of KL/KeyedGOwnByKit over a prover with one state for all kits (Kits.Steps). Keys, verifiers, extractor and simulator stay. After KL/KeyedGOwnByKitProof. -/
import KL.KeyedGRunKitsKeysWrap
import KL.KeyedGJoined
noncomputable section
namespace KL.Keyed.Kits.Steps
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound
open KL.Keyed.Kits.Outers.Own (Files linksBelow modelOf safeguardOf masterDigest modelDigest checkModelAt checkSafeguardAt)
open KL.Keyed.Kits.Outers.Own.Proof (checkAt_iff eachGiven_iff master_ofFn cut_joined)
variable {K : Kits} (T : K.Steps) (Y : K.Outers) (provider : Y.Made → K.Provider) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag))
/-- Own.argument with these steps. -/
def own : Argument 256 Key K.Model K.Safeguards Request := let A := (T.ahead Y provider key index).argument
  { Outers.Own.argument Y provider key index with
    ModelState := Files K × A.ModelState
    State := (Files K × Files K) × A.State
    commitModel := fun ck model => (A.commitModel ck model).bind fun out => let files := Outers.Own.joined out.1 out.2.1; .pure ([(out.1 0).1], (some <| files ·), files, out.2.2)
    commitSafeguards := fun ck st safeguards => (A.commitSafeguards ck st.2 safeguards).bind fun out => let files := Outers.Own.joined out.1 out.2.1
      .pure (.ofFn fun master => (out.1 (K.keeper master)).1, (some <| files ·), (st.1, files), out.2.2)
    modelCoins := fun st => A.modelCoins st.2
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove := fun pk st request => (A.prove pk st.2 request).bind fun out => .pure (((st.1.1 pk.1.1.1, st.1.2 pk.1.1.1), out.1), st.1, out.2) }
/-- Own.byKit with these steps. -/
def ownByKit : LinkingByKey (T.own Y provider key index) K.Kit := let L := Outers.Own.byKit Y provider key index
  let M := (T.ahead Y provider key index).byKey (T.sealedByKit Y.seals _ key index endRule) Y.checkLinkAt
  ⟨Bytes × Bytes, Bytes × Bytes, fun ck kit earlier st => (M.renew ck kit earlier st.2).bind fun out => .pure (out.1, out.2.1, st.1, out.2.2), L.verifyLink, L.verifyOn⟩
/-- **Own.namedByKit**, whose prover takes these steps. -/
def ownNamed (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (S : (linksBelow Y provider key index).Simulator Unit) :
    NamedByKey 256 Key K.Model K.Safeguards Request Unit K.Kit := let E := Outers.Own.extractor Y provider key index model safeguards; let S := Outers.Own.simulatorByKit Y provider key index S
  ⟨T.own Y provider key index, T.ownByKit Y provider key index, ⟨E.model, E.safeguards⟩, ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩⟩

/-! ## Proofs -/

abbrev ownTop := (T.ownByKit Y provider key index).argument fun name => (key name).1.1
def relays : Relays (top T Y provider key index) (ownTop T Y provider key index) := let old := Outers.Own.ByKit.relays Y provider key index
  ⟨old.keys, old.published, old.proof, fun p s => (s.1, (Outers.Own.joined p.1.1 p.1.2, Outers.Own.joined p.2.1 p.2.2), s.2)⟩
variable {T Y provider key index}
theorem ownIndex : (ownTop T Y provider key index).index = (Outers.Own.ByKit.linked Y provider key index).index := by
  simp only [LinkingByKey.argument, own, Outers.Own.argument, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]
  exact congrArg _ (funext fun | none => rfl | some _ => rfl)
theorem ownVerify : (ownTop T Y provider key index).verify = (Outers.Own.ByKit.linked Y provider key index).verify := by
  funext vk cm cm' r π; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
theorem ownAccepts : (ownTop T Y provider key index).acceptsAll = (Outers.Own.ByKit.linked Y provider key index).acceptsAll := by
  funext keys cm cm' ⟨k, c, r, π⟩; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl
theorem runs (f) : (relays T Y provider key index).Runs f (Outers.ByKit.allKeys Y provider key index ((Once.both index Y.make).evaluate (endRule.on f))) := by
  refine ⟨top_run f, (congrArg (OracleAlgorithm.run f) ownIndex).trans (Outers.Own.ByKit.index_run f), fun model guard => ?_, fun p s name request => ?_⟩
  · simp only [Argument.commits, LinkingByKey.argument, own, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request <;> simp only [LinkingByKey.argument, ownByKit, own, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map] <;> rfl
variable {R : Relation Key K.Model K.Safeguards (Option Request) (Option Unit)} {budget} {model safeguards}
theorem ownHides {E S ζ} (below : ZeroKnowledge R (top T Y provider key index) budget ((T.named Y provider key index E S).simulator.linked _) ζ) :
    ZeroKnowledge R (ownTop T Y provider key index) budget ((T.ownNamed Y provider key index model safeguards S).simulator.linked _) ζ := by
  refine Relays.zeroKnowledge (S := (T.named Y provider key index E S).simulator.linked _) (fun f => ⟨_, runs f⟩) ⟨(Outers.Own.ByKit.simulates S).state, ?_, fun _ _ _ => ?_, fun _ _ x shown => ?_⟩ below
  · simp only [LinkingByKey.Simulator.linked, ownNamed, named, Outers.Own.simulatorByKit, Outers.Own.ByKit.simulates, PMF.map_comp]
    exact (PMF.map_comp ..).trans (congrArg (PMF.map · S.start) (funext fun o => by cases o <;> rfl))
  · simp only [LinkingByKey.Simulator.linked, ownNamed, named, Outers.Own.simulatorByKit, Outers.Own.ByKit.simulates, PMF.map_comp]; rfl
  · obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [LinkingByKey.Simulator.linked, ownNamed, named, Outers.Own.simulatorByKit, Outers.Own.ByKit.simulates, PMF.map_comp] <;> first | rfl | exact (PMF.map_comp ..).trans rfl
open Outers.Own.ByKit (lastStep_iff) in
theorem ownServes (keeps : ∀ master, K.guardOf (K.keeper master) = master) {α} (below : Completeness R (top T Y provider key index) budget α) : Completeness R (ownTop T Y provider key index) budget α := by
  refine Relays.completeness below fun f => ⟨_, runs f, fun model guard => ?_, fun p => ?_⟩
  · simp only [Argument.opens, LinkingByKey.argument, own, Outers.Own.argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, master_ofFn]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun x => congrArg (PMF.bind · _) ?_)))
    simp only [CommitKeys.argument, sealed, Seals.argumentBy, Kits.argument, keeps]
  intro q keys a b
  replace a := Outers.Proof.model_iff.1 (CommitKeys.decides_iff.1 a); replace b := Outers.Proof.safeguards_iff.1 (CommitKeys.decides_iff.1 b)
  have e kit : modelOf kit q.1.1 (Outers.Own.joined p.1.1 p.1.2 kit) = (p.1.1 kit, p.1.2 kit) := cut_joined (a kit).1 (Once.Proof.under_iff.1 (a kit).2).1.2
  have d kit : masterDigest q.2.1 (K.guardOf kit) = (p.2.1 kit).1 := (congrFun (master_ofFn _) _).trans (b kit).1.symm
  have e' kit : safeguardOf kit q.2.1 (Outers.Own.joined p.2.1 p.2.2 kit) = (p.2.1 kit, p.2.2 kit) := cut_joined (d kit).symm (Once.Proof.under_iff.1 (b kit).2).1.2
  have u kit : Check.at (endRule.on f) (checkModelAt kit (keys.1.1.2 kit).1 q.1.1 (Outers.Own.joined p.1.1 p.1.2 kit)) = some () := by rw [checkModelAt, e]; exact (a kit).2
  have v kit : Check.at (endRule.on f) (checkSafeguardAt kit (keys.1.2.2 kit).1 q.2.1 (Outers.Own.joined p.2.1 p.2.2 kit)) = some () := by rw [checkSafeguardAt, e']; exact (b kit).2
  refine ⟨⟨CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact u kit⟩), CommitKeys.decides_iff.2 (eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact v kit⟩)⟩, fun name request π yes => ?_⟩
  rw [sameVerify] at yes; rw [ownVerify]
  replace yes := (Indexed.Proof.passes_iff (Outers.ByKit.run_verify ..)).1 yes
  refine (Indexed.Proof.passes_iff (Outers.Own.ByKit.run_verify ..)).2 ?_
  have links {held : Outers.Held K × Outers.Held K} {kit l} (k : Check.at (endRule.on f) (Once.checkLinks (K.part kit) (held.1 kit, held.2 kit) (p.1.1 kit) (p.2.1 kit) (Prod.fst l) l.2) = some ()) : Check.at (endRule.on f) (Outers.Own.ByKit.checkLink held kit q.1.1 q.2.1 l) = some () := by
    rw [Outers.Own.ByKit.checkLink, d, show modelDigest q.1.1 = (p.1.1 kit).1 from (a kit).1.symm]; exact k
  match request, π, yes with
  | none, .inl _, yes => exact isSome_unit.2 (links (isSome_unit.1 yes))
  | some _, .inr (link, _), yes =>
    let made := ((Once.both index Y.make).evaluate (endRule.on f)).1 name
    have yes := Outers.ByKit.lastStep_at (vk := (key name, made.tag, made.sealed)) yes
    obtain ⟨x, y⟩ := Once.Proof.lastStep_iff.1 yes
    refine lastStep_iff.2 ⟨fun l m => links (x l m), checkAt_iff.2 ⟨⟨u _, v _⟩, ?_⟩⟩
    erw [e, e']; cases link <;> exact y
theorem ownSound (S) {β ε} : let X := Outers.Own.namedByKit Y provider key index model safeguards S; let X' := T.ownNamed Y provider key index model safeguards S; let kit name := (key name).1.1
    Binding (X.linking.argument kit) (X.linking.extractor kit X.extractor) β ∧ Soundness R (X.linking.argument kit) (X.linking.extractor kit X.extractor) ε →
      Binding (X'.linking.argument kit) (X'.linking.extractor kit X'.extractor) β ∧ Soundness R (X'.linking.argument kit) (X'.linking.extractor kit X'.extractor) ε := by
  intro _ _ _ ⟨⟨a, b, c, d⟩, e⟩
  let A := Outers.Own.ByKit.linked Y provider key index
  have made : (ownTop T Y provider key index).index = A.index.bind fun o => .pure (o.map fun k => k) := by
    refine ownIndex.trans ?_; dsimp only [A]; rw [Outers.Own.ByKit.index_eq]; exact .symm (.trans (CommitAndProve.Preprocessing.Proof.bind_assoc ..) rfl)
  refine ⟨⟨Joined.Proof.via (B := A) _ made (·) a (fun _ _ _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩, Joined.Proof.via (B := A) _ made (·) b (fun _ _ _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩, Joined.Proof.via (B := A) _ made (·) c (fun _ _ _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩,
    Joined.Proof.via (B := A) _ made (·) d (fun _ _ _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩⟩, Joined.Proof.via (B := A) _ made (·) e (fun _ _ _ x => ?_) fun _ _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨_, _, _ | _, _ | ⟨_ | _, _⟩⟩ := x <;> rfl
/-- After any tries, keys, verifier, extractor and simulator are those over the provider. -/
theorem ownSame (S) {Q Q' tried} : let X := T.ownNamed Y provider key index model safeguards S; let X' := Outers.Own.namedByKit Y provider key index model safeguards S
    ∀ (one : Try Q X.argument) (other : Try Q' X'.argument), let own := X.inOrder one tried; let old := X'.inOrder other tried; let kit name := (key name).1.1
    let A := own.linking.argument kit; let B := old.linking.argument kit; let S := own.simulator; let S' := old.simulator
    (A.Keys = B.Keys ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ A.index ≍ B.index ∧ A.verifyModel ≍ B.verifyModel ∧ A.verifySafeguards ≍ B.verifySafeguards ∧ A.verify ≍ B.verify ∧
      A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧ own.extractor.model ≍ old.extractor.model ∧ own.extractor.safeguards ≍ old.extractor.safeguards ∧ A.acceptsAll ≍ B.acceptsAll) ∧
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := fun _ _ =>
  ⟨⟨rfl, rfl, rfl, rfl, heq_of_eq (by
      simp only [NamedByKey.inOrder, ownNamed, Outers.Own.namedByKit, LinkingByKey.argument, Try.argument, own, Outers.Own.argument, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]
      exact congrArg _ (funext fun | none => rfl | some _ => rfl)), .rfl, .rfl,
    heq_of_eq (by funext vk cm cm' r π; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl), .rfl, .rfl, .rfl, .rfl,
    heq_of_eq (by funext keys cm cm' ⟨k, c, r, π⟩; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl)⟩, rfl, .rfl, .rfl, .rfl, .rfl⟩
end KL.Keyed.Kits.Steps
