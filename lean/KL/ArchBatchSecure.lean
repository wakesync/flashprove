-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchSecure.lean: all four properties of batches under commit keys. After KL/OnceSchemeSound and KL/OnceSchemeSecure. -/
import KL.ArchBatchWrap
import KL.ArchBatchLogged
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.CommitKeys
open CommitAndProve.Preprocessing
variable {Key Model Safeguards Request Told : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} (O : CommitKeys L) (B : Batching A)
theorem batched_named (E S) : (O.batched B E (Told := Told) S).named = (O.inBatches B).named (B.extractor E) S := by
  let X := (O.inBatches B).named (B.extractor E) S
  let F i : Named 256 Key Model Safeguards (CommitAndProve.BatchOf Request) Told :=
    ⟨{ X.argument with index := i }, { X.linking with }, ⟨X.extractor.model, X.extractor.safeguards⟩, ⟨⟨X.simulator.State, X.simulator.start, X.simulator.answer, X.simulator.prove⟩, X.simulator.renew⟩⟩
  exact congrArg F (show O.argument.index = X.argument.index from congrArg A.index.bind (funext fun | none => rfl | some _ => rfl))
end KL.Keyed.CommitKeys
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins BatchOf allMarked run_eachMarked allMarked_mono allMarked_mem)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof Keyed.Once Keyed.Once.Proof InBatches.Proof
local notation "Det" => DeterministicOracleAlgorithm
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {Y : Outer (Indexed.paired modes place)} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
  {provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode} {index : Det (Key → Paths.Indexed Tag)}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Admits : Mode → List ClientRequest → Prop}
  {model : Commitment → QueryLog → Option Weights} {safeguard : Commitment → QueryLog → Option Safeguard} {ε : ℕ → ℝ≥0∞} {takes : (Bool → Paths.Indexed Tag) → Check Unit}
variable (Y part Fits provider key index) in
abbrev atop := (ahead Y part Fits provider key index).inBatches (belowBatches Y part Fits provider key index)
variable (Y part Fits provider key index model safeguard) in
abbrev found : Extractor (belowBatches Y part Fits provider key index).argument := ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
namespace Proof
theorem run_over (f : Hash) (keys vk) (model safeguard : Sealed) : ∀ batch π, ((atop Y part Fits provider key index).linking.argument.verify (keys, vk) model safeguard batch π).run f =
    .pure (batchStep (endRule.on f) (fun m g l => checkLinks part (keys.1.2, keys.2.2) m g l.1 l.2) (fun m g r => Indexed.checkRequest Y.inner part Fits (vk.1, vk.2.1) vk.2.2 r.score m g r.request) model safeguard batch π)
  | none, .inl _ => run_decides ..
  | some _, .inr (none, _) => run_eachMarked (fun _ _ => run_decides ..) ..
  | some _, .inr (some _, _) => linked_run (run_eachMarked (fun _ _ => run_decides ..) ..)
  | none, .inr _ | some _, .inl _ => rfl
variable (Y part Fits provider key index) in
def overKeys (made : (Key → Paths.Indexed Tag) × (Bool → Paths.Indexed Tag)) := ((atop Y part Fits provider key index).keys (InBatches.Proof.keys Y.inner part Fits (serving Y part provider) key index endRule made.1) (Y.keys made.2)).withCommitKeys
theorem index_over : (atop Y part Fits provider key index).linking.argument.index = (Indexed.reading endRule (both index Y.make)).bind fun made => .pure (some (overKeys Y part Fits provider key index made)) := by
  simp only [Linking.argument, CommitKeys.argument, CommitKeys.inBatches, Batching.argument, indexedBy, ahead, Once.ahead, both, reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem index_runs {modes : Modes M Weights Safeguard ℕ} {X : Sealing (Indexed.paired modes place)} {part Fits provider} (f) :
    (indexedBy X part Fits provider key index endRule).index.run f = .pure (some (InBatches.Proof.keys X part Fits provider key index endRule (index.evaluate (endRule.on f)))) := by
  simp only [indexedBy, CommitAndProve.run_bind, run_reading, PMF.pure_bind]; rfl
theorem kept_batch {K : Type} {key : K → M} (f x st mode requests) : ((directBatches modes part Fits (serving Y part provider) key).prove mode (kept x st) requests).run f =
    (((directBatches modes part Fits (provider x) key).prove mode st requests).run f).map (Prod.map id (kept x)) := by
  simp only [directBatches, Provider.behind, LinkingService.behind, kept, bind, pure, Keyed.Proof.Hides.run_ruled, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  erw [PMF.map_bind]; refine congrArg _ (funext fun _ => ?_); erw [PMF.map_bind]; exact congrArg _ (funext fun _ => Eq.symm (PMF.pure_map ..))
end Proof
variable (has : modes.safeguard = some part) (honest : ∀ h, Y.Honest h (Y.make.evaluate h) ∧ Check.at h (takes (Y.make.evaluate h)) = some ())
section
variable (after : AnyFiles.After (logged ((both index Y.make).underRule endRule)) (Y.Wrong takes part model safeguard Valid IsVerdict) ε)
include after honest
theorem members : let O := atop Y part Fits provider key index; let A := O.linking.argument; let E := O.linking.extractor (O.extractor (found Y part Fits provider key index model safeguard))
    CheatsAtMost A E (fun keys cm _ (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun found _ _ => found = none) (fun a b => ε (a + b)) ∧
    CheatsAtMost A E (fun keys _ cm' (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm' π) (fun _ found _ => found = none) fun a b => ε (a + b) := by
  constructor <;> refine cheats_of index_over (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ fun z ⟨e, yes, no⟩ => ?_) (After.seeing after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) fun c _ (x : Bytes) => .inl (c.2.2.1.2, some (c.1.2 ++ x), none))
    exact ⟨⟨by rw [e, both_eq]; exact (honest _).2, Once.Proof.loneFile (isSome_unit.1 yes), rfl⟩, fun k => (Option.isSome_iff_ne_none.1 (k.1 rfl)) no⟩
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ fun z ⟨e, yes, no⟩ => ?_) (After.seeing after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) fun c _ (x : Bytes) => .inl (c.2.2.1.2, none, some (c.2.1.2 ++ x)))
    exact ⟨⟨by rw [e, both_eq]; exact (honest _).2, rfl, Once.Proof.loneFile (isSome_unit.1 yes)⟩, fun k => (Option.isSome_iff_ne_none.1 (k.2 rfl)) no⟩
include has
/-- **Soundness for all marked clients at once**, at the error of one: the game is played on a client whose request is wrong. -/
theorem sound (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash (Y.inner.take (key name, made.tag) made.sealed) = some ()) : let O := atop Y part Fits provider key index
    Soundness (batchRelation key Valid IsVerdict Admits).withLinks O.linking.argument (O.linking.extractor (O.extractor (found Y part Fits provider key index model safeguard))) fun a b => ε (a + b) := by
  refine cheats_of index_over (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (run_over ..)) fun a b St committer prover few few' => ?_
  let R := relation key Valid IsVerdict Admits
  let sent := fun (c : Sealed × Sealed × ((Key → Paths.Indexed Tag) × (Bool → Paths.Indexed Tag)) × St) (log : QueryLog) (x : Key × (Bytes × Bytes) × Option (BatchOf Asked) × (Link ⊕ (Option Link × Shared × List Own))) => let own := c.2.2.1.1 x.1
    if bad : ∃ y : Option Link × Shared × Asked × Own, (∃ batch ∈ x.2.2.1, ∃ parts, x.2.2.2 = .inr (y.1, y.2.1, parts) ∧ ∃ i : ℕ, (∃ m ∈ batch.marked[i]?, m.1 = y.2.2.1) ∧ parts[i]? = some y.2.2.2) ∧
        ¬∃ w ∈ model c.1.1 log, ∃ s ∈ safeguard c.2.1.1 log, R.holds x.1 w s y.2.2.1 then let y := bad.choose; let proof := proofFor y.2.1 y.2.2.2
      Sum.inr (y.2.2.1.score :: y.2.2.1.words, y.2.2.1.reply, (((key x.1, own.tag), Y.pack (key x.1) own.sealed c.2.2.1.2, whole (c.1, x.2.1.1) (c.2.1, x.2.1.2) proof, linkFiles y.1) : Y.Proof), proof.evidence)
    else Sum.inl (c.2.2.1.2, some (c.1.2 ++ x.2.1.1), some (c.2.1.2 ++ x.2.1.2))
  refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (After.seeing after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) sent)
  rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨e, yes, wrong⟩
  simp only [Bool.and_eq_true] at yes
  obtain ⟨⟨once, once'⟩, last⟩ := yes
  obtain rfl : made = _ := e.trans (both_eq ..)
  change ¬∃ w ∈ model cm.1 log, ∃ s ∈ safeguard cm'.1 log, ∀ r ∈ request, ∀ m ∈ BatchOf.marked r, R.holds name w s m.1 at wrong
  simp only [Set.mem_ofPred_eq, sent]
  split <;> rename_i bad
  · obtain ⟨⟨batch, rfl, parts, e', i, ⟨m, sits, is⟩, own⟩, no⟩ := bad.choose_spec
    generalize bad.choose = y at *
    obtain ⟨link, shared, asked, mine⟩ := y
    obtain rfl : proof = _ := e'
    obtain ⟨linked, last⟩ := batchStep_iff.1 last
    obtain ⟨_, o, last⟩ := allMarked_mem last i m sits
    obtain rfl := Option.some.inj (own.symm.trans o); subst is
    exact wrong_of (key := fun name => (key name, m.1.score)) (Admits := Admits) (takes := takes) (r := m.1.request) has ((honest _).1.own (_, _) _ (taken ..)) (taken ..) ⟨isSome_unit.1 once, isSome_unit.1 once'⟩ linked (isSome_unit.1 last) no
  · refine ⟨⟨(honest _).2, Once.Proof.loneFile (isSome_unit.1 once), Once.Proof.loneFile (isSome_unit.1 once')⟩, fun ⟨a, b⟩ => wrong ⟨_, Option.get_mem (a rfl), _, Option.get_mem (b rfl), ?_⟩⟩
    rintro batch rfl m mem
    obtain _ | ⟨link, shared, parts⟩ := proof; · cases last
    obtain ⟨i, sits⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨own, o, -⟩ := allMarked_mem (batchStep_iff.1 last).2 i m sits
    by_contra no
    refine bad ⟨(link, shared, m.1, own), ⟨batch, rfl, parts, rfl, i, ⟨m, sits, rfl⟩, o⟩, fun ⟨w, u, s, v, k⟩ => no ?_⟩
    rwa [Option.get_of_mem _ u, Option.get_of_mem _ v]
end
variable {first first' each each' turns links N : ℕ} {R : Relation Key Weights Safeguard (BatchOf Asked) Unit}
variable (Y part Fits provider key) in
/-- The batches whose verifier holds all indexes, at the tags of these one-time indexes. -/
abbrev heldLinked (place : Mode × Tag → M) (x : Bool → Paths.Indexed Tag) := directLinked (held modes (Y.direct x)) (Direct.part (Y.direct x true) part) Fits (provider x) (tagged place key)
include has honest in
theorem complete (short : ∀ x, FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted (modes := held modes (Y.direct x)) (Y.inner.held (Y.direct x)) (Direct.part (Y.direct x true) part) mode made model safeguard proof) each Any)
    (indexed : ∀ h name, Y.inner.Honest h (index.evaluate h name) (key name)) (opened : ∀ x, Opens (provider x)) (below : ∀ x, Completeness (withTags Tag R).withLinks (heldLinked Y part Fits provider key place x).argument (renewing links N turns) 0) :
    Completeness R.withLinks (atop Y part Fits provider key index).linking.argument (renewing links N turns) 0 := by
  refine CommitKeys.completeness (O := atop Y part Fits provider key index) (fun f => ⟨_, index_runs f⟩) (fun w s => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (Keyed.Proof.Serving.opening (Fits := Fits) (key := fun name : Key × Tag => (tagged place key name, 0)) (opens (Y := Y) opened) w s)) fun f names e => ?_
  · rw [open_run (keys := (InBatches.Proof.keys Y.inner part Fits (serving Y part provider) key index endRule (index.evaluate (endRule.on f))).withCommitKeys) (by simp only [Linking.argument, Batching.argument, CommitAndProve.run_bind, index_runs, PMF.pure_bind]; rfl), open_run (keys := (Keyed.Proof.Sound.keys ..).withCommitKeys) rfl]
    simp only [Argument.opens, Linking.argument, Batching.argument, indexedBy, Indexed.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; rfl
  obtain rfl := Option.some.inj (pure_inj (e.symm.trans (index_runs f)))
  let h := endRule.on f; let x := Y.make.evaluate h; let D := Y.direct x; let made := index.evaluate h
  refine ⟨(indexedLinked (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) Fits (provider x) key index endRule).argument, ⟨fun s => .done ((InBatches.Proof.keys Y.inner part Fits (serving Y part provider) key index endRule made).withCommitKeys, s.2), id, fun st => (st.1, st.2.1, kept x st.2.2)⟩,
    (InBatches.Proof.keys (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) Fits (provider x) key index endRule made).withCommitKeys, ⟨?_, ?_, fun _ => rfl, fun w s => ?_, fun st name request => ?_⟩, indexedServes (short x) (fun h name => (indexed h name).held D) (below x), fun p => ?_⟩
  iterate 2 · simp only [Linking.argument, Batching.argument, CommitAndProve.run_bind, index_runs, PMF.pure_bind]; rfl
  · simp only [Argument.commits, Linking.argument, Batching.argument, indexedBy, Indexed.argumentBy, Keyed.argument, Provider.behind, bind, pure, CommitAndProve.run_bind, OracleAlgorithm.run, Keyed.Proof.Hides.run_ruled, Ride.run_bind, Ride.run_step, RandomizedOracleAlgorithm.run,
      PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request
    · simp only [Linking.argument, Batching.linking, indexedLinksBy, Indexed.linkingBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      erw [CommitAndProve.run_bind, CommitAndProve.run_bind, (kept_steps f x st.2.2).2, PMF.bind_map, PMF.bind_bind, PMF.bind_bind]; simp only [OracleAlgorithm.run, PMF.pure_bind, Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun _ => PMF.pure_bind ..)
    · have same mode made m g sh : (pasted (modes := held modes D) (Y.inner.held D) (Direct.part (D true) part) mode made m g sh).evaluate h = (pasted Y.inner part mode made m g sh).evaluate h := by
        simp only [pasted, through_evaluate_bind, pasted_held has]
      simp only [Linking.argument, Batching.argument, indexedBatchesBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, run_reading]
      erw [kept_batch f x st.2.2, PMF.bind_map]; simp only [h] at same; simp only [same]; rfl
  intro q _ keys a b
  have k : keys = Y.keys x := through_evaluate_bind ..
  rw [k]
  refine ⟨⟨(congrArg (Check.at h <| checkUnder _ _ _ _ ·) (through_evaluate_bind ..)).trans (under_of_direct (honest h).1.model (CommitKeys.decides_iff.1 a)),
    (congrArg (Check.at h <| checkUnder _ _ _ _ ·) (through_evaluate_bind ..)).trans (under_of_direct ((honest h).1.safeguard _ has) (CommitKeys.decides_iff.1 b))⟩, fun name request π yes => (passes_iff (run_over ..)).2 ?_⟩
  replace yes := (passes_iff (run_indexed ..)).1 yes
  have e m g l : checkLink (modes := held modes D) (part := Direct.part (D true) part) m g l = checkLinks part (Y.keys x) m g l.1 l.2 :=
    congrArg₂ (fun (a b : Sealed → Bytes → Check Unit) => a (m.1, l.1.1) l.2.1 >>= fun _ => b (g.1, l.1.2) l.2.2) (linked_of_direct (honest h).1.model modes.modelLink) (linked_of_direct ((honest h).1.safeguard _ has) modes.safeguardLink)
  match request, π, yes with
  | none, .inl _, yes => exact (congrArg (fun c => (Check.at h c).isSome) (e ..)).symm.trans yes
  | some _, .inr _, yes =>
    obtain ⟨u, v⟩ := batchStep_iff.1 yes
    exact batchStep_iff.2 ⟨fun l m => (congrArg (Check.at h) (e ..)).symm.trans (u l m), allMarked_mono (fun _ _ y => isSome_unit.2 (request_held has D (isSome_unit.1 y))) _ _ v⟩
variable {n m : ℕ} {β : ℕ → ℝ≥0∞} (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make)
  (pastes : ∀ made own : Bool → Paths.Indexed Tag, (∀ c π, FewAlg (Once.pasted modes.model modes.randomString ((Y.keys made).1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted part modes.randomString ((Y.keys made).2, own true) c π) m Any)
include once pastes in
theorem Proof.brief : let O := atop Y part Fits provider key index
    FewAlg O.index n fun made => (∀ c π, FewAlg (O.pasteModel made.1 c π) (n + m) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards made.2 c π) (n + m) Any :=
  FewAlg.bind once.1 (fun x _ => ⟨fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).1 ..).mono (fun _ => id) (by omega)) le_self_add, fun _ _ => FewAlg.bind once.1 (fun y _ => ((pastes x y).2 ..).mono (fun _ => id) (by omega)) le_self_add⟩) le_rfl
attribute [local irreducible] endRule in
theorem Proof.opening (opens : let A := Keyed.argument modes part Fits (serving Y part provider) fun name => (tagged place key name, 0); let E := Keyed.extractor _ _ _ _ _ model safeguard
      CheatsAtMost A E (fun keys cm _ (x : Weights × A.ModelCoins) => A.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) (fun a b => β (a + b)) ∧
      CheatsAtMost A E (fun keys _ cm' (x : Safeguard × A.SafeguardsCoins) => A.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => β (a + b))
    (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any) (plain : index.underRule endRule = index) :
    let A := (below Y part Fits provider key index |> (belowBatches Y part Fits provider key index).linking).argument; let E : Extractor A := ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
    CheatsAtMost A E (fun keys cm _ (x : Weights × A.ModelCoins) => A.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) (fun a b => β (a + b + first)) ∧
      CheatsAtMost A E (fun keys _ cm' (x : Safeguard × A.SafeguardsCoins) => A.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => β (a + b + first) := by
  let P := serving Y part provider
  let W := InBatches.Proof.wraps Fits P key (⟨plain.symm ▸ short.1, (brief_of short).2.2⟩ : InBatches.Proof.Brief Y.inner index (part := part) endRule _ _) 0
  let B := (directLinked modes part Fits P (tagged place key)).argument; let E : Extractor B := ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
  have a : CheatsAtMost B E (fun keys cm _ (x : Weights × B.ModelCoins) => B.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) fun a b => β (a + b) := fun a b St c p x => opens.1 a b St (fun _ => c W.names) p fun _ => x _
  have b : CheatsAtMost B E (fun keys _ cm' (x : Safeguard × B.SafeguardsCoins) => B.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => β (a + b) := fun a b St c p x => opens.2 a b St (fun _ => c W.names) p fun _ => x _
  let A := (indexedLinked Y.inner part Fits P key index endRule).argument; let E' : Extractor A := ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
  have u : CheatsAtMost A E' (fun keys cm _ (x : Weights × A.ModelCoins) => A.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) fun a b => β (a + first + b) :=
    W.cheats (ε := fun a b => β (a + b)) id (fun _ => id) a (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ => rfl) fun _ _ _ _ => id
  have v : CheatsAtMost A E' (fun keys _ cm' (x : Safeguard × A.SafeguardsCoins) => A.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => β (a + first + b) :=
    W.cheats (ε := fun a b => β (a + b)) id (fun _ => id) b (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ => rfl) fun _ _ _ _ => id
  simp only [Nat.add_right_comm _ first] at u v
  exact ⟨u, v⟩
include has honest once pastes in
/-- **All four.** -/
theorem secureAhead (few : N ≤ turns) (opened : ∀ x, Opens (provider x)) (below : ∀ x, Completeness (withTags Tag (batchRelation key Valid IsVerdict Admits)).withLinks (heldLinked Y part Fits provider key place x).argument (renewing links N turns) 0)
    (opens : let A := Keyed.argument modes part Fits (serving Y part provider) fun name => (tagged place key name, 0); let E := Keyed.extractor _ _ _ _ _ model safeguard
      CheatsAtMost A E (fun keys cm _ (x : Weights × A.ModelCoins) => A.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) (fun a b => β (a + b)) ∧
      CheatsAtMost A E (fun keys _ cm' (x : Safeguard × A.SafeguardsCoins) => A.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) fun a b => β (a + b))
    {inner ζ ζ'} (hidden : ZeroKnowledge (withTags Tag (batchRelation key Valid IsVerdict Admits)).withLinks (directLinked modes part Fits (serving Y part provider) (tagged place key)).argument (renewing links N turns)
      (directSimulator modes part Fits (serving Y part provider) (tagged place key) inner turns).linked ζ)
    (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any)
    (short' : ∀ x mode made model safeguard proof, FewAlg (Indexed.pasted (modes := held modes (Y.direct x)) (Y.inner.held (Y.direct x)) (Direct.part (Y.direct x true) part) mode made model safeguard proof) each Any)
    (plain : index.underRule endRule = index) (indexed : ∀ h name, Y.inner.Honest h (index.evaluate h name) (key name)) (within : ∀ q, β (q + (n + first)) ≤ ε q)
    (after : AnyFiles.After (logged (both index Y.make)) (Y.Wrong takes part model safeguard Valid IsVerdict) ε) (small : ∀ q ≤ 2 ^ 64, ζ (q + (n + 2 * (n + m)) + turns * each + first) + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ') :
    (batched Y part Fits provider key index model safeguard inner turns).named.Secure (batchRelation key Valid IsVerdict Admits) N links turns 0
      (fun a b => ε (a + b)) (fun a b => ε (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ' else 1 := by
  rw [batched, CommitKeys.batched_named]
  let O := atop Y part Fits provider key index
  have ruled : O.index.underRule endRule = O.index := (ruled_bind ..).trans (by rw [once.2]; rfl)
  rw [← show (both index Y.make).underRule endRule = both index Y.make by simp only [both, ruled_bind, plain, once.2]; rfl] at after
  exact CommitKeys.secure (O := O) (β := fun q => β (q + first)) (fun f => ⟨_, index_runs f⟩) (Proof.brief once pastes) ruled few (complete has honest (fun x => ⟨short.1, short' x⟩) indexed opened below) (sound has honest after fun h name => (indexed h name).taken)
    (members honest after) (Proof.opening opens short plain) (fun q => by rw [Nat.add_assoc]; exact within q) (indexedHides short hidden) small
omit has honest once pastes
theorem givesKeys {inner} : (batched Y part Fits provider key index model safeguard inner turns).argument.GivesKeys := CommitKeys.givesKeys fun f => ⟨_, index_runs f⟩
/-- **The simulator reads marked requests alone.** -/
theorem blind {inner} : (batched Y part Fits provider key index model safeguard inner turns).simulator.toSimulator.ReadsOnly BatchOf.marked := by
  rintro ⟨made, heads, state, log, turn⟩ name x x' _ e
  simp only [batched, CommitKeys.batched, CommitKeys.simulator, indexedSimulator, directSimulator, e]
end KL.Keyed.InBatches
