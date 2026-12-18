-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Complete
import Proofs.Core.Hides
import Proofs.Core.Sound
import Proofs.Pair.Provider

open scoped Proofs.Conditions

/-! FlashProve's descriptions in the notion with blocks, for any relation, reader and algorithm for separators. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Pair
open Statements Proofs.Core Proofs.Core.At Proofs.Steps Proofs.Front Proofs.Keys Proofs.Picked Proofs.Iop FlashProve
open KL.Picked (Asks Quiet)

abbrev Given [KL.Final.Intake] := SeparatedParameters flashProveChecker flashProveTranslator
abbrev Given.under (pp : Given) (x : DomainSeparators) : Given := { pp with separators := x }
abbrev Given.bare [KL.Final.Intake] (pp : Given) := flashProveTranslator.translate pp.description

variable {R} {read : RelationReader R} {s : R.Spec} {sep : DeterministicAlgorithm (Option DomainSeparators)}

theorem index_eq {D} (I : KeyedIOP D) : (I.compiled read s sep).index = sep >>= fun o => o.elim (pure none) fun x =>
    (indexers (β := Option (I.compiled read s sep).Keys) (I.iop.under x) fun made first second =>
      some (x.commitKeys (first.key, second.key), fun p => ((x, p, made p), x, p, (made p).key))).underOverride workFallback := by
  refine bind_congr (x := sep) fun o => ?_
  obtain _ | x := o; · rfl
  change (I.iop.under x).makeKeys >>= _ = _
  simp only [HolographicProtocol.makeKeys, indexers, Option.elim_some, underRule_bind, bind_assoc]
  rfl

theorem index_asks (pp : Given) (few : DB sep 4416 Any) : Asks (pp.bare.compiled read s sep).index.toSrc.asExperimentStep 4484 (2 ^ 55) := by
  have step {α β} (f : α → VerifiableInference.DeterministicOracleAlgorithm β) (a : VerifiableInference.DeterministicOracleAlgorithm α) :
      (a >>= f).asExperimentStep = a.asExperimentStep.bind fun x => (f x).asExperimentStep := by
    induction a with
    | done => rfl
    | query i n ih => exact congrArg (VerifiableInference.RandomizedOracleAlgorithm.query i) (funext ih)
  rw [index_eq, DeterministicAlgorithm.toSrc_bind, step]
  refine ((Asks.of (DeterministicAlgorithm.toSrc_toRandomized sep ▸ (RandomizedAlgorithm.queryBound_toSrc ..).2 few.bound)).bind (l' := 68) (n' := 2 ^ 54) fun o => ?_).mono le_rfl (by norm_num)
  obtain _ | x := o; · exact (Asks.done _).mono (Nat.zero_le _) (Nat.zero_le _)
  have c := calm (pp.under x)
  rw [Option.elim_some]; erw [(c.quiet _).1]
  exact .step (c.quiet _).2.few (c.quiet _).2.paid

theorem index_few [KL.Final.Intake] (pp : Given) (few : DB sep (2 ^ 13) Any) : DB (pp.bare.compiled read s sep).index (2 ^ 54) Any := by
  have each x : DB (pp.bare.iop.under x).makeKeys (2 ^ 54 - 2 ^ 13) Any := by
    obtain ⟨V, is, -⟩ := Core.reads pp
    have one {Secret} {S : Encoding Secret} (k : ∀ J ∈ S.index, Light J) : Costs S.indexer (2 ^ 39) := by
      unfold Encoding.indexer; cases e : S.index; exacts [.pure trivial, costs_index (k _ e) _]
    rw [show pp.bare.iop.under x = V.iopWith x from congrArg (·.iop) (is.tools x)]
    have light := Honest.light_with V x
    refine (Honest.db_of (Costs.bound (n := 2 ^ 52 + 2 ^ 40) (Q := fun _ => True) ?_)).mono (by norm_num) fun _ => id
    exact Costs.step ⟨few_indexer (Honest.string_short V) light.1.1 light.1.2⟩ (by omega) fun _ _ _ _ => (one light.2.1).step (by omega) fun _ _ _ _ =>
      (one light.2.2).step (by omega) fun _ _ _ _ => .pure trivial
  refine few.bind (by norm_num) fun o _ => ?_
  obtain _ | x := o; · trivial
  exact (each x).bind le_rfl fun _ _ => trivial

theorem gives {pp : Given} {h keys} (m : keys ∈ (pp.bare.compiled read s sep).index.evaluate h) : ∃ x k, sep.evaluate h = some x ∧ keys = keysOf pp.bare read s sep x k ∧
    let P := (pp.under x).iop
    (P.weights.keyPasses k.1.1).evaluate h = true ∧ (P.safeguard.keyPasses k.1.2).evaluate h = true ∧ ∀ p, (k.2 p).2.1 = p ∧ (P.keyPasses p (k.2 p).2.2).evaluate h = true := by
  rw [index_eq, Option.mem_def, DeterministicAlgorithm.evaluate_bind] at m
  cases e : sep.evaluate h <;> rw [e] at m; · cases m
  rename_i x
  simp only [Option.elim_some, evaluate_workRuled, indexers, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at m
  obtain rfl := Option.some.inj m
  have k := calm (pp.under x)
  let P := (pp.under x).iop
  let made := P.indexer.evaluate (ruledHash h)
  refine ⟨x, (((P.weights.indexer.evaluate (ruledHash h)).key, (P.safeguard.indexer.evaluate (ruledHash h)).key), fun p => ((p, made p), p, (made p).key)), rfl, rfl,
    takes_iff.2 (k.commits _).1, takes_iff.2 (k.commits _).2, fun p => ⟨rfl, (decides_iff _).2 ?_⟩⟩
  rw [Check.at_bind, Check.at_liftM, Option.bind_some]
  exact congrArg Option.isSome (k.takes _ p).1

theorem some_layout [KL.Final.Intake] (pp : Given) : Nonempty pp.bare.iop.BatchLayout := by
    obtain ⟨V, c, -⟩ := Core.reads pp
    have e : (pp.bare.under pp.separators) = _ := c.interpret _
    have : Nonempty (pp.bare.under pp.separators).iop.BatchLayout := by
      rw [e]; exact ⟨⟨0, (V.placeEquiv 0).symm (KL.Final.Proof.facts (V.rooms.setup 0)).2.1.some⟩⟩
    exact this

/-- The separators and keys of a pair, read off keys for blocks. -/
theorem named_by {pp : Given} (keys : (pp.bare.compiled read s sep).Keys) : ∃ z : DomainSeparators × pp.bare.iop.Keys, ∀ x k, keys = keysOf pp.bare read s sep x k → z = (x, k) := by
  obtain ⟨p⟩ := some_layout pp
  exact ⟨back pp.bare read s sep p keys, by rintro x k rfl; rfl⟩

theorem opened' {Secret A} {S : Encoding Secret} {g draw} {t : Secret → A} {k cm W w r h} (yes : (((S.keyedScheme g draw).onTensors t).opens k cm W (w, r)).evaluate h = true) :
    t w = W ∧ (DeterministicAlgorithm.underOverride workFallback do (S.underKey k).commit g (← draw) w r).evaluate h = cm.1 := by
  simp only [CommitmentScheme.onTensors, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq, Encoding.keyedScheme,
    Encoding.scheme, decides_iff, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard] at yes
  exact ⟨yes.1, by simpa using yes.2⟩

/-- **Binding and soundness.** -/
theorem bindingAndSound_of {ι : Type} (pp : ι → Given) {s : ι → R.Spec} (read : ι → RelationReader R) (sep : ι → DeterministicAlgorithm (Option DomainSeparators))
    (few : ∀ i, DB (sep i) 4416 Any) (pass : ∀ i h x, (sep i).evaluate h = some x → Labelled ((pp i).under x) h)
    (member : ∀ i w, R.IsModel (s i) ((read i).model ((pp i).bare.weights w))) (member' : ∀ i g, R.AreConstraints (s i) ((read i).constraints ((pp i).bare.safeguard g)))
    (holds : ∀ i W G r, (pp i).onTensors.Holds W G ((read i).request r) → R.Holds (s i) ((read i).model W) ((read i).constraints G) r) :
    let X i : ((pp i).bare.compiled (read i) (s i) (sep i)).Extractor := ⟨fun C Q => (modelExtractor C.1 Q).map (read i).model, fun C Q => (safeguardExtractor C.1 Q).map (read i).constraints⟩
    PreprocessingArgument.Binding X adaptiveSoundnessError ∧ PreprocessingArgument.Sound X adaptiveSoundnessError := by
  intro X
  have asks i := index_asks (read := read i) (s := s i) (pp i) (few i)
  refine ⟨⟨fooled_of_game broughtTold asks within (fun _ C => C.1) fun i keys C C' π => ?_, fooled_of_game broughtTold asks within (fun _ C => C.1) fun i keys C C' π => ?_,
    fooled_of_game opensModel asks within (fun _ C => C.1) fun i keys C C' ⟨W, w, ρ⟩ => ?_, fooled_of_game opensSafeguard asks within (fun _ C => C.1) fun i keys C C' ⟨G, g, ρ⟩ => ?_⟩,
    fooled_of_game broughtTold asks within (fun _ C => C.1) fun i keys C C' ⟨⟨π, π'⟩, p, r, proof⟩ => ?_⟩ <;> obtain ⟨⟨x, k⟩, z⟩ := named_by keys <;> let q := (pp i).under x
  · refine (sends_alone q k.1.1 k.1.2 C.1 C'.1 (some (C.2, π)) none).imp fun _ send h Q made yes no => ?_
    obtain ⟨x, k, e, rfl, u, v, -⟩ := gives made
    cases z _ _ rfl
    exact send h Q (pass _ _ _ e) u v (fun _ e => Option.some.inj e ▸ yes) (fun _ e => nomatch e) fun t => (t.1 rfl).elim fun w m => no ⟨_, Option.mem_map_of_mem _ m.1, member i w⟩
  · refine (sends_alone q k.1.1 k.1.2 C.1 C'.1 none (some (C'.2, π))).imp fun _ send h Q made yes no => ?_
    obtain ⟨x, k, e, rfl, u, v, -⟩ := gives made
    cases z _ _ rfl
    exact send h Q (pass _ _ _ e) u v (fun _ e => nomatch e) (fun _ e => Option.some.inj e ▸ yes) fun t => (t.2 rfl).elim fun w m => no ⟨_, Option.mem_map_of_mem _ m.1, member' i w⟩
  · obtain ⟨y, a, b⟩ := sends_model q w ρ
    refine ⟨y, fun h Q made yes no => ⟨y, rfl, ?_⟩⟩
    obtain ⟨x, k, e, rfl, -⟩ := gives made
    cases z _ _ rfl
    obtain ⟨rfl, c⟩ := opened' (S := (pp i).bare.iop.weights) (t := fun w => (read i).model ((pp i).bare.weights w)) yes
    obtain ⟨t, u⟩ := a h (Labelled.first q (pass _ _ _ e))
    dsimp only; rw [u.trans c]
    exact ⟨t, .head _, fun m => no (congrArg (Option.map _) (b _ Q m))⟩
  · obtain ⟨y, a, b⟩ := sends_safeguard q g ρ
    refine ⟨y, fun h Q made yes no => ⟨y, rfl, ?_⟩⟩
    obtain ⟨x, k, e, rfl, -⟩ := gives made
    cases z _ _ rfl
    obtain ⟨rfl, c⟩ := opened' (S := (pp i).bare.iop.safeguard) (t := fun w => (read i).constraints ((pp i).bare.safeguard w)) yes
    obtain ⟨t, u⟩ := a h (Labelled.first q (pass _ _ _ e))
    dsimp only; rw [u.trans c]
    exact ⟨t, .tail _ (.head _), fun m => no (congrArg (Option.map _) (b _ Q m))⟩
  · refine (sends_all q C.1 C'.1 ((read i).request r) proof.opening (p, (k.2 p).2.2, filesOf k.1 C C' π π' (olderProof proof))).imp fun _ send h Q made yes no => ?_
    obtain ⟨x, k, e, rfl, ku, kv, kp⟩ := gives made
    cases z _ _ rfl
    refine send h Q (pass _ _ _ e) ?_ fun ⟨W, mw, G, mg, ok⟩ => no ⟨_, Option.mem_map_of_mem _ mw, _, Option.mem_map_of_mem _ mg, holds i W G r ok⟩
    simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true] at yes
    obtain ⟨⟨a, b⟩, last⟩ := yes
    replace a : (q.iop.weights.verify false false q.iop.drawString k.1.1 C π).evaluate h = true := a
    replace b : (q.iop.safeguard.verify true false q.iop.drawString k.1.2 C' π').evaluate h = true := b
    replace last : (q.iop.verifyRequest (k.2 p).2.1 (k.2 p).2.2 C C' ((read i).request r) proof).evaluate h = true := last
    rw [(kp p).1] at last
    refine checkAll_steps.2 ?_
    simp only [filesOf, Option.getD_none, split_of_verify a, split_of_verify b]
    exact ⟨(kp p).2, ⟨ku, a, fun _ e => nomatch e⟩, ⟨kv, b, fun _ e => nomatch e⟩, last⟩

abbrev Proving [KL.Final.Intake] := SeparatedProverParameters flashProveChecker flashProveTranslator
abbrev Proving.bare [KL.Final.Intake] (pp : Proving) := flashProveTranslator.translate pp.description

section
variable [KL.Final.Intake] (pp : Proving) (unwire : ProofRequest → R.Request)
  (valid : ∀ w g r, R.IsValid s (read.model (pp.bare.weights w)) (read.constraints (pp.bare.safeguard g)) r →
    pp.onTensors.IsValid (pp.bare.weights w) (pp.bare.safeguard g) (read.request r) ∧ unwire (read.request r) = r)

theorem under_mem {D} {I : KeyedIOP D} {data own y} (m : y ∈ I.provers data own) (x) : (⟨y.1.under x, y.2⟩ : Σ H : HonestProvers (I.under x).iop, H.Tape → H.Tape → H.Tape) ∈ (I.under x).provers data own := ⟨y, m, rfl⟩

theorem olds (x) : ((pp.bare.under x).provers pp.proverDescription .univ).Nonempty ∧ ∀ own, ∀ y ∈ (pp.bare.under x).provers pp.proverDescription own,
    ((pp.bare.under x).providerFor pp.onTensors (pure true) y.1 y.2 own).Complete := by
  obtain ⟨V, chosen, tells⟩ := Core.reads pp.toSeparatedParameters
  obtain ⟨passes, unfixed, -⟩ := Proofs.Front.plans_give chosen.is pp.proverPasses
  obtain ⟨-, -, some, setup⟩ := Proved.witnessesExist V _ passes
  obtain ⟨setup, described⟩ := setup (some unfixed)
  rw [show pp.bare.under x = _ from chosen.interpret x]
  refine ⟨⟨_, setup, congrFun described, rfl⟩, ?_⟩
  rintro secrets _ ⟨s, -, rfl⟩
  exact Honest.complete_of_older (Honest.older_complete s _ · · · 1) fun p w g r => (tells.valid p w g r).1

attribute [local irreducible] drawSalts withWorkFallback in
theorem provider_few : ∀ own, ∀ y ∈ pp.bare.provers pp.proverDescription own, (pp.bare.provider read s sep y.1 y.2 own).QueryBound (2 ^ 55) := by
  obtain ⟨V, chosen, -⟩ := Core.reads pp.toSeparatedParameters
  rw [show pp.bare = _ from chosen.bare]
  rintro own _ ⟨all, -, rfl⟩
  have c x := Framing.cheap_framed all.tables (first := fun _ => false) all.accepted all.alone all.scoresToTry x
  have tape := (c pp.separators).tape
  have start := (modest_plans (first := fun _ => false) all.accepted 0).start false nofun
  have string : V.iop.randomString.length = (V.contents 0).schedules.index.counts.sum := string_length (V.rooms.setup 0).toPublicFiles V.toConstrainedModel
  refine ⟨fun k w => ?_, fun k ⟨w, first, _, made⟩ g => ?_, fun ⟨x, p, index⟩ ⟨secrets, ρ, salts, made⟩ r => ?_⟩
  · refine bound_after tape fun ρ => bound_after (bound_salts _) fun salts => bound_before ?_ fun _ => bound_pure ..
    refine bound_mono (Costs.bound (n := 2 ^ 49) (Q := fun _ => True) ?_) (by norm_num)
    refine Costs.step (costs_string V.iop) (by omega) fun s _ r e => ?_
    exact (costs_release (Framing.releases_reframed (releases_files V false false ..)) (by dsimp only [cond]; omega)).mono (by dsimp only [cond]; omega)
  · refine bound_after tape fun ρ => bound_after (bound_salts _) fun salts => bound_before ?_ fun _ => bound_pure ..
    refine bound_mono (Costs.bound (n := 2 ^ 49) (Q := fun _ => True) ?_) (by norm_num)
    refine Costs.step (costs_string V.iop) (by omega) fun s _ r e => ?_
    exact (costs_release (Framing.releases_reframed (releases_files V true false ..)) (by dsimp only [cond]; omega)).mono (by dsimp only [cond]; omega)
  · refine bound_after ((c x).batchTape p) fun τ => bound_after (bound_salts _) fun s => bound_before ?_ fun _ => bound_pure ..
    exact bound_mono ((c x).batch ..) (by norm_num)

include valid in
/-- **Completeness**, under any separators. -/
theorem complete_of : (pp.bare.provers pp.proverDescription .univ).Nonempty ∧ ∀ own, ∀ y ∈ pp.bare.provers pp.proverDescription own,
    (pp.bare.provider read s sep y.1 y.2 own).QueryBound (2 ^ 55) ∧ (pp.bare.provider read s sep y.1 y.2 own).Complete :=
  ⟨let ⟨_, y, m, _⟩ := (olds pp pp.separators).1; ⟨y, m⟩, fun own y m => ⟨provider_few pp own y m,
    complete (M := SpecOnTensors.IsModel) (C := SpecOnTensors.AreConstraints) (V := SpecOnTensors.IsValid) pp.onTensors unwire (fun w g r _ => valid w g r) fun x => (olds pp x).2 own _ (under_mem m x)⟩⟩

include valid in
theorem hides_after : ∃ S, ∀ own, ∀ y ∈ pp.bare.provers pp.proverDescription own, HidesAfter (pp.bare.provider read s sep y.1 y.2 own).stateful S 1 (pp.bare.compiled read s sep).index
    (min pp.bound.batches (2 ^ 15)) fun n m k => Hand.handBound 0 n m (min k (min pp.bound.batches (2 ^ 15))) := by
  have each x : ∃ S, ∀ own, ∀ y ∈ (pp.bare.under x).provers pp.proverDescription own, HidesAfter ((pp.bare.under x).providerFor pp.onTensors (pure true) y.1 y.2 own).stateful S 1
      ((pp.bare.under x).forSpec pp.onTensors (pure true)).index (min pp.bound.batches (2 ^ 15)) fun n m k => Hand.handBound 0 n m (min k (min pp.bound.batches (2 ^ 15))) := by
    obtain ⟨V, chose, tells⟩ := Core.reads pp.toSeparatedParameters
    rw [show pp.bare.under x = _ from chose.interpret _]
    exact Hand.single_hides chose.is pp.proverPasses tells ..
  choose S each using each
  obtain ⟨p⟩ := some_layout pp.toSeparatedParameters
  exact ⟨_, fun own y m => hides (M := SpecOnTensors.IsModel) (C := SpecOnTensors.AreConstraints) (V := SpecOnTensors.IsValid) pp.onTensors unwire (fun w g r _ => valid w g r) p (S := S) fun x => each x own _ (under_mem m x)⟩
end

/-- **Zero knowledge**, under any separators. -/
theorem hides_of [KL.Final.Intake] {ι : Type} (pp : ι → Proving) {s : ι → R.Spec} (read : ι → RelationReader R) (sep : ι → DeterministicAlgorithm (Option DomainSeparators)) (few : ∀ i, DB (sep i) (2 ^ 13) Any)
    (unwire : ι → ProofRequest → R.Request) (valid : ∀ i w g r, R.IsValid (s i) ((read i).model ((pp i).bare.weights w)) ((read i).constraints ((pp i).bare.safeguard g)) r →
      (pp i).onTensors.IsValid ((pp i).bare.weights w) ((pp i).bare.safeguard g) ((read i).request r) ∧ unwire i ((read i).request r) = r) :
    let A i := (pp i).bare.compiled (read i) (s i) (sep i)
    ∃ S : ∀ i, StatefulSimulator (A i).Keys (A i).Published ((A i).KeyName × R.Request) (A i).Proof,
      ∀ (κ : Type) (at' : κ → ι) (P : ∀ j, (A (at' j)).Provider) (N : κ → ℕ), (∀ j, N j ≤ min (pp (at' j)).bound.batches (2 ^ 15)) → (∀ j, ∃ own, ∃ y ∈ (pp (at' j)).bare.provers (pp (at' j)).proverDescription own, P j = (pp (at' j)).bare.provider _ _ _ y.1 y.2 own) →
        StatefulProver.ZeroKnowledge (fun j => (A (at' j)).index) (P · |>.stateful) (S <| at' ·) N fun n k => zeroKnowledgeErrorAt n k + k * n / 2 ^ 230 := by
  intro A
  choose S each using fun i => hides_after (sep := sep i) (pp i) (unwire i) (valid i)
  refine ⟨S, fun κ at' P N le specified => picked 1 (ε := fun n m k => Hand.handBound 0 n m (min k (2 ^ 15))) (fun j => (index_few (pp (at' j)).toSeparatedParameters (few _)).bound) (fun j => ?_) fun _ _ _ => .inr (Hand.single_le ..)⟩
  obtain ⟨own, y, m, e⟩ := specified j
  rw [e]
  exact fun n u k session keys Q a b => (each _ own y m n u k { session with few := session.few.trans (min_le_min le_rfl (le j)) } keys Q a b).mono (add_le_add (Hand.handBound_mono le_rfl le_rfl le_rfl (min_le_min le_rfl (min_le_right ..))) le_rfl)

theorem many [KL.Final.Intake] (pp : Proving) : 2 ^ 13 ≤ min pp.bound.batches (2 ^ 15) := Hand.many pp

end Proofs.Pair
