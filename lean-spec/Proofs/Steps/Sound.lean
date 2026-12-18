-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.OnceSchemeRooms
import Proofs.Iop.Theorems
import Proofs.Steps.SoundGames

open scoped Proofs.Conditions
open Statements Proofs.Iop Proofs.Games Proofs.Steps

namespace Proofs.Steps
open FlashProve KL.Credit KL.Final
open HashCore.Game (use)

theorem unruled {α Q} : ∀ {a : DeterministicAlgorithm α}, Only (use · ≠ 44) a.toSrc Q → a.underOverride workFallback = a
  | .done _, _ => rfl
  | .query _ k, ⟨⟨y, rfl, a⟩, n⟩ => by
    have : workFallback (Compiler.bitsOf y) = .query (Compiler.bitsOf y) .done := by
      unfold workFallback; dsimp only; split; · rfl
      rename_i e; exact absurd ((congrArg use (HashCore.bitsOfBytes_injective (of_decide_eq_true (List.find?_some e :)))).trans (Compiler.use_tagged (by omega) _)) a
    rw [DeterministicAlgorithm.underOverride, this]; exact congrArg _ (funext fun d => unruled (n d))

theorem mapM_map {m α β γ} [Monad m] [LawfulMonad m] (f : α → m β) (g : β → γ) (l : List α) :
    (l.mapM fun a => f a >>= fun b => pure (g b)) = l.mapM f >>= fun r => pure (r.map g) := by
  induction l <;> simp [*, -bind_pure_comp]

theorem bind_mapM {m α β γ} [Monad m] [LawfulMonad m] (f : α → m β) (l : List α) : ∀ {g g' : List β → m γ}, (∀ r, r.length = l.length → g r = g' r) →
    l.mapM f >>= g = l.mapM f >>= g' := by
  induction l with
  | nil => exact fun e => by simp [e [] rfl]
  | cons a l ih => exact fun e => by simp only [List.mapM_cons, bind_assoc, pure_bind]; exact bind_congr fun _ => ih fun r k => e _ (congrArg (· + 1) k)

variable {scope} (files : ParsedVerifierDescription scope)

theorem indexer_src : files.iop.indexer.toSrc = KL.Keyed.Indexed.Rooms.index files.rooms id >>= fun made => pure fun q => .of (made q.1) := by
  let first i := (Proof.facts (files.rooms.setup i)).2.1.some
  let p i := (files.placeEquiv i).symm (first i)
  rw [HolographicProtocol.indexer, files.indices_eq p, DeterministicAlgorithm.toSrc_bind, mapM_src, List.mapM_map, KL.Keyed.Indexed.Rooms.index, bind_assoc]
  refine (congrArg (List.mapM · _ >>= _) (funext fun i => (files.sameIndexed ⟨i, p i⟩).commit_src (P := files.iop) (files.randomString_shared i).symm (first i))).trans ?_
  rw [mapM_map, bind_assoc]
  refine bind_mapM _ _ fun r l => congrArg VerifiableInference.DeterministicOracleAlgorithm.done (funext fun q => ?_)
  have : q.1.1 < r.length := by rw [l, List.length_finRange]; exact q.1.2
  show (r.map _).getD q.1.1 _ = CommittedIndex.of (r.getD q.1.1 _)
  simp [this]

/-- The page's indexer runs the implementation's. -/
theorem index_src : ∃ g : _ → _, files.iop.makeKeys.toSrc =
    KL.Keyed.Once.both (KL.Keyed.Indexed.Rooms.index files.rooms id) files.rooms.outer.make >>= fun made => pure (g made) := by
  let a : DeterministicAlgorithm ((IndexKey × IndexKey) × (files.iop.BatchLayout → CommittedIndex)) := do
    let made ← files.iop.indexer
    let first ← files.iop.weights.indexer
    let second ← files.iop.safeguard.indexer
    pure ((first.key, second.key), made)
  have all : ∃ g : _ → _, a.toSrc = KL.Keyed.Once.both (KL.Keyed.Indexed.Rooms.index files.rooms id) files.rooms.outer.make >>= fun made => pure (g made) := by
    let S := (files.rooms.setup 0).kernel
    let own (made : KL.Stamps) (g : Bool) : CommittedIndex := if S.hasIndex g then .of (made g) else {}
    refine ⟨fun made => (((own made.2 false).key, (own made.2 true).key), fun p => .of (made.1 p.1)), ?_⟩
    simp only [a, DeterministicAlgorithm.toSrc_bind, indexer_src, bind_assoc, pure_bind]
    erw [(files.weightsSide 0).indexer_src, (files.safeguardSide 0).indexer_src]
    show _ = (KL.Keyed.Indexed.Rooms.index files.rooms id >>= fun made => S.makeOnce _ >>= fun seals => pure (made, seals)) >>= _
    simp only [KL.Guarded.makeOnce, bind_assoc, pure_bind]; rfl
  obtain ⟨g, all⟩ := all
  have plain : a.underOverride workFallback = a := unruled (Q := fun _ => True) (by
    rw [all]
    refine Only.seq (P := fun _ => True) (Only.seq (P := fun _ => True) ?_ fun _ _ => (Once.Proof.plainOnce (files.formedOnce 0).2.1 _).seq fun _ _ => trivial) fun _ _ => trivial
    exact (Only.each fun i _ => Keyed.Proof.plainIndex (files.formed i).1 _).seq fun _ _ => trivial)
  exact ⟨g, (congrArg (·.toSrc) plain).trans all⟩

theorem index_few : Compiler.FewAlg files.iop.makeKeys.toSrc (2 ^ 54) Compiler.Any :=
  letI := Lifetime.shortest
  have ⟨_, index⟩ := index_src files
  have both : Compiler.FewAlg (KL.Keyed.Once.both (KL.Keyed.Indexed.Rooms.index files.rooms id) files.rooms.outer.make) (2 ^ 54) Compiler.Any :=
    (KL.Keyed.Once.Rooms.Proof.fewIndex files.roomsFormedOnce id).bind (fun _ _ => (KL.Keyed.Indexed.Proof.few_map _ ((files.formedOnce 0).2.1.few_make _)).mono (fun _ => id) (by norm_num)) (by norm_num)
  index ▸ both.bind (fun _ _ => trivial) le_rfl

theorem index_eval {P : HolographicProtocol} (h) : P.compiled.index.evaluate h = let h := ruledHash h
    (P.commitKeys h, fun (p, c) => ((p, c, P.indexer.evaluate h p), p, c, (P.indexer.evaluate h p).key)) := by
  refine (evaluate_workRuled ..).trans ?_
  iterate 3 refine (DeterministicAlgorithm.evaluate_bind ..).trans ?_
  rfl

theorem keys_eval {P : HolographicProtocol} (h) : P.makeKeys.evaluate h = (P.commitKeys (ruledHash h), P.indexer.evaluate (ruledHash h)) := by
  refine (evaluate_workRuled ..).trans ?_
  iterate 3 refine (DeterministicAlgorithm.evaluate_bind ..).trans ?_
  rfl

theorem commitKeys_pass (h) : Check.at h (files.iop.weights.checkKey (files.iop.commitKeys h).1) = some () ∧ Check.at h (files.iop.safeguard.checkKey (files.iop.commitKeys h).2) = some () :=
  ⟨((files.weightsSide 0).stamped (files.formedOnce 0).2.1 ⟨rfl, rfl⟩ h).passes, ((files.safeguardSide 0).stamped (files.formedOnce 0).2.1 ⟨rfl, rfl⟩ h).passes⟩

theorem takes_iff {Secret} {S : Encoding Secret} {key h} : (S.keyPasses key).evaluate h = true ↔ Check.at (ruledHash h) (S.checkKey key) = some () :=
  (decides_iff _).trans (by rcases Check.at _ _ with _ | ⟨⟩ <;> simp)
end Proofs.Steps

theorem Proved.indexerKeysPass : delta% Statements.Goal.indexerKeysPass := by
  intro _ files P
  refine ⟨(RandomizedAlgorithm.queryBound_toSrc ..).1 (DeterministicAlgorithm.toSrc_toRandomized _ ▸ (index_few files).queryBound), fun h => ?_⟩
  rw [keys_eval]
  refine ⟨takes_iff.2 (commitKeys_pass files _).1, takes_iff.2 (commitKeys_pass files _).2, fun p => ⟨congrArg Option.isSome (files.index_eq p), (decides_iff _).2 ?_⟩⟩
  obtain ⟨k, e, -⟩ := files.indexes (ruledHash h) p (files.placeEquiv p.1 p.2)
  rw [Check.at_bind, Check.at_liftM, Option.bind_some, e, files.index_eq]
  exact congrArg Option.isSome (((files.sameIndexed p).take_iff (files.randomString_shared p.1).symm _ _ _).1 k.taken).1

namespace Proofs.Steps
open scoped ENNReal Classical
/-- Two commit keys, as the implementation's seals. -/
def sealsOf (a b : IndexKey) (g : Bool) : KL.Paths.Indexed KL.Tag := let k := bif g then b else a; ⟨k.tag, k.commitment, default, default⟩

attribute [local irreducible] DeterministicAlgorithm.evaluate HolographicProtocol.verify HolographicProtocol.readOpenings HolographicProtocol.drawString decides HolographicProtocol.makeKeys Encoding.verify Encoding.keyPasses RarelyFooledAfter KL.AnyFiles.After HolographicProtocol.commitKeys in
theorem onDigests_of {P : HolographicProtocol} {E E' ε Y W} (after : KL.AnyFiles.After (X := Y) P.makeKeys.toSrc W ε) (s s' : IndexKey × IndexKey → IndexKey × Bytes → Y) (t : ProofRequest → P.Proof → Bytes → Y)
    (a : ∀ h C C' log x, (P.weights.keyPasses x.1).evaluate h = true → (P.weights.verify false false P.drawString x.1 (P.weights.split C x.2).1 (P.weights.split C x.2).2).evaluate h = true → E C log = none →
      W (ruledHash h) (C, C') log (s (P.commitKeys (ruledHash h)) x))
    (b : ∀ h C C' log x, (P.safeguard.keyPasses x.1).evaluate h = true → (P.safeguard.verify true false P.drawString x.1 (P.safeguard.split C' x.2).1 (P.safeguard.split C' x.2).2).evaluate h = true → E' C' log = none →
      W (ruledHash h) (C, C') log (s' (P.commitKeys (ruledHash h)) x))
    (c : ∀ h C log r (π : P.Proof) o, (P.verify C (r.score :: r.prompt) r.output π).evaluate h = true → (P.readOpenings (C, π.2.2.safeguardCommitment) π [o] false).evaluate h (slotNumber π.2.2.slotString) = some r.bits →
      (¬ ∃ w ∈ E C log, ∃ g ∈ E' π.2.2.safeguardCommitment log, P.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = P.bits π.1 w g (r.score :: r.prompt) r.output) →
      W (ruledHash h) (C, π.2.2.safeguardCommitment) log (t r π o)) : P.SoundOnDigests E E' ε := by
  have two {h} {a b : DeterministicAlgorithm Bool} (yes : (a >>= fun x => b >>= fun y => pure (x && y)).evaluate h = true) : a.evaluate h = true ∧ b.evaluate h = true := by
    simpa only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true] using yes
  refine ⟨fooled_of_after after (s ·.1) fun h c log x yes no => by rw [keys_eval]; exact a h _ _ log x (two yes).1 (two yes).2 no,
    fooled_of_after after (s' ·.1) fun h c log x yes no => by rw [keys_eval]; exact b h _ _ log x (two yes).1 (two yes).2 no, fooled_of_after after (fun _ x => t x.1 x.2.1 x.2.2) ?_⟩
  rintro h ⟨C, C'⟩ log ⟨r, π, o⟩ yes no
  obtain ⟨listed, rfl, yes, told⟩ := checkAll_iff.1 yes
  exact c h C log r π o yes (checkWithoutTexts_iff.1 told) fun ⟨w, u, g, v, k⟩ => no ⟨w, u, g, v, listed, k⟩

set_option maxHeartbeats 800000 in
theorem named {scope} [KnownFormats scope] [KnownOutputs scope] [KnownVerdicts scope] :
      ∀ verifierDescription : ParsedVerifierDescription scope,
      let P := verifierDescription.iop
      let S := verifierDescription.format
      let E b := FormatExtractor.secret Steps.extractor (S b)
      P.SoundOnDigests (E false) (E true) finalSoundnessError ∧
      (∀ b, BindsWith (fun M randomness =>
          DeterministicAlgorithm.underOverride workFallback do
            (S b).loose.encoding.commit b (← P.drawString) M randomness)
        (Steps.extractor (S b).loose) fixedBindingError) ∧
      P.SoundWithBits (FormatExtractor.secret Steps.extractor (S false)) (FormatExtractor.secret Steps.extractor (S true)) := by
  intro files P S E
  refine ⟨?_, loose_binds files, soundWithVerdicts files⟩
  rw [show E false = files.extractor from (secrets_eq files).1, show E true = files.safeguardExtractor from (secrets_eq files).2]
  obtain ⟨g, index⟩ := index_src files
  have few : FlashProve.Compiler.FewAlg P.makeKeys.toSrc (2 ^ 54) FlashProve.Compiler.Any := index_few files
  have after := KL.Final.Once.Proof.afterRooms files.rooms files.roomsFormedOnce (made := List.finRange _) (List.length_finRange.trans_le files.few) (fun i => (KL.Final.Proof.facts (files.rooms.setup i)).2.1.some) few fun h => by
    rw [index]
    show FlashProve.Compiler.asks h ((KL.Keyed.Indexed.Rooms.index files.rooms id >>= fun made => files.rooms.outer.make >>= fun seals => pure (made, seals)) >>= _) = _
    simp [KL.Keyed.Indexed.Rooms.index, -bind_pure_comp]
  rw [← finalSoundnessError_eq] at after
  let K := (files.rooms.setup 0).kernel
  have both {h a b} (u : Check.at h (P.weights.checkKey a) = some ()) (v : Check.at h (P.safeguard.checkKey b) = some ()) :
      FlashProve.Compiler.Check.at h (KL.Paths.takeBoth (K.takeOnce (files.rooms.setup 0).onceFrame) (sealsOf a b)) = some () ∧
        P.weights.Keyed false files.rooms.tagged.model files.rooms.tagged.modelLink a (files.rooms.outer.keys (sealsOf a b)).1 ∧
        P.safeguard.Keyed true (files.rooms.setup 0).safeguardPart files.rooms.tagged.safeguardLink b (files.rooms.outer.keys (sealsOf a b)).2 := by
    obtain ⟨a1, -, a2, -⟩ := (files.weightsSide 0).of_passes u
    obtain ⟨b1, -, b2, -⟩ := (files.safeguardSide 0).of_passes v
    have x := (files.weightsSide 0).keyed a2; have y := (files.safeguardSide 0).keyed b2
    rw [a1] at x; rw [b1] at y
    exact ⟨(FlashProve.Compiler.Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, a2, b2⟩), x, y⟩
  have honest h := commitKeys_pass files (ruledHash h)
  refine onDigests_of after (fun k f => .inl (sealsOf f.1 k.2, some f.2, none)) (fun k f => .inl (sealsOf k.1 f.1, none, some f.2))
    (fun r π o => .inr (r.score :: r.prompt, r.output, files.srcProof π, [o])) (fun h C C' log π took yes no => ?_) (fun h C C' log π took yes no => ?_) ?_
  · obtain ⟨a, b, -⟩ := both (takes_iff.1 took) (honest h).2
    refine ⟨⟨a, ?_, rfl⟩, fun k => ?_⟩
    · exact List.take_append_drop _ π.2 ▸ perhaps_of (cm := (P.weights.split C π.2).1) b yes
    · cases (files.lifts _ _ _ (Option.get_mem (k.1 rfl))).symm.trans no
  · obtain ⟨a, -, b⟩ := both (honest h).1 (takes_iff.1 took)
    refine ⟨⟨a, rfl, ?_⟩, fun k => ?_⟩
    · exact List.take_append_drop _ π.2 ▸ perhaps_of (cm := (P.safeguard.split C' π.2).1) b yes
    · exact Option.isSome_iff_ne_none.1 (k.2 rfl) (Option.map_eq_none_iff.1 no)
  rintro h C log r ⟨p, key, f⟩ opening yes told bad
  obtain ⟨found, a, b⟩ := (files.outers p).all_of h [opening] yes
  refine ⟨rfl, found, a, fun ⟨w, u, g, v, valid, right⟩ => ?_⟩
  obtain ⟨g, rfl⟩ := files.safeguardEquiv.surjective g
  refine bad ⟨_, files.lifts _ _ _ u, g, pull_eq_some.2 v, ((files.outputsAgree.validOutput_room (files.arrayOf_weightsOf w).symm p.1 ..).1 valid).2, ?_⟩
  exact (files.isReading_of_accepted files.verdictsAgree _ _ _ ⟨_, _, _, yes⟩ w g _).1 (right _ (Proofs.Compiler.number_eq ▸ b _ _ told))
end Proofs.Steps
