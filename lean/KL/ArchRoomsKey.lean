-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRoomsKey.lean: runs that make a key for each room, and runs for any keys: the side of their commitments, and the game over runs at the hash function. After KL/OnceTight. -/
import KL.ArchKeySame
import KL.ArchKeyMet
import KL.ArchRunsSetups
import KL.OnceSchemeTie
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch
open KL.Final FlashProve FlashProve.Compiler VerifiableInference AnyFiles Counted
open CommitAndProve.Architecture.FromKeyed (both)
local notation "Side" => CommitAndProve.Architecture.Side
/-- A run of rooms makes up to 32 indexes of batches and two of commit programs. -/
def roomsError : ℕ → ℕ → ℕ → ℝ≥0∞ := errorBy 34 (2 ^ 54)
/-- A run for any keys makes the two indexes of the commit programs. -/
def keysError : ℕ → ℕ → ℕ → ℝ≥0∞ := errorBy 2 (2 ^ 42)
namespace Proof

/-! ## The side -/

/-- Openings, step 5 and extractor of a setup's commit programs, under these keys. -/
def sideAt (first : Setup) : (part : Part) → (Hash → Set (Unit × Option (Paths.Once ℕ))) → Side 256
  | none, keys => let P := first.protocols
    ⟨first.Weights, _, Keyed.Sealed, Bytes, keys, fun f _ cm w => ∃ coins, true ∈ ((Keyed.ruled (DeterministicOracleAlgorithm.asExperimentStep do pure (decide ((← P.model.commit P.randomString w coins) = cm.1)))).run f).support,
      fun f ck cm π => (Keyed.decides (Keyed.Once.checkUnder (N := ℕ) P.model P.randomString ck.1.2 cm π)).run f, fun _ _ cm => first.extractor cm.1⟩
  | some _, keys => let P := first.protocols
    ⟨first.Safeguard, _, Keyed.Sealed, Bytes, keys, fun f _ cm s => ∃ coins, true ∈ ((Keyed.ruled (DeterministicOracleAlgorithm.asExperimentStep do pure (decide ((← first.safeguardPart.commit P.randomString s coins) = cm.1)))).run f).support,
      fun f ck cm π => (Keyed.decides (Keyed.Once.checkUnder (N := ℕ) first.safeguardPart P.randomString ck.1.2 cm π)).run f, fun _ _ cm => first.safeguardExtractor cm.1⟩
theorem sideAt_eq (first : Setup) (part : Part) {keys} (e : ∀ f, keys f = {((), first.indexedKey part.isSome (endRule.on f))}) : sideAt first part keys = sideBy (commitFiles first part) part := by
  obtain _ | b := part
  · have k := modelReadsItsKey first
    refine side_ext (funext fun f => (e f).trans (congrArg (fun x => {((), x)}) (indexedKey_eq first false _))) fun f ck _ m => ⟨funext₂ fun cm w => propext (exists_congr fun r => yes_iff.trans ?_), funext₂ fun cm π => ?_, funext fun cm => (congrFun k.2.1 cm.1 :)⟩
    · have := k.2.2.1 f w r; rw [PublicFiles.commit, evaluate_underRule, evaluate_underRule] at this
      exact iff_of_eq (congrArg (· = _) this)
    · cases m
      exact (Keyed.Proof.Sound.run_decides ..).trans (congrArg (PMF.pure ·.isSome) ((congrArg (fun p : Committed ℕ _ => Check.at _ (Keyed.Once.checkUnder p _ _ cm π)) k.1.1).trans (deaf (CommitKey.model_deaf _) ..)))
  · have k := safeguardReadsItsKey first
    refine side_ext (funext fun f => (e f).trans (congrArg (fun x => {((), x)}) (indexedKey_eq first true _))) fun f ck _ m => ⟨funext₂ fun cm s => propext ?_, funext₂ fun cm π => ?_, funext fun cm => (congrFun k.2.1 cm.1 :)⟩
    · have e τ r x := k.2.2.1 f s τ r x
      simp only [PublicFiles.commitSafeguard, evaluate_underRule] at e
      refine ⟨fun ⟨⟨⟨τ, r⟩, x⟩, y⟩ => ⟨_, (e τ r x).symm.trans (yes_iff.1 y)⟩, fun ⟨⟨⟨τ, r⟩, x⟩, y⟩ => ⟨((τ, fun _ => r []), x), yes_iff.2 ((e τ _ x).trans (.trans ?_ y))⟩⟩
      exact Final.Proof.commit_at rfl .rfl rfl rfl
    · cases m
      exact (Keyed.Proof.Sound.run_decides ..).trans (congrArg (PMF.pure ·.isSome) ((congrArg (fun p : Committed ℕ _ => Check.at _ (Keyed.Once.checkUnder p _ _ cm π)) k.1.1).trans (deaf (CommitKey.safeguard_deaf _) ..)))
/-- The keys of an indexer without coins. -/
theorem keys_eq {K A : Type} {index : CommitAndProve.OracleAlgorithm 256 (Option A)} {f} {g : A → K} {key} (run : ∃ own, index.run f = .pure (some own) ∧ g own = key) : {ck | ∃ keys, some keys ∈ (index.run f).support ∧ g keys = ck} = {key} := by
  obtain ⟨own, a, rfl⟩ := run
  refine Set.ext fun ck => ?_
  simp only [a, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq, exists_eq_left, Set.mem_ofPred_eq]; exact eq_comm

/-! ## The game -/

theorem steady_map {A B : Type} {e : Commitment → QueryLog → Option A} {e' : Commitment → QueryLog → Option B} {g : A → B} (inj : g.Injective) (same : ∀ c log, e' c log = (e c log).map g) {named c log w} (k : w ∈ steadyBy e' named c log) :
    ∃ v ∈ steadyBy e named c log, g v = w := by
  obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 k
  obtain ⟨v, u, rfl⟩ := Option.map_eq_some_iff.1 ((same ..).symm.trans a)
  exact ⟨v, steadyBy_of u fun x m => Option.map_injective inj ((same ..).symm.trans ((of_decide_eq_true b x m).trans (a.symm.trans (same ..)))), rfl⟩
section
variable {I Key : Type} {kinds : I → ℕ → Bool} (rooms : ∀ i, Rooms (kinds i)) {Name : I → Type} (room : ∀ i, Name i → (rooms i).Room)
/-- What a run of rooms indexes. -/
def makingRooms (i : I) := Keyed.Once.both (Keyed.Indexed.Rooms.index (rooms i) (room i)) (rooms i).outer.make
variable {rooms} (formed : ∀ i, (rooms i).FormedOnce)
include formed
theorem makingRooms_few [Lifetime] (i) : FewAlg (makingRooms rooms room i) (2 ^ 54) Any ∧ (makingRooms rooms room i).underRule endRule = makingRooms rooms room i :=
  have once := Keyed.Once.Proof.fewOnce ((formed i).2 0).1.2.1 ((rooms i).setup 0).onceFrame
  ⟨(Keyed.Once.Proof.few_both (Keyed.Once.Rooms.Proof.fewIndex (formed i) _) once.1).mono (fun _ => id) (by norm_num),
    Keyed.Once.Proof.plain_both (Credit.Only.ruled (Q := Any) ((Credit.Only.each fun j _ => Final.Keyed.Proof.plainIndex ((formed i).1 j).1 _).seq fun _ _ => trivial)) once.2⟩
theorem acrossRooms [Lifetime] (kin : Final.Once.Proof.Kin fun j : Σ i, (rooms i).Room => (rooms j.1).setup j.2) :
    Across (makingRooms rooms room) (fun h c named log (x : Σ i, _ ⊕ _ × _ × (rooms i).KeyedProof × _) => let R := rooms x.1; let first := R.setup 0
      R.outer.Wrong (Paths.takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart (steadyBy R.extractor named) (steadyBy R.safeguardExtractor named)
        (fun m w => (R.setup m.1).ValidOutput (w.at m.1)) (fun m w s => (R.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) h c log x.2) roomsError := by
  refine (acrossBy kin (fun i => (List.finRange _).map fun j => ⟨⟨i, j⟩, (Final.Proof.facts ((rooms i).setup j)).2.1.some⟩) (fun i => [⟨i, 0⟩]) (a := 34) (fun i => by have := (rooms i).few; simp; omega)
    (makingRooms_few room formed · |>.1) (makingRooms_few room formed · |>.2) fun i h => ?_).via
    (fun x => x.2.elim (fun y => ⟨⟨x.1, 0⟩, .inl y⟩) fun y => ⟨⟨x.1, y.2.2.1.1.1.1⟩, .inr (y.1, y.2.1, ((y.2.2.1.1.1.2, y.2.2.1.1.2), y.2.2.1.2), y.2.2.2)⟩) ?_ fun _ _ _ => le_rfl
  · rw [List.flatMap_map, List.flatMap_singleton]
    exact (Keyed.Once.Proof.asks_both ..).trans (congrArg (· ++ _) ((asks_bind ..).trans ((List.append_nil _).trans (asks_mapM ..))))
  rintro h c named log ⟨i, ⟨z, a, b⟩ | ⟨p, o, π, y⟩⟩ ⟨yes, no⟩
  · exact ⟨yes, no⟩
  obtain ⟨l, pass, no⟩ := no
  refine ⟨yes, l, (congrArg (Check.at h <| · >>= _) (Rooms.Once.Proof.batch_eq (rooms i) (formed i) c π)).symm.trans pass, fun ⟨w, a, g, b, k⟩ => no ?_⟩
  obtain ⟨w, a', rfl⟩ := steady_map (g := (Rooms.Weights.at · π.1.1.1)) (fun _ _ e => Subtype.ext (congrArg (·.1) e)) (fun c log => (Rooms.Proof.finds (rooms i) _ c log).1) a
  obtain ⟨g, b', rfl⟩ := steady_map (g := (Rooms.Safeguard.at · π.1.1.1)) (fun _ _ e => Subtype.ext (congrArg (·.1) e)) (fun c log => (Rooms.Proof.finds (rooms i) _ c log).2) b
  exact ⟨w, a', g, b', k⟩
end
section
variable {I : Type} {Name : I → Type} {keys : ∀ i, Final.Keys (Name i)} (formed : ∀ i, (keys i).FormedOnce)
include formed
theorem makingKeys_few (i) : FewAlg (keys i).outer.make (2 ^ 42) Any ∧ (keys i).outer.make.underRule endRule = (keys i).outer.make :=
  Keyed.Once.Proof.fewOnce ((formed i).2 (keys i).base).1.2.1 ((keys i).setup (keys i).base).onceFrame
theorem acrossKeys (kin : Final.Once.Proof.Kin fun j : Σ i, Name i => (keys j.1).setup j.2) :
    Across (fun i => (keys i).outer.make) (fun h c named log (x : Σ i, _ ⊕ _ × _ × (keys i).KeyedProof × _) => let R := keys x.1; let first := R.setup R.base
      R.outer.Wrong (Paths.takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart (steadyBy R.extractor named) (steadyBy R.safeguardExtractor named)
        (fun m w => (R.setup m.1).ValidOutput (w.at m.1)) (fun m w s => (R.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) h c log x.2) keysError := by
  refine (acrossBy kin (fun _ => []) (fun i => [⟨i, (keys i).base⟩]) (a := 2) (fun _ => le_rfl) (makingKeys_few formed · |>.1) (makingKeys_few formed · |>.2) fun i h => by rw [List.flatMap_singleton]; rfl).via
    (fun x => x.2.elim (fun y => ⟨⟨x.1, (keys x.1).base⟩, .inl y⟩) fun y => ⟨⟨x.1, y.2.2.1.1.1.1⟩, .inr (y.1, y.2.1, ((y.2.2.1.1.1.2, y.2.2.1.1.2), y.2.2.1.2), y.2.2.2)⟩) ?_ fun _ _ _ => le_rfl
  rintro h c named log ⟨i, ⟨z, a, b⟩ | ⟨p, o, π, y⟩⟩ ⟨yes, no⟩
  · exact ⟨yes, no⟩
  obtain ⟨l, pass, no⟩ := no
  refine ⟨yes, l, (congrArg (Check.at h <| · >>= _) (Keys.Once.Proof.batch_eq (keys i) (formed i) c π)).symm.trans pass, fun ⟨w, a, g, b, k⟩ => no ?_⟩
  obtain ⟨w, a', rfl⟩ := steady_map (g := (Keys.Weights.at · π.1.1.1)) (fun _ _ e => Subtype.ext (congrArg (·.1) e)) (fun c log => (Keys.Proof.finds (keys i) _ c log).1) a
  obtain ⟨g, b', rfl⟩ := steady_map (g := (Keys.Safeguard.at · π.1.1.1)) (fun _ _ e => Subtype.ext (congrArg (·.1) e)) (fun c log => (Keys.Proof.finds (keys i) _ c log).2) b
  exact ⟨w, a', g, b', k⟩
end
end Proof
end KL.Arch
