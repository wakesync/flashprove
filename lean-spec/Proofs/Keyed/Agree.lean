-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PathsNamed
import Proofs.Keyed.Defs

/-! A protocol that matches a sealing is checked as under the implementation's keys, at every hash function. -/

noncomputable section
open FlashProve FlashProve.Compiler VerifiableInference KL.ByName in
theorem KL.Paths.Key.split {W S V : Type} {P : Protocol W S V} (K : KL.Paths.Key P) (cs files kept) : K.batch cs files kept = K.ended cs files kept >>= fun x => pure x.1 := by
  simp only [batch, batchBy, front, opened, ended, endedWith, map_eq_pure_bind, run_eq, bind_assoc, pure_bind, ← whole_map, liftM_bind]
  cases P.safeguard <;> rfl

namespace KL.Paths.Sealing
open FlashProve FlashProve.Compiler VerifiableInference
variable {Mode Tag W S V : Type} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes) (cs : Commitment × Commitment) (proof : X.Proof)
def ended : Check ((Bytes × (modes.at proof.1).Outcome) × Transcript) := X.front cs proof >>= fun q => (X.key proof.1 proof.2.1).ended cs q.1 q.2
theorem split : X.batch cs proof = X.ended cs proof >>= fun x => pure x.1 := by simp only [batch, ended, Key.split, bind_assoc]
end KL.Paths.Sealing

namespace Statements.HolographicProtocol
open FlashProve KL.Paths Proofs.Compiler
open FlashProve.Compiler (finished)
local notation "srcCheck" => FlashProve.Compiler.Check.at
variable {W G M α β : Type} {P : HolographicProtocol} {p : P.BatchLayout} {m : M} (h : Hash)

theorem evaluate_indexer {I} (index : P.index p = some I) : P.indexer.evaluate h p = (I.commit (P.drawString.evaluate h)).evaluate h := by
  simp only [indexer, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, DeterministicAlgorithm.evaluate_mapM,
    List.getD_eq_getElem?_getD, List.getElem?_map, show P.indices[P.indexOf p]? = some I from index, Option.map_some, Option.getD_some]

theorem _root_.Proofs.Compiler.ending_eq (out : α → β) (v : Verifier α) (t : Transcript) (roots : List (ℕ × OracleFormat × Bytes))
    (roots' : List (ℕ × Compiler.TreeShape × Bytes))
    (same : ∀ name, roots'.lookup name = (roots.lookup name).map fun x => (x.1.toShape, x.2)) (file) :
    Compiler.Reading.at h (KL.ByName.ending (v.toRounds out) t.toSrc roots') file =
      (Reading.at h (v.run t roots) file).bind fun r => some ((out r.1.1, r.1.2.toSrc), r.2) := by
  induction v generalizing t roots roots' file with
  | accept => rfl
  | reject => rfl
  | message n next ih =>
    at_simp [Verifier.toRounds, Verifier.run, KL.ByName.ending]
    exact congrArg _ (funext fun r => ih _ ⟨_, _⟩ _ _ same _)
  | oracle name format next ih =>
    at_simp [Verifier.toRounds, Verifier.run, KL.ByName.ending, absorb_eq]
    refine congrArg _ (funext fun r => ih _ _ _ (fun n => ?_) _)
    simp only [List.lookup_cons]; cases n == name; exacts [same n, rfl]
  | toss work count next ih =>
    have ih := fun c t file => ih c t _ _ same file
    by_cases c : work = 0
    · at_simp [Verifier.toRounds, Verifier.run, if_pos c, KL.ByName.ending, absorb_eq, flush_eq, coins_eq, state_eq, ih]
    · at_simp [Verifier.toRounds, Verifier.run, if_neg c, KL.ByName.ending, absorb_eq, flush_eq, coins_eq, state_eq, ih]
      rfl
  | query name places next ih =>
    have ih := fun c t file => ih c t _ _ same file
    simp only [Verifier.toRounds, Verifier.run, KL.ByName.ending, List.mapM_cons, List.mapM_nil, same name]
    obtain _ | ⟨format, root⟩ := roots.lookup name
    · at_simp [Option.map_none]
    · at_simp [Option.map_some, opening_same _ _ _ _, Bool.false_eq_true, if_false, flush_eq, List.headD_cons, ih]

theorem _root_.Statements.PublicIndex.check_iff {I : PublicIndex} {string key} : Check.at h (I.check string key) = some () ↔
    (I.identifier key.commitment).evaluate h = key.identifier ∧ (I.point key.root).evaluate h = key.sample.take 32 ∧
      I.IsAnswer string (key.sample.take 32) (key.sample.drop 32) := by
  simp only [PublicIndex.check, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, Option.ite_none_right_eq_some, and_true]

theorem _root_.Statements.PublicIndex.lengths {I : PublicIndex} {string key} (yes : Check.at h (I.check string key) = some ()) :
    key.identifier.length = 32 ∧ (key.sample.take 32).length = 32 := by
  obtain ⟨a, b, -⟩ := (PublicIndex.check_iff h).1 yes
  rw [← a, ← b]
  simp only [PublicIndex.identifier, PublicIndex.point, DeterministicAlgorithm.evaluate_bind, hash_length, and_self]

/-- What a sealing says of batches. -/
structure Batches {randomString model guard link link' batch} (X : Sealing (Src.modes (W := W) (G := G) (Mode := M × KL.Tag) randomString model guard link link' batch))
    (out : ∀ tag, Bool → P.BatchResult → (batch (m, tag)).Outcome) (I : PublicIndex) : Prop where
  index : P.index p = some I
  string : randomString = P.randomString
  online : ∀ tag, P.held.BatchMatches (p, tag) (batch (m, tag)) (out tag)
  key : ∀ tag sealed, let K := X.key (m, tag) sealed; K.name = indexOracle ∧ K.shape = I.format.toShape ∧ K.root = sealed.take 32
  rounds : ∀ tag sealed, tag.1.drop 32 = (sealed.drop 32).take 32 → ∀ string options data data', (X.key (m, tag) sealed).rounds string options data data' =
      (P.onlineBatch p (Iop.isSecond options) string data.1 data'.1 (sealed.drop 32)).toRounds (out tag (Iop.isSecond options))
  take : ∀ h tag sealed, srcCheck h (X.take (m, tag) sealed) = some () ↔
      Check.at h (I.check (P.drawString.evaluate h) (.of (tag, sealed))) = some () ∧ (IndexKey.of (tag, sealed)).tag = tag

namespace Batches
variable {randomString model guard link link' batch} {X : Sealing (Src.modes (W := W) (G := G) (Mode := M × KL.Tag) randomString model guard link link' batch)} {out I}
  (k : Batches (P := P) (p := p) (m := m) X out I)
include k

theorem take_eq (key : IndexKey) : srcCheck h (X.take (m, key.tag) key.srcSeal) = Check.at h (I.check (P.drawString.evaluate h) key) := by
  refine Option.ext fun ⟨⟩ => (k.take ..).trans ?_
  by_cases l : key.identifier.length = 32
  · have e : IndexKey.of (key.tag, key.srcSeal) = key := by
      obtain ⟨a, b⟩ := key
      simp only [IndexKey.of, IndexKey.srcSeal, if_pos l, IndexKey.tag, IndexKey.mk.injEq, and_true]
      exact take_tag l _
    rw [e]; exact and_iff_left rfl
  · refine iff_of_false (fun y => ?_) fun y => l (PublicIndex.lengths h y).1
    simpa [IndexKey.of, IndexKey.srcSeal, l] using (PublicIndex.lengths h y.1).2

/-- Behind the checks of the keys. -/
theorem behind {key : IndexKey} (yes : Check.at h (I.check (P.drawString.evaluate h) key) = some ()) (files : ProofStrings) {K K'}
    (w : P.weights.Keyed false model link files.weights.key K) (s : P.safeguard.Keyed true guard link' files.safeguard.key K') (cs) :
    let M := Src.modes randomString model guard link link' batch
    ((srcCheck h (resolve (M.at (m, key.tag)) (M.linked (m, key.tag)).links (K, K') cs files.src.1 files.src.2)).bind fun q => srcCheck h ((X.key (m, key.tag) key.commitment).ended cs q.1 q.2)) =
      ((Check.at h (filesAt P.weights false (P.drawString.evaluate h) cs.1 files.weights)).bind fun a =>
        (Check.at h (filesAt P.safeguard true (P.drawString.evaluate h) cs.2 files.safeguard)).bind fun b =>
          Check.at h (P.checkBatchString p key (P.drawString.evaluate h) a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 files.batch)).map fun r => ((r.1, out key.tag r.2.1 r.2.2.1), r.2.2.2.toSrc) := by
  obtain ⟨index, rfl, b, tree, rounds, -⟩ := k
  replace b := b key.tag
  obtain ⟨l, l'⟩ := PublicIndex.lengths h yes
  have tag := IndexKey.tag_val l l'
  obtain ⟨a, c, d⟩ := tree key.tag key.commitment
  replace rounds := rounds key.tag key.commitment (by rw [tag, List.drop_left' l])
  have described : P.held.batchHeader (p, key.tag) {} = P.batchHeader p key := by simp [batchHeader, tag]
  intro M
  rw [Option.map_eq_bind]
  at_simp [M, Key.ended, KL.ByName.endedWith, resolve, HolographicProtocol.checkBatchString, ← P.drawString_eq h, ProofStrings.src]
  erw [interleave, filesAt_eq w _ _ _ rfl, filesAt_eq s _ _ _ rfl]
  at_simp [linkOf, keyed_free w, b.configuration, b.label, rounds, chain_eq, finished_bind, List.append_nil, described, a, c, d, index]
  refine Option.bind_congr fun x _ => Option.bind_congr fun y _ => Option.bind_congr fun options _ => Option.bind_congr fun root _ =>
    Option.bind_congr fun free _ => ?_
  rw [ending_eq h _ _ _ ([(1, P.weights.copy, x.2.1), (8, P.safeguard.copy, y.2.1)] ++ [(indexOracle, I.format, key.root)]), Option.bind_assoc]
  · exact Option.bind_congr fun ⟨_, rest⟩ _ => by cases rest <;> rfl
  · intro name
    simp only [cond, List.cons_append, List.nil_append, List.lookup_cons]
    cases name == 1 <;> cases name == 8 <;> cases name == indexOracle <;> rfl

theorem readers (tag) : let M := Src.modes randomString model guard link link' batch
    (∀ root second outcome x y file, srcCheck h (asClient (M.at (m, tag)) false x y file (root, out tag second outcome)) =
      Check.at h (P.checkSlotString p root second outcome x y file)) ∧
    ∀ root second outcome evidence (all : Bool), Check.at h (P.checkOpenings p root second outcome evidence all) =
      srcCheck h (bif all then asBitsRead (M.at (m, tag)) evidence (root, out tag second outcome) else
        _root_.guard (evidence.length ≤ (M.at (m, tag)).slots) >>= fun _ => evidence.mapM ((M.at (m, tag)).slotRead (root, out tag second outcome))) := by
  have b := k.online tag
  refine ⟨fun root second outcome x y file => client_part b .., fun root second outcome evidence all => ?_⟩
  cases all
  · obtain ⟨f, a, c⟩ := slot_part (h := h) b root second outcome
    refine (c ..).trans ?_
    simp only [cond_false]
    rw [Compiler.Check.at_bind, Compiler.Check.at_guard, ite_bind, Compiler.Check.at_mapM, ← funext a]
    by_cases few : evidence.length ≤ (batch (m, tag)).slots
    · simp only [few, decide_true, if_true, Option.bind_fun_some]; rfl
    · simp [few]
  · exact (bitsRead_part b ..).symm
end Batches

/-- The page's check of a batch, with the checks of the keys in front. -/
theorem checkBatch_split {I} (index : P.index p = some I) (key cs files) : Check.at h (P.checkBatch p key cs files) =
    (Check.at h (I.check (P.drawString.evaluate h) key)).bind fun _ => (Check.at h (P.weights.checkKey files.weights.key)).bind fun _ =>
      (Check.at h (P.safeguard.checkKey files.safeguard.key)).bind fun _ =>
      (Check.at h (filesAt P.weights false (P.drawString.evaluate h) cs.1 files.weights)).bind fun a =>
        (Check.at h (filesAt P.safeguard true (P.drawString.evaluate h) cs.2 files.safeguard)).bind fun b =>
          Check.at h (P.checkBatchString p key (P.drawString.evaluate h) a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 files.batch) := by
  simp only [HolographicProtocol.checkBatch, Check.at_bind, Check.at_liftM, Option.bind_some, index, Option.elim_some, checkFiles_split, Option.bind_assoc]
  refine Option.bind_congr fun _ _ => Option.bind_congr fun _ _ => ?_
  cases Check.at h (P.safeguard.checkKey files.safeguard.key) <;> simp

namespace Seals
variable {modes : Compiler.Modes (M × KL.Tag) W G ℕ} {X : Sealing modes} (k : P.Seals p m modes X)
include k

theorem held (tag) : P.held.Matches (p, tag) (modes.linked (m, tag)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, s, a, b, c, d, e, -⟩ := k
  exact ⟨_, _, _, _, _, _, _, rfl, s, a, b, c, d, e tag⟩

theorem take_eq (key : IndexKey) : srcCheck h (X.take (m, key.tag) key.srcSeal) =
    Check.at h ((P.index p).elim (pure ()) (·.check (P.drawString.evaluate h) key)) := by
  obtain ⟨_, _, _, _, _, _, _, out, I, index, a, -, -, -, -, b, c, d, e⟩ := k
  rw [index]; exact Batches.take_eq h (out := out) ⟨index, a, b, c, d, e⟩ key

/-- The parts of the checks. -/
theorem parts (key : IndexKey) : ∃ out : Bool → P.BatchResult → (modes.at (m, key.tag)).Outcome,
    (∀ cs (files : ProofStrings), files.Bare → srcCheck h (X.ended cs (key.proof m files)) =
      (Check.at h (P.checkBatch p key cs files)).map fun r => ((r.1, out r.2.1 r.2.2.1), r.2.2.2.toSrc)) ∧
    (∀ root second outcome x y file, srcCheck h (asClient (modes.at (m, key.tag)) false x y file (root, out second outcome)) =
      Check.at h (P.checkSlotString p root second outcome x y file)) ∧
    ∀ root second outcome evidence (all : Bool), Check.at h (P.checkOpenings p root second outcome evidence all) =
      srcCheck h (bif all then asBitsRead (modes.at (m, key.tag)) evidence (root, out second outcome) else
        guard (evidence.length ≤ (modes.at (m, key.tag)).slots) >>= fun _ => evidence.mapM ((modes.at (m, key.tag)).slotRead (root, out second outcome))) := by
  obtain ⟨_, _, _, _, _, batch, X, out, I, index, a, w, wl, s, sl, b, c, d, e⟩ := k
  have B : Batches X out I := ⟨index, a, b, c, d, e⟩
  refine ⟨out key.tag, fun cs files bare => ?_, B.readers h key.tag⟩
  rw [checkBatch_split h index, checkKey_plain w, checkKey_plain s, if_pos bare.1, if_pos bare.2, Sealing.ended, Sealing.front]
  simp only [Compiler.Check.at_bind, Option.bind_some, Option.bind_assoc]
  rw [Option.map_bind]
  refine (congrArg (Option.bind · _) (B.take_eq h key)).trans (Option.bind_congr fun _ yes => ?_)
  have sealed : key.srcSeal = key.commitment := if_pos (PublicIndex.lengths h yes).1
  have := B.behind h yes files (K := none) (K' := none) ⟨w, wl, bare.1⟩ ⟨s, sl, bare.2⟩ cs
  simp only [IndexKey.proof, sealed]; exact this

theorem ended_eq (key : IndexKey) (cs) (files : ProofStrings) (bare : files.Bare) {γ : Type} (f : Compiler.Transcript → Option γ) :
    ((srcCheck h (X.ended cs (key.proof m files))).bind fun r => f r.2) =
      (Check.at h (P.checkBatch p key cs files)).bind fun t => f t.2.2.2.toSrc := by
  obtain ⟨_, e, -⟩ := k.parts h key
  rw [e _ _ bare]; exact Option.bind_map ..

theorem check_eq (C x y key) (files : ProofStrings) (bare : files.Bare) : (P.check C x y (p, key, files)).evaluate h =
    (srcCheck h (X.check false C x y (IndexKey.proof key m files))).isSome := by
  obtain ⟨_, e, client, -⟩ := k.parts h key
  refine (DeterministicAlgorithm.evaluate_bind h _ _).trans (congrArg Option.isSome (?_ : Check.at h _ = _))
  rw [Sealing.check, Sealing.split, Check.at_bind, Compiler.Check.at_bind, Compiler.Check.at_bind]
  erw [e _ _ bare, Option.bind_map, Option.bind_assoc]
  exact Option.bind_congr fun _ _ => (client ..).symm

/-- The right side is the body of the implementation's keyedVerify. -/
theorem verify_eq (C x y key) (files : ProofStrings) (bare : files.Bare) : (P.verify C x y (p, key, files)).evaluate h =
    (VerifiableInference.DeterministicOracleAlgorithm.underRule Compiler.endRule do
      pure (← (X.check false C x y (IndexKey.proof key m files)).run).isSome).evaluate h := by
  rw [HolographicProtocol.verify, evaluate_workRuled, k.check_eq _ _ _ _ _ _ bare, Src.evaluate_endRuled, Src.evaluate_bind]; rfl

theorem bitCheckTest_iff (C : Commitment × Commitment) (x y key) (files : ProofStrings) (bare : files.Bare) :
    (((X.bitCheck false).underRule Compiler.endRule).check C x y (IndexKey.proof key m files)).evaluate h = true ↔
      (P.verify C.1 x y (p, key, files)).evaluate h = true ∧ files.safeguardCommitment = C.2 := by
  rw [HolographicProtocol.verify, evaluate_workRuled, k.check_eq _ _ _ _ _ _ bare]
  exact (Eq.congr_left ((Src.evaluate_endRuled ..).trans (Src.evaluate_bind ..))).trans decide_eq_true_iff

/-- The client's file plays no part. -/
theorem evidence_eq (C key) (files : ProofStrings) (bare : files.Bare) (evidence) (client : Bytes) : (P.readOpenings C (p, key, files) evidence).evaluate h = fun slot =>
    (srcCheck (ruledHash h) (X.read C (IndexKey.proof key m { files with slotString := client }) evidence)).bind (·.lookup slot) := by
  obtain ⟨_, e, -, bitCheck⟩ := k.parts (ruledHash h) key
  simp only [HolographicProtocol.readOpenings, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  refine funext fun slot => congrArg (Option.bind · _) (?_ : Check.at _ _ = _)
  rw [Sealing.read, Sealing.split, Check.at_bind, Compiler.Check.at_bind, Compiler.Check.at_bind, e _ { files with slotString := client } bare]
  erw [Option.bind_map, Option.bind_assoc]
  exact Option.bind_congr fun _ _ => bitCheck _ _ _ _ true

theorem bitCheckRead_eq (C key) (files : ProofStrings) (bare : files.Bare) (evidence) (client : Bytes) :
    (((X.bitCheck false).underRule Compiler.endRule).read C (IndexKey.proof key m { files with slotString := client }) evidence).evaluate h =
      fun slot => ((P.readOpenings C (p, key, files) evidence).evaluate h slot).map (m, ·) := by
  rw [k.evidence_eq h C key files bare evidence client]
  exact (Src.evaluate_endRuled ..).trans (Src.evaluate_bind ..)

end Seals
end Statements.HolographicProtocol
