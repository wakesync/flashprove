-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopOnceServes.lean: the compiler keeps completeness and hiding where the one-time proofs have an index too. After KL/IopIndexedServes, whose limits hold. -/
import KL.IopOnceCompiled
import KL.IopIndexedComplete
import KL.PathsOuterRecast
import KL.Sealed
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open scoped ENNReal Classical
namespace OnceIndex
variable {N A : Type} [DecidableEq N] (J : OnceIndex N) (s : Iop.Scheme N A) (B : Iop.SchemeLayout N) (D : Layout)
/-- Bounds on trees and hashes: the index's, the word's and the keyed proof's. -/
structure Counts (keyed : ℕ) : Prop where
  index : Small 35 (J.size.tree D.rule) ∧ J.size.symbols ≤ 2 ^ 35 ∧ D.rule.2 = false
  word : B.publicFiles = [] ∧ Small 35 (s.dress B).salted.anchor.2
  parts : ∀ second i c, ((B.proof false second).tree i).1 = .parts c → c ≤ 8
  keyed : ∀ tag answers string second point answer, Spends (J.keyed tag answers string second point answer) keyed
variable {J s B D}
theorem Counts.make {k} (counts : J.Counts s B D k) : Few (J.make D) (41 * 2 ^ 35 + 4) Any := by
  obtain ⟨small, le, twos⟩ := counts.index
  refine Counted.step (a := J.size.symbols * 41) (build_few small twos _) (fun _ _ => ?_) (by omega)
  refine Counted.step (a := 2) (P := Any) (Counted.step (few_chain ..) (fun _ _ => few_cell _ _) (by omega)) (fun _ _ => Counted.step (a := 2) (P := Any) (Counted.step (few_hash _) (fun _ _ => few_hash _) (by omega)) (fun _ _ => done trivial) ?_) ?_ <;> omega
theorem Counts.paste {k} (counts : J.Counts s B D k) (ne : B.sealName ≠ J.name) (plain : ∀ second k, (B.proof false second).marked k = false) (t z c f w r) :
    Few (m := DeterministicOracleAlgorithm) ((J.key s B D t).paste (s.dress B).salted z c f w r) (k + 100) Any := by
  let part := (s.dress B).salted; have free : part.publicFiles = [] := counts.word.1; have a := counts.word.2
  have b : Small 35 part.sealShape := ⟨by simp [Committed.sealShape], nofun⟩
  refine few_le (m := DeterministicOracleAlgorithm) (Paths.Once.paste_few (n := 53) (m := 47 + k) ?_ fun o u roots small => ?_) (by omega)
  · iterate 4 refine Counted.step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
    refine Counted.step (a := 1) (P := Any) (liftR (by simp only [Committed.commitment, Committed.fileHashes, show (s.dress B).publicFiles = [] from free, List.mapM_nil, pure_bind]; exact few_digest _)) (fun _ _ => Counted.step (guardR _) (fun _ _ => Counted.step (liftR (few_files _ (by rw [show _ = _ from free]; decide))) (fun _ _ => Counted.step (a := 48) (P := Any) ?_ (fun _ _ =>
      Counted.step (liftR (few_chain ..)) (fun _ _ => done (List.forall_mem_cons.2 ⟨a, List.forall_mem_singleton.2 b⟩)) (by omega)) (by omega)) (by omega)) (Nat.zero_le _)) (by omega)
    refine Counted.step (a := 0) (P := Any) (fun _ => done trivial) (fun _ _ => Counted.step (few_opening b _ _) (fun _ _ => Counted.step (a := 2) (P := Any) (liftR (Counted.step (few_chain ..) (fun _ _ => few_cell _ _) (by omega))) (fun _ _ =>
      Counted.step (guardR _) (fun _ _ => Counted.step (a := 0) (P := Any) (fun _ => done trivial) (fun _ _ => done trivial) (Nat.zero_le _)) (Nat.zero_le _)) (by decide)) (by decide)) (Nat.zero_le _)
  · show Few (recode J.name _ (ite _ _ _) u roots) _ _
    split; swap; · exact failR
    unfold Iop.Scheme.rounds recode; rw [if_neg fun e => ne (List.singleton_inj.1 e)]
    refine Counted.step (few_spent (n := 46) (mono (few_mapM (c := 46) fun name _ => ?_) (fun _ _ => trivial) le_rfl)) (fun _ _ => Counted.step (liftR (few_flush u)) (fun _ _ => Counted.step (a := k) (P := Any) ?_ (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)
    · split; swap; · exact failR
      rename_i shape root known
      obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 known
      exact few_opening (small (name, shape, root) (by simp)) _ _
    · exact (counts.keyed ..).pasting (plain _) (counts.parts _) small
end OnceIndex
namespace IndexedIop
variable {Mode W G V R : Type} {U : ServiceTypes}
/-- The direct family's service hides on one copy behind a first step, from hiding of the oracle proof. -/
theorem Layout.hidden_ofIop {X : IndexedIop Mode W G V} {L : X.Layout} {proof : U.Package → ProofFiles} {Z : Type} {Tape : Mode × Tag → Type} {provers : Iop.Honest (T := L.kinds U proof) (X.direct.at (T := L.kinds U proof)) Z Tape R} {draws : provers.Draws} {trees leaves sizes} {bounds : HidingBounds} {leak}
    {a : Mode × Tag → List ClientRequest → Prop} : let layouts := L.toFamilyLayout.at (T := L.kinds U proof) X.direct; let laid := provers.laidOut layouts draws trees leaves
    ∀ hides : provers.Hides leak a bounds.opens bounds.serves bounds.spare bounds.abort, (hides.abort = fun _ => bounds.abort) → provers.LeavesUnguessable layouts a bounds.guess → provers.Apart layouts →
    (provers.dress layouts draws).Small a sizes → (provers.dress layouts draws).Within trees leaves → ∀ x, provers.Valid x → ∀ more t q n,
      Sealed.FromTables more (laid.simulator ·) (laid.service x) (leak x) ⟨a, t, q, n⟩ (hidingError bounds sizes ((L.modes U proof).at provers.first).model.copies t (q + more)) := by
  intro layouts laid hides even unguessable apart small within x valid more t q n
  obtain ⟨⟨k, e⟩, form⟩ := Iop.Proof.laidOutHidesAndForm hides unguessable apart small within
  exact Sealed.core (honest := laid) (limits := ⟨a, t, q, n⟩) (x := x) k (e.trans even) form rfl valid more
namespace Onces
section
variable {X : IndexedIop Mode W G V} (O : X.Onces) (L : X.Layout) (D : OnceLayout Mode) (proof : U.Package → ProofFiles)
def Counts (keyed : ℕ) : Prop := (∀ J ∈ O false, J.Counts X.model L.model (D.side false) keyed) ∧ ∀ J ∈ O true, J.Counts X.safeguard L.safeguard (D.side true) keyed
/-- This oracle proof, so laid out, compiles to the verifier that holds the one-time words at the tags of these indexes. -/
def HeldBy (U : ServiceTypes) (proof : U.Package → ProofFiles) (made : Bool → Paths.Indexed Tag) {X' : IndexedIop Mode W G V} (L' : X'.Layout) : Prop := let Y := O.outer L D U proof
  (⟨_, L'.sealing U proof⟩ : Σ modes : Modes (Mode × Tag) W G V, Sealing modes) = ⟨_, Y.inner.held (Y.direct made)⟩
variable {O L D proof}
/-- **Indexers and pasting ask few hashes.** -/
theorem asks {keyed} (plain : O.Plain L D) (counts : O.Counts L D keyed) : let Y := O.outer L D U proof
    Few Y.make (2 ^ 42) Any ∧ ∀ made cs files, Few (Y.paste made cs files) (L.randomString.length + 2 * (keyed + 100)) Any := by
  intro Y
  have k g : Few (O.makeAt D g) (41 * 2 ^ 35 + 4) Any := by
    unfold makeAt; cases e : O g; · exact done trivial
    cases g; exacts [(counts.1 _ e).make, (counts.2 _ e).make]
  refine ⟨Counted.step (k false) (fun _ _ => Counted.step (k true) (fun _ _ => done trivial) (by omega)) (by omega), fun made cs files => ?_⟩
  refine Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => Counted.step (a := keyed + 100) (P := Any) ?_ (fun _ _ => Counted.step (a := keyed + 100) (P := Any) ?_ (fun _ _ => done trivial) ?_) ?_) ?_
  · simp only [Y, outer, keysAt]; cases e : O false; exacts [done trivial, (counts.1 _ e).paste (plain.1 _ e).1.1 (plain.1 _ e).2.1 ..]
  · simp only [Y, outer, keysAt]; cases e : O true; exacts [done trivial, (counts.2 _ e).paste (plain.2 _ e).1.1 (plain.2 _ e).2.1 ..]
  all_goals rw [show (L.modes U proof).randomString = L.randomString from rfl]; omega
end
section
variable {T : ServiceTypes} {Q : Type} {Tape : T.Mode → Type} {X : IndexedIop Mode T.Weights G V} {O : X.Onces} {L : X.Layout} {D : OnceLayout Mode} {proof : U.Package → ProofFiles} {X' : (Bool → Paths.Indexed Tag) → IndexedIop Mode T.Weights G V} {L' : ∀ made, (X' made).Layout}
  {N : (Bool → Paths.Indexed Tag) → Indexing Mode Tag} {protocol : (Bool → Paths.Indexed Tag) → T.Mode → Protocol T.Weights G V} {named : T.Mode ≃ Mode × Tag} {x : Q} {right' : T.Mode → List Token → List Token → V → Prop} {relation : Mode → List Token → List Token → Prop} {right : Mode → List Token → List Token → V → Prop} {slots : Mode → ℕ} {a : Mode → List ClientRequest → Prop} {a' : T.Mode → List ClientRequest → Prop} {t q n : ℕ} {Good : Hash → Prop}
  {Opens : Hash → Commitment → Commitment → Prop} (inlines : O.Inlines) (plain : O.Plain L D) (held : ∀ made, O.HeldBy L D U proof made (L' made)) (direct : ∀ made, (X' made).Inlines ∧ (L' made).OneIndex ∧ (L' made).Plain ∧ (L' made).Makes (N made))
  (keeps : ∀ m tag l, a m l → a' (named.symm (m, tag)) l)
include inlines plain held direct
theorem Proof.both : let Y := O.outer L D U proof; (∀ made h mode, ((L' made).sealing U proof).Honest h ((N made).at ((N made).run.evaluate h) mode) mode) ∧
    ∀ h, ∀ made ∈ (Y.make.asExperimentStep.run h).support, Y.Bridges ((L' made).sealing U proof) (Y.stamp made) h := by
  intro Y
  refine ⟨fun made h mode => let ⟨i, o, p, k⟩ := direct made; let ⟨_, e, k⟩ := k h mode; k ▸ Layout.honest i o p h e, fun h made u => ?_⟩
  obtain rfl : made = _ := (PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ u)
  exact (congrArg (fun Z : Σ modes : Modes (Mode × Tag) T.Weights G V, Sealing modes => Y.Bridges Z.2 (Y.stamp (Y.make.evaluate h)) h) (held _)).mpr (Outer.bridges (honest U proof inlines plain h))
include keeps in
/-- **4.** If at all one-time indexes the service of the family that holds their words serves all in every run, so does the service that first makes these indexes, seals all and adds the openings: with links, and on one copy. -/
theorem completeness : let Y := O.outer L D U proof; let S made := (L' made).sealing U proof
    (∀ (honest : ∀ made, Compiler.Honest (protocol made) Q Tape ℕ) (later : ∀ made, LinkStrategies (protocol made) Q Tape) s budget, (∀ made m, (⟨protocol made m, (later made).links m⟩ : LinkedProtocol _ _ _) = ((L' made).modes U proof).linked (named m)) →
      (∀ made m, (honest made).relation x m = relation (named m).1 ∧ right' m = right (named m).1 ∧ (protocol made m).slots = slots (named m).1) →
      (∀ made, HoldsInEveryRun (s made) (Limits.withLinks ⟨a', t, q, n⟩) fun h u => (Good h → ServesLinked (honest made) (later made) x right' h budget (Opens h) u) ∧ Keyed.Lies u) →
      HoldsInEveryRun ((Service.after Y.make.asExperimentStep s).recast (Sealing.behindLinked named ℕ S N Y.stamp fun _ => id)) (Limits.withLinks ⟨a, t, q, n⟩) fun h v => Good h → Y.Serves relation right slots h budget (Opens h) v) ∧
    ∀ (honest : ∀ made, Compiler.Honest (protocol made) Q Tape R) (later : ∀ made, LinkStrategies (protocol made) Q Tape) (s : _ → Service (proofsOnly T.Mode (List ProofFiles) R)), (∀ made m, (⟨protocol made m, (later made).links m⟩ : LinkedProtocol _ _ _) = ((L' made).modes U proof).linked (named m)) →
      (∀ made m, (honest made).relation x m = relation (named m).1 ∧ right' m = right (named m).1 ∧ (protocol made m).slots = slots (named m).1) →
      (∀ made, HoldsInEveryRun (s made) ⟨a', t, q, n⟩ fun h u => Good h → ∃ first ∈ u.published.head?, Opens h u.commitment first.safeguardCommitment ∧ ∀ i y, u.batches[i]? = some y →
        OnFiles u.published y.2.1.1 ∧ ∃ bitCheck, KL.Passes (honest made) (later made) x right' h u.commitment first y bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck) →
      HoldsInEveryRun ((Service.after Y.make.asExperimentStep s).recast (Sealing.behind named R S N Y.stamp fun _ => id)) ⟨a, t, q, n⟩ fun h v => Good h → Y.ServesAlone relation right slots h (Opens h) v := by
  intro Y S
  obtain ⟨good, bridge⟩ := Proof.both inlines plain held direct
  refine ⟨fun honest later s budget same words k run h v seen g => ?_, fun honest later s same words k run h v seen g => ?_⟩
  · obtain ⟨_, -, w, y, rfl⟩ := Outer.holdsLinked (Y := fun _ => Y) (Opens := fun _ => Opens) (kept := fun _ => id) same words good bridge keeps k run h v seen g; exact y
  · obtain ⟨_, -, w, y, rfl⟩ := Outer.holdsAlone (Y := fun _ => Y) (Opens := fun _ => Opens) (kept := fun _ => id) same words good bridge keeps k run h v seen g; exact y
end
/-- **5.** If at all one-time indexes that service hides, from the table of the indexers' answers on, so does this one, where the leak doesn't read the tag. The hashes of indexers and pasting count as the adversary's. -/
theorem zeroKnowledge {X : IndexedIop Mode W G V} {O : X.Onces} {L : X.Layout} {D : OnceLayout Mode} {proof : U.Package → ProofFiles} {X' : (Bool → Paths.Indexed Tag) → IndexedIop Mode W G V} {L' : ∀ made, (X' made).Layout} {N : (Bool → Paths.Indexed Tag) → Indexing Mode Tag}
    {M A B : Type} {named : M ≃ Mode × Tag} {keyed once links online start long : ℕ} (plain : O.Plain L D) (counts : O.Counts L D keyed) (direct : ∀ made, (L' made).Plain ∧ (L' made).Counts U proof once links online ∧ (L' made).randomString.length ≤ long ∧ FewAlg (N made).run start Any)
    {a : Mode → List ClientRequest → Prop} {a' t q n ε} {leak : VerifiableInference.Batch M → PMF (A × B)} {told} (keeps : ∀ m tag l, a m l → a' (named.symm (m, tag)) l) (blind : ∀ m tag l, leak ⟨named.symm (m, tag), l⟩ = told ⟨m, l⟩) :
    let Y := O.outer L D U proof; let S made := (L' made).sealing U proof; let more := q + t * (long + 4 + links + once + online) + (start + (L.randomString.length + 2 * (keyed + 100))); let first := Y.make.asExperimentStep
    (∀ s sim, (∀ made, Sealed.FromTables (2 ^ 42) (sim made) (s made) (leakWithLinks leak) (Limits.withLinks ⟨a', t, more, n⟩) ε) → let adds := Sealing.behindLinked named R S N Y.stamp fun _ => id
      ZeroKnowledgeBy (adds.simulator (ServiceSimulator.after first sim)) ((Service.after first s).recast adds) (leakWithLinks told) (Limits.withLinks ⟨a, t, q, n⟩) ε) ∧
    ∀ s sim, (∀ made, Sealed.FromTables (2 ^ 42) (sim made) (s made) leak ⟨a', t, more, n⟩ ε) → let adds := Sealing.behind named R S N Y.stamp fun _ => id
      ZeroKnowledgeBy (adds.simulator (ServiceSimulator.after first sim)) ((Service.after first s).recast adds) told ⟨a, t, q, n⟩ ε := by
  intro Y S more first
  have k := asks (U := U) (proof := proof) plain counts
  have few made := Sealing.stamped_asks (z := Y.stamp made) (Sealing.asks (X := S made) (N := N made) (named := named) (R := R) (direct made).2.2.2.queryBound fun _ _ _ _ _ => FewAlg.queryBound
    (few_le (m := DeterministicOracleAlgorithm) ((Layout.asks (direct made).1 (direct made).2.1).2 ..) (show _ ≤ long + 4 + links + once + online by have := (direct made).2.2.1; omega))) fun _ _ => FewAlg.queryBound (k.2 ..)
  exact ⟨fun _ _ zk => Outer.hidesLinked few keeps blind (Sealed.hides (FewAlg.queryBound k.1) zk), fun _ _ zk => Outer.hidesAlone few keeps blind (Sealed.hides (FewAlg.queryBound k.1) zk)⟩
end Onces
end IndexedIop
end KL
