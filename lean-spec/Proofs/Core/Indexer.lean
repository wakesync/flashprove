-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Extract
import Proofs.Core.Unfolded

open scoped Proofs.Conditions

/-! The indexer asks little that could be a step of a transcript, and its keys pass. -/

noncomputable section
open scoped Classical
set_option maxRecDepth 20000
namespace Proofs.Core
open Statements Proofs.Iop Proofs.Steps Proofs.Picked FlashProve KL.Credit
open KL.Picked (Asks Quiet)
open HashCore.Game (use)

def indexers (P : HolographicProtocol) {β} (g : (P.BatchLayout → CommittedIndex) → CommittedIndex → CommittedIndex → β) : DeterministicAlgorithm β :=
  P.indexer >>= fun made => P.weights.indexer >>= fun first => P.safeguard.indexer >>= fun second => pure (g made first second)

structure Calm (P : HolographicProtocol) : Prop where
  quiet : ∀ {β} (g : _ → _ → _ → β), (indexers P g).underOverride workFallback = indexers P g ∧ Quiet (indexers P g).toSrc 68 (2 ^ 54)
  takes : ∀ h p, P.Takes h p (P.indexer.evaluate h p).key (P.weights.indexer.evaluate h).key (P.safeguard.indexer.evaluate h).key
  commits : ∀ h, Check.at h (P.weights.checkKey (P.weights.indexer.evaluate h).key) = some () ∧ Check.at h (P.safeguard.checkKey (P.safeguard.indexer.evaluate h).key) = some ()

theorem plain_index {S : KL.Guarded HashCore.F128.p128} (F : S.Formed) (frame mode) : Only (use · ≠ 44) (S.indexer frame mode) Compiler.Any := by
  have even (s : List ℕ → ZMod HashCore.F128.p128) i : (KL.column S.indexSizes.2.2 s i).length % 2 = 0 := (congrArg (· % 2) (KL.column_length F.positive.2.2.2 ..)).trans (by omega)
  have k {α} {x : VerifiableInference.DeterministicOracleAlgorithm α} {Q} (a : Only Only.Hushed x Q) : Only (use · ≠ 44) x Compiler.Any := a.mono (fun _ => And.right) fun _ _ => trivial
  exact (k (Only.strung _)).seq fun _ _ => (k (Only.tree (even _))).seq fun _ _ => (Only.sampled ..).seq fun _ _ => (k (Only.named ..)).seq fun _ _ => trivial

theorem Chosen.calm {files V} (c : Chosen files V) (y : DomainSeparators) : Calm (V.iopWith y) := by
  let P := V.iopWith y
  let x := c.picked y 0
  let S := x.files.kernel
  have formed : S.FormedOnce := formed_in x (V.formedOnce 0).2.1
  have k := sides_in V 0 x rfl
  have w : _ = P.weights := reformed_encoding (V.parameters 0).weights y.label y.proofLabel (y.commitIndexLabels.map (·.1))
  have s : _ = P.safeguard := reformed_encoding (V.parameters 0).safeguard y.label' y.proofLabel' (y.commitIndexLabels.map (·.2))
  have commits h : Check.at h (P.weights.checkKey (P.weights.indexer.evaluate h).key) = some () ∧ Check.at h (P.safeguard.checkKey (P.safeguard.indexer.evaluate h).key) = some () :=
    ⟨w ▸ (k.1.stamped formed ⟨rfl, rfl⟩ h).passes, s ▸ (k.2.stamped formed ⟨rfl, rfl⟩ h).passes⟩
  refine ⟨fun g => ?_, fun h p => ⟨?_, commits h⟩, commits⟩
  · let first (i : Fin (V.last + 1)) := (KL.Final.Proof.facts (V.rooms.setup i)).2.1.some
    let p i := (V.placeEquiv i).symm (first i)
    let make (i : Fin (V.last + 1)) := (V.rooms.setup i).kernel.indexer (y.indexLabel i.1) (first i)
    have list : P.indices = (List.finRange (V.last + 1)).map fun i : Fin (V.last + 1) => kernelIndex (V.rooms.setup i).kernel (V.placeEquiv i (p i)) (y.indexLabel i) := by
      show V.iop.indices.mapIdx _ = _
      rw [V.indices_eq p]
      refine List.ext_getElem (by simp only [List.length_mapIdx, List.length_map]; rfl) fun i _ _ => ?_
      simp only [List.getElem_mapIdx, List.getElem_map]; erw [List.getElem_finRange]; rfl
    have all : ∃ f : _ → _ → _, (indexers P g).toSrc = (List.finRange (V.last + 1)).mapM make >>= fun r => S.makeOnce x.files.onceFrame >>= fun seals => pure (f r seals) := by
      let own (made : KL.Stamps) (g : Bool) : CommittedIndex := if S.hasIndex g then .of (made g) else {}
      refine ⟨fun r seals => g (fun q => (r.map CommittedIndex.of).getD (P.indexOf q) {}) (own seals false) (own seals true), ?_⟩
      have a : P.weights.indexer.toSrc = _ := w ▸ k.1.indexer_src
      have b : P.safeguard.indexer.toSrc = _ := s ▸ k.2.indexer_src
      have e : (P.indices.mapM fun I => P.drawString >>= I.commit).toSrc = (List.finRange (V.last + 1)).mapM make >>= fun r => pure (r.map CommittedIndex.of) := by
        rw [list, mapM_src, List.mapM_map, ← mapM_map]
        exact congrArg (List.mapM · _) (funext fun i => (V.sameIndexed ⟨i, p i⟩).commit_src (P := P) (V.randomString_shared i).symm (first i))
      simp only [indexers, HolographicProtocol.indexer, DeterministicAlgorithm.toSrc_bind, DeterministicAlgorithm.toSrc_pure, a, b, e, KL.Guarded.makeOnce, bind_assoc, pure_bind]
      rfl
    obtain ⟨f, all⟩ := all
    refine ⟨unruled (Q := fun _ => True) ?_, ?_⟩ <;> rw [all]
    · exact (Only.each fun i _ => plain_index (V.formed i).1 _ _).seq fun _ _ => (KL.Final.Once.Proof.plainOnce formed _).seq fun _ _ => trivial
    · have := V.few
      refine ((Quiet.each (f := make) (fun i => Quiet.index (V.formed i).1 (KL.Final.Proof.checked (V.rooms.setup i).accepted).2.1 _ _) _).bind fun _ => (Quiet.once formed _).map _).mono ?_ ?_ <;>
        erw [List.length_finRange] <;> omega
  · have index : P.index p = _ := (indices_at V p (c.picked y p.1) rfl (D := (y.batchLabel ·.1)) (I := y.indexLabel) rfl).1
    let m := V.placeEquiv p.1 p.2
    have e := ((V.sameIndexed p).indexer_eq (P := P) index (V.randomString_shared p.1).symm h m).1
    have u := KL.Guarded.Formed.honest (V.formed p.1).1 0 (y.indexLabel p.1) (V.rooms.setup p.1).kernel.bareKinds id h m m
    rw [index]; erw [e]
    exact (((V.sameIndexed p).take_iff (P := P) (V.randomString_shared p.1).symm _ _ _).1 u.taken).1

theorem calm (pp : SeparatedParameters flashProveChecker flashProveTranslator) : Calm pp.iop := by
  obtain ⟨V, c, -⟩ := reads pp
  rw [show pp.iop = V.iopWith pp.separators from congrArg (·.iop) (c.interpret pp.separators)]
  exact c.calm _

theorem allM_few {f : ℕ → DeterministicAlgorithm Bool} {n} : ∀ {l : List ℕ}, (∀ i ∈ l, Compiler.FewAlg (f i).toSrc n Compiler.Any) → Compiler.FewAlg (l.allM f).toSrc (l.length * n) Compiler.Any
  | [], _ => trivial
  | i :: l, k => by
    rw [List.allM, DeterministicAlgorithm.toSrc_bind, List.length_cons, Nat.succ_mul]
    refine (k i (.head _)).bind (fun b _ => ?_) le_add_self
    cases b; exacts [trivial, (allM_few fun j m => k j (.tail _ m)).mono (fun _ => id) (by omega)]

theorem allM_true {f : ℕ → DeterministicAlgorithm Bool} {h} : ∀ {l : List ℕ}, (l.allM f).evaluate h = true → ∀ i ∈ l, (f i).evaluate h = true
  | [], _ => nofun
  | i :: l, k => by
    rw [List.allM, DeterministicAlgorithm.evaluate_bind] at k
    cases e : (f i).evaluate h <;> rw [e] at k; · cases k
    exact List.forall_mem_cons.2 ⟨e, allM_true k⟩

theorem labels_pass {pp : SeparatedParameters flashProveChecker flashProveTranslator} {h} (yes : pp.separatorsPass.evaluate h = true) : ∀ i < pp.shapes.variants, (checkSeparators pp.description pp.separators i).evaluate h = true :=
  fun i lt => allM_true yes i (List.mem_range.2 lt)

theorem labelsPass_few (pp : SeparatedParameters flashProveChecker flashProveTranslator) : Compiler.FewAlg pp.separatorsPass.toSrc 4416 Compiler.Any := by
  obtain ⟨V, c, told⟩ := reads pp
  have := V.few
  refine (allM_few (n := 138) fun i m => ?_).mono (fun _ => id) (by rw [List.length_range, told.variants]; omega)
  rw [c.checkLabels_src pp.separators ⟨i, told.variants ▸ List.mem_range.1 m⟩]
  split; exacts [KL.Final.Once.Brought.tie_few _, trivial]

theorem index_eq (pp : SeparatedParameters flashProveChecker flashProveTranslator) : (oldArgument pp).index = pp.separatorsPass >>= fun passed => bif passed then
    (indexers (β := Option (oldArgument pp).Keys) pp.iop fun made first second => some ((first.key, second.key), fun p => ((p, made p), p, (made p).key))).underOverride workFallback else pure none :=
  index_unfolded ..

theorem index_asks (pp : SeparatedParameters flashProveChecker flashProveTranslator) : Asks (oldArgument pp).index.toSrc.asExperimentStep 4484 (2 ^ 55) := by
  have step {α β} (f : α → VerifiableInference.DeterministicOracleAlgorithm β) (a : VerifiableInference.DeterministicOracleAlgorithm α) :
      (a >>= f).asExperimentStep = a.asExperimentStep.bind fun x => (f x).asExperimentStep := by
    induction a with
    | done => rfl
    | query i n ih => exact congrArg (VerifiableInference.RandomizedOracleAlgorithm.query i) (funext ih)
  rw [index_eq, ((calm pp).quiet _).1, DeterministicAlgorithm.toSrc_bind, step]
  refine ((Asks.of (labelsPass_few pp).queryBound).bind (l' := 68) (n' := 2 ^ 54) fun b => ?_).mono le_rfl (by norm_num)
  cases b; exacts [(Asks.done _).mono (Nat.zero_le _) (Nat.zero_le _), .step ((calm pp).quiet _).2.few ((calm pp).quiet _).2.paid]

theorem index_gives {pp : SeparatedParameters flashProveChecker flashProveTranslator} {h keys} (made : keys ∈ (oldArgument pp).index.evaluate h) : pp.separatorsPass.evaluate h = true ∧
    (pp.iop.weights.keyPasses keys.1.1).evaluate h = true ∧ (pp.iop.safeguard.keyPasses keys.1.2).evaluate h = true ∧
    ∀ p, (keys.2 p).2.1 = p ∧ (pp.iop.keyPasses p (keys.2 p).2.2).evaluate h = true := by
  rw [index_eq, DeterministicAlgorithm.evaluate_bind] at made
  cases e : pp.separatorsPass.evaluate h <;> rw [e] at made; · cases made
  simp only [cond, evaluate_workRuled, indexers, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at made
  obtain rfl := Option.some.inj made
  have k := calm pp
  refine ⟨rfl, takes_iff.2 (k.commits _).1, takes_iff.2 (k.commits _).2, fun p => ⟨rfl, (decides_iff _).2 ?_⟩⟩
  rw [Check.at_bind, Check.at_liftM, Option.bind_some]
  exact congrArg Option.isSome (k.takes _ p).1

end Proofs.Core
