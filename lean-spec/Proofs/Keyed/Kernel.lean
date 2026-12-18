-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Agree
import Proofs.Keyed.Indexer
import Proofs.Keyed.Steps

/-! The page's index, its key and the verifier under a key against any kernel of the right form. Files, judges and framed files use it. -/

noncomputable section
namespace Proofs.Iop
open Statements _root_.Check FlashProve
open HashCore.F128 (p128)

/-- The index of a kernel, in the page's form. -/
def kernelIndex (S : KL.Guarded p128) (mode : S.Mode) (frame : Bytes) : PublicIndex := let m := S.indexSizes.2.2
  { format := ⟨S.indexSizes.1, 16 * m, .whole false⟩
    word string := KL.column m ((S.at string).trueWord mode)
    IsAnswer string point answer := answer.length = 32 * m ∧ KL.readLeaf [1, m - 1] answer = (S.at string).trueAnswers mode (KL.readLeaf [1] point)
    answer string point := KL.writeLeaf [1, m - 1] ((S.at string).trueAnswers mode (KL.readLeaf [1] point))
    label := frame }

theorem values_eq' (n len m x M) : valuesAt n len m x M = KL.encoded (p := p128) n len m x M := within_clip fun _ _ => rfl

theorem identifier_src (S mode frame sealed) : ((kernelIndex S mode frame).identifier sealed).toSrc = KL.idOf frame sealed := rfl
theorem point_src (S mode frame root) : ((kernelIndex S mode frame).point root).toSrc = KL.sampleOf frame root := rfl

/-- Parameters with an index, at a placement that stands for a mode of the kernel. -/
structure SameIndexed (Φ : Parameters) (S : KL.Guarded p128) (p : Φ.BatchLayout) (mode : S.Mode) : Prop extends SameBatch Φ S where
  formed : S.Formed
  arrays : ∀ string i, Φ.arrays p string i = if i ∈ S.batch.book.base then S.feed string (S.batchData mode) i else 0
  index : ∃ x ∈ Φ.index, ∀ string, ∀ i ∈ KL.Public.reads S.defined, x.2 string i = Φ.arrays p string i

namespace SameIndexed
variable {Φ : Parameters} {S : KL.Guarded p128} {p : Φ.BatchLayout} {mode : S.Mode} (B : SameIndexed Φ S p mode) (front : ℕ)
include B

theorem beside (second) : Beside S.toGround (Φ.batch second) (S.batchLayout second) (Φ.batch second).steps 0 0 0 (S.steps second) := by
  have run := online_runs B.passes second
  rw [B.batch]
  simp only [Before.scheduleOf, run, List.partition_eq_filter_filter]
  refine beside_moves (fun _ => treeRule_leafRuleOf _) (fun σ κ => ?_) _ S.begin 0 0 run fun n => by rw [Nat.zero_add]; rfl
  by_cases f : (S.final second).final S.config
  · simp only [f, if_true, List.forall_mem_map, solves_eq, true_and, List.all_eq_true]
  · simp only [f, if_false, false_and, iff_false, List.forall_mem_singleton]
    intro k
    simpa [valueOfTerms, sumOver] using k 0 fun _ => Nat.zero_le _

theorem first (second) : indexSteps (Φ.batch second).steps = S.defined.map fun d => .define d.1 d.2.1 d.2.2 := by
  rw [(B.beside second).front, B.formed.fronts]

omit B in
theorem sizes_of {R : Schedule} {D : KL.Defined} {x} (first : indexSteps R.steps = D.map fun d => .define d.1 d.2.1 d.2.2) (h : KL.Public.sizes D = some x) : R.indexSizes = x := by
  rw [Schedule.indexSizes, first, ← List.map_reverse]
  unfold KL.Public.sizes at h
  split at h; swap; · cases h
  rename_i e
  obtain ⟨⟨-, -, -, tops, -⟩, h⟩ := Option.ite_none_right_eq_some.1 h
  simp only [List.cons.injEq] at tops
  simp only [e, List.map_cons, tops.2.2.1]
  exact Option.some.inj h

theorem sizes (second) : (Φ.batch second).indexSizes = S.indexSizes := sizes_of (B.first second) B.formed.sizes

theorem publicIndex_eq : Φ.publicIndex = Φ.index.map fun x => kernelIndex S mode x.1 := by
  obtain ⟨⟨frame, arrays⟩, e, same⟩ := B.index
  have ⟨once, has⟩ := KL.Public.sizes_rows B.formed.sizes
  have dom : withDomain 0 0 = KL.domLeaf S.toGround := within_clip fun l _ => (domain_eq _).trans (congrFun B.pt.symm _)
  have rows (string) : (Held.after (withDomain (arrays string), 0) (indexSteps (Φ.batch false).steps)).1 (2 ^ 24 + 1) = (S.at string).trueRows mode := by
    rw [B.first, Beside.after]
    refine KL.Public.rows_congr once has fun i m => ?_
    have := (B.formed.reads i m).1
    simp only [List.mem_cons, not_or] at this
    by_cases h0 : i = 0; · subst h0; exact dom
    rw [withDomain, Function.update_of_ne h0, show arrays string i = _ from same string i m, B.arrays, KL.System.seen, if_neg h0, if_neg this.1, if_neg this.2.1]; rfl
  rw [Parameters.publicIndex, Option.mem_def.1 e]
  simp only [Option.map_some, Schedule.publicIndex, B.sizes, rows, dom, bytesOf_eq, leaf_eq, values_eq']
  rfl

theorem start_eq (tag : KL.Tag) {sample : Bytes} (point : tag.1.drop 32 = sample.take 32) (string a b) :
    Φ.start p string a b sample = (((S.tagged front).at string).seenBoth (mode, tag) a b, 0) := by
  obtain ⟨x, e, -⟩ := B.index
  let Ψ : Parameters := { Φ with arrays p s := Φ.arraysAt p s sample, index := none }
  refine SameBatch.start_eq (Φ := Ψ) (S := S.tagged front) (p := p) (mode := (mode, tag)) ⟨B.passes, B.pt, B.batch, B.rows, B.guardRows, B.unveilArrays, B.maskShape, B.verdicts⟩
    (fun s i => ?_) rfl string a b
  show Φ.arraysAt p s sample i = if i ∈ S.batch.book.base then S.feed s (Function.update (S.batchData mode) KL.indexZ (KL.readLeaf [1] (tag.1.drop 32))) i else 0
  rw [Parameters.arraysAt, Option.mem_def.1 e, if_pos Option.isSome_some, B.formed.feed_update s (by decide), point,
    show KL.readLeaf (p := p128) [1] (sample.take 32) = entriesOf 16 [1] sample from (leaf_eq ..).symm.trans ((points_eq _).trans (leaf_eq ..).symm)]
  by_cases z : i = KL.indexZ
  · subst z; rw [if_pos B.formed.based.1]; rfl
  · rw [Function.update_of_ne z, Function.update_of_ne (show i ≠ 2 ^ 24 from z), B.arrays]

theorem rounds_eq (tag : KL.Tag) {sealed : Bytes} (point : tag.1.drop 32 = (sealed.drop 32).take 32) (second string a b) :
    S.roundsFrom sealed second (((S.tagged front).at string).seenBoth (mode, tag) a b) =
      (Φ.verifier p second string a b (sealed.drop 32)).toRounds (outcomeOf second) := by
  obtain ⟨x, e, -⟩ := B.index
  obtain ⟨o, k, -⟩ := B.formed.steps (KL.answersIn S.indexSizes.2.2 sealed) second
  obtain ⟨u, c, d⟩ := (B.beside second).keyed (fun σ ρ => ((second, σ, ρ) : KL.System.Outcome p128)) (σ := ((S.tagged front).at string).seenBoth (mode, tag) a b) k
  obtain ⟨⟨-, -, -, pos⟩, -, -, last, -⟩ := KL.Public.sizes_ok (σ := (0 : KL.Leaves (ZMod p128))) (ρ := 0) B.formed.sizes
  rw [KL.Guarded.roundsFrom, Option.mem_def.1 k, Option.elim_some, d, ← (c.erased _ _ _).1, Parameters.verifier, Option.mem_def.1 e, if_pos Option.isSome_some, Schedule.runUnderKey,
    dress_erase _ rfl rfl _ _ _ _ (c.erased (fun _ _ => ()) _ _).2, B.start_eq front tag point, B.formed.fronts, last, B.sizes]
  refine congrArg (fun σ => ((Φ.batch second).run _ 0 (σ, 0)).toRounds (outcomeOf second)) (congrArg₂ (Function.update · _ ·) (by rw [B.first]; exact (congrArg Prod.fst (Beside.after ..)).symm) ?_)
  rw [leaf_eq, List.drop_drop]
  refine KL.clip_congr fun l m => ?_
  obtain ⟨x, -, y, -, rfl⟩ := KL.In.two m
  simp [KL.answersIn, KL.flat, Nat.sub_add_cancel pos]
  rfl

variable {P : HolographicProtocol} {q : P.BatchLayout} {frame} (index : P.index q = some (kernelIndex S mode frame))
include index

/-- The field rounds of BatchMatches for the held protocol. -/
theorem held_rounds (tag : KL.Tag) (second string a b) :
    (((S.tagged front).at string).proofBatch (mode, tag) second a b).dress (S.batchLayout second) 0 0 0 =
      ((Φ.verifier p second string a b (P.trueSample (q, tag) string)).inline indexOracle (P.trueWord q string)).toRounds (outcomeOf second) := by
  have z : (List.replicate 32 (0 : UInt8)).length = 32 := rfl
  have l : (tag.1.drop 32).length = 32 := by simp [tag.2]
  rw [Verifier.toRounds_inline, ← List.drop_left' (l₂ := P.trueSample (q, tag) string) z, ← B.rounds_eq front tag, HolographicProtocol.trueWord, index]
  · refine (B.formed.inlined_plain string (mode, tag) ?_ second a b).symm
    rw [HolographicProtocol.trueSample, index, ← List.append_assoc, List.drop_left' (by simp [l])]
    exact (KL.readLeaf_writeLeaf ..).trans (KL.clip_clip ..)
  · rw [List.drop_left' z, HolographicProtocol.trueSample, List.take_left' l]

variable (string : P.randomString = S.index.pieces) (h : Hash)
include string
omit index in
theorem take_iff (tag sealed) : Compiler.Check.at h (S.unseals frame (mode, tag) sealed) = some () ↔
    Check.at h ((kernelIndex S mode frame).check (P.drawString.evaluate h) (.of (tag, sealed))) = some () ∧ (IndexKey.of (tag, sealed)).tag = tag := by
  have drawn : (Compiler.drawString S.index.pieces).evaluate h = P.drawString.evaluate h := string ▸ (P.drawString_eq h).symm
  rw [PublicIndex.check_iff]
  simp only [KL.Guarded.unseals, Compiler.Check.at_bind, Compiler.Check.at_liftM, Compiler.Check.at_guard, Option.bind_some, Proofs.Compiler.ite_bind,
    Option.ite_none_right_eq_some, and_true, (B.formed.indexAt _ _ _).2, drawn, ← identifier_src S mode, ← point_src S mode, DeterministicAlgorithm.evaluate_toSrc]
  refine ⟨fun ⟨_, ⟨a, b⟩, c, d, e⟩ => ⟨⟨a, b, by simp [IndexKey.of, d], List.drop_drop ▸ e⟩, IndexKey.tag_of c⟩, fun ⟨k, t⟩ => ?_⟩
  obtain ⟨x, y⟩ := PublicIndex.lengths h ((PublicIndex.check_iff h).2 k)
  obtain ⟨a, b, c, d⟩ := k
  have u := IndexKey.tag_val x y
  rw [t] at u
  simp only [IndexKey.of, List.length_take, List.length_drop] at y c
  exact ⟨by omega, ⟨a, b⟩, by rw [u, List.drop_left' x]; rfl, by omega, (congrArg _ List.drop_drop.symm).trans d⟩

omit index h in
/-- The indexers ask the same queries. -/
theorem commit_src (first : S.Mode) : (P.drawString >>= (kernelIndex S mode frame).commit).toSrc = S.indexer frame first >>= fun made => pure (.of made) := by
  have same (s) : (S.at s).trueRows first = (S.at s).trueRows mode := B.formed.rows_alike s ..
  simp only [KL.Guarded.indexer, PublicIndex.commit, DeterministicAlgorithm.toSrc_bind, drawString_src, string, bind_assoc, pure_bind,
    (B.formed.indexAt _ _ _).1, (B.formed.indexAt _ _ _).2, identifier_src, point_src, KL.Guarded.trueWord, KL.Guarded.trueAnswers, same]
  refine bind_congr fun s => ?_
  erw [build_src, bind_assoc]
  refine bind_congr fun tree => ?_
  rw [pure_bind]
  refine bind_congr fun point => ?_
  simp only [KL.idOf, bind_assoc]
  refine bind_congr fun d => congrArg (VerifiableInference.DeterministicOracleAlgorithm.query _) (funext fun x => ?_)
  show VerifiableInference.DeterministicOracleAlgorithm.done (CommittedIndex.mk ⟨digestBytes x, _⟩ _) = .done (CommittedIndex.mk ⟨((digestBytes x ++ point).takeD 64 0).take 32, _⟩ _)
  rw [take_tag (a := digestBytes x) (Proofs.Compiler.hash_length (h := fun _ => x) [])]; rfl

/-- The fields key and word of Indexes, for the indexer at any mode. -/
theorem indexer_eq (first : S.Mode) : let made := (S.indexer frame first).evaluate h
    (P.indexer.evaluate h q).key = .of (made.tag, made.sealed) ∧ made.word = P.trueWord q (P.drawString.evaluate h) := by
  intro made
  have e : P.indexer.evaluate h q = CommittedIndex.of made := by
    rw [HolographicProtocol.evaluate_indexer h index, ← DeterministicAlgorithm.evaluate_bind, ← DeterministicAlgorithm.evaluate_toSrc,
      B.commit_src string first, Src.evaluate_bind]; rfl
  refine ⟨congrArg (·.key) e, ?_⟩
  rw [HolographicProtocol.evaluate_indexer h index] at e
  replace e := congrArg (·.sent.map (·.2.1)) e
  simp only [PublicIndex.commit, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at e
  rw [HolographicProtocol.trueWord, index]
  exact (List.cons.inj e).1.symm
end SameIndexed

/-- A sealing of one kernel, from its parts. -/
theorem seals_kernel {P : HolographicProtocol} {q} {S : KL.Spun p128} {mode : S.Mode} {front frame I} (out : Bool → P.BatchResult → KL.System.Outcome p128)
    (index : P.index q = some I) (format : I.format = (kernelIndex S mode frame).format) (string : S.index.pieces = P.randomString)
    (w : P.weights.Matches false (S.model.scheme.dress S.model.schemeLayout).salted ∧
      P.weights.LinkMatches false ⟨S.model.schemeLayout.linkLabel, S.model.scheme.rounds S.model.schemeLayout true⟩)
    (g : P.safeguard.Matches true (S.indexScheme.dress S.guardLayout).salted ∧ P.safeguard.LinkMatches true ⟨S.guardLayout.linkLabel, S.indexScheme.rounds S.guardLayout true⟩)
    (online : ∀ tag, P.held.BatchMatches (q, tag) ((S.taggedModes front S.bareKinds id).batch (mode, tag)) out)
    (rounds : ∀ (tag : KL.Tag) (sealed : Bytes), tag.1.drop 32 = (sealed.drop 32).take 32 → ∀ second string a b,
      S.roundsFrom sealed second (((S.tagged front).at string).seenBoth (mode, tag) a b) = (P.onlineBatch q second string a b (sealed.drop 32)).toRounds (out second))
    (take : ∀ h tag sealed, Compiler.Check.at h (S.unseals frame (mode, tag) sealed) = some () ↔
      Check.at h (I.check (P.drawString.evaluate h) (.of (tag, sealed))) = some () ∧ (IndexKey.of (tag, sealed)).tag = tag) :
    P.Seals q mode (S.taggedModes front S.bareKinds id) (S.sealing front frame S.bareKinds id) :=
  .mk S.index.pieces _ _ _ _ (S.taggedModes front S.bareKinds id).batch (S.sealing front frame S.bareKinds id) (fun _ => out) I index string w.1 w.2 g.1 g.2 online
    (fun _ _ => ⟨rfl, format ▸ rfl, rfl⟩) (fun tag _ point _ _ _ _ => rounds tag _ point ..) take

/-- Any prepared papers whose index reads no list of places. -/
theorem index_of_unlisted {F : KL.Final.PublicFiles} (model) (p) {l : List ℕ} (unlisted : ∀ i ∈ l, i ∉ F.schedules.lists.map (·.1)) :
    ∃ x ∈ (parametersOf F model).index, ∀ string, ∀ i ∈ l, x.2 string i = (parametersOf F model).arrays p string i := by
  refine ⟨_, rfl, fun string i m => ?_⟩
  show publicArraysOf _ _ _ _ _ _ = publicArraysOf _ _ _ (_ ++ _) _ _
  unfold publicArraysOf
  rw [List.lookup_append, show List.lookup i (ite ..) = none from ?_, Option.none_or]
  split; swap; · rfl
  refine List.lookup_eq_none_iff.2 (List.forall_mem_map.2 fun q k => bne_iff_ne.2 fun e => unlisted i m ?_)
  exact List.mem_map.2 ⟨q, k, e.symm⟩
end Proofs.Iop
