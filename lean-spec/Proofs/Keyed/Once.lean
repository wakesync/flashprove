-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Direct
import Proofs.Keyed.Kernel
import Proofs.Keyed.Outer

/-! The index of a commit proof, its key and the verifier under the key, against any kernel of the right form. -/

noncomputable section
namespace Proofs.Iop
open Statements _root_.Check FlashProve KL.Paths
open HashCore.F128 (p128)
local notation "srcCheck" => FlashProve.Compiler.Check.at

/-- The index of a one-time program, in the page's form. -/
def onceIndex (A : KL.System p128) (frame : Bytes) : PublicIndex := let m := A.onceSizes.2.2
  { format := ⟨A.onceSizes.1, 16 * m, .whole false⟩
    word _ := KL.column m A.onceWord
    IsAnswer _ point answer := answer.length = 32 * m ∧ KL.readLeaf [1, m - 1] answer = A.onceAnswers (KL.readLeaf [1] point)
    answer _ point := KL.writeLeaf [1, m - 1] (A.onceAnswers (KL.readLeaf [1] point))
    label := frame }

theorem onceIdentifier_src (A frame sealed) : ((onceIndex A frame).identifier sealed).toSrc = KL.idOf frame sealed := rfl
theorem oncePoint_src (A frame root) : ((onceIndex A frame).point root).toSrc = KL.sampleOf frame root := rfl

theorem ops_ground {α} {G G' : KL.Ground p128} (e : G.gen = G'.gen) (out : _ → _ → α) (o : KL.Ops) : ∀ σ ρ, o.verifier G out σ ρ = o.verifier G' out σ ρ := by
  have m : KL.make G = KL.make G' := by unfold KL.make; rw [e]
  induction o <;> intros <;> simp only [KL.Ops.verifier, m, *]

theorem avoids_map {α β n} (f : α → β) (v : Verifier α) : (v.map f).Avoids n ↔ v.Avoids n := by
  induction v <;> simp only [Verifier.map, Verifier.Avoids, *]

theorem avoids_run {R : Schedule} {n} (l : List Step) : ∀ t held, (R.run l t held).Avoids n ↔ ∀ i c x y z, Step.query i n c x y z ∉ l := by
  induction l with
  | nil => intro t held; unfold Schedule.run; split <;> simp [Verifier.Avoids]
  | cons s l ih =>
    intro t held
    cases s <;> simp [Schedule.run, Verifier.Avoids, ih]
    exact ⟨fun k i c x y z => ⟨fun _ e => absurd e.symm k.1, k.2 i c x y z⟩, fun k => ⟨fun e => (k _ _ _ _ _).1 rfl e.symm rfl rfl rfl rfl, fun i c x y z => (k i c x y z).2⟩⟩

theorem avoids_keyed {R : Schedule} {a b c} (k : (R.run R.steps 0 a).Avoids 0) : (R.runUnderKey b c).Avoids 0 := by
  refine (avoids_run ..).2 fun i c x y z m => ?_
  obtain ⟨s, u, e⟩ := List.mem_map.1 m
  unfold Step.opening at e
  split at e
  · split at e <;> simp at e
  · exact (avoids_run ..).1 k i c x y z (e ▸ List.mem_of_mem_drop u)

/-- A format with an index, against a system and the systems that it is at each string. -/
structure SameOnce (F : CommitmentFormat) (A : KL.System p128) (R : List Bytes → KL.System p128) (frame : Bytes) : Prop where
  yes : A.accepts
  pt : A.pt = KL.Word.point
  formed : A.FormedOnce
  format : ∃ spare c, spare ≤ A.rows ∧ F = Before.formatOf A spare c (fun s => (R s).onceData) frame
  programs : ∀ s, (R s).toPrograms = A.toPrograms ∧ (R s).pt = A.pt ∧ (R s).gen = A.gen
  data : ∀ s, ∀ i ∈ A.once.book.base, (R s).onceData i = A.onceData i

namespace SameOnce
variable {F A R frame} (B : SameOnce F A R frame)
include B

theorem near : (A.near false).isSome := by obtain ⟨x, -, e, -⟩ := B.formed.parts; rw [e]; rfl

theorem has : F.index = some frame := by
  obtain ⟨_, _, -, rfl⟩ := B.format
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 B.near
  show (A.near false).map _ = _
  rw [e]; rfl

theorem beside (second) : Beside A.toGround (F.proof false second).schedule (A.layoutOf false (A.offline second).moves) (F.proof false second).schedule.steps 0 0 0 (A.onceSteps second) := by
  obtain ⟨_, _, -, rfl⟩ := B.format
  obtain ⟨last, run⟩ := Option.isSome_iff_exists.1 (once_runs B.yes false second)
  replace run : KL.run (A.cfg false) (A.offline second).moves (A.start false) = some last := run
  show Beside _ (Before.scheduleOf _ _ _ (A.offline second).moves _) _ (Before.scheduleOf _ _ _ (A.offline second).moves _).steps _ _ _ _
  simp only [Before.scheduleOf, run, List.partition_eq_filter_filter]
  refine beside_moves (fun _ => rfl) (fun σ κ => ?_) _ (A.start false) 0 0 run fun n => by rw [Nat.zero_add]; rfl
  by_cases f : last.final (A.cfg false)
  · simp only [f, if_true, List.forall_mem_map, solves_eq, true_and, List.all_eq_true]
  · simp only [f, if_false, false_and, iff_false, List.forall_mem_singleton]
    intro k
    simpa [valueOfTerms, sumOver] using k 0 fun _ => Nat.zero_le _

theorem first (second) : indexSteps (F.proof false second).schedule.steps = A.onceDefined.map fun d => .define d.1 d.2.1 d.2.2 := by
  obtain ⟨x, -, -, -, -, e, -⟩ := B.formed.parts
  rw [(B.beside second).front, e]

theorem sizes (second) : (F.proof false second).schedule.indexSizes = A.onceSizes := SameIndexed.sizes_of (B.first second) B.formed.sizes

theorem index_eq : F.encoding.index = some (onceIndex A frame) := by
  have ⟨once, has⟩ := KL.Public.sizes_rows B.formed.sizes
  have dom : withDomain 0 0 = KL.domLeaf A.toGround := within_clip fun l _ => (domain_eq _).trans (congrFun B.pt.symm _)
  have rows (string) : (Held.after (withDomain (F.arrays string), 0) (indexSteps (F.proof false false).schedule.steps)).1 (2 ^ 24 + 1) = A.onceRows := by
    rw [B.first, Beside.after]
    refine B.formed.rows_of fun i m => ?_
    obtain ⟨x, -, -, -, -, -, r, -⟩ := B.formed.parts
    obtain ⟨base, new⟩ := r i m
    obtain ⟨_, _, -, rfl⟩ := B.format
    rw [withDomain, Function.update_of_ne (fun e : i = 0 => new (e ▸ List.mem_cons_self (a := 0)))]
    exact (if_pos base).trans (B.data string i base)
  show F.index.map _ = _
  rw [B.has]
  simp only [Option.map_some, Schedule.publicIndex, B.sizes, rows, dom, bytesOf_eq, leaf_eq, values_eq']
  rfl

omit B in
theorem point_of {tag : KL.Tag} {sample : Bytes} (point : tag.1.drop 32 = sample.take 32) (bound : Bytes) :
    KL.readLeaf (p := p128) [1] ((bound ++ tag.1).drop ((bound ++ tag.1).length - 32)) = entriesOf 16 [1] sample := by
  rw [List.length_append, tag.2, show bound.length + 64 - 32 = bound.length + 32 by omega, List.drop_append, List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left, point]
  exact (leaf_eq ..).symm.trans ((points_eq _).trans (leaf_eq ..).symm)

theorem at_eq (s tag) : let T := (R s).tagged tag; let U : KL.System p128 := { A with onceData := (R s).onceData, bound := A.bound ++ tag }
    (∀ o, T.scheme.rounds T.schemeLayout true s o = .query [0] [0] false fun found => (U.proofOnce (A.tie true (Iop.isSecond o)) ((found.flatten.flatten.drop 32).take 32) (found.flatten.flatten.drop 64)).dress
      (A.layoutOf false (A.tie true (Iop.isSecond o)).moves) 0 0 0) ∧
    ∀ sealed second a b, ∀ o ∈ KL.Public.keyed A.onceSizes.1 A.onceSizes.2.2 (KL.answersIn A.onceSizes.2.2 sealed) (A.onceSteps second),
      T.onceFrom sealed second (T.seen false T.onceData (KL.samplePoints p128 a) (KL.readLeaf [1, T.rows - 1] b)) =
        (o.verifier A.toGround (fun σ _ => A.index (A.offline second) σ) (U.seen false (R s).onceData (KL.samplePoints p128 a) (KL.readLeaf [1, A.rows - 1] b)) 0).dress (A.layoutOf false (A.offline second).moves) 0 0 0 := by
  obtain ⟨a, b, c⟩ := B.programs s
  generalize R s = T at a b c
  obtain ⟨P, G, _, _, _, D, _⟩ := T
  cases (show P = _ from a)
  intro T U
  have seen (z ans) : T.seen false D z ans = U.seen false D z ans := funext fun i => if_congr .rfl (by unfold KL.domLeaf; rw [show G.pt = A.pt from b]) rfl
  refine ⟨fun o => congrArg _ (funext fun found => congrArg (Iop.Verifier.dress _ · 0 0 0) ?_), fun sealed second x y o k => ?_⟩
  · exact (verifier_ground _ (G := G) (G' := A.toGround) c ..).trans (congrArg (KL.verifier _ _ _ _ _ · 0) (seen ..))
  · rw [← ops_ground (G := G) c, ← seen, KL.System.onceFrom]
    erw [Option.mem_def.1 k]; rfl

theorem avoids (linking second s a b c) : let R := (F.proof linking second).schedule; (R.run R.steps 0 (F.start s a b c)).Avoids 0 := by
  obtain ⟨spare, cond, le, rfl⟩ := B.format
  have := once_steps B.yes B.pt le cond (fun s => (R s).onceData) frame linking second s a b (List.replicate 32 0) (List.replicate 32 0) fun _ => (leaf_eq ..).symm
  exact (avoids_run ..).2 ((avoids_run ..).1 ((avoids_map ..).1 (Verifier.avoids_of_dress this (KL.verifier_avoids _ _ _ _ _ _ _ ⟨List.mem_cons_self, show KL.dom ∉ [KL.given] by decide⟩))))

variable {tag : KL.Tag} {sealed : Bytes} (point : tag.1.drop 32 = (sealed.drop 32).take 32)
include point

theorem link_rounds (s o) : let T := (R s).tagged tag.1
    T.scheme.rounds T.schemeLayout true s o = (F.encoding.under (.of (tag, sealed))).rounds true s o := by
  intro T
  rw [(B.at_eq s tag.1).1]
  obtain ⟨spare, c, le, rfl⟩ := B.format
  refine congrArg _ (funext fun found => (once_steps B.yes B.pt le c (fun s => (R s).onceData) frame true (Iop.isSecond o) s _ _ ((sealed.drop 32).take 32) (A.bound ++ tag.1)
    fun _ => point_of (point.trans (List.take_take.trans (by simp)).symm) _).trans ?_)
  · show _ = ((CommitmentFormat.verifier _ true _ _ _ _ _).map _).toRounds id
    rw [CommitmentFormat.verifier, if_neg (by simp)]; rfl

theorem from_eq (s second a b) : let T := (R s).tagged tag.1
    T.onceFrom sealed second (T.seen false T.onceData (KL.samplePoints p128 a) (KL.readLeaf [1, T.rows - 1] b)) =
      ((F.verifier false second s a b (sealed.drop 32)).map (F.sample false second)).toRounds id := by
  intro T
  have has := B.has
  have sizes := B.sizes second
  have first := B.first second
  have side := B.beside second
  obtain ⟨x, -, -, -, -, fronts, -, ⟨new, -⟩, -⟩ := B.formed.parts
  obtain ⟨o, k, -⟩ := B.formed.steps (KL.answersIn A.onceSizes.2.2 sealed) second
  obtain ⟨⟨-, -, -, pos⟩, -, -, last, -⟩ := KL.Public.sizes_ok (σ := (0 : KL.Leaves (ZMod p128))) (ρ := 0) B.formed.sizes
  obtain ⟨spare, c, le, rfl⟩ := B.format
  have start := once_start A B.pt spare le c (fun s => (R s).onceData) frame s a b (sealed.drop 32) (A.bound ++ tag.1) fun _ => ⟨new, point_of point _⟩
  obtain ⟨u, side', d⟩ := side.keyed (fun σ _ => A.index (A.offline second) σ) (σ := ((Before.formatOf A spare c (fun s => (R s).onceData) frame).start s a b (sealed.drop 32)).1) k
  rw [(B.at_eq s tag.1).2 _ _ _ _ o k, ← start, d, ← (side'.erased _ _ _).1, dress_erase _ rfl rfl _ _ _ _ (side'.erased (fun _ _ => ()) _ _).2, toRounds_map, once_sample A spare le,
    CommitmentFormat.verifier, if_pos (by simp [has]), Schedule.runUnderKey, sizes, fronts, last]
  refine congrArg (fun σ => (Schedule.run _ _ 0 (σ, 0)).toRounds _) (congrArg₂ (Function.update · _ ·) (by rw [first]; exact (congrArg Prod.fst (Beside.after ..)).symm) ?_)
  rw [leaf_eq, List.drop_drop]
  refine KL.clip_congr fun l m => ?_
  obtain ⟨x, -, y, -, rfl⟩ := KL.In.two m
  simp [KL.answersIn, KL.flat, Nat.sub_add_cancel pos]
  rfl

theorem keyed {Secret g} {part : Compiler.Committed ℕ Secret} {link : Compiler.LinkProof ℕ} (shaped : F.encoding.Shaped g part) (label : link.label = (roleTags g).link) :
    F.encoding.Keyed g part link (.of (tag, sealed)) (some (A.onceKey R tag.1 sealed)) := by
  have bytes : (IndexKey.of (tag, sealed)).tagBytes = tag.1 := by
    show tag.1.take 32 ++ (sealed.drop 32).take 32 = _
    rw [← point, List.take_append_drop]
  have rounds := B.from_eq point
  have links := B.link_rounds point
  refine ⟨⟨_, B.index_eq, rfl, rfl, rfl⟩, ⟨⟨shaped.1, shaped.2, shaped.3, shaped.4, shaped.5, shaped.6, shaped.7, shaped.8, shaped.9, shaped.10, shaped.11, shaped.12, shaped.13, shaped.14⟩,
    rfl, ?_, fun s o => if_congr .rfl (congrArg _ (funext fun _ => rounds ..)) rfl, fun second s a b => ?_⟩, label, links, fun second s a b => ?_⟩
  · obtain ⟨_, _, -, rfl⟩ := B.format
    exact congrArg (A.bound ++ · ++ A.frame) bytes.symm
  · refine (avoids_map ..).2 ?_
    rw [CommitmentFormat.verifier, if_pos (by simp [B.has])]
    exact avoids_keyed (B.avoids false second s a b [])
  · refine (avoids_map ..).2 ?_
    rw [CommitmentFormat.verifier, if_neg (by simp)]
    exact B.avoids ..

omit point

theorem take_iff (h) (tag : KL.Tag) (sealed) : srcCheck h (A.unsealsOnce frame tag sealed) = some () ↔
    Check.at h (F.encoding.checkKey (.of (tag, sealed))) = some () ∧ (IndexKey.of (tag, sealed)).tag = tag := by
  rw [Encoding.checkKey, B.index_eq, PublicIndex.check_iff]
  simp only [KL.System.unsealsOnce, Compiler.Check.at_bind, Compiler.Check.at_liftM, Compiler.Check.at_guard, Option.bind_some, Proofs.Compiler.ite_bind,
    Option.ite_none_right_eq_some, and_true, (B.formed.onceAt _).2, ← onceIdentifier_src A, ← oncePoint_src A, DeterministicAlgorithm.evaluate_toSrc]
  refine ⟨fun ⟨_, ⟨a, b⟩, c, d, e⟩ => ⟨⟨a, b, by simp [IndexKey.of, d], List.drop_drop ▸ e⟩, IndexKey.tag_of c⟩, fun ⟨k, t⟩ => ?_⟩
  obtain ⟨x, y⟩ := PublicIndex.lengths h ((PublicIndex.check_iff h).2 k)
  obtain ⟨a, b, c, d⟩ := k
  have u := IndexKey.tag_val x y
  rw [t] at u
  simp only [IndexKey.of, List.length_take, List.length_drop] at y c
  exact ⟨by omega, ⟨a, b⟩, by rw [u, List.drop_left' x]; rfl, by omega, (congrArg _ List.drop_drop.symm).trans d⟩

/-- The indexers ask the same queries. -/
theorem indexer_src : F.encoding.indexer.toSrc = A.indexerOnce frame >>= fun made => pure (.of made) := by
  rw [Encoding.indexer, B.index_eq, Option.elim_some]
  simp only [KL.System.indexerOnce, PublicIndex.commit, DeterministicAlgorithm.toSrc_bind, bind_assoc, pure_bind,
    (B.formed.onceAt _).1, (B.formed.onceAt _).2, onceIdentifier_src, oncePoint_src]
  erw [build_src, bind_assoc]
  refine bind_congr fun tree => ?_
  rw [pure_bind]
  refine bind_congr fun point => ?_
  simp only [KL.idOf, bind_assoc]
  refine bind_congr fun d => congrArg (VerifiableInference.DeterministicOracleAlgorithm.query _) (funext fun x => ?_)
  show VerifiableInference.DeterministicOracleAlgorithm.done (CommittedIndex.mk ⟨digestBytes x, _⟩ _) = .done (CommittedIndex.mk ⟨((digestBytes x ++ point).takeD 64 0).take 32, _⟩ _)
  rw [take_tag (a := digestBytes x) (Proofs.Compiler.hash_length (h := fun _ => x) [])]; rfl

theorem size : sealSize (onceIndex A frame) = 64 + 32 * A.onceSizes.2.2 := by
  have := B.formed.positive.2.2.2
  simp [sealSize, onceIndex, KL.writeLeaf_length, KL.volume]; omega

theorem indexer_eq (h) : F.encoding.indexer.evaluate h = .of ((A.indexerOnce frame).evaluate h) := by
  rw [← DeterministicAlgorithm.evaluate_toSrc, B.indexer_src, Src.evaluate_bind]; rfl
end SameOnce

/-- One side of a kernel, with or without an index. -/
structure Side (F : CommitmentFormat) (S : KL.Guarded p128) (frames : Bool → Bytes) (g : Bool) {Secret} (part : Compiler.Committed ℕ Secret) (link : Compiler.LinkProof ℕ) : Prop where
  indexed : S.hasIndex g → SameOnce F (S.stack g) (S.stackAt g) (frames g)
  plain : ¬S.hasIndex g → F.encoding.Matches g part ∧ F.encoding.LinkMatches g link
  shaped : F.encoding.Shaped g part
  label : link.label = (roleTags g).link
  same : ∀ s, (S.stackAt g s).toPrograms = (S.stack g).toPrograms ∧ (S.stackAt g s).pt = (S.stack g).pt

theorem near_none {A : KL.System p128} (no : ¬A.once.near.isSome) : A.near false = none := by
  rw [KL.Programs.near, Option.not_isSome_iff_eq_none.1 no]; rfl

theorem side_model {S : KL.Guarded p128} (yes : S.passes) (pt : S.pt = KL.Word.point) (formed : S.FormedOnce) {frames F c} (e : F = Before.formatOf S.model 0 c (fun _ => S.onceData) (frames false)) :
    Side F S frames false (S.model.scheme.dress S.model.schemeLayout).salted ⟨S.model.schemeLayout.linkLabel, S.model.scheme.rounds S.model.schemeLayout true⟩ :=
  ⟨fun has => ⟨(KL.Guarded.sides yes).1, pt, formed.1 false has, ⟨0, c, Nat.zero_le _, e⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩,
    fun no => system_matches (S := S.model) (KL.Guarded.sides yes).1 pt e (near_none no), system_shaped (S := S.model) e, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem side_safe {S : KL.Guarded p128} (yes : S.passes) (pt : S.pt = KL.Word.point) (formed : S.FormedOnce) {frames F c} (e : F = Before.formatOf S.safe S.index.spare c (S.feed · S.guardData) (frames true)) :
    Side F S frames true (S.indexScheme.dress S.guardLayout).salted ⟨S.guardLayout.linkLabel, S.indexScheme.rounds S.guardLayout true⟩ :=
  ⟨fun has => ⟨(KL.Guarded.sides yes).2, pt, formed.1 true has, ⟨_, c, (spare_lt yes).le, e⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun s => (KL.Guarded.stackAt_same formed true s).2.2⟩,
    fun no => safeguard_matches yes pt e (near_none no), safeguard_shaped yes e, rfl, fun _ => ⟨rfl, rfl⟩⟩

namespace Side
variable {F S frames g Secret} {part : Compiler.Committed ℕ Secret} {link} (B : Side F S frames g part link)
include B

theorem index_eq : F.encoding.index = if S.hasIndex g then some (onceIndex (S.stack g) (frames g)) else none := by
  split
  exacts [(B.indexed ‹_›).index_eq, (B.plain ‹_›).1.noIndex]

theorem size : stampSize F.encoding.index = S.stampLength g := by
  rw [B.index_eq, KL.Guarded.stampLength]
  split
  · exact (congrArg (64 + ·) (B.indexed ‹_›).size).trans (by omega)
  · rfl

/-- The key of a tag and a seal. -/
def keyOf (S : KL.Guarded p128) (g : Bool) (stamp : KL.Tag × Bytes) : IndexKey := if S.hasIndex g then .of stamp else {}

theorem take_iff (h stamp) : srcCheck h (S.takeOnce frames g stamp) = some () ↔
    Check.at h (F.encoding.checkKey (keyOf S g stamp)) = some () ∧ (S.hasIndex g → (IndexKey.of stamp).tag = stamp.1) := by
  rw [KL.Guarded.takeOnce, keyOf]
  split
  · exact ((B.indexed ‹_›).take_iff h stamp.1 stamp.2).trans (by simp [*])
  · rw [Proofs.Compiler.checkKey_plain (B.plain ‹_›).1]; simp [*]

theorem keyed {h stamp} (yes : srcCheck h (S.takeOnce frames g stamp) = some ()) : F.encoding.Keyed g part link (keyOf S g stamp) (S.onceKey g stamp) := by
  obtain ⟨a, b⟩ := (B.take_iff h stamp).1 yes
  rw [KL.Guarded.onceKey, keyOf] at *
  split
  · rename_i has
    rw [if_pos has, Encoding.checkKey, (B.indexed has).index_eq] at a
    obtain ⟨x, y⟩ := PublicIndex.lengths h a
    have u := IndexKey.tag_val x y
    rw [b has] at u
    exact (B.indexed has).keyed (by rw [u, List.drop_left' x]; rfl) B.shaped B.label
  · exact ⟨(B.plain ‹_›).1, (B.plain ‹_›).2, rfl⟩

/-- A key that passes is that of its tag and seal, and has the lengths that are packed. -/
theorem of_passes {h key} (yes : Check.at h (F.encoding.checkKey key) = some ()) :
    keyOf S g (key.tag, key.commitment) = key ∧ key.Fits F.encoding.index ∧ srcCheck h (S.takeOnce frames g (key.tag, key.commitment)) = some () ∧ (S.hasIndex g → key.tagBytes = key.tag.1) := by
  by_cases has : S.hasIndex g
  · have own := yes
    rw [Encoding.checkKey, (B.indexed has).index_eq] at own
    obtain ⟨x, y⟩ := PublicIndex.lengths h own
    have e : IndexKey.of (key.tag, key.commitment) = key := congrArg (IndexKey.mk · _) (take_tag x _)
    have k : keyOf S g (key.tag, key.commitment) = key := (if_pos has).trans e
    refine ⟨k, ?_, (B.take_iff ..).2 ⟨k.symm ▸ yes, fun _ => by rw [e]⟩, fun _ => (IndexKey.tag_val x y).symm⟩
    rw [(B.indexed has).index_eq]
    have z := ((PublicIndex.check_iff h).1 own).2.2.1
    refine ⟨x, (?_ : _ = _).trans (B.indexed has).size.symm⟩
    simp only [List.length_take, List.length_drop] at y z; omega
  · rw [Proofs.Compiler.checkKey_plain (B.plain has).1] at yes
    obtain rfl : key = {} := by by_contra n; simp [n] at yes
    exact ⟨if_neg has, by rw [(B.plain has).1.noIndex]; rfl, by rw [KL.Guarded.takeOnce, if_neg has]; rfl, fun k => absurd k has⟩

theorem indexer_src : F.encoding.indexer.toSrc = S.makeOne frames g >>= fun made => pure (if S.hasIndex g then .of made else {}) := by
  rw [KL.Guarded.makeOne]
  split
  · exact (B.indexed ‹_›).indexer_src
  · rw [Encoding.indexer, (B.plain ‹_›).1.noIndex]; rfl

theorem stamped (formed : S.FormedOnce) (names : part.anchor.1 = KL.given ∧ part.sealName = KL.dom) (h) : let made := (S.makeOnce frames).evaluate h
    F.encoding.Stamped g part link h (S.onceKey g ((made g).tag, (made g).sealed)) (S.directOf made g) (made g).word (made g).tree := by
  intro made
  by_cases has : S.hasIndex g
  · have e : made g = _ := KL.Guarded.made_eq has h
    obtain ⟨-, taken, honest⟩ := (formed.1 g has).honest (frames g) h
    rw [← e] at taken honest
    have key : (F.encoding.indexer.evaluate h).key = keyOf S g ((made g).tag, (made g).sealed) := by rw [(B.indexed has).indexer_eq, ← e, keyOf, if_pos has]; rfl
    have yes : srcCheck h (S.takeOnce frames g ((made g).tag, (made g).sealed)) = some () := by rw [KL.Guarded.takeOnce, if_pos has]; exact taken
    refine ⟨key ▸ B.keyed yes, fun s => ?_, fun I i => ?_, key ▸ ((B.take_iff ..).1 yes).1⟩
    · rw [KL.Guarded.onceKey, KL.Guarded.directOf, if_pos has, if_pos has]
      exact honest _ s (B.same s).1 (B.same s).2 ((B.indexed has).data s) part names.1 names.2
    · cases i.symm.trans (B.indexed has).index_eq
      rw [e]
      simp only [KL.System.indexerOnce, Src.evaluate_bind, Src.evaluate_pure, ((formed.1 g has).onceAt _).1]; rfl
  · have m := B.plain has
    have key : (F.encoding.indexer.evaluate h).key = {} := by rw [Encoding.indexer, m.1.noIndex]; rfl
    rw [KL.Guarded.onceKey, KL.Guarded.directOf, if_neg has, if_neg has]
    exact ⟨⟨m.1, m.2, key⟩, fun _ => rfl, by simp [m.1.noIndex], by rw [Proofs.Compiler.checkKey_plain m.1, if_pos key]⟩
end Side

theorem stamp_back {S : KL.Guarded p128} (g : Bool) (x : Bytes) (l : x.length = S.stampLength g) (wide : S.hasIndex g → 128 ≤ x.length)
    (e : S.hasIndex g → (IndexKey.of (⟨x.takeD 64 0, List.takeD_length ..⟩, x.drop 64)).tag = ⟨x.takeD 64 0, List.takeD_length ..⟩) :
    Side.keyOf S g (⟨x.takeD 64 0, List.takeD_length ..⟩, x.drop 64) = .ofStamp x ∧ (IndexKey.ofStamp x).stamp = x := by
  by_cases has : S.hasIndex g
  · have big := wide has
    have d : x.takeD 64 0 = x.take 64 := List.takeD_eq_take _ (by omega)
    have k : IndexKey.of (⟨x.takeD 64 0, List.takeD_length ..⟩, x.drop 64) = .ofStamp x := by
      show IndexKey.mk ((x.takeD 64 0).take 32) (x.drop 64) = IndexKey.mk (x.take 32) (x.drop 64)
      rw [d, List.take_take]; rfl
    refine ⟨(if_pos has).trans k, ?_⟩
    have z := congrArg (·.1) (e has)
    have u : (IndexKey.ofStamp x).identifier.length = 32 := List.length_take_of_le (by omega)
    have v : ((IndexKey.ofStamp x).sample.take 32).length = 32 := List.length_take_of_le (by show 32 ≤ ((x.drop 64).drop 32).length; rw [List.length_drop, List.length_drop]; omega)
    rw [k, IndexKey.tag_val u v] at z
    exact (congrArg (· ++ x.drop 64) (z.trans d)).trans (List.take_append_drop ..)
  · obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (l.trans (if_neg has))
    exact ⟨if_neg has, rfl⟩

/-- A verifier on packed seals, from the batch's part and both sides. -/
theorem outers_of {P : HolographicProtocol} {p} {M W G} {m : M} {randomString} {model : Compiler.Committed ℕ W} {guard : Compiler.Committed ℕ G} {link link' batch}
    {Y : Outer (Src.modes randomString model guard link link' batch)} {out I} (B : HolographicProtocol.Batches (P := P) (p := p) (m := m) Y.inner out I)
    {S : KL.Guarded p128} {frames F F'} (w : Side F S frames false model link) (s : Side F' S frames true guard link')
    (ew : P.weights.index = F.encoding.index ∧ ∀ {k K}, F.encoding.Keyed false model link k K → P.weights.Keyed false model link k K)
    (es : P.safeguard.index = F'.encoding.index ∧ ∀ {k K}, F'.encoding.Keyed true guard link' k K → P.safeguard.Keyed true guard link' k K)
    (long : ∀ string point answer, I.IsAnswer string point answer → 64 + answer.length = sealSize I)
    (own : ∀ x, Y.own m x = x.take (sealSize I)) (once : Y.once m = S.onceAtPacked (sealSize I)) (take : Y.take m = S.takePacked frames (sealSize I)) : P.Outers p m _ Y := by
  have cw (k) : P.weights.checkKey k = F.encoding.checkKey k := by rw [Encoding.checkKey, Encoding.checkKey, ew.1]
  have cs (k) : P.safeguard.checkKey k = F'.encoding.checkKey k := by rw [Encoding.checkKey, Encoding.checkKey, es.1]
  have fits {h key} (yes : Check.at h (I.check (P.drawString.evaluate h) key) = some ()) : key.Fits (P.index p) := by
    obtain ⟨x, y⟩ := PublicIndex.lengths h yes
    have z := long _ _ _ ((PublicIndex.check_iff h).1 yes).2.2
    rw [B.index]; refine ⟨x, ?_⟩
    simp only [List.length_take, List.length_drop] at y z; omega
  have lw := w.size; have ls := s.size
  rw [← ew.1] at lw; rw [← es.1] at ls
  refine .mk _ _ _ _ _ _ Y out I B (fun h key a b ⟨t, u, v⟩ => ?_) fun h tag sealed t u => ?_
  · rw [B.index, Option.elim_some] at t
    obtain ⟨a1, a2, a3, a4⟩ := w.of_passes (cw a ▸ u)
    obtain ⟨b1, b2, b3, b4⟩ := s.of_passes (cs b ▸ v)
    rw [← ew.1] at a2; rw [← es.1] at b2
    have n : key.commitment.length = sealSize I := (show key.Fits (some I) from B.index ▸ fits t).2
    have x := a2.stamp.1; have y := b2.stamp.1
    have cut (g : Bool) (k : IndexKey) (e : S.hasIndex g → k.tagBytes = k.tag.1) (has : S.hasIndex g) :
        ((⟨k.stamp.takeD 64 0, List.takeD_length ..⟩ : KL.Tag), k.stamp.drop 64) = (k.tag, k.commitment) := by
      refine Prod.ext (Subtype.ext ?_) (by rw [IndexKey.stamp, e has]; exact List.drop_left' k.tag.2)
      rw [IndexKey.stamp, e has]
      exact (List.takeD_eq_take _ (by simp [k.tag.2])).trans (List.take_left' k.tag.2)
    have one (has : S.hasIndex false) : S.stampAt (sealSize I) false (key.commitment ++ a.stamp ++ b.stamp) = (a.tag, a.commitment) := by
      rw [← cut false a a4 has]
      simp only [KL.Guarded.stampAt, cond_false, Nat.add_zero, List.append_assoc, List.drop_left' n, List.take_left' (x.trans lw)]
    have two (has : S.hasIndex true) : S.stampAt (sealSize I) true (key.commitment ++ a.stamp ++ b.stamp) = (b.tag, b.commitment) := by
      rw [← cut true b b4 has]
      simp only [KL.Guarded.stampAt, cond_true, List.drop_left' (show (key.commitment ++ a.stamp).length = _ by rw [List.length_append, n, x, lw]), List.take_of_length_le (y.trans ls).le]
    have swap (g x y) (e : S.hasIndex g → x = y) : S.takeOnce frames g x = S.takeOnce frames g y ∧ S.onceKey g x = S.onceKey g y := by
      by_cases has : S.hasIndex g
      · rw [e has]; exact ⟨rfl, rfl⟩
      · simp only [KL.Guarded.takeOnce, KL.Guarded.onceKey, if_neg has, and_self]
    simp only [HolographicProtocol.packed, if_pos (And.intro (fits t) (And.intro a2 b2)), own, once, take, KL.Guarded.onceAtPacked, KL.Guarded.takePacked, (swap _ _ _ one).1, (swap _ _ _ one).2, (swap _ _ _ two).1, (swap _ _ _ two).2]
    refine ⟨by rw [List.append_assoc, List.take_left' n], ?_, ew.2 (by simpa only [a1] using w.keyed a3), es.2 (by simpa only [b1] using s.keyed b3)⟩
    simp only [Compiler.Check.at_bind, Compiler.Check.at_guard, List.length_append, n, x, y, lw, ls, if_true, Option.bind_some, a3, b3]
  · rw [own] at t
    obtain ⟨t, tagged⟩ := (B.take ..).1 t
    simp only [take, KL.Guarded.takePacked, Compiler.Check.at_bind, Compiler.Check.at_guard, Proofs.Compiler.ite_bind, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at u
    obtain ⟨n, ⟨⟩, u, v⟩ := u
    obtain ⟨a, a'⟩ := (w.take_iff ..).1 u
    obtain ⟨b, b'⟩ := (s.take_iff ..).1 v
    have wide (g : Bool) (x : Bytes) (l : x.length = S.stampLength g) (has : S.hasIndex g) : 128 ≤ x.length := by
      rw [KL.Guarded.stampLength, if_pos has] at l; omega
    have l1 : ((sealed.drop (sealSize I)).take (S.stampLength false)).length = S.stampLength false := List.length_take_of_le (by rw [List.length_drop]; omega)
    have l2 : (((sealed.drop (sealSize I)).drop (S.stampLength false)).take (S.stampLength true)).length = S.stampLength true := List.length_take_of_le (by rw [List.length_drop, List.length_drop]; omega)
    simp only [KL.Guarded.stampAt, cond_false, cond_true, Nat.add_zero, ← List.drop_drop] at a a' b b'
    obtain ⟨x, x'⟩ := stamp_back false _ l1 (wide _ _ l1) a'
    obtain ⟨y, y'⟩ := stamp_back true _ l2 (wide _ _ l2) b'
    rw [x] at a; rw [y] at b
    simp only [HolographicProtocol.unpacked, HolographicProtocol.Takes, B.index, Option.elim_some, lw, ls, cw, cs]
    refine ⟨⟨t, a, b⟩, tagged, ?_, fun e => by rw [e, sealSize, List.length_nil] at n; omega⟩
    rw [HolographicProtocol.packed, if_pos ⟨fits t, ew.1 ▸ (w.of_passes a).2.1, es.1 ▸ (s.of_passes b).2.1⟩, x', y', List.take_of_length_le (l := List.drop _ (List.drop _ sealed)) (by rw [List.length_drop, List.length_drop]; omega),
      List.append_assoc, List.take_append_drop]
    exact List.take_append_drop ..

theorem kernel_size {S : KL.Guarded p128} (formed : S.Formed) (mode frame) : sealSize (kernelIndex S mode frame) = S.ownLength := by
  obtain ⟨⟨-, -, -, pos⟩, -⟩ := KL.Public.sizes_ok (σ := (0 : KL.Leaves (ZMod p128))) (ρ := 0) formed.sizes
  simp [sealSize, kernelIndex, KL.writeLeaf_length, KL.volume, KL.Guarded.ownLength]; omega

/-- The verifier of one kernel on packed seals, from its parts. -/
theorem outers_kernel {P : HolographicProtocol} {q} {S : KL.Spun p128} {mode : S.Mode} {front frame frames F F'} (formed : S.Formed) (out : Bool → P.BatchResult → KL.System.Outcome p128)
    (index : P.index q = some (kernelIndex S mode frame)) (string : S.index.pieces = P.randomString)
    (w : Side F S frames false (S.model.scheme.dress S.model.schemeLayout).salted ⟨S.model.schemeLayout.linkLabel, S.model.scheme.rounds S.model.schemeLayout true⟩)
    (s : Side F' S frames true (S.indexScheme.dress S.guardLayout).salted ⟨S.guardLayout.linkLabel, S.indexScheme.rounds S.guardLayout true⟩)
    (ew : P.weights.index = F.encoding.index ∧ ∀ {k K}, F.encoding.Keyed false (S.model.scheme.dress S.model.schemeLayout).salted ⟨S.model.schemeLayout.linkLabel, S.model.scheme.rounds S.model.schemeLayout true⟩ k K →
      P.weights.Keyed false (S.model.scheme.dress S.model.schemeLayout).salted ⟨S.model.schemeLayout.linkLabel, S.model.scheme.rounds S.model.schemeLayout true⟩ k K)
    (es : P.safeguard.index = F'.encoding.index ∧ ∀ {k K}, F'.encoding.Keyed true (S.indexScheme.dress S.guardLayout).salted ⟨S.guardLayout.linkLabel, S.indexScheme.rounds S.guardLayout true⟩ k K →
      P.safeguard.Keyed true (S.indexScheme.dress S.guardLayout).salted ⟨S.guardLayout.linkLabel, S.indexScheme.rounds S.guardLayout true⟩ k K)
    (online : ∀ tag, P.held.BatchMatches (q, tag) ((S.taggedModes front S.bareKinds id).batch (mode, tag)) out)
    (rounds : ∀ (tag : KL.Tag) (sealed : Bytes), tag.1.drop 32 = (sealed.drop 32).take 32 → ∀ second string a b,
      S.roundsFrom sealed second (((S.tagged front).at string).seenBoth (mode, tag) a b) = (P.onlineBatch q second string a b (sealed.drop 32)).toRounds (out second))
    (take : ∀ h tag sealed, srcCheck h (S.unseals frame (mode, tag) sealed) = some () ↔
      Check.at h ((kernelIndex S mode frame).check (P.drawString.evaluate h) (.of (tag, sealed))) = some () ∧ (IndexKey.of (tag, sealed)).tag = tag) :
    P.Outers q mode (S.taggedModes front S.bareKinds id) (S.outer frames front frame S.bareKinds id) := by
  have n := kernel_size formed mode frame
  exact outers_of (randomString := S.index.pieces) (batch := (S.taggedModes front S.bareKinds id).batch) (Y := S.outer frames front frame S.bareKinds id) (out := fun _ => out)
    ⟨index, string, online, fun _ _ => ⟨rfl, rfl, rfl⟩, fun tag _ point _ _ _ _ => rounds tag _ point .., take⟩ w s ew es (fun _ _ _ k => by rw [k.1, n]; rfl)
    (fun _ => by rw [n]; rfl) (by rw [n]; rfl) (by rw [n]; rfl)
end Proofs.Iop
