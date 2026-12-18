-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexCompile.lean: what the compiler keeps with the string and the index. -/
import KL.IndexSound
import KL.GuardModes
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {round total : ℚ≥0}
theorem Index.length_pieces (I : Index) : I.pieces.length = I.counts.sum := by simp [pieces, counts, List.length_flatMap]
theorem Index.pieces_ok {I : Index} (h : I.named) : I.pieces.length = I.counts.sum ∧ I.pieces.Nodup ∧ ∀ piece ∈ I.pieces, piece.length ≤ 62 := by
  obtain ⟨apart, few, short⟩ := of_decide_eq_true h
  refine ⟨I.length_pieces, List.nodup_flatMap.2 ⟨fun q m => List.Nodup.map_on (fun i a j b e => ?_) List.nodup_range, (List.pairwise_map.1 apart).imp fun ne x a b => ne ?_⟩,
    List.forall_mem_flatMap.2 fun q m => List.forall_mem_map.2 fun _ _ => by have := short q m; rw [List.length_append, littleEndian_length]; omega⟩
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := (·.2)) m) |>.trans few
    have e := congrArg number (List.append_cancel_left e)
    rw [List.mem_range] at a b
    rwa [CodeToy.number_littleEndian, CodeToy.number_littleEndian, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 a
    obtain ⟨_, -, e⟩ := List.mem_map.1 b
    exact (List.append_inj_left' e (by simp only [littleEndian_length])).symm
theorem few_commit {A : Type} (part : Committed ℕ A) (small : Small 35 part.anchor.2) (two : part.anchor.2.fours = false) (files : part.publicFiles.length ≤ 2) (pieces secret drawn) :
    Counted.Few (part.commit pieces secret drawn) (41 * part.anchor.2.leaves + 46 + pieces.length) Any :=
  Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => Counted.step (root_few small two _) (fun _ _ => Counted.step (few_point _ _) (fun _ _ =>
    Counted.step (root_few (small_seal _ _) rfl _) (fun _ _ => Counted.step (few_files _ files) (fun _ _ => few_le (few_digest _) (by simp only [Committed.sealShape]; omega))
      (by simp only [Committed.sealShape]; omega)) (by simp only [Committed.sealShape]; omega)) (by omega)) (by omega)) (by omega)

namespace Guarded
variable {S : Guarded p} (T : ServiceTypes) (proof : T.Package → ProofFiles) (mode : S.Mode)
noncomputable abbrev spunAt (S : Guarded p) (T proof mode) := Iop.FamilyLayout.at (T := S.kinds T proof) S.strings S.spun mode
noncomputable abbrev relinked (S : Guarded p) (T proof mode) := Iop.Family.linked (T := S.kinds T proof) S.strings S.spun mode
theorem pieces_ok (yes : S.passes) : S.index.pieces.length = S.index.counts.sum ∧ S.index.pieces.Nodup ∧ ∀ piece ∈ S.index.pieces, piece.length ≤ 62 :=
  Index.pieces_ok (of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).1
theorem index_proof (l s b point answer) : S.indexScheme.proof l s b point answer = (S.at s).safe.proofOnce (S.safe.tie l b) point answer := by cases l <;> rfl
theorem index_few (l s o t roots) (small : ∀ e ∈ roots, Small 35 e.2.1) : Counted.Few ((S.indexScheme.rounds S.guardLayout l s o).run t roots) (47 + queriesOf (S.safe.tie l · |>.moves)) Any :=
  few_query small fun _ _ => by
    dsimp only
    rw [index_proof]
    exact ((verifier_costs ..).mono (le_queriesOf (S.safe.tie l · |>.moves) _)).few small
theorem Vouched.regular (c : S.Vouched round total) : (S.spoken T proof mode).Regular (S.spunAt T proof mode) S.odds ⟨up round, up total, up strung⟩ :=
  have g (l s o) : (S.indexScheme.rounds S.guardLayout l s o).Regular (up round) (S.guardLayout.credit S.chances.safeguard l o) 0 0 := by
    refine ⟨List.nodup_singleton _, fun found => ?_⟩
    rw [if_neg Bool.false_ne_true]
    dsimp only
    rw [index_proof, (S.credits l o).2.1]
    exact (verifier_costs ..).regular (S.safe.low _ _) ((Pair.bounded_round c.count.1).2.1 true _ _)
  have r₀ := S.regular T proof mode c.count.1; have g₀ := r₀.safeguard _ rfl
  { pieces := pieces_ok c.passes, string := up_mono c.count.2, model := r₀.model, sample := r₀.sample, total := r₀.total, words := r₀.words, label := r₀.label, labels := r₀.labels
    safeguard := by
      rintro _ ⟨⟩
      refine ⟨⟨g₀.sealName.1, fun l s _ _ _ => ?_⟩, g₀.cells, fun l => ?_⟩
      · erw [index_proof]; exact verifier_avoids _ _ _ _ _ _ _ ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩
      cases l
      · refine ⟨trivial, trivial, fun s o => ?_, (g₀.rounds false).2.2.2⟩
        show (ite _ _ _ : Rounds _ _).Regular _ _ _ _
        split
        exacts [g false s o, trivial]
      · exact ⟨trivial, trivial, g true, (g₀.rounds true).2.2.2⟩
    online := fun o => ⟨(r₀.online o).1, fun _ _ _ =>
      (verifier_costs ..).regular' (fun j => (S.work_le _ j).1.trans (by omega)) (verifier_wide ..) ((S.credits false o).2.2 ▸ (Pair.bounded_round c.count.1).2.2 _)⟩
    masks := ⟨16 * volume S.maskShape, 0, fun _ => ⟨_, List.mem_cons_self, fun _ _ _ _ => Iop.Proof.enforces_all (Name := ℕ) (fun _ => rfl) _ _ _⟩⟩ }
theorem Vouched.regularLinks (c : S.Vouched round total) : (S.spoken T proof mode).RegularLinks (S.spunAt T proof mode) S.odds (up total) :=
  have r := S.regularLinks T proof mode c.count.1; ⟨r.labels, r.sum⟩
theorem spun_sized (yes : S.passes) : ∃ n l, (S.relinked T proof mode).toProtocol.Sized n ∧ (S.relinked T proof mode).toProtocol.CheapLinks (S.relinked T proof mode).links l ∧ 2 * n + 2 * l + 12 ≤ S.calls := by
  refine ⟨158 + queriesOf (S.offline · |>.moves) + queriesOf (S.guard.offline · |>.moves) + queriesOf S.online + S.index.counts.sum, _,
    ⟨_, 47 + queriesOf (S.guard.offline · |>.moves), queriesOf S.online, 0, 35, S.model.named_cheap given _ _ _ (sides yes).1, small_salted (S.model.sizes (sides yes).1 true).1, ?_,
      fun _ _ _ _ _ _ small => ((verifier_costs ..).mono (le_queriesOf S.online _)).few' small, ?_⟩, ⟨(S.cheapLinks T proof mode yes).1, ?_⟩, by have := S.le_asks; show _ ≤ S.asks + 2 * S.index.counts.sum; omega⟩
  · rintro _ ⟨⟩
    refine ⟨⟨Nat.zero_le _, fun s o _ _ _ => ?_⟩, (Nat.clog_one_right 2).le, small_salted (S.safe.sizes (sides yes).2 true).1⟩
    show Counted.Few ((ite _ _ _ : Rounds ℕ _).run _ _) _ _
    split
    exacts [index_few false s o _ _ (S.safe.small_roots (sides yes).2 _ _), failR]
  · have := (Nat.clog_le_iff_le_pow one_lt_two).2 (show S.slots < _ from (of_decide_eq_true yes).2.1).le
    show 32 + S.index.pieces.length + (47 + queriesOf (S.offline · |>.moves)) + _ + _ + 0 + Nat.clog 2 1 + Nat.clog 2 S.slots ≤ _
    rw [Nat.clog_one_right, Index.length_pieces]
    omega
  · rintro _ ⟨⟩
    exact ⟨Nat.zero_le _, fun s o _ _ _ => few_le (index_few true s o _ _ (S.safe.small_roots (sides yes).2 _ _)) (Nat.add_le_add_right (Nat.le_add_right _ _) _)⟩
theorem spun_client (yes : S.passes) (textOnly com prompt output files kept) : Counted.Few ((S.relinked T proof mode).toProtocol.checkClient textOnly com prompt output files kept) S.calls Any :=
  let ⟨_, _, a, _, le⟩ := spun_sized T proof mode yes; few_le (a.client ..) (by omega)
theorem spun_linked (yes : S.passes) (textOnly com prompt output files) : ((S.relinked T proof mode).check textOnly com prompt output files).run.asExperimentStep.QueryBound S.calls :=
  let ⟨_, _, a, b, le⟩ := spun_sized T proof mode yes; FewAlg.queryBound (few_le (a.checkLinked b ..) le)

/-! ## The statements -/

variable {Secrets : Type} {Tape : S.Mode → Type} (provers : Iop.Provers (T := S.kinds T proof) S.strings Secrets Tape) (draws : Iop.Draws (S.kinds T proof) Tape)
  (nextToken : S.Mode → S.model.Weights → List Token → Option Token) (claims : ServiceClaims (S.kinds T proof))
  (other : OtherFiles (Iop.laidOut (T := S.kinds T proof) S.strings S.spun provers draws) Tape) (provider : T.Provider)
  (bitChecking : BitChecking (provers.laidOut (T := S.kinds T proof) S.strings S.spun draws) other)
/-- The compiled system at a mode, the bit-checked service, and the extractor of the safeguard, with any provers and other files. -/
noncomputable abbrev thin := (Iop.compile (T := S.kinds T proof) S.strings S.spun provers draws nextToken claims other).system provider mode
noncomputable abbrev thinBitCheck := Iop.compileBitChecked (T := S.kinds T proof) S.strings S.spun provers draws nextToken claims other bitChecking
noncomputable abbrev bareOf (S : Guarded p) (T proof) := Iop.Family.safeguardExtractor (T := S.kinds T proof) S.strings S.spun
theorem thin_bound (yes : S.passes) : BindsWith (thin T proof mode provers draws nextToken claims other provider) (S.weightsOf T proof) fun q => Compiler.collisionError (q + S.calls) :=
  have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have n := S.index.length_pieces
  Iop.compile_binds (T := S.kinds T proof) provers draws nextToken claims other provider (S.model.decodes (sides yes).1) trivial fun _ _ =>
    FewAlg.queryBound (few_le (few_commit _ (small_salted (S.model.sizes (sides yes).1).1) rfl (Nat.zero_le _) ..)
      (show 41 * S.code.n + 46 + S.index.pieces.length ≤ S.queries + S.guard.queries + 2 * S.index.counts.sum by omega))
theorem thin_binds (yes : S.passes) : Binds ((thinBitCheck T proof provers draws nextToken claims other bitChecking).commitSafeguard mode) (S.bareOf T proof) fun q => Compiler.collisionError (q + S.calls) :=
  have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces
  Iop.compile_bindsSafeguard (T := S.kinds T proof) provers draws nextToken claims other bitChecking (by
    rintro _ ⟨⟩
    exact ⟨index_decodes yes, trivial, fun _ _ => FewAlg.queryBound (few_le (few_commit _ (small_salted (S.safe.sizes (sides yes).2).1) rfl (Nat.zero_le _) ..)
      (show 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ S.queries + S.guard.queries + 2 * S.index.counts.sum by omega))⟩)
theorem bare_extracted {S S' : Guarded p} (frame : S.guardFrame = S'.guardFrame) (code : S.guard.code = S'.guard.code) (rows : S.guard.rows = S'.guard.rows) (tail : S.guard.tail = S'.guard.tail)
    (spare : S.index.spare = S'.index.spare) (pt : S.pt = S'.pt) (format : S.Shaped = S'.Shaped) (T proof x log) : (S.bareOf T proof x log).map (·.1) = (S'.bareOf T proof x log).map (·.1) := by
  have k (S : Guarded p) : (S.bareOf T proof x log).map (·.1) = let A : System p := { S.safe with Format := (S.Shaped <| clip S.bare ·) }
      (((A.scheme.dress A.schemeLayout).salted.extractor A.scheme.extract x log).map (·.1)).map (clip S.bare) := by
    show Option.map _ (Committed.extractor _ _ x log) = _
    simp only [Committed.extractor, Option.map_bind, Function.comp_def]
    refine congrArg (Option.bind _) (funext fun y => ?_)
    simp only [Iop.Scheme.extract, indexScheme, System.scheme, apply_dite (Option.map _), Option.map_some, Option.map_none]
    simp only [dite_eq_ite]
    exact @if_congr _ _ _ (_) (_) _ _ _ _ (and_congr_left' (iff_of_true (clip_clip _ _) (clip_clip _ _))) rfl rfl
  have b : S.bare = S'.bare := by simp only [Pair.bare, code, rows, tail, spare]
  rw [k, k, b, format]
  exact congrArg (Option.map (clip S'.bare)) (System.extracted (S := { S.safe with Format := (S'.Shaped <| clip S'.bare ·) }) (S' := { S'.safe with Format := (S'.Shaped <| clip S'.bare ·) }) frame code rows tail pt rfl x log)
variable (c : S.Vouched round total) {variants : List Token → List (List Token)} {n : ℕ}
local notation "odds" => Errors.mk (up round) (up total) (up strung)
include c
theorem Vouched.sound (textOnly) : SoundForWith (thin T proof mode provers draws nextToken claims other provider) (S.weightsOf T proof) (fun w => S.claim mode w.1) (Errors.compiled odds S.calls) ∧
    VerdictsSound (((thinBitCheck T proof provers draws nextToken claims other bitChecking).bitCheck mode textOnly).trying ([·])) (S.weightsOf T proof) (S.bareOf T proof)
      (fun w s => S.IsRight mode w.1 s.1) (Errors.compiled odds (S.calls + 69)) :=
  let ⟨a⟩ := c.replies T proof mode; let ⟨b⟩ := c.verdicts T proof mode textOnly
  ⟨Iop.compile_sound (T := S.kinds T proof) provers draws nextToken claims other provider a (c.regular T proof mode) fun _ _ _ _ =>
    FewAlg.queryBound (Q := Any) (FewAlg.bind (spun_client T proof mode c.passes ..) (fun _ _ => trivial) le_rfl),
  Iop.compile_verdicts (T := S.kinds T proof) provers draws nextToken claims other bitChecking b (c.regular T proof mode) (fun _ _ _ _ =>
    FewAlg.queryBound (Q := Any) (FewAlg.bind (spun_client T proof mode c.passes ..) (fun _ _ => trivial) le_rfl)) _ 1 (fun _ => le_rfl) fun _ _ _ _ _ _ m h => List.mem_singleton.1 m ▸ h⟩
theorem Vouched.linkedVerdicts (textOnly) : VerdictsSound ((Iop.Family.bitCheckWithLinks (T := S.kinds T proof) S.strings S.spun mode textOnly).trying ([·]))
    (S.weightsOf T proof) (S.bareOf T proof) (fun w s => S.IsRight mode w.1 s.1) (Errors.compiled odds (S.calls + 69)) :=
  let ⟨b⟩ := c.verdicts T proof mode textOnly
  Iop.compile_verdictsWithLinks (T := S.kinds T proof) rfl b (c.regular T proof mode) (c.regularLinks T proof mode) (spun_linked T proof mode c.passes textOnly)
    (show S.slots < _ from (of_decide_eq_true c.passes).2.1).le _ 1 (fun _ => le_rfl) fun _ _ _ _ _ _ m h => List.mem_singleton.1 m ▸ h
end Guarded
end KL
