-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LabelFacts
import Proofs.Goals.ExtraLabels

/-! Labels fix the verifiers. -/

set_option maxRecDepth 20000
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Labels
open Statements Proofs.Front Proofs.Core Proofs.Picked
open KL.Bridge KL.Klv KL.Final

theorem verify_head {α} {S : Encoding α} {h g l draw key C top π} (yes : (S.verify g l draw key (C, top) π).evaluate h = true) :
    34 ≤ top.length ∧ (digestOf (head S.label top)).evaluate h = C := by
  obtain ⟨r, k, e⟩ := Steps.verify_iff.1 yes
  replace k : Gives (ruledHash h) _ r := k
  unfold Encoding.checkString Reading.whole at k
  obtain ⟨⟨_, _⟩, k, z⟩ := gives_bind k
  obtain ⟨_, -, z₁⟩ := gives_bind z
  obtain ⟨⟨_, _, _, _, _⟩, _, k, z⟩ := reads_bind k
  obtain ⟨_, _, -, z₂⟩ := reads_bind z
  obtain ⟨o, _, a, k⟩ := reads_bind k
  obtain ⟨root, _, b, k⟩ := reads_bind k
  obtain ⟨_, _, -, k⟩ := reads_bind k
  obtain ⟨_, _, -, k⟩ := reads_bind k
  obtain ⟨_, _, c, k⟩ := reads_bind k
  obtain ⟨_, _, test, k⟩ := reads_bind k
  iterate 4 obtain ⟨_, _, -, k⟩ := reads_bind k
  obtain ⟨⟨_, _⟩, _, -, z₃⟩ := reads_bind k
  cases z₃; cases z₂; cases z₁
  have lo : o.length = 2 := by obtain ⟨rfl, -, n⟩ := reads_read a; exact List.length_take_of_le n
  have lr : root.length = 32 := by obtain ⟨rfl, -, n⟩ := reads_read b; exact List.length_take_of_le n
  dsimp only at e; subst e
  refine ⟨by simp; omega, ?_⟩
  rw [← ruled_head, head, List.append_assoc, List.append_assoc, List.drop_left' lo, List.take_left' lr]
  exact (reads_lift c).symm.trans (reads_guard test).2.2

theorem _root_.Proved.digestFixesLabel : delta% Statements.Goal.digestFixesLabel := by
  rintro _ _ S S' h C top top' ⟨_, _, _, _, _, a⟩ ⟨_, _, _, _, _, b⟩
  replace a := verify_head a; replace b := verify_head b
  refine or_iff_not_imp_left.2 fun no => ⟨fun e => no ?_, a.2.trans b.2.symm⟩
  exact List.append_inj_left' (FlashProve.Compiler.tagged_inj (u := 7) (by decide) e) (by simp; omega)

def view {α} (S : Encoding α) := (S.word, S.copy, S.answerLength, S.offline, S.link, S.index, S.label, S.proofLabel)

theorem of_view {α β} {S : Encoding α} {S' : Encoding β} (e : view S = view S') : (S.indexer, S.keyPasses, S.verify) = (S'.indexer, S'.keyPasses, S'.verify) := by
  cases S; cases S'; cases e; rfl

theorem format_eq {T T' : Papers} (u : KL.CommitKey.Unfed T) (v : KL.CommitKey.Unfed T') (g) (half : halfOf T g = halfOf T' g)
    (kinds : KL.Bridge.drawnKinds T.kinds (movesOf (halfOf T g)) = KL.Bridge.drawnKinds T'.kinds (movesOf (halfOf T g)))
    (spare : (bif g then T.index.spare else 0) = bif g then T'.index.spare else 0) : formatOf T g = formatOf T' g := by
  funext c
  have arrays : publicArraysOf T g (halfOf T' g).part.data = publicArraysOf T' g (halfOf T' g).part.data := by
    cases g; · rfl
    funext D s i
    unfold publicArraysOf
    cases l : List.lookup i _; · rfl
    have m : i ∈ (halfOf T' true).part.book.base := List.mem_map_of_mem (f := (·.1)) (KL.mem_of_lookup l)
    erw [v i m, u i (by rw [← half] at m; exact m)]
  rw [half] at kinds
  unfold formatOf
  dsimp only
  rw [half, arrays, spare]
  generalize halfOf T' g = H at kinds ⊢
  congr 1
  funext linking second
  congr 1
  refine Setup.scheduleOf_congr fun _ _ _ _ => Setup.matricesFor_congr kinds (List.mem_map_of_mem ?_)
  cases linking <;> cases second <;> cases H.links <;> simp [Option.getD] <;> split <;> simp [*]

variable {pp pp' : SeparatedParameters flashProveChecker flashProveTranslator} {i i' : ℕ} (a : At pp i) (b : At pp' i')

abbrev At.V := a.c.verifierDescription
abbrev At.P := a.V.iopWith pp.separators
abbrev At.T := a.picked.files.schedules

theorem At.interp : pp.translated = interp pp.description a.V pp.separators := a.chosen.interpret _

theorem picked_format (y : Picked) (c) : (Iop.reformed (formatOf y.setup.schedules false c) y.frame y.oneTime (y.onceFrames.map Prod.fst)).loose = (formatOf y.files.schedules false ⊤).loose ∧
    (Iop.reformed (formatOf y.setup.schedules true c) y.safeguardFrame y.safeguardOneTime (y.onceFrames.map Prod.snd)).loose = (formatOf y.files.schedules true ⊤).loose := by
  have m {α} (o : Option α) (f : Bytes) (n : Option (Bytes × Bytes)) (π : Bytes × Bytes → Bytes) : (o.map fun _ => f).map ((n.map π).getD ·) = o.map fun _ => n.elim f π := by
    cases o <;> cases n <;> rfl
  constructor <;> simp only [formatOf, Iop.reformed, CommitmentFormat.loose, Option.isSome_map] <;> congr 1 <;> exact m ..

theorem At.views : view a.P.weights = view (formatOf a.T false ⊤).encoding ∧ view a.P.safeguard = view (formatOf a.T true ⊤).encoding := by
  let x := pp.separators
  have k (g c l p n) : view (Iop.reformed (formatOf (a.V.contents 0).schedules g c) l p n).encoding = view (Iop.reformed (formatOf (a.V.contents a.c.i).schedules g c) l p n).encoding := by
    rw [a.V.formatOf_shared a.c.i]
  have loose (F : CommitmentFormat) : view F.encoding = view F.loose.encoding := rfl
  constructor
  · refine .trans (congrArg view (Iop.reformed_encoding (a.V.parameters 0).weights x.label x.proofLabel (x.commitIndexLabels.map Prod.fst)).symm) ((k false ..).trans ((loose _).trans ?_))
    exact (congrArg (fun F : CommitmentFormat => view F.encoding) (picked_format a.picked _).1).trans (loose _).symm
  · refine .trans (congrArg view (Iop.reformed_encoding (a.V.parameters 0).safeguard x.label' x.proofLabel' (x.commitIndexLabels.map Prod.snd)).symm) ((k true ..).trans ((loose _).trans ?_))
    exact (congrArg (fun F : CommitmentFormat => view F.encoding) (picked_format a.picked _).2).trans (loose _).symm

theorem At.index {I} (m : I ∈ a.P.indices[i]?) : ∃ q, I = Iop.kernelIndex (Variant.setup a.c).kernel q a.T.indexFrame := by
  let p : a.V.iop.BatchLayout := ⟨a.c.i, (a.V.placeEquiv _).symm (KL.Final.Proof.facts (a.V.rooms.setup _)).2.1.some⟩
  have k : a.P.indices[(a.c.i : ℕ)]? = some (Iop.kernelIndex _ _ (pp.separators.indexLabel a.c.i)) := Framing.index_framed (files := a.V) pp.separators p
  rw [a.is] at k
  exact ⟨_, Option.some.inj (m.symm.trans k)⟩

theorem At.once {I} (m : I ∈ [a.P.weights.index, a.P.safeguard.index].reduceOption) : ∃ g, (Variant.setup a.c).kernel.hasIndex g ∧ (Tie.halfAt a.T g).part.near.isSome ∧
    I = Iop.onceIndex (KL.Guarded.stack (Variant.setup a.c).kernel g) (Tie.halfAt a.T g).indexFrame := by
  have one (s : KL.Final.Setup) g : s.kernel.hasIndex g = (bif g then s.schedules.guard else s.schedules.model).part.near.isSome := by obtain ⟨⟨_, _, _ | _⟩, _, _⟩ := s <;> cases g <;> rfl
  have fr g := (Once.Proof.setupSpeaks (Variant.setup a.c) g).2
  obtain m | m := List.mem_pair.1 (List.reduceOption_mem_iff.1 m) <;> obtain ⟨J, e, rfl⟩ := Option.map_eq_some_iff.1 m.symm
  · obtain ⟨has, e⟩ := Option.ite_none_right_eq_some.1 ((a.V.commitIndex_eq a.c.i false).symm.trans e)
    cases e; refine ⟨false, has, (one _ false).symm.trans has, congrArg (Iop.onceIndex _) ?_⟩
    show Option.getD _ ((Variant.setup a.c).onceFrame false) = Option.elim pp.separators.commitIndexLabels _ _
    rw [fr]; cases pp.separators.commitIndexLabels <;> rfl
  · obtain ⟨has, e⟩ := Option.ite_none_right_eq_some.1 ((a.V.commitIndex_eq a.c.i true).symm.trans e)
    cases e; refine ⟨true, has, (one _ true).symm.trans has, congrArg (Iop.onceIndex _) ?_⟩
    show Option.getD _ ((Variant.setup a.c).onceFrame true) = Option.elim pp.separators.commitIndexLabels _ _
    rw [fr]; cases pp.separators.commitIndexLabels <;> rfl

/-- What the verifier of a request reads, as a protocol. -/
def bareOf (x : List Bytes × (Bytes × Bytes) × OracleFormat × OracleFormat × Option PublicIndex × ℕ × ℕ × (List Token → Prop)) {O : Type}
    (y : (Bool → List Bytes → Bytes → Bytes → Bytes → Verifier O) × (Bool → O → ℕ → Bytes → List Token → List Token → Prop) × (Bool → O → ℕ → Bytes → Option ℕ)) : HolographicProtocol :=
  let S (f : OracleFormat) : Encoding Empty := ⟨f, f, Unit, fun _ => nofun, 0, fun _ => nofun, fun _ _ _ _ _ => .reject, fun _ _ _ _ _ => .reject, none, [], []⟩
  { Weights := Empty, Safeguard := Empty, BatchLayout := Unit, BatchResult := O, weights := S x.2.2.1, safeguard := S x.2.2.2.1, nextToken := nofun, WellFormed _ _ := False, ValidOutput := nofun
    randomString := x.1, indices := x.2.2.2.2.1.toList, maxBatchSize _ := x.2.2.2.2.2.2.1, describe _ := x.2.1, Admitted _ _ := False, Allows _ := x.2.2.2.2.2.2.2, bits := nofun, bitsAt := nofun
    indexOf _ := 0, onlineBatch _ := y.1, maskLength _ := x.2.2.2.2.2.1, acceptsSlot _ := y.2.1, readBits _ := y.2.2 }

theorem as_bare (P : HolographicProtocol) (p) : let Q := bareOf (P.randomString, P.describe p, P.weights.copy, P.safeguard.copy, P.index p, P.maskLength p, P.maxBatchSize p, P.Allows p) (P.onlineBatch p, P.acceptsSlot p, P.readBits p)
    P.keyPasses p = Q.keyPasses () ∧ P.verifyRequest p = Q.verifyRequest () := by
  intro Q
  have e : Q.index () = P.index p := by show (P.index p).toList[0]? = _; cases P.index p <;> rfl
  unfold HolographicProtocol.keyPasses HolographicProtocol.verifyRequest HolographicProtocol.checkBatchString
  rw [e]; exact ⟨rfl, rfl⟩

theorem request_congr {P P' : HolographicProtocol} {p p'} (o : P.BatchResult = P'.BatchResult)
    (e : (P.randomString, P.describe p, P.weights.copy, P.safeguard.copy, P.index p, P.maskLength p, P.maxBatchSize p, P.Allows p) =
      (P'.randomString, P'.describe p', P'.weights.copy, P'.safeguard.copy, P'.index p', P'.maskLength p', P'.maxBatchSize p', P'.Allows p'))
    (k : (P.onlineBatch p, P.acceptsSlot p, P.readBits p) ≍ (P'.onlineBatch p', P'.acceptsSlot p', P'.readBits p')) :
    P.keyPasses p = P'.keyPasses p' ∧ P.verifyRequest p = P'.verifyRequest p' := by
  rw [(as_bare P p).1, (as_bare P p).2, (as_bare P' p').1, (as_bare P' p').2, e]
  generalize (P.onlineBatch p, P.acceptsSlot p, P.readBits p) = x, (P'.onlineBatch p', P'.acceptsSlot p', P'.readBits p') = y at *
  generalize P.BatchResult = A, P'.BatchResult = B at *
  cases o; cases k; exact ⟨rfl, rfl⟩

theorem readers_congr {Φ Φ' : Parameters} {p p'}
    (e : (Φ.batch, Φ.arrays p, Φ.weights.rows + Φ.weights.spareRows, Φ.safeguard.rows + Φ.safeguard.spareRows, Φ.index.isSome, Φ.unveilArrays, Φ.clientArrays p, Φ.bitsArrays p, Φ.bitsBound, Φ.maskShape) =
      (Φ'.batch, Φ'.arrays p', Φ'.weights.rows + Φ'.weights.spareRows, Φ'.safeguard.rows + Φ'.safeguard.spareRows, Φ'.index.isSome, Φ'.unveilArrays, Φ'.clientArrays p', Φ'.bitsArrays p', Φ'.bitsBound, Φ'.maskShape)) :
    (Φ.verifier p, Φ.acceptsSlot p, Φ.readBits p) = (Φ'.verifier p', Φ'.acceptsSlot p', Φ'.readBits p') := by
  unfold Parameters.verifier Parameters.acceptsSlot Parameters.readBits Parameters.Reads Parameters.withOwn Parameters.start Parameters.arraysAt
  dsimp only
  generalize Φ.batch = x0, Φ.arrays p = x1, Φ.weights.rows + Φ.weights.spareRows = x2, Φ.safeguard.rows + Φ.safeguard.spareRows = x3, Φ.index.isSome = x4, Φ.unveilArrays = x5, Φ.clientArrays p = x6, Φ.bitsArrays p = x7, Φ.bitsBound = x8, Φ.maskShape = x9 at *
  cases e; rfl

theorem arrays_congr {T T' : Papers} (index : T'.index = T.index) (kinds : kindsOf T = kindsOf T') : publicArraysOf T = publicArraysOf T' := by
  funext u shapes D s n
  unfold publicArraysOf
  rw [index]
  refine congrArg _ (funext fun shape => ?_)
  cases u; · rfl
  cases f : T.index.made.lookup n; · rfl
  rename_i q; obtain ⟨run, kind⟩ := q
  rw [kindsOf, kindsOf, index, List.map_inj_left] at kinds
  have := kinds _ (KL.mem_of_lookup f)
  cases kind
  case matrix =>
    simp only [Prod.mk.injEq] at this
    simp only [drawnArray, matricesOf, this.1, this.2]
  all_goals rfl

/-- Files that differ only where a batch reads alike. -/
theorem batch_congr {F : KL.Final.Setup} {F' : PublicFiles} {N N'} (e : F'.schedules = { F.schedules with
      model := F'.schedules.model, guard := F'.schedules.guard, certs := F'.schedules.certs, kinds := F'.schedules.kinds, describe := F'.schedules.describe, states := F'.schedules.states, indexFrame := F'.schedules.indexFrame })
    (shared : F'.shared = F.shared) (sizes : ∀ g, let f (T : Papers) := ((Tie.halfAt T g).code, (Tie.halfAt T g).rows, (Tie.halfAt T g).tail); f F.schedules = f F'.schedules)
    (drawn : KL.Bridge.drawnKinds F.schedules.kinds (programsOf F.schedules 2) = KL.Bridge.drawnKinds F'.schedules.kinds (programsOf F'.schedules 2)) (kinds : kindsOf F.schedules = kindsOf F'.schedules)
    (p p') (same : ((parametersOf F N).describe p).2 = ((parametersOf F' N').describe p').2) : let Φ := parametersOf F N; let Φ' := parametersOf F' N'
    batchShapeOf F.schedules F.shared = batchShapeOf F'.schedules F'.shared ∧ (Φ.maskShape, Φ.slots, Φ.Allows) = (Φ'.maskShape, Φ'.slots, Φ'.Allows) ∧
      (Φ.verifier p, Φ.acceptsSlot p, Φ.readBits p) = (Φ'.verifier p', Φ'.acceptsSlot p', Φ'.readBits p') := by
  have arrays := arrays_congr (congrArg (·.index) e) kinds
  obtain ⟨⟨T', _, _, _, _⟩, _, _⟩ := F'
  dsimp only at e shared sizes drawn arrays
  have s := sizes false; have s' := sizes true
  simp only [Tie.halfAt, Prod.mk.injEq, if_true, Bool.false_eq_true, if_false] at s s'
  cases T'; cases e; subst shared
  cases PlacementEq.bytes_injective (S := F) same
  refine ⟨rfl, rfl, readers_congr (Prod.ext (funext fun second => ?_) (Prod.ext (congrFun₃ arrays _ _ _) (Prod.ext (congrArg (· - 0 + 0) s.2.1) (Prod.ext (congrArg (· - _ + _) s'.2.1) rfl))))⟩
  dsimp only at s s'
  simp only [parametersOf, Script.batchStart, Script.start, Script.secretIn, s, s']
  refine Setup.scheduleOf_congr fun _ _ _ _ => Setup.matricesFor_congr drawn ?_
  show _ ∈ F.schedules.moves.1 :: F.schedules.moves.2.toList
  rcases F.schedules.moves with ⟨_, _ | _⟩ <;> cases second <;> simp

variable {a b} {H : HashCore.Game.Log} (inj : Inj H) (u : Holds a.picked H) (v : Holds b.picked H)
include inj u v

theorem reading_eq (g) (e : (Tie.halfAt a.T g).frame = (Tie.halfAt b.T g).frame) : readingOf a.V a.c.i g = readingOf b.V b.c.i g := by
  have := Tie.Names.only inj (u.known (some (g, none))).2 (show Tie.Names H (reading b.T _ g) _ by rw [e]; exact (v.known (some (g, none))).2)
  cases g <;> exact this

theorem formats (g) (e : (Tie.halfAt a.T g).frame = (Tie.halfAt b.T g).frame) (e' : (Tie.halfAt a.T g).bound = (Tie.halfAt b.T g).bound) : formatOf a.T g = formatOf b.T g := by
  have k := Proof.oneHalf inj (i := Proof.sourced a.picked) (j := Proof.sourced b.picked) (g := g) (l := false) (u.known _) (v.known _) (congrArg₂ (· ++ ·) e' e)
  refine format_eq (T := a.T) (T' := b.T) (Proof.unfed (Variant.setup a.c) :) (Proof.unfed (Variant.setup b.c) :) g (by cases g <;> exact k.1) (by cases g <;> exact k.2) ?_
  cases g; · rfl
  exact (asked_inj (Layout.bytes_apart (reading_eq inj u v true e)).2).2

theorem indices (e : a.T.indexFrame = b.T.indexFrame) : a.P.randomString = b.P.randomString ∧
    ∀ q q', Iop.kernelIndex (Variant.setup a.c).kernel q a.T.indexFrame = Iop.kernelIndex (Variant.setup b.c).kernel q' b.T.indexFrame := by
  have k := deep_only inj u.deep v.deep e
  obtain ⟨labels, rows⟩ := PublicFiles.sameIndex (.of (Variant.setup a.c).accepted (a.V.formed _).1 (a.V.formed _).2.1) (.of (Variant.setup b.c).accepted (b.V.formed _).1 (b.V.formed _).2.1) k.1 k.2
  have point (F : PublicFiles) : F.kernel.pt = KL.Word.point := by obtain ⟨_, _, _ | _⟩ := F <;> rfl
  exact ⟨(a.V.randomString_shared a.c.i).symm.trans (.trans (congrArg (List.flatMap _) labels) (b.V.randomString_shared b.c.i)),
    fun _ _ => kernelIndex_congr (Prod.mk.inj rows.1).1 (fun s => rows.2 s _ _) ((point _).trans (point _).symm) e⟩

theorem onces {g g'} (has : (Variant.setup a.c).kernel.hasIndex g ∧ (Variant.setup b.c).kernel.hasIndex g') (near : (Tie.halfAt a.T g).part.near.isSome ∧ (Tie.halfAt b.T g').part.near.isSome)
    (e : (Tie.halfAt a.T g).indexFrame = (Tie.halfAt b.T g').indexFrame) : Iop.onceIndex (KL.Guarded.stack (Variant.setup a.c).kernel g) = Iop.onceIndex (KL.Guarded.stack (Variant.setup b.c).kernel g') := by
  have s := sees_only inj (u.sees g) (v.sees g') near e
  have x := (Once.Proof.setupSpeaks (Variant.setup a.c) g).1; have y := (Once.Proof.setupSpeaks (Variant.setup b.c) g').1
  have k := once_same ⟨x.accepts, y.accepts⟩ ⟨(a.V.formedOnce _).2.1.1 _ has.1, (b.V.formedOnce _).2.1.1 _ has.2⟩ ⟨x.same.1, y.same.1⟩ ⟨x.same.2.1, y.same.2.1⟩ ⟨x.same.2.2, y.same.2.2⟩
    (by cases g <;> cases g' <;> exact s.1) fun _ => by cases g <;> cases g' <;> exact s.2
  funext f; simp only [Iop.onceIndex, KL.System.onceWord, KL.System.onceAnswers, KL.domLeaf, k.2.1, k.2.2, x.points, y.points]

theorem described (e : a.T.describe = b.T.describe) : let T := (Variant.setup a.c).schedules; let T' := (Variant.setup b.c).schedules
    T' = { T with model := T'.model, guard := T'.guard, certs := T'.certs, kinds := T'.kinds, describe := T'.describe, states := T'.states, indexFrame := T'.indexFrame } ∧
    KL.Bridge.drawnKinds T.kinds (programsOf T 2) = KL.Bridge.drawnKinds T'.kinds (programsOf T' 2) ∧ a.T.states = b.T.states ∧ a.T.indexFrame = b.T.indexFrame ∧
    a.T.pair.codeAt true = b.T.pair.codeAt true ∧ a.T.pair.guard.codeAt true = b.T.pair.guard.codeAt true := by
  have k := (u.known none).2.1.only inj (v.known none).2.1 e
  have x := Proof.taken a.picked; have y := Proof.taken b.picked
  have c := (x.2.2.symm.trans (by simp only [copyCodes, k.1 _ (.head _), k.1 _ (.tail _ (.tail _ (.head _)))])).trans y.2.2
  exact ⟨batch_eq x.1 y.1 k.1 k.2.2.1, k.2.1, (List.cons.inj k.2.2.2).1, (List.cons.inj (List.cons.inj k.2.2.2).2).1, Option.some.inj (Prod.mk.inj c).1, Option.some.inj (Prod.mk.inj c).2⟩

theorem batches (q q') (e : a.P.describe ⟨a.c.i, q⟩ = b.P.describe ⟨b.c.i, q'⟩) (w : a.T.model.frame = b.T.model.frame) (w' : a.T.guard.frame = b.T.guard.frame) :
    pp.shapes.shape i = pp'.shapes.shape i' ∧ a.P.keyPasses ⟨a.c.i, q⟩ = b.P.keyPasses ⟨b.c.i, q'⟩ ∧ a.P.verifyRequest ⟨a.c.i, q⟩ = b.P.verifyRequest ⟨b.c.i, q'⟩ := by
  have first : pp.separators.batchLabel a.c.i = pp'.separators.batchLabel b.c.i := congrArg Prod.fst e
  rw [a.is, b.is] at first
  obtain ⟨papers, drawn, -, frame, code, code'⟩ := described inj u v first
  have sizes g : _ = _ := Tie.Laid.only inj ((u.known none).2.2.1 g) ((v.known none).2.2.1 g) (by cases g; exacts [w, w'])
  have head := (u.known none).2.2.2.only inj (v.known none).2.2.2 frame
  have shared : (Variant.setup b.c).shared = (Variant.setup a.c).shared := (Variant.reads b.c).kind.trans ((congrArg (!·.lists.isEmpty) papers).trans (Variant.reads a.c).kind.symm)
  obtain ⟨shape, rest, readers⟩ := batch_congr (F := Variant.setup a.c) (F' := (Variant.setup b.c).toPublicFiles) papers shared (fun g => by have := sizes g; cases g <;> exact this) drawn (congrArg (·.1.2.2) head) q q' (Prod.mk.inj e).2
  obtain ⟨string, index⟩ := indices inj u v frame
  simp only [Prod.mk.injEq] at rest
  have spare : a.T.index.spare = b.T.index.spare := (congrArg (·.index.spare) papers).symm
  refine ⟨?_, request_congr rfl (Prod.ext string (Prod.ext e (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (congrArg (fun l : List ℕ => 16 * (l.map (· + 1)).prod) rest.1) (Prod.ext rest.2.1 rest.2.2))))))) (heq_of_eq readers)⟩
  · refine (congrArg _ a.is).symm.trans (.trans ?_ (congrArg _ b.is))
    rw [a.tells.parameters, b.tells.parameters]
    simp only [parOf, parFrom, Fin.ofNat_val_eq_self]; exact shape
  · refine (congrArg (·.2.1) a.views.1).trans (.trans ?_ (congrArg (·.2.1) b.views.1).symm)
    exact congrArg₂ (fun n r => (⟨n, 16 * (r - 0 + 0), .salted 2⟩ : OracleFormat)) (congrArg (·.n) code) (congrArg (·.2.1) (sizes false))
  · refine (congrArg (·.2.1) a.views.2).trans (.trans ?_ (congrArg (·.2.1) b.views.2).symm)
    exact (congr (congrArg₂ (fun n r s => (⟨n, 16 * (r - s + s), .salted 2⟩ : OracleFormat)) (congrArg (·.n) code') (congrArg (·.2.1) (sizes true))) spare :)
  · refine (Framing.index_framed ..).trans (.trans (congrArg some ?_) (Framing.index_framed ..).symm)
    dsimp only; rw [a.is, b.is]; exact index ..

omit inj u v in
theorem _root_.Proved.separatorsFixVerifiers : delta% Statements.Goal.separatorsFixVerifiers := by
  intro pp pp' i i'
  refine ⟨few pp i, ?_, fun h pass => ?_⟩
  · obtain ⟨V, c, -⟩ := Core.reads pp
    rw [show pp.iop = V.iopWith pp.separators from congrArg (·.iop) (c.interpret _)]
    exact ⟨fun _ _ s r => ⟨fun _ => r s, fun _ _ => rfl⟩, fun _ _ s r => ⟨fun _ => r s, fun _ _ => rfl⟩⟩
  obtain ⟨a, b, H, inj, u, v⟩ := both pass
  rw [show pp.iop = a.P from congrArg (·.iop) a.interp, show pp'.iop = b.P from congrArg (·.iop) b.interp]
  have l := (u.known none).1; simp only [List.range, List.range.loop, List.map_cons, List.cons.injEq] at l
  refine ⟨⟨l.1, l.2.1, fun p e => ?_⟩, ⟨fun e e' => of_view ?_, fun e e' => of_view ?_⟩, ⟨fun I m I' m' e => ?_, fun I m => ⟨fun I' m' e => ?_, fun I' m' => ?_⟩⟩, ?_⟩
  · exact (congrArg (pp.separators.batchLabel · |>.length) e).trans l.2.2.1
  · rw [a.views.1, b.views.1, formats inj u v false e e']
  · rw [a.views.2, b.views.2, formats inj u v true e e']
  · obtain ⟨_, rfl⟩ := a.index m; obtain ⟨_, rfl⟩ := b.index m'
    exact ⟨(indices inj u v e).2 .., (indices inj u v e).1⟩
  · obtain ⟨g, x, y, rfl⟩ := a.once m; obtain ⟨g', x', y', rfl⟩ := b.once m'
    exact congr (onces inj u v ⟨x, x'⟩ ⟨y, y'⟩ e) e
  · obtain ⟨g, -, y, rfl⟩ := a.once m; obtain ⟨_, rfl⟩ := b.index m'
    exact sees_apart inj (u.sees g) y v.deep
  · rintro ⟨j, q⟩ ⟨j', q'⟩ e e'
    obtain rfl : a.c.i = j := Fin.ext (a.is.trans e.symm)
    obtain rfl : b.c.i = j' := Fin.ext (b.is.trans e'.symm)
    exact batches inj u v q q'

end Proofs.Extra.Labels
