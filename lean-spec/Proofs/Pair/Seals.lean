-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.DeriveSound
import Proofs.Core.Keys
import Proofs.Core.Labels
import Proofs.Core.Queries
import Proofs.Core.Sound
import Proofs.Goals.Headline
import Proofs.Pair.Provider

/-! The separators that the indexer makes pass, are the published ones under BLAKE2b, and follow the commit parts. -/

set_option maxRecDepth 20000
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Pair.Seals
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Picked Proofs.Framing Proofs.Steps
open KL.Bridge KL.Klv KL.Final

theorem run_src {α} : ∀ a : VerifiableInference.DeterministicOracleAlgorithm α, (makeSeparators.run a).toSrc = a
  | .done _ => rfl
  | .query i n => congrArg (VerifiableInference.DeterministicOracleAlgorithm.query i) (funext fun x => run_src (n x))

variable {V : ParsedVerifierDescription} {version data} {raw : Fin (V.last + 1) → RawVerifierDescription}

def own (V : ParsedVerifierDescription) : Bytes × Bytes := ((V.contents 0).schedules.model.indexFrame, (V.contents 0).schedules.guard.indexFrame)
def filled (V : ParsedVerifierDescription) (x : DomainSeparators) : DomainSeparators := { x with commitIndexLabels := some (x.commitIndexLabels.getD (own V)) }
abbrev sealing (V : ParsedVerifierDescription) (raw : Fin (V.last + 1) → RawVerifierDescription) := Reseal.forRooms V.rooms (raw · |>.texts) (raw · |>.statement.getD "")

theorem make_eq (c : Chosen ⟨version, V.last, raw, data⟩ V) : makeSeparators ⟨version, V.last, raw, data⟩ = makeSeparators.run (sealing V raw) >>= fun b => pure (filled V (framingOfSeal V b)) := by
  unfold makeSeparators; rw [KL.Final.shut_cond]
  rw [show Statements.chosen _ = some V from c]
  simp only [Fin.ofNat_val_eq_self]
  rfl

theorem make_at (c : Chosen ⟨version, V.last, raw, data⟩ V) (h) : (makeSeparators ⟨version, V.last, raw, data⟩).evaluate h = filled V (framingOfSeal V ((sealing V raw).evaluate h)) := by
  rw [make_eq c, DeterministicAlgorithm.evaluate_bind, ← DeterministicAlgorithm.evaluate_toSrc (a := makeSeparators.run _), run_src]; rfl

theorem filled_iop (x) : V.iopWith (filled V x) = V.iopWith x := by
  obtain ⟨a, b, c, d, e, f, g, _ | _⟩ := x; swap; · rfl
  have k (g : Bool) (o : Option PublicIndex) (l) (e : ∀ I ∈ o, I.label = l) : (o.map fun I => { I with label := (some l).getD I.label }) = o.map fun I => { I with label := (none : Option Bytes).getD I.label } := by
    cases o; · rfl
    cases e _ rfl; rfl
  have u := k false V.iop.weights.index (own V).1 fun I m => by
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 ((V.commitIndex_eq 0 false).symm.trans m)
    cases e; exact (Once.Proof.setupSpeaks (V.rooms.setup 0) false).2
  have v := k true V.iop.safeguard.index (own V).2 fun I m => by
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 ((V.commitIndex_eq 0 true).symm.trans m)
    cases e; exact (Once.Proof.setupSpeaks (V.rooms.setup 0) true).2
  unfold ParsedVerifierDescription.iopWith filled
  simp only [HolographicProtocol.withSeparators, Option.getD_none, Option.map_some, Option.map_none] at u v ⊢
  rw [u, v]

theorem filled_check (c : Chosen ⟨version, V.last, raw, data⟩ V) (x i) : checkSeparators ⟨version, V.last, raw, data⟩ (filled V x) i = checkSeparators ⟨version, V.last, raw, data⟩ x i := by
  unfold checkSeparators; rw [KL.Final.shut_cond, KL.Final.shut_cond]
  rw [show Statements.chosen _ = some V from c]
  dsimp only
  rw [filled_iop]
  obtain ⟨_, _, _, _, _, _, _, _ | _⟩ := x; swap; · rfl
  simp only [checkHashes, filled, own, Option.getD_none, Option.map_some, Option.map_none, Option.getD_some, (V.alike _).programs.1, (V.alike _).programs.2.1]

variable (read : ∀ i, (raw i).ReadAs (V.variant i)) (said : ∀ i, (raw i).statement.isSome)
include read said
theorem reading' (i) : ∃ pin tokens, (V.rooms.setup i).Read pin (raw i).texts (some ((raw i).statement.getD "")) tokens := by
  obtain ⟨t, e⟩ := Option.isSome_iff_exists.1 (said i)
  have := (read i).1; rw [e] at this ⊢; exact ⟨_, _, this⟩

theorem seal_at (alike : readAlike ⟨version, V.last, raw, data⟩) (h i) : ((sealing V raw).evaluate h).at i = (Reseal.separators (raw i).texts (V.rooms.setup i) ((raw i).statement.getD "")).evaluate h := by
  refine Reseal.rooms_at (fun i => ?_) h i
  have k := (roomsRead read alike).same i
  have e i : some ((raw i).statement.getD "") = (raw i).statement := by have := said i; revert this; cases (raw i).statement <;> simp
  unfold Reseal.Same; simp only [e]; exact k

theorem made_ties (alike : readAlike ⟨version, V.last, raw, data⟩) (plain : ∀ i, plainIndexes (V.contents i).schedules) (h i) :
    let y := pickedOf read (framingOfSeal V ((sealing V raw).evaluate h)) i; Apart y ∧ (Once.tie y).evaluate h = true := by
  have tied := Reseal.passes (reading' read said i) (plain i) h
  rw [← seal_at read said alike] at tied
  generalize (sealing V raw).evaluate h = b at tied
  have e : pickedOf read (framingOfSeal V b) i = Reseal.picked (reading' read said i) (b.at i) := by
    have e : (raw i).statement = some ((raw i).statement.getD "") := by have := said i; revert this; cases (raw i).statement <;> simp
    simp only [pickedOf, framingOfSeal, Fin.ofNat_val_eq_self, Reseal.picked, Rooms.Seal.at]
    congr 1
  rw [e]
  exact ⟨(tied.2 (V.formedOnce i)).2.2, tied.1⟩

theorem made_own (alike : readAlike ⟨version, V.last, raw, data⟩) (plain : ∀ i, plainIndexes (V.contents i).schedules) : framingOfSeal V ((sealing V raw).evaluate FlashProve.blake2b) = ownLabels V := by
  have k i := (seal_at read said alike _ i).trans (Reseal.atBlake (reading' read said i) (plain i))
  generalize (sealing V raw).evaluate FlashProve.blake2b = b at k
  obtain ⟨_, _, _, _, _, _, _, _⟩ := b
  simp only [Rooms.Seal.at, PublicFiles.own, Seal.mk.injEq] at k
  simp only [framingOfSeal, ownLabels, DomainSeparators.mk.injEq, funext_iff, k, k 0]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩
omit read said

theorem stated {s par d} (spec : checkSpec s par d) (i) : (d.raw i).statement.isSome := by
  unfold checkSpec at spec
  simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at spec
  obtain ⟨_, -, k⟩ := spec.2.2 i (List.mem_finRange i)
  unfold tiesKey at k
  replace k := (of_decide_eq_true k).2
  revert k; cases (d.raw i).statement; exacts [nofun, fun _ => rfl]

/-- What the check gives. -/
theorem given (pp : Statements.PublicParameters flashProveChecker) : ∃ V version raw data, pp.description = ⟨version, V.last, raw, data⟩ ∧ Chosen ⟨version, V.last, raw, data⟩ V ∧
    (flashProveTranslator.shapes pp.description).variants = V.last + 1 ∧ (∀ i, (raw i).ReadAs (V.variant i)) ∧ (∀ i, (raw i).statement.isSome) ∧ readAlike ⟨version, V.last, raw, data⟩ ∧ ∀ i, plainIndexes (V.contents i).schedules := by
  obtain ⟨V, c, n⟩ := chosen_of ⟨pp, publishedSeparators pp.description⟩
  obtain ⟨F, parsed, ⟨-, spec, alike, plain⟩, -⟩ := check_gives pp.passes
  obtain ⟨s, par, ⟨version, last, raw, data⟩, passes⟩ := pp
  obtain rfl : V.last = last := c.is.1
  have read := Is.read c.is
  cases (parsed_of (files := ⟨version, V.last, raw, data⟩) read).symm.trans parsed
  exact ⟨V, version, raw, data, rfl, c, n, read, stated spec, alike, plain⟩

variable (pp : Statements.PublicParameters flashProveChecker)

theorem few : (makeSeparators pp.description).toRandomized.QueryBound (2 ^ 12) := by
  obtain ⟨V, version, raw, data, e, c, -, read, said, -⟩ := given pp
  rw [e, make_eq c]
  generalize m : makeSeparators.run (sealing V raw) = A
  have : (A >>= fun b => pure (filled V (framingOfSeal V b))).toRandomized = A.toRandomized >>= fun b => pure (filled V (framingOfSeal V b)) := by
    clear m
    induction A with
    | done => rfl
    | query i n ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
  rw [this]
  refine Keys.bound_before (Keys.bound_mono (m := 106 + (V.last + 1) * 65) ?_ (by have := V.few; omega)) fun _ => Keys.bound_pure _ _
  rw [← RandomizedAlgorithm.queryBound_toSrc, DeterministicAlgorithm.toSrc_toRandomized, ← m, run_src]
  exact (Reseal.rooms_few (reading' read said)).queryBound

theorem few_some : DB (some <$> makeSeparators pp.description) 4416 Any :=
  ((db_of (few pp)).mono (n := 4416) (by norm_num) fun _ => id).bind le_rfl fun _ _ => trivial

theorem pass (h) : (SeparatedParameters.separatorsPass (T := flashProveTranslator) ⟨pp, (makeSeparators pp.description).evaluate h⟩).evaluate h = true := by
  obtain ⟨V, version, raw, data, e, c, n, read, said, alike, plain⟩ := given pp
  unfold SeparatedParameters.separatorsPass SeparatedParameters.shapes
  dsimp only
  rw [n, e, make_at c, funext (filled_check c _)]
  exact pass_of read _ c (made_ties read said alike plain h)

theorem labelled {h x} (e : (some <$> makeSeparators pp.description).evaluate h = some x) : Labelled ⟨pp, x⟩ h := by
  obtain rfl : (makeSeparators pp.description).evaluate h = x := Option.some.inj ((DeterministicAlgorithm.evaluate_bind ..).symm.trans e)
  exact labels_pass (pass pp h)

theorem _root_.Proved.separatorsArePublished : delta% Statements.Goal.separatorsArePublished := by
  refine fun pp => ⟨few pp, pass pp, ?_⟩
  obtain ⟨V, version, raw, data, e, c, -, read, said, alike, plain⟩ := given pp
  have k x : (flashProveTranslator.translate pp.description).iop.under x = V.iopWith x := by rw [e]; exact congrArg (·.iop) (c.tools x)
  dsimp only
  rw [k, k, e, make_at c, filled_iop, Proofs.Hash.blake2bHash_eq, made_own read said alike plain, stored_eq read]

omit pp in
theorem _root_.Proofs.Pair.made_few [s : KL.Final.Intake] (pp : Statements.PublicParameters flashProveChecker) : DB (some <$> flashProveTranslator.separators pp.description) 4416 Any := by
  obtain o | rfl := s.either; swap; · exact few_some pp
  show DB (some <$> makeSeparators _) _ _; rw [makeSeparators, o]; trivial
theorem _root_.Proofs.Pair.made_pass (h x) (e : (some <$> flashProveTranslator.separators pp.description).evaluate h = some x) : Labelled ⟨pp, x⟩ h := labelled pp e

def view {α} (S : Encoding α) := (S.word, S.copy, S.answerLength, S.offline, S.link, S.index)
theorem of_view {α β} {S : Encoding α} {S' : Encoding β} (e : view S = view S') (k : CommitKey) : (S.underKey k).indexer = (S'.underKey k).indexer ∧ (S.underKey k).verify = (S'.underKey k).verify := by
  cases S; cases S'; cases e; exact ⟨rfl, rfl⟩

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

/-- A commitment's bytes, as the indexer makes them. -/
def sideOf (V : ParsedVerifierDescription) (raw : Fin (V.last + 1) → RawVerifierDescription) (g : Bool) := let F := V.rooms.setup 0
  Reseal.side (raw 0).texts F.schedules F.layout ((bif g then F.part ((raw 0).statement.getD "") else F.modelPart ((raw 0).statement.getD "")).getD "") g

theorem keys_at (h k) : let x := (filled V (framingOfSeal V ((sealing V raw).evaluate h))).commitKeys k; let a g := (sideOf V raw g).evaluate h
    x = (⟨(a false).1, (a false).2.1, (a false).2.2, k.1⟩, ⟨(a true).1, (a true).2.1, (a true).2.2, k.2⟩) := by
  have m {T : Papers} (y) : (Reseal.moved T y).getD (T.model.indexFrame, T.guard.indexFrame) = y := by unfold Reseal.moved; split <;> simp [*]
  simp only [sealing, Reseal.forRooms, Reseal.sides, FlashProve.Compiler.evaluate_bind, FlashProve.Compiler.evaluate_pure, filled, framingOfSeal, DomainSeparators.commitKeys, Option.map_some]
  erw [m]; rfl

theorem parts {V' : ParsedVerifierDescription} {version' raw' data'} (read : ∀ i, (raw i).ReadAs (V.variant i)) (read' : ∀ i, (raw' i).ReadAs (V'.variant i)) (g : Bool)
    (same : commitPartOf ⟨version, V.last, raw, data⟩ (bif g then .constraints else .model) = commitPartOf ⟨version', V'.last, raw', data'⟩ (bif g then .constraints else .model)) :
    sideOf V raw g = sideOf V' raw' g ∧ view (formatOf (V.contents 0).schedules g ⊤).encoding = view (formatOf (V'.contents 0).schedules g ⊤).encoding := by
  unfold commitPartOf at same
  rw [parsed_of (files := ⟨version, V.last, raw, data⟩) read, parsed_of (files := ⟨version', V'.last, raw', data'⟩) read'] at same
  replace same := Option.some.inj same
  have u := KL.Final.Proof.unfed (V.rooms.setup 0)
  have v := KL.Final.Proof.unfed (V'.rooms.setup 0)
  cases g <;> simp only [cond, KL.Derive.commitPart, if_true, Bool.false_eq_true, if_false, KL.Derive.CommitPart.mk.injEq, Sum.inr.injEq] at same <;> obtain ⟨a, b, c, d, e, f⟩ := same
  · refine ⟨?_, congrArg (fun f => view (f ⊤ : CommitmentFormat).encoding) (format_eq u v false b (c.trans (congrArg (KL.Bridge.drawnKinds _ <| movesOf ·) b.symm)) rfl)⟩
    exact (Reseal.side_congr false a b c d).trans (congrArg (fun t : Option String => Reseal.side _ _ _ (t.getD "") false) e)
  · refine ⟨?_, congrArg (fun f => view (f ⊤ : CommitmentFormat).encoding) (format_eq u v true b (c.trans (congrArg (KL.Bridge.drawnKinds _ <| movesOf ·) b.symm)) (congrArg (·.spare) (Proof.shaped_eq (a := V.rooms.setup 0) (b := V'.rooms.setup 0) (Option.some.inj f)).2.1 :))⟩
    exact (Reseal.side_congr true a b c d).trans (congrArg (fun t : Option String => Reseal.side _ _ _ (t.getD "") true) e)

theorem derived {G : Statements.Generator flashProveChecker} {s par pp} (e : pp ∈ G.derive s par) (g) : commitPartOf pp.description g = G.commitPart g (s.part g) par.commitment := by
  rw [Option.mem_def] at e
  unfold Statements.Generator.derive at e
  obtain ⟨⟨d, d'⟩, -, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  split at e; swap; · cases e
  obtain ⟨_, k, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  simp only [guard] at k
  split at k; swap; · cases k
  rename_i k'; exact k'.2.2 g

theorem made_keys (pp : Statements.PublicParameters flashProveChecker) {V version raw data} (e : pp.description = ⟨version, V.last, raw, data⟩) (c : Chosen ⟨version, V.last, raw, data⟩ V) :
    let A := Statements.flashProveArgument flashProveTranslator pp
    (∀ h, ∀ keys ∈ A.index.evaluate h, let a g := (sideOf V raw g).evaluate h; let k g : CommitKey := ⟨(a g).1, (a g).2.1, (a g).2.2, {}⟩
      (keys.1.1 : CommitKey) = { k false with key := ((V.iop.weights.underKey (k false)).indexer.evaluate (ruledHash h)).key } ∧
      (keys.1.2 : CommitKey) = { k true with key := ((V.iop.safeguard.underKey (k true)).indexer.evaluate (ruledHash h)).key }) ∧
    ∀ (k : CommitKey) C π h draw, (A.model.verify k C π).evaluate h = ((V.iop.weights.underKey k).verify false false draw k.key C π).evaluate h ∧
      (A.constraints.verify k C π).evaluate h = ((V.iop.safeguard.underKey k).verify true false draw k.key C π).evaluate h := by
  obtain ⟨s, par, d, passes⟩ := pp
  cases e
  have b := c.bare
  unfold Statements.flashProveArgument
  dsimp only
  generalize translate _ = I at b
  subst b
  refine ⟨fun h keys m => ?_, fun k C π h draw => ?_⟩
  · obtain ⟨x, k, a, b, rfl⟩ := made (M := SpecOnTensors.IsModel) (C := SpecOnTensors.AreConstraints) (V := SpecOnTensors.IsValid) (s.onTensors tensorReaders) m
    obtain rfl : (makeSeparators _).evaluate h = x := Option.some.inj ((DeterministicAlgorithm.evaluate_bind ..).symm.trans a)
    rw [make_at c] at b ⊢
    have z := keys_at (V := V) (raw := raw) h k.1
    generalize filled V _ = x at b z
    have own : k.1 = (((V.iop.under x).weights.indexer.evaluate (ruledHash h)).key, ((V.iop.under x).safeguard.indexer.evaluate (ruledHash h)).key) := by
      replace b : ((V.iop.under x).makeKeys >>= fun y => pure (some (y.1, fun p => ((p, y.2 p), p, (y.2 p).key)))).evaluate h = some k := b
      simp only [HolographicProtocol.makeKeys, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at b
      exact (congrArg (·.1) (Option.some.inj b)).symm
    simp only [DomainSeparators.commitKeys, Prod.mk.injEq, CommitKey.mk.injEq, and_true] at z
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := z
    simp only [keysOf, DomainSeparators.commitKeys, own, ← a1, ← a2, ← a3, ← b1, ← b2, ← b3, true_and]
  · let x : DomainSeparators := ⟨k.label, k.label, k.proofLabel, k.proofLabel, fun _ => [], fun _ => [], fun _ => [], k.indexLabel.map fun l => (l, l)⟩
    have := schemes_alone (V := V) x h false V.iop.drawString draw k.key C π
    obtain ⟨_, _, _ | _, _⟩ := k <;> exact this

theorem _root_.Proved.oneCommitKey : delta% Statements.Goal.oneCommitKey := by
  intro G s s' par par' same h x hx y hy A A' _ _ _ m _ _ _ m'
  obtain ⟨V, version, raw, data, e, c, -, read, -⟩ := given x.toPublicParameters
  obtain ⟨V', version', raw', data', e', c', -, read', -⟩ := given y.toPublicParameters
  have k := made_keys _ e c; have k' := made_keys _ e' c'
  have part (g : Bool) (p : s.part (bif g then .constraints else .model) = s'.part (bif g then .constraints else .model)) := parts read read' g (by rw [← e, ← e', derived hx, derived hy, p, same])
  refine ⟨fun p => ?_, fun p => ?_⟩
  · obtain ⟨a, b⟩ := part false p
    have v := of_view (S := V.iop.weights) (S' := V'.iop.weights) b
    exact ⟨(k.1 h _ m).1.trans (.trans (by dsimp only; rw [a, (v _).1]) (k'.1 h _ m').1.symm), fun z C π => by rw [(k.2 z C π h (pure [])).1, (k'.2 z C π h (pure [])).1, (v _).2]⟩
  · obtain ⟨a, b⟩ := part true p
    have v := of_view (S := V.iop.safeguard) (S' := V'.iop.safeguard) b
    exact ⟨(k.1 h _ m).2.trans (.trans (by dsimp only; rw [a, (v _).1]) (k'.1 h _ m').2.symm), fun z C π => by rw [(k.2 z C π h (pure [])).2, (k'.2 z C π h (pure [])).2, (v _).2]⟩

end Proofs.Pair.Seals
