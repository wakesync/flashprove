-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootWins.lean: kits under a pinned root and any bytes fall to the games at brought files and twins. -/
import KL.PickedRootSystem
import KL.PickedBonds
noncomputable section
namespace KL.Picked.Root
open KL.Klv KL.Final KL.Bond FlashProve FlashProve.Compiler VerifiableInference Counted
open Picked.Proof
open Picked.Kits (weightsOf safeguardOf)
open scoped Classical
/-- A root beside a setup, with bytes where digests stand. -/
structure At where
  setup : Setup
  root : Bond.Root
  taken : TakesRoot setup root
  own : Final.Seal
  bytes : RootSeal
namespace Proof
theorem vouched (x : At) : let S := kernel x.setup x.root x.own x.bytes; S.passes ∧ 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 := by
  intro S; obtain ⟨k, calls, -⟩ := Bond.Root.vouched (Final.Proof.owed x.setup) x.taken
  have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces
  have : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ 2 ^ 48 := calls
  exact ⟨(k.renamed x.own.oneTime x.bytes.oneTime x.own.frame x.bytes.frame fun _ => x.bytes.batch).passes, by omega⟩
def opening (x : At) : Opening := let S := kernel x.setup x.root x.own x.bytes; let M := parts x.setup x.root x.own x.bytes; have yes := (vouched x).1
  ⟨_, M.safeguard.get rfl, M.randomString, S.indexScheme.extract, ⟨Final.Proof.opened (one := S.spun.safeguard) (Guarded.index_decodes yes) trivial, rfl⟩,
    fun _ _ => few_le (few_commit _ (small_salted (S.safe.sizes (Guarded.sides yes).2).1) rfl (Nat.zero_le _) ..) (vouched x).2⟩
end Proof
/-- A named digest opens to other rows than the extracted ones. -/
def OpensOtherRows (h : Hash) (told : List Commitment) (log : QueryLog) (x : Σ i, (Proof.opening i).Secret × (Proof.opening i).part.Randomness) : Prop :=
  let P := Proof.opening x.1; let c := (P.part.commit P.pieces x.2.1 x.2.2).evaluate (endRule.on h); c ∈ told ∧ P.part.extractor P.extract c log ≠ some x.2.1
variable {T : Keyed.Tree} (bytes : Seal T)
/-- The texts behind the kits' files and the twins'. -/
structure Texts (T : Keyed.Tree) where
  kits : Kits.Texts T.beside
  texts : Fin (T.last + 1) → Main.Sources
  statement : Fin (T.last + 1) → Option StatementLanguage.Statement
  read : ∀ kit, let setup := (T.sets kit).setup (T.under.room kit); let root := T.under.root kit
    Main.papers (texts kit) = .ok (root.papers, true) ∧ Listed.listed (root.on setup.schedules false) root.proofs ∧ hashed false (texts kit) setup.schedules root
  stated : ∀ kit, let room := T.under.room kit; let setup := (T.sets kit).setup room
    ∃ pin tokens, setup.Read pin (kits.texts kit room) (kits.statement kit room) tokens ∧ statement kit ∈ Bond.statement (kits.statement kit room) tokens setup.schedules setup.layout
/-- The root's frame says whether it holds rows alone. -/
def Seal.Alone : Prop := ∀ kit, "root: rows alone".toUTF8.toList <+: bytes.frame ↔ (T.under.root kit).alone
/-- For the plan that klo reads beside each twin, the index's frame and the batch's first bytes. klo hashes the index whole, and no step reads these bytes. -/
abbrev Plans (T : Keyed.Tree) : Type := Fin (T.last + 1) → Bytes × Bytes
variable (plans : Plans T)
/-- A kit's twin with these bytes where digests stand. -/
def Texts.bonded (texts : Texts T) (alone : bytes.Alone) (kit : Fin (T.last + 1)) : Bonded false :=
  ⟨{ texts.kits.picked bytes.kits kit (T.under.room kit) with indexFrame := (plans kit).1, batch := (plans kit).2 }, T.under.root kit, texts.texts kit, (texts.read kit).1, ⟨T.under.taken kit, (texts.read kit).2⟩, texts.statement kit, texts.stated kit,
    bytes.frame, bytes.oneTime, bytes.batch (T.twinOf kit), fun _ => alone kit, nofun, nofun⟩
/-- The test of the digests of all rooms and twins. -/
def Texts.test (texts : Texts T) (alone : bytes.Alone) : DeterministicOracleAlgorithm Bool :=
  (texts.kits.test bytes.kits).bind fun kits => ((List.finRange _).mapM fun kit => (texts.bonded bytes plans alone kit).tieOnce).bind fun tied => .done (kits && tied.all id)
theorem test_eq (texts : Texts T) (alone h) : (texts.test bytes plans alone).evaluate h = decide ((∀ kit room, (Final.Once.tie (texts.kits.picked bytes.kits kit room)).evaluate h = true) ∧ ∀ kit, (texts.bonded bytes plans alone kit).tieOnce.evaluate h = true) := by
  rw [Texts.test, through_evaluate_bind, through_evaluate_bind, evaluate_mapM, Kits.test_eq, Bool.eq_iff_iff]; simp [DeterministicOracleAlgorithm.evaluate]
theorem test_few [Lifetime] (texts : Texts T) (alone) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) : FewAlg (texts.test bytes plans alone) (4416 + 6176) Any := by
  have kits : T.last + 1 ≤ 32 := Keyed.Beside.fewKits rooms
  have one (b : Bonded false) : Few b.tieOnce 193 Any := Counted.step (Final.Proof.tie_few _) (fun _ _ => Counted.step (Bridge.Tie.onceTest_few (Final.Once.Brought.briefOf b.plan false :)) (fun _ _ => Counted.done trivial) le_rfl) (by omega)
  exact FewAlg.bind (Kits.test_few _ _ rooms) (fun _ _ => Keyed.Indexed.Proof.few_map _ ((Keyed.Indexed.Rooms.Proof.few_each (c := fun _ => 193) (fun _ => one _) _).mono (fun _ => id) (by simp; omega))) le_self_add
namespace Proof
theorem late {kinds} {rooms : Final.Rooms kinds} {bytes : rooms.Seal} (formed : rooms.FormedOnce) {h c log later m} : let y := Rooms.Proof.inRoom (rooms := rooms) m; let s := (rooms.setup y.1).sealed (bytes.at y.1)
    (rooms.outerUnder bytes).Wrong (Kits.takes bytes) (Kits.part bytes) (fun c _ => weightsOf bytes c later) (safeguardOf bytes) (fun m w => (rooms.setup m.1).ValidOutput (w.at m.1)) (fun m w s => (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) h c log m →
    s.outer.Wrong (Paths.takeBoth (s.kernel.takeOnce s.onceFrame)) s.safeguardPart (fun c _ => s.extractor c later) s.safeguardExtractor (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) h c log (Picked.Proof.moved _ y.2) := by
  have moved {files : PublicFiles} {b m} : let s := files.sealed b
      (files.outerUnder b).Wrong (files.takesUnder b) (files.partUnder b) (fun c _ => files.extractorUnder b c later) (files.safeguardExtractorUnder b) (fun _ => files.ValidOutput) (fun _ => files.IsVerdict) h c log m →
      s.outer.Wrong (Paths.takeBoth (s.kernel.takeOnce s.onceFrame)) s.safeguardPart (fun c _ => s.extractor c later) s.safeguardExtractor (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) h c log (Picked.Proof.moved b m) :=
    wrongAt _ _ _ _ _ (files.sealedKernel_eq b) ⟨.rfl, .rfl, by obtain ⟨_, _, _ | _⟩ := files <;> exact .rfl, by obtain ⟨_, _, _ | _⟩ := files <;> exact .rfl, by obtain ⟨_, _, _ | _⟩ := files <;> cases m <;> exact .rfl⟩
  obtain z | ⟨p, o, π, y⟩ := m; · exact fun k => moved k
  rintro _ _ ⟨yes, l, pass, no⟩
  refine moved ⟨yes, l, (congrArg (Check.at h <| · >>= _) (Final.Rooms.Once.Proof.batchUnder formed bytes c π)).symm.trans pass, fun ⟨w, a, g, b, k⟩ => no ?_⟩
  obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds bytes _ c.1 later).1.symm.trans a)
  obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds bytes _ c.2 log).2.symm.trans b)
  exact ⟨w, a', g, b', k⟩
theorem found {c log} {rows : T.Model} (m : rows.1.1 ∈ Bond.rowsOf (half T.papers (bytes.at T.maker)) c log) : rowsOf bytes c log = some rows := by
  have e : clip T.papers.papers.guard.shape rows.1.1 = rows.1.1 := rows.1.2
  refine Option.bind_eq_some_iff.2 ⟨_, m, (dif_pos (by rw [e]; exact rows.2)).trans (congrArg some (Subtype.ext (Subtype.ext e)))⟩
theorem paired (one : Sets.OneFrame T.beside.sets) (kit) {root own log later} : let room := T.under.room kit; let P := papers ((T.sets kit).setup room) (T.under.root kit) ((bytes.kits.1 kit).at room) (bytes.at (T.twinOf kit))
    (∃ w ∈ Bond.rowsOf P.model own later, ∃ r ∈ Bond.rowsOf P.guard root log, Equal (T.under.root kit).pairs w r) → ∀ w ∈ weightsOf (bytes.kits.1 kit) own later, ∃ r ∈ rowsOf bytes root log, T.under.Of kit r.1.1 w := by
  rintro room P ⟨x, mx, r, mr, equal⟩ w m
  let s := ((T.sets kit).setup room).sealed ((bytes.kits.1 kit).at room)
  obtain ⟨x', m', e⟩ := (reads s.schedules s.meaning s.kernel.bareKinds id).1 own later (w.at room) ((Rooms.Proof.finds (bytes.kits.1 kit) room own later).1.trans (congrArg (Option.map _) m))
  obtain rfl : x = x' := Option.mem_unique mx (cast (by computes) m')
  replace equal : Equal (T.under.root kit).pairs w.1 r := (congrArg (Equal _ · r) (e.trans (rows_clip m'))).mpr equal
  obtain ⟨all, rfl⟩ := Sets.spread one kit w
  have k := Keyed.Tree.Proof.asMaker (T := T) kit
  have same := congrArg (fun g : Half => Bond.rowsOf { g with frame := bytes.frame, bound := bytes.oneTime } root log) k.1
  replace mr : r ∈ Bond.rowsOf (half T.papers (bytes.at T.maker)) root log := .trans (by computes) (same.symm.trans (.trans (by computes) mr))
  have fits : clip T.papers.papers.guard.shape r = r := rows_clip (h := half T.papers (bytes.at T.maker)) mr
  let rows : T.Model := ⟨⟨r, fits⟩, all, k.2 ▸ all.2 kit ▸ equal⟩
  exact ⟨rows, found bytes (rows := rows) mr, ofTheRoot_ofEqual (T.under.taken kit) equal⟩
end Proof
/-- **Kits, root and twins under bytes that pass their ties fall to the games at brought files.** -/
theorem falls [Lifetime] (texts : Texts T) {seating} (run : T.Run seating) (keys standIn) {Key : Type} (key : Key → (Σ kit, (T.beside.sets kit).Places) × ℕ) (one : Sets.OneFrame T.beside.sets) (common : T.beside.Common) (formed : T.beside.FormedOnce)
    (masters : T.guards ≤ 16) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (alone : bytes.Alone) (shaped : T.under.TwinsFormed)
    (sealed : ∀ kit room, (texts.kits.picked bytes.kits kit room).files.FormedOnce ∧ ((T.beside.sets kit).setup room).Unlisted) {Ok : Hash → Prop}
    (ok : ∀ h, Ok h → (∀ kit room, (Final.Once.tie (texts.kits.picked bytes.kits kit room)).evaluate h = true) ∧ ∀ kit, (texts.bonded bytes plans alone kit).tieOnce.evaluate h = true) :
    FallsByKey (own bytes run keys standIn key) (T.relation key) (fun name => (key name).1.1) (8 + 9) 192 (2 ^ 53 + 2 ^ 47) Ok RootWins OpensOtherRows (OpensOther guard) RootWins := by
  let J := T.beside; let b := bytes.kits
  let x kit room : Final.Once.Brings := ⟨texts.kits.picked b kit room, (sealed kit room).1, Final.Once.Proof.unlistedAt (sealed kit room).2⟩
  have twinned kit : (texts.bonded bytes plans alone kit).FormedOnce := have F := shaped kit; ⟨⟨fun | false => cast (by computes) (F.1.1 false) | true => cast (by computes) (F.1.1 true), cast (by computes) F.1.2⟩, cast (by computes) F.2⟩
  let y : At := ⟨T.base, T.papers, Keyed.Tree.Proof.taken, makerSeal bytes, bytes.at T.maker⟩
  refine fallsPinned (R := rooted bytes) (Y := Kits.outers b) (Bad := TwinWins) (Bad' := WinsLate) (e := fun kit => weightsOf (b.1 kit)) (Shared.Proof.joinsAlone b one common).safeguard J.keeps (Shared.Proof.oneSafeguards b) (fun _ => rfl) (Kits.honest b formed)
    (fun h name => (Kits.index_honest b formed (Kits.roomOf key) h name (key name).1.2.2).taken) ((Kits.index_quiet b formed _ rooms).both (Kits.make_quiet b formed (Keyed.Beside.fewKits rooms))).pays (show J.guards + 1 ≤ _ by show T.guards + 1 ≤ _; omega)
    (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (Rooms.Weights.at w m.1)) (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (Rooms.Weights.at w m.1) (Rooms.Safeguard.at s m.1)) (Paired := fun kit rows w => T.under.Of kit rows.1.1 w)
    (fun name _ _ _ _ of valid right _ all => have k := Keyed.Tree.Proof.sameUnder of (all _) (key name).1.2.1; ⟨(congrFun₂ k.1 ..).mp valid, fun bits m => (congrFun (congrFun₃ k.2 ..) _).mp (right bits m)⟩)
    (fun kit root own z => (⟨texts.bonded bytes plans alone kit, twinned kit⟩, (own, root), z)) (fun h yes kit told log later root own z m passes => ?_)
    (fun kit c m => ⟨x kit (Rooms.Proof.inRoom (rooms := J.sets kit) m).1, c, Picked.Proof.moved ((b.1 kit).at _) (Rooms.Proof.inRoom (rooms := J.sets kit) m).2⟩) (fun h yes kit _ _ _ _ _ among k => ⟨⟨among, (ok h yes).1 ..⟩, Proof.late (formed kit) k⟩)
    (fun r coins => some ⟨y, ⟨r.1.1, r.1.2, trivial⟩, coins⟩) (fun h _ told log r coins m k => ⟨_, rfl, ?_⟩)
    (fun kit w (r : Picked.Proof.Coins) => some ⟨(x kit 0).1, w, r⟩) fun _ _ kit _ _ _ _ m k => ⟨_, rfl, Kits.OpensOther.among (otherGuard (x kit 0).1 k) m⟩
  · refine (em _).symm.imp (fun no => ⟨⟨m, (ok h yes).2 kit⟩, ?_, no⟩) fun k => Proof.paired bytes one kit (cast (by computes) k)
    refine .trans ?_ passes
    simp only [Bonded.bitCheckOnce, twins, twinCheck, Bond.passes, BitCheck.underRule, through_evaluate_bind, evaluate_underRule]; computes
  have e : ((Proof.opening y).part.commit (Proof.opening y).pieces ⟨r.1.1, r.1.2, trivial⟩ coins).evaluate (endRule.on h) = ((rooted bytes).commit r coins).evaluate h := (evaluate_underRule ..).symm
  unfold OpensOtherRows; dsimp only; rw [e]
  refine ⟨m, fun u => k ?_⟩
  let S := kernel y.setup y.root y.own y.bytes
  obtain ⟨_, a, v⟩ := (reads (papers y.setup y.root y.own y.bytes) (y.root.meaning y.setup.schedules false) S.bareKinds id).2 _ log _ u
  exact Proof.found bytes (a.trans (congrArg some (v.trans (rows_clip a)).symm))
end KL.Picked.Root
