-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAny.lean: soundness where the prover picks all public files, for each proof and after any queries. -/
import KL.FinalExit
import KL.AnyRoster
import KL.AnyTie
import KL.CardsSaysRooms
namespace KL.Final
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L)
open scoped ENNReal Classical
noncomputable section
/-- A setup as the program reads it from texts, with any bytes in the places that hold digests: the two frames, the first bytes of the three proofs, and what the batch's program names: its statement and its index's frame. -/
structure Picked where
  setup : Setup
  texts : Sources
  statement : Option String
  read : ∃ pin tokens, setup.Read pin texts statement tokens
  (frame safeguardFrame oneTime safeguardOneTime batch states indexFrame : Bytes)
  /-- The frames of the one-time programs' indexes, unless they stay. -/
  onceFrames : Option (Bytes × Bytes) := none
/-- The text that the safeguard's frame names: the statement's part on the safeguard. -/
def Picked.part (picked : Picked) : Option String := picked.setup.part picked.statement
/-- And the weights' frame: its part on the model. -/
def Picked.modelPart (picked : Picked) : Option String := picked.setup.modelPart picked.statement
def Picked.files (picked : Picked) : PublicFiles := let T := picked.setup.schedules
  { picked.setup.toPublicFiles with schedules := { T with
      model := { T.model with frame := picked.frame, bound := picked.oneTime, indexFrame := picked.onceFrames.elim T.model.indexFrame (·.1) }, guard := { T.guard with frame := picked.safeguardFrame, bound := picked.safeguardOneTime, indexFrame := picked.onceFrames.elim T.guard.indexFrame (·.2) }, describe := picked.batch
      states := picked.states, indexFrame := picked.indexFrame } }
theorem Picked.named (picked : Picked) : indexTied picked.setup.schedules := let ⟨_, _, r⟩ := picked.read; r.named
/-- The test of these digests, under the hash function of the game. -/
def Picked.tie (picked : Picked) : DeterministicOracleAlgorithm Bool := Tie.tie picked.texts picked.files.schedules picked.files.layout picked.part picked.statement picked.modelPart
/-- The extractors of these files. They find nothing unless the queries show the files' frame, layout and part of the statement under the commitment. -/
def Picked.weights (picked : Picked) (commitment : Commitment) (log : QueryLog) : Option picked.files.Weights :=
  if Tie.Under picked.files.schedules picked.files.layout picked.part false commitment log picked.modelPart then picked.files.extractor commitment log else none
def Picked.safeguard (picked : Picked) (commitment : Commitment) (log : QueryLog) : Option picked.files.Safeguard :=
  if Tie.Under picked.files.schedules picked.files.layout picked.part true commitment log then picked.files.safeguardExtractor commitment log else none
/-- Each proof brings its files, and any commitment to a safeguard. A reading names the files and, if this commitment is the told one, holds what the bit check reads. -/
def bitCheckOfAnyFiles : BitCheck where
  ClientFiles := Σ picked : Picked, picked.files.Proof
  Shared := Σ picked : Picked, picked.files.bitCheck.Shared
  Evidence := List Bytes
  Reading := Σ picked : Picked, Option (Option picked.files.bitCheck.Reading)
  shared files := ⟨files.1, files.1.files.bitCheck.shared files.2⟩
  slot files := files.1.files.bitCheck.slot files.2
  check commitments prompt output files := do pure ((← files.1.tie) && (← files.1.files.verify commitments.1 prompt output files.2))
  read commitments shared evidence := do
    let tied ← shared.1.tie
    let readings ← shared.1.files.bitCheck.read commitments shared.2 evidence
    pure fun slot => some ⟨shared.1, if shared.2.2.1.safeguardCommitment = commitments.2 then some (if tied then readings slot else none) else none⟩
/-- Under the files of the proof the output is valid for the extracted weights, and under the told commitment a safeguard is extracted for which the reading is right. -/
def TrueOfItsFiles (weights : ∀ picked : Picked, Option picked.files.Weights) (safeguard : ∀ picked : Picked, Option picked.files.Safeguard) (prompt output : List Token) (reading : bitCheckOfAnyFiles.Reading) : Prop :=
  ∃ w ∈ weights reading.1, reading.1.files.ValidOutput w prompt output ∧ ∀ read ∈ reading.2, ∃ s ∈ safeguard reading.1, ∀ r ∈ read, reading.1.files.IsReading w s prompt output r
def errorForAnyFiles (queries checks : ℕ) : ℝ≥0∞ :=
  queries / 2 ^ 128 + 15 * checks / 2 ^ 123 + 4 * collisionError (queries + checks * 2 ^ 49) + 1 / 2 ^ 250 + setupError

namespace Proof
theorem offRule {W S C} {A : BitCheck C} {check read variants} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right ε} (s : VerdictsSoundAdaptiveAtEach { A with check, read } variants e e' right ε)
    (same : ∀ h, endRule.on h = h → (∀ c p o π, (A.check c p o π).evaluate h = (check c p o π).evaluate h) ∧ ∀ c x y, (A.read c x y).evaluate h = (read c x y).evaluate h) :
    VerdictsSoundAdaptiveAtEach A variants e e' right fun q n => ε q n + 1 / 2 ^ 250 := fun cq pq n St com hc prover hp => by
  refine le_trans (endRule_rare.prob (fun h k => ?_) _) (add_le_add (s cq pq n St com hc prover hp) le_rfl)
  have one c x : (A.answer variants c x).evaluate h = (BitCheck.answer { A with check, read } variants c x).evaluate h := by obtain ⟨_, _, _, _⟩ := x; simp only [evaluate_answer, same h k]
  have all c (P : AdaptiveParty _ _) : (P.interact (A.answer variants c)).run h = (P.interact (BitCheck.answer { A with check, read } variants c)).run h := by
    induction P with
    | «stop» => rfl
    | query x n ih => exact ih _
    | sample b n ih => exact congrArg (PMF.bind _) (funext ih)
    | send x n ih => simp only [AdaptiveParty.interact, through_run_bind, through_run_step, one, ih]
  simp only [bind, through_run_bind, all]
theorem first {A : PublicFiles} {pin texts statement tokens} (a : A.Read pin texts statement tokens) : firstTied texts A.schedules := by simpa [Entry.hashed] using a.listed.2
theorem unfedBy {T : Papers} (g : grants T) : CommitKey.Unfed T := fun i m => List.lookup_eq_none_iff.2 fun q k => by simpa using fun e : i = q.1 => grants_unfed T g i m (e ▸ List.mem_map_of_mem k)
theorem grantsOf (setup : Setup) : grants setup.schedules := by
  obtain ⟨_, yes⟩ := Option.isSome_iff_exists.1 setup.accepted; rw [ahead_eq] at yes
  have := (before_ok yes).2.2.2.2; clear yes; revert this; obtain ⟨⟨_, _ | _, _ | _⟩, _⟩ := setup <;> exact fun this => (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 this).2).2
theorem unfed (setup : Setup) : CommitKey.Unfed setup.schedules := unfedBy (grantsOf setup)
/-- Programs as read from texts, with any meaning and any such bytes. -/
structure Sourced where
  base : PublicFiles
  texts : Sources
  meaning : Meaning
  read : papers texts = .ok (base.schedules, true) ∧ firstTied texts base.schedules ∧ base.shared = !base.schedules.lists.isEmpty
  unfed : CommitKey.Unfed base.schedules
  (frame safeguardFrame oneTime safeguardOneTime batch states indexFrame : Bytes)
  /-- The frames of the one-time programs' indexes, unless they stay. -/
  onceFrames : Option (Bytes × Bytes) := none
def Sourced.files (y : Sourced) : PublicFiles := let T := y.base.schedules
  { y.base with schedules := { T with model := { T.model with frame := y.frame, bound := y.oneTime, indexFrame := y.onceFrames.elim T.model.indexFrame (·.1) }, guard := { T.guard with frame := y.safeguardFrame, bound := y.safeguardOneTime, indexFrame := y.onceFrames.elim T.guard.indexFrame (·.2) }, describe := y.batch, states := y.states, indexFrame := y.indexFrame } }
def Sourced.kernel (y : Sourced) : Spun p128 := { y.files.kernel with Format := y.meaning.Format, Shaped := y.meaning.Shaped, claim _ := y.meaning.claim, IsRight _ := y.meaning.IsRight }
def sourced (x : Picked) : Sourced := { x with base := x.setup.toPublicFiles, meaning := x.files.meaning, read := let ⟨_, _, a⟩ := x.read; ⟨a.read.1, first a, a.kind⟩, unfed := unfed x.setup }
theorem Sourced.taken (x : Sourced) : papers x.texts = .ok (x.base.schedules, true) ∧ (∀ part < 3, (tapesAt x.files.schedules part).eraseDups.length ≤ 25) ∧ copyCodes x.texts = (some (x.files.schedules.pair.codeAt true), some (x.files.schedules.pair.guard.codeAt true)) := by
  have k := Bool.and_eq_true_iff.1 x.read.2.1
  refine ⟨x.read.1, fun part lt => ?_, (of_decide_eq_true k.2).2⟩
  have := (of_decide_eq_true (List.all_eq_true.1 k.1 part (List.mem_range.2 lt))).1
  rcases part with _ | _ | _ <;> exact this
variable (x : Picked)
theorem taken : papers x.texts = .ok (x.setup.schedules, true) ∧ (∀ part < 3, (tapesAt x.files.schedules part).eraseDups.length ≤ 25) ∧ copyCodes x.texts = (some (x.files.schedules.pair.codeAt true), some (x.files.schedules.pair.guard.codeAt true)) := (sourced x).taken
theorem renamed : (x.files.kernel.Vouched (1 / 2 ^ 128) perCheck ∧ x.files.kernel.calls ≤ 2 ^ 48) ∧ ∀ w m p o, x.files.kernel.relation w m p o → x.files.ValidOutput w p o := by
  have c := checked x.setup.accepted; have r := relation_iff x.setup
  have v := c.1.renamed x.oneTime x.safeguardOneTime x.frame x.safeguardFrame
  refine ⟨⟨?_, c.2.1⟩, ?_⟩ <;> obtain ⟨⟨⟨_, _ | _, _ | _⟩, _⟩⟩ := x
  exacts [v _, v _, v _, v _, fun w m p o => (r w m p o).1, fun w m p o => (r w m p o).1, fun w m p o => (r w m p o).1, fun w m p o => (r w m p o).1]
omit x
def seats : (A : PublicFiles) → A.Places → ByteArray | ⟨_, _, true⟩, b => b.1 | ⟨_, _, false⟩, _ => .empty
def seated (T : Papers) (shared : Bool) (b : ByteArray) : Papers := bif shared then T.under b else { T with spans := 1, room := #[] }
theorem at_seats (A : PublicFiles) (m : A.Places) : let T := seated A.schedules A.shared (seats A m)
    A.kernel.describe m = A.schedules.describe ++ L (seats A m) ∧ A.kernel.batchData m = T.data.leaves T.part ∧ A.kernel.inputs m = T.terms.packedInputs T.spans T.room T.own ∧ A.kernel.unveil m = T.terms.unveil T.own := by
  obtain ⟨_, _, _ | _⟩ := A
  exacts [⟨(List.append_nil _).symm, rfl, funext₂ fun _ _ => (Ends.Terms.packed_one ..).symm, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩]
abbrev Seat := Σ x : Picked, x.files.Places
abbrev Chair := Σ x : Sourced, x.files.Places
def wide (i : Chair) := let T := seated i.1.files.schedules i.1.files.shared (seats _ i.2); Ends.Terms.packedInputs (F := ZMod p128) T.terms T.spans T.room T.own
theorem Sourced.sameHalf {i j : Sourced} {g l K} (good : HashCore.Game.Good (AnyFiles.places Tie.spelled) K) (u : Tie.Known i.texts i.files.schedules i.files.layout (some (g, some l)) K) (v : Tie.Known j.texts j.files.schedules j.files.layout (some (g, some l)) K) :
    let H (i : Sourced) := Tie.halfAt i.files.schedules g; (H i).bound ++ (H i).frame = (H j).bound ++ (H j).frame → H i = H j ∧
      drawnKinds i.files.schedules.kinds (Bridge.movesOf (H i)) = drawnKinds j.files.schedules.kinds (Bridge.movesOf (H i)) := by
  intro H e
  have l := u.1.trans v.1.symm; simp only [List.range, List.range.loop, List.map_cons, List.cons.injEq] at l
  obtain ⟨x, y⟩ := List.append_inj e (by cases g; exacts [l.1, l.2.1])
  have f := u.2.2.one good v.2.2 y; have k := u.2.1.one good v.2.1 (by cases g <;> exact x)
  have h : H i = H j := by
    have := congrArg (fun h : Half => { h with frame := (H j).frame, bound := (H j).bound, indexFrame := (H j).indexFrame }) (half_same i.taken.1 j.taken.1 g k.1 (by cases g <;> exact k.2.2.1) (by cases g <;> exact f))
    refine .trans ?_ (this.trans (by cases g <;> rfl)); rw [← x, ← y, ← show (H i).indexFrame = (H j).indexFrame from keyed_once g k.2.2.2]; cases g <;> rfl
  exact ⟨h, .trans (by cases g <;> exact k.2.1) (congrArg (drawnKinds _ <| Bridge.movesOf ·) h.symm)⟩
theorem sameHalf {i j : Picked} {g l K} (good : HashCore.Game.Good (AnyFiles.places Tie.spelled) K) (u : Tie.Known i.texts i.files.schedules i.files.layout (some (g, some l)) K) (v : Tie.Known j.texts j.files.schedules j.files.layout (some (g, some l)) K) :
    let H (i : Picked) := Tie.halfAt i.files.schedules g; (H i).bound ++ (H i).frame = (H j).bound ++ (H j).frame → H i = H j ∧
      drawnKinds i.files.schedules.kinds (Bridge.movesOf (H i)) = drawnKinds j.files.schedules.kinds (Bridge.movesOf (H i)) := Sourced.sameHalf (i := sourced i) (j := sourced j) good u v
theorem unfed_eq {T T' : Papers} (a : CommitKey.Unfed T) (b : CommitKey.Unfed T') {h h' : Half} (e : h = h') {G G' : Ground p128} {x y} (u : h.part = T.guard.part := by rfl) (v : h'.part = T'.guard.part := by rfl) :
    (fun i => if i ∈ h.part.book.base then make G x T.index.made (h.data.leaves h.part) i else 0) = fun i => if i ∈ h'.part.book.base then make G' y T'.index.made (h'.data.leaves h'.part) i else 0 := by
  subst e; exact funext fun i => if_ctx_congr .rfl (fun m => by simp only [make, a i (u ▸ m), b i (v ▸ m), Option.elim_none]) fun _ => rfl
theorem chairs : Guarded.Alike (fun i : Chair => i.1.kernel) (·.2) wide Tie.spelled fun i => Tie.Known i.1.texts i.1.files.schedules i.1.files.layout where
  wider i := by
    let T := seated i.1.files.schedules i.1.files.shared (seats _ i.2)
    refine ⟨?_, fun _ _ _ q => ((at_seats _ i.2).2.2.1 ▸ q :)⟩
    rw [show i.1.kernel.mute = T.pair.mute by unfold T seated; cases i.1.files.shared <;> rfl]
    exact (grounded (T := { T with index := {}, certs := [] }) (S := Papers.reading _ i.1.files.meaning (wide i)) rfl (fun _ m => absurd m List.not_mem_nil) rfl T.spans (fun _ => T.room) (fun _ => rfl) fun _ => rfl).2.2.1 ()
  early i σ k e l _ good s := by
    rintro ⟨r, a⟩; obtain ⟨y, d⟩ := e
    have top {x} (e : y = x) : (x, d) ∈ (y, d) :: l := e ▸ .head _
    rcases k with _ | ⟨_ | _, _ | _⟩
    · exact Tie.Known.early good s i.1.taken.2.1 ⟨_, (congrArg (· ++ r) (at_seats _ i.2).1).trans (List.append_assoc ..), Bool.rec ⟨_, a.2.2.1⟩ ⟨_, a.2.2.2.1⟩⟩ (top a.2.1)
    all_goals exact Tie.Known.early good s i.1.taken.2.1 ⟨r, a.1, rfl⟩ (top (by first | exact a.2 | exact a.2.1))
  once i j σ g _ _ good u v := by
    intro _ _ e
    obtain ⟨h, d⟩ := Sourced.sameHalf good u v (by cases g <;> exact e)
    have draws l s : Draws i.1.files.kernel.toGround j.1.files.kernel.toGround _ := draws_eq d (tries_mem _ l s) rfl rfl
    have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, ([] : List ℕ))) h; have texts := congrArg (fun h : Half => (h.part, h.ties.at, (h.tries true).at, h.bound, h.frame)) h
    have data := congrArg (fun h : Half => h.data.leaves h.part) h
    cases g
    · exact ⟨sizes, texts, Eq.refl Word.point, data, fun l s => by have := @draws l s; cases l <;> exact @this⟩
    · exact ⟨sizes, texts, Eq.refl Word.point, unfed_eq i.1.unfed j.1.unfed h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
  point i j σ g _ good u v := by
    intro _ _ e
    have := u.2.one good v.2 (by cases g <;> exact e); simp only [Prod.mk.injEq] at this
    cases g <;> exact ⟨this.1, this.2.1, Eq.refl Word.point⟩
  batch i j σ _ good u v x y z := by
    let T := seated i.1.files.schedules i.1.files.shared (seats _ i.2); let U := i.1.files.schedules; let V := j.1.files.schedules
    have a := at_seats _ i.2; have b := at_seats _ j.2
    have l := u.1.trans v.1.symm; simp only [List.range, List.range.loop, List.map_cons, List.cons.injEq] at l
    obtain ⟨x, s⟩ := List.append_inj (a.1.symm.trans (x.trans b.1)) l.2.2.1
    have k := u.2.1.one good v.2.1 x
    have n : U.indexFrame = V.indexFrame := (List.cons.inj (List.cons.inj k.2.2.2).2).1
    have e : V = { U with model := V.model, guard := V.guard, certs := V.certs, kinds := V.kinds } :=
      (congrArg (fun W : Papers => { W with model := V.model, guard := V.guard, describe := V.describe, states := V.states, indexFrame := V.indexFrame }) (batch_eq i.1.taken.1 j.1.taken.1 k.1 k.2.2.1)).trans
        (by rw [← show U.describe = V.describe from x, ← show U.states = V.states from (List.cons.inj k.2.2.2).1, ← n]; rfl)
    have c := (i.1.taken.2.2.symm.trans (by simp only [copyCodes, k.1 _ (.head _), k.1 _ (.tail _ (.tail _ (.head _)))])).trans j.1.taken.2.2
    have f := (u.2.2.1 false).one good (v.2.2.1 false) y; have g := (u.2.2.1 true).one good (v.2.2.1 true) z; simp only [Prod.mk.injEq] at f g
    have t : seated V j.1.files.shared (seats _ j.2) = { T with model := V.model, guard := V.guard, certs := V.certs, kinds := V.kinds } := by
      rw [← Quick.Run.L_inj s, show j.1.files.shared = i.1.files.shared from j.1.read.2.2.trans ((congrArg (!·.lists.isEmpty) e).trans i.1.read.2.2.symm), e]; unfold T seated; cases i.1.files.shared <;> rfl
    rw [t] at b
    refine ⟨Prod.ext f.2.1 (Prod.ext f.2.2 (Prod.ext g.2.1 (Prod.ext g.2.2 (congrArg (fun T : Papers => (T.slots, T.classes, T.verdicts, T.told, T.maskShape, T.cards)) e).symm))),
      (congrArg (fun T : Papers => (T.part, T.moves.at, T.pair.mute, T.index)) e).symm, Eq.refl Word.point, ⟨Option.some.inj (Prod.mk.inj c).1, Option.some.inj (Prod.mk.inj c).2⟩,
      ⟨(congr (feeds_eq (u.2.2.2.one good v.2.2.2 n) (G := i.1.files.kernel.toGround) (G' := j.1.files.kernel.toGround) rfl rfl (σ · |>.bytes)) (a.2.1.trans b.2.1.symm) :), fun u v w q => ?_, a.2.2.2.trans b.2.2.2.symm⟩, fun second => ?_⟩
    · replace q : w ∈ wide j u v := q; rw [wide, t] at q; exact q
    · refine draws_eq (k.2.1.trans (congrArg (drawnKinds _) (show programsOf V 2 = programsOf U 2 by rw [e]; rfl))) ?_ rfl rfl
      show U.moves.at second ∈ U.moves.1 :: U.moves.2.toList
      rcases U.moves with ⟨_, _ | _⟩ <;> cases second <;> simp [Tries.at]
theorem alike {I : Type} (f : I → Chair) : Guarded.Alike (fun i => (f i).1.kernel) (f · |>.2) (wide <| f ·) Tie.spelled fun i => Tie.Known (f i).1.texts (f i).1.files.schedules (f i).1.files.layout :=
  ⟨(chairs.1 <| f ·), fun i σ k e l K a b c => chairs.2 (f i) σ k e l K a b (by rcases k with _ | ⟨_ | _, _ | _⟩ <;> exact c), fun i j σ b => by have := chairs.3 (f i) (f j) σ b; cases b <;> exact this,
    fun i j σ b => by have := chairs.4 (f i) (f j) σ b; cases b <;> exact this, fun i j => chairs.5 (f i) (f j)⟩
def Fine (σ : Bytes → HashCore.Dig) : Prop := ∃ h, Listed.Good h ∧ ∀ piece : Bytes, piece.length ≤ 62 → (σ piece).bytes = (Compiler.hash (tagged 11 piece)).evaluate h
theorem told (x : Sourced) (c : x.kernel.Vouched (1 / 2 ^ 128) perCheck) {rest R n} (yes : before x.base.schedules (1 / 2 ^ 128) perCheck x.base.certificates rest = some R) (g : grants x.base.schedules ∧ x.base.Listed n) (m σ) (fine : Fine σ) (F) :
    let S := x.kernel.at (x.kernel.index.pieces.map (σ · |>.bytes)); ∀ f ∈ S.index.sure ++ S.index.far, f.Says { S.toGround with Format := F } (S.batchData m) 0 := by
  obtain ⟨h, good, k⟩ := fine
  refine List.forall_mem_append.2 ⟨Guarded.fed (S := { x.kernel with Format := F }) c.passes (fun m => ⟨fun _ => grants_ok _ g.1 rfl _ _ (by obtain ⟨⟨_, _, _ | _⟩, _⟩ := x; exacts [blank_plain _ _, blank_under _ m.1 _]), (c.granted m).2⟩) _ m, fun f q => ?_⟩
  rw [List.map_congr_left fun x q => k x ((Guarded.pieces_ok c.passes).2.2 x q), ← evaluate_mapM]
  exact Listed.far_ok { x.meaning with Format := F } (before_ok yes).2.2.2.1 g.2.1 good f q _
theorem toldAt (x : Picked) (m σ) (fine : Fine σ) (F) : let S := (sourced x).kernel.at ((sourced x).kernel.index.pieces.map (σ · |>.bytes)); ∀ f ∈ S.index.sure ++ S.index.far, f.Says { S.toGround with Format := F } (S.batchData m) 0 := by
  obtain ⟨_, yes⟩ := Option.isSome_iff_exists.1 x.setup.accepted; rw [ahead_eq] at yes
  exact told (sourced x) (renamed x).1.1 yes ⟨grantsOf _, x.setup.listed⟩ m σ fine F
theorem rare : ∫⁻ h, (if ¬Fine (AnyFiles.pieceOf (HashCore.Game.short (HashCore.Game.fn h))) then 1 else 0) ∂uniformRandomOracle ≤ setupError := by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) ((MeasureTheory.lintegral_indicator_one_le _).trans Listed.rare)
  by_cases g : Listed.Good h; swap; · rw [Set.indicator_of_mem g]; split <;> simp
  refine (if_neg (not_not.2 ⟨h, g, fun x l => ?_⟩)).trans_le zero_le
  have := HashCore.Game.length_hInput 11 x
  rw [evaluate_hash, AnyFiles.pieceOf, HashCore.Game.short_eq (by rw [tagged_eq]; omega)]; rfl
theorem brief {S : Guarded p128} (yes : S.passes) (calls : S.calls ≤ 2 ^ 48) (U proof m c files links) : Few ((S.relinked U proof m).linkedBatch (S.relinked U proof m).links c files links) (2 ^ 48) Any :=
  let ⟨_, _, a, b, le⟩ := Guarded.spun_sized U proof m yes; few_le (Counted.step (a.resolve b ..) (fun _ _ => few_le (a.batch ..) (by omega)) (by omega)) (le.trans calls)
end Proof
/-- **The told names fix what is claimed.** Files under which the same queries yield weights have one frame, one vector and the same tensors. With one ending they agree on each request that both take; if they yield a safeguard too, also on it, on the statement's part on the safeguard, and on the verdicts (under marks, or at one greatest length). The rest of the statement stands under no commitment (anyFiles_oneText). -/
theorem anyFiles_oneClaim (one other : Picked) {commitment log} : ∀ weights ∈ one.weights commitment log, ∀ weights' ∈ other.weights commitment log, one.frame = other.frame ∧ weights.1 = weights'.1 ∧
    weights.tensors = weights'.tensors ∧ (one.files.ending = other.files.ending → ∀ prompt output, one.files.WellFormed prompt output ∧ other.files.WellFormed prompt output → (one.files.ValidOutput weights prompt output ↔ other.files.ValidOutput weights' prompt output) ∧
      ∀ commitment' log', ∀ safeguard ∈ one.safeguard commitment' log', ∀ safeguard' ∈ other.safeguard commitment' log', one.safeguardFrame = other.safeguardFrame ∧ safeguard.1 = safeguard'.1 ∧ one.part = other.part ∧
        (one.files.schedules.terms.marked ∨ one.files.longest = other.files.longest → one.files.IsWholeVerdict weights safeguard = other.files.IsWholeVerdict weights' safeguard' ∧
          one.files.IsVerdict weights safeguard prompt output = other.files.IsVerdict weights' safeguard' prompt output)) := by
  intro w a v b
  obtain ⟨p, a⟩ := Option.ite_none_right_eq_some.1 a; obtain ⟨q, b⟩ := Option.ite_none_right_eq_some.1 b
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → ProofFiles := fun _ => CodeToy.Argument.noFiles
  have m := p.one q; have k := Cards.framed_read U f m.2.1 m.1
  have e : w.1 = v.1 := Option.mem_unique (k.1 _ _ ▸ (Proof.extracted _ U _ _).1 w a) ((Proof.extracted _ U _ _).1 v b)
  refine ⟨m.1, e, (k.2.2.2 w.1).2.1.trans (congrArg (fun x => other.files.layout.at .weight x x) e), fun ending x y taken => ?_⟩
  replace k := Cards.fixed_read U f m.2.1 m.1 ending
  have r := Proof.readingsFix one.setup other.setup m.2.1 w v e x y taken ending
  refine ⟨r.1, fun _ _ s a t b => ?_⟩
  obtain ⟨p, a⟩ := Option.ite_none_right_eq_some.1 a; obtain ⟨q, b⟩ := Option.ite_none_right_eq_some.1 b
  have n := p.one q
  have e' : s.1 = t.1 := Proof.sameVector n.2.1 n.1 a b
  refine ⟨n.1, e', n.2.2 rfl, fun z => ?_⟩
  have whole : one.files.IsWholeVerdict w s = other.files.IsWholeVerdict v t := r.2 n.2.1 z s t e'
  obtain ⟨_, _, c⟩ := one.read; obtain ⟨_, _, d⟩ := other.read
  exact ⟨whole, statementFixesTheVerdicts one.setup other.setup (.inr ⟨_, _, _, _, _, _, _, _, c, d, n.2.2 rfl⟩) w s v t whole (.inr (Proof.fullFix one.setup other.setup (Bool.rec m.2.1 n.2.1) ending w v e s t e' whole).2) x y taken⟩
/-- **The weights' commitment fixes the text that their frame hashes for the model.** -/
theorem anyFiles_oneModelPart (one other : Picked) {commitment log} : ∀ weights ∈ one.weights commitment log, ∀ weights' ∈ other.weights commitment log,
    ∀ text ∈ one.modelPart, ∀ text' ∈ other.modelPart, text = text' := fun _ a _ b => (Option.ite_none_right_eq_some.1 a).1.weighs (Option.ite_none_right_eq_some.1 b).1
/-- With its own bytes a setup that the program reads is among these files, and its tie holds under BLAKE2b: there the check is that of the setup. -/
theorem anyFiles_atTheProgram (setup : Setup) {pin texts statement tokens} (read : setup.Read pin texts statement tokens) :
    ∃ picked : Picked, picked.files = setup.toPublicFiles ∧ picked.statement = statement ∧ (picked.setup = setup ∧ picked.texts = texts) ∧ picked.tie.evaluate blake2b = true := by
  let T := setup.schedules; have k := Proof.naming read
  exact ⟨⟨setup, texts, _, ⟨_, _, read⟩, T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩, rfl, rfl, ⟨rfl, rfl⟩, Tie.tie_blake (Proof.first read) (Proof.tie setup) read.named k.1.1 k.1.2 k.2 (Proof.weighing read)⟩
end
end KL.Final
