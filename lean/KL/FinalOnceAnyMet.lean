-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceAnyMet.lean: binding and an honest committer for any files under all keys, alone and for rooms. After KL/FinalKeyedAnyMet and FinalKeyedSealing. -/
import KL.FinalOnceAny
import KL.FinalKeyedSealing
namespace KL.Final
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Final.Proof
open scoped ENNReal Classical
noncomputable section
/-- A frame of a one-time program's index that holds the digest alone, behind a byte for the side. -/
def onceFraming (T : Papers) (guard : Bool) : DeterministicOracleAlgorithm Bytes := let x := Tie.halfAt T guard
  if x.part.near.isSome then do pure ((bif guard then 49 else 48) :: 59 :: (" indexed as ".toUTF8.toList ++ Bridge.hex (← Tie.onceDigest x))) else pure []
def _root_.KL.Klv.Papers.framed (T : Papers) (frames : Bytes × Bytes) : Papers := { T with model.indexFrame := frames.1, guard.indexFrame := frames.2 }
namespace Once
/-- **Binding under the tie for all keys, with the files named last.** -/
theorem anyFiles_bind : let error queries := 4 * collisionError (queries + 2 ^ 49) + 1 / 2 ^ 250
    BindsAtTied tie (·.files.commit) Picked.weights error ∧ BindsAtTied tie (·.files.commitSafeguard) Picked.safeguard error := by
  have sizes (p : Picked) : let S := p.files.kernel; 41 * S.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 ∧ 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ 2 ^ 48 := by
    intro S; have : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ _ := (Final.Proof.renamed p).1.2
    have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces; omega
  have yes (p : Picked) := (Final.Proof.renamed p).1.1.passes
  have brief (p : Picked) : Few (tie p) 200 Any := few_le (Brought.tie_few p) (by decide)
  exact ⟨bindsBy (fun p : Picked => p.files.schedules) (·.files.layout) (·.part) (·.modelPart) tie brief false (fun _ _ _ => Tie.onceUnder) (·.files.protocols.model) _ (fun _ => id) _ (fun p => opened (p.files.kernel.model.decodes (Guarded.sides (yes p)).1) trivial) (fun _ => ⟨rfl, rfl⟩) fun p _ _ =>
      few_le (few_commit _ (small_salted (p.files.kernel.model.sizes (Guarded.sides (yes p)).1).1) rfl (Nat.zero_le _) ..) (sizes p).1,
    bindsBy (fun p : Picked => p.files.schedules) (·.files.layout) (·.part) (·.modelPart) tie brief true (fun _ _ _ => Tie.onceUnder) (·.files.safeguardPart) _ (fun _ => id) _ (fun p => opened (Guarded.index_decodes (yes p)) trivial) (fun _ => ⟨rfl, rfl⟩) fun p _ _ =>
      few_le (few_commit _ (small_salted (p.files.kernel.safe.sizes (Guarded.sides (yes p)).2).1) rfl (Nat.zero_le _) ..) (sizes p).2⟩
namespace Proof
theorem framing_few {T g} (few : Tie.Brief (Tie.halfAt T g)) : Few (onceFraming T g) 17 Any := by
  unfold onceFraming; dsimp only; split; exacts [Counted.step (Tie.onceDigest_few few) (fun _ _ => Counted.done trivial) le_rfl, Counted.done trivial]
theorem framing_passes {T hash g} (e : (Tie.halfAt T g).indexFrame = (onceFraming T g).evaluate hash) : (Tie.onceTest (Tie.halfAt T g)).evaluate hash = true := by
  unfold onceFraming at e; unfold Tie.onceTest; dsimp only at e; split <;> rename_i has <;> simp only [has, if_true, if_false, Bool.false_eq_true, evaluate_bind, evaluate_pure] at e ⊢; swap; · exact decide_eq_true e
  have w : " indexed as ".toUTF8.toList = [32, 105, 110, 100, 101, 120, 101, 100, 32, 97, 115, 32] := by decide +kernel
  have d {c x} (k : c = 32 ∨ c = 59 ∨ c = 116) : c ∉ Bridge.hex x := fun m => by have := digit m; tauto
  rw [e, indexNames, w, decide_eq_true_eq, List.splitOn_cons_eq_if_modifyHead, if_neg (show ¬((bif g then 49 else 48 : UInt8) == 59) = true by cases g <;> decide), List.splitOn_cons_eq_if_modifyHead, if_pos (beq_self_eq_true _), List.splitOn_eq_singleton (by simp [d])]
  simp only [List.modifyHead_cons, List.getD_cons_succ, List.getD_cons_zero, List.prefix_append, if_true]
  rw [List.drop_left' (i := 12) rfl, List.splitOn_eq_singleton (d (.inl rfl))]; rfl
/-- Such bytes pass the tie. -/
theorem passes {src T laid part statement model hash} (deep : (Tie.deepTie src T laid part statement model).evaluate hash = true) (e : ∀ g, (Tie.halfAt T g).indexFrame = (onceFraming T g).evaluate hash) :
    (Tie.onceTie src T laid part statement model).evaluate hash = true := by
  have a : (Tie.onceTest T.model).evaluate hash = true := framing_passes (e false); have b : (Tie.onceTest T.guard).evaluate hash = true := framing_passes (e true)
  simp only [Tie.onceTie, evaluate_bind, evaluate_pure, deep, a, b, Bool.and_self]
/-- They differ from each other and from the batch's. -/
theorem framing_head {T hash g} (has : (Tie.halfAt T g).part.near.isSome) : ((onceFraming T g).evaluate hash).head? = some (bif g then 49 else 48) := by
  unfold onceFraming; dsimp only; rw [if_pos has, evaluate_bind, evaluate_pure]; rfl
theorem renamedForm {files : PublicFiles} (formed : files.FormedOnce) (bytes : Seal) {T statement ix hash} (same : ∀ g, (Tie.halfAt T g).part.near = (Tie.halfAt files.schedules g).part.near)
    (e : bytes.onceFrames = some ((onceFraming T false).evaluate hash, (onceFraming T true).evaluate hash)) (i : bytes.indexFrame = ((keying files.schedules statement ix).evaluate hash).2) (keyed : (files.sealed bytes).Formed) : (files.sealed bytes).FormedOnce := by
  have has g : (files.sealed bytes).kernel.hasIndex g = (Tie.halfAt T g).part.near.isSome := by rw [same]; obtain ⟨_, _, _ | _⟩ := files <;> cases g <;> rfl
  have head g (h : (files.sealed bytes).kernel.hasIndex g) : ((files.sealed bytes).onceFrame g).head? = some (bif g then 49 else 48) := by
    rw [← framing_head (hash := hash) (has g ▸ h)]; cases g <;> simp only [PublicFiles.onceFrame, PublicFiles.sealed, e] <;> rfl
  refine ⟨keyed, by rw [← PublicFiles.sealedKernel_eq]; exact ⟨fun g => by have := formed.2.1.1 g; cases g <;> exact this, formed.2.1.2⟩, fun a x => ?_, fun g a x => ?_⟩
  · have := (head _ (a false)).symm.trans (x ▸ head _ (a true)); cases this
  · have := head g a; rw [x, show (files.sealed bytes).indexFrame = _ from i] at this
    simp only [keying, evaluate_bind, evaluate_pure] at this; split at this <;> cases g <;> cases this
end Proof
/-- Bytes for a setup from the hash function of the game, which also gives the digests of each index's data. -/
def sealing (setup : Setup) (texts : Sources) (statement : Option String) (read : ∃ pin tokens, setup.Read pin texts statement tokens) : DeterministicOracleAlgorithm Picked := do
  let T := setup.schedules; let keyed ← keying T statement (Tie.indexDigest T); let frames := (← onceFraming T false, ← onceFraming T true)
  pure ⟨setup, texts, statement, read, ← modelFraming T setup.layout (setup.modelPart statement), ← guardFraming T setup.layout (setup.part statement), ← firstUnder texts (T.framed frames) 0 128, ← firstUnder texts (T.framed frames) 1 128,
    ← firstUnder texts { T with states := keyed.1, indexFrame := keyed.2 } 2 64, keyed.1, keyed.2, some frames⟩
/-- **An honest committer can play.** For each setup with the form and each hash function, the sealed files have the setup's programs and the form, and pass their tie. -/
theorem sealing_passes (setup texts statement read hash) (formed : setup.FormedOnce ∧ setup.Unlisted) : let picked := (sealing setup texts statement read).evaluate hash
    picked.setup = setup ∧ (picked.files.FormedOnce ∧ picked.files.Unlisted) ∧ (tie picked).evaluate hash = true := by
  generalize h : (sealing setup texts statement read).evaluate hash = x; simp only [sealing, evaluate_bind, evaluate_pure] at h
  have k := Keyed.Proof.renamedForm x (by subst h; exact ⟨formed.1.1, formed.2⟩)
  have f : x.files.FormedOnce := by
    have e : x.files = setup.sealed x.seal := by subst h; rfl
    rw [e] at k ⊢; exact Proof.renamedForm formed.1 x.seal (T := setup.schedules) (statement := statement) (ix := Tie.indexDigest setup.schedules) (hash := hash) (fun _ => rfl) (by subst h; rfl) (by subst h; rfl) k.1
  subst h; exact ⟨rfl, ⟨f, k.2⟩, Proof.passes (passesBy rfl rfl rfl rfl rfl rfl) (Bool.rec rfl rfl)⟩
theorem sealing_few (setup texts statement read) : (sealing setup texts statement read).asExperimentStep.QueryBound 172 := by
  let x : Picked := ⟨setup, texts, statement, read, [], [], [], [], [], [], [], none⟩; have few := (taken x).2.1
  exact FewAlg.queryBound (Q := Any) (Counted.step (deepKeying_few ..) (fun _ _ => Counted.step (Proof.framing_few (Brought.briefOf x false :)) (fun _ _ => Counted.step (Proof.framing_few (Brought.briefOf x true :)) (fun _ _ =>
    Counted.step (modelFraming_few ..) (fun _ _ => Counted.step (guardFraming_few ..) (fun _ _ => Counted.step (firstUnder_few (by exact few 0 (by decide)) _) (fun _ _ => Counted.step (firstUnder_few (by exact few 1 (by decide)) _)
    (fun _ _ => Counted.step (batchUnder_few (by exact few 2 (by decide)) _) (fun _ _ => Counted.done trivial) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
/-- **The whole statement is the key's**, as without a key. -/
theorem anyFiles_oneText (one other : Picked) (hash) (tied : (tie one).evaluate hash = true ∧ (tie other).evaluate hash = true) (same : one.states = other.states) :
    let value (text : String) := (Compiler.hash (tagged 9 text.toUTF8.toList)).evaluate hash; one.statement.map value = other.statement.map value := by
  simp only [tie, Tie.onceTie, evaluate_bind, evaluate_pure, Bool.and_eq_true] at tied; exact Tie.stated tied.1.1 tied.2.1 same
end Once
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
/-- The bytes give each room files among those of statement 22 under all keys, which pass their tie at every hash function. -/
def OnceTies (sealer : DeterministicOracleAlgorithm rooms.Seal) : Prop := ∃ pick : rooms.Seal → rooms.Room → Picked, ∀ hash room, let bytes := sealer.evaluate hash; let picked := pick bytes room
  picked.setup = rooms.setup room ∧ picked.seal = bytes.at room ∧ (Final.Once.tie picked).evaluate hash = true ∧ ((rooms.setup room).FormedOnce → picked.files.FormedOnce)
variable (read : rooms.Read)
/-- Read.keyedSealing, with the frames of the one-time programs' indexes. -/
def Read.onceSealing : DeterministicOracleAlgorithm rooms.Seal := do
  let T := (rooms.files 0).schedules
  let own ← (List.finRange _).mapM fun room => do
    let U := (rooms.files room).schedules; let keyed ← keying U (read.statement room) (Tie.indexDigest U)
    pure (← firstUnder (read.texts room) { U with states := keyed.1, indexFrame := keyed.2 } 2 64, keyed)
  let frames := (← onceFraming T false, ← onceFraming T true)
  pure ⟨← modelFraming T (rooms.files 0).layout ((rooms.setup 0).modelPart (read.statement 0)), ← guardFraming T (rooms.files 0).layout ((rooms.setup 0).part (read.statement 0)), ← firstUnder (read.texts 0) (T.framed frames) 0 128,
    ← firstUnder (read.texts 0) (T.framed frames) 1 128, (own.getD · default |>.1), (own.getD · default |>.2.1), (own.getD · default |>.2.2), some frames⟩
theorem Once.Proof.sealing_tied (hash i) : let files := rooms.sealed (read.onceSealing.evaluate hash) i
    (Tie.onceTie (read.texts i) files.schedules files.layout ((rooms.setup i).part (read.statement i)) (read.statement i) ((rooms.setup i).modelPart (read.statement i))).evaluate hash = true ∧
    ((rooms.setup i).FormedOnce → files.Formed → files.FormedOnce) := by
  obtain ⟨a, b, c⟩ := read.same i; have y := Papers.once_kinds (rooms.alike i).programs (rooms.alike i).matrices; obtain ⟨⟨u, v, z⟩, -⟩ := rooms.alike i
  have first frames part (lt : part < 2) : firstUnder (read.texts 0) ((rooms.files 0).schedules.framed frames) part = firstUnder (read.texts i) ((rooms.files i).schedules.framed frames) part := by
    funext _; simp only [firstUnder, Tie.firstDigest, Tie.firstText, Tie.filesAt, Tie.reelsAt, a part lt]; rcases part with _ | _ | _
    exacts [by simp only [programsOf, tapesAt, keyedAt, Papers.framed, Bridge.movesOf] at y ⊢; simp only [u] at y ⊢; simp only [y], by simp only [programsOf, tapesAt, keyedAt, Papers.framed, Bridge.movesOf] at y ⊢; simp only [v] at y ⊢; simp only [y], by omega]
  have once : onceFraming (rooms.files 0).schedules = onceFraming (rooms.files i).schedules := funext fun g => by cases g <;> simp only [onceFraming, Tie.halfAt, u, v]
  have framing : guardFraming (rooms.files 0).schedules (rooms.files 0).layout = guardFraming (rooms.files i).schedules (rooms.files i).layout := by funext _; simp only [guardFraming, c]
  have framing' : modelFraming (rooms.files 0).schedules (rooms.files 0).layout = modelFraming (rooms.files i).schedules (rooms.files i).layout := by funext _; simp only [modelFraming, c]
  generalize e : read.onceSealing.evaluate hash = x
  simp only [Read.onceSealing, first _ 0 (by decide), first _ 1 (by decide), once, framing, framing', ← b.1, ← b.2, evaluate_bind, evaluate_pure, evaluate_mapM] at e
  subst e
  refine ⟨?_, fun f => Final.Once.Proof.renamedForm f _ (T := (rooms.files i).schedules) (statement := read.statement i) (ix := Tie.indexDigest (rooms.files i).schedules) (hash := hash) (fun _ => rfl) rfl ?_⟩
  · simp only [sealed, PublicFiles.sealed, Seal.at]
    refine Final.Once.Proof.passes (Final.Proof.passesBy rfl rfl rfl rfl ?_ ?_) (Bool.rec rfl rfl) <;> dsimp only <;> rw [List.getD_eq_getElem _ _ (by simpa using i.is_le), List.getElem_map, List.getElem_finRange] <;> rfl
  · simp only [Seal.at]; rw [List.getD_eq_getElem _ _ (by simpa using i.is_le), List.getElem_map, List.getElem_finRange]; rfl
/-- **The premise on the sealer can be met**, for all rooms that klv read and that can be sealed. -/
theorem Once.sealing_ties (unlisted : ∀ room, (rooms.setup room).Unlisted) : read.onceSealing.asExperimentStep.QueryBound 2218 ∧ OnceTies read.onceSealing := by
  let P (x : rooms.Seal) (i) (y : Picked) := y.setup = rooms.setup i ∧ y.seal = x.at i ∧ y.texts = read.texts i ∧ y.statement = read.statement i
  have some (x : rooms.Seal) i : ∃ y, P x i y := ⟨⟨rooms.setup i, _, _, read.read i, x.frame, x.safeguardFrame, x.oneTime, x.safeguardOneTime, x.batch i, x.states i, x.indexFrame i, x.onceFrames⟩, rfl, rfl, rfl, rfl⟩
  have : Nonempty Picked := (some rooms.noBytes 0).nonempty
  let x i : Picked := ⟨rooms.setup i, _, _, read.read i, [], [], [], [], [], [], [], none⟩; have few i := (Final.Proof.taken (x i)).2.1
  refine ⟨?_, fun x i => Classical.epsilon (P x i), fun hash i => ?_⟩
  · exact FewAlg.queryBound (Q := Any) (Counted.step (few_le (few_mapM (c := 65) fun i _ => Counted.step (Final.Proof.deepKeying_few (rooms.setup i) _) (fun _ _ => Counted.step (Final.Proof.batchUnder_few (by exact few i 2 (by decide)) _) (fun _ _ => Counted.done trivial) (by decide)) (by decide))
      (show _ ≤ 2080 by have := rooms.few; simp; omega)) (fun _ _ => Counted.step (Final.Once.Proof.framing_few (Final.Once.Brought.briefOf (x 0) false :)) (fun _ _ => Counted.step (Final.Once.Proof.framing_few (Final.Once.Brought.briefOf (x 0) true :))
      (fun _ _ => Counted.step (Final.Proof.modelFraming_few ..) (fun _ _ => Counted.step (Final.Proof.guardFraming_few ..) (fun _ _ => Counted.step (Final.Proof.firstUnder_few (by exact few 0 0 (by decide)) _)
      (fun _ _ => Counted.step (Final.Proof.firstUnder_few (by exact few 0 1 (by decide)) _) (fun _ _ => Counted.done trivial) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
  have k := Classical.epsilon_spec (some (read.onceSealing.evaluate hash) i); have t := Once.Proof.sealing_tied read hash i
  have e : Picked.files _ = _ := congrArg₂ (fun one : Setup => one.sealed) k.1 k.2.1
  refine ⟨k.1, k.2.1, ?_, fun f => ?_⟩
  · rw [Final.Once.tie, Picked.part, Picked.modelPart, k.2.2.1, k.2.2.2, e, k.1]; exact t.1
  have g := (Final.Keyed.Proof.renamedForm (Classical.epsilon (P (read.onceSealing.evaluate hash) i)) (by rw [k.1]; exact ⟨f.1, unlisted i⟩)).1
  rw [e] at g ⊢; exact t.2 f g
end Rooms
end
end KL.Final
