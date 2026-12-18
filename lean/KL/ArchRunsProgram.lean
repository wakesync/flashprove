-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsProgram.lean: klv's hold by side and join play the game over runs. The model's side is held once, on any kept file, and joined under another key.
Limits. The digests of the sides don't collide (SidesApart), and the caller knows the digests of the held sides. Any seals, places and links. The game is that on digests (acrossBy, setupGames), from which soundOverRuns follows; its error asks files that are apart. -/
import KL.ArchKlrModel
import KL.ArchRunsSound
import KL.ArchRequestTies
import KL.FinalSides
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch
open KL.Klv hiding turns
open KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open Keyed.OneSetup (Pinned)
open Quick.Run (L)
/-- **What a cheater wins** under this setup: files pass, and what is extracted at all namings is missing or wrong. -/
abbrev WinsOverRuns (s : Setup) (h : Hash) (c : Commitment × Commitment) (named : List (Commitment × QueryLog)) (log : QueryLog) :=
  s.outer.Wrong (Paths.takeBoth (s.kernel.takeOnce s.onceFrame)) s.safeguardPart (steadyBy s.extractor named) (steadyBy s.safeguardExtractor named) (fun _ => s.ValidOutput) (fun _ => s.IsVerdict) h c log
/-- The request holds for what is extracted at all namings, and each setup with the same commit files extracts these weights. -/
def RightOverRuns (s : Setup) (c : Commitment × Commitment) (named : List (Commitment × QueryLog)) (log : QueryLog) (x : Request) : Prop :=
  ∃ weights ∈ steadyBy s.extractor named c.1 log, (∃ safeguard ∈ steadyBy s.safeguardExtractor named c.2 log, s.Holds weights safeguard x.asked) ∧
    ∀ other : Setup, commitFiles other none = commitFiles s none → ∃ own ∈ steadyBy other.extractor named c.1 log, own ≍ weights
namespace Proof
theorem sameWeights {s other : Setup} (same : commitFiles other none = commitFiles s none) {named c log w} (m : w ∈ steadyBy s.extractor named c log) : ∃ own ∈ steadyBy other.extractor named c log, own ≍ w := by
  have move {K K' : CommitKey} (e : K = K') {w} (m : w ∈ steadyBy K'.model.extractor named c log) : ∃ own ∈ steadyBy K.model.extractor named c log, own ≍ w := by subst e; exact ⟨w, m, .rfl⟩
  rw [(modelReadsItsKey s).2.1] at m; rw [(modelReadsItsKey other).2.1]; exact move same m
open Paths in
theorem wrong_ofYes {Mode Tag W S : Type} {modes : Modes (Mode × Tag) W S ℕ} {Y : Outer modes} {allows takes part e e' Valid IsVerdict h c log r π y} (yes : Check.at h (Y.verifyRequest allows c r π y) = some ())
    (no : ¬∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, allows π.1.1 r.prompt ∧ Valid π.1.1 w r.prompt r.reply ∧ IsVerdict π.1.1 w g r.prompt r.reply r.bits) : Y.Wrong takes part e e' Valid IsVerdict h c log (.inr (r.prompt, r.reply, π, [y])) := by
  simp only [Outer.verifyRequest, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at yes
  obtain ⟨_, ⟨a, -⟩, b, u, _, v, z, w, rfl, -⟩ := yes
  refine ⟨a.2, [some (Y.slot π, r.bits)], ?_, fun ⟨w, i, g, j, s, t⟩ => no ⟨w, i, g, j, a.1, s, t _ (.head _)⟩⟩
  have : ([y].take (modes.at π.1).slots) = [y] := List.take_of_length_le (Outer.slot_lt w)
  simp only [Outer.all, Option.mem_def, Check.at_bind, u, v, Option.bind_some, this, Check.at_liftM, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure]
  exact congrArg (some [·]) w
attribute [local irreducible] PublicFiles.outer blake2b in
theorem inTheGame (s : Setup) {c x π opening} (yes : verifies s c (Request.asked x) π opening) (named log) : RightOverRuns s c named log x ∨ WinsOverRuns s (endRule.on blake2b) c named log (.inr (x.text, x.reply, π, [opening])) :=
  (em _).imp_right fun no => wrong_ofYes (r := x.asked) ((Paths.Outer.verifier_iff _ _ _ _ x.asked (π, opening)).1 ((evaluate_underRule ..).symm.trans yes)) fun ⟨w, i, g, j, right⟩ => no ⟨w, i, ⟨g, j, right⟩, fun _ same => sameWeights same i⟩
end Proof
/-- **The game**, for runs of one setup each whose files are apart. For rooms and any keys: acrossRooms, acrossKeys. -/
theorem gameOverRuns [Lifetime] {I : Type} {pp : I → Keyed.OneSetup.PublicParameters} {passes : ∀ i, Passes (pp i)} (kin : Final.Once.Proof.Kin fun i => (passes i).toPasses.setup) :
    Across (fun i => (Glue.setupBase (passes i)).make) (fun h c named log (x : Σ i, (Glue.setupBase (passes i)).Sent) => WinsOverRuns (passes x.1).toPasses.setup h c named log x.2) runsError := (Glue.setupGames kin).1
section
variable (s : Setup) {program build build₁ build₂ given₀ given₁ given₂ log₁ log₂ kept sealed out file₁ file₂ model block held} {c : Commitment × Commitment} {oneTime : Klv.Shared} {links : Final.Links}
  (keeps : s.KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out)
  (one : model ∈ Entry.holdSide false given₁ log₁ c.1 build₁ program (blake false file₁) file₁ oneTime.weights links.1 oneTime.names)
  (two : block ∈ Entry.holdSide true given₂ log₂ c.2 build₂ program (blake false file₂) file₂ oneTime.guardWeights links.2 oneTime.guardNames)
  (apart : Entry.SidesApart false out file₁ ∧ Entry.SidesApart true out file₂) (joined : held ∈ Entry.joinSides given₀ c.1 c.2 build program (blake false out) out (blake false model) model (blake false block) block)
include keeps seals one two apart joined
attribute [local irreducible] Entry.holding Entry.held Entry.sealingAll Entry.holdSide Entry.joinSides verifyHeld blake Entry.noteOf RightOverRuns verifies Paths.Outer.Wrong
/-- **Behind keep, seal, hold by side and join**, a yes of klv pair is right, or its files win the game at BLAKE2b. The sides may be held on other keys' files. -/
theorem joinedSides_isInTheGame : ∃ tag, s.OnceTags (L sealed) tag ∧ ∀ given log batch (bytes : Option ByteArray) asked veiled, let answer := verifyHeld log (Entry.held given c.1 c.2 build (blake false held) held) batch bytes asked veiled
    ∀ (i : ℕ) (x : Request) own opening, asked[i]? = some (x.given own opening) → answer.1.getD i false = true → ∃ places ∈ s.readPlaces (bytes.getD .empty), ∀ named trace, RightOverRuns s c named trace x ∨
      WinsOverRuns s (endRule.on blake2b) c named trace (.inr (x.text, x.reply, ((places, tag), L sealed, Shared.files { oneTime with batch } c.2 own, Links.files links), [L opening])) := by
  obtain ⟨-, tag, named, k⟩ := OnRequests.joined_isTheVerifier (commitments := c) ((joinedSides_isHeld one two apart).1 held joined false) s keeps sealed out seals held (.inl ⟨rfl, rfl⟩)
  refine ⟨tag, named, fun given log batch bytes asked veiled => ?_⟩
  intro answer i x own opening at' yes
  have no : answer ≠ noToAll asked veiled := fun z => by rw [z, noToAll, List.getD_eq_getElem?_getD, List.getElem?_map, at'] at yes; cases yes
  have k := (k given log batch bytes veiled).1 asked
  split at k; swap; · exact absurd k no
  cases read : s.readPlaces (bytes.getD .empty) with
  | none => unfold OnRequests.Answer at k; erw [read] at k; exact absurd k no
  | some places => exact ⟨places, rfl, Proof.inTheGame s ((Proof.entry k read at').symm.trans yes)⟩
end
/-- **After klr model's yes**, what is right is so for one vector of weights under all keys of these lines. -/
theorem rightUnderAllLines {J : Type} {setup : J → Setup} {pinned : J → Pinned} (read : ∀ j, let own := pinned j; (setup j).Read own.pin own.texts (some own.statement) own.tokens)
    (noCollision : Set.InjOn Bridge.hexDigest {x | ∃ j, x ∈ Bridge.Tie.digested (pinned j).texts (setup j).schedules (setup j).layout}) {plans first line : J → _} (lined : ∀ j, (setup j).Lined (plans j) (first j) (line j))
    {lines : List Klp.Rooms.Line} (among : ∀ j, line j ∈ lines) (yes : Klp.Rooms.oneModel lines) {j c named log x} (right : RightOverRuns (setup j) c named log x) :
    ∃ weights : (setup j).Weights, (∃ safeguard, (setup j).Holds weights safeguard x.asked) ∧ ∀ i, ∃ own ∈ steadyBy (setup i).extractor named c.1 log, own ≍ weights :=
  let ⟨w, _, ⟨g, _, holds⟩, all⟩ := right; ⟨w, ⟨g, holds⟩, fun i => all _ (klrModel_givesOneCommitKey read noCollision lined among yes i j)⟩
end KL.Arch
