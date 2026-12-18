-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RenderRelease.lean: the release of one commitment at labels, where its first attempt is kept.
- release_replay: commitment, weights file, names files and data are functions of the labels, the offline view (options, moves, index, values) and the salts;
  the log is that of the anchor, the copies, the tree over them, the point, the seal, the commitment, the replay and the trees of the proof.
- quiet_release, quiet_both: no input of the uses 6, 23, 24, 26.
-/
import Hide.Twin2.RenderWrite

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler FlashProve.Compiler.Twin2 Addr

variable {Name Secret Weights Safeguard Verdict : Type} (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret)

/-! ## What reads labels alone -/

def rootAt : Bytes := (TL.of ω (At.anchor secret) 0).root part.anchor.2
def pointAt : Bytes := digestBytes (ω (.sample secret (.cell 0 0)))
def sealAt : Bytes := (TL.of ω (At.seal secret) 0).root part.sealShape
def copyRootAt (copy : ℕ) : Bytes := if copy - 1 < part.copies then (TL.of ω (At.copy secret (copy - 1 + 1)) 0).root part.copy.2 else (default : Tree).root

/-- The tree over the copies' roots. -/
def upperA (roots : List Bytes) : Addr At (List (List Bytes)) := do
  let hashed ← roots.zipIdx.mapM fun root => ask (At.root secret (root.2 + 1)) (tagged 21 root.1)
  levelsA (At.roots secret) 0 1 (Nat.clog 2 hashed.length) hashed

def upperAt : Out At (List (List Bytes)) := labRun ω (upperA secret ((List.range part.copies).map fun j => copyRootAt ω secret part (j + 1)))

/-- What anchor and seal show, with these salts. -/
def seenAt (anchorSalt sealSalt : ℕ → Bytes) : List (Name × Shown) :=
  [(part.anchor.1, (TL.of ω (At.anchor secret) 0).shown part.anchor.2 anchorSalt), (part.sealName, (TL.of ω (At.seal secret) 0).shown part.sealShape sealSalt)]

variable [DecidableEq Name]

/-- The one-time proof from its options and moves. -/
def proofAt (hashes options : Bytes) (moves : List (Move Name)) (salts : ℕ → ℕ → Bytes) (anchorSalt sealSalt : ℕ → Bytes) : Out At Bytes :=
  labRun ω (attemptA (At.proof secret false) (showsAt ω (At.proof secret false) salts) part.label
    (part.configuration ++ hashes ++ options ++ sealAt ω secret part ++ top (upperAt ω secret part).1) moves (seenAt ω secret part anchorSalt sealSalt))

/-! ## The honest side -/

variable (string : List Bytes) (prover : part.Prover)

def anchorLeaves : Leaves := part.leaf string prover.secret prover.randomness
def sealLeaves : Leaves := part.sealLeaf string prover.secret prover.randomness (rootAt ω secret part) (pointAt ω secret)
def attemptsAt := prover.attempts string (rootAt ω secret part) (pointAt ω secret)

/-- The oracles under the one-time proof. -/
def givenAt : Oracles Name := [(part.anchor.1, part.anchor.2, anchorLeaves part string prover), (part.sealName, part.sealShape, sealLeaves ω secret part string prover)]

def playAt := (attemptsAt ω secret part string prover false).2.play (tossesAt ω (At.proof secret false)) (givenAt ω secret part string prover) [] []

variable (hashes : Bytes)

/-- **The release at labels.** -/
theorem release_replay (finds : Finds ω (At.proof secret false) (playAt ω secret part string prover).moves 0) (kept : (playAt ω secret part string prover).result.2 = true) :
    let play := playAt ω secret part string prover
    let options := (attemptsAt ω secret part string prover false).1
    let proof := proofAt ω secret part hashes options play.moves (saltsOf play.sent) (fun place => (anchorLeaves part string prover place).1)
      fun place => (sealLeaves ω secret part string prover place).1
    let made := labRun ω (releaseA secret part string hashes prover)
    made.1.commitment = ω (.commitment secret) ∧
    made.1.weightsFile = options ++ sealAt ω secret part ++ top (upperAt ω secret part).1 ++ play.result.1.1 ++ proof.1 ∧
    (∀ copy, made.1.namesFile copy = littleEndian 4 copy ++ copyRootAt ω secret part copy ++ neighbours (upperAt ω secret part).1 [copy - 1] ++ play.result.1.2 copy) ∧
    (∀ copy, made.1.data copy = (play.result.1.1, play.result.1.2 copy)) ∧
    (∀ copy, made.1.statement copy = do
      pure (digestBytes (ω (.commitment secret)) ++ (← hash (tagged 9 (made.1.weightsFile.take (66 + part.indexLength)))) ++
        (← hash (tagged 9 (littleEndian 4 copy ++ copyRootAt ω secret part copy ++ play.result.1.2 copy))))) ∧
    made.2.Perm (lift (At.anchor secret) 0 ((TL.of ω (At.anchor secret) 0).log part.anchor.2 (anchorLeaves part string prover)) ++
      ((List.range part.copies).flatMap fun j => lift (At.copy secret (j + 1)) 0 ((TL.of ω (At.copy secret (j + 1)) 0).log part.copy.2 (prover.copy string (j + 1)))) ++
      (upperAt ω secret part).2 ++ (labRun ω (pointA secret part (rootAt ω secret part))).2 ++
      lift (At.seal secret) 0 ((TL.of ω (At.seal secret) 0).log part.sealShape (sealLeaves ω secret part string prover)) ++
      [(.commitment secret, bits (tagged 7 (part.frame ++ hashes ++ sealAt ω secret part)), ω (.commitment secret))] ++
      (proof.2 ++ treeLogs ω (At.proof secret false) play.sent 0)) := by
  intro play options proof made
  have roots : (List.range part.copies).map (fun j => (TL.of ω (At.copy secret (j + 1)) 0).root part.copy.2) = (List.range part.copies).map fun j => copyRootAt ω secret part (j + 1) :=
    List.map_congr_left fun j m => by simp [copyRootAt, List.mem_range.1 m]
  have upper : ∀ (trees : List Tree) {β : Type} (k : List (List Bytes) → Addr At β),
      ((trees.zipIdx.mapM fun tree => ask (At.root secret (tree.2 + 1)) (tagged 21 tree.1.root)) >>= fun hashed =>
        levelsA (At.roots secret) 0 1 (Nat.clog 2 hashed.length) hashed >>= k) = upperA secret (trees.map (·.root)) >>= k := fun trees _ k => by
    rw [upperA, LawfulMonad.bind_assoc, List.zipIdx_map, List.mapM_map]; rfl
  have tree : ∀ copy, (((List.range part.copies).map fun j => (labRun ω (buildA (At.copy secret (j + 1)) 0 part.copy.2 (prover.copy string (j + 1)))).1).getD (copy - 1) default).root =
      copyRootAt ω secret part copy := fun copy => by
    rw [copyRootAt]
    split_ifs with h
    · simp [List.getD_eq_getElem?_getD, h, labRun_build]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (List.range part.copies).length ≤ copy - 1 by simpa using h)]
  have write := write_replay ω (At.proof secret) (attemptsAt ω secret part string prover) true part.label
    (part.configuration ++ hashes ++ · ++ sealAt ω secret part ++ top (upperAt ω secret part).1)
    (.cons (shown_of ω (At.anchor secret) 0 part.anchor.2 (anchorLeaves part string prover))
      (.cons (shown_of ω (At.seal secret) 0 part.sealShape (sealLeaves ω secret part string prover)) .nil)) (given := givenAt ω secret part string prover) finds fun _ => kept
  have a : (labRun ω (buildA (At.anchor secret) 0 part.anchor.2 (part.leaf string prover.secret prover.randomness))).1.root = rootAt ω secret part := by rw [labRun_build]; rfl
  have p : ∀ r, (labRun ω (pointA secret part r)).1 = pointAt ω secret := fun _ => rfl
  have s : ∀ l, (labRun ω (buildA (At.seal secret) 0 part.sealShape l)).1.root = sealAt ω secret part := fun _ => by rw [labRun_build]; rfl
  have u : labRun ω (upperA secret (((List.range part.copies).map fun j => (labRun ω (buildA (At.copy secret (j + 1)) 0 part.copy.2 (prover.copy string (j + 1)))).1).map (·.root))) =
      upperAt ω secret part := by simp only [List.map_map, Function.comp_def, labRun_build, roots, upperAt]
  simp only [made, releaseA, upper]
  simp only [labRun_bind, labRun_pure, labRun_mapM, a, p, s, u, tree]
  erw [write.1]
  refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  simp only [labRun_build, List.append_nil]
  generalize hw : (labRun ω (writeA (Name := Name) _ _ _ _ _ _)).2 = w
  simp only [List.append_assoc]
  subst hw
  refine .append_left _ (.append_left _ (.append_left _ (.append_left _ (.append_left _ (.append_left _ ?_)))))
  have last := write.2
  simp only [labRun_build] at last
  exact last

/-! ## No input of the seals' uses -/

/-- The trees carry their leaves, and the first attempt is regular, finds its numbers and is kept. -/
structure KeptAt : Prop where
  given : ∀ o ∈ givenAt ω secret part string prover, o.2.1.Carries o.2.2
  copies : ∀ copy, 1 ≤ copy → copy ≤ part.copies → part.copy.2.Carries (prover.copy string copy)
  regular : ∃ shapes, (attemptsAt ω secret part string prover false).2.Regular shapes 0
  finds : Finds ω (At.proof secret false) (playAt ω secret part string prover).moves 0
  kept : (playAt ω secret part string prover).result.2 = true

variable {secret part string prover} in
theorem quiet_release (kept : KeptAt ω secret part string prover) : Only ω Quiet4 (releaseA secret part string hashes prover) := by
  have root : (labRun ω (buildA (At.anchor secret) 0 part.anchor.2 (part.leaf string prover.secret prover.randomness))).1.root = rootAt ω secret part := by
    rw [labRun_build]; rfl
  have point : ∀ r, (labRun ω (pointA secret part r)).1 = pointAt ω secret := fun _ => rfl
  refine (quiet_build ω _ _ (kept.given _ List.mem_cons_self)).bind
    ((Only.mapM fun j m => quiet_build ω _ _ (kept.copies _ (Nat.le_add_left ..) (List.mem_range.1 m))).bind
    ((Only.mapM fun _ _ => .ask (quiet_tagged (by omega) (by simp) _)).bind ((quiet_levels ω _ _ _ _ _ ?_).bind
    (Only.bind ((only_chain quiet_states ..).bind (only_cell quiet_states ..)) ?_))))
  · rw [labRun_mapM]
    exact fun x m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact length_digestBytes _
  · erw [root, point]
    refine (quiet_build ω _ _ (kept.given _ (List.mem_cons_of_mem _ List.mem_cons_self))).bind (Only.bind ⟨fun _ m => ?_⟩
      ((quiet_write ω (At.proof secret) _ true _ _ (.cons (shown_of ..) (.cons (shown_of ..) .nil)) kept.regular.choose_spec kept.finds fun _ => kept.kept).bind (.pure _)))
    obtain rfl := List.mem_singleton.1 m
    exact quiet_tagged (by omega) (by simp) _

omit [DecidableEq Name] secret part prover hashes in
theorem quiet_both (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) (hashes : Bytes × Bytes)
    (model : KeptAt ω 0 protocol.model string committers.model) (safeguard : ∀ part mem, KeptAt ω 1 part string (committers.safeguard part mem)) :
    Only ω Quiet4 (bothA protocol committers string hashes) := by
  have guard : ∀ (o : Option (Committed protocol.Name Safeguard)) (f : ∀ part, o = some part → part.Prover), (∀ part mem, KeptAt ω 1 part string (f part mem)) →
      Only ω Quiet4 (o.pelim (pure {}) fun part mem => releaseA 1 part string hashes.2 (f part mem)) := fun o f h => by
    cases o
    exacts [.pure _, quiet_release ω _ (h _ rfl)]
  exact (quiet_release ω _ model).bind ((guard _ _ safeguard).bind (.pure _))

end HashCore.Hide.Twin2
