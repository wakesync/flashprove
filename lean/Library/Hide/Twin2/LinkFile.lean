-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkFile.lean: a link as a file on fresh labels. It is the release of the honest side after the link, at labels that are the kept ones at anchor, seal, point and
commitment and the link's own elsewhere. Its new entries are those at its own addresses; of the others it shows again what its proof opens of anchor and seal.
-/
import Hide.Twin2.StartClose
import Hide.Twin2.LinkHits
import Hide.Twin2.LivesL
import Hide.Twin2.WithLinks
import Hide.Twin2.LinkBridge

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)

/-! ## 1. The file -/

/-- The addresses of anchors and seals, whose entries a link may show again. -/
def linkRow : At → Prop
  | .anchor _ _ | .seal _ _ => True
  | _ => False

/-- All that a link draws: its randomness and its labels. -/
abbrev LinkDraw : Type := later.Fresh × (At → Digest)

def linkDraws (S : Finset At) : PMF (LinkDraw later) := both (lawOf later.draw) (labLaw S)

/-- The cut and the classes of a link, by its number and randomness, the commitments' randomness and the joined labels. -/
structure LinkLetters where
  ok : ℕ → later.Fresh → T.Randomness → (At → Digest) → Prop
  cls : ℕ → later.Fresh → T.Randomness → (At → Digest) → At → Class

variable (v : BitString → Option Digest) (L : LinkLetters later) (secrets : Secrets) (string : List Bytes)

/-- The labels of a link: the kept ones at anchor, seal, point and commitment. -/
def linkLabels (k : KeptI (livesTypes later)) (x : LinkDraw later) : At → Digest := joinL linkOwn k.labels x.2

/-- The release after the link at these labels. -/
def linkRun (k : KeptI (livesTypes later)) (n : ℕ) (x : LinkDraw later) (hashes : Bytes × Bytes) :=
  startRun (honest.afterLink later n x.1) secrets string k.randomness.2 hashes (linkLabels later k x)

/-- **A link as a file.** What is kept from now on holds the whole log of this release. -/
def linkFiled (k : KeptI (livesTypes later)) (n : ℕ) (x : LinkDraw later) (hashes : Bytes × Bytes) : Filed (List ProofFiles × KeptI (livesTypes later)) :=
  let out := linkRun honest later secrets string k n x hashes
  let kept := keptOf out.1 string hashes
  let cls := L.cls n x.1 k.randomness.2 (linkLabels later k x)
  { result := ((published (later.after honest.first).model.copies kept).2, ⟨(some x.1, k.randomness.2), kept, linkLabels later k x, out.2⟩)
    now := logEntries (out.2.filter fun e => linkOwn e.1 ∧ cls e.1 = .now)
    shut := logEntries (out.2.filter fun e => linkOwn e.1 ∧ ¬ cls e.1 = .now)
    again := logEntries (out.2.filter fun e => linkRow e.1 ∧ cls e.1 = .now) }

/-- The link at its draws: cut, or the hashes of the public files asked again and then the file. -/
def linkAt (k : KeptI (livesTypes later)) (n : ℕ) (x : LinkDraw later) : Option (Alg (Filed (List ProofFiles × KeptI (livesTypes later)))) :=
  if L.ok n x.1 k.randomness.2 (linkLabels later k x) then
    some ((preOf (later.after honest.first)).withValues v >>= fun hashes => pure (linkFiled honest later L secrets string k n x hashes))
  else none

/-- **The law of a link in world I.** -/
def linkLaw (S : Finset At) (k : KeptI (livesTypes later)) (n : ℕ) : FileLaw (List ProofFiles × KeptI (livesTypes later)) :=
  (linkDraws later S).map (linkAt honest later v L secrets string k n)

/-- The letters of links: those of the start, at the honest side after the link. -/
def linkLetters : LinkLetters later where
  ok n fresh r ω := startOk (honest.afterLink later n fresh) ω (heldOf (honest.afterLink later n fresh) secrets string ω r).1
  cls n fresh r ω := classOf (honest.afterLink later n fresh) ω (heldOf (honest.afterLink later n fresh) secrets string ω r).1

/-! ## 2. The entries that all releases on one anchor share -/

section base

variable {Name Secret : Type} (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) (string : List Bytes) (prover : part.Prover) (hashes : Bytes)

/-- The entries of anchor, point, seal and commitment. -/
def baseOne : List (Entry At) :=
  lift (At.anchor secret) 0 ((TL.of ω (At.anchor secret) 0).log part.anchor.2 (anchorLeaves part string prover)) ++ (labRun ω (pointA secret part (rootAt ω secret part))).2 ++
    lift (At.seal secret) 0 ((TL.of ω (At.seal secret) 0).log part.sealShape (HashCore.Hide.Twin2.sealLeaves ω secret part string prover)) ++
    [(.commitment secret, HashCore.Hide.Twin2.bits (tagged 7 (part.frame ++ hashes ++ HashCore.Hide.Twin2.sealAt ω secret part)), ω (.commitment secret))]

theorem baseOne_old : ∀ e ∈ baseOne ω secret part string prover hashes, ¬ linkOwn e.1 := by
  intro e m
  simp only [baseOne, List.mem_append, List.mem_singleton] at m
  rcases m with ((m | m) | m) | rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact id
  · have : e.1 ∈ [At.sample secret (.state 0), At.sample secret (.cell 0 0)] := List.mem_map_of_mem (f := (·.1)) m
    rcases List.mem_pair.1 this with q | q <;> rw [q] <;> exact id
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact id
  · exact id

variable {ω} in
theorem baseOne_congr {ω' : At → Digest} (same : ∀ a, ¬ linkOwn a → ω' a = ω a) : baseOne ω' secret part string prover hashes = baseOne ω secret part string prover hashes := by
  have a : TL.of ω' (At.anchor secret) 0 = TL.of ω (At.anchor secret) 0 := of_same 0 fun _ => same _ id
  have s : TL.of ω' (At.seal secret) 0 = TL.of ω (At.seal secret) 0 := of_same 0 fun _ => same _ id
  have p : ∀ root, labRun ω' (pointA secret part root) = labRun ω (pointA secret part root) := fun root => labRun_congr _ fun e m => by
    have : e.1 ∈ [At.sample secret (.state 0), At.sample secret (.cell 0 0)] := List.mem_map_of_mem (f := (·.1)) m
    rcases List.mem_pair.1 this with q | q <;> rw [q] <;> exact same _ id
  simp only [baseOne, HashCore.Hide.Twin2.sealLeaves, HashCore.Hide.Twin2.sealAt, rootAt, pointAt, a, s, p, same (.commitment secret) id, same (.sample secret (.cell 0 0)) id]

variable [DecidableEq Name]

/-- The first attempt finds its numbers and is kept. -/
def FoundAt : Prop := HashCore.Hide.Twin2.Finds ω (At.proof secret false) (playAt ω secret part string prover).moves 0 ∧ (playAt ω secret part string prover).result.2 = true

theorem own_of_tag {a : At} (h : 6 ≤ tag a) : linkOwn a := by
  cases a <;> first | trivial | (simp only [tag] at h; omega)

variable {ω secret part string prover} in
/-- **The old entries of a release are those of the base.** -/
theorem release_old (found : FoundAt ω secret part string prover) (e : Entry At) :
    e ∈ (labRun ω (releaseA secret part string hashes prover)).2 ∧ ¬ linkOwn e.1 ↔ e ∈ baseOne ω secret part string prover hashes := by
  have perm := (release_replay ω secret part string prover hashes found.1 found.2).2.2.2.2.2
  rw [perm.mem_iff]
  refine ⟨fun ⟨m, old⟩ => ?_, fun m => ⟨?_, baseOne_old ω secret part string prover hashes e m⟩⟩
  · simp only [baseOne, List.mem_append] at m ⊢
    rcases m with (((((m | m) | m) | m) | m) | m) | m | m
    · exact .inl (.inl (.inl m))
    · obtain ⟨j, -, m⟩ := List.mem_flatMap.1 m
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
      exact (old trivial).elim
    · have : e.1 ∈ (addrs (upperShape part)).map (upperLoc secret) := upper_addresses ω secret part ▸ List.mem_map_of_mem m
      obtain ⟨l, -, q⟩ := List.mem_map.1 this
      exact (old (q ▸ by cases l <;> trivial)).elim
    · exact .inl (.inl (.inr m))
    · exact .inl (.inr m)
    · exact .inr m
    · exact (old (own_of_tag ((attempt_spread ω secret _ _ _ _ _ (N := secret + _ + 1) (by omega) (Nat.lt_succ_of_le (Nat.le_add_left _ _))).each e m).1)).elim
    · rw [treeLogs_eq] at m
      obtain ⟨o, -, m⟩ := List.mem_flatMap.1 m
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
      exact (old trivial).elim
  · simp only [baseOne, List.mem_append] at m ⊢
    rcases m with ((m | m) | m) | m
    exacts [.inl (.inl (.inl (.inl (.inl (.inl m))))), .inl (.inl (.inl (.inr m))), .inl (.inl (.inr m)), .inl (.inr m)]

end base

section both

variable {Weights : Type} (P : Protocol Weights Safeguard Verdict) (committers : P.Committers) (string : List Bytes) (hashes : Bytes × Bytes) (ω : At → Digest)

def baseLog : List (Entry At) :=
  baseOne ω 0 P.model string committers.model hashes.1 ++ P.safeguard.pelim [] fun part mem => baseOne ω 1 part string (committers.safeguard part mem) hashes.2

def Found : Prop := FoundAt ω 0 P.model string committers.model ∧ ∀ part mem, FoundAt ω 1 part string (committers.safeguard part mem)

variable {P committers string ω}

theorem both_old (found : Found P committers string ω) (e : Entry At) :
    e ∈ (labRun ω (bothA P committers string hashes)).2 ∧ ¬ linkOwn e.1 ↔ e ∈ baseLog P committers string hashes ω := by
  have second : ∀ (o : Option (Committed P.Name Safeguard)) (f : ∀ part, o = some part → part.Prover), (∀ part mem, FoundAt ω 1 part string (f part mem)) →
      (e ∈ (labRun ω (o.pelim (pure {}) fun part mem => releaseA 1 part string hashes.2 (f part mem))).2 ∧ ¬ linkOwn e.1 ↔
        e ∈ o.pelim [] fun part mem => baseOne ω 1 part string (f part mem) hashes.2) := fun o f h => by
    cases o with
    | none => exact ⟨fun m => m.1, fun m => nomatch m⟩
    | some part => exact release_old _ (h part rfl) e
  simp only [bothA, labRun_bind, labRun_pure, List.append_nil, baseLog, List.mem_append, or_and_right, release_old _ found.1 e, second _ _ found.2]

theorem baseLog_congr {ω' : At → Digest} (same : ∀ a, ¬ linkOwn a → ω' a = ω a) : baseLog P committers string hashes ω' = baseLog P committers string hashes ω := by
  simp only [baseLog, baseOne_congr _ _ _ _ _ same]

/-- The cut of the start gives it. -/
theorem found_of_played (played : ∀ entry ∈ ((committers.held string (coinsOf (anchorShapes P) ω)).map Held.trim).zipIdx, Played ω entry.2 entry.1) : Found P committers string ω := by
  have one : ∀ {Secret : Type} (s : ℕ) (part : Committed P.Name Secret) (prover : part.Prover), anchorShapes P s = part.anchor.2 →
      Played ω s (prover.held string (coinsOf (anchorShapes P) ω s)).trim → FoundAt ω s part string prover := fun s part prover e h => by
    have same := heldPlay_trim ω s (held := prover.held string (coinsOf (anchorShapes P) ω s)) h.regular
    rw [FoundAt, playAt_held ω s part string prover e, ← same]
    exact ⟨h.finds, h.kept⟩
  refine ⟨one 0 _ _ rfl (played (_, 0) (List.mem_zipIdx_iff_getElem?.2 rfl)), fun part mem => one 1 _ _ (by simp [anchorShapes, mem]) (played (_, 1) (List.mem_zipIdx_iff_getElem?.2 ?_))⟩
  rw [Protocol.Committers.held, pelim_of_eq mem]
  rfl

end both

theorem preOf_after (mode : T.Mode) : preOf (later.after mode) = preOf (protocol mode) := by
  simp only [preOf, LinkStrategies.after, Protocol.via]
  cases (protocol mode).safeguard <;> rfl

/-- **A link has the base of the setup.** -/
theorem baseLog_after (n : ℕ) (fresh : later.Fresh) (r : T.Randomness) (hashes : Bytes × Bytes) (ω : At → Digest) :
    baseLog (later.after honest.first) ((honest.afterLink later n fresh).committers honest.first secrets r) string hashes ω =
      baseLog (protocol honest.first) (honest.committers honest.first secrets r) string hashes ω := by
  have second : ∀ (link : LinkProof (protocol honest.first).Name) (p : Option (LinkProver (protocol honest.first).Name)) (o : Option (Committed (protocol honest.first).Name Safeguard))
      (f : ∀ part, o = some part → part.Prover), ((o.map (·.via link p.isSome)).pelim [] fun part mem => baseOne ω 1 part string (proverVia link p o f part mem) hashes.2) =
        o.pelim [] fun part mem => baseOne ω 1 part string (f part mem) hashes.2 := fun link p o f => by cases o <;> rfl
  exact congrArg (baseOne ω 0 (protocol honest.first).model string (honest.committers honest.first secrets r).model hashes.1 ++ ·) (second _ (some _) _ _)

end FlashProve.Compiler.Twin2
