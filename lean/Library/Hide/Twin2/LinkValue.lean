-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkValue.lean: three makers of world I with links, all draws ahead, cut at the start unless all first attempts of setup and links are played.
- makerAR keeps the randomness (makerI at Honest.lives, ahead); makerAV keeps a Value and, for each link, its labels and what it holds; makerAS the same with all salts drawn afresh.
- startAR_under, ahead_fresh: what ahead_underA asks. The equalities of start, draft and link under the two maps, for the image lemma with links.
-/
import Hide.Twin2.LinkSalts
import Hide.Twin2.LinkFile
import Hide.Twin2.Ahead
import Hide.Twin2.DraftAfterL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)

theorem anchorShapes_via {Weights : Type} (p : Protocol Weights Safeguard Verdict) (l a) : anchorShapes (p.via l a) = anchorShapes p := funext fun s => by
  unfold anchorShapes
  dsimp only
  cases p.safeguard <;> rfl

theorem join_join (ω₀ ω ω' : At → Digest) : joinL linkOwn (joinL linkOwn ω₀ ω) ω' = joinL linkOwn ω₀ ω' := funext fun a => by unfold joinL; split_ifs <;> rfl

/-! ## 1. A link at the value level -/

abbrev ValueL : Type := Value (T := livesTypes later) protocol Tape
/-- For each link its labels and what it holds. -/
abbrev AheadV : Type := ℕ → Option ((At → Digest) × Holds' honest)

variable (links : ℕ) (v : BitString → Option Digest) (secrets : Secrets) (string : List Bytes)

def linkFiledV (ω : At → Digest) (x : Holds' honest) (hashes : Bytes × Bytes) : Filed (List ProofFiles × ValueL later) :=
  let out := labRun ω (bothHeld (later.after honest.first) x.1 hashes)
  let kept := ranged (protocol honest.first).model.copies (cutKept (protocol honest.first) (keptOf out.1 string hashes))
  { result := ((published (protocol honest.first).model.copies kept).2, ⟨kept, x.2, out.2⟩)
    now := logEntries (out.2.filter fun e => linkOwn e.1 ∧ classOf honest ω x.1 e.1 = .now)
    shut := logEntries (out.2.filter fun e => linkOwn e.1 ∧ ¬ classOf honest ω x.1 e.1 = .now)
    again := logEntries (out.2.filter fun e => linkRow e.1 ∧ classOf honest ω x.1 e.1 = .now) }

def fileLV (d : (At → Digest) × Holds' honest) : Option (Alg (Filed (List ProofFiles × ValueL later))) :=
  if startOk honest d.1 d.2.1 then some ((preOf (later.after honest.first)).withValues v >>= fun hashes => pure (linkFiledV honest later string d.1 d.2 hashes)) else none

def linkV (k : ValueL later × AheadV honest) (n : ℕ) : FileLaw (List ProofFiles × ValueL later × AheadV honest) :=
  mapFile (fun r => (r.1, r.2, k.2)) (PMF.pure ((k.2 n).bind (fileLV honest later v string)))

/-- The first attempts of all links are kept. -/
def linksOk (d : AheadV honest) : Prop := ∀ n, ∀ y ∈ d n, ∀ entry ∈ y.2.1.zipIdx, (heldPlay y.1 entry.2 entry.1).result.2 = true

/-- The coins by life. -/
def coinsBy (ω₀ : At → Digest) (w : ℕ → At → Digest) (life : ℕ) : ℕ → SetupCoins := if life = 0 then coinsAt honest ω₀ else coinsAt honest (joinL linkOwn ω₀ (w life))

theorem coinsBy_same (ω₀ w n i) : (coinsBy honest ω₀ w n i).root = (coinsBy honest ω₀ w 0 i).root ∧ (coinsBy honest ω₀ w n i).point = (coinsBy honest ω₀ w 0 i).point := by
  unfold coinsBy
  rw [if_pos rfl]
  split_ifs
  · exact ⟨rfl, rfl⟩
  · simp only [coinsAt, coinsOf_join, and_self]

def dataOf (ω₀ : At → Digest) (w : ℕ → At → Digest) (f : ℕ → Option (Holds' honest)) : AheadV honest := fun n => (f n).map (joinL linkOwn ω₀ (w n), ·)

/-- The start from what setup and links hold. -/
def startV (ω₀ : At → Digest) (w : ℕ → At → Digest) (F : Holds' honest × (ℕ → Option (Holds' honest))) : FileLaw (Commitment × List ProofFiles × ValueL later × AheadV honest) :=
  mapFile (fun r => (r.1, r.2.1, r.2.2, dataOf honest ω₀ w F.2))
    (PMF.pure (fileV (honest.lives later links) v (fun ω h => startOk honest ω h ∧ linksOk honest (dataOf honest ω₀ w F.2)) string ω₀ F.1))

/-! ## 2. The makers -/

variable (S : Finset At) (S' : T.Mode → Finset Bd) (side : Side (T := livesTypes later) protocol Report) (keys : List HeldKey)

/-- The labels of the setup and of the links. -/
def labelsLaw : PMF ((At → Digest) × (ℕ → At → Digest)) := both (labLaw S) (draws (labLaw S) (List.range' 1 links))

def makerAV : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report where
  Kept := ValueL later × AheadV honest
  start := (labelsLaw links S).bind fun ω => (aheadLaw honest later links).bind fun x =>
    startV honest later links v string ω.1 ω.2 (familyHolds honest later secrets string links (coinsBy honest ω.1 ω.2) x)
  draft k batch := draftLaw (T := livesTypes later) (honest.lives later links) S' v side k.1 batch

/-- All that a link draws, with its salts. -/
abbrev LinkDrawS : Type := later.Fresh × (At → Digest) × Salts2
/-- What the salted maker keeps: the setup's labels, randomness and salts, the life, the value. -/
abbrev KeptS : Type := ((At → Digest) × T.Randomness × Salts2) × ℕ × ValueL later

/-- The labels of link n and what it holds, with the joined salts. -/
def linkData (tag : (At → Digest) × T.Randomness × Salts2) (n : ℕ) (x : LinkDrawS later) : (At → Digest) × Holds' honest :=
  (joinL linkOwn tag.1 x.2.1, saltBoth honest keys (joinS linkOwnS tag.2.2 x.2.2) (linkHolds honest later secrets string n x.1 (coinsAt honest (joinL linkOwn tag.1 x.2.1)) tag.2.1))

/-- **The salted maker, late.** -/
def makerSL : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report where
  Kept := KeptS later
  start := (labLaw S).bind fun ω => (lawOf honest.sample).bind fun r => (saltsLaw keys).bind fun σ => mapFile (fun x => (x.1, x.2.1, (ω, r, σ), 0, x.2.2))
    (PMF.pure (fileV (honest.lives later links) v (startOk honest) string ω (saltBoth honest keys σ (setupHolds honest secrets string (coinsAt honest ω) r))))
  draft k batch := draftLaw (T := livesTypes later) (honest.lives later links) S' v side k.2.2 batch

def linkAtS (k : KeptS later) (n : ℕ) (x : LinkDrawS later) : Option (Alg (Filed (List ProofFiles × KeptS later))) :=
  (fileLV honest later v string (linkData honest later secrets string keys k.1 n x)).map fun program => program.bind fun f => .done ⟨(f.result.1, k.1, n, f.result.2), f.now, f.shut, f.again⟩

def linkDrawsS : PMF (LinkDrawS later) := both (lawOf later.draw) (both (labLaw S) (saltsLaw keys))

def startAS : FileLaw (Commitment × List ProofFiles × KeptS later × (ℕ → LinkDrawS later)) :=
  (labelsLaw links S).bind fun ω => (aheadLaw honest later links).bind fun x => (saltsLaw keys).bind fun σ₀ => (draws (saltsLaw keys) (List.range' 1 links)).bind fun σ =>
    mapFile (fun r => (r.1, r.2.1, ((ω.1, x.1, σ₀), 0, r.2.2.1), fun n => (x.2 n, ω.2 n, σ n)))
      (startV honest later links v string ω.1 ω.2 (familySalted honest later secrets string links (coinsBy honest ω.1 ω.2) keys x σ₀ σ))

/-- **The salted maker, ahead.** Its links are linkAhead (linkAtS ..). -/
def makerAS : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report :=
  (makerSL honest later links v secrets string S S' side keys).ahead (ℕ → LinkDrawS later) (startAS honest later links v secrets string S keys)

/-- The letters of makerI in lives. -/
abbrev lettersL : Letters (livesTypes later) := startLetters (honest.lives later links) S S' v (startOk (honest.lives later links)) secrets string

def startAR : FileLaw (Commitment × List ProofFiles × KeptI (livesTypes later) × (ℕ → LinkDraw later)) :=
  (labelsLaw links S).bind fun ω => (aheadLaw honest later links).bind fun x =>
    mapFile (fun r => (r.1, r.2.1, r.2.2, fun n => (x.2 n, ω.2 n))) (PMF.pure
      (if (lettersL honest later links v secrets string S S').ok (none, x.1) ω.1 ∧
          linksOk honest (dataOf honest ω.1 ω.2 (familyHolds honest later secrets string links (coinsBy honest ω.1 ω.2) x).2) then
        some ((preOf (protocol honest.first)).withValues v >>= fun hashes =>
          pure (startFiled (honest.lives later links) ((lettersL honest later links v secrets string S S').cls (none, x.1) ω.1) secrets string (none, x.1) ω.1 hashes))
      else none))

def makerAR : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report :=
  ((honest.lives later links).makerI (lettersL honest later links v secrets string S S') secrets string side).ahead (ℕ → LinkDraw later) (startAR honest later links v secrets string S S')

/-- The law of the links' draws. -/
def aheadDraws : PMF (ℕ → LinkDraw later) := (both (draws (lawOf later.draw) (List.range' 1 links)) (draws (labLaw S) (List.range' 1 links))).map fun z n => (z.1 n, z.2 n)

theorem ahead_fresh {m : ℕ} (one : 1 ≤ m) (le : m ≤ links) : FreshAt (fun _ => linkDraws later S) (aheadDraws later links S) m := by
  have mem : m ∈ List.range' 1 links := List.mem_range'_1.2 ⟨one, by omega⟩
  have st := ((draws_stable (lawOf later.draw) mem).fst (draws (labLaw S) (List.range' 1 links))).then (Stable.snd _ (draws_stable (labLaw S) mem))
  refine (stable_map st (fun z n => (z.1 n, z.2 n)) (r' := fun g => (linkDraws later S).map (Function.update g m)) fun z => ?_).law
  simp only [redraw, linkDraws, both, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun a => congrArg (PMF.map · _) (funext fun b => funext fun n => ?_))
  by_cases e : n = m
  · subst e; simp
  · simp [e]

omit honest later links v secrets string S S' side keys in
theorem regroup {R R' W A B G C P K : Type} (p : PMF R) (q : PMF W) (a : PMF A) (b : PMF B) (ι : R → R') (pair : A × B → G) (f : R' → W → Option (Alg (Filed (C × P × K)))) {p' : PMF R'} (e : p' = p.map ι) :
    withAhead (p'.bind fun r => q.map (f r)) ((both a b).map pair) =
      (both q b).bind fun ω => (p.bind fun r => a.map (r, ·)).bind fun x => mapFile (fun r => (r.1, r.2.1, r.2.2, pair (x.2, ω.2))) (PMF.pure (f (ι x.1) ω.1)) := by
  subst e
  simp only [withAhead, both, mapFile, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [PMF.bind_comm q, PMF.bind_comm a]
  refine congrArg _ (funext fun w => ?_)
  rw [PMF.bind_comm q, PMF.bind_comm a]
  exact congrArg _ (funext fun r => PMF.bind_comm ..)

theorem startAR_under : UnderA (startAR honest later links v secrets string S S')
    (withAhead ((honest.lives later links).makerI (lettersL honest later links v secrets string S S') secrets string side).start (aheadDraws later links S)) := by
  refine UnderA.trans ?_ (le_of_eq_underA (regroup (lawOf honest.sample) (labLaw S) (draws (lawOf later.draw) (List.range' 1 links)) (draws (labLaw S) (List.range' 1 links))
    (fun r => ((none, r) : Option later.Fresh × T.Randomness)) (fun z n => (z.1 n, z.2 n)) _ (lawOf_lives honest later links)).symm)
  refine Twin.UnderA.bind _ fun ω _ => Twin.UnderA.bind _ fun x _ => ?_
  split_ifs with a b
  · exact UnderA.refl _
  · exact (b a.1).elim
  all_goals simp only [mapFile, PMF.pure_map, Option.map_none]; exact UnderA.abort _

end FlashProve.Compiler.Twin2
