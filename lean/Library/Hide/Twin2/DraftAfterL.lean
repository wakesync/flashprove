-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/DraftAfterL.lean: a draft after a link, at the honest side in lives over the first protocols, is the draft of the honest side at that link; so each lemma on one batch serves after links.
-/
import Hide.Twin2.LivesAt
import Hide.Twin2.LivesL
import Hide.Twin2.LinkHits
import Hide.Twin2.FairLabels

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

section via
variable {Weights Safeguard Verdict : Type} (p : Protocol Weights Safeguard Verdict) (l : p.Links) (a : Bool × Bool)

theorem copyNames_via : copyNames (p.via l a) = copyNames p := by
  unfold copyNames
  dsimp only
  cases p.safeguard <;> rfl

theorem copyShape_via : copyShape (p.via l a) = copyShape p := funext fun s => by
  unfold copyShape
  dsimp only
  cases p.safeguard <;> rfl

theorem copiesOf_via : copiesOf (p.via l a) = copiesOf p := by
  unfold copiesOf
  dsimp only
  cases p.safeguard <;> rfl

theorem copyOpened_via : copyOpened (p.via l a) = copyOpened p := funext₂ fun _ _ => by rw [copyOpened, copyNames_via]; rfl

/-- The same prover. -/
def proverVia (prover : p.Prover) : (p.via l a).Prover := ⟨prover.copy, prover.free, prover.seat, prover.attempts⟩

theorem draftA_via (kept prover seals statements) : draftA (p.via l a) kept (proverVia p l a prover) seals statements = draftA p kept prover seals statements := by
  unfold draftA
  rw [copyNames_via]
  rfl

theorem shownAgain_via : shownAgain (p.via l a) = shownAgain p := by
  funext log copy moves
  rw [shownAgain, copyShape_via, copyOpened_via]
  rfl

theorem seenOf_via : seenOf (p.via l a) = seenOf p := by
  funext shelf copy
  rw [seenOf, copiesOf_via]
  rfl

theorem copiesNow_via : copiesNow (p.via l a) = copiesNow p := by
  funext shelf copy moves
  rw [copiesNow, copiesOf_via, copyOpened_via]
  rfl

theorem treesAt_via : treesAt (p.via l a) = treesAt p := by
  funext kept copy
  rw [treesAt, copyNames_via]
  rfl

end via

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)

/-- The types at a link. -/
abbrev linkTypes : ServiceTypes := { T with Randomness := T.Randomness × later.Fresh }

def Value.after (value : Value (T := livesTypes later) protocol Tape) : Value (T := linkTypes later) later.after Tape :=
  ⟨value.kept, fun mode tape texts => proverVia _ _ _ (value.provers mode tape texts), value.log⟩

def Side.after (side : Side (T := livesTypes later) protocol Report) : Side (T := linkTypes later) later.after Report :=
  ⟨side.texts, side.told, fun b seated => side.follows b (⟨seated.1.copy, seated.1.free, seated.1.seat, seated.1.attempts⟩, seated.2)⟩

theorem sealAt_after : sealAt (T := linkTypes later) (protocol := later.after) = sealAt (T := livesTypes later) (protocol := protocol) := by
  funext mode drawn slot kind
  simp only [sealAt, Option.isNone_map]

theorem sealLeaves_after : sealLeaves (T := linkTypes later) (protocol := later.after) = sealLeaves (T := livesTypes later) (protocol := protocol) := by
  funext mode drawn
  rw [sealLeaves, sealAt_after]
  rfl

theorem draftRun_after (mode kept prover drawn ω statements) : draftRun (T := linkTypes later) (protocol := later.after) mode kept (proverVia _ _ _ prover) drawn ω statements =
    draftRun (T := livesTypes later) (protocol := protocol) mode kept prover drawn ω statements := by
  rw [draftRun, sealLeaves_after, draftA_via]
  rfl

theorem draftFiled_after (mode) (value : Value (T := livesTypes later) protocol Tape) (prover) (told : Told Report) (drawn ω statements) :
    draftFiled (T := linkTypes later) mode (value.after later) (proverVia _ _ _ prover) told drawn ω statements = draftFiled (T := livesTypes later) mode value prover told drawn ω statements := by
  have cls : draftClass (later.after mode) value.kept (proverVia _ _ _ prover) ω = draftClass (protocol mode) value.kept prover ω := funext fun a => by cases a <;> rfl
  unfold draftFiled
  dsimp only [Value.after]
  rw [draftRun_after, cls, sealAt_after, shownAgain_via]
  rfl

theorem draftOk_after (S v mode kept prover drawn ω) : DraftOk (T := linkTypes later) (protocol := later.after) S v mode kept (proverVia _ _ _ prover) drawn ω ↔
    DraftOk (T := livesTypes later) (protocol := protocol) S v mode kept prover drawn ω := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (forall_congr' fun st => ?_)))))
  · rw [copyOpened_via, copyShape_via]
    rfl
  · rw [draftRun_after]

/-- **A draft after a link.** -/
theorem draftLaw_after (links number : ℕ) (S v) (side : Side (T := livesTypes later) protocol Report) (value : Value (T := livesTypes later) protocol Tape) (b : Batch T.Mode) :
    draftLaw (honest.lives later links) S v side value b = draftLaw (honest.atLink later number) S v (side.after later) (value.after later) b := by
  simp only [draftLaw, draftFrom, seatedAt, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun tape => congrArg (PMF.bind _) (funext fun told => congrArg (PMF.bind _) (funext fun drawn => congrArg (PMF.map · _) (funext fun ω => ?_))))
  exact @if_congr _ _ _ (_) (_) _ _ _ _ (and_congr (draftOk_after later S v _ _ _ drawn ω).symm Iff.rfl)
    (congrArg some (congrArg _ (funext fun st => congrArg _ (draftFiled_after later _ value _ told drawn ω st).symm))) rfl

theorem draftJ_after (oracles v shelf) (b : Batch T.Mode) (ω view t) : draftJ (T := linkTypes later) (protocol := later.after) (Report := Report) oracles v shelf b ω view t =
    draftJ (T := T) (protocol := protocol) oracles v shelf b ω view t := by
  simp only [draftJ, draftOf, nowOf, filesOf, proofOf, seenOf_via, copiesNow_via, sealLeaves_after, sealAt_after]
  rfl

variable {honest later}

/-- **MakerViewsL.draft after a link.** -/
theorem draft_views_after {admits sizes links number} (form : (honest.atLink later number).Form admits sizes) {string secrets coins randomness} {value : Value (T := livesTypes later) protocol Tape} {shelf : Shelf}
    (h : Shelved (honest.atLink later number) (value.after later) shelf secrets string coins randomness) (S v) (side : Side (T := livesTypes later) protocol Report)
    (members : Batch T.Mode → List (ClientRequest × Bool)) (b : Batch T.Mode) (texts : side.texts b = (members b).map fun member => (member.1.prompt, member.1.output))
    (runs : (honest.atLink later number).Runs ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩ admits) (t : Table) :
    UnderA ((fileP t (draftLaw (honest.lives later links) S v side value b)).map (Option.map fun r => ((trim (protocol b.mode).slots r.1.1, r.1.2), r.2)))
      ((Addr.labLaw (S b.mode)).bind fun ω => obind (seenBy (honest.atLink later number) string secrets members side.told coins randomness b (tossesAt ω Bd.proof)) fun view =>
        (draftJ (T := T) (protocol := protocol) sizes.oracles v shelf b ω view t).map fun made => some ((made.1, view.2.2), made.2)) := by
  have := draft_views form h S v (side.after later) members b texts runs t
  simp only [draftJ_after] at this
  rw [draftLaw_after honest later links number]
  exact this

/-! ## The coins of a link are fair -/

theorem coinsOf_join (shape) (ω₀ ω : At → Digest) (i : ℕ) : coinsOf shape (joinL linkOwn ω₀ ω) i = ⟨(coinsOf shape ω₀ i).root, (coinsOf shape ω₀ i).point, (coinsOf shape ω i).tosses⟩ := by
  have tree : TL.of (joinL linkOwn ω₀ ω) (At.anchor i) 0 = TL.of ω₀ (At.anchor i) 0 := by simp [TL.of, joinL, linkOwn]
  simp only [coinsOf, tree]
  simp [joinL, linkOwn]

/-- Coins are fair if each cell can be drawn again without moving roots and points. -/
theorem fairAhead_of (honest : Honest protocol Secrets Tape Report) {A : Type} (law : PMF A) (coins : A → ℕ → SetupCoins) {K : ℕ}
    (h : ∀ i < 2, ∀ k < K, ∀ j < 2 ^ 97, ∃ again : Digest → A → A, Stable law (fun g => (PMF.uniformOfFintype Digest).map (again · g)) ∧
      (∀ d g s, (coins (again d g) s).root = (coins g s).root ∧ (coins (again d g) s).point = (coins g s).point) ∧
      ∀ d g, (coins (again d g) i).tosses = Function.update (coins g i).tosses k (Function.update ((coins g i).tosses k) j d)) : FairAhead (coinFrame honest law coins) K := by
  intro seals i two k hk j hj
  obtain ⟨again, stable, same, tosses⟩ := h i two k hk j hj
  refine ⟨again, stable.mul fun g g' ne => ?_, tosses⟩
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ne
  have e : (fun s => ((coins (again d g) s).root, (coins (again d g) s).point)) = fun s => ((coins g s).root, (coins g s).point) := funext fun s => Prod.ext (same d g s).1 (same d g s).2
  exact congrArg (fun f => if f = seals then (1 : ℝ≥0∞) else 0) e

end FlashProve.Compiler.Twin2
