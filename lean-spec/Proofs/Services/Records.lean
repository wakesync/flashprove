-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBitsBegun
import Proofs.Services.Calls

/-! Parts of what the verifier holds, what it means to be served, and services with tries, held work and late starts. After the implementation's definitions of the same names. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final KL.Withheld FlashProve FlashProve.Compiler VerifiableInference
variable {I J : Interface} {D L W X ι N : Type}

/-- What was handed in the turns that are passed on. -/
def through (f : Turn I → Option (Turn J)) (handed : List (Handed I)) : List (Handed J) := handed.filterMap fun x => (f x.1).map (·, x.2)
/-! The next parts hold turns alone, and nothing that was handed, but for "without". -/
namespace Record
section
variable (r : Record (I.withLinks L))
def kinds : List Served := r.turns.map fun | (_, some (.inl _), _) => .batch | (_, some (.inr _), _) => .link | (_, none, _) => .refused
/-- The last link before a turn. -/
def linkBefore (turn : ℕ) : Option L := ((r.turns.take turn).filterMap fun shown => shown.2.1.bind (·.getRight?)).getLast?
/-- The batches that were served. -/
def withoutLinks : Record I := ⟨r.commitment, r.published, r.turns.filterMap fun
  | (some mode, some (.inl file), packages) => some (mode, file, packages.filterMap fun own => own.2.map (own.1, ·))
  | _ => none, []⟩
/-- Every turn within the budget is served, a batch with a package for each own request, and every other turn is refused. -/
def ServedWithin (budget : LinkBudget) : Prop := ∀ turn shown, r.turns[turn]? = some shown →
  if budget.Allows (r.kinds.take turn) shown.1 then (∃ file ∈ shown.2.1, file.isLeft = shown.1.isSome) ∧ ∀ own ∈ shown.2.2, own.2.isSome else shown.2.1 = none
end
/-- The turns with the modes that ran. -/
def asRun (r : Record (naming I)) : Record I := ⟨r.commitment, r.published, r.turns.map (·.2) |>.map fun shown => (shown.1.1, shown.1.2, shown.2), []⟩
/-- The files and turns of one service among several. -/
def only {n} {M : Fin n → Type} (r : Record (I.all M)) (i : Fin n) : Record (I.moded (M i)) :=
  ⟨(r.published i).1, (r.published i).2, r.turns.filterMap fun b => if e : b.1.1 = i then some (e ▸ b.1.2, b.2) else none, []⟩
def without (r : Record (I.also X)) : Record I := { r with published := r.published.1 }
end Record
/-- The published bytes are the sealer's under this hash function, and the property holds under them. -/
def UnderTheSeal (sealer : RandomizedOracleAlgorithm X) (property : X → Hash → Record I → Prop) (hash : Hash) (r : Record (I.also X)) : Prop :=
  r.published.2 ∈ (sealer.run hash).support ∧ property r.published.2 hash r.without

/-! ## Requests that are proved and accepted -/
/-- An own request with a proof has an opening, the two pass the given check, and its score and the bits named beside the opening are those of the instance. What comes for a slot passes the given check of slots, which doesn't read the instance's bits. -/
def Accepted {M F K Z : Type} (file : K → Option (ℕ × Bytes)) (pick : M → F → Option Z) (score : Z → ClientRequest → Option ℕ) (Takes : Z → ClientRequest → Bytes → SlotOpening → Prop)
    (TakesSlot : Z → ℕ → Option Bytes → Prop) (handed : List (Handed (proving M Unit F K))) : Prop := ∀ x ∈ handed, ∀ batch ∈ pick x.1.1 x.1.2.1, match x.2.1 with
  | .inl claim => ∀ member ∈ x.1.2.2, ∀ own ∈ file member.2, ∃ given ∈ x.2.2, Takes batch member.1 own.2 given ∧ ∃ c ∈ claim, c.score = score batch member.1 ∧ c.bits = given.2
  | .inr slot => TakesSlot batch slot.1 (x.2.2.map (·.1))
section
variable {Mode W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) (Fit : Mode → ClientRequest → Prop) (prompt : Mode → ClientRequest → Option (List Token)) (hash : Hash) (commitment : Commitment)
/-- The verifier accepts the request with its score and the named bits, which are right, if the files allow its score and temperature. All its other checks pass in any case, that of the opening too. -/
def Takes (allows : Mode → List Token → Bool) (score : Mode → ClientRequest → Option ℕ) (Right : Mode → List Token → List Token → ℕ → Prop) (hash : Hash) (commitment : Commitment) (published : List ProofFiles)
    (batch : Mode × (sealedProofs Mode Tag ℕ).BatchFile) (member : ClientRequest) (client : Bytes) (given : SlotOpening) : Prop :=
  Y.Takes allows score Right hash commitment published batch member client given ∧ Y.Takes (fun _ _ => true) score Right hash commitment published batch member client given
/-- Each own request that fits has a proof, which names its slot and passes the check of the texts; any other gets none. -/
def Proved (first : ProofFiles) (turn : Turn (sealedProofs Mode Tag ℕ)) : Prop := ∀ member slot own, (member, slot, own) ∈ turn.2.2 → if Fit turn.1 member then
    ∃ client ∈ own, ∃ text ∈ prompt turn.1 member, let mine := Y.inner.proofOf first turn.1 turn.2.1.1 { turn.2.1.2.1 with client }
      (Y.verify commitment text member.output mine).evaluate hash = true ∧ mine.2.2.1.safeguardCommitment = first.safeguardCommitment ∧ Y.slot mine = slot
  else own = none
variable (Opens : Commitment × Commitment → Prop)
/-- Both commitments open, and each batch carries the published files and is proved. -/
def ServedAlone (r : Record (sealedProofs Mode Tag ℕ)) : Prop := ∃ first ∈ r.published.head?, Opens (r.commitment, first.safeguardCommitment) ∧
  ∀ turn ∈ r.turns, OnFiles r.published turn.2.1.2.1 ∧ Proved Y Fit prompt hash r.commitment first turn
/-- With links: each turn within the budget is served, and a batch with an own request carries the files of the last link. -/
def ServedLinked (budget : LinkBudget) (r : Record ((sealedProofs Mode Tag ℕ).withLinks (List ProofFiles))) : Prop := ∃ first ∈ r.published.head?, Opens (r.commitment, first.safeguardCommitment) ∧ r.ServedWithin budget ∧
  (∀ turn places file own more, r.turns[turn]? = some (some places, some (.inl file), own :: more) → OnFiles ((r.linkBefore turn).getD r.published) file.2.1) ∧
  ∀ turn ∈ r.withoutLinks.turns, Proved Y Fit prompt hash r.commitment first turn
end
/-- The prompt with the score in front. -/
abbrev scored (score : ClientRequest → Option ℕ) (member : ClientRequest) : Option (List Token) := (score member).map (· :: member.prompt)
/-- **The values of a batch**: a request is served if it has a score, and a slot has the shown bits of the safeguard's verdict. -/
def graded (files : PublicFiles) (places : files.Places) (weights : files.Weights) (safeguard : files.Safeguard) (score : ClientRequest → Option ℕ) (requests : List ClientRequest) : Graded :=
  ⟨score, (score · |>.isSome), fun slot => if slot < files.schedules.slots then
    some (files.shownAt slot (files.wholeVerdict places weights safeguard (requests.map fun member => ((score member).getD 0 :: member.prompt, member.output)) slot)) else none⟩

/-! ## Tries, held work and late starts -/
namespace Claims
variable (claims : Claims I D)
/-- A try declares whether it is kept. -/
def tried (keeps : I.Mode → List ClientRequest → Prop) : Claims (trying I) (Option D) where
  declared call requests := if call.2 = false ∧ keeps call.1 requests then some (claims.declared call.1 requests) else none
  Names declared file := file.isSome = declared.isSome ∧ ∀ d ∈ declared, ∀ f ∈ file, claims.Names d f
  batch call requests := if call.2 = false ∧ keeps call.1 requests then claims.batch call.1 requests else none
/-- Only a release has values. -/
def held (W : Type) : Claims (holding I W) (Option D) where
  declared | .release mode _, requests => some (claims.declared mode requests) | _, _ => none
  Names declared file := ∀ f ∈ file.getLeft?, ∃ d ∈ declared, claims.Names d f
  batch | .release mode _, requests => claims.batch mode requests | _, _ => none
/-- To show first files reveals nothing but that it happens. -/
def coming (ι X : Type) : Claims (I.coming ι X) (Option D) where
  declared move requests := move.getLeft?.map (claims.declared · requests)
  Names declared file := ∀ f ∈ file.getLeft?, ∃ d ∈ declared, claims.Names d f
  batch move requests := move.getLeft?.bind (claims.batch · requests)
/-- The same values, where other files are published. -/
def publishing (P : Type) : Claims { I with Published := P } D := { claims with }
end Claims
/-- The turns that are passed on: kept tries, releases, and turns that show no first files. -/
def keptTurn (shown : Turn (trying I)) : Option (Turn I) := shown.2.1.map fun file => (shown.1.1, file, shown.2.2.filterMap fun own => own.2.map (own.1, ·))
def releasedTurn : Turn (holding I W) → Option (Turn I) | (.release mode _, .inl file, packages) => some (mode, file, packages.filterMap fun own => own.2.map (own.1, ·)) | _ => none
def earlierTurn : Turn (I.coming ι X) → Option (Turn I) | (.inl mode, .inl file, packages) => some (mode, file, packages) | _ => none
def Record.passing (f : Turn I → Option (Turn J)) (r : Record I) (published : J.Published) : Record J := ⟨r.commitment, published, r.turns.filterMap f, through f r.handed⟩
variable (Served : Hash → Record I → Prop)
/-- What left is served. A turn without a file is lost or has a mode at which tries may be dropped, a lost one has none, and nothing of it shows. -/
def ServedByTries (may : I.Mode → Prop) (hash : Hash) (r : Record (trying I)) : Prop := Served hash (r.passing keptTurn r.published) ∧
  (∀ shown ∈ r.turns, ((shown.2.1 = none → shown.1.2 ∨ may shown.1.1) ∧ (shown.1.2 → shown.2.1 = none)) ∧ ∀ own ∈ shown.2.2, own.2.isSome = shown.2.1.isSome) ∧ ∀ x ∈ r.handed, x.1.2.1 = none → x.2.2 = none
/-- What left is served, every trial gives the held files again, and every release up to the last leaves. -/
def ServedWhenReleased (most : ℕ) (hash : Hash) (r : Record (holding I W)) : Prop := Served hash (r.passing releasedTurn r.published) ∧ ∀ (turn : ℕ) (shown : Turn (holding I W)), r.turns[turn]? = some shown → match shown.1 with
  | .release _ _ => shown.2.1.isLeft = decide (((r.turns.take turn).map (·.2.1.isLeft)).count true < most)
  | _ => shown.2.1 = .inr true
/-- All is served under some published files, and the files that were shown are parts of these. -/
def ServedAsTheyCome (see : I.Published → List I.BatchFile → ι → X) (hash : Hash) (r : Record (I.coming ι X)) : Prop := ∃ published, Served hash (r.passing earlierTurn published) ∧
  ∀ (turn : ℕ) (shown : Turn (I.coming ι X)), r.turns[turn]? = some shown → shown.1.elim (fun _ => shown.2.1.isLeft) fun i => shown.2.1 = .inr (see published (filesOf (r.turns.take turn)) i)
variable (ask : I.Ask) (piece : I.Part → ℕ → Option SlotOpening) (seat : I.Package → Option ℕ) (limits : Limits I.Mode) (claims : Claims I D)
/-- **With tries.** -/
def ServesByTries (may : I.Mode → Prop) (keeps : I.Mode → List ClientRequest → Prop) (simulator : BitsSimulator (trying I) N (Option D)) (service : Service (trying I)) (error : ℝ≥0∞) : Prop :=
  Serves (service.withBits (I := trying I) ask piece (·.bind seat)) (triedLimits limits) (claims.tried keeps) (ServedByTries Served may) simulator error
/-- **With held work**, up to 2^39 turns. -/
def ServesWithHeldWork (simulator : (turns : ℕ) → BitsSimulator (holding I W) N (Option D)) {count : ℕ} (services : Fin (count + 1) → Service I) (error : ℝ≥0∞) : Prop := ∀ (work : Work services W) (turns : ℕ) keys, turns ≤ 2 ^ 39 →
  Serves (Service.withBits (I := holding I W) ask piece (·.bind seat) (Service.underRule endRule <| fromKeys keys <| drawnService fun c => withheld (services c) limits.batches (work.1 c))) (heldLimits W limits turns)
    (claims.held W) (ServedWhenReleased Served limits.batches) (simulator turns) (error + (if keys.isSome then heldPrice turns else 0) + turns / 2 ^ 166)
end TwoParty
