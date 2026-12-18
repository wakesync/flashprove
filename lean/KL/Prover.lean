-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Prover.lean: the honest provers that plans make, the function's third debt, and what is told. -/
import KL.Plan
import Face.IopCompileHides
import Face.IopCompileComplete
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

variable {p : ℕ} [Big p]
def visible (z : State) (σ : Leaves (ZMod p)) : Leaves (ZMod p) := fun i => if i ∈ z.shown then σ i else 0
def allPass (cfg : Config) (z : State) (σ : Leaves (ZMod p)) (ρ : Coins (ZMod p)) : Prop := (z.checks.filter (·.shared cfg)).all (·.check (visible z σ) ρ)

/-- The prover of a plan, with a witness and random leaves. It holds all leaves, and ends in a result and the bit that keeps the attempt. -/
def prover {α : Type} (cfg : Config) (G : Ground p) (ω : Leaves (ZMod p)) (rand : ℕ → List ℕ → List ℕ → ZMod p)
    (result : Leaves (ZMod p) → Coins (ZMod p) → α) (keeps : State → Leaves (ZMod p) → Coins (ZMod p) → Prop) :
    List Act → List Move → State → Leaves (ZMod p) → Coins (ZMod p) → Iop.Prover ℕ α
  | [], _, z, σ, ρ => .done (result (visible z σ) ρ) (keeps z σ ρ)
  | .own id how :: as, ms, z, σ, ρ => prover cfg G ω rand result keeps as ms z (update σ id (how.val ω rand σ ρ)) ρ
  | .next keep _ :: as, m :: ms, z, σ, ρ => let rest := prover cfg G ω rand result keeps as ms ((step cfg z m).getD z)
    match m with
    | .draw _ counts made _ => .toss counts.sum fun coins => rest (make G (rawOf counts coins) made σ) (drawAt ρ z.now (coinsOf p (rawOf counts coins)))
    | .query _ f M s i _ => .answer [f] (placesOf (σ M) (s.top + 1) (i.top + 1)) (rest (act G σ ρ m) ρ)
    | .send id shape => .message (writeAt (width id) shape (σ id)) (rest σ ρ)
    | .commit id n rows => .oracle id ⟨n, width id * rows⟩ (columnAt (width id) rows (σ id)) (rest σ ρ)
    | _ => rest (if keep then σ else act G σ ρ m) ρ
  | _ :: as, ms, z, σ, ρ => prover cfg G ω rand result keeps as ms z σ ρ

abbrev Texts : Type := List (List Token × List Token)
/-- The honest side of a function: the branch of given weights, its tables, the batches that it takes, any weights for the simulator,
and the branch that proves a batch, which may depend on the batch. -/
structure Witness (S : System p) where
  branch : S.Weights → ℕ
  once : S.Weights → Leaves (ZMod p)
  batch : S.Mode → S.Weights → Texts → Leaves (ZMod p)
  admits : S.Mode → List ClientRequest → Prop
  blank : S.Weights
  side : S.Mode → S.Weights → Texts → ℕ := fun _ w _ => branch w
  side_lt : ∀ mode w texts, branch w < S.batch.rules.length → side mode w texts < S.batch.rules.length := by exact fun _ _ _ h => h

namespace System
variable (S : System p) (H : Plans) (W : Witness S)
def relation (w : S.Weights) (mode : S.Mode) (prompt output : List Token) : Prop :=
  S.claim mode w.1 prompt output ∧ S.wellFormed prompt output ∧ ∀ slot < S.slots, (S.input mode slot prompt output).isSome
def texts (requests : List ClientRequest) : Texts := requests.map fun request => (request.prompt, request.output)
/-- A witness beside the weights and the public data. -/
def beside (batch : Bool) (data : Leaves (ZMod p)) (w : S.Weights) (ω : Leaves (ZMod p)) : Leaves (ZMod p) := fun i =>
  if i = wts then w.1 else if i ∈ (S.part batch).book.base then data i else ω i
/-- **The function's third debt**: all weights of the format have a branch whose one-time rules and promises some tables meet, and so has every batch that is taken;
those that read a client's leaves are met for each request in the relation. -/
def Total : Prop := ∀ w : S.Weights, W.branch w < S.batch.rules.length ∧
  (H.owed S.toPrograms false (W.branch w)).Holds S.toGround (S.beside false S.onceData w (W.once w)) 0 0 ∧
  ∀ mode requests, W.admits mode requests ∨ requests = [] → requests.length ≤ S.slots ∧
    let ω := S.beside true (S.batchData mode) w (W.batch mode w (texts requests)); let owed := H.owed S.toPrograms true (W.side mode w (texts requests))
    (∀ P : Props, P.sub owed → (∀ i ∈ P.ids, i ∉ (S.cfg true).own) → P.Holds S.toGround ω 0 0) ∧
    ∀ slot, ∀ text ∈ (texts requests)[slot]?, S.relation w mode text.1 text.2 → ∀ mine ∈ S.input mode slot text.1 text.2,
      owed.Holds S.toGround (withOwn (S.cfg true) ω mine) 0 0

abbrev Drawn (_ : System p) (H : Plans) : Type := Tape p H.slots H.size
def tailOf (drawn : S.Drawn H) (slot : ℕ) := tapeLeaf drawn slot [S.tail - 1, S.rows - 1]
def startOnce (w : S.Weights) (drawn : S.Drawn H) (point : Bytes) : Leaves (ZMod p) := let τ := S.tailOf H drawn; fun i =>
  if i = given then S.wordOf (τ 0) w.1 false else if i = givenVal then S.rowsOf (τ 0) w.1 else if i = wts then w.1 else if i = copy then S.wordOf (τ 1) w.1
  else if i = tail₀ then τ 0 else if i = tail₁ then τ 1 else if i = copyVal then S.rowsOf (τ 1) w.1
  else S.seen false S.onceData (samplePoints p point) (answersF S.code S.rows (samplePoints p point) (S.rowsOf (τ 0) w.1)) i
def startBatch (mode : S.Mode) (w : S.Weights) (drawn : S.Drawn H) (index : Bytes) : Leaves (ZMod p) := let τ := S.tailOf H drawn 1; fun i =>
  if i = given then S.wordOf τ w.1 else if i = givenVal then S.rowsOf τ w.1 else if i = wts then w.1 else S.seenBatch mode index i
def hoped (plan : Plan) (σ : Leaves (ZMod p)) : Prop := ∀ d ∈ plan.hopes, d.Holds S.toGround σ
/-- With "hoping" the bit says only whether the hopes came true. -/
def attemptOnce (hoping : Bool) (w : S.Weights) (drawn : S.Drawn H) (second : Bool) (point : Bytes) : Iop.Prover ℕ (Bytes × (ℕ → Bytes)) :=
  let plan := H.plan false second (W.branch w)
  prover (S.cfg false) S.toGround (W.once w) (tapeLeaf drawn) (fun σ _ => (S.index (S.offline second) σ, fun _ => []))
    (fun z σ ρ => if hoping then S.hoped plan σ else allPass (S.cfg false) z σ ρ) plan.acts (S.offline second).moves (S.start false) (S.startOnce H w drawn point) 0
/-- A client's mask, from the tape and the batch's branch. -/
def maskOf (mode : S.Mode) (w : S.Weights) (tape : S.Drawn H) (texts : Texts) (slot : ℕ) (text : List Token × List Token) : Bytes :=
  let plan := H.plan true false (W.side mode w texts)
  writeLeaf S.maskShape (bodyVal (withOwn (S.cfg true) (fun i => (plan.randoms.lookup i).elim (S.batchData mode i) fun q => tapeLeaf tape q.1 q.2)
    ((S.input mode slot text.1 text.2).getD 0)) 0 plan.maskParams [] plan.maskBody)
def attemptBatch (hoping : Bool) (mode : S.Mode) (w : S.Weights) (drawn tape : S.Drawn H) (texts : Texts) (index : Bytes) (second : Bool) : Iop.Prover ℕ (Outcome p) :=
  let plan := H.plan true second (W.side mode w texts)
  prover (S.cfg true) S.toGround (W.batch mode w texts) (tapeLeaf tape) (fun σ ρ => (second, σ, ρ))
    (fun z σ ρ => if hoping then S.hoped plan σ else allPass (S.cfg true) z σ ρ ∧ ∀ slot, ∀ text ∈ texts[slot]?, S.relation w mode text.1 text.2 →
      S.holds mode (second, visible z σ, ρ) slot (S.maskOf H W mode w tape texts slot text) text.1 text.2)
    plan.acts (S.online second) (S.start true) (S.startBatch H mode w drawn index) 0

variable (T : ServiceTypes) (proof : T.Package → ProofFiles)
abbrev honestTypes : ServiceTypes := S.types { T with Randomness := S.Drawn H } proof
def provers (hoping : Bool) : Iop.Provers (T := S.honestTypes H T proof) S.family S.Weights fun _ => S.Drawn H where
  secrets _ w := w
  randomness drawn := S.tailOf H drawn 0
  committers w drawn := ⟨⟨w, S.tailOf H drawn 0, fun _ _ => column S.rows (S.wordOf (S.tailOf H drawn 1) w.1), fun _ => S.attemptOnce H W hoping w drawn⟩, fun _ h => nomatch (show none = some _ from h)⟩
  holds _ _ _ := ⟨rfl, rfl⟩
  prover mode w drawn tape texts :=
    { copy := 1
      entry := fun slot => let text := texts.getD slot ([], []); ⟨S.maskOf H W mode w tape texts slot text, List.replicate 20 0, [], text.1, text.2⟩
      attempt := fun _ data _ second => ([0, second.toUInt8], S.attemptBatch H W hoping mode w drawn tape texts data.1 second) }
  slot _ i := i
/-- Uniform tapes; all weights of the format are valid, whatever their branch; a client's mask follows from its check. -/
def laws (first : S.Mode) (hoping : Bool) : Iop.Hiding (S.provers H W T proof hoping) Unit where
  sample := PMF.uniformOfFintype (S.Drawn H)
  tape _ := PMF.uniformOfFintype (S.Drawn H)
  first := first
  relation := S.relation
  reports _ _ _ _ := []
  verdictOf _ := none
  Valid _ := True
  blank := W.blank
  masks mode (outcome : Outcome p) slot prompt output := (S.input mode slot prompt output).map fun mine =>
    (writeLeaf S.maskShape (bodyVal (withOwn (S.cfg true) outcome.2.1 mine) outcome.2.2 H.view.maskCheck.1 [] (H.view.maskCheck.2.map Term.neg)), List.replicate 20 0)
  verdictMasks _ _ _ _ := []
/-- What colluding clients are told: whether their requests are in the relation, and their numbers. -/
def leak (w : S.Weights) (batch : Batch S.Mode) : PMF (BatchLeak Unit) := let corrupted := batch.members.zipIdx.filter (·.1.2)
  PMF.pure ((corrupted.map fun member => decide (S.relation w batch.mode member.1.1.prompt member.1.1.output), corrupted.map (·.2)), [])
/-- First attempts are dropped, or with "hoping" their hopes fail (a check sum overflows), with chance at most ε. -/
def Rare (first : S.Mode) (hoping : Bool) (ε : ℝ≥0∞) : Prop := let honest := (S.laws H W T proof first hoping).honest
  (∀ w coins, ∑' drawn, honest.sample drawn * ((honest.held first w [] coins drawn).map (·.attempt.dropped)).sum ≤ ε) ∧
  ∀ before : Iop.Before _ _, W.admits before.batch.mode (before.batch.members.map (·.1)) ∨ before.batch.members = [] →
    (S.laws H W T proof first false).honest.KeptOffline before.batch.mode before.secrets before.string before.coins before.randomness →
    ∑' tape, honest.tape before.batch.mode tape * (honest.attempt before tape).2.dropped ≤ ε
end System
end KL
