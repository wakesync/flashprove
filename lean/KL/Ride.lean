-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Ride.lean: a service whose start also shows further commitments (roots), each with one proof on its copy and a copy of the service; what hiding asks of them; the simulator. -/
import KL.RideNear
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Ride
open VerifiableInference
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm

/-- A root with its committer, and a batch of one slot on the root's copy and one of the service's: the second if the root stands in front, else the first. Salts come from two tables. -/
structure Rider (N Secrets Randomness : Type) where
  (Root Drawn Tape Outcome : Type)
  part : Committed N Root
  front : Bool
  /-- Its string, from the service's. -/
  pick : List Bytes → List Bytes
  configuration : Bytes
  label : String
  /-- The request, as its seal hashes it. -/
  (head text : Bytes)
  draw : RA Drawn
  tape : RA Tape
  (trees leaves width : ℕ)
  secret : Secrets → Root
  randomness : Secrets → Drawn → part.Randomness
  copy : Secrets → Drawn → List Bytes → Leaves
  /-- The one-time proof behind the seal's opening. -/
  behind : Secrets → Drawn → List Bytes → Bytes → Bool → Strategy N ((Bytes × (ℕ → Bytes)) × Bool)
  masks : Secrets → Tape → Bytes × Bytes × Bytes
  attempts : Secrets → Randomness → Drawn → Tape → List Bytes → Bytes × Bytes → Bytes × Bytes → Attempts N Outcome
  /-- Names for the simulator's wider proof. -/
  (once later : N → N)
/-- The root's ID; its two files, the proof, the receipt and the report. -/
abbrev Made : Type := Commitment × List Bytes
abbrev zeros : Bytes := littleEndian 32 0
/-- The root over one slot, its client's file and its report. -/
def sealing (head text : Bytes) (s : Seat) : DA (Bytes × Bytes × Bytes) := do
  let reply ← hash (tagged 23 (s.replySalt ++ s.replyMask))
  let request ← hash (tagged 6 (s.salt ++ s.masks ++ head ++ reply ++ text))
  let name ← hash (tagged 26 (s.nameSalt ++ zeros))
  let verdict ← hash (tagged 24 (s.verdictSalt ++ s.verdictMasks))
  pure (← hash (tagged 22 (request ++ name ++ verdict)), [0] ++ littleEndian 4 0 ++ name ++ verdict ++ s.salt ++ s.masks ++ s.replySalt ++ s.replyMask,
    littleEndian 4 0 ++ request ++ name ++ s.verdictSalt ++ s.verdictMasks)

namespace Rider
variable {N Secrets Randomness : Type} [DecidableEq N] (R : Rider N Secrets Randomness)
abbrev Own : Type := ((R.Drawn × R.Tape) × Salts) × Salts
def own : RA R.Own := withSalts (withSalts (R.draw.bind fun d => R.tape.bind fun t => .done (d, t)) R.trees R.leaves 32) R.trees R.leaves 40
def order {α : Type} (root shared : α) : α × α := bif R.front then (root, shared) else (shared, root)
def shared {α : Type} (both : α × α) : α := bif R.front then both.2 else both.1
variable (x : Secrets) (r : Randomness) (o : R.Own) (string : List Bytes)
def committer (d : R.Drawn) : R.part.Prover :=
  ⟨R.secret x, R.randomness x d, fun s _ => R.copy x d s, fun s _ point second => ([0, second.toUInt8], .answer [R.part.sealName] [0] false (R.behind x d s point second))⟩
def root : R.part.salted.Prover := (R.committer x o.1.1.1).salted o.1.2
def seat : Seat := let m := R.masks x o.1.1.2; ⟨[], [], o.2 (0, 0, 0), m.1, o.2 (0, 0, 1), m.2.1, o.2 (1, 0, 0), m.2.2, o.2 (1, 0, 1)⟩
def tries (root shared : Bytes × Bytes) : Attempts N R.Outcome := let d := R.order root shared; (R.attempts x r o.1.1.1 o.1.1.2 (R.pick string) d.1 d.2).salted o.2
def stated (root shared slot options : Bytes) : Bytes := let s := R.order root shared; R.configuration ++ (s.1 ++ options ++ slot ++ zeros ++ s.2)
/-- **The files**, beside a release of the service. -/
def make (shared : Release N) : DA Made := do
  let root ← R.part.salted.release (R.pick string) (R.root x o)
  let (slot, client, report) ← sealing R.head R.text (R.seat x o)
  let trees := R.order (root.trees 1) (shared.trees 1)
  let (options, proof, _) ← (R.tries x r o string (root.data 1) (shared.data 1)).write true R.label (R.stated (← root.statement 1) (← shared.statement 1) slot) (trees.1 ++ trees.2)
  pure (root.commitment, [root.weightsFile, root.namesFile 1, options ++ slot ++ zeros ++ proof, client, report])

/-! ## The wider proof, which no party runs -/
def anchor : Leaves := R.part.salted.leaf (R.pick string) (R.root x o).secret (R.root x o).randomness
def answer (point : Bytes) : Bytes × Bytes := R.part.salted.answer (R.pick string) (R.root x o).secret (R.root x o).randomness point
def first (point : Bytes) := (R.behind x o.1.1.1 (R.pick string) point false).salted (o.1.2 ⟨2, ·⟩)
def told (s : Seat) : Bytes := s.salt ++ s.replySalt ++ s.verdictSalt ++ s.nameSalt ++ s.masks ++ s.replyMask ++ s.verdictMasks
/-- The root's words, its proof and the batch's in one transcript, each behind 32 bytes that no file holds. -/
def wide (g : ℕ → Bytes) (shared : Bytes × Bytes) : Strategy N (Unit × Bool) :=
  .oracle (R.once R.part.anchor.1) R.part.anchor.2 (R.anchor x o string) <| .message (g 0) <| .coins 1 fun coins => let point := coins.headD []
  .oracle (R.later R.part.copy.1) R.part.copy.2 ((R.root x o).copy (R.pick string) 1) <| .message ((R.answer x o string point).1 ++ (R.answer x o string point).2 ++ g 1) <| .answer [] [] false <|
  ((R.first x o string point).rename R.once).andThen fun a => let next := R.tries x r o string (a.1.1, a.1.2 1) shared false
  .message (told (R.seat x o) ++ next.1 ++ g 2) <| .answer [] [] false <| (next.2.rename R.later).andThen fun b => .done ((), a.2 && b.2)
/-- What a batch takes over from a commitment's files. -/
def _root_.FlashProve.Compiler.Ride.statementOf (index : ℕ) (c : Commitment) (weights names : Bytes) : DA Bytes := do
  pure (digestBytes c ++ (← hash (tagged 9 (weights.take (66 + index)))) ++ (← hash (tagged 9 names)))
/-- **Cuts the wider proof** into the files, and names the inputs to redirect. -/
def cut (shared : Bytes) (start : Transcript) : Reading (Made × List Redirect) := do
  let anchor ← read 32
  let before ← start.absorb "root" anchor
  let g₀ ← read 32
  let after ← chain before.state "m" g₀
  let point ← (Cell.coin 0).value after.state
  let copy ← read 32
  let before' ← after.absorb "root" copy
  let salt ← read 32
  let answer ← read R.part.answerLength
  let g₁ ← read 32
  let after' ← chain before'.state "m" (salt ++ answer ++ g₁)
  let sealed ← R.part.sealShape.rule.hash 0 salt (anchor ++ point ++ answer)
  let c ← R.part.commitment sealed
  let above ← hash (tagged 21 copy)
  let file := salt ++ (anchor ++ point ++ answer) ++ (← get)
  set file
  let (index, last) ← (R.part.rounds (R.pick string) [0, 0]).walk after' [(R.part.anchor.1, R.part.anchor.2, anchor), (R.part.sealName, R.part.sealShape, sealed)]
  let weights := [0, 0] ++ sealed ++ above ++ index ++ file.take (file.length - (← get).length)
  let s₀ ← read 40; let s₁ ← read 40; let s₂ ← read 32; let s₃ ← read 32; let m₀ ← read R.width; let m₁ ← read 20; let m₂ ← read R.width
  let seat : Seat := ⟨[], [], s₀, m₀, s₁, m₁, s₂, m₂, s₃⟩
  let options ← read 2
  let g₂ ← read 32
  let (slot, client, report) ← sealing R.head R.text seat
  let own ← statementOf R.part.indexLength c weights (littleEndian 4 1 ++ copy)
  pure ((c, [weights, littleEndian 4 1 ++ copy, options ++ slot ++ zeros ++ (← get), client, report]),
    [(chainInput zeros R.part.sampleLabel (anchor ++ R.part.sampleFrame), chainInput before.state "m" g₀),
     (chainInput zeros R.part.label (R.part.configuration ++ ([0, 0] ++ sealed ++ above)), chainInput before'.state "m" (salt ++ answer ++ g₁)),
     (chainInput zeros R.label (R.stated own shared slot options), chainInput last.state "m" (last.pending ++ (told seat ++ options) ++ g₂))])
end Rider

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report ι : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (R : ι → Rider (protocol honest.first).Name Secrets T.Randomness) (l : List ι)
abbrev released (x : Secrets) (r : T.Randomness) := (protocol honest.first).release (honest.committers honest.first x r)
def makeAll (x : Secrets) (r : T.Randomness) (owns : List (Σ i, (R i).Own)) : DA (List Made) := do
  let both ← released honest x r
  let string ← drawString (protocol honest.first).randomString
  owns.mapM fun o => (R o.1).make x r o.2 string ((R o.1).shared both)
/-- **The service with roots**: the start also shows the files of the listed riders. -/
def service (x : Secrets) : Service (proofsOnly T.Mode (List ProofFiles × List Made) Report) :=
  { honest.service x with
    start := do
      let s ← (honest.service x).start
      let owns ← l.mapM fun i => (R i).own.bind fun o => .done ⟨i, o⟩
      pure (s.1, (s.2.1, ← (makeAll honest R x s.2.2.1 owns).asExperimentStep), s.2.2) }

abbrev types (T : ServiceTypes) (ι : Type) : ServiceTypes := { T with Mode := T.Mode ⊕ ι }
abbrev oneSlot {W S V : Type} (p : Protocol W S V) : Protocol W S V :=
  { p with Outcome := Unit, slots := 1, rounds := fun _ _ _ _ => .reject, maskLength := fun _ => 0, holds := fun _ _ _ _ _ _ _ => false, verdict := fun _ _ _ => none }
abbrev family (ι : Type) : T.Mode ⊕ ι → Protocol T.Weights Safeguard Verdict | .inl m => protocol m | .inr _ => oneSlot (protocol honest.first)
abbrev Reel : T.Mode ⊕ ι → Type | .inl m => Tape m | .inr i => ((R i).Own × (ℕ → Bytes)) × Salts
def blankSeat (ρ : Salts) (slot : ℕ) : Seat := ⟨[], [], ρ (0, slot, 0), [], ρ (0, slot, 1), [], ρ (1, slot, 0), [], ρ (1, slot, 1)⟩
def wideProver (i : ι) (x : Secrets) (r : T.Randomness) (t : Reel honest R (.inr i)) : (oneSlot (protocol honest.first)).Prover :=
  ⟨1, zeros, blankSeat t.2, fun string a b second => if second then ([], .done ((), true)) else ([0, 0], (R i).wide x r t.1.1 string t.1.2 ((R i).shared (a, b)))⟩
/-- **The wider honest side**, with a mode for each rider. A second attempt there writes a short file. -/
def wider : Honest (T := types T ι) (family honest ι) Secrets (Reel honest R) Report where
  committers | .inl m, x, r => honest.committers m x r | .inr _, x, r => ⟨(honest.committers honest.first x r).model, (honest.committers honest.first x r).safeguard⟩
  strategy | .inl m, x, r, t, texts => honest.strategy m x r t texts | .inr i, x, r, t, _ => wideProver honest R i x r t
  slot {m} := match m with | .inl _ => honest.slot | .inr _ => fun _ i => i
  seededTape | .inl m => honest.seededTape m | .inr i => withSalts ((R i).own.bind fun o => (drawList 3 32).bind fun g => .done (o, g)) 2 2 40
  sample := honest.sample
  first := .inl honest.first
  relation x | .inl m => honest.relation x m | .inr _ => fun _ _ => False
  reports x | .inl m => honest.reports x m | .inr _ => fun _ _ => []
  verdictOf := honest.verdictOf
  Valid := honest.Valid
  blank := honest.blank
  masks | .inl m => honest.masks m | .inr _ => fun _ _ _ _ => none
  verdictMasks | .inl m => honest.verdictMasks m | .inr _ => fun _ _ _ => []
/-- Reads a wider batch. -/
def cutOne (c : Commitment) (files : ProofFiles) (i : ι) (file : Bytes) : DA (Made × List Redirect) := do
  let p := protocol honest.first
  let string ← drawString p.randomString
  let both := (← statementOf p.model.indexLength c files.weights files.names, ← statementOf (p.safeguard.elim 0 (·.indexLength)) files.safeguardCommitment files.safeguardWeights files.safeguardNames)
  let start ← chain zeros p.label (p.configuration ++ both.1 ++ file.take 66 ++ both.2)
  pure (((← ((R i).cut string ((R i).shared both) start (file.drop 66)).run).map (·.1)).getD ((c, []), []))
def cutting : Extension (proofsOnly (T.Mode ⊕ ι) (List ProofFiles) Report).ahead (proofsOnly T.Mode (List ProofFiles × List Made) Report) where
  State := List Redirect
  mode := .inl
  start c published := ((l.zip published.2).mapM fun z => cutOne honest R c z.2.1 z.1 z.2.1.batch).asExperimentStep.bind fun all => .done ((published.1, all.map (·.1)), all.flatMap (·.2))
  query state input := .query ((state.lookup input).getD input) fun answer => .done (answer, state)
  batch state shown := .done (shown.2.1, fun i => (shown.2.2[i]?.map (·.2)).getD default, state)
  asks _ _ := some
  part state _ _ below := .done (below, state)
/-- **The simulator**: the compiler's at the wider side, under the extension. -/
def simulator : ServiceSimulator (proofsOnly T.Mode (List ProofFiles × List Made) Report) (List Bool × List ℕ) (List Report) :=
  ((wider honest R).simulator.ahead (l.map Sum.inr) ([], [])).extend (cutting honest R l).remembering

/-! ## What is asked -/
section
variable {N α : Type}
/-- On every path so many oracles and tosses. -/
def _root_.FlashProve.Compiler.Strategy.Counts : Strategy N α → ℕ → ℕ → Prop
  | .done _, o, k => o = 0 ∧ k = 0
  | .message _ next, o, k | .answer _ _ _ next, o, k => next.Counts o k
  | .oracle _ _ _ next, o, k => 0 < o ∧ next.Counts (o - 1) k
  | .coins _ next, o, k | .draw _ next, o, k => 0 < k ∧ ∀ values, (next values).Counts o (k - 1)
  | .work _ next, o, k => ∀ found, (next found).Counts o k
/-- No answer has the name, and a search that fails drops the attempt. -/
def _root_.FlashProve.Compiler.Strategy.Tidy (name : Option N) : Strategy N (α × Bool) → Prop
  | .done _ => True
  | .message _ next | .oracle _ _ _ next => next.Tidy name
  | .answer names _ _ next => (∀ a ∈ name, a ∉ names) ∧ next.Tidy name
  | .coins _ next | .draw _ next => ∀ values, (next values).Tidy name
  | .work _ next => (next false).Always (¬ ·.2) ∧ (next true).Tidy name
/-- A first attempt is regular and small. -/
structure Neat [DecidableEq N] (s : Strategy N (α × Bool)) (name : Option N) (trees : List (N × TreeShape)) (shapes : List TreeShape) (moves asks : ℕ) : Prop where
  regular : s.Regular trees 0
  tidy : s.Tidy name
  even : s.EvenLeaves
  sends : s.Sends shapes
  short : ∀ τ given, (s.play τ given [] []).moves.length ≤ moves ∧ (s.play τ given [] []).sent.length ≤ moves
  asks : ∀ t trees file, Few (s.run t trees file) asks Any
end
namespace Rider
variable {N Secrets Randomness : Type} [DecidableEq N] (R : Rider N Secrets Randomness)
/-- The first inputs of its point, its one-time proof and its batch. -/
def Opens (k : Fin 3) (y : BitString) : Prop := ∃ d : Bytes, match k with
  | 0 => d.length = 32 ∧ y = chainInput zeros R.part.sampleLabel (d ++ R.part.sampleFrame)
  | 1 => y = chainInput zeros R.part.label (R.part.configuration ++ d)
  | 2 => y = chainInput zeros R.label (R.configuration ++ d)
/-- The form, beside copies of these names and shapes. -/
structure Form (Valid : Secrets → Prop) (copies : (N × TreeShape) × N × TreeShape) (moves asks : ℕ) : Prop where
  draws : R.draw.QueryBound 0 ∧ R.tape.QueryBound 0
  plain : R.part.copies = 1 ∧ R.part.publicFiles = [] ∧ R.part.sealName ≠ R.part.anchor.1
  names : R.once.Injective ∧ R.later.Injective ∧ (∀ a b, R.once a ≠ R.later b) ∧ (∀ a, R.once a ≠ copies.1.1 ∧ R.once a ≠ copies.2.1) ∧ copies.1.1 ≠ copies.2.1 ∧
    (∀ a, R.later a ≠ (R.shared copies.swap).1) ∧ R.later (R.shared copies).1 = (R.shared copies).1 ∧ R.part.copy.1 ≠ (R.shared copies).1
  words : ∀ x d s, Salted (R.part.anchor.1, R.part.anchor.2, R.part.leaf s (R.secret x) (R.randomness x d)) ∧ Salted (R.part.copy.1, R.part.copy.2, R.copy x d s)
  table : 2 ≤ R.trees ∧ 2 ≤ R.leaves ∧ R.part.anchor.2.leaves ≤ R.leaves ∧ R.part.copy.2.leaves ≤ R.leaves
  builds : ∀ leaves, Few (R.part.anchor.2.build leaves) asks Any ∧ Few (R.part.copy.2.build leaves) asks Any
  once : ∃ shapes o k, FitTable shapes R.trees R.leaves ∧ ∀ x d s point, Neat (R.behind x d s point false) R.part.sealName [R.part.anchor] shapes moves asks ∧ (R.behind x d s point false).Counts o k
  batch : ∃ shapes, FitTable shapes R.trees R.leaves ∧ ∀ x r d t s a b, let both := R.order R.part.copy (R.shared copies)
    (R.attempts x r d t s a b false).1.length = 2 ∧ Neat (R.attempts x r d t s a b false).2 none [both.1, both.2] shapes moves asks
  lengths : ∀ x t, let m := R.masks x t; m.1.length = R.width ∧ m.2.1.length = 20 ∧ m.2.2.length = R.width
  accepts : ∀ x o s (root point : Bytes), Valid x → (∀ i, (o.1.2 i).length = 32) → root.length = 32 → point.length = 32 → (R.answer x o s point).2.length = R.part.answerLength ∧
    (R.part.rounds (R.pick s) [0, 0]).Accepts (¬ ·.2) (fun a index => index = a.1.1 ∧ index.length = R.part.indexLength ∧ a.1.2 1 = []) (.answer [R.part.sealName] [0] false (R.first x o s point))
      [(R.part.anchor.1, R.part.anchor.2, R.anchor x o s), (R.part.sealName, R.part.sealShape, fun _ => ((R.answer x o s point).1, root ++ point ++ (R.answer x o s point).2))]
  check : ∀ s t a b, Few ((R.part.rounds s [0, 0]).run t [(R.part.anchor.1, R.part.anchor.2, a), (R.part.sealName, R.part.sealShape, b)]) asks Any
  labels : ∀ label ∈ [R.part.sampleLabel, R.part.label, R.label], Fit label ∧ label ∉ innerLabels
def held (x : Secrets) (d : R.Drawn) (s : List Bytes) (c : SetupCoins) : Held N := (R.committer x d).held (R.pick s) c
def only (places : Finset ℕ) (n : ℕ) : Finset ℕ := if n = 0 then ∅ else places
/-- A copy's index and values, and its contents at the places. -/
def seen (one : Offline N) (places : Finset ℕ) : (Bytes × Bytes) × (ℕ → Bytes) := (one.data 1, (one.at fun _ => places).table 1)
variable (x : Secrets) (r : Randomness) (d : R.Drawn) (s : List Bytes) (c : SetupCoins) (H : Held N × Tosses) (τ : Tosses) (t : R.Tape)
def attempt := let a := R.order (((R.held x d s c).offline c.tosses).data 1) ((H.1.offline H.2).data 1); R.attempts x r d t (R.pick s) a.1 a.2 false
def play := let a := R.order ((R.held x d s c).copy 1) (H.1.copy 1); (R.attempt x r d s c H t).2.play τ [a.1, a.2] [] []
def view := ((R.attempt x r d s c H t).1, (R.play x r d s c H τ t).moves, R.masks x t)
/-- **Honest-verifier zero knowledge** of the root, and of the batch where the service's commitments are ready. -/
structure Hides (Starts : Secrets → List Bytes → Prop) (Ready : Secrets → List Bytes → Randomness → Held N × Tosses → Prop) (opens : ℕ) (abort guess : ℝ≥0∞) where
  offline : List Bytes → SetupCoins → PMF (Offline N)
  places : List Bytes → Tosses → Finset ℕ × Finset ℕ
  online : List Bytes → Tosses → (Bytes × Bytes) × (ℕ → Bytes) → (Bytes × Bytes) × (ℕ → Bytes) → PMF (Bytes × List (Move N) × Bytes × Bytes × Bytes)
  root : ∀ x s c τ, Starts x s → Dominated (lawOf R.draw) (fun d => ((R.held x d s c).play c.tosses).result.2) (fun d => ((R.held x d s c).offline c.tosses).at (only (places s τ).1))
    ((offline s c).map (·.at (only (places s τ).1)))
  few : ∀ s τ, (places s τ).2.card ≤ opens
  salted : ∀ x d s c position, ((R.held x d s c).play c.tosses).part position = none
  batch : ∀ x r d s c H τ, Ready x s r H → ((R.held x d s c).play c.tosses).result.2 → let kept t : Prop := (R.play x r d s c H τ t).result.2
    Dominated (lawOf R.tape) kept (R.view x r d s c H τ) (online s τ (seen ((R.held x d s c).offline c.tosses) (places s τ).1) (seen (H.1.offline H.2) (places s τ).2)) ∧
    Unguessable (lawOf R.tape) kept (R.view x r d s c H τ) (fun t => (R.play x r d s c H τ t).part) (fun t => (R.play x r d s c H τ t).Opens) guess ∧
    ∑' t, lawOf R.tape t * (R.attempt x r d s c H t).2.dropped ≤ abort
  drops : ∀ x s point, Starts x s → ∑' d, lawOf R.draw d * (R.behind x d (R.pick s) (digestBytes point) false).dropped ≤ abort
end Rider
variable (G : Committed (protocol honest.first).Name Safeguard) (has : (protocol honest.first).safeguard = some G)
/-- The commitment that rider i shares, after kept one-time proofs. -/
def Ready (i : ι) (x : Secrets) (s : List Bytes) (r : T.Randomness) (H : Held (protocol honest.first).Name × Tosses) : Prop := ∃ coins, honest.Starts x s ∧ r ∈ (lawOf honest.sample).support ∧ honest.KeptOffline honest.first x s coins r ∧
  let c := honest.committers honest.first x r; H = (R i).shared ((c.model.held s (coins 0), (coins 0).tosses), ((c.safeguard G has).held s (coins 1), (coins 1).tosses))
def Foreign (y : BitString) : Prop := ∃ i k, (R i).Opens k y
def Unlike {N A : Type} (part : Committed N A) : Prop := part.anchor.2.rule.saltLength ≠ 0 ∧ part.copy.2.rule.saltLength ≠ 0 ∧ part.publicFiles = [] ∧
  ∀ d, ¬ Foreign honest R (chainInput zeros part.label (part.configuration ++ d)) ∧ (d.length = 32 → ¬ Foreign honest R (chainInput zeros part.sampleLabel (d ++ part.sampleFrame)))
/-- The premises. -/
structure Given (leak : Secrets → VerifiableInference.Batch T.Mode → PMF (BatchLeak Report)) (admits : T.Mode → List ClientRequest → Prop) (bounds : HidingBounds) (sizes : ProverSizes) (abort : ℝ≥0∞) (moves asks : ℕ) where
  hides : honest.Hides leak admits bounds
  form : honest.Form admits sizes
  one : (protocol honest.first).model.copies = 1 ∧ G.copies = 1 ∧ (protocol honest.first).randomString.length ≤ asks
  shape : ∀ i, (R i).Form honest.Valid ((protocol honest.first).model.copy, G.copy) moves asks
  rides : ∀ i, (R i).Hides honest.Starts (Ready honest R G has i) bounds.opens abort bounds.guess
  /-- Riders read no salt of the service. -/
  salts : ∀ x s coins i replace, Held.Resalts replace → FreshIn (lawOf honest.sample)
    (fun r => ((honest.held honest.first x s coins r).map Held.trim, (honest.strategy · x r), fun i => (R i).attempts x r)) 32 fun salt both => (both.1.modify i (replace salt), both.2)
  apart : ∀ i j k k' y, (R i).Opens k y → (R j).Opens k' y → i = j ∧ k = k'
  unlike : ∀ m, Unlike honest R (protocol m).model ∧ (∀ part ∈ (protocol m).safeguard, Unlike honest R part) ∧ ∀ d, ¬ Foreign honest R (chainInput zeros (protocol m).label ((protocol m).configuration ++ d))
  even : ∀ m x r, (∀ s a b second, ((honest.committers m x r).model.attempts s a b second).2.EvenLeaves) ∧ (∀ part e s a b second, (((honest.committers m x r).safeguard part e).attempts s a b second).2.EvenLeaves) ∧
    ∀ t texts s a b second, ((honest.strategy m x r t texts).attempts s a b second).2.EvenLeaves
  turn : ∀ x r, Few (released honest x r) asks Any ∧ ∀ m t texts names, Few (honest.prove m x r t texts names) asks Any
def widerBounds (bounds : HidingBounds) (abort : ℝ≥0∞) : HidingBounds := { bounds with abort := bounds.abort + 2 * abort }
def widerSizes (sizes : ProverSizes) (moves asks : ℕ) : ProverSizes :=
  { sizes with moves := sizes.moves + (2 * moves + 8), states := sizes.states + 2 * (2 * moves + 8), oracles := sizes.oracles + (2 * moves + 2), batch := sizes.batch + (4 * asks + 12) }
end FlashProve.Compiler.Ride
