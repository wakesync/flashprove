-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Kits.lean: copies with their one-time proofs on common masters, as one service; what hiding asks; the simulator. -/
import KL.StarTop
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm

/-! ## Side by side, after a common draw -/
section
variable {n : ℕ} {I : Interface} {M : Fin n → Type} {N A B : Type} (draw : RA N)
def together (s : ∀ i, Service (I.moded (M i))) (a : ∀ i, N → RA (Commitment × I.Published × (s i).State)) : Service (I.all M) :=
  { Service.all s with start := draw.bind fun ν => (each (a · ν)).bind fun a => .done (default, fun i => ((a i).1, (a i).2.1), fun i => (a i).2.2, []) }
def programs (P : ∀ i, Program (I.moded (M i)) A B) (a : ∀ i, N → RA (Commitment × I.Published × (P i).State)) : Program (I.all M) A B :=
  { Program.all P with start := draw.bind fun ν => (each (a · ν)).bind fun a => .done (default, fun i => ((a i).1, (a i).2.1), fun i => (a i).2.2, []) }
end

/-! ## Batches on releases that are kept -/
section
variable {W G V : Type} (p : Protocol W G V) (lengths : ℕ × ℕ) (both : Release p.Name × Release p.Name) (s : List Bytes) (prover : p.Prover)
/-- Protocol.writeBatch and Protocol.prove, without public files. -/
def writeOn (seals : List Bytes) (retry : Bool) : DA (ProofFiles × List (List Bytes) × p.Outcome) := do
  let slots ← levels (← seals.mapM fun sealed => hash (tagged 22 sealed))
  let before := p.configuration ++ (← statementOf lengths.1 both.1.commitment both.1.weightsFile (both.1.namesFile prover.copy))
  let after := top slots ++ prover.free ++ (← statementOf lengths.2 both.2.commitment both.2.weightsFile (both.2.namesFile prover.copy))
  let (options, proof, outcome, _) ← (prover.attempts s (both.1.data prover.copy) (both.2.data prover.copy)).write retry p.label (before ++ · ++ after) (both.1.trees prover.copy ++ both.2.trees prover.copy)
  pure (⟨both.1.weightsFile, both.1.namesFile prover.copy, options ++ top slots ++ prover.free ++ proof, [], both.2.commitment, both.2.weightsFile, both.2.namesFile prover.copy⟩, slots, outcome)
def proveOn : DA (ℕ → ProofFiles × Bytes) := do
  let seals ← (List.range p.slots).mapM fun slot => p.seals (prover.seat slot) zeros
  let (files, slots, _) ← writeOn p lengths both s prover (seals.map fun (request, name, verdict) => request ++ name ++ verdict) true
  pure fun slot =>
    let seat := prover.seat slot
    let (request, name, verdict) := seals.getD slot default
    let client := [0] ++ littleEndian 4 slot ++ name ++ verdict ++ seat.salt ++ seat.masks ++ seat.replySalt ++ seat.replyMask
    let evidence := littleEndian 4 slot ++ request ++ name ++ seat.verdictSalt ++ seat.verdictMasks
    ({ files with client := client ++ neighbours slots [slot] }, evidence ++ neighbours slots [slot])
end
/-- The batch of Q on these commitments. -/
abbrev on {W G W' G' V : Type} (Q : Protocol W' G' V) (rounds : List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds ℕ Q.Outcome) (pieces : List Bytes) (a : Committed ℕ W) (b : Committed ℕ G) : Protocol W G V :=
  ⟨ℕ, Q.Outcome, Q.Proof, Q.files, pieces, a, some b, Q.configuration, Q.label, Q.slots, Q.prompts, rounds, Q.maskLength, Q.holds, Q.verdictMaskLength, Q.verdict⟩
/-- No link is made. -/
def idle {T : ServiceTypes} {G V X R : Type} {Tape} {P : T.Mode → Protocol T.Weights G V} (honest : Honest P X Tape R) : LinkStrategies P X Tape :=
  let none (N : Type) : LinkProver N := ⟨fun _ _ _ => ([], []), fun _ _ _ _ => ([0, 0], .done (([], fun _ => []), true))⟩
  ⟨fun _ => ⟨⟨"", fun _ _ => .reject⟩, ⟨"", fun _ _ => .reject⟩⟩, Unit, .done (), fun _ _ _ _ _ => (none _, none _), fun m x r _ => honest.strategy m x r⟩
/-- A commitment whose random choices are the contents of its anchor and the answers. -/
abbrev filled (P : Committed ℕ Unit) : Committed ℕ Unit := { P with Randomness := (ℕ → Bytes) × (Bytes → Bytes), leaf _ _ r place := ([], r.1 place), answer _ _ r point := ([], r.2 point) }
/-- The tail, and the salts of anchor and seal. -/
abbrev Master (Tail : Type) : Type := Tail × (ℕ → Bytes) × Bytes
def Master.onto {Tail : Type} (μ : Master Tail) (σ : Salts) : Salts := fun i => if i.1 = 0 then if i.2.1 = 0 then μ.2.1 i.2.2 else μ.2.2 else σ i
def half (c : Bool) (σ : Salts) : Salts := bif c then KL.upper σ else σ

/-! ## One copy of both words, with the proofs that tie them to their masters -/
structure Life (Report Tail : Type) where
  T : ServiceTypes
  (Safeguard Verdict Secrets : Type)
  Tape : T.Mode → Type
  Q : T.Mode → Protocol T.Weights Safeguard Verdict
  rounds : ∀ m, List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds ℕ (Q m).Outcome
  pieces : List Bytes
  model : Committed ℕ T.Weights
  guard : Committed ℕ Safeguard
  /-- Its batches, without salts. -/
  bare : Honest (fun m => on (Q m) (rounds m) pieces model guard) Secrets Tape Report
  told : Secrets → VerifiableInference.Batch T.Mode → BatchLeak Report
  admits : T.Mode → List ClientRequest → Prop
  (trees leaves batches : ℕ)
  part : Bool → Committed ℕ Unit
  put : (Bool → Tail) → T.Randomness → T.Randomness
  word : Bool → Secrets → Tail → List Bytes → ℕ → Bytes
  answer : Bool → Secrets → Tail → List Bytes → Bytes → Bytes
  copy : Bool → Secrets → T.Randomness → List Bytes → ℕ → Bytes
  tries : Bool → Secrets → Tail → T.Randomness → List Bytes → Bytes → Attempts ℕ (Bytes × (ℕ → Bytes))
  /-- The lists of places at which a kept attempt may open the master. -/
  asked : Bool → Tosses → List (List ℕ)
variable {Report Tail : Type}
namespace Life
variable (A : Life Report Tail)
abbrev protocol (m : A.T.Mode) := (on (A.Q m) (A.rounds m) A.pieces A.model A.guard).salted
abbrev types : ServiceTypes := { A.T with Randomness := A.T.Randomness × Salts }
abbrev honest := A.bare.ofUnsalted A.trees A.leaves
abbrev node : Node Report := ⟨A.types, _, _, _, _, A.protocol, A.honest, idle (T := A.types) A.honest, ⟨0, A.batches⟩, A.told, A.admits⟩
def prover (c : Bool) (x : A.Secrets) (t : Tail) (o : A.T.Randomness) (s : List Bytes) : (filled (A.part c)).Prover :=
  ⟨(), (A.word c x t s, A.answer c x t s), fun _ _ place => ([], A.copy c x o s place), fun _ _ => A.tries c x t o s⟩
def lengths : ℕ × ℕ := ((A.part false).indexLength, (A.part true).indexLength)
abbrev Kept : Type := List Bytes × Release ℕ × Release ℕ
def Kept.files (y : Kept) : List ProofFiles := [⟨y.2.1.weightsFile, y.2.1.namesFile 1, [], [], y.2.2.commitment, y.2.2.weightsFile, y.2.2.namesFile 1⟩]
abbrev Begun : Type := (A.T.Randomness × Salts) × Kept
def made (x : A.Secrets) (μ : Bool → Master Tail) (r : A.T.Randomness × Salts) : DA Kept := do
  let s ← drawString A.pieces
  let one c := (filled (A.part c)).salted.release s ((A.prover c x (μ c).1 r.1 s).salted ((μ c).onto (half c r.2)))
  pure (s, ← one false, ← one true)
def begin (x : A.Secrets) (μ : Bool → Master Tail) : RA A.Begun := A.honest.sample.bind fun r => (A.made x μ r).asExperimentStep.bind fun y => .done (r, y)
def any : A.Begun := ((lawOf A.honest.sample).support_nonempty.some, [], {}, {})
/-- Honest.service within the budget, on kept releases. -/
def service (x : A.Secrets) (y : A.Begun) : Service A.node.face where
  State := Kept × (A.node.service x).State
  start := .done (y.2.2.1.commitment, y.2.files, y.2, [], none, y.1, [])
  batch := fun (kept, turns, now, r, bitChecks) move requests => match move with
    | some mode => if A.node.budget.Allows turns move then (A.honest.seededTape mode).bind fun tape =>
      let texts := requests.map fun request => (request.prompt, request.output)
      (proveOn (A.protocol mode) A.lengths kept.2 kept.1 (A.honest.strategy mode x r tape texts)).asExperimentStep.bind fun files =>
      let shared := { (files 0).1 with client := [] }
      let seals (slot : ℕ) := if slot < (A.Q mode).slots then (digestIn (files slot).2 4, digestIn (files slot).2 36, digestIn (files slot).1.client 37) else default
      let own (i : ℕ) := (A.honest.slot tape i, if ∃ text ∈ texts[i]?, A.honest.relation x mode text.1 text.2 then some (files (A.honest.slot tape i)).1.client else none)
      .done (some (.inl (shared, (shared.batch.drop 2).take 32, seals)), fun i => some (own i), kept, turns ++ [.batch], now, r,
        bitChecks ++ [(shared, (List.range (A.Q mode).slots).map fun slot => (files slot).2, A.honest.reports x mode requests (A.honest.slot tape))])
      else .done (none, fun _ => none, kept, turns ++ [.refused], now, r, bitChecks)
    | none => .done (none, fun _ => none, kept, turns ++ [.refused], now, r, bitChecks)
  part σ t a := ((A.node.service x).part σ.2 t a).bind fun y => .done (y.1, σ.1, y.2)
/-- The draft of Honest.drafter, on kept releases. -/
def draft (kept : Kept) (r : A.T.Randomness × Salts) (mode : A.T.Mode) : RA (Draft (Σ m, (A.Q m).Outcome)) := (A.honest.seededTape mode).bind fun tape => (drawList (4 * (A.Q mode).slots) 32).bind fun drawn =>
  let sealAt (slot kind : ℕ) := digestIn (drawn (4 * slot + kind)) 0; let prover := A.honest.strategy mode A.bare.blank r tape []
  (writeOn (A.protocol mode) A.lengths kept.2 kept.1 prover ((List.range (A.Q mode).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (sealAt slot kind)) false).asExperimentStep.bind fun y =>
    .done ⟨y.1, top y.2.1, ⟨mode, y.2.2⟩, fun slot => ⟨sealAt slot 0, sealAt slot 1, sealAt slot 2, sealAt slot 3, (prover.seat slot).salt, (prover.seat slot).replySalt, neighbours y.2.1 [slot]⟩⟩
/-- The compiler's simulator (Star.Node.program), on kept releases of the blank secrets. -/
def program (y : A.Begun) : Program A.node.face (Option (List Bool × List ℕ)) (Option (List Report)) where
  State := Kept × A.node.program.State
  laid σ := σ.2.1
  start := .done (y.2.2.1.commitment, y.2.files, y.2, fun _ => none, [], (none, y.1), [])
  batch := fun (kept, table, turns, r, drafts) move requests told => match move, told with
    | some mode, some told => if A.node.budget.Allows turns move then (A.draft kept r.2 mode).bind fun draft => let fitted := A.node.fitted mode draft requests told
      .done (some (.inl (draft.files, draft.root, fun slot => let leaf := draft.slot slot; (leaf.requestSeal, leaf.nameSeal, leaf.verdictSeal))), fun i => some ((fitted.getD i default).map id (·.map (·.1))), kept,
        programAll table ((List.range (A.Q mode).slots).flatMap fun slot => ((fitted.lookup slot).join.map (·.2)).getD []), turns ++ [.batch], r, drafts ++ [(draft, none)])
      else .done (none, fun _ => none, kept, table, turns ++ [.refused], r, drafts)
    | _, _ => .done (none, fun _ => none, kept, table, turns ++ [.refused], r, drafts)
  part σ t a told := (A.node.program.part σ.2 t a told).bind fun y => .done (y.1, σ.1, y.2)
end Life
/-- Copies, masters, and for each master a copy whose texts name its size. -/
structure _root_.FlashProve.Compiler.Kits (Report Tail : Type) where
  (n k : ℕ)
  life : Fin n → Life Report Tail
  of : Fin n → Bool → Fin k
  maker : Fin k → Fin n × Bool
variable [Fintype Tail] [Nonempty Tail] (K : Kits Report Tail)
abbrev Secrets : Type := ∀ e, (K.life e).Secrets
abbrev first (j : Fin K.k) := (K.life (K.maker j).1).part (K.maker j).2
def master (Tail : Type) [Fintype Tail] [Nonempty Tail] (leaves : ℕ) : RA (Master Tail) := (CodeToy.uniform Tail).bind fun t => (drawList leaves 32).bind fun a => (drawBytes 32).bind fun b => .done (t, a, b)
def masters : RA (Fin K.k → Master Tail) := each fun j => master Tail (K.first j).anchor.2.leaves
abbrev face : Interface := nodes fun e => (K.life e).node
/-- **The service**: masters are drawn once; each copy is made, proved and served on its two. -/
def service (x : K.Secrets) : Service K.face := together (I := Ride.Linked Unit Report) K.masters (fun e => (K.life e).service (x e) (K.life e).any) fun e μ =>
  ((K.life e).begin (x e) (μ ∘ K.of e)).bind fun y => ((K.life e).service (x e) y).start
/-- **The simulator's program**: the same with the compiler's simulators. -/
def program : Program K.face (Option (List Bool × List ℕ)) (Option (List Report)) := programs (I := Ride.Linked Unit Report) K.masters (fun e => (K.life e).program (K.life e).any) fun e μ =>
  ((K.life e).begin (K.life e).bare.blank (μ ∘ K.of e)).bind fun y => ((K.life e).program y).start

/-! ## What is asked -/
/-- No leaf is hashed as a seal's. -/
def Off (shape : TreeShape) : Prop := ∀ tree padded, shape.rule = .salted tree padded → tree % 256 ≠ 0
def Aside {α : Type} : Strategy ℕ α → Prop
  | .done _ => True
  | .message _ next | .answer _ _ _ next => Aside next
  | .oracle _ shape leaves next => (shape.EvenAt leaves ∧ Off shape) ∧ Aside next
  | .coins _ next | .draw _ next => ∀ v, Aside (next v)
  | .work _ next => ∀ v, Aside (next v)
def toil (moves : List (Move ℕ)) : ℕ := (moves.map fun | .work bits => 2 ^ (bits + 9) | _ => 0).sum
namespace Life
variable (A : Life Report Tail)
def held (c : Bool) (x : A.Secrets) (t : Tail) (o : A.T.Randomness) (s : List Bytes) (z : SetupCoins) : Held ℕ := (A.prover c x t o s).held s z
def May (x : A.Secrets) : Prop := A.bare.Valid x ∨ x = A.bare.blank
def seen (c : Bool) (x : A.Secrets) (t : Tail) (s : List Bytes) (τ : Tosses) (place : ℕ) : Bytes := if place ∈ (A.asked c τ).flatten then A.word c x t s place else []
structure Good (bounds : HidingBounds) (sizes : ProverSizes) (moves once asks : ℕ) where
  hides : A.bare.Hides (fun x b => PMF.pure (A.told x b)) A.admits bounds
  rare : ∀ s, hides.abort s ≤ bounds.abort
  small : A.bare.Small A.admits sizes
  within : A.bare.Within A.trees A.leaves
  /-- The bare side holds these words, copies and proofs, but for the mark of a link, and its batches don't read the tails. -/
  same : ∀ m x s z t o, (A.bare.held m x s z (A.put t o)).map KL.markHeld = [A.held false x (t false) o s (z 0), A.held true x (t true) o s (z 1)].map KL.markHeld
  blind : ∀ t o, (∀ m x, A.bare.strategy m x (A.put t o) = A.bare.strategy m x o) ∧ (o ∈ (lawOf A.bare.sample).support → A.put t o ∈ (lawOf A.bare.sample).support)
  plain : (A.part true).copy.1 ≠ (A.part false).copy.1 ∧ A.pieces.length ≤ once ∧ A.batches ≤ bounds.serves ∧ ∀ c, let P := A.part c; Plain P ∧ P.sealTree = 0 ∧ P.anchor.1 ≠ P.sealName ∧
    ∀ shape ∈ [P.anchor.2, P.copy.2], Off shape ∧ ¬shape.InFours ∧ ∀ leaves, Few (shape.build leaves) once Any
  neat : ∀ c x t o s, ∃ shapes, FitTable shapes A.trees A.leaves ∧ ∀ z, let P := A.part c; let a := A.tries c x t o s z
    Neat (a false).2 none [P.anchor, (P.sealName, P.sealShape)] shapes moves once ∧ ∀ second, (a second).1.length = 2 ∧ Aside (a second).2 ∧ ∀ t trees file, Few ((a second).2.run t trees file) once Any
  turn : ∀ m x o t texts, let q := A.bare.strategy m x o t texts; q.copy = 1 ∧ ∀ s a b second, Aside (q.attempts s a b second).2 ∧ ∀ t trees file, Few ((q.attempts s a b second).2.run t trees file) asks Any
  long : ∀ c x t o s z, let y := A.held c x t o s z; Salted y.anchor ∧ Salted y.sealed ∧ Salted (y.copy 1)
  inner : ∀ c τ, ∀ place ∈ (A.asked c τ).flatten, place < (A.part c).anchor.2.leaves
  opened : ∀ c x t o s z, let play := (A.held c x t o s z).play z.tosses; (∀ position, play.part position = none) ∧ (play.result.2 → play.result.1.1.length = (A.part c).indexLength ∧ toil play.moves ≤ once ∧
    ∀ move ∈ play.moves, match move with
    | .answer names places _ _ => (A.part c).anchor.1 ∈ names → places ∈ A.asked c z.tosses
    | .work bits => bits ≤ 32
    | _ => True)
  law : List Bytes → (Bool → SetupCoins) → (Bool → ℕ → Bytes) → (Bool → Bytes) → PMF (Bool → Offline ℕ)
  /-- **Whatever the tails are**, both proofs, with the copies at few places, have a law that knows the masters at the places asked and their answers. -/
  beside : ∀ x (t : Bool → Tail) s (z : Bool → SetupCoins) (places : Bool → Finset ℕ), A.bare.Starts x s → (∀ c, (places c).card ≤ bounds.opens * bounds.serves) → let cut (f : Bool → Offline ℕ) c := (f c).at (Rider.only (places c))
    Dominated (lawOf A.bare.sample) (fun o => ∀ c, ((A.held c x (t c) o s (z c)).play (z c).tosses).result.2) (fun o => cut fun c => (A.held c x (t c) o s (z c)).offline (z c).tosses)
      ((law s z (fun c => A.seen c x (t c) s (z c).tosses) fun c => A.answer c x (t c) s (digestBytes (z c).point)).map cut)
  drops : ∀ c x s (z : Digest), A.bare.Starts x s → ∑' t, PMF.uniformOfFintype Tail t * ∑' o, lawOf A.bare.sample o * (A.tries c x t o s (digestBytes z) false).2.dropped ≤ bounds.abort
end Life
/-- All lists at which a master is opened. -/
def lists (τ : Fin K.n → Bool → Tosses) (j : Fin K.k) : List (List ℕ) := (List.finRange K.n ×ˢ [false, true]).flatMap fun u => if K.of u.1 u.2 = j then (K.life u.1).asked u.2 (τ u.1 u.2) else []
/-- Copies on one master hold one word. -/
def Tied (x : K.Secrets) : Prop := ∀ e c t (g : Bytes → Bytes), let u := K.maker (K.of e c); let A := K.life e; let B := K.life u.1
  A.word c (x e) t (A.pieces.map g) = B.word u.2 (x u.1) t (B.pieces.map g) ∧ A.answer c (x e) t (A.pieces.map g) = B.answer u.2 (x u.1) t (B.pieces.map g)
abbrev blank : K.Secrets := fun e => (K.life e).bare.blank
/-- The tails cover all that is opened. -/
def Matched (x : K.Secrets) : Prop := ∀ τ (z : Fin K.k → Digest), ∃ π : Fin K.k → List Bytes → Equiv.Perm Tail, ∀ e c, let j := K.of e c; let A := K.life e
  (∀ g : Bytes → Bytes, π j (A.pieces.map g) = π j ((K.life (K.maker j).1).pieces.map g)) ∧ ∀ s t, (∀ place ∈ (K.lists τ j).flatten, A.word c (x e) t s place = A.word c A.bare.blank (π j s t) s place) ∧
    A.answer c (x e) t s (digestBytes (z j)) = A.answer c A.bare.blank (π j s t) s (digestBytes (z j))
structure Good (bounds : Fin K.n → HidingBounds) (sizes : ProverSizes) (moves once asks : ℕ) where
  life : ∀ e, (K.life e).Good (bounds e) sizes moves once asks
  makes : ∀ j, K.of (K.maker j).1 (K.maker j).2 = j
  two : ∀ e, K.of e false ≠ K.of e true
  same : ∀ e c, let P := (K.life e).part c; let P' := K.first (K.of e c); P.anchor.2 = P'.anchor.2 ∧ P.sampleLabel = P'.sampleLabel ∧ P.sampleFrame = P'.sampleFrame ∧ P.answerLength = P'.answerLength
  labels : ∀ e c e' c' m, let P := (K.life e).part c; let b := ((K.life e').Q m).label
    (Ride.Fit P.label ∧ Ride.Fit P.sampleLabel ∧ Ride.Fit b) ∧ (P.label ∉ innerLabels ∧ P.sampleLabel ∉ innerLabels) ∧ P.label ≠ ((K.life e').part c').sampleLabel ∧ P.label ≠ b ∧ P.sampleLabel ≠ b
  tied : K.Tied K.blank
end FlashProve.Compiler.Kits
