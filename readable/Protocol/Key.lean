-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the text gives for one key: the programs, with the sizes and names round them. -/
import Protocol.Program
import KL.PublicOps
namespace Readable
open KL

/-- A committed matrix: the secret's rows and columns, spare rows below and random columns in front, of which answers skip some;
the positions of the first table and of a copy; the commit proof and the link, which reads the commit proof's public arrays. -/
structure Committed where
  (rows spare columns tails skipped symbols copySymbols : ℕ)
  (commit link : Program)
structure Key where
  (weights safeguard : Committed)
  batch : Program
  /-- The parity-check matrices by number, and the names and lengths of the runs of the fixed random string. -/
  kinds : Run.Kinds
  strings : List (List UInt8 × ℕ)
  /-- Requests, spans of a shared slot (else 1), the bound on their bits, listed scores, highest temperature. -/
  (slots spans verdicts scores hottest : ℕ)
  terms : Ends.Terms

/-- The length and number of the index's rows. -/
def indexSizes (definitions : List Step) : ℕ × ℕ := match definitions.getLast? with
  | some (.define _ [column, row] _) => (column.top + 1, row.top + 1) | _ => (1, 1)
/-- All steps. An index comes first, with its word and answers. A key gives the answers and opens the word's columns
(Schedule.runUnderKey in ../lean-spec). indexErrors is for proofs, and 0 here; 16777218 is indexWord. -/
def Program.lines (P : Program) : List Step := match P.index with
  | none => P.steps
  | some (n, definitions) =>
    let (length, rows) := indexSizes definitions
    let i : Var := ⟨n - 1, 0⟩; let r : Var := ⟨rows - 1, 1⟩; let c : Var := ⟨length - 1, 2⟩
    definitions ++ .define indexWord [i, r] [Public.encoding dom c i r, one (leaf indexErrors [i, r])] ::
      .define indexAns [⟨1, 0⟩, r] [Public.encoding indexZ c ⟨1, 0⟩ r] :: P.steps.flatMap fun
        | .query id 16777218 positions t .. => let s : Var := ⟨t, 2⟩
          [.define indexColumns [s, r] [⟨1, [i], [leaf positions [s, i], leaf indexWord [i, r]]⟩],
            .define id [s, r] [one (leaf indexColumns [s, r])]]
        | step => [step]
/-- A hidden array is only named. -/
def Step.hides : Step → Bool | .ghost _ (.such _ _ []) => true | _ => false
def Program.run (P : Program) : List Step := P.lines.filter (!·.hides)
/-- Without the definitions that rest on these arrays, or on hidden ones. -/
def without : List Step → (secret : List ℕ) → List Step
  | [], _ => []
  | x :: l, secret => match x with
    | .define id _ body => if (ids body).any (· ∈ secret) then without l (id :: secret) else x :: without l secret
    | .ghost id g => if x.hides || g.ids.any (· ∈ secret) then without l (id :: secret) else x :: without l secret
    | _ => x :: without l secret
/-- What rests on secret words only says what the circuit computes. The verifier skips it. -/
def Program.seen (P : Program) : Program := { P with steps := without P.steps (P.circuit.bind (·.words)).toList }
def Key.seen (K : Key) : Key := let seen (C : Committed) := { C with commit := C.commit.seen, link := C.link.seen }
  { K with weights := seen K.weights, safeguard := seen K.safeguard, batch := K.batch.seen }
/-- The arrays that a reader brings: the mask, and its own. -/
def Program.brought (P : Program) : List ℕ := KL.mask :: P.own.map (·.id)
/-- The checks of the proof, and those of its readers. -/
def split (brought : List ℕ) (checks : List Claim) : List Claim × List Claim :=
  checks.partition fun c => ∀ i ∈ ids c.terms, i ∉ brought

/-- A public array is made of the random string, listed, or tells where requests begin (or how far back) in the batch's layout.
The circuit's secret words are no public array. -/
inductive Origin
  | zero | secret
  | drawn (run : ℕ) (kind : Made) | listed (tops : List ℕ) (entries : Klv.Datum) | placed (tops : List ℕ) (back : Bool)
deriving DecidableEq
def Program.origin (P : Program) (files : ℕ → ByteArray) (i : ℕ) : Origin := match P.drawn.lookup i, P.data.lookup i with
  | some (run, kind), _ => .drawn run kind
  | none, some (shape, .dense l) => .listed (tops shape) (.dense l)
  | none, some (shape, .pick l) => .listed (tops shape) (.pick l)
  | none, some (shape, .digit file low width) => .listed (tops shape) (.digit (files file) low width)
  | none, some (shape, .first _) => .placed (tops shape) false
  | none, some (shape, .depth _) => .placed (tops shape) true
  | none, none => if P.circuit.any (·.words = some i) then .secret else .zero
def Origin.unplaced : Origin → Origin | .placed .. => .zero | o => o
/-- Lower bounds on where the request that covers a place of a track begins. Without any, requests don't share tracks. -/
def Program.earliest (P : Program) : List (Array ℕ) :=
  P.data.filterMap fun | (_, _, .first l) | (_, _, .depth l) => some l | _ => none
/-- A batch comes with its layout, which is empty beside a classifier. -/
def Key.shared (K : Key) : Bool := !K.batch.earliest.isEmpty || K.terms.prompted.isSome
/-- The program reads no file but its circuit's. -/
def Program.oneFile (P : Program) : Bool :=
  P.data.all fun | (_, _, .digit file ..) => P.circuit.any (·.file = file) | _ => true
end Readable
