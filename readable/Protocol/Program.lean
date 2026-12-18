-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a run of the text leaves: the verifier's steps, as the compiler takes them. -/
import Protocol.Transcript
namespace Readable
open KL

def Step.reads : Step → List ℕ
  | query _ _ positions .. => [positions] | define _ _ body => ids body | ghost _ g => g.ids | _ => []
def readBySteps (steps index : Array Step) (checks : Array Claim) (fed : Array (ℕ × Leaf × ℕ)) (covers : Array (ℕ × Covered))
    (delegated : Option (ℕ × Circuit)) : List ℕ :=
  (steps ++ index).toList.flatMap (·.reads) ++ checks.toList.flatMap (ids ·.terms) ++ fed.toList.map (·.2.1.id) ++
    covers.toList.filterMap (fun | (_, .answers _ z) | (_, .late z) => some z | _ => none) ++
    delegated.toList.flatMap fun (_, x) => x.outputs :: x.inputs
def Transcript.clean (s : Transcript) : Bool :=
  !s.lazy || (readBySteps s.steps s.indexSteps s.checks s.fed s.covers s.delegated).all isHeld
structure Program where
  steps : List Step
  tosses : List Toss
  checks : List Claim
  data : List (ℕ × List ℕ × Main.Given)
  names : Array (ℕ × String)
  (counts : Counts := {}) (laid : List (List ℕ × Main.Given) := [])
  /-- Public arrays that are made of the fixed random string: array, run and kind. -/
  (drawn : List (ℕ × ℕ × Made) := []) (kinds : Run.Kinds := [])
  /-- The positions of the index's code word, and the definitions that end in its rows. -/
  index : Option (ℕ × List Step) := none
  /-- Of a commit proof or link: the points and the answers of the copy. -/
  result : ℕ × ℕ := (0, 0)
  /-- Each client's own arrays, the one that has its bits, and the sizes of its mask. -/
  (own : List Leaf := []) (told : ℕ := 0) (mask : List ℕ := [])
  circuit : Option Circuit := none
  (covers : Array (ℕ × Covered) := #[]) (notes : Array (List ℕ) := #[]) (revealed : List ℕ := []) (record : Record := {})

structure Text where
  parameters : Parameters
  run : P Program
abbrev Choices := Assoc String (List (List ℕ))
def Text.expand (x : Text) (choices : Choices) : Except String Program :=
  match x.run.run { x.parameters with choices } with
  | .ok y s => if s.clean then pure y else throw "a step reads advice"
  | .error e _ => throw e
def Text.direct (x : Text) : Text := { x with parameters.direct := true }
/-- If the key's circuit fails its check against the program, the verifier does without it. -/
def Text.expandChecked (x : Text) (choices : Choices) (passes : Program → Bool) : Except String Program := do
  let P ← x.expand choices; if passes P then pure P else x.direct.expand choices

/-- For proofs: stepsOf of Top/Iop, in the form that ../lean runs. -/
def opsFrom (checks : List Claim) : List Step → List Toss → ℕ → Ops
  | [], _, _ => .check checks
  | .draw :: _, [], _ => .reject
  | .draw :: l, t :: ts, now => .draw now (t.runs.toList.map (·.1)) t.made.toList (opsFrom checks l ts (now + 1))
  | .send id shape :: l, ts, now => .send id shape (opsFrom checks l ts now)
  | .commit id n rows _ :: l, ts, now => .commit id n rows (opsFrom checks l ts now)
  | .query id f M s i r :: l, ts, now => .query id f M s i r (opsFrom checks l ts now)
  | .define id ps body :: l, ts, now => .define id ps body (opsFrom checks l ts now)
  | .ghost id g :: l, ts, now => .ghost id g (opsFrom checks l ts now)
end Readable
