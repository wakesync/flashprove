-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslWalkKit.lean: messages that name a place in a spec, and readers of public values. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslValue
namespace KL.Dsl
namespace Value
/-- A few words for a value. -/
def gist : Value → String
  | .atom (.int n) => toString n | .atom (.real d) => s!"{if d.negative then "-" else ""}{d.mantissa}e{d.exponent}" | .atom (.word x) => x
  | .atom (.text x) => "\"" ++ x ++ "\"" | .atom (.digest x) => "0x" ++ x | .atom (.file _) => "a file that wasn't given" | .atom (.tap n) => s!"layer[{n}].input"
  | .node name [("width", .int n)] => s!"{name}({n})" | .node name _ => name | .list l => s!"a list of {l.length}" | .byLayer _ => "by_layer"
  | .size _ low high step => s!"private {low} <= n <= {high} step {step}" | .upTo low high step => s!"private from {low} to {high} step {step}" | .secret => "private"
  | .once _ body => "a variable = " ++ body.gist | .automaton .. => "private(states)" | .choice a b => a.gist ++ " | " ++ b.gist
  | .times _ low high step _ => s!"{low} to {high} layers, step {step}"
mutual
/-- The first place where the text differs from what is due. -/
def apart (path : String) : (text due : Value) → Option String
  | .node a x, .node b y => if a = b ∧ x.map (·.1) = y.map (·.1) then apartFields s!"{path}{if path = "" then "" else ", "}{a}" x y else some s!"{path}: {a} can't be proved; the circuit has {b} there"
  | .list x, .list y => if x.length = y.length then apartItems path 0 x y else some s!"{path}: {x.length} entries, where {y.length} are due"
  | .choice a b, .choice c d => (apart path a c).or (apart path b d)
  | .once v a, .once w b => if v = w then apart path a b else some s!"{path}: another variable is due"
  | .times v l h g a, .times w m k f b => if (v, l, h, g) = (w, m, k, f) then apart path a b else some s!"{path}: {l} to {h} layers, where {m} to {k} are due"
  | a, b => if a = b then none else some s!"{path}: {a.gist} can't be proved; the circuit has {b.gist} there"
termination_by structural a => a
def apartItems (path : String) (i : Nat) : List Value → List Value → Option String
  | a :: as, b :: bs => (apart s!"{path}[{i}]" a b).or (apartItems path (i + 1) as bs)
  | _, _ => none
termination_by structural a => a
def apartFields (path : String) : List (String × Value) → List (String × Value) → Option String
  | (key, a) :: as, (_, b) :: bs => (apart s!"{path}.{key}" a b).or (apartFields path as bs)
  | _, _ => none
termination_by structural a => a
end
def ints (l : List Int) : Value := .list (l.map .int)
def nats (l : List Nat) : Value := .list (l.map fun n : Nat => .int n)
def flag (b : Bool) : Value := .word (if b then "true" else "false")
/-- int(b), uint(b) or bytes(n). -/
def format (name : String) (width : Nat) : Value := .node name [("width", .int width)]
/-- An array of this shape. -/
def array : List Nat → (List Nat → Int) → Value
  | [], f => .int (f []) | n :: shape, f => .list ((List.range n).map fun i => array shape (f <| i :: ·))
/-- A bare integer stands for all entries. -/
def spread (shape : List Nat) : Value → Value | .int n => array shape fun _ => n | x => x
mutual
/-- The integers in an array, in their order. -/
def flat : Value → List Int | .int n => [n] | .list l => flatItems l | _ => []
def flatItems : List Value → List Int | [] => [] | x :: l => x.flat ++ flatItems l
end
end Value

namespace Walk
def refuse {α} (path why : String) : Except String α := .error s!"{path}: {why}"
def need (ok : Bool) (path why : String) : Except String Unit := if ok then .ok () else refuse path why
/-- The text has just this value. -/
def equal (path : String) (text due : Value) : Except String Unit := if text = due then .ok () else .error ((text.apart path due).getD s!"{path}: another value is due")
/-- A public number from low to high in steps. -/
def size (path : String) (x : Value) (low high : Nat) (step := 1) : Except String Nat := match x with
  | .int n => if low ≤ n ∧ n ≤ high ∧ step ∣ n.toNat then .ok n.toNat else refuse path s!"{n} can't be proved; the circuit takes {low} to {high} in steps of {step}"
  | x => refuse path s!"{x.gist} can't be proved; a public number is due"
/-- One of these words. -/
def among {α} (path : String) (x : Value) (words : List (String × α)) : Except String α :=
  match words.find? (x.isWord ·.1) with | some q => .ok q.2 | none => refuse path s!"{x.gist} can't be proved; the circuit takes {", ".intercalate (words.map (·.1))}"
theorem need_ok {b p w u} (h : need b p w = .ok u) : b = true := by unfold need at h; split at h; assumption; cases h
theorem equal_ok {p a b u} (h : equal p a b = .ok u) : a = b := by unfold equal at h; split at h; assumption; cases h
theorem bind_ok {α β} {x : Except String α} {f : α → Except String β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by cases x; cases h; exact ⟨_, rfl, h⟩
theorem forM_ok {α} {f : α → Except String Unit} : ∀ {l : List α} {u}, l.forM f = .ok u → ∀ x ∈ l, f x = .ok ()
  | [], _, _, _, m => nomatch m
  | _ :: _, _, h, x, m => by
    obtain ⟨_, a, b⟩ := bind_ok h; cases m; exact a; exact forM_ok b x ‹_›
end Walk
end KL.Dsl
