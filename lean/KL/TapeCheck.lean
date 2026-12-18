-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeCheck.lean: the two laws of a tape, checked. -/
import KL.TapeMake
namespace KL.Tape
variable (data : ℕ → Option Leaf) (file : ℕ → Option Filed)
def aim (needs gives : List Claim) : Option (Grid × ℕ × Var) := match Grid.read (needs.drop (needs.length - 4)), gives with
  | some g, [⟨_, [_, ⟨_, _, [(.leaf out, [_, ⟨_, [(_, i)]⟩])]⟩]⟩] => if needs.drop (needs.length - 4) = g.cells ∧ gives = [equal (g.cell 0 i) [one (leaf out [g.k, i])]] then some (g, out, i) else none
  | _, _ => none
/-- **Cells that meet their rules hold the last define's entries.** Cells are found by their gates, or else by the compiler's table. -/
def computes (needs gives : List Claim) (thrift : ℕ := 0) (quick : Bool := false) : Bool := (aim needs gives).any fun (g, out, i) => (g.find file).any fun t => let O := i.top + 1
  (if quick then some t.cells else (((graph data g needs out O thrift).bind fun q => lay t 0 q.1 q.2.2).filter (·.addresses = t.a)).map (#[·.table])).any fun u =>
    (outputs (seated (t, u) thrift).alg data (fun n _ l => if l.isSome then n + 1 else n) 0 g needs out O).1.any (·.zipIdx.all fun q => t.holds (t.H * (q.2 / O) + q.2 % O) ((seated (t, u) thrift).laid q.1))
def ranked (t : Wires) (r : Array ℕ) : Bool := ((List.range 64).map fun j => Task.spawn fun _ => let n := t.size / 64 + 1; n.all fun i _ => let c := n * j + i; let q := t.gates c
  q.2.all fun f _ => r.getD (t.at' (q.1 + f)) 0 < r.getD c 0 ∧ r.getD (t.at' (t.G + (q.1 + f))) 0 < r.getD c 0).all (·.get)
/-- **Some cells meet their rules**, with 0 where there is no cell. -/
def solved (ghosts : List (ℕ × Ghost)) (gives : List Claim) : Bool := (Grid.read gives).any fun g => (g.find file).any fun t =>
  ((g.W, .such g.W [g.size - 1] gives) ∈ ghosts ∧ ∀ c ∈ gives, c ∈ g.cells ∨ ∃ r ∈ c.terms.flatMap Term.vars, c = zero (g.cell g.stop r) ∧ g.stop + r.top < g.H) && ranked t (ranks t)
end KL.Tape
