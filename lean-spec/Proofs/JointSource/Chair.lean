-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceHalls

/-! Seats whose judges too run under any bytes. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted

structure JudgeSeal where
  (frame frame' bound bound' batch indexFrame : Bytes)
  onceFrame : Bool → Bytes
abbrev JudgeSeal.names (y : JudgeSeal) (j : Judge) : Names j.kernel.Mode := ⟨y.bound, y.bound', y.frame, y.frame', fun _ => y.batch⟩
abbrev JudgeSeal.stamped (y : JudgeSeal) (j : Judge) (made : Stamps) := (y.names j).stamped (j.kernel.tagsOf made)
abbrev JudgeSeal.outer (y : JudgeSeal) (j : Judge) := j.kernel.outerAt (y.names j) y.batch.length y.indexFrame y.onceFrame

inductive Chair
  | sealed (site : Site) (bytes : site.rooms.Seal)
  | judge (judge : Judge) (provider : judge.Provider) (budget : LinkBudget) (renews : provider.Renews budget) (bytes : JudgeSeal)
namespace Chair
@[reducible] def seat : Chair → Seat | sealed s b => .sealed s b | judge j P b r _ => .judge j P b r
section
variable (s : Chair)
abbrev papers := s.seat.papers
abbrev plans := s.seat.plans
abbrev budget := s.seat.budget
abbrev Renews := s.seat.Renews
abbrev Room := s.seat.Room
abbrev cast := s.seat.cast
abbrev Tables := s.seat.Tables
abbrev Places := s.seat.Places
abbrev Secrets := s.seat.Secrets
abbrev Tagged := s.seat.Tagged
abbrev planned := s.seat.planned
abbrev half := s.seat.half
abbrev points := s.seat.points
abbrev Spares := s.seat.Spares
abbrev troupe := s.seat.troupe
abbrev linksAt := s.seat.linksAt
abbrev blank := s.seat.blank
abbrev first := s.seat.first
abbrev takes (T : s.Tables) (x : s.Secrets) := s.seat.takes T x
abbrev Quiet := s.seat.Quiet
abbrev node (T : s.Tables) := s.seat.node T
abbrev Fits := s.seat.Fits
abbrev FitsTagged (T : s.Tables) (x : s.Secrets) (m : s.Tagged) := s.seat.FitsTagged T x m
abbrev Formed := s.seat.Formed
abbrev FormedOnce := s.seat.FormedOnce
abbrev tagged := s.seat.tagged
abbrev someTagged := s.seat.someTagged
abbrev adding := s.seat.adding
end
def frame : Chair → Bool → Bytes | sealed _ b, g => bif g then b.safeguardFrame else b.frame | judge _ _ _ _ y, g => bif g then y.frame' else y.frame
def stamp (s : Chair) (g : Bool) := let half := s.half g; (half.code, half.rows, half.tail, s.frame g)
def Apart (bytes : Bytes) : Chair → Prop | sealed _ b => ∀ room, Unrelated bytes (b.batch room) | judge _ _ _ _ y => Unrelated bytes y.batch
def making : Chair → DeterministicOracleAlgorithm Stamps | sealed s b => (s.rooms.outerUnder b).make | judge j _ _ _ y => (y.outer j).make
def onceOf : Chair → Bool → System p128 × Bytes
  | sealed s b, g => (Seat.sealed s b).onceOf g
  | judge j _ _ _ y, g => (Guarded.stack (j.kernel.named (y.names j)) g, y.onceFrame g)
def stampedNames : (s : Chair) → Stamps → Names s.Tagged
  | sealed s b, made => s.rooms.namesTagged (s.rooms.stamped b made)
  | judge j _ _ _ y, made => let x := y.stamped j made; ⟨x.bound, x.guardBound, x.frame, x.guardFrame, fun m => (j.kernel.under x y.batch.length).describe m.2⟩
abbrev stampedTroupe (s : Chair) (T : s.Tables) (made : Stamps) := (s.tagged T).named (s.stampedNames made)
abbrev stampedNode (s : Chair) (T : s.Tables) (made : Stamps) : Star.Node ℕ := (s.stampedTroupe T made).node (s.plans.links s.papers.pair) s.someTagged (s.blank T) (2 ^ 26) s.budget

variable (s : Chair) (T : s.Tables) (x : s.Secrets) (made : Stamps)
theorem steady : type_of% (s.seat.steady T) := s.seat.steady T
theorem facts (renews : s.Renews) : type_of% (s.seat.facts T x renews) := s.seat.facts T x renews
theorem idle (quiet : s.Quiet x) (m) : s.Fits T x m [] := s.seat.idle T x quiet m
theorem framedAt (c) : (bif c then (s.stampedNames made).guardFrame else (s.stampedNames made).frame) = s.frame c := by cases s <;> cases c <;> rfl
theorem forms (c) : let C := s.stampedTroupe T made; (C.stamp c = let a := s.stamp c; ⟨a.1.n, a.1.len, a.2.1, a.2.2.1, a.2.2.2, clip [2 ^ 35 - 1] fun l => KL.Word.point (l.headD 0), a.1.skip⟩) ∧ C.S.index = s.papers.index ∧
    C.points false c + s.budget.links * C.points true c = s.points c ∧ (s.Spares c → ∀ q ∈ (C.S.plansOf C.H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) := by cases s <;> cases c <;> exact ⟨rfl, rfl, rfl, id⟩
theorem makes (h : Hash) (g) : s.making.evaluate h g = if (s.onceOf g).1.once.near.isSome then ((s.onceOf g).1.indexerOnce (s.onceOf g).2).evaluate h else Indexes.nothing := by
  cases s <;> (show (Guarded.makeOnce ..).evaluate h g = _; cases g <;> simp only [Guarded.makeOnce, Guarded.makeOne, evaluate_bind, evaluate_pure, cond_true, cond_false, apply_ite (DeterministicOracleAlgorithm.evaluate h)] <;> rfl)
theorem farFromStamped {a d} {m : s.Tagged} {d'} (k : s.Apart a) : a ++ d ≠ ((s.stampedTroupe T made).room m.1).describe m.2 ++ d' := by
  obtain ⟨s, b⟩ | ⟨j, P, b, r, y⟩ := s; · exact (Seat.sealed s b).farFromStamped T made k
  exact fun e => Unrelated.ne k d (m.2.2.1 ++ y.batch.drop y.batch.length ++ d') (e.trans ((congrArg (· ++ m.2.2.1 ++ _ ++ d') List.take_length).trans (by simp only [List.append_assoc]; rfl)))
theorem markedStamped (x r h) : ((Ride.released (s.stampedNode T made).honest x r).evaluate h).1.weightsFile.head? = some 0 :=
  let C := s.stampedTroupe T made
  (congrArg (·.1.weightsFile.head?) (Ride.release_at (P := C.firstAt s.someTagged) rfl _ h)).trans (Committed.release_mark (Name := ℕ) _ _ fun _ _ _ => rfl)
variable {s}
theorem steadyTagged (formed : s.Formed) : type_of% (Seat.steadyTagged (s := s.seat) T formed) := Seat.steadyTagged T formed
theorem met (formed : s.Formed) (m : s.Tagged) (l) (k : s.Fits T x ⟨m.1, m.2.1⟩ l) : (s.tagged T).Met x m l := Seat.met T x formed m l k
theorem idleBlank (formed : s.Formed) (m) : (s.tagged T).Met (s.blank T) m [] := Seat.idleBlank T formed m
theorem formedOf (formed : s.FormedOnce) : s.Formed := Seat.formedOf formed
theorem formedAt (formed : s.FormedOnce) (g) : (s.onceOf g).1.once.near.isSome → (s.onceOf g).1.FormedOnce := by
  cases s; exacts [Seat.formedAt formed g, (Spun.formedOnceNamed _ formed.2.1).1 g]
end Chair
end KL.Final
