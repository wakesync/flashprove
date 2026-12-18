-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms on large factors, round by round. -/
import Run.ClassCopies
namespace Readable.Kernel
open List
noncomputable section
variable {β : Type} (key : β → ℕ) (a : ℕ)
def onSide (d : ℕ) (b : Bool) : List β → List β := filter fun q => cond b (has (key q) d) !has (key q) d
/-- The entries whose keys end in the same bits. -/
def nearBy (d : ℕ) : List β → List β :=
  Nat.rec id (fun d r l => l.casesOn [] fun x t => cond (has a d) (r (onSide key d true (x :: t))) (r (onSide key d false (x :: t)))) d
theorem filter_nearBy {p : β → Bool} (h : ∀ x, p x → key x = a) (d l) : (nearBy key a d l).filter p = l.filter p := by
  induction d generalizing l with | zero => rfl | succ d ih =>
    cases l; rfl; show (cond _ (nearBy ..) (nearBy ..)).filter p = _
    cases e : has a d <;> simp only [ih, onSide, filter_filter, cond] <;> congr <;> ext x <;> cases u : p x <;> simp [h x, u, e]
end
def gatherLarge (picks : List ℕ) : F (List (Atom × Term) × List ℕ) := do
  ((← modifyGet fun s => (s.large, { s with large := [] })).mapM TermOf.largest).run picks
def pairLarge (count : Atom → List Atom → ℕ) (own : Atom → List (Atom × Term) → List (Atom × Term)) (terms : List (Atom × Term)) : F Unit := do
  let masked (x : Atom) : P Factor := do let x ← x.numbered; pure ({ x with reads := x.id :: x.reads }, x.axes)
  let factors := (terms.map (·.1)).eraseDups
  require (terms.all fun x => count x.1 factors = 1) "large factors"
  addTerms (← factors.mapM fun a => do
    let all (parts : List Term) : Tensor := ⟨live a.axes, parts⟩
    let b := all ((own a terms).map (·.2))
    let own := if a.lasting && !a.parts.isEmpty then a.parts else [⟨1, [(a, a.axes)]⟩]
    require ((b.sized.zip (live a.sized)).all fun (v, w) => v.masks ⊆ w.masks ∨ b.terms.all (within (bare [v]) ·.vars)) "masks"
    pure ⟨1, [← masked ((all own).named "large" (live a.sized) true), ← masked (b.named "large" (stored := true))]⟩)
def groupLarge := pairLarge (fun a => countP (a == ·)) fun a => filter (·.1 == a)
noncomputable section
def groupNear := pairLarge (fun a l => ((nearBy (·.id) a.id 8 l).filter (a == ·)).length) fun a l => (nearBy (·.1.id) a.id 8 l).filter (·.1 == a)
run_meta copies [``groupNear]
def groupLarge.quick := groupNear.quick
theorem groupLarge.quick_eq : groupLarge = groupLarge.quick := .trans (by
  have (a b : Atom) (h : (a == b) = true) : a.id = b.id := by simp only [BEq.beq, Atom.alike, Bool.and_eq_true] at h; simpa using h.1.1.1.1.1
  have u (a : Atom) := filter_nearBy (p := (a == ·)) (·.id) a.id (fun x h => (this _ _ h).symm) 8
  have v (a : Atom) := filter_nearBy (β := Atom × Term) (p := (·.1 == a)) (·.1.id) a.id (fun x h => this _ _ h) 8
  simp only [groupLarge, groupNear, ← countP_eq_length_filter, u, v]) groupNear.quick_eq
end
def descendLarge : F Unit := descend [] []
def roundLarge (next : List ℕ → F Unit) (picks : List ℕ) : F Unit := do
  let x ← gatherLarge picks
  if x.1.isEmpty then pure () else groupLarge x.1; descendLarge; next x.2
def endLarge : F Unit := do
  require ((← get).waiting.all (·.factors[0]!.1.kind matches .named _)) "no large factor"
  let claims := (← modifyGet fun s => (s.waiting, { s with waiting := [] })).flatMap (·.substitute 0)
  evaluable (claims.flatMap (·.factors))
  for x in claims do addKnown (x.unmasked.value [])
def byRounds : F Unit := do
  roundLarge (roundLarge <| roundLarge <| roundLarge <| roundLarge <| roundLarge <| roundLarge <| roundLarge fun _ => pure ()) (← choice "larger"); endLarge
def InRounds : Prop := closeLarge = byRounds
theorem inRounds : InRounds := by
  refine bind_congr fun picks => ?_
  show forIn (range 8) picks _ >>= (fun _ => endLarge) = (range 8).foldr (fun _ => roundLarge) (fun _ => pure ()) picks >>= fun _ => endLarge
  induction range 8 generalizing picks with | nil => rfl | cons _ _ ih =>
    simp only [forIn_cons, foldr, roundLarge, gatherLarge, bind_assoc]
    refine bind_congr fun _ => bind_congr fun x => ?_
    split <;> simp only [pure_bind, bind_assoc, ← ih, groupLarge, pairLarge, descendLarge]
end Readable.Kernel
