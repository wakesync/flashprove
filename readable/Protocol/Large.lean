-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms deferred on a long constant or on the layout, which the verifier so reads only once (spec/PROTOCOL.md, section 10). -/
import Protocol.Descent
namespace Readable
open List

/-- The largest factor of a term, and the others on its axes. The author picks among equally large ones. -/
def TermOf.largest (x : Term) : StateT (List ℕ) P (Atom × Term) := do
  let most := Readable.largest (x.factors.map (·.1.bulk))
  let tied := ((x.factors.map (·.1)).filter (·.bulk = most)).eraseDups.sortBy (·.label ≤ ·.label)
  let a := tied[← if tied.length = 1 then pure 0 else modifyGet fun picks => (picks.headD 0 % tied.length, picks.tail)]!
  let i := x.factors.findIdx (·.1 == a); let (a, vs) := x.factors[i]!
  require (i < x.factors.length ∧ vs.Nodup) "the largest factor"
  pure (a, TermOf.times ⟨1, []⟩ ⟨x.coef, x.factors.eraseIdx i⟩ (vs.zip a.axes) (1 + (a.axes.map (·.copy)).sum))
/-- The terms on a factor a add up to the inner product of a with the sum b of their other factors. Both are masked operands of
one sum-check. At its point b gives way to terms without a, and a to its parts. If terms on large factors are left, the other
claims join them. The verifier computes the last claims. -/
def closeLarge : F Unit := do
  -- A public tensor that reads its own number counts as secret.
  let masked (x : Atom) : P Factor := do let x ← x.numbered; pure ({ x with reads := x.id :: x.reads }, x.axes)
  let mut picks ← choice "larger"
  for _ in range 8 do
    let (terms, rest) ← ((← modifyGet fun s => (s.large, { s with large := [] })).mapM TermOf.largest).run picks
    if terms.isEmpty then break
    let factors := (terms.map (·.1)).eraseDups
    require (terms.all fun x => factors.countP (x.1 == ·) = 1) "large factors"
    addTerms (← factors.mapM fun a => do
      let all (parts : List Term) : Tensor := ⟨live a.axes, parts⟩
      let own := if a.lasting && !a.parts.isEmpty then a.parts else [⟨1, [(a, a.axes)]⟩]
      let b := all ((terms.filter (·.1 == a)).map (·.2))
      require ((b.sized.zip (live a.sized)).all fun (v, w) => v.masks ⊆ w.masks ∨ b.terms.all (within (bare [v]) ·.vars)) "masks"
      pure ⟨1, [← masked ((all own).named "large" (live a.sized) true), ← masked (b.named "large" (stored := true))]⟩)
    descend [] []; picks := rest
  require ((← get).waiting.all (·.factors[0]!.1.kind matches .named _)) "no large factor"
  let claims := (← modifyGet fun s => (s.waiting, { s with waiting := [] })).flatMap (·.substitute 0)
  evaluable (claims.flatMap (·.factors))
  for x in claims do addKnown (x.unmasked.value [])
end Readable
