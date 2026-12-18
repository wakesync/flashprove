-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tensors on axes with bounds (spec/HIDING.md, section 6). -/
import Protocol.Tensor
namespace Readable
open List

/-- The public factors as a product of weights, which share only variables of the secret factors. -/
def TermOf.weights (t : Term) : List (List Factor) := grouped (t.factors.filter (!·.1.secret)) (variablesOf t.secrets)
/-- A model's words, which constraints read like public numbers. -/
def told (name : String) (axes : Axes) : P Atom := do
  let first ← firstWord name (volume axes); require (first < 2 ^ 59) "words"; let w ← word name (volume axes)
  pure { ← vectorOn axes (w [·]) with id := 2 ^ 59 + first, tag := {}, bulk := volume axes }
/-- Masks as numbers, on an axis that doesn't take them. -/
def maskOn (masks : List Mask) (a : Axis) : P Atom :=
  (ones { a with masks } (if a.masks = [] then "masks" else "mask")).numbered
/-- If a table's places have masks, its chunks. Neighbours without masks count as one digit. -/
def chunksOf (j1 along j2 : Axes) : Option Chunks :=
  let parts (axes : Axes) := (axes.filter fun a => a.size > 1 ∨ a.masks ≠ []).foldr (init := []) fun
    | a, b :: l => if a.masks = [] ∧ b.masks = [] then { b with size := a.size * b.size } :: l else a :: b :: l | a, [] => [a]
  let all := parts j1 ++ parts j2
  let masks := (all ++ along).flatMap fun a => a.masks.map fun m => m.switch.elim (m.words, all.idxOf a) (·.2, all.length)
  if masks = [] then none else some ⟨sizes all, masks.eraseDups.sortBy (·.1.first ≤ ·.1.first)⟩
/-- The stored tensor, but only where these axes are live. -/
def Atom.localTo (a : Atom) (axes : Axes) : P Atom :=
  stored (a.name ++ "/local") a (a.sized.map fun x => (axes.find? (·.name = x.name)).getD x)
/-- The masks that are factors of the product. Names and ones have none on single entries. -/
def gates (fs : List Factor) : List Mask := fs.flatMap fun (a, vs) => (vs.zip a.masks).flatMap fun (v, ms) =>
  if v.size > 1 ∨ a.name ≠ "ones" ∧ !a.kind matches .named _ | .pending then ms else []
/-- A secret part of the term that no switch of the term reaches takes it on its first variable of the cut. -/
def TermOf.switched (t : Term) (cut : Axes) : P Term := if masksOf t.factors = [] then pure t else classOnly <|
  ((grouped t.factors cut).filter (·.head!.1.secret)).foldlM (init := t) fun t part => do
    let switches (fs : List Factor) (vs : Axes) := (vs.flatMap (sizedBy fs · |>.masks)).filterMap (·.switch)
    let own := (live (variablesOf part)).filter (· ∈ cut)
    let lacks := (switches t.factors t.vars).eraseDups.removeAll (switches part (variablesOf part) ++ switches t.factors own)
    let some v := own.find? (!·.isCard) | pure t
    require (lacks ⊆ (gates t.factors).filterMap (·.switch)) "switches"
    pure { t with factors := t.factors ++ (← (lacks.sortBy (·.1 ≤ ·.1)).mapM fun s =>
      return (ones { v with masks := [← switchedBy s v.size] }, [v])) }
/-- Masks are bits, so their powers change nothing. The author says how many times more each is a factor. -/
def TermOf.again (t : Term) (name := "again") : P Term := if masksOf t.factors = [] then pure t else classOnly do
  let masks := masksOf t.factors
  let powers := (← choicesOf name).headD []
  setChoices name [powers.drop masks.length]
  require ((powers.take masks.length).all (· < 64) ∧ masks.all (·.1 ∈ gates t.factors)) "powers"
  pure { t with factors := t.factors ++ (masks.zip powers).flatMap fun ((m, v), n) => replicate n <|
    ({ id := 2 ^ 63 + m.words.card.pair (m.words.first.pair m.words.step), name := "again"
       axes := v.toList, kind := .known fun is => m.entry (is.headD 0) }, v.toList) }
end Readable
