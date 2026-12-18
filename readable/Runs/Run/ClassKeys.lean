-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From the runs of its programs to the key of a class. -/
import Run.Classes
import Run.Keys
import Direct.TwinCount
namespace Readable.Kernel
open Menu
/-- With any check of circuits, the text expands to a program of one of two forms. -/
def Yields (x : Text) (c : Choices) (p : Program × Program) : Prop := ∀ passes, ∃ P, x.expandChecked c passes = .ok P ∧ strip P ∈ [p.1, p.2]
theorem GivesOr.yields {tests h} {x : Text} {c p q} (g : GivesOr tests h x c p q) (k : Spared tests x c) : Yields x c (p, q) := by
  obtain ⟨P, a, b⟩ := g.plain k.1; intro passes
  simp only [Text.expandChecked, List.mem_cons, List.not_mem_nil, or_false, a, bind, Except.bind]
  cases passes _; exacts [GivesOr.plain (x := x.direct) g k.2, ⟨_, rfl, b⟩]
/-- What the safeguard's programs read. -/
@[reducible] def guarding (O : Outline) : Outline := { O with slots := 0, spans := 0, spanAxes := [], terms.rows := 0, terms.shut := 0 }
theorem guarding_eq (O : Outline) : (@guardFrame O, @guardProof O) = (@guardFrame (guarding O), @guardProof (guarding O)) := by kern
def textsAt (x : Inputs) (C : Menu.Class) (lines : String) (Y : Shapes) : Except String Texts := let _ := C.outline allChannels
  pure ⟨(C.once.laid Y).1, guardFrame, C.once.commitProof Y lines x.modelFile, guardProof x.guardFile, C.batch Y x.queryWork x.batchFile, verdicts, none⟩
/-- What a key reads of the texts. -/
def framed (C : Menu.Class) (f : Frame) : Texts := let _ := C.outline allChannels; let y := linkText f; ⟨f, guardFrame, y, y, y, verdicts, none⟩
def Classed (x : Inputs) (T : Texts) (p q : Program × Program) (r : Program × Program × Program) : Prop := (∃ U, x.texts = .ok U ∧ U.modelFrame = T.modelFrame) ∧
  ∀ passes, ∃ P, (∃ a ∈ [p.1, p.2], ∃ b ∈ [q.1, q.2], strip P = (a, b, r)) ∧ key x passes = .ok (assembled x T P)
variable {x : Inputs} {T : Texts} {p q : Program × Program} {r : Program × Program × Program}
/-- Keys share the programs of their commitments. -/
theorem classed {C A Z : Menu.Class} {O lines f r s t} (h : x.texts = C.once.shapes >>= textsAt x C lines) (shaped : ∃ Y, Z.shapes = .ok Y ∧ (Z.laid Y).1 = f)
    (a : Yields (C.batch (shapesOf C) x.queryWork x.batchFile) (x.choices "proof") p) (b : Yields (commits A.once (shapesOf A) lines x.modelFile) (x.choices "ranges") q)
    (c : Gives (linkText f) (x.choices "link") r) (d : Gives (@guardProof O x.guardFile) (x.choices "guard") s) (e : Gives (linkText (@guardFrame O)) (x.choices "guard-link") t)
    (same : C.once = Z ∧ A.once = Z ∧ guarding (C.outline allChannels) = O) : Classed x (framed C f) p q (r, s, t) := by
  obtain ⟨rfl, u, rfl⟩ := same; obtain ⟨_, y, rfl⟩ := shaped; have g := Prod.mk.inj (guarding_eq (C.outline allChannels))
  rw [← g.2] at d; rw [← g.1] at e; rw [shapesOf_eq, y] at a; rw [shapesOf_eq, u, y, Yields, (commits_eq ..).2] at b; rw [y] at h
  refine ⟨⟨_, h, rfl⟩, fun passes => ?_⟩
  obtain ⟨A, a, a'⟩ := a passes; obtain ⟨B, b, b'⟩ := b passes; obtain ⟨C, c, c'⟩ := c.checked c.expands passes
  obtain ⟨D, d, d'⟩ := d.checked d.expands passes; obtain ⟨E, e, e'⟩ := e.checked e.expands passes
  refine ⟨(A, B, C, D, E), ⟨_, a', _, b', strip_pair rfl (strip_pair rfl (strip_pair c' (strip_pair d' e')))⟩, ?_⟩
  simp only [Except.toOption, Option.getD] at a b; simp only [key, h, textsAt, bind, Except.bind, pure, Except.pure, a, b, c, d, e]; rfl
variable (h : Classed x T p q r)
include h
theorem Classed.tested {most places first f} (is : keyTest x T most places first = f)
    (t : (Passes f (p.1, q.1, r) ∧ Passes f (p.1, q.2, r)) ∧ Passes f (p.2, q.1, r) ∧ Passes f (p.2, q.2, r)) (passes) :
    ∃ K, key x passes = .ok K ∧ K.tested x most places first := by
  obtain ⟨P, ⟨_, a, _, b, e⟩, k⟩ := h.2 passes; subst is; refine ⟨_, k, ?_⟩
  obtain _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ := a <;> obtain _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ := b
  exacts [t.1.1 P e, t.1.2 P e, t.2.1 P e, t.2.2 P e]
omit h in
def rootTest (x : Inputs) (T : Texts) (n proofs : ℕ) (P : Program × Program × Program × Program) : Bool :=
  let J := twinOf (assembled x T (P.1, P.1, P.2.1, P.1, P.1)).weights n P.2.2.1 P.2.2.2
  (J.small ∧ proofs ≤ J.proofs) ∧ J.hides ∧ J.safeguard.Sized ∧ J.safeguard.Rare
theorem Classed.twin {n proofs c s t} (a : Gives (twinText T.modelFrame n) (x.choices "twin") s) (b : Gives (linkText { T.modelFrame with n }) c t)
    (e : x.choices "root" = c ∧ x.choices "root-link" = c) (t : Passes (rootTest x T n proofs) (q.1, r.1, s, t) ∧ Passes (rootTest x T n proofs) (q.2, r.1, s, t))
    (passes) : ∃ K J, key x passes = .ok K ∧
      twinKey x K.weights n x.choices = .ok J ∧ (J.small ∧ proofs ≤ J.proofs) ∧ J.hides ∧ J.safeguard.Sized ∧ J.safeguard.Rare := by
  obtain ⟨⟨U, u, f⟩, h⟩ := h; obtain ⟨P, ⟨_, -, _, m, v⟩, k⟩ := h passes; obtain ⟨A, a, a'⟩ := a.plain; obtain ⟨B, b, b'⟩ := b.plain
  have w := strip_pair (congrArg (·.2.1) v) (strip_pair (congrArg (·.2.2.1) v) (strip_pair a' b'))
  refine ⟨_, twinOf _ n A B, k, by simp only [twinKey, u, f, bind, Except.bind, e, a, b]; rfl, ?_⟩
  obtain _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ := m; exacts [of_decide_eq_true (t.1 _ w), of_decide_eq_true (t.2 _ w)]
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``rootTest, ``framed]
open Lean Meta Elab Term Command in
/-- Cuts up the run of a program without hidden words, which reads this input. -/
elab "#cut_plain " n:ident input:term:max x:term:max choices:term:max : command => liftTermElabM <| patient do
  let get t := do instantiateMVars (← elabTermAndSynthesize t none)
  let choices ← get choices
  unsafe Walk.cutClaim n.getId (mkApp3 (mkConst ``Gives) (← get x) choices (← Walk.someProgram)) [(`model, ← get input), (`choices, choices)] { cut := cuts, opens }
end Readable.Kernel
