-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From the runs of its programs to a key. -/
import Run.Walk
import Run.ChainCopies
import Direct.Alike
import Direct.Tested
import Direct.TwinCount
namespace Readable.Kernel
def Passes {α : Type} [Control α] (f : α → Bool) (t : α) : Prop := ∀ x, strip x = t → f x
def trial {α : Type} [Control α] (f : α → Bool) := leads (some <| f ·)
theorem Passes.of {α : Type} [Control α] [Control.Right α] {f : α → Bool} {t g} (same : trial f = g) (h : Checked g t true) : Passes f t :=
  fun _ e => known (Q := (· = true)) (h.use same e fun _ => id)
open Lean Meta Elab Tactic in
/-- Has the kernel evaluate the test. -/
elab "by_kernel" : tactic => liftMetaFinishingTactic fun goal => do
  let #[α, c, f, t] := (← instantiateMVars (← goal.getType)).getAppArgs | throwError "no test"
  let n ← mkAuxDeclName `_test; let bool := mkConst ``Bool
  discard <| Walk.define n (mkApp3 (mkConst ``trial) α c f)
  copies [n] n
  let quick := mkConst (n ++ n ++ `quick)
  addDecl (.thmDecl { name := n ++ `check, levelParams := [], type := mkApp5 (mkConst ``Checked) α bool quick t (mkConst ``true), value := ← mkEqRefl (← mkAppM ``some #[mkConst ``true]) })
  goal.assign (mkAppN (mkConst ``Passes.of) #[α, c, ← synthInstance (mkApp2 (mkConst ``Control.Right) α c), f, t, quick, mkConst (n ++ n ++ `quick_eq), mkConst (n ++ `check)])
abbrev Five := Program × Program × Program × Program × Program
def assembled (x : Inputs) (T : Texts) (P : Five) : Key :=
  let committed (f : Frame) (commit link : Program) : Committed :=
    ⟨f.cards * f.rows.sum, 0, f.length, f.randomness, padStartOf f.randomness, f.n, f.copy.n, commit, link⟩
  { x with weights := committed T.modelFrame P.2.1 P.2.2.1, safeguard := committed T.guardFrame P.2.2.2.1 P.2.2.2.2, batch := P.1, kinds := P.1.kinds
           strings := matrixStrings, verdicts := T.verdicts, slots := P.1.own.head!.shape.prod, spans := if x.packed then x.terms.rows / 32 else 1 }
/-- With any check of circuits, the key has programs of these forms. -/
def Keyed (x : Inputs) (T : Texts) (p : Five) : Prop := x.texts = .ok T ∧ ∀ passes, ∃ P, strip P = p ∧ key x passes = .ok (assembled x T P)
variable {x : Inputs} {T : Texts} {p : Five}
theorem keyed (h : x.texts = .ok T) (a : Gives T.batch (x.choices "proof") p.1) (b : Gives T.modelProof (x.choices "ranges") p.2.1)
    (c : Gives (linkText T.modelFrame) (x.choices "link") p.2.2.1) (d : Gives T.guardProof (x.choices "guard") p.2.2.2.1)
    (e : Gives (linkText T.guardFrame) (x.choices "guard-link") p.2.2.2.2) (fast : (T.batch.expand (x.choices "proof")).isOk)
    (eager : T.modelProof.parameters.lazy = false ∧ T.guardProof.parameters.lazy = false := by exact ⟨rfl, rfl⟩) : Keyed x T p := ⟨h, fun passes => by
  obtain ⟨A, a, a'⟩ := a.checked fast passes; obtain ⟨B, b, b'⟩ := b.checked (b.expands eager.1) passes; obtain ⟨C, c, c'⟩ := c.checked c.expands passes
  obtain ⟨D, d, d'⟩ := d.checked (d.expands eager.2) passes; obtain ⟨E, e, e'⟩ := e.checked e.expands passes
  exact ⟨(A, B, C, D, E), strip_pair a' (strip_pair b' (strip_pair c' (strip_pair d' e'))), by simp only [key, h, bind, Except.bind, a, b, c, d, e]; rfl⟩⟩
def keyTest (x T most places first) (P : Five) := (assembled x T P).tested x most places first
theorem Keyed.tested (h : Keyed x T p) {most places first} (t : Passes (keyTest x T most places first) p) (passes) : ∃ K, key x passes = .ok K ∧ K.tested x most places first :=
  let ⟨P, e, k⟩ := h.2 passes; ⟨_, k, t P e⟩
def twinOf (weights : Committed) (symbols : ℕ) (batch root : Program) : Key :=
  { weights, batch, safeguard := { weights with symbols, copySymbols := symbols, commit := root, link := root }, kinds := weights.commit.kinds, strings := []
    slots := 1, spans := 1, verdicts := 1, scores := 0, hottest := 0, terms := { question := 0, vocabulary := 3, rows := 1 } }
def twinTest (x : Inputs) (T : Texts) (n least : ℕ) (P : Five × Program × Program) : Bool := let J := twinOf (assembled x T P.1).weights n P.2.1 P.2.2
  (J.small ∧ least ≤ J.proofs) ∧ J.hides ∧ J.safeguard.Sized ∧ J.safeguard.Rare
theorem Keyed.twin (h : Keyed x T p) {n c q r least} (a : Gives (twinText T.modelFrame n) (x.choices "twin") q) (b : Gives (linkText { T.modelFrame with n }) c r)
    (e : x.choices "root" = c ∧ x.choices "root-link" = c) (t : Passes (twinTest x T n least) (p, q, r)) (passes) :
    ∃ K J, key x passes = .ok K ∧ twinKey x K.weights n x.choices = .ok J ∧ (J.small ∧ least ≤ J.proofs) ∧ J.hides ∧ J.safeguard.Sized ∧ J.safeguard.Rare := by
  obtain ⟨P, u, k⟩ := h.2 passes; obtain ⟨A, a, a'⟩ := a.plain; obtain ⟨B, b, b'⟩ := b.plain
  exact ⟨_, _, k, by simp only [twinKey, h.1, bind, Except.bind, e, a, b]; rfl, of_decide_eq_true (t (P, A, B) (strip_pair u (strip_pair a' b')))⟩
/-- Keys on the same weights, or safeguards, share their one-time programs. -/
theorem Gives.weights {M N : Model} {c p} (f : Frame → (ℕ → Text) → Text) (e : M.alone = N.alone) (h : Gives (f (@modelFrame N) (@modelProof N)) c p) :
    Gives (f (@modelFrame M) (@modelProof M)) c p := by
  have := Prod.mk.inj (M.once_eq.1.trans (e ▸ N.once_eq.1.symm)); rwa [this.1, this.2]
theorem Gives.guard {M N : Model} {c p} (f : Frame → (ℕ → Text) → Text) (e : M.once = N.once) (h : let _ := N; Gives (f guardFrame guardProof) c p) :
    let _ := M; Gives (f guardFrame guardProof) c p := by
  have := M.once_eq.2.trans (e ▸ N.once_eq.2.symm); simp only [Prod.mk.injEq] at this ⊢; rwa [this.1, this.2.1]
def textsOf (x : Inputs) (M : Model) (batch : Text) : Texts := ⟨modelFrame, guardFrame, modelProof x.modelFile, guardProof x.guardFile, batch, verdicts, laidOut⟩
/-- The key of a function in integers. -/
theorem keyed_model {M A B C D : Model} {batch p q r s t} (h : x.texts = .ok (textsOf x M batch))
    (a : Gives batch (x.choices "proof") p) (b : Gives (@modelProof A x.modelFile) (x.choices "ranges") q) (c : Gives (linkText (@modelFrame B)) (x.choices "link") r)
    (d : let _ := C; Gives (guardProof x.guardFile) (x.choices "guard") s) (e : let _ := D; Gives (linkText guardFrame) (x.choices "guard-link") t)
    (same : M.alone = A.alone ∧ M.alone = B.alone ∧ M.once = C.once ∧ M.once = D.once) (eager : batch.parameters.lazy = false) :
    Keyed x (textsOf x M batch) (p, q, r, s, t) :=
  keyed h a (b.weights (fun _ g => g _) same.1) (c.weights (fun f _ => linkText f) same.2.1) (Gives.guard (fun _ g => g _) same.2.2.1 d) (Gives.guard (fun f _ => linkText f) same.2.2.2 e) (a.expands eager)
theorem twin_model {M A B : Model} {batch n c q r} (h : Keyed x (textsOf x M batch) p) (a : Gives (twinText (@modelFrame A) n) (x.choices "twin") q)
    (b : Gives (linkText { @modelFrame B with n }) c r) (same : M.alone = A.alone ∧ M.alone = B.alone) : type_of% (h.twin (least := 18990) (a.weights (fun f _ => twinText f n) same.1)
      (b.weights (fun f _ => linkText { f with n }) same.2)) := h.twin (a.weights (fun f _ => twinText f n) same.1) (b.weights (fun f _ => linkText { f with n }) same.2)
def _root_.Readable.instDecidableRare.quick := instDecidableRare
theorem _root_.Readable.instDecidableRare.quick_eq : instDecidableRare = instDecidableRare.quick := rfl
set_option Elab.async false in set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``trial, ``keyTest, ``twinTest, ``textsOf]
end Readable.Kernel
