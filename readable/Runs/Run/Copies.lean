-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The copies that all sets share. -/
import Run.Runs
import Run.Strings
import Run.Counts
import Run.Forms
import Run.Risen
import Run.Packed
import Run.Moves
import Run.Order
namespace Readable.Kernel
open Lean Meta
/-- The same steps, which only write. -/
def writeAgain : List Definition → Std.HashMap ℕ ℕ → W (Std.HashMap ℕ ℕ)
  | [], copy => pure copy
  | (id, vs, body) :: rest, copy => do
    let x ← computed "again" []; emit (.define x.id vs (body.map (.reid fun i => copy.getD i i)))
    writeAgain rest (copy.insert id x.id)
def _root_.Readable.defineAgain.quick (l : List Definition) (copy : Std.HashMap ℕ ℕ) : P (Std.HashMap ℕ ℕ) := monadLift (writeAgain l copy)
theorem _root_.Readable.defineAgain.quick_eq : defineAgain = defineAgain.quick := by
  funext l; induction l with | nil => rfl | cons _ _ ih => funext _; rw [defineAgain]; simp only [ih]; rfl
def _root_.Readable.asLimbs.quick (x : Leaf) (n g : ℕ) : P (List Ix → Ex) := fun s => .ok (match asLimbs x n g s with | .ok f _ => f | _ => 0) s
theorem _root_.Readable.asLimbs.quick_eq : asLimbs = asLimbs.quick := by
  funext x n g s; unfold asLimbs.quick asLimbs; simp only [bind, EStateM.bind, parameters, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]; split_ifs <;> rfl
def _root_.Readable.defineApart.quick (name : String) (a : Arr) : W Arr := fun s => let r := defineApart name a s; (⟨a.shape, r.1.entry⟩, r.2)
theorem _root_.Readable.defineApart.quick_eq : defineApart = defineApart.quick := by
  funext name a s; refine Prod.ext (congrArg (Arr.mk · _) ?_) rfl; unfold defineApart; show ((ite _ _ _ : W Arr) s).1.shape = _; split <;> rfl
def copies (l : List Name) (pre := Name.anonymous) : MetaM Unit := (l.forM (discard <| Quick.copy (fun r => r.isConstOf ``Ex || r.isConstOf ``ExE || r.isConstOf ``Written) pre ·)).run' {}
noncomputable section
def bit (s : String) (d : ℕ) : Bool := (s.code % 1000003 / 2 ^ d % 2).beq 1
def half {β} (name : β → String) (d : ℕ) (b : Bool) : List β → List β := List.filter fun q => cond b (bit (name q) d) !bit (name q) d
/-- A search among ever fewer entries, whose lists the kernel keeps. -/
def sought {β} (name : β → String) (a : String) (d : ℕ) : List β → Option β :=
  Nat.rec (List.find? (name · = a)) (fun d r l => l.casesOn none fun x t => cond (bit a d) (r (half name d true (x :: t))) (r (half name d false (x :: t)))) d
theorem sought_eq {β} (name : β → String) (a d l) : sought name a d l = l.find? (name · = a) := by
  induction d generalizing l with | zero => rfl | succ d ih =>
    cases l; rfl; show cond _ (sought ..) (sought ..) = _
    cases e : bit a d <;> simp only [ih, half, List.find?_filter, cond] <;> congr <;> ext x <;> by_cases u : name x = a <;> simp [u, e]
theorem lookup_eq {β} (a : String) (l : List (String × β)) : l.lookup a = (sought Prod.fst a 8 l).map (·.2) := by
  rw [sought_eq]; induction l with | nil => rfl | cons x _ ih => by_cases e : x.1 = a <;> simp [List.lookup, e, ih, Ne.symm, beq_false_of_ne]
def wordAt (name : String) (n : ℕ) : P ℕ := do
  let p ← parameters
  let some (first, length) := (sought Prod.fst name 8 p.words).map (·.2) | throw s!"no words named {name}"
  require (length = n ∧ first + n ≤ p.share * p.cards) s!"the words named {name}"; pure first
def weightAt (name : String) : R Atom := do (sought Atom.name name 6 (← get).weights).getDM (throw s!"no weights named {name}")
run_meta copies [``wordAt, ``weightAt, ``inBits, ``declared]
def _root_.Readable.declare.quick : type_of% @declare := declared.quick
theorem _root_.Readable.declare.quick_eq : @declare = @declare.quick := declared_eq.trans declared.quick_eq
def _root_.Readable.Model.inOrder.quick := inBits.quick
theorem _root_.Readable.Model.inOrder.quick_eq : Model.inOrder = Model.inOrder.quick := inBits_eq.trans inBits.quick_eq
def _root_.Readable.firstWord.quick := wordAt.quick
theorem _root_.Readable.firstWord.quick_eq : firstWord = firstWord.quick := .trans (by unfold wordAt; simp only [← lookup_eq]; rfl) wordAt.quick_eq
def risen' (all : List FormPairs) : P Unit := fun s => if s.tested.any (·.1 == all) then .ok () s
  else if h : rising.quick all then .ok () { s with tested := ⟨all, rising.quick_eq ▸ h⟩ :: s.tested } else .error "constraints may cancel" s
set_option Elab.async false in run_meta copies [``risen']
def _root_.Readable.requireRising.quick := risen'.quick
theorem _root_.Readable.requireRising.quick_eq : requireRising = requireRising.quick :=
  .trans (by funext all s; unfold requireRising risen'; simp only [← rising.quick_eq]) risen'.quick_eq
def _root_.Readable.weight.quick := weightAt.quick
theorem _root_.Readable.weight.quick_eq : weight = weight.quick := .trans (by unfold weightAt; simp only [sought_eq]; rfl) weightAt.quick_eq
run_meta copies [``spans]
def _root_.Readable.Summand.has.quick := Kernel.spans.quick
theorem _root_.Readable.Summand.has.quick_eq : Summand.has = Summand.has.quick := spans_eq.trans Kernel.spans.quick_eq
run_meta copies [``fits, ``highestOf, ``taking, ``sizedIn]
def _root_.Readable.Summand.fits.quick := Kernel.fits.quick
theorem _root_.Readable.Summand.fits.quick_eq : Summand.fits = Summand.fits.quick := fits_eq.trans Kernel.fits.quick_eq
def _root_.Readable.degrees.quick := Kernel.highestOf.quick
theorem _root_.Readable.degrees.quick_eq : degrees = degrees.quick := degrees_eq.trans Kernel.highestOf.quick_eq
def _root_.Readable.takeTerms.quick := Kernel.taking.quick
theorem _root_.Readable.takeTerms.quick_eq : takeTerms = takeTerms.quick := taking_eq.trans Kernel.taking.quick_eq
def _root_.Readable.sizedBy.quick := Kernel.sizedIn.quick
theorem _root_.Readable.sizedBy.quick_eq : sizedBy = sizedBy.quick := sized_eq.trans Kernel.sizedIn.quick_eq
end
set_option Elab.async false in set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``batchText, ``Model.Long.batchText, ``instControlOwnCheck, ``instControlShared, ``instControlSharing, ``modelProof, ``guardProof, ``linkText, ``twinText, ``unpack, ``leads, ``Runs.onward, ``Runs.both, ``Runs.tie, ``Runs.along, ``Runs.pieces, ``instControlStage, ``instControlMove, ``instStackedStateTProd, ``instStackedEStateMOfInhabited,
  ``instControlTranscript, ``instControlOracles, ``instControlIndexState, ``instControlQueryState, ``instControlBinary, ``instControlStages, ``instControlDescent, ``instControlRelation,
  ``instControlFormat, ``instControlTimetable, ``instControlProgram, ``instControlStream, ``instControlMarked, ``instControlCommon, ``instControlProducts, ``instControlSetPoints, ``instControlMProd]
end Readable.Kernel
