-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The gauge of batches in bf16. -/
import Gauge.Advice.Stage
import Protocol.Chain.Schedule
import Protocol.Mixed.Schedule
set_option linter.unusedSectionVars false
namespace Readable.Advised
section
def Descent.start (least : ℕ) : Descent := { least }
def Stages.start (spare : ℕ) : Stages := { spare }
def Binary.start : Binary := {}
def QueryState.start : QueryState := {}
twinA Descent.start Stages.start Binary.start QueryState.start
variable [Setting] {ω : World} {α β σ τ : Type} [Sem α β] [Sem σ τ]
def runToEnd.V {N} [Monad N] (lift : Advised.V Unit → N Unit) (x : StateT τ N β) (start : τ) : N β :=
  x.run start >>= fun p => lift (pure ()) >>= fun _ => pure p.1
theorem runToEnd.den {M N} [Monad M] [Monad N] [LawfulMonad M] [LawfulMonad N] [MonadSem M N] [MonadLiftT P M] [LiftSem P M]
    {x : StateT σ M α} {y s t e}
    (a : den ω x y) (b : den ω s t) : den ω (runToEnd x s e) (runToEnd.V (LiftSem.lift P M) y t) :=
  den_bind (den_run a b) fun _ le _ _ h => den_bind (den_monadLift (den_unasked _)) fun _ le _ _ _ =>
    den_pure (Sem.mono le h.1)
def toDelegation.V (x : StateT Descent.V (StateT Stages.V (StateT Binary.V (StateT QueryState.V (StateT IndexState.V
    (StateT Oracles.V Advised.V))))) β)
    (least spare : ℕ) : StateT IndexState.V (StateT Oracles.V Advised.V) β :=
  runToEnd.V (LiftSem.lift P I) (runToEnd.V (LiftSem.lift P D) (runToEnd.V (LiftSem.lift P B) (runToEnd.V (LiftSem.lift P S) x
    (Descent.start.V least)) (Stages.start.V spare)) Binary.start.V)
    QueryState.start.V
@[denA] theorem toDelegation.den {x : F α} {y least spare} (h : den ω x y) :
    den ω (toDelegation x least spare) (toDelegation.V y least spare) :=
  runToEnd.den (runToEnd.den (runToEnd.den (runToEnd.den h (den_app Descent.start.den (den_refl ω least) :))
    (den_app Stages.start.den (den_refl ω spare) :)) Binary.start.den)
    QueryState.start.den
end
open Readable.Model Model
twin_pageA Protocol.Norm
twin_pageA Protocol.Attention
twin_pageA Protocol.Layer
twin_pageA Protocol.Classifier.Repeated
twin_pageA Protocol.Safeguard
def _root_.Readable.Advised.Model.under.V [Setting] : Axes → ℕ → StateT Relation.V V Tensor.V
  | [], _ => pure 0
  | x :: rest, n => do
    let lower ← StateT.lift (marking.V [x] (· < n / volume rest)) >>= fun a => pure (a : Tensor.V)
    let less ← rest.foldlM (fun (a : Tensor.V) y => return a * (← StateT.lift (marking.V [y] fun _ => true))) lower
    if rest = [] then return less
    pure (less + (← StateT.lift (marking.V [x] (· = n / volume rest))) * (← V rest (n % volume rest)))
@[denA] theorem den_under [Setting] {ω} : ∀ {A : Axes} {n : ℕ}, den ω (under A n) (under.V A n)
  | [], _ => by rw [under, under.V]; twinA
  | x :: rest, n => by
    have ih := @den_under _ ω rest (n % volume rest); change List Axis at rest
    rw [under, under.V]; generalize under rest _ = y at ih; show den _ _ _; twinA
twin_pageA Protocol.Head
twin_pageA Protocol.Schedule
twin_pageA Protocol.ForProofs.Order
twin_pageA Protocol.Batch
twin_pageA Protocol.Floats.Advice
@[denA] theorem den_pushes [Setting] {ω} : den ω (monadLift pushAdvised : F Unit) (LiftSem.lift P F V.push) := den_monadLift (M := P) (M' := F) den_pushAdvised
twin_pageA Protocol.Floats.Closing
twin_overA aloof
twin_pageA Protocol.Floats.Late
section
variable [Setting] {ω : World} {α β : Type} [Sem α β] {l : List α} {m : List β}
@[denA] theorem den_sublists : den ω l m → den ω l.sublists m.sublists := fun h => by
  induction h with
  | nil => exact .cons .nil .nil
  | cons e _ ih => rw [List.sublists_cons, List.sublists_cons]; exact List.rel_flatMap ih fun _ _ x => .cons x (.cons (.cons e x) .nil)
@[denA] theorem den_argmax {f : α → ℚ} {g} : den ω f g → den ω l m → den ω (l.argmax f) (m.argmax g) := fun k h => by
  unfold List.argmax; have z : den ω (none : Option α) (none : Option β) := .none; revert z; generalize (none : Option α) = o, (none : Option β) = u
  induction h generalizing o u with
  | nil => exact id
  | cons e _ ih =>
    refine fun o => ih _ _ ?_
    cases o; swap; · exact .some e
    rename_i d; simp only [List.argAux, den_eq (den_app k e), den_eq (den_app k d)]; exact den_ite (.some e) (.some d)
end
def onBoth (k : ℕ) : Advised.Values → Advised.Values → ℕ := fun x y => if table x = zeros ∧ table y = zeros then k else top
instance : Frozen (Advised.Values → Advised.Values → ℕ) ℕ := ⟨(· (values zeros) (values zeros)), onBoth⟩
instance [Setting] : Freezes ((List Ix → Ex) → (List Ix → Ex) → Ex) := ⟨fun h _ le _ x d _ l _ y e => by
  show den _ _ (ite ..); split; swap; · exact Graded.most
  obtain ⟨a, b⟩ := ‹_ ∧ _›; exact h _ le _ _ (a ▸ Freezes.ok d) _ l _ _ (b ▸ Freezes.ok e)⟩
twin_pageA Protocol.Mixed.Houses
twin_pageA Protocol.Mixed.Housed
twin_structureA Floats
instance [Setting] : LiftSem H L := ⟨fun x s => x.run s.lodging >>= fun y => pure (y.1, { s with lodging := y.2 }), fun {_ _ _ ω x y} h => by
  show den (α := Floats → F (_ × Floats)) ω (fun s => x.run s.lodging >>= fun y => pure (y.1, { s with lodging := y.2 })) _; twinA⟩
twin_overA orHoused
twin_pageA Protocol.Floats.Stage
twin_overA exactStageWith
instance : Plain KL.Bf16.Entry := {}
instance : Plain KL.Spec.Lin := {}
instance : Plain KL.Main.Given := {}
twin_pageA Protocol.Floats.Shape
twin_pageA Protocol.Floats.Site
section
open Readable.Bfloat
variable [Setting] [M : Bfloat] {ω : World}
@[denA] theorem den_layoutList {x} : den ω (layoutList x) (V.new ⟨[volume Readable.spans, M.spans], 0, false⟩) := acts fun ω le s _ _ _ _ _ m w v => by
  obtain ⟨r, rfl, rfl⟩ := new_ok w; ranA [layoutList, listData] at v; obtain ⟨-, v⟩ := v
  revert v; rcases e : s.data.find? _ with _ | q <;> intro v <;> ranA [e] at v <;> obtain ⟨rfl, rfl⟩ := v
  exacts [⟨ω, le_rfl, den_held (m.listed r.le).1, (m.listed r.le).2⟩, ⟨ω, le_rfl, den_held (m.clean.data q (Array.mem_of_find?_eq_some e)), m.tick⟩]
twinA layoutMap inLimbs
def Bfloat.asListed.V (L : Sharing.V) : Seating.V := { alone.V with
  byPosition := Sharing.byPosition.V L, foreign tiles tile keys := Sharing.foreign.V L tiles tile keys >>= Bfloat.inLimbs.V }
@[denA] theorem den_asListed : den ω asListed Bfloat.asListed.V := fun _ _ L K h => by
  obtain ⟨a, b, c, -, d, e, f, g, i, j, -, k⟩ := @alone.den _ _ _
  refine ⟨a, b, c, ?_, d, e, f, g, i, j, ?_, k⟩ <;> dsimp only [asListed, Bfloat.asListed.V, Seating.byPosition, Seating.foreign] <;> twinA
twinA seatings
instance : LiftSem X Y := ⟨fun x s => LiftSem.lift P L ((x.run s.1).run s.2) >>= fun y => pure (y.1.1, y.1.2, y.2), fun h _ l _ _ d =>
  den_bind (den_monadLift (M := P) (M' := L) (den_run (den_run (Sem.mono l h) d.1) d.2)) fun _ _ _ _ y => den_pure (And.intro y.1.1 (And.intro y.1.2 y.2))⟩
end
twin_pageA Protocol.Floats.Layer
twin_pageA Protocol.Floats.Ends
twin_pageA Protocol.Floats.Schedule
def _root_.Readable.Bfloat.plainText [Bfloat] (work file : ℕ) := Bfloat.batchText work file
twinA Bfloat.plainText
instance : Plain KL.Bf16.Mix.Curve := {}
instance : Plain KL.Bf16.Mix.Turn := {}
twinA Menu.Hybrid.opened Menu.Hybrid.whole Menu.Hybrid.parted
twin_pageA Protocol.Mixed.Shape
twin_pageA Protocol.Mixed.Steps
twin_pageA Protocol.Mixed.Scan
twin_pageA Protocol.Mixed.Experts
twin_pageA Protocol.Mixed.Schedule
end Readable.Advised
