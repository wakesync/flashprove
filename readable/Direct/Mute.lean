-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Twins that only take numbers, in every layer of states, whatever values they read. -/
import Direct.Logic
import Direct.Quiet
import Direct.Choices
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
/-- A monad of twins, with what it means that an action is mute. -/
class Muting (M : Type → Type) [Monad M] where
  Mute : ∀ {β}, M β → Prop
  pure : ∀ {β} {b : β}, Mute (pure b)
  bind : ∀ {α β} {m : M α} {f : α → M β}, Mute m → (∀ a, Mute (f a)) → Mute (m >>= f)
export Muting (Mute)
instance : Muting V := ⟨(Makes · ⊤), .pure trivial, fun h g => h.bind fun a _ => g a⟩
variable {M : Type → Type} [Monad M] [Muting M] {α β σ : Type} {l : List α}
instance : Muting (StateT σ M) := ⟨fun m => ∀ s, Mute (m s), fun _ => Muting.pure, fun h g s => Muting.bind (h s) fun p => g p.1 p.2⟩
namespace Muting
theorem made {m : V β} {Q} (h : Makes m Q) : Mute m := h.mono fun _ _ => trivial
theorem lift {m : M β} (h : Mute m) : Mute (StateT.lift m : StateT σ M β) := fun _ => bind h fun _ => pure
theorem get : Mute (StateT.get : StateT σ M σ) := fun _ => pure
theorem modifyGet {f : σ → β × σ} : Mute (StateT.modifyGet f : StateT σ M β) := fun _ => pure
theorem run {m : StateT σ M β} {s} (h : Mute m) : Mute (m.run s) := h s
theorem ite {c} [Decidable c] {m m' : M β} (h : Mute m) (g : Mute m') : Mute (if c then m else m') := by split <;> assumption
theorem elim {x : Option α} {m : M β} {f} (h : Mute m) (g : ∀ a, Mute (f a)) : Mute (x.elim m f) := by cases x; exacts [h, g _]
theorem getDM {x : Option β} {m : M β} (h : Mute m) : Mute (x.getDM m) := by cases x; exacts [h, pure]
theorem forM {f : α → M PUnit} (h : ∀ a, Mute (f a)) : Mute (l.forM f) := by induction l; exacts [pure, bind (h _) fun _ => ‹_›]
theorem foldlM {f : β → α → M β} {b} (h : ∀ b a, Mute (f b a)) : Mute (l.foldlM f b) := by
  induction l generalizing b with | nil => exact pure | cons a l ih => exact bind (h ..) fun _ => ih
variable [LawfulMonad M]
theorem map {m : M α} {f : α → β} (h : Mute m) : Mute (f <$> m) := bind_pure_comp f m ▸ bind h fun _ => pure
theorem run' {m : StateT σ M β} {s} (h : Mute m) : Mute (m.run' s) := map (h s)
theorem mapM {f : α → M β} (h : ∀ a, Mute (f a)) : Mute (l.mapM f) := by
  induction l with | nil => exact List.mapM_nil (m := M) ▸ pure | cons a l ih => rw [List.mapM_cons]; exact bind (h a) fun _ => bind ih fun _ => pure
theorem flatMapM {f : α → M (List β)} (h : ∀ a, Mute (f a)) : Mute (l.flatMapM f) := by
  induction l with | nil => exact List.flatMapM_nil (m := M) ▸ pure | cons a l ih => rw [List.flatMapM_cons]; exact bind (h a) fun _ => bind ih fun _ => pure
theorem forIn {f : α → β → M (ForInStep β)} {b} (h : ∀ a b, Mute (f a b)) : Mute (forIn l b f) := by
  induction l generalizing b with
  | nil => exact List.forIn_nil (m := M) ▸ pure
  | cons a l ih => rw [List.forIn_cons]; exact bind (h a b) fun x => by cases x; exacts [pure, ih]
theorem fail : Mute (V.fail : V β) := Makes.fail
theorem require {b} : Mute (V.require b) := made .require
theorem fresh : Mute V.fresh := fun _ => Gives.fresh.mono fun _ _ _ _ => trivial
theorem choice : Mute V.choice := fun _ => Gives.choice
theorem given [Setting] {a b} : Mute (V.given a b) := made .given
end Muting
open Lean Meta Elab Tactic
/-- By the head of the action: a rule, a case split, a lemma of its own, or its definition. -/
partial def muted (goal : MVarId) : TermElabM Unit := do
  let (_, goal) ← goal.intros
  goal.withContext do
  let t ← instantiateMVars (← goal.getType); let m ← whnfCore t.appArg!; let goal ← goal.replaceTargetDefEq (t.appFn!.app m)
  let .const c _ := m.getAppFn | throwError "not mute: {m}"
  if isRecCore (← getEnv) c then
    let (x, goal) ← goal.generalize #[{ expr := m.getAppArgs[(← getConstInfoRec c).getMajorIdx]! }]
    return ← (← goal.cases x[0]!).forM (muted ·.mvarId)
  let rule := ``Muting ++ c.componentsRev.head!
  if (← getEnv).contains rule && (c.getPrefix == ``V || !(`Readable).isPrefixOf c) then return ← (← goal.applyConst rule).forM muted
  let info ← getConstInfo c; let own := c ++ `mute
  let plain ← forallTelescope info.type fun xs _ => xs.allM fun x => return ((← inferType x).find? (·.isConstOf ``V)).isNone
  let some body ← unfoldDefinition? m | throwError "not mute: {m}"
  unless plain && c.componentsRev.head! == `V do return ← muted (← goal.replaceTargetDefEq (t.appFn!.app body))
  unless (← getEnv).contains own do
    let (type, value) ← withLCtx {} {} <| forallTelescope info.type fun xs _ => do
      let whole := mkAppN (mkConst c) xs; let claim ← mkAppM ``Mute #[whole]; let proof ← mkFreshExprMVar claim
      muted (← proof.mvarId!.replaceTargetDefEq (claim.appFn!.app (← unfoldDefinition whole)))
      pure (← mkForallFVars xs claim, ← mkLambdaFVars xs (← instantiateMVars proof))
    addDecl (.thmDecl { name := own, levelParams := [], type, value })
  goal.assign (mkAppN (mkConst own) m.getAppArgs)
elab "mute " names:ident* : command => Command.liftTermElabM do for n in names do
  let c ← realizeGlobalConstNoOverload n
  forallTelescope (← getConstInfo c).type fun xs _ => do muted (← mkFreshExprMVar (← mkAppM ``Mute #[mkAppN (mkConst c) xs])).mvarId!
end Readable.Direct
