-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The part of a value that steers a run. -/
import Protocol.TwinKey
import Consts.Derived
namespace Readable.Kernel
open Lean Elab Command Term Meta
/-- strip x keeps what steers a run; fill takes that from t, and all else from x. -/
class Control (α : Type) where
  strip : α → α
  fill : (t x : α) → α
export Control (strip fill)
class Control.Right (α : Type) [Control α] : Prop where
  ok : ∀ x : α, fill (strip x) x = x
namespace Control
variable {α β : Type}
@[reducible] def unread (α : Type) [Inhabited α] : Control α := ⟨fun _ => default, fun _ x => x⟩
@[reducible] def whole (α : Type) : Control α := ⟨fun x => x, fun t _ => t⟩
instance [Inhabited α] : @Right α (unread α) := @Right.mk _ (_) fun _ => rfl
instance : @Right α (whole α) := @Right.mk _ (_) fun _ => rfl
/-- Types that hold nothing unread. -/
class Plain (α : Type) : Prop
instance (priority := high) [Plain α] : Control α := whole _
instance [DecidableEq α] : Plain α := {}
instance [Plain α] : Plain (List α) := {}
instance [Plain α] : Plain (Option α) := {}
instance [Plain α] [Plain β] : Plain (α × β) := {}
instance [Plain α] [Plain β] : Plain (Assoc α β) := {}
instance : Inhabited (P α) := ⟨throw ""⟩
instance {m} [Inhabited (m (α × β))] : Inhabited (StateT β m α) := ⟨fun _ => default⟩
instance : Inhabited Written := ⟨{}⟩
instance [Plain α] : Plain (Array α) := {}
instance [Plain α] {p} : Plain (@Subtype α p) := {}
instance : Control (P α) := unread _
instance : Inhabited ExE := ⟨0⟩
instance : Inhabited LeafE := ⟨⟨0⟩⟩
instance (priority := low) : Inhabited Arr := ⟨⟨[], default⟩⟩
instance : Control ExE := unread _
instance (priority := high + 1) [Inhabited β] : Control (α → β) := unread _
instance : Control Ex := unread _
instance : Control Written := unread _
instance [Plain α] [Plain β] : Plain (α ⊕ β) := {}
noncomputable def stripAll [Control α] : List α → List α := Consts.mapped strip
noncomputable def fillAll [Control α] : List α → List α → List α := List.rec (fun _ => []) fun a _ r x => fill a (x.headD a) :: r x.tail
noncomputable instance [Control α] : Control (List α) := ⟨stripAll, fillAll⟩
instance [Control α] [Right α] : Right (List α) := ⟨fun x => show fillAll (stripAll x) x = x by induction x <;> simp_all [stripAll, Consts.mapped, fillAll, Right.ok]⟩
end Control
noncomputable section
/-- control T f g derives the instance, in which the fields f and g are unread. A drawn prime q and ways are kept whole. -/
syntax "control% " ident (ppSpace ident)* : term
elab_rules : term <= expected | `(control% $T $skip*) => do
  let I ← getConstInfoInduct (← realizeGlobalConstNoOverloadWithInfo T)
  let mut A := #[]; let mut F := #[]
  for c in I.ctors do
    let info ← getConstInfoCtor c
    let names ← forallTelescope info.type fun xs _ => (xs.extract info.numParams).mapM (·.fvarId!.getUserName)
    let a := names.map fun n => mkIdent (n.eraseMacroScopes.appendAfter "_a"); let b := names.map fun n => mkIdent (n.eraseMacroScopes.appendAfter "_b")
    let mut test : Array Lean.Term := #[]; let mut args : Array Lean.Term := #[]
    for i in [0:names.size] do
      let other ← if I.ctors.length = 1 then `(x.$(mkIdent names[i]!):ident) else `(match x with | $(mkIdent c) $b* => $(b[i]!) | _ => $(a[i]!))
      if names[i]! == `q ∧ I.name ∈ [``Late, ``Page, ``LateSum] ∨ names[i]! == `ways then args := args.push a[i]!; test := test.push a[i]! else
      if skip.any (·.getId == names[i]!) then args := args.push other; test := test.push (← `(default)) else
        test := test.push (← `(strip $(a[i]!))); args := args.push (← `(fill $(a[i]!) $other))
    A := A.push (← `(Parser.Term.matchAltExpr| | $(mkIdent c) $a* => $(mkIdent c) $test*))
    F := F.push (← `(Parser.Term.matchAltExpr| | $(mkIdent c) $a* => $(mkIdent c) $args*))
  elabTermEnsuringType (← `(Control.mk (fun t => match t with $A:matchAlt*) (fun t x => match t with $F:matchAlt*))) expected
macro "rightly%" : term => `(⟨fun x => by cases x <;> (conv_lhs => whnf) <;> congr 1 <;> exact Control.Right.ok _⟩)
macro "#control " T:ident* : command => return ⟨mkNullNode (← T.flatMapM fun (t : Ident) => return #[← `(command| instance : Control $t:ident := control% $t:ident), ← `(command| instance : Control.Right $t:ident := rightly%)])⟩
section
variable {α β : Type} [Control α] [Control β]
instance : Control (Option α) := control% Option
instance [Control.Right α] : Control.Right (Option α) := rightly%
instance : Control (α × β) := control% Prod
instance [Control.Right α] [Control.Right β] : Control.Right (α × β) := rightly%
instance : Control (MProd α β) := control% MProd
instance [Control.Right α] [Control.Right β] : Control.Right (MProd α β) := rightly%
instance : Control (α ⊕ β) := control% Sum
instance [Control.Right α] [Control.Right β] : Control.Right (α ⊕ β) := rightly%
instance : Control (Array α) := control% Array
instance [Control.Right α] : Control.Right (Array α) := rightly%
instance : Control (Assoc α β) := control% Assoc
instance [Control.Right α] [Control.Right β] : Control.Right (Assoc α β) := rightly%
instance : Control (TermOf α) := control% TermOf
instance [Control.Right α] : Control.Right (TermOf α) := rightly%
instance : Control (Factors α) := control% Factors
instance [Control.Right α] : Control.Right (Factors α) := rightly%
end
macro "#plain " T:ident* : command => return ⟨mkNullNode (← T.mapM fun (t : Ident) => `(command| instance : Control.Plain $t:ident := {}))⟩
/-- Derives what these types and those of their fields lack. -/
partial def derive (c : Name) : StateRefT NameSet CommandElabM Unit := do
  if (← get).contains c then return
  modify (·.insert c)
  let has (cls : Name) (t : Expr) : MetaM Bool := return (← synthInstance? (mkApp (mkConst cls) t)).isSome
  match ← getConstInfo c with
  | .defnInfo d => if d.hints matches .abbrev ∧ d.type.getForallBody.isSort then d.value.getUsedConstants.forM derive
  | .inductInfo i =>
    if i.numParams > 0 ∨ i.type != .sort 1 then return
    if ← liftTermElabM (has ``Control (mkConst c)) then return
    let fields ← liftTermElabM <| i.ctors.flatMapM fun k => do
      forallTelescope (← getConstInfo k).type fun xs _ => do (← xs.toList.filterM (notM <| isProof ·)).mapM (inferType ·)
    for t in fields do unless t.isForall do t.getUsedConstants.forM derive
    if i.isRec then return
    elabCommand (← if ← liftTermElabM (fields.allM (has ``Control.Plain ·)) then `(#plain $(mkIdent c)) else `(#control $(mkIdent c)))
  | _ => pure ()
elab "#steer " T:ident* : command => do ((← liftCoreM (T.mapM (realizeGlobalConstNoOverloadWithInfo ·))).forM derive).run' {}
-- These hold closures only in classes of models.
#plain Table Model TiedLeaf Sealed Tie Parameters
instance : Control Vouched := let _ : Control (List Leaf) := .whole _; control% Vouched read
instance : Control.Right Vouched := ⟨fun _ => rfl⟩
#steer Paged Counts Record KL.Main.Given
instance : Control Leaf := control% Leaf id
instance : Control.Right Leaf := rightly%
instance : Control Coin := control% Coin name
instance : Control.Right Coin := rightly%
instance : Control Program := control% Program steps tosses checks data names drawn kinds index told circuit covers notes
instance : Control.Right Program := rightly%
instance (priority := high + 2) : Control (Array ((List Ix → Ex) → Ex)) := .unread _
instance (priority := high + 2) : Control (List (Ix → Ix → ExE)) := .unread _
instance (priority := high + 2) : Control (Array Ex) := .unread _
instance (priority := high + 2) : Control (List RootTerm) := .unread _
instance : Control LeafE := control% LeafE id
instance : Control.Right LeafE := rightly%
instance : Control CoinE := control% CoinE name
instance : Control.Right CoinE := rightly%
#steer Atom
@[reducible] def atoms : ℕ → Control Atom | 0 => .whole _ | n + 1 => let _ := atoms n; control% Atom
theorem atoms_ok : ∀ n, @Control.Right _ (atoms n) | 0 => inferInstance | n + 1 => let _ := atoms n; have := atoms_ok n; @Control.Right.mk _ (_) fun x => by cases x; (conv_lhs => whnf); congr 1 <;> exact Control.Right.ok _
instance : Control Atom := atoms 64
instance : Control.Right Atom := atoms_ok 64
#steer Transcript Oracles IndexState QueryState Binary Stages Descent Relation Format Model.Timetable Model.Common Model.Marked Model.Stream
  Products SetPoints Model.Shape KL.Ten.Block Own Sheet Tie OwnCheck Model.Projected Model.Attended Stage Move Sharing Model.Long.Shared
end
end Readable.Kernel
