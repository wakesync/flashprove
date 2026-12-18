-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Batches of the class for long requests go piece by piece. -/
import Run.Classes
namespace Readable.Kernel
open Lean Meta Elab Term Command Menu
deriving instance Inhabited for Seating, Common, Axles, Site, Menu.Far.Piece
def byPlace {m : Type → Type} [Monad m] {α β : Type} [Inhabited α] (f : α → m β) (l : List α) : m (List β) := (List.range l.length).mapM (f l[·]!)
theorem byPlace_eq {m α β} [Monad m] [LawfulMonad m] [Inhabited α] : @List.mapM m _ α β = byPlace := by
  funext f l; refine .trans (congrArg _ ?_) (List.mapM_map (f := (l[·]!))); exact List.ext_getElem (by simp) (by simp +contextual)
def OnPieces : Prop := @List.mapM R _ Menu.Far.Piece (Tensor × Tensor × Tensor) = byPlace
theorem onPieces : OnPieces := byPlace_eq
elab "#cut_far " n:ident K:term:max x:term:max choices:term:max : command => liftTermElabM <| patient do
  let text ← whnfR (← instantiateMVars (← elabTermAndSynthesize x none)); let choices ← elabTermAndSynthesize choices none
  unsafe Walk.cutClaim n.getId (mkApp6 (mkConst ``GivesOr) (mkConst ``tests) (mkConst ``no_test) text choices (← Walk.someProgram) (← Walk.someProgram))
    [(`model, ← elabTermAndSynthesize K none), (`choices, choices)] { classes with facts := ``OnPieces :: classes.facts }
end Readable.Kernel
