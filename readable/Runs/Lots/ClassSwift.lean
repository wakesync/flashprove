-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.ClassTests
import Consts.Class.Rec
import Consts.Digest.Cuts
/- Copies of these tests for the kernel. -/
namespace Consts
open Readable Readable.Menu Lean Elab Meta
def tested (p : Parameters) : List (String × ℕ × ℕ) :=
  (p.words.filter fun q => ¬['/', 't', 'i', 'l', 'e', 's'] <:+: toList q.1 ∨ rangeOf q.1 = (0, 1)).sortBy (·.2.1 ≤ ·.2.1)
theorem tested_is : @Menu.tested = @tested := funext fun _ => congrArg (List.sortBy · _) (List.filter_congr fun _ _ => by simp [← toList_eq, or_comm])
theorem lawful : @LawfulBEq String (@instBEqOfDecidableEq _ same') := @instLawfulBEq _ same'
theorem lawful_eq : HEq instLawfulBEqString lawful := proof_irrel_heq ..
run_cmd modifyEnv (copies.addEntry · (``instLawfulBEqString, ``lawful, ``lawful_eq))
def log2 (n : ℕ) : ℕ := cond (n.ble 1) 0 ((n - 1).log2 + 1)
@[swift] theorem log2_eq : @Readable.log2 = @log2 := funext fun n => by
  unfold log2; cases e : n.ble 1; swap; · exact Nat.clog_of_right_le_one (Nat.le_of_ble_eq_true e) 2
  have : 1 < n := Nat.lt_of_not_le fun h => by simp [Nat.ble_eq_true_of_le h] at e
  have a := @Nat.lt_log2_self (n - 1); have b := Nat.log2_self_le (show n - 1 ≠ 0 by omega)
  exact le_antisymm ((Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.le_of_pred_lt a)) ((Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega))
noncomputable section
#derive inserted := @List.orderedInsert
#derive sortBy := @List.sortBy inserted.eq
@[swift] theorem sortBy_eq : @List.sortBy = @sortBy := sortBy.eq
def scanl.{u, v} {β : Type u} {α : Type v} (f : β → α → β) (b : β) (l : List α) : List β := l.rec (motive := fun _ => β → _) ([·]) (fun a _ ih b => b :: ih (f b a)) b
@[swift] theorem scanl_eq : @List.scanl = @scanl := by funext β α f b l; induction l generalizing b; rfl; rename_i ih; rw [List.scanl_cons, ih]; rfl
def starts (x : Area) : List (ℕ × ℕ) × ℕ := let sorted := sortBy x.tensors fun a b => b.1.ble a.1; let firsts := scanl (·.add <| Nat.pow 2 ·.1) 0 sorted
  ((sorted.map (·.2)).zip firsts, firsts.getLast!)
@[swift] theorem areaStarts_eq : @Area.starts = @starts := by
  funext x; simp only [starts, ← sortBy_eq, ← scanl_eq, show ∀ a b, Nat.ble a b = decide (b ≥ a) from fun _ _ => Bool.eq_iff_iff.2 (by simp)]; rfl
def partition.{u} {α : Type u} (p : α → Bool) (l : List α) := (Rec.filter p l, Rec.filter (not ∘ p) l)
@[swift] theorem partition_eq : @List.partition = @partition := by funext α p l; rw [List.partition_eq_filter_filter, Rec.filter_eq]; rfl
def half {β} (d : ℕ) (b : Bool) : List (String × β) → List (String × β) := Rec.filter fun q => (tag q.1).testBit d = b
/-- A search among ever fewer entries, whose lists the kernel keeps. -/
def sought {β} (a : String) (d : ℕ) : List (String × β) → Option β :=
  Nat.rec (Rec.lookup a) (fun d ih l => l.casesOn none fun x t => cond ((tag a).testBit d) (ih (half d true (x :: t))) (ih (half d false (x :: t)))) d
theorem sought_eq {β} (a : String) (d) (l : List (String × β)) : sought a d l = l.lookup a := by
  induction d generalizing l with
  | zero => exact Rec.lookup_eq ▸ rfl
  | succ d ih =>
    have h l : (half d ((tag a).testBit d) l : List (_ × β)).lookup a = l.lookup a := by
      rw [half, ← Rec.filter_eq]; induction l; rfl; rename_i x _ ih
      by_cases e : a = x.1; · simp [e, List.lookup]
      rw [List.filter_cons]; split <;> simp [List.lookup, beq_false_of_ne e, ih]
    cases l; rfl; rw [← h]; show cond _ (sought ..) (sought ..) = _; cases (tag a).testBit d <;> exact ih _
def firstWord (name : String) (n : ℕ) : P ℕ := do
  let p ← parameters
  let some (first, length) := sought name 9 p.words | throw s!"no words named {name}"
  require (length = n ∧ first + n ≤ p.share * p.cards) s!"the words named {name}"; pure first
end
#copy firstWord
@[swift] theorem firstWord_eq : @Readable.firstWord = @Lots.ClassSwift.Consts.firstWord.swift :=
  .trans (by unfold firstWord; simp only [sought_eq]; rfl) Lots.ClassSwift.Consts.firstWord.swift.eq
#copy rangeOf tested
@[swift] theorem tested_eq : @Menu.tested = @Lots.ClassSwift.Consts.tested.swift := tested_is.trans Lots.ClassSwift.Consts.tested.swift.eq
#copy KL.Lots.entryAt KL.Menu.layers instDecidableEqTree instDecidableEqYard instDecidableEqValues KL.Lots.instDecidableEqRule areasOf rangeOf Class.given tagged Menu.grouped streamChannels Hybrid.bounds endOracles layWith Known.cuts Known.parts instDecidableEqTiled laidFrom doubled setsWith bookings Class.inner Named.get Known.p Known.named Known.word Known.form Known.reading
  Known.shape Known.each Known.survey Wording.areaFits Wording.room modelReadings layerReadings
theorem swapped {α β : Type} {f : α → β → Bool} {a a' b b'} (x : a = a') (y : b = b') (h : f a' b' = true) : f a b = true := x ▸ y ▸ h
/-- A proof from pieces. The state has the number and the length of the runs for each test on a list. -/
partial def inPieces (t : Expr) : StateT (List (ℕ × ℕ)) J Expr := do
  let fast (e : Expr) : MetaM (Expr × Expr) := do (← (swifter e).run' {``started}).getDM (return (e, ← mkEqRefl e))
  let t ← whnfCore t
  if let some (a, b) := t.and? then return mkApp4 (mkConst ``And.intro) a b (← inPieces a) (← inPieces b)
  if t.isAppOf ``Named.Fine ∨ t.isAppOf ``Alike then return ← inPieces (← unfoldDefinition t)
  if t.isAppOf ``Each then return ← inPieces (← whnf t)
  if t.isTrue then return mkConst ``trivial
  let some (α, a, b) := t.eq? | let d ← mkDecide t; return mkApp3 (mkConst ``of_decide_eq_true) t d.appArg! (← inPieces (← mkEq d (mkConst ``true)))
  let both (x y : Expr × Expr) (h : Expr) : MetaM Expr :=
    return mkAppN (mkConst ``swapped) #[← inferType x.1, ← inferType y.1, a.appFn!.appFn!, a.getArg! 1, x.1, a.getArg! 2, y.1, x.2, y.2, h]
  match a.getAppFnArgs with
  | (``List.all, #[β, l, p]) =>
    let (n, k) ← modifyGet fun s => (s.head!, s.tail); let x ← fast l; let y ← fast p; both x y (← overRuns β y.1 x.1 (.replicate n k))
  | (``KL.Lots.Tree.all, #[β, p, T]) => let x ← fast p; let T := (← whnf T.appArg!).appArg!; both x (T, ← mkEqRefl T) (← overTree β x.1 T)
  | _ => let x ← fast a; let y ← fast b; let u ← getLevel α
         return mkApp6 (mkConst ``Eq.trans [u]) α a x.1 b x.2 (mkApp6 (mkConst ``Eq.trans [u]) α x.1 y.1 b (← job α x.1 y.1) (mkApp4 (mkConst ``Eq.symm [u]) α b y.1 y.2))
def knownFacts (n : Lean.Name) : MetaM (Expr × Array (Expr × Expr × Expr)) := do
  let (head, l, plan) := if n.getString! = "computed" then (``Known.Computed.mk, ["known", "onceClass", "P"], [(21, 150), (0, 0), (9, 3), (7, 4), (17, 2), (4, 20), (0, 0), (0, 0)]) else
    (``Known.Tested.mk, ["known", "site", "seats_", "fileds", "P", "survey"], [(4, 20), (0, 0), (7, 4), (0, 0), (0, 0), (15, 3), (32, 100), (9, 8)])
  let head := mkAppN (mkConst head) (l.map (mkConst <| n.getPrefix.str ·)).toArray
  let (all, jobs) ← ((((← forallTelescope (← inferType head) fun xs _ => xs.mapM (inferType ·)).mapM inPieces).run' plan).run n).run #[]
  pure (mkAppN head all, jobs)
/-- Pieces of computed or tested, and then the whole. -/
elab "#known " n:ident i:num of:num : command => Command.liftTermElabM do
  for ((t, a, b), k) in (← knownFacts n.getId).2.zipIdx do if k % of.getNat = i.getNat then
    addDecl (.thmDecl { name := n.getId.str s!"piece{k}", levelParams := [], type := mkApp3 (mkConst ``Eq [1]) t a b, value := mkApp2 (mkConst ``Eq.refl [1]) t a })
elab "#known " n:ident : command => Command.liftTermElabM do
  let value := (← knownFacts n.getId).1; addDecl (.thmDecl { name := n.getId, levelParams := [], type := ← inferType value, value })
end Consts
