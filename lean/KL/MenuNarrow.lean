-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuNarrow.lean: a frame under its lines and budgets, and its debts (spec/COMPILER.md, section 3). -/
import KL.CcLever
import KL.MenuBudget
import KL.MenuCut
import KL.MenuListed
namespace KL.Menu
open Spec Ends Narrow
variable [Depth] (D : Llama.Dial)
omit [Depth] in
/-- Untrusted: a line from its text. KL/DslWalkClass compares the lines with the spec's. -/
def readLine (words : String → Option Narrow.Word) (runs : String → Option Views.Run) (text : String) : Option Line :=
  let plain (x : String) := match cutAt ['@'] x with | [r, j] => (numberIn j).bind fun j => (runs r).map (·.at j) | _ => if x.startsWith top then some (Narrow.own x) else words x
  let word (x : String) := if x.startsWith "!" then (plain (x.drop 1).toString).map (·.not) else plain x
  let size (x : String) : Option Size := match cutAt ['*'] x with | n :: l => do pure ⟨← numberIn n, ← l.mapM word⟩ | _ => none
  let parts (x : String) := (cutAt ['~'] x).filter (· ≠ "")
  match cutAt ['[', ']'] text with
  | [x] => match parts x with | ["word", name, a, b] => do pure (.word name (← numberIn a) (← numberIn b)) | _ => none
  | [x, g, y] => ((parts g).mapM word).bind fun g => match parts x, parts y with
    | ["off"], [] => some (.off g) | ["one"], l => some (.one g l) | ["same"], [a, b] => do pure (.same g (← size a) (← size b)) | ["most"], [a, b] => do pure (.most g (← numberIn a) (← size b))
    | ["lever", name, p], [s] => do
      let p : Place ← if p.startsWith "layer" then let n := (p.drop 5).toString.splitOn "/"; (n.headD "").toNat?.map (⟨· + 1, "/".intercalate n.tail⟩) else some ⟨0, p⟩
      pure (.lever name p g (← (s.splitOn ",").mapM (·.toInt?)))
    | _, _ => none
  | _ => none
@[noinline] def readLines (words : List Narrow.Word) (runs : List Views.Run) : Option (List Line) := let a := Std.HashMap.ofList (words.map fun x => (x.shown, x)); let b := Std.HashMap.ofList (runs.map fun x => (x.1, x)); (cutAt [';'] Depth.lines).mapM (readLine (a[·]?) (b[·]?))
/-- Untrusted: the tables of angles in ints, from a pinned turn or amplitude. -/
def angled (lines : List Line) (W : World) : List (Nm × (List ℕ → ℤ)) := let at' key := lines.findSome? fun | .lever _ p g s => if p = ⟨0, "model/ints/" ++ key⟩ ∧ (product g).val W 0 = 1 then some s.toArray else none | _ => none
  let turn := at' "turn"; let loud := at' "amplitude"; let entry (a : Array ℤ) j := a.getD (if a.getD 0 0 = 0 then 1 else 1 + j) 0
  if turn.isNone ∧ loud.isNone then [] else
  let made := (Array.range 64).map fun j => Thunk.mk fun _ => let z := turn.elim (0, 0) fun a => (entry a (2 * j), entry a (2 * j + 1))
    let steps := (List.iterate (spin 46 · z) (if 4 ^ 45 < z.1 ^ 2 + z.2 ^ 2 then 2 ^ 46 else 0, 0) 33).toArray; (steps.set! 1 z, (List.iterate (spin 46 · (steps.getD 32 0)) (loud.elim (2 ^ 40) (entry · j), 0) Depth.reach.spans).toArray)
  let both key (f : Array (ℤ × ℤ) × Array (ℤ × ℤ) → ℕ → ℤ × ℤ) : List (Nm × (List ℕ → ℤ)) := let x (l : List ℕ) := (made[l.getLastD 0]?).elim 0 (f ·.get (l.headD 0)); let name k : Nm := ⟨.weight, 0, "words/" ++ key ++ k⟩; [(name "cos", (x · |>.1)), (name "sin", (x · |>.2))]
  both "within_" (·.1.getD · 0) ++ both "step_" (fun m _ => m.1.getD 32 0) ++ both "span_" (·.2.getD · 0) ++ both "" fun m t => spin 77 (m.2.getD (t / 32) 0) (m.1.getD (t % 32) 0)
omit [Depth] in
/-- Untrusted: the table of temperatures. floorBits, below: the bits of pinned floors. -/
def warmed (W : World) : List (Nm × (List ℕ → ℤ)) := if W ⟨.weight, 0, "model/ints/heats"⟩ [0] = 1 then [(⟨.weight, 0, "words/warm"⟩, fun l => Reach.Int.warmth.getD (l.headD 0) 0)] else []
omit [Depth] in
def floorBits (lines : List Line) (W : World) : List (Nm × (List ℕ → ℤ)) := lines.filterMap fun
  | .lever _ ⟨i, "super/floor"⟩ .. => let f := W ⟨.weight, 256 + i, "floor"⟩; some (⟨.cell, 256 + i, "floor/limbs0"⟩, fun l => f l.tail / 2 ^ l.headD 0 % 2) | _ => none
def narrowing : Option (List Line) := if Depth.lines = "" then some [] else let fs := families D; readLines (Views.words fs) (Views.runs fs)
def more : More := let X := Narrow.more (levers D) ((narrowing D).getD []); let Y := budgeting Depth.budgets D
  let R := X.rules ++ Y.rules; let K := cutOf (fun _ => (body (families D)).once ++ R) fun _ => let M := laced D; let B := farthest; .all [M.rules B, (lineHonest D).promised B, { zero := (List.range M.probes).map (M.cappedEx B) }]
  { X with rules := { zero := K.zeros } ++ R, keys := X.keys ++ Y.keys, cut := K, sample W := X.sample W ++ angled ((narrowing D).getD []) W ++ warmed W, fill := floorBits ((narrowing D).getD []) }
omit [Depth] in
@[noinline, nospecialize] def allRead (M : Body) (H : Body.Honest) (B : Batch) : Rules := .all [M.rules B, H.promised B, { zero := (List.range M.probes).map (M.cappedEx B) }]
/-- The same, with the families made once. -/
def moreFast : More := let T := Task.spawn fun _ => levers D; let fs := families D; let l := (if Depth.lines = "" then some [] else readLines (Views.words fs) (Views.runs fs)).getD []
  let Y : More := { rules := budgetRules Depth.budgets fs, keys := if Depth.budgets = [] then [] else ["budget"] }; let X := Narrow.more T.get l
  let R := X.rules ++ Y.rules; let K := cutOf (fun _ => (body fs).once ++ R) fun _ => allRead (laced D) (lineHonest D) farthest
  { X with rules := { zero := K.zeros } ++ R, keys := X.keys ++ Y.keys, cut := K, sample W := X.sample W ++ angled l W ++ warmed W, fill := floorBits l }
omit [Depth] in
@[csimp] theorem more_eq : @more = @moreFast := rfl
def narrow : Body := (laced D).narrowed (more D)
/-- **The class's function**, on the weights that pass the further rules. -/
abbrev lined (B : Batch) : Model := (entire D B).narrowed (more D)
def linedFast (B : Batch) : Model := let X := Task.spawn fun _ => more D; (entire D B).narrowed X.get
omit [Depth] in
@[csimp] theorem lined_eq : @lined = @linedFast := rfl
/-- Untrusted. -/
def linedNaming (B : Batch) : Naming := let N := lineNaming D B; let l := (Narrow.more (levers D) ((narrowing D).getD [])).naming; ⟨fun n => (if n.key.startsWith "spec/" then l.findSome? (·.name n) else none) <|> N.name n, N.axes ++ (l.flatMap (·.axes)).eraseDups⟩
/-- Untrusted. -/
def linedHonest : Body.Honest := (lineHonest D).narrowed (more D)
def linedServed : Bool := fulfilled D ∧ (more D).apart (lineHonest D) ∧ True
/-- A frame with other lines has a sample in its place (KL/MenuSample): no weights lie so. -/
def linedBlank : Blank := if Depth.spec = "" ∧ plain (families D) .least (more D) then blank (families D) .least (more D) else [(⟨.weight, 0, ""⟩, [], 0), (⟨.weight, 0, ""⟩, [], 1)]
variable {D} {B : Batch}
omit B in
/-- Weights that pass the further rules pass those of the lines, and those of the budgets. -/
theorem more_passes {w l} (e : narrowing D = some l) (h : (more D).rules.Passes (more D).data w) : let X := Narrow.more (levers D) l; X.rules.Passes X.data w ∧ ∃ W : World, W.weights = w ∧ (budgeting Depth.budgets D).rules.Hold W := by
  obtain ⟨W, b, rfl, h⟩ := h; simp only [more, e, Option.getD_some] at b h; have := Rules.hold_append.1 (Rules.hold_append.1 h).2; exact ⟨⟨W, b, rfl, this.1⟩, W, rfl, this.2⟩
theorem lined_packs (h : B.broad) (c : checked D B) : (narrow D).Packs B := by rw [narrow, (laced_near (B := B) (checked.near c)).1]; exact (line_packs h c).narrowed
theorem lined_total (s : linedServed D) (h : B.broad) (c : checked D B) : (narrow D).PacksTotal (linedHonest D) B := by
  have s := of_decide_eq_true s; have n := checked.near c; have a := s.2.1
  rw [narrow, linedHonest, (laced_near (B := B) n).1]; rw [honest_near n] at a ⊢; exact (line_total (fulfilled.near s.1 n) h c).narrowed a
theorem lined_blank (s : linedServed D) {W} (h : Lies (linedBlank D) W) : (linedHonest D).Valid W.weights := by
  have s := of_decide_eq_true s; unfold linedBlank at h; split at h; · rename_i k; exact (whole_shape s.1 k.2 h).1.imp_left (congrFun valid_is _).mpr
  exact absurd ((h.at (.head _) (by simp) ok_zero).symm.trans (h.at (.tail _ (.head _)) (by simp) ok_zero)) (by simp)
theorem lined_reaches (s : fulfilled D) : (lined D ⟨8, 1, 32, false⟩).Reaches (linedHonest D) logit := (whole_reaches s).narrowed
end KL.Menu
