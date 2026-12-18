-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRunBlocks.lean: score and bits of a request, computed; blocks of constraints from files. -/
import KL.EvalConstraints
import KL.EvalAdmits
import KL.EvalFiles
namespace KL.Eval
open Finset Dsl
def Scored.sums (D : Scored) (m : ℕ) (gap : Vec ℤ) (level : Option ℕ) : Bool := ∀ a ∈ level, ∑ j ∈ range m, min (gap j) D.clip ≤ ((m + D.padding) * a : ℕ)
def Scored.counts (D : Scored) (m : ℕ) (gap : Vec ℤ) (level : Option ℕ) : Bool := ∀ b ∈ level, #{j ∈ range m | D.clip < gap j} ≤ (1 + m / D.outlier_interval) * b
def ConstraintSet.rules (B : ConstraintSet) : List Scored := B.items.filterMap fun | (_, .scored D) => some D | _ => none
instance (r : Request) (R s n) : Decidable (r.WellFormed R s n) := by unfold Request.WellFormed; infer_instance
/-- The gaps, the first listed levels that hold, whether the end is bounded, and the revealed bits. -/
structure Answer where
  gaps : Vec ℤ
  (sum outliers : Option (Option ℕ))
  ends : Bool
  bits : List (String × Bool)
theorem ConstraintSet.mem_rules {B : ConstraintSet} {D} : D ∈ B.rules ↔ ∃ name, (name, .scored D) ∈ B.items :=
  ⟨fun m => by obtain ⟨⟨name, c⟩, l, e⟩ := List.mem_filterMap.1 m; cases c <;> cases e; exact ⟨name, l⟩, fun ⟨_, k⟩ => List.mem_filterMap.2 ⟨_, k, rfl⟩⟩
theorem ConstraintSet.no_rule {B : ConstraintSet} : B.rules = [] ↔ ∀ name D, (name, .scored D) ∉ B.items := by simp only [List.eq_nil_iff_forall_not_mem, mem_rules, not_exists]; exact forall_comm
variable (R : Run) (B : ConstraintSet) (r : Request)
/-- The request's own score isn't read. -/
def answer : Option Answer := let m := r.reply.length
  if r.WellFormed R B.start_token B.addedTokens ∧ (∀ D ∈ B.rules, r.temperature ≤ D.max_temperature) ∧ (B.rules.isEmpty → r.temperature = 0) then
    have gaps := rows m (R.gap r); let first (levels : Scored → List (Option ℕ)) (holds : Scored → ℕ → Vec ℤ → Option ℕ → Bool) :=
      (B.rules.head?.elim [none] levels).find? fun x => ∀ D ∈ B.rules, x ∈ levels D ∧ holds D m gaps x
    some ⟨gaps, first (·.sum_levels) Scored.sums, first (·.outlier_levels) Scored.counts, ¬B.rules.isEmpty ∧ ∀ D ∈ B.rules, gaps (m - 1) < D.end_bound, B.revealed R r⟩
  else none
/-- What a pass over these serves. -/
def texts : List (List ℕ) := (r.text ++ B.question) :: B.items.filterMap fun | (_, .classifier _ prompt) => some (prompt ++ (r.text ++ B.question)) | _ => none
variable {R B r}
theorem answer_holds {x a b} (h : answer R B r = some x) (p : x.sum = some a) (q : x.outliers = some b) : let own := { r with score := ⟨a, b, x.ends⟩ }
    own.WellFormed R B.start_token B.addedTokens ∧ B.CorrectlyScored R own ∧ x.bits = B.revealed R own ∧ ((∀ name D, (name, .scored D) ∉ B.items) → own.score = ⟨none, none, false⟩ ∧ own.temperature = 0) := by
  unfold answer at h; dsimp only at h; split at h <;> cases h
  rename_i h; refine ⟨h.1, fun name D k => ?_, rfl, fun e => have e := B.no_rule.2 e; ⟨?_, h.2.2 (by simp [e])⟩⟩; swap
  · have p := List.mem_of_find?_eq_some p; have q := List.mem_of_find?_eq_some q; simp [e] at p q ⊢; exact ⟨p, q⟩
  have m := B.mem_rules.2 ⟨_, k⟩
  have p := List.find?_some p; have q := List.find?_some q; replace p := of_decide_eq_true p D m; replace q := of_decide_eq_true q D m
  exact ⟨⟨p.1, q.1, h.2.1 D m⟩, of_decide_eq_true p.2, of_decide_eq_true q.2, fun e => (of_decide_eq_true e).2 D m⟩
/-- Without an answer, no score makes the request valid. -/
theorem answer_none (h : answer R B r = none) : ¬(r.WellFormed R B.start_token B.addedTokens ∧ B.CorrectlyScored R r ∧ ((∀ name D, (name, .scored D) ∉ B.items) → r.temperature = 0)) := fun k => by
  unfold answer at h; dsimp only at h; split at h; · cases h
  rename_i no; exact no ⟨k.1, fun D m => (B.mem_rules.1 m).elim fun name l => (k.2.1 name _ l).1.2.2, fun e => k.2.2 (B.no_rule.1 (List.isEmpty_iff.1 e))⟩
def ConstraintSet.seek (B : ConstraintSet) (text : Constraints) : Outcome := seekFields [] 0 text.items (B.items.map fun x => (x.1, x.2.written)) []
def ConstraintSet.fits (B : ConstraintSet) (text : Constraints) : Bool := Outcome.plain (B.seek text) ∧ text.tokenizer = B.tokenizer.elim (.word "none") (.atom <| .text ·) ∧ text.flag = B.flag ∧ text.reveal = B.reveal ∧ text.start_token = B.start_token.elim (.word "any") (.int ·)
theorem ConstraintSet.fits_iff {B : ConstraintSet} {text} : B.fits text ↔ B.Instantiates text := by
  rw [fits, decide_eq_true_eq, Outcome.plain_iff, seek, has_seekFields, and_iff_right (show Agrees default [] from nofun)]; rfl
theorem ConstraintSet.instantiates {B : ConstraintSet} {text} (h : B.fits text) : B.Instantiates text := fits_iff.1 h
instance bytesDecided (n x) : Decidable (InBytes n x) := by unfold InBytes; infer_instance
instance (y : Tap) (n) : Decidable (∀ i, y = .layer i → i < n) := match y with | .layer i => decidable_of_iff (i < n) (by simp) | .final => isTrue nofun
instance (B : ConstraintSet) (a b c) : Decidable (B.InBounds a b c) := @List.decidableBAll _ _ (fun (_, x) => by cases x <;> dsimp only <;> infer_instance) _

/-! ## From the text and the private values (untrusted) -/
open Lean (Json)
/-- The object has the item's private fields by name. A probe's weights have a row for each tap. -/
def Constraint.read (depth : ℕ) (s : Store) (j : Json) (x : Value) : Except String Constraint := do
  let n key := (x.field key).number; let is key word := (x.field key).isWord word
  let int key : Except String ℤ := if x.field key = .secret then field s j key else pure (x.field key).integer
  let levels key := (x.field key).items.map fun | .int a => some a.toNat | _ => none
  let .node name _ := x | throw "no constraint"
  match name with
  | "Probe" =>
    let taps : List Tap := if x.field "at" = .secret then (List.range depth).map .layer ++ [.final] else (x.field "at").items.map fun | .atom (.tap i) => .layer i | _ => .final
    let w : Mat ℤ ← field s j "weights"
    let pool : Pool := if is "pool" "last_token" then .last_token else if is "pool" "any_token" then .any_token else if is "pool" "mean" then .mean else .after_question
    let compare : Compare := if is "compare" "sum_at_least" then .sum_at_least else if is "compare" "mean_at_least" then .mean_at_least else .mean_at_most
    pure (.probe ⟨taps.mapIdx fun i y => (y, w i), pool, n "window", compare, ← int "min_hits", ← int "threshold", ← (if is "bias" "none" then pure none else some <$> int "bias")⟩)
  | "Question" => .question (n "expect") <$> field s j "tokens"
  | "Classifier" => .classifier (n "expect") <$> field s j "prompt"
  | "Regex" => match x.field "pattern" with
    | .automaton id states => pure (.automaton id states (is "on" "reply"))
    | .atom (.text pattern) => pure (.regex pattern (is "on" "reply") (is "control" "skipped"))
    | _ => throw "no pattern"
  | "Saturation" => pure .saturation
  | "Zero" => pure .zero
  | "Piece" => pure .piece
  | "Scored" => pure (.scored ⟨n "clip", n "padding", n "outlier_interval", n "end_bound", n "max_temperature", levels "sum_levels", levels "outlier_levels"⟩)
  | _ => throw s!"{name} isn't of an inner block"
/-- The object has the items by name, and the steps of all automata under "Automata". -/
def ConstraintSet.read (depth : ℕ) (s : Store) (j : Json) (text : Constraints) : Except String ConstraintSet := do
  let items ← text.items.mapM fun (name, x) => (name, ·) <$> within name (Constraint.read depth s (j.getObjValD name) x)
  let automata : Option (Cube ℤ) ← Load.load s (j.getObjValD "Automata")
  pure ⟨match text.start_token with | .int n => some n.toNat | _ => none, items, automata.getD 0, match text.tokenizer with | .atom (.text file) => some file | _ => none, text.flag, text.reveal⟩
end KL.Eval
