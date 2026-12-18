-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Lift
import Consts.Class.Quote
/- A class's tests of names, on lists. -/
open KL KL.Spec KL.Menu Lean Elab Meta
namespace Consts.Class
instance : Quote Char := ⟨fun c => ⟨Syntax.mkCharLit c⟩⟩
macro "chars% " s:str : term => pure (quote s.getString.toList)
def starts (p : List Char) (s : String) : Bool := p.isPrefixOf (toList s)
theorem starts_eq (s : String) (p) : starts p s = s.startsWith (String.ofList p) := by rw [Bool.eq_iff_iff, String.startsWith_string_iff, starts, List.isPrefixOf_iff_prefix, ← toList_eq, String.toList_ofList]
def named (p : List Char) (s : String) : Bool := p == toList s
theorem named_eq (s : String) (p) : named p s = decide (s = String.ofList p) := by rw [Bool.eq_iff_iff, named, ← toList_eq, beq_iff_eq, decide_eq_true_eq]; exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
def shared (k : String) : Bool := !starts ['w'] k && (named (chars% "stream") k || (named (chars% "stream/x") k || (named (chars% "stream/features") k || named (chars% "embedded") k)) || (starts (chars% "mask/") k || starts (chars% "model/") k))
@[swift] theorem shared_eq : @Parts.shared = @shared := funext fun k => by
  have : starts ['w'] k = decide (k.toList.head? = some 'w') := by rw [starts, ← toList_eq]; cases k.toList <;> simp [List.isPrefixOf, eq_comm, Bool.beq_eq_decide_eq]
  rw [shared, this]; simp only [starts_eq, named_eq, Parts.shared, List.mem_cons, List.not_mem_nil, or_false, Bool.decide_and, Bool.decide_or, Bool.decide_eq_true, ne_eq, decide_not]
def gate (n : Nm) : Bool := decide (n.kind = .weight) && (starts (chars% "mask/") n.key || starts (chars% "live/") n.key)
@[swift] theorem gate_eq : @Nm.gate = @gate := funext fun k => by simp only [Nm.gate, gate, starts_eq, Bool.decide_and, Bool.decide_or, Bool.decide_eq_true]
def hosted (k : String) : Bool := (!named (chars% "unused") k && !named (chars% "tidy") k) && !starts (chars% "model/spec") k
@[swift] theorem hosted_eq : @Spec.hosted = @hosted := funext fun k => by simp only [Spec.hosted, hosted, starts_eq, named_eq, Bool.decide_and, Bool.decide_eq_true, ne_eq, decide_not]
def wideKey (k : String) : Bool := starts (chars% "wide/") k || starts (chars% "mask/wide") k
@[swift] theorem wideKey_eq : @Menu.wideKey = @wideKey := funext fun k => by simp only [Menu.wideKey, wideKey, starts_eq, Bool.decide_or, Bool.decide_eq_true]
theorem as_as (f g) : ∀ a : Ex, (a.as f).as g = a.as (g ∘ f)
  | .num _ | .tie .. | .leaf .. => rfl
  | .add a b | .mul a b => by simp only [Ex.as, as_as f g a, as_as f g b]
  | .sum _ a => by simp only [Ex.as, as_as f g a]
/-- Sized.swap, on names of layer i. -/
def byKey (i : ℕ) (a b : String) (n : Nm) : Nm := if n.kind = .cell then if named (chars% "inner") n.key then ⟨.cell, i, a⟩ else if named (chars% "routed/inner") n.key then ⟨.cell, i, b⟩ else n else n
theorem swapped {t : Tab} {i} (h : t = t.as (byKey i "inner" "routed/inner")) : t.as (Sized.swap i) = t.as (byKey i "routed/inner" "inner") := by
  have e n : Sized.swap i (byKey i "inner" "routed/inner" n) = byKey i "routed/inner" "inner" n := by
    simp only [byKey, named_eq, decide_eq_true_eq, Sized.swap]; split_ifs with a b c
    exacts [Equiv.swap_apply_left .., Equiv.swap_apply_right .., Equiv.swap_apply_of_ne_of_ne (b <| congrArg Nm.key ·) (c <| congrArg Nm.key ·), Equiv.swap_apply_of_ne_of_ne (a <| congrArg Nm.kind ·) (a <| congrArg Nm.kind ·)]
  conv_lhs => rw [h]
  simp only [Tab.as, Rules.as, List.map_map, Function.comp_def, as_as, e]
def intsInner [Sized.Shape] (B : Batch) (i : ℕ) : Tab := (Sized.inner.inner B i (Llama.sigmoidAt.form (Llama.shares B i) Ints.share)).as (byKey i "routed/inner" "inner")
theorem intsInner_eq : @Sized.routedInner = @intsInner := funext₃ fun _ _ _ => swapped (by computes)
def wideInner [Broad.Shape] (B : Batch) (i : ℕ) : Tab := (Broad.inner.inner B i (Wide.sigmoidAt.form (Llama.shares B i) Ints.share)).as (byKey i "routed/inner" "inner")
theorem wideInner_eq : @Broad.routedInner = @wideInner := by funext Z B i; rcases Z with @⟨_, _, _, _, a⟩; exact swapped (by cases a <;> computes)
/-- The first entry of each key. -/
def firsts {β : Type} : List (String × β) → List (String × β) → List (String × β) | [], d => d.reverse | q :: l, d => firsts l (if (d.lookup q.1).isSome then d else q :: d)
theorem firsts_lookup {β : Type} (k) : ∀ l d : List (String × β), (firsts l d).lookup k = (d.reverse ++ l).lookup k
  | [], _ => by simp [firsts]
  | (a, b) :: l, d => by
    rw [firsts, firsts_lookup]; split; swap; · simp
    rename_i h; rw [List.lookup_append, List.lookup_append, List.lookup_cons]; split; swap; · rfl
    obtain rfl : k = a := by simpa using ‹(k == a) = true›
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (show (d.reverse.lookup k).isSome by simpa [List.lookup_isSome_iff] using h); simp [e]
theorem table {β : Type} {l t : List (String × β)} (h : firsts l.reverse [] = t) (k : String) : (Std.HashMap.ofList l)[k]? = t.lookup k := by rw [ofList_get, ← h, firsts_lookup]; rfl
theorem upTo {n} {p : ℕ → Prop} [DecidablePred p] (h : (List.range (n + 1)).all (p ·) = true) : ∀ i ≤ n, p i := fun i m => of_decide_eq_true (List.all_eq_true.1 h i (List.mem_range.2 (Nat.lt_succ_of_le m)))
theorem each {α} {l : List α} {p : α → Prop} [DecidablePred p] (h : l.all (p ·) = true) : ∀ i ∈ l, p i := fun i m => of_decide_eq_true (List.all_eq_true.1 h i m)
/-- The goal on the copies. -/
elab "lifted" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal; let t ← instantiateMVars (← g.getType)
  if let some (t', h) ← (quicker t).run' {} then Tactic.replaceMainGoal [← g.replaceTargetEq t' (mkApp4 (mkConst ``eq_of_heq [1]) (.sort 0) t t' h)]
theorem slice {α : Type} {l : List α} {p : α → Bool} (a k b : ℕ) (e : Nat.beq (a + k) b = true) (h : every ((l.drop a).take k) p = true) (t : every (l.drop b) p = true) : every (l.drop a) p = true := by
  rw [← every_eq] at *; exact piece a k b e h t
/-- pieces, after lifted. -/
elab "slices " n:num k:num : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal
  let_expr every α l p := (← instantiateMVars (← g.getType)).appFn!.appArg! | throwError "every"
  let (n, k) := (n.getNat, k.getNat); let drop a := mkApp3 (mkConst ``List.drop [0]) α (mkRawNatLit a) l; let all x := mkApp3 (mkConst ``every [0]) α x p
  let mut pf ← yes (all (drop (n * k)))
  for j in (List.range n).reverse do
    pf := mkAppN (mkConst ``slice) #[α, l, p, mkRawNatLit (j * k), mkRawNatLit k, mkRawNatLit (j * k + k), reflBoolTrue,
      ← yes (all (mkApp3 (mkConst ``List.take [0]) α (mkRawNatLit k) (drop (j * k)))), pf]
  g.assign (← mkExpectedTypeHint pf (← g.getType))
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Rec in
#refold free_eq names_eq as_eq sums_eq fine_eq nil_eq fit_eq layer_eq ex_eq reads_eq leaves_eq covers_eq sameEx_eq pruned_eq intsInner_eq wideInner_eq
#raise firsts served reached bridged aloof Narrow.More.apart Shape.differ Shape.usual budgeting Narrow.more levers Views.words Views.runs Bridge.absorbers laws Cards.gated shapes Axes.inside
end Consts.Class
