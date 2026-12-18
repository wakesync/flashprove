-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the rules of long requests don't read. -/
import Chain.HeldRules
import Dyadic.Unread
import KL.FarFill
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Far Readable.Chain
open Bf16 (Site streamEx normRules secondRules exactly)
/-- Not the word sources, and but for all neither stored cells nor what no table holds. -/
def solid (all : Bool) : Spec.Kind → String → Bool
  | .cell, key => all ∨ plain .cell key ∧ ¬["pairs/", "q_codes/", "k_codes/"].any (·.toList <+: key.toList)
  | .long, key => key ≠ "sources" ∧ (all ∨ key ≠ "pairs/seen") | _, _ => true
def tabular (k : Spec.Kind) (key : String) : Bool := k ≠ .long ∧ (solid false k key ∨ ¬plain k key)
variable {t : Bool} {n : Nm}
theorem solid_slash {a b} (h : ¬b.toList <:+ "pairs/seen".toList ∨ ¬a.toList <+: "pairs/seen".toList) :
    solid t .long (a ++ "/" ++ b) := by
  have : '/' ∈ (a ++ "/" ++ b).toList := by simp
  refine decide_eq_true ⟨fun e => absurd (e ▸ this) (by decide), .inr fun e => ?_⟩
  rw [← e, String.toList_append] at h; exact h.elim (· (List.suffix_append ..)) (by simp)
theorem solid_kept (h : solid false n.kind n.key) : (¬Unkept n ∧ (n.kind = .cell → plain .cell n.key)) ∧
    solid true n.kind n.key := by
  obtain ⟨k, _, _⟩ := n; cases k <;> simp only [solid, Unkept, reduceCtorEq, if_true, if_false, decide_eq_true_eq] at * <;> tauto
theorem tabular_kept (h : tabular n.kind n.key) : ¬Unkept n ∧ n.kind ≠ .long := by
  obtain ⟨a, h | h⟩ := of_decide_eq_true h; · exact ⟨(solid_kept h).1.1, a⟩
  refine ⟨?_, a⟩; unfold Unkept; split; swap; · exact fun u => a (of_decide_eq_true u).1
  rename_i e; rw [e] at h; replace h := not_not.1 (mt decide_eq_true h); generalize n.key = k at h ⊢; revert k; decide +kernel
macro "solidly" more:ident* : tactic => `(tactic| (lets $more*; all_goals first
  | (refine ⟨solid_slash (.inl ?_)⟩; decide) | exact ⟨solid_slash (.inr ‹_›)⟩ | decide +kernel
  | exact ⟨solid_slash (.inr (by
      dsimp only [Bf16.routeWords, Bf16.Whole.logitWords, Bf16.Whole.sums, Whole.ceiling]; decide +kernel))⟩))
namespace Far
section
variable {s : Site} (h : Let (solid t) s.table.table) {S : Dy}
include h
theorem lets_form {f} : Lets (solid t) (s.form f) := by lets
theorem lets_parts : All (Long (solid t)) s.parts.1 ∧ Long (solid t) s.parts.2 := by
  unfold Site.parts; dsimp only; split <;> constructor <;> solidly lets_form
theorem lets_laid : Plainly (solid t) s.laid := by lets
theorem lets_rules (g : Long (solid t) S) : Longly (solid t) (s.rules S) := by
  have ⟨_, _⟩ := lets_parts h; solidly lets_form lets_laid
theorem lets_strict {f w} (g : Let (solid t) (s.second f w).table.table) : Longly (solid t) (s.strict f w) := by
  solidly lets_form lets_rules
theorem lets_hashed (g : Let (solid t) { s.table.table with key := s.table.table.key ++ "/codes" }) :
    Longly (solid t) s.hashed := by
  solidly lets_form lets_laid
end
theorem lets_tights {s : Site} : Longly (solid t) s.tights := by solidly
variable {P : Far.Setting} {Z : Bf16.Frame} {B : Seats} {C : Spec.Batch} {i : ℕ} {x : Dy} {X : Far.Whole}
theorem lets_streamEx : Long (solid t) (streamEx Z C i) := by cases t <;> cases i <;> lets
theorem lets_more : Longly (solid true) X.more := by lets lets_strict lets_tights lets_streamEx lets_hashed lets_rules
theorem lets_lift : Lets (solid t) (lift Z B i) := by cases t <;> lets
theorem lets_neg {p a} (h : Lets p a) : Lets p (-a) := Lets.num.mul h
local notation "p" => solid false
theorem lets_normRules {a b} (h : Long p x) (u : p .cell a) (v : p .long b) (w : ¬a.toList <+: "pairs/seen".toList) :
    Longly p (normRules Z C i a b x) := by solidly
theorem lets_secondRules : All (Longly p) (secondRules Z C i) := by solidly lets_rules lets_normRules lets_form
theorem lets_atRow : Long p (X.atRow i) := by lets lets_streamEx
theorem lets_levels : Long p (X.near.levels i) := by cases i <;> lets
theorem lets_heldRules : Plainly p (heldRules P Z B i) := by
  cases e : P.total <;> simp only [heldRules, limits, bounding, e, List.extract, List.take, List.drop, List.cons_append] <;> lets
theorem lets_tieRules : Plainly p (tieRules P Z B i) := by lets lets_lift lets_neg
theorem tabular_rules : Plainly tabular X.rules := by lets
theorem pairRules_alike {V W : Spec.World} (same : ∀ n : Nm, solid true n.kind n.key → V n = W n) :
    ∀ R ∈ pairRules P Z B i, R.Hold W → R.Hold V := by
  have plain {R : Rules} (h : Plainly (solid true) { R with within := [] }) (w : ∀ q ∈ R.within, q.1.kind = .cell) (k :
      R.Hold W) :
      R.Hold V := fun e o => have u := Rules.Hold.alike same h.only (fun e o => ⟨(k e o).1, (k e o).2, nofun⟩) e o
    ⟨u.1, u.2, fun q m => same _ (by rw [w q m]; rfl) ▸ (k e o).3 q m⟩
  simp only [pairRules, earlyRules, List.drop, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨fun h e o => ⟨Rules.Hold.all (fun R m => ?_) e o, nofun, nofun, nofun⟩, ?_, ?_, ?_, ?_, ?_, nofun⟩; rotate_left
  iterate 5 exact (·.alike same (Longly.reads (by lets lets_lift lets_neg)))
  replace h := Rules.Hold.of_all (fun e o => (h e o).1) m; revert R; simp only [List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, fun h => .all fun R m => ?_, nofun⟩
  iterate 3 exact (·.alike same (Plainly.only (by lets)))
  replace h := h.of_all m; revert R; simp only [List.forall_mem_cons, List.forall_mem_map]
  exact ⟨plain (by lets) nofun, fun j _ => plain (by lets) (by simp)⟩
end Far
end Readable.Roll
