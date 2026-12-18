-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalResolve.lean: resolved specs, and that the reader computes them if all rotations are found. -/
import KL.EvalBf16Blocks
import KL.DslAngles
import KL.DslDigest

namespace KL.Eval
open Dsl (Value Decimal Spec)

/-! **The rotation of a base.** Read the fields `theta` and `scaling` of a value (`Dsl.Value.field`) as a `RoPE` with frequencies $f_i$ (`Bf16.RoPE.frequency`). A base or factor that is no decimal number counts as $1$, the original context is read as a natural number, and a scaling other than `llama3` counts as none. The _rotation_ is the list of the pairs
$$\big(\lfloor 2^{46} \cos f_i + \tfrac12 \rfloor,\; \lfloor 2^{46} \sin f_i + \tfrac12 \rfloor\big), \qquad i < 64.$$ -/
noncomputable def rotationOf (rope : Value) : Value :=
  let decimal (x : Value) (key : String) : Decimal :=
    match x.field key with
    | .atom (.real d) => d
    | _ => { mantissa := 1 }
  let s := rope.field "scaling"
  let scaling : Bf16.Llama3 := ⟨decimal s "factor", decimal s "low_freq_factor",
    decimal s "high_freq_factor", (s.field "original_context").number⟩
  let f := Bf16.RoPE.frequency ⟨decimal rope "theta",
    if s.isNode "llama3" then some scaling else none, none⟩
  .list ((List.range 64).map fun i => .list
    [.int ⌊2 ^ 46 * Real.cos (f i) + 1 / 2⌋,
     .int ⌊2 ^ 46 * Real.sin (f i) + 1 / 2⌋])

/-! **The normal form of RoPE.** The _normal form_ of a constructor `RoPE` changes its fields as follows, and other values stay.

- If `table` is `recurrence` and `theta` isn't `none`, then `rotation` becomes the rotation (`rotationOf`), and `theta` and `scaling` become `none`.
- If `amplitude` is a list of $64$ integers equal to $2^{31} a$ for an integer $a$, it becomes $a$. Any other list $x$ in this field becomes the list of the word `by_pair` and $x$. -/
noncomputable def normalRoPE : Value → Value
  | rope@(.node "RoPE" fields) =>
    let byTheta := (rope.field "table").isWord "recurrence" ∧
      ¬(rope.field "theta").isWord "none"
    .node "RoPE" <| fields.map fun (key, x) =>
      let a := (x.entry [0]).integer / 2 ^ 31
      if byTheta ∧ key = "rotation" then (key, rotationOf rope)
      else if byTheta ∧ key ∈ ["theta", "scaling"] then (key, .word "none")
      else if key = "amplitude" ∧ x = .list (.replicate 64 (.int (2 ^ 31 * a)))
        then (key, .int a)
      else if key = "amplitude" ∧ x matches .list _ then
        (key, .list [.word "by_pair", x])
      else (key, x)
  | other => other

/-! **Resolved specs.** Take a spec and a list of names of files, each with a value. The _resolved_ spec has its variant and files substituted (`Dsl.Spec.filled`), and each `RoPE` in the fields of its model blocks in normal form (`normalRoPE`, `Dsl.Value.rewrite`). -/
noncomputable def resolve (spec : Spec) (files : List (String × Value)) :
    Spec :=
  let own := spec.filled files
  { own with families := own.families.map fun model => { model with
      fields := model.fields.map fun (key, x) => (key, x.rewrite normalRoPE) } }

/-! **The program computes it.** -/
open Dsl.Value
section
variable {f g : Value → Value}
def Flat (f g : Value → Value) (l : List Value) : Prop := ∀ x ∈ l, x.isNode "RoPE" → (∀ y ∈ x.parts.tail, ¬y.isNode "RoPE") ∧ f x = g x
mutual
theorem rewrite_free (o : ∀ x : Value, ¬x.isNode "RoPE" → f x = x) : (v : Value) → (∀ y ∈ v.parts, ¬y.isNode "RoPE") → v.rewrite f = v
  | .node _ l, h => by rw [rewrite, fields_free o l fun a m => h a (.tail _ m)]; exact o _ (h _ (.head _))
  | .list l, h => by rw [rewrite, items_free o l fun a m => h a (.tail _ m)]; exact o _ nofun
  | .choice x y, h => by rw [rewrite, rewrite_free o x fun a m => h a (.tail _ (List.mem_append_left _ m)), rewrite_free o y fun a m => h a (.tail _ (List.mem_append_right _ m))]; exact o _ nofun
  | .times _ _ _ _ x, h | .byLayer x, h | .once _ x, h => by rw [rewrite, rewrite_free o x fun a m => h a (.tail _ m)]; exact o _ nofun
  | .atom _, _ | .size .., _ | .upTo .., _ | .secret, _ | .automaton .., _ => o _ nofun
theorem items_free (o : ∀ x : Value, ¬x.isNode "RoPE" → f x = x) : (l : List Value) → (∀ y ∈ partsOfItems l, ¬y.isNode "RoPE") → rewriteItems f l = l
  | [], _ => rfl
  | x :: l, h => by rw [rewriteItems, rewrite_free o x fun a m => h a (List.mem_append_left _ m), items_free o l fun a m => h a (List.mem_append_right _ m)]
theorem fields_free (o : ∀ x : Value, ¬x.isNode "RoPE" → f x = x) : (l : List (String × Value)) → (∀ y ∈ partsOfFields l, ¬y.isNode "RoPE") → rewriteFields f l = l
  | [], _ => rfl
  | (_, x) :: l, h => by rw [rewriteFields, rewrite_free o x fun a m => h a (List.mem_append_left _ m), fields_free o l fun a m => h a (List.mem_append_right _ m)]
end
variable (o : ∀ x : Value, ¬x.isNode "RoPE" → f x = x) (p : ∀ x : Value, ¬x.isNode "RoPE" → g x = x)
include o p
theorem off {x : Value} (h : ¬x.isNode "RoPE") : f x = g x := (o x h).trans (p x h).symm
mutual
theorem rewrite_flat : (v : Value) → Flat f g v.parts → v.rewrite f = v.rewrite g
  | .node n l, h => by
    by_cases r : (Value.node n l).isNode "RoPE"
    · have := h _ (.head _) r; rw [rewrite, rewrite, fields_free o l this.1, fields_free p l this.1]; exact this.2
    · rw [rewrite, rewrite, fields_flat l fun a m => h a (.tail _ m)]; exact off o p r
  | .list l, h => by rw [rewrite, rewrite, items_flat l fun a m => h a (.tail _ m)]; exact off o p nofun
  | .choice x y, h => by rw [rewrite, rewrite, rewrite_flat x fun a m => h a (.tail _ (List.mem_append_left _ m)), rewrite_flat y fun a m => h a (.tail _ (List.mem_append_right _ m))]; exact off o p nofun
  | .times _ _ _ _ x, h | .byLayer x, h | .once _ x, h => by rw [rewrite, rewrite, rewrite_flat x fun a m => h a (.tail _ m)]; exact off o p nofun
  | .atom _, _ | .size .., _ | .upTo .., _ | .secret, _ | .automaton .., _ => off o p nofun
theorem items_flat : (l : List Value) → Flat f g (partsOfItems l) → rewriteItems f l = rewriteItems g l
  | [], _ => rfl
  | x :: l, h => by rw [rewriteItems, rewriteItems, rewrite_flat x fun a m => h a (List.mem_append_left _ m), items_flat l fun a m => h a (List.mem_append_right _ m)]
theorem fields_flat : (l : List (String × Value)) → Flat f g (partsOfFields l) → rewriteFields f l = rewriteFields g l
  | [], _ => rfl
  | (_, x) :: l, h => by rw [rewriteFields, rewriteFields, rewrite_flat x fun a m => h a (List.mem_append_left _ m), fields_flat l fun a m => h a (List.mem_append_right _ m)]
end
end
mutual
theorem rewrite_id : (v : Value) → v.rewrite id = v
  | .node _ l => by rw [rewrite, fields_id l]; rfl
  | .list l => by rw [rewrite, items_id l]; rfl
  | .choice x y => by rw [rewrite, rewrite_id x, rewrite_id y]; rfl
  | .times _ _ _ _ x | .byLayer x | .once _ x => by rw [rewrite, rewrite_id x]; rfl
  | .atom _ | .size .. | .upTo .. | .secret | .automaton .. => rfl
theorem items_id : (l : List Value) → rewriteItems id l = l
  | [] => rfl | x :: l => by rw [rewriteItems, rewrite_id x, items_id l]
theorem fields_id : (l : List (String × Value)) → rewriteFields id l = l
  | [] => rfl | (_, x) :: l => by rw [rewriteFields, rewrite_id x, fields_id l]
end
theorem normal_off (x : Value) (h : ¬x.isNode "RoPE") : normalRoPE x = x := by unfold normalRoPE; split; exacts [(h (by simp [isNode])).elim, rfl]
theorem mapM_eq {α β} {f : α → Option β} {g : α → β} : ∀ {l : List α} {r}, l.mapM f = some r → (∀ x ∈ l, ∀ y, f x = some y → y = g x) → r = l.map g
  | [], r, e, _ => by simpa using e.symm
  | x :: l, r, e, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, a, s, b, rfl⟩ := e; rw [List.map_cons, h x (.head _) y a, mapM_eq b fun z m => h z (.tail _ m)]
theorem turn_eq {rope : Value} {turn} (h : (List.range 64).mapM rope.turnAt = some turn) : .list turn = rotationOf rope := by
  have d (x : Value) : ((Says.Fix.exactly x.decimal : ℚ) : ℝ) = Bf16.decimalValue (match x with | .atom (.real d) => d | _ => { mantissa := 1 }) := by unfold Value.decimal; split <;> simp_all [Says.Fix.exactly, Bf16.decimalValue]
  refine congrArg _ (mapM_eq h fun i m y e => ?_); have lt : ¬128 ≤ 2 * i := by have := List.mem_range.1 m; omega
  rw [turnAt_ok e]; unfold Value.rotation; dsimp only; split <;> simp only [Says.Fix.angle, Bf16.RoPE.frequency, lt, if_false, d]
theorem normal_eq {x : Value} (r : x.isNode "RoPE") (h : x.byTheta → x.byTurn.isSome) : ((if x.byTheta then x.byTurn else none).getD x).leveled = normalRoPE x := by
  obtain ⟨l, rfl⟩ : ∃ l, x = .node "RoPE" l := by cases x <;> simp_all [isNode]
  have b : (Value.node "RoPE" l).byTheta ↔ ((Value.node "RoPE" l).field "table").isWord "recurrence" ∧ ¬((Value.node "RoPE" l).field "theta").isWord "none" := by simp [byTheta, isNode]
  simp only [normalRoPE, ← b]; split <;> rename_i t
  · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h t); rw [e]; obtain ⟨turn, k, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Option.getD_some, leveled, List.map_map, t, true_and, ← turn_eq k]; refine congrArg _ (List.map_congr_left fun (key, x) _ => ?_)
    by_cases a : key = "rotation"; · simp [a]
    by_cases c : key ∈ ["theta", "scaling"]; · have : key ≠ "amplitude" := by rintro rfl; simp at c
                                               simp only [Function.comp, a, c, if_true, if_false, Prod.mk.injEq, this, false_and]; exact if_neg nofun
    simp only [Function.comp, a, c, if_false, Prod.mk.injEq]; refine if_congr Iff.rfl rfl (if_congr ⟨fun h => ?_, fun ⟨a, b⟩ => ?_⟩ rfl rfl) <;> first | (split at h <;> simp_all; done) | (subst a; split at b <;> simp_all)
  · simp only [Option.getD_none, leveled, t, Bool.false_eq_true, false_and, if_false]; exact congrArg _ (List.map_congr_left fun (key, x) _ => by simp only [Prod.mk.injEq]; refine if_congr Iff.rfl rfl (if_congr ⟨fun h => ?_, fun ⟨a, b⟩ => ?_⟩ rfl rfl) <;> first | (split at h <;> simp_all; done) | (subst a; split at b <;> simp_all))
theorem lookup_paired {f : Value → Value} {x} : ∀ {l : List Value}, x ∈ l → (l.map fun x => (x, f x)).lookup x = some (f x)
  | y :: l, m => by
    by_cases e : x = y; · simp [e]
    rw [List.map_cons, List.lookup_cons, beq_false_of_ne e]; exact lookup_paired ((List.mem_cons.1 m).resolve_left e)
/-- **The reader's resolved spec is resolve's**, if all rotations are found (turnsFound). -/
theorem resolved_eq {spec : Spec} {files} (h : (spec.filled files).turnsFound) : spec.resolved files = resolve spec files := by
  unfold Spec.resolved resolve; dsimp only; congr 1; refine List.map_congr_left fun model m => ?_
  have h := List.all_eq_true.1 h model m; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true] at h
  have flat {f : Value → Value} (o : ∀ x : Value, ¬x.isNode "RoPE" → f x = x) (e : ∀ x ∈ (model.layers.parts.filter (·.isNode "RoPE")).eraseDups, x.isNode "RoPE" → f x = ((if x.byTheta then x.byTurn else none).getD x).leveled) :
      ∀ y ∈ model.fields, y.2.rewrite f = y.2.rewrite normalRoPE := fun y k => rewrite_flat o normal_off _ fun x n r =>
    have i := h.1 x (.tail _ (parts_field k n)) r; ⟨(h.2 x i).1, (e x i r).trans (normal_eq r (h.2 x i).2)⟩
  unfold Dsl.Model.turned; dsimp only; split <;> rename_i t
  · have := flat (f := id) (fun _ _ => rfl) fun x i _ => of_decide_eq_true (List.all_eq_true.1 t _ (List.mem_map_of_mem i))
    rw [List.map_congr_left (g := id) fun y k => by rw [← this y k, rewrite_id]; rfl, List.map_id]
  · congr 1; exact List.map_congr_left fun y k => congrArg _ (flat (fun x n => if_neg n) (fun x i r => by rw [if_pos r, lookup_paired i]; rfl) y k)

end KL.Eval
