-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslRequire.lean: the require lines, on a model without open sizes. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslValue
import KL.DslParts
import KL.BudgetCosts

namespace KL.Dsl

/-! **The form that programs run; KL/EvalRequire has the plain form.** -/
namespace Cost
/-- A size, which may be a variable's value. -/
def size (block : Value) (key : String) : Nat := (block.field key).most
def plain (block : Value) (key : String) : Value := match block.field key with | .once _ x => x | x => x
def hidden (block : Value) (role : String) : Nat := size (block.field role) "hidden"
variable (scheme : Scheme) (step : Nat) (blocks : List Value)
/-- The layer's block of this name, or the word none. -/
def block (name : String) : Value := (blocks.find? (·.isNode name)).getD (.word "none")
def causal : Bool := (plain (block blocks "Attention") "mask").isWord "causal"
/-- The groups of 128 neurons that all tokens pass, outside int_hybrid. -/
def dense : Nat := size (block blocks "MLP") "hidden" / 128 + hidden (block blocks "MoE") "shared" / 128 + size (block blocks "TiledMLP") "dense_tiles"
/-- What a layer has. -/
def has (kind : Budget.Kind) : Bool := let some' name := blocks.any (·.isNode name); let normed name key norm := scheme = .general ∧ (plain (block blocks name) key).isNode norm; let precision := plain (block blocks "Mamba2") "precision"
  match kind with
  | .stream => true
  | .layer => scheme = .transformer ∧ some' "Attention" | .routed => scheme = .transformer ∧ some' "MoE" | .causal => scheme = .transformer ∧ causal blocks
  | .tiled => scheme = .general ∧ some' "Attention" | .ranked => scheme = .general ∧ size (block blocks "TiledMLP") "top_k" ≠ 0
  | .queryNorm => normed "Attention" "q_norm" "HeadNorm" | .keyNorm => normed "Attention" "k_norm" "HeadNorm" | .outNorm => normed "Attention" "out_norm" "OutNorm" | .downNorm => normed "TiledMLP" "out_norm" "OutNorm"
  | .mamba => scheme = .hybrid ∧ some' "Mamba2" | .narrow => scheme = .hybrid ∧ precision.isWord "low" | .wide => scheme = .hybrid ∧ precision.isWord "high"
  | .attention => scheme = .hybrid ∧ some' "Attention" | .latent => scheme = .hybrid ∧ some' "MoE"
  | .fine => scheme = .hybrid ∧ some' "MoE" ∧ step = 256 | .coarse => scheme = .hybrid ∧ some' "MoE" ∧ step ≠ 256
/-- Its sizes in steps, if the dense neurons lie in so many parts. -/
def steps (width parts : Nat) (s : Budget.Size) : Nat := let a := size (block blocks "Attention"); let m := size (block blocks "Mamba2"); let e := block blocks (if scheme = .general then "TiledMLP" else "MoE"); let n := hidden e "expert"
  match s with
  | .width => width / 512 | .keys => if scheme = .hybrid then a "kv_heads" else a "kv_heads" / 4 | .queries => if scheme = .hybrid then a "heads" / a "kv_heads" / 4 else a "heads" / a "kv_heads"
  | .parts => parts | .groups => dense blocks / parts
  | .neurons => if scheme = .general then size e "expert_tiles" else n / (if scheme = .transformer then 128 else step)
  | .experts => size e "experts" / (if scheme = .transformer then 32 else 8) | .chosen => size e "top_k" | .scans => m "groups" | .pairs => m "heads" / m "groups" / 2
  | .shared => hidden e "shared" / 256 | .bytes => size (plain (e.field "expert") "up") "bytes"
/-- Up to four parts of up to 64 groups. -/
def partings : List Nat := if scheme = .hybrid then [1] else [1, 2, 3, 4].filter fun p => dense blocks % p = 0 ∧ dense blocks / p ≤ 64
/-- The numbers of a line that bounds costs (KL/BudgetCosts). -/
def numbers (line : Value) : List Nat := let n (key : String) := (line.field key).number; let l (key : String) := (line.field key).items.map (·.number)
  if line.isNode "activations" then [0, n "head_weight", n "causal_weight", n "max"] ++ l "tail" ++ [n "checkpoints", n "row_scalars", n "merge"] else if line.isNode "weights" then 1 :: l "pair" ++ l "last"
  else if line.isNode "causal_heads" ∧ n "group" = 4 then [2, n "max"] else []
def bounds (lines : List Value) : List (List Nat) := (lines.filter (!·.isNode "causal_layer")).map numbers
def counts (width : Nat) (rows : Nat → List Value) (parts : Nat → Nat) : Budget.Counts := ⟨fun i => has scheme step (rows i), fun i _ => steps scheme step (rows i) width (parts i)⟩
end Cost

namespace Model
open Cost
variable (model : Model)
def counts (step : Nat) : (Nat → Nat) → Budget.Counts := Cost.counts model.scheme step model.width.most model.blocks
/-- **Require lines hold** of the model, in a class of this greatest depth and step of latent experts' neurons: with the dense neurons of each layer in some number of parts the costs keep their bounds, and whole groups have a causal layer where that is asked. -/
def KeepsAll (most step : Nat) (lines : List Value) : Prop :=
  (bounds lines ≠ [] → ∃ parts : Nat → Nat, (∀ i < most, parts i ∈ partings model.scheme (model.blocks i)) ∧ Budget.Keeps most (bounds lines) (model.counts step parts)) ∧
  ∀ line ∈ lines, line.isNode "causal_layer" → let n := (line.field "group").number; ∀ g < model.depth / n, ∃ j < n, causal (model.blocks (n * g + j))
/-- The values of a field, in all blocks of a kind. -/
def valuesOf (name : String) (path : List String) : List Value := ((model.layers.parts.filter (·.isNode name)).map (path.foldl (·.field ·) ·)).eraseDups
end Model

namespace Cost
open Budget
variable (N : (Nat → Nat) → Counts) (all : Array Line)
def share (i p q : Nat) : Nat := all[q]?.elim 0 fun l => ((l.costs.filter (·.1 = i)).map fun x => x.2.at (N fun _ => p) i).sum
def last (q : Nat) : Nat := all[q]?.elim 0 fun l => (l.costs.map (·.1)).foldr max 0
theorem le_last {l : List Nat} {i} (m : i ∈ l) : i ≤ l.foldr max 0 := by induction m <;> simp only [List.foldr_cons] <;> omega
theorem late (i p q) (h : last all q < i) : share N all i p q = 0 := by
  unfold share; unfold last at h; cases x : all[q]?; · rfl
  rw [x] at h; dsimp only [Option.elim] at h ⊢
  rw [List.filter_eq_nil_iff.2 fun y m k => by have := le_last (List.mem_map_of_mem (f := (·.1)) m); have := of_decide_eq_true k; omega]; rfl
theorem total_eq (own : ∀ c i (x : Budget.Cost), x.at (N c) i = x.at (N fun _ => c i) i) {c q l} (x : all[q]? = some l) (k) :
    Parts.total (share N all) c k q = ((l.costs.filter (·.1 < k)).map fun x => x.2.at (N c) x.1).sum := by
  induction k with
  | zero => rw [List.filter_eq_nil_iff.2 (by simp)]; rfl
  | succ k ih =>
    rw [Parts.total, ih, share, x]; dsimp only [Option.elim]
    induction l.costs with
    | nil => rfl
    | cons y l ih =>
      obtain a | a | a := Nat.lt_trichotomy y.1 k
      · simp [List.filter_cons, a, Nat.ne_of_lt a, Nat.lt_succ_of_lt a, ← ih, Nat.add_assoc]
      · subst a; simp [List.filter_cons, ← ih, own c y.1, Nat.add_left_comm]
      · simp [List.filter_cons, Nat.lt_asymm a, Nat.ne_of_gt a, Nat.not_lt.2 (Nat.succ_le_of_lt a), ih]
/-- A sweep over the layers decides it. -/
def swept (allowed : Nat → List Nat) (most : Nat) : Bool := Parts.states (share N all) allowed (all[·]?.elim 0 (·.most)) all.size (last all) most ≠ []
theorem swept_iff (own : ∀ c i (x : Budget.Cost), x.at (N c) i = x.at (N fun _ => c i) i) {allowed most} (near : ∀ l ∈ all.toList, ∀ q ∈ l.costs, q.1 < most) :
    swept N all allowed most ↔ ∃ c : Nat → Nat, (∀ i < most, c i ∈ allowed i) ∧ ∀ l ∈ all.toList, l.sum (N c) ≤ l.most := by
  rw [swept, decide_eq_true_iff, Parts.states_iff (late N all)]
  have e {c q} (lt : q < all.size) : Parts.total (share N all) c most q = all[q].sum (N c) := by
    rw [total_eq N all own (Array.getElem?_eq_getElem lt), List.filter_eq_self.2 fun x m => decide_eq_true (near _ (by simp) x m)]; rfl
  refine exists_congr fun c => and_congr_right fun _ => ⟨fun h l m => ?_, fun h q lt => ?_⟩
  · obtain ⟨q, lt, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 m); simpa [e lt, lt] using h q lt
  · simpa [e lt, lt] using h all[q] (by simp)
def kept (made : Array (List Value)) (rows : Nat → List Value) (i : Nat) : List Value := match made[i]? with | some x => x | none => rows i
theorem kept_eq (rows n) : kept ((Array.range n).map rows) rows = rows := funext fun i => by by_cases h : i < n <;> simp [kept, h]
@[noinline] def decides (scheme : Scheme) (step width most : Nat) (rows : Nat → List Value) (all : Array Line) : Bool := swept (counts scheme step width rows) all (partings scheme <| rows ·) most
end Cost
instance {model : Model} {most step bounds} : Decidable (∃ parts : Nat → Nat, (∀ i < most, parts i ∈ Cost.partings model.scheme (model.blocks i)) ∧ Budget.Keeps most bounds (model.counts step parts)) :=
  decidable_of_iff (Cost.decides model.scheme step model.width.most most (Cost.kept ((Array.range most).map model.blocks) model.blocks) (bounds.flatMap (Budget.lines most)).toArray) (by
    rw [Cost.kept_eq]; exact Cost.swept_iff _ _ (fun _ _ _ => rfl) fun l m => let ⟨_, _, m⟩ := List.mem_flatMap.1 m; Budget.lines_near l m)
instance {model : Model} {most step lines} : Decidable (model.KeepsAll most step lines) := by unfold Model.KeepsAll; infer_instance

/-! **The greatest depth of a spec.** The _greatest depth_ of a spec (`Dsl.Spec`) is the largest of the greatest depths of its model blocks (`Dsl.Model.field`), or $0$ if there is no block. -/
def Spec.depth (spec : Spec) : Nat :=
  (spec.families.map (·.depth)).foldl max 0

/-! **Steps.** -/
/-- Latent experts have neurons in steps of 256, or of 384 if only that divides the numbers that the text has. -/
def Spec.step (spec : Spec) : Nat := let neurons := (spec.families.filter (·.scheme = .hybrid)).flatMap (·.valuesOf "MoE" ["expert", "hidden"])
  if neurons ≠ [] ∧ neurons.all fun | .int n => n % 256 ≠ 0 ∧ n % 384 = 0 | _ => false then 384 else 256
/-- The model keeps the lines of this family and of the union. -/
def Spec.Requires (spec : Spec) (family model : Model) : Prop := model.KeepsAll spec.depth spec.step (family.requires ++ spec.requires)
instance {spec : Spec} {family model} : Decidable (spec.Requires family model) := by unfold Spec.Requires; infer_instance

end KL.Dsl
