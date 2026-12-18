-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslMember.lean: what it means that a model is a member of a class, on the text. The relation's membership is KL.Eval.IsMember (KL/EvalFitsMember, one way). -/
import KL.DslRequire
namespace KL.Dsl
open Value

namespace Value
/-- No size, choice or depth is open. -/
def fixed (value : Value) : Bool := value.parts.all fun | .size .. | .upTo .. | .choice .. | .times .. => false | _ => true
def bare : Value → Value | .once _ body => body | other => other
/-- It is one value for the model. -/
def shared (value : Value) : Bool := value matches .once .. || value.isPublic
/-- What may stand for the word private. -/
def numeric : Value → Bool | .secret | .list _ | .byLayer _ | .int _ | .atom (.file _) | .word "all" => true | _ => false
end Value

mutual
/-- **Matching.** The second value fixes what the first leaves open, at the values σ of the variables. -/
def Matches (σ : String → Value) : (pattern member : Value) → Prop
  | .atom a, member => member = .atom a
  | .node name fields, member => ∃ own, member.bare = .node name own ∧ FieldsMatch σ fields own
  | .list items, member => ∃ own, member = .list own ∧ ItemsMatch σ items own
  | .byLayer entries, member => member = .byLayer entries
  | .choice first second, member => Matches σ first member ∨ Matches σ second member
  | .size v low high step, member => (size v low high step).Fixes σ member
  | .upTo low high step, member => (upTo low high step).Fixes σ member
  | .secret, member => member.bare.numeric = true
  | .once v body, member => (σ v = member ∧ member.shared = true) ∧ Matches σ body member.bare
  | .automaton id states, member => member = .automaton id states
  | .times .., _ => False
termination_by structural pattern => pattern
def ItemsMatch (σ : String → Value) : List Value → List Value → Prop
  | [], own => own = []
  | item :: items, own => ∃ first rest, own = first :: rest ∧ Matches σ item first ∧ ItemsMatch σ items rest
termination_by structural items => items
def FieldsMatch (σ : String → Value) : List (String × Value) → List (String × Value) → Prop
  | [], own => own = []
  | (key, value) :: fields, own => ∃ first rest, own = (key, first) :: rest ∧ Matches σ value first ∧ FieldsMatch σ fields rest
termination_by structural fields => fields
end

/-- Layer by layer. -/
def Rows (σ : String → Value) (patterns own : List Value) : Prop :=
  patterns.length = own.length ∧ ∀ x ∈ (patterns.zip own).zipIdx, Matches σ (x.1.1.inLayer x.2) (x.1.2.inLayer x.2)
/-- The member's layers are a stack that the field layers offers. -/
def Stacks (σ : String → Value) (own : List Value) : Value → Prop
  | .choice first second => Stacks σ own first ∨ Stacks σ own second
  | .list items => Rows σ items own
  | .times v low high step layer => (size v low high step).Fixes σ (.int own.length) ∧ Rows σ (.replicate own.length layer) own
  | _ => False

/-- One field of a family. Fields of the model stand in all layers. -/
def Model.Meets (member : Model) (σ : String → Value) (x : String × Value) : Prop :=
  if x.1 = "layers" then Stacks σ member.layers.items x.2 else ∀ i ∈ List.range (member.depth + 1), Matches σ (x.2.inLayer i) ((member.field x.1).inLayer i)
def Model.alike (member family : Model) : Bool :=
  member.scheme = family.scheme ∧ member.variants = family.variants ∧ (member.fields.map (·.1)).isPerm (family.fields.map (·.1))
/-- A model fits a family at the values σ. -/
def Model.FitsAt (member family : Model) (σ : String → Value) : Prop := member.alike family = true ∧ ∀ x ∈ family.fields, member.Meets σ x

/-- **The rules on a block's sizes.** framed: int, but not with the numbers in the programs. -/
def sized (scheme : Scheme) (framed : Bool) (x : Value) : Bool := let n key := (x.field key).most; let parted (t : Nat) := [1, 2, 3, 4].any fun p => t % p = 0 ∧ t / p ≤ 64
  match x with
  | .node "Attention" _ => let ratio := n "heads" / n "kv_heads"
    (n "heads" % n "kv_heads" = 0 ∨ x.field "kv_map" matches .secret | .once _ .secret) ∧ (framed → ratio ≤ 16) ∧ (scheme = .hybrid → ratio % 4 = 0) ∧ (scheme = .general → ratio = 1)
  | .node "Mamba2" _ => n "heads" % (2 * n "groups") = 0 ∧ n "heads" ≤ 16 * n "groups"
  | .node "MoE" _ => n "top_k" ≤ n "experts"
  | .node "MLP" _ => scheme = .transformer → framed → n "hidden" % 128 = 0 ∧ parted (n "hidden" / 128)
  | .node "TiledMLP" _ => (parted (n "dense_tiles") ∧ n "top_k" ≤ n "experts") ∧ (n "top_k" ≠ 0 → ((x.field "router").field "max_top_k").number ≤ n "experts")
  | _ => true
def Model.sized (model : Model) : Value → Bool := Dsl.sized model.scheme (model.scheme.whole ∧ ¬(model.field "range_check").isWord "keygen")
/-- Nothing is open but numbers, and all blocks keep the rules on sizes. -/
def Model.concrete (model : Model) : Bool := model.value.fixed && model.layers.parts.all model.sized

/-- The require lines hold, if there are any. -/
def Spec.Affords (spec : Spec) (family model : Model) : Prop := family.requires ++ spec.requires ≠ [] → spec.Requires family model
instance {spec : Spec} {family model} : Decidable (spec.Affords family model) := by unfold Spec.Affords; infer_instance

/-- **Membership**, of specs with their files put in (Spec.resolved). The member is a lone model without open size, choice or depth. It fits a family, and keeps the require lines. Ranges of numbers that stand for the word private aren't read. -/
def Spec.Member (member spec : Spec) : Prop :=
  ∃ model, member.families = [model] ∧ model.concrete = true ∧ ∃ family ∈ spec.families, (∃ σ, model.FitsAt family σ) ∧ spec.Affords family model

end KL.Dsl
