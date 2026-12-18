-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslCheck.lean: types and shapes of public numbers at their places, forms of layers, and keys (statement/arrays.py, schemes.py). Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslDigest
import KL.DslAngles
namespace KL.Dsl
open Value

/-- The integer is of this type. -/
def Form.within (n : Int) : Form → Bool
  | .number signed (some bits) => let b := bits - signed.toNat; (if signed then -2 ^ b else 0) ≤ n && n < 2 ^ b
  | form => form.holds false n
/-- An array with these lengths; the axis _ has any. A curve is [cut, line, lag, slope, lift]. -/
def shaped (ok : Int → Bool) (size : String → Option Nat) : List String → Value → Bool
  | [], .int n => ok n
  | ["curve"], .list [.int _, .list line, .list lag, .list slope, .list lift] =>
    (2 ≤ line.length && line.length ≤ 8 && [lag, slope, lift].all (some ·.length = size "curve")) && (line ++ lag ++ slope ++ lift).all (· matches .int _)
  | axis :: axes, .list items => axis ≠ "curve" && (axis = "_" || size axis = some items.length) && items.all (shaped ok size axes)
  | _, _ => false
/-- The axes that a constructor adds. -/
def axesOf (block : Value) (key : String) (known : List (String × Value)) : List (String × Value) :=
  let times (x : Value) (a b : Int) := match x with | .int n => .int (n * a / b) | x => x
  let steps := (block.field "steps").items.map fun x => ((x.entry [0]).number, (x.entry [1]).number); let bits := (steps.map (·.1)).sum
  let left : Int := 2 ^ 27 - 256 - (steps.map fun x => (2 ^ min x.1 9 - 1) * 2 ^ min x.2 30).sum
  (if block.isNode "MLP" then [("tiles", times (block.field "hidden") 1 128)] else if block.isNode "Mamba2" then [("channels", times (block.field "heads") (block.field "head_dim").integer 1)]
   else if steps ≠ [] then [("curve", .int (bits + 1)), ("planes", .int (left.natAbs.size + bits + 2))]
   else if block.isNode "piecewise_bits" then [("tiles", (known.lookup (if key = "act" then "dense_tiles" else "expert_tiles")).getD .secret), ("planes", .int 43)] else []) ++
  block.fields.filter (·.1 ∈ ["heads", "kv_heads", "experts", "max_top_k", "dense_tiles", "expert_tiles"]) ++ known
/-- One value in a field of numbers. -/
def held (inLayer : Bool) (sizes : List (String × Value)) (place : String) (f : Field) (value : Value) : List String := let forms := f.forms
  let takes (yes : Bool) := if yes then [] else [s!"{place} doesn't take {value.brief}"]
  match forms.find? (·.numeric), value with
  | some form, .int _ | some form, .list _ =>
    let (item, axes) := match form with | .array item axes => (item, axes.filter (inLayer || · ≠ "terms")) | form => (form, [])
    let size (axis : String) : Option Value := ((numberIn axis).map (.int ·)).or (sizes.lookup axis)
    let bare := value matches .int _ && axes.all fun axis => (size axis).isSome && axis ≠ "curve"
    if !bare && axes.any fun axis => (size axis).any (!· matches .int _) then [s!"{place}: an array wants public sizes on its axes"]
    else if shaped (item.within ·) (size · |>.map (·.number)) (if bare then [] else axes) value then [] else [s!"{place} doesn't have its type and axes {axes}"]
  | _, .atom (.file key) => if pathed key then [s!"{place} is missing, in text and constants"] else []
  | _, .word w => takes (f.flag && w = "true" || f.default = some value || forms.any (·.takes w))
  | _, .node name fields => takes (.node name ∈ forms && (name ∉ formatNames || fields.all fun x => x.1 = "width" && Form.pos.holds false x.2.integer) && (name ≠ "range" || fields.length = 2))
  | _, .secret => takes (.secret ∈ forms)
  | none, .int _ | _, .byLayer _ => takes false
  | none, .list items => takes (forms.any fun | .list (.nodes _) .. => items.all fun x => formatNames.any x.isNode && x.fields.map (·.1) = ["width"] && Form.pos.holds false x.width | form => form matches .list ..)
  | _, _ => []
section
variable (language : List Constructor) (inLayer : Bool)
mutual
def Value.misfits (key : String) (sizes : List (String × Value)) : Value → List String
  | .node name fields => let none key := fields.lookup key = some (.word "none")
    (if name = "RoPE" ∧ (fields.lookup "rotation").isSome ∧ (fields.lookup "theta").isSome ∧ ((none "theta" ↔ none "rotation") ∨ none "theta" ∧ ¬none "scaling") then ["RoPE has theta or rotation, and scaling only beside theta"] else []) ++
    fieldMisfits (Catalog.find language name) (axesOf (.node name fields) key sizes) fields
  | .choice first second => first.misfits key sizes ++ second.misfits key sizes
  | .once _ body => body.misfits key sizes
  | _ => []
def fieldMisfits (c : Constructor) (sizes : List (String × Value)) : List (String × Value) → List String
  | [] => []
  | (key, value) :: fields =>
    (value.alternatives.flatMap (fun | .once _ body => body.alternatives | x => [x])).flatMap (held inLayer sizes s!"{c.name}.{key}" ((c.fields.find? (·.key = key)).getD { key })) ++
      value.misfits key sizes ++ fieldMisfits c sizes fields
end
end

def Value.ratio : Value → ℚ | .atom (.real d) => d.mantissa * 10 ^ d.exponent | _ => 0
/-- The layers that may stand at each place. -/
def Model.places (model : Model) : List (Value × Nat) := model.layers.alternatives.flatMap fun
  | .times _ _ high _ layer => (List.range high).map (layer, ·)
  | stack => stack.items.zipIdx
/-- The orders of blocks that a scheme takes in a layer. -/
def Model.forms (model : Model) : List (List String) := let plain := [["Attention", "MLP"], ["Attention", "MoE"]]
  match model.scheme with
  | .transformer => plain | .hybrid => [["Mamba2", "Attention"], ["Mamba2", "MoE"], ["Attention"], ["MoE"]] | .general => [["Attention", "TiledMLP"]] | .real => []
  | .bf16 => plain ++ if model.kinds.any fun x => x.isNode "Mamba2" || !(x.field "latent").isWord "none" then [["Mamba2", "MLP"], ["Mamba2", "MoE"], ["Attention"], ["Mamba2"]] else []
/-- On the model as written, with its variant. -/
def Model.faults (model : Model) (files : List (String × Value)) : List String :=
  let language := Catalog.of model.scheme; let sizes := [("d_model", model.width), ("terms", .int 8)]
  let layered (x : Value) := x.parts.filterMap fun
    | .byLayer entries => some entries | x@(.atom (.file key)) => if files.lookup key matches some (.byLayer _) then some x else none | _ => none
  let keys := model.value.keys.eraseDups; let named := (model.field "constants").keys
  let missing := (keys.filter (!pathed ·)).filter fun d => match files.lookup d with | some (.list _) => d ∈ named | some (.node ..) => d ∉ named | _ => true
  let given := named.flatMap fun d => ((files.lookup d).elim [] (·.fields)).map fun x => (s!"{d}/{unmarked x.1}", x); let secret := given.any (.atom (.text "private") ∈ ·.2.2.parts)
  if 256 < model.depth then ["layers: at most 256"] else if missing ≠ [] then missing.eraseDups.map (s!"the file 0x{·} is missing, or has another form") else
  (given.filter (·.1 ∉ keys)).map (s!"constants: no place reads {·.2.1}") ++ (given.filter fun x => x.1 ++ "?" ∈ keys ∧ x.2.2 = .atom (.text "none")).map (s!"constants: {·.2.1} is left out, not none") ++ (given.filter fun x => x.2.1.endsWith "[]" && ["none", "private"].any fun w => .atom (.text w) ∈ x.2.2.parts).map (s!"constants: {·.2.1} has none or private") ++ (if (given.map (·.1)).Nodup then [] else ["constants: a key stands with and without []"]) ++
  (if model.field "scales" ≠ .secret then [] else (model.value.parts.flatMap fun x => ((Catalog.find language x.brief).fields.filter (.secret ∈ ·.forms)).flatMap fun f =>
    ((x.field f.key).keys.filter fun key => pathed key && !key.endsWith "?" && (files.lookup key).any (!· matches .secret | .word _)).map (s!"beside scales = private the number of {·} stands in the text")).eraseDups) ++
  ((model.value.parts.filter fun x => x.isNode "optional" && (x.field "value").filled files = .word "none").map fun x => s!"constants: {(x.field "value").keys} can't be none").eraseDups ++
  (if secret = (model.field "scales" = .secret) then [] else ["scales = private is written just if the file of constants has private values"]) ++
  let places := model.places; let stands := places.map fun x => (layered x.1, x.2)
  (model.kinds.flatMap layered).eraseDups.flatMap (fun entries => let own := (match entries.filled files with | .byLayer x => x | x => x).items; let blank : Value := if entries matches .list _ then .word "none" else .list []
    if own.length ≠ model.depth then [s!"by_layer has {own.length} entries for {model.depth} layers"] else own.zipIdx.filterMap fun (x, i) =>
      if (x = blank) = stands.any fun y => y.2 = i ∧ entries ∈ y.1 then some s!"by_layer has an entry for layer {i} just if it stands there" else none) ++
  (places.map (·.1)).eraseDups.flatMap (fun layer => layer.alternatives.flatMap fun slots => let kinds := slots.items.map (·.alternatives.map (·.brief) |>.eraseDups)
    if 2 < kinds.length then ["a layer has one or two blocks"] else (kinds.sections.filter (· ∉ model.forms)).map (s!"{model.scheme.word} has no layer {·}")) ++
  fieldMisfits language false (Catalog.find language "model") sizes ((model.fields.filter (·.1 ∉ ["layers", "constants", "scales"])).map fun x => (x.1, x.2.filled files)) ++
  places.flatMap (fun (layer, i) => (layer.placed files i).slots.flatMap fun block => (block.misfits language true "" sizes).map (s!"layer {i}: {·}")) ++
  (match model.usedTokens with | .int n => if n < model.vocab then [] else ["used_tokens is under vocab, or all"] | _ => []) ++
  model.value.parts.flatMap (fun x => let q (key : String) : ℚ := (x.field key).ratio
    (if let .atom (.real d) := x then if d.mantissa < 10 ^ 15 ∧ x.ratio < 10 ^ 15 then [] else ["a decimal has at most 15 digits, and is under 1e15"] else []) ++
    (if x.isNode "RoPE" ∧ (x.fields.any (·.2 matches .choice ..) ∨ layered x ≠ []) then ["RoPE's fields take no choice, and don't go by layer"] else []) ++
    (if x.isNode "RoPE" ∧ x.field "theta" matches .atom (.real _) ∧ q "theta" ≤ 1 then ["RoPE.theta is over 1"] else []) ++
    if x.isNode "llama3" ∧ ¬(1 ≤ q "factor" ∧ 1 ≤ (q "high_freq_factor" - q "low_freq_factor") * 10 ^ 9) then ["llama3: factor is at least 1, and high_freq_factor at least 1e-9 over low_freq_factor"] else [])

def keyFaults (context : Nat) (parameters : Value) : List String := let shown := (parameters.field "shown").items.map (·.brief)
  (Value.node "protocol" parameters.fields).misfits Catalog.parameters false "" [] ++
  (parameters.field "keys").items.flatMap (fun key => let n := (key.field "length").number
    key.misfits Catalog.parameters false "" [] ++ (if n ≤ context ∧ (n % 32 = 0 ∨ n % 32 = 31) then [] else [s!"Key.length = {n}: a multiple of 32 or one less, within the context {context}"])) ++
  (let names := (parameters.field "keys").items.map (·.field "name"); if names.length ≤ 1 ∨ names.Nodup ∧ .word "none" ∉ names then [] else ["several keys have names of their own"]) ++
  if shown.isSublist Form.shown then [] else [s!"shown keeps the order {Form.shown}"]

def Spec.faults (spec : Spec) (files : List (String × Value)) : List String :=
  if spec.proves.isNone ∧ spec.families.any (·.variants ≠ []) then ["the model has variants: write prove MODEL.NAME"] else
  (if spec.start.all (· < spec.vocab) then [] else ["start_token is under vocab"]) ++
  spec.families.flatMap (fun family => (spec.proves.elim family family.variant).faults files) ++
  (spec.requires ++ spec.families.flatMap (·.requires)).flatMap (·.misfits Catalog.requires false "" []) ++
  ((spec.blocks.flatMap (·.tokenizer.files)).filter fun digits => match files.lookup digits with | some (.atom (.text bytes)) => bytes.startsWith "spec 3" | _ => true).map (s!"the tokenizer 0x{·} is missing, or has another form") ++
  if (spec.resolved []).turnsClear then [] else ["RoPE.theta: an entry of turn lies too near a tie"]
/-- **check**, as far as the catalog goes: the first fault of the written spec beside its files and parameters. What Derive offers is KL/Walk's. -/
def Spec.check (spec : Spec) (files : List (String × Value)) (parameters : Value := .list []) : Except String Unit :=
  match spec.faults files ++ keyFaults (spec.filled []).context parameters with
  | [] => .ok ()
  | why :: _ => .error why

end KL.Dsl
