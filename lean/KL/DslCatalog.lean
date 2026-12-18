-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslCatalog.lean: constructors, fields, types and defaults. The tables are those of statement/catalog.txt. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslValue
import Lean.Elab.Deriving.ToExpr
namespace KL.Dsl

/-- String functions on lists, which Lean's kernel can run. -/
def pathed (key : String) : Bool := '/' ∈ key.toList
def cutAt (mark : List Char) : (skip : Nat) → List Char → List Char × List (List Char)
  | _, [] => ([], [])
  | skip + 1, _ :: l => cutAt mark skip l
  | 0, c :: l => if mark.isPrefixOf (c :: l) then let x := cutAt mark (mark.length - 1) l; ([], x.1 :: x.2) else let x := cutAt mark 0 l; (c :: x.1, x.2)
def parted' (mark : String) (l : List Char) : List (List Char) := let x := cutAt mark.toList 0 l; x.1 :: x.2
def unmarked (key : String) : String := .ofList (parted' "[]" key.toList).flatten
def numberIn (word : String) : Option Nat := let l := word.toList; if l ≠ [] ∧ l.all Char.isDigit then some (Nat.ofDigitChars 10 l 0) else none
/-- What may stand in a field. nat and pos are under 2^40. entries: a list with an entry for each layer. -/
inductive Form where
  | nat | pos | real | level | text | digest | file | size | upTo | secret | automaton | tap | entries
  | number (signed : Bool) (bits : Option Nat)
  | array (item : Form) (axes : List String)
  | word (name : String)
  | among (names : List String)
  | node (name : String)
  | nodes (names : List String)
  | list (item : Form) (nonempty distinct : Bool)
  deriving DecidableEq, Repr

structure Field where
  key : String
  forms : List Form := []
  default : Option Value := none
  flag : Bool := false
  /-- It may stand first, without its name. -/
  first : Bool := false
  /-- It takes choices and variables. -/
  free : Bool := false
  /-- It is marked |. -/
  either : Bool := false
  /-- Variants set it. -/
  varies : Bool := false

structure Constructor where
  name : String
  fields : List Field

def formatNames : List String := ["int", "uint", "bytes"]
namespace Form
def numeric : Form → Bool | nat | pos | number .. | array .. => true | _ => false
/-- It may differ by layer. -/
def layered : Form → Bool | word _ => true | node name => name ∈ "range" :: formatNames | form => form.numeric
def scalar (name : String) : Form := match name, (name.drop 1).toNat? with
  | "nat", _ => nat | "pos", _ => pos | "int", _ => number true none | "big", _ => number false none
  | _, some bits => number (name.front = 'i') bits | _, none => node name
def shown : List String := ["batch_count", "places", "lengths", "program", "pairs", "renewals", "roots"]
/-- A word ends in a dot; uN and iN are integers of N bits, big and int of any size, with [axes] an array of them. -/
def read (name : String) : List Form := match name with
  | "size" => [pos, size, upTo] | "size0" => [nat, size, upTo] | "var" => [size] | "private." => [secret] | "fmt" => formatNames.map node
  | "real" => [real] | "text" => [text] | "digest" => [digest] | "file" => [file] | "automaton" => [automaton] | "|" | "layers" | "flag" => []
  | "taps" => [list tap true true] | "levels" => [list level false false] | "keys" => [list (node "Key") true false] | "fmts" => [list (nodes formatNames) false false]
  | "shown" => [list (among shown) false true]
  | _ => if name.endsWith "." then [word (name.dropEnd 1).toString] else match name.splitOn "[" with
    | [item, axes] => [array (scalar item) ((axes.dropEnd 1).toString.splitOn ",")]
    | _ => [scalar name]
def words : Form → List String
  | word name => [name] | among names => names | list item _ _ => item.words | tap => ["final"] | level => ["any"] | _ => []
end Form

/-- "key: forms" or "key: forms = default". ^ ahead of the key marks first, ~ varies. The default - leaves the field out, and reads as none. In models | allows a choice, as private. and size do. -/
def Field.read (inModel : Bool) (text : String) : Field :=
  let all := (text.splitOn " ").filter (· ≠ ""); let head := all.headD ""; let (names, usual) := all.tail.span (· ≠ "="); let forms := names.flatMap Form.read
  { key := .ofList (head.toList.filter (· ∉ ['^', '~', ':'])), forms, flag := names = ["flag"], first := head.front = '^', varies := head.front = '~', either := "|" ∈ names
    free := inModel && names.any (· ∈ ["|", "private.", "size", "size0"])
    default := if names = ["flag"] then some (.word "false") else usual.getLast?.map fun x =>
      x.toNat?.elim (if x = "bytes(2)" then .node "bytes" [("width", .int 2)] else .word (if x = "-" then "none" else x)) fun n => if .real ∈ forms then .atom (.real (.of false n)) else .int n }

namespace Catalog
/-- A line a constructor; two spaces carry a line on. -/
def read (inModel : Bool) (text : String) : List Constructor := (((text.replace "\n  " " ").splitOn "\n").filter (· ≠ "")).map fun line =>
  let name := (line.splitOn " ").headD ""
  ⟨name, (((line.drop name.length).toString.splitOn ";").filter (· ≠ "")).map (Field.read (inModel && name ≠ "model"))⟩

section
open Lean
instance : ToExpr Decimal := ⟨fun d => mkApp3 (mkConst ``Decimal.of) (toExpr d.negative) (toExpr d.mantissa) (toExpr d.exponent), mkConst ``Decimal⟩
deriving instance ToExpr for Atom
deriving instance ToExpr for Value
deriving instance ToExpr for Form
deriving instance ToExpr for Field
deriving instance ToExpr for Constructor
end
/-- The table is read when this file is built. -/
local elab "table% " x:str : term => pure (Lean.toExpr (read false x.getString))
local elab "models% " x:str : term => pure (Lean.toExpr (read true x.getString))
def formats : List Constructor := table% "int ^width: pos
uint ^width: pos
bytes ^width: pos
range ^low: int; ^high: int"
def transformer : List Constructor := models% "model numerics: int_transformer.; constants: none. file = none; scales: public. private. = public; range_check: keygen. commit_proof.; vocab: pos; used_tokens: all. pos private. = all; d_model: pos var;
  context: pos; embedding: Embedding; head: Head; layers: layers
Embedding weights: fmt range; norm: RMSNorm
RMSNorm eps: u90 private.; target_norm: pos; shift: pos; out: clamped; code: code10x2. code9x3. code11x2. code11x3.; residual_gain: none. u44 private.
clamped bits: pos; saturating_bits: pos; flag: none. signed. symmetric.
CodedLinear weights: fmt; max_sum: pos; nonlinearity_bound: none. standard.
Linear weights: fmt
Attention heads: size; kv_heads: size; head_dim: pos; qkv: CodedLinear; first_kv: fmt; pos: none. RoPE |; temperature: none. log_position | = none;
  mask: causal. chunked | = causal; q_scale: u16[heads,64] private.; k_scale: u16[kv_heads,64] private.; q_shift: pos; k_shift: pos; v_shift: pos;
  q_spectral_bound: none. implied. u46[heads]; k_spectral_bound: none. implied. u46[kv_heads]; score_scale: u22 private. = 1; v: clamped;
  softmax: exp16 exp18 bit_curve blockwise; pv_scale: u44[heads] private.; pv_shift: pos; min_reciprocal: nat = 0;
  out: Linear; out_scale: u22 private.; norm: RMSNorm
RoPE theta: real = -; rotation: i48[64,2] private. = -; scaling: none. llama3 = none; amplitude: u46[64] private.; table: nearest. recurrence.; period: none. pos = none
llama3 factor: real; low_freq_factor: real; high_freq_factor: real; original_context: pos
chunked ^length: pos
log_position scale: real; floor: pos; offset: nat = 1
exp16 ^shift: pos
exp18 ^shift: pos
sigmoid10 ^shift: pos
sigmoid11 ^shift: pos
bit_curve shift: nat; offset: int; out_bits: none. pos = none; cells: none. int[_,3] = none; pins: nat = -; lengths: int[_] = -; rule: int[_,_] = -;
  gates: int[_,_,3]; forms: int[_,_,3]
blockwise ^curve: exp16 exp18 bit_curve; chunk: pos; block: pos; own_chunk: blocks.; rescale_factors: pos[_]; rescale_bits: nat; guard_bits: nat
MLP hidden: size; gated: flag; gate_up: CodedLinear; gate_scale: u7[tiles] private.; act: piecewise piecewise_bits; shift: pos;
  down: Linear; down_scale: u22[tiles] private.; residual_scale: u22 private. = -; norm: RMSNorm = -
piecewise steps: pos[_,2]; curves: int[tiles,curve]
piecewise_bits steps: pos[_,2]; coefs: i25[tiles,3,planes] private.
MoE experts: size; top_k: pos; weight: on_input.; router: Linear; gate: sigmoid10 sigmoid11 bit_curve; expert: MLP; shared: MLP;
  residual_scale: u22 private.; norm: RMSNorm
Head proj: CodedLinear Linear; max_logit: pos = -; scale: u7 private.; shift: nat; mask_bits: pos"
def hybrid : List Constructor := models% "model numerics: int_hybrid.; constants: none. file = none; scales: public. private. = public; vocab: pos; used_tokens: all. pos private. = all; d_model: pos var; context: pos;
  embedding: Embedding; head: Head; layers: layers
Embedding weights: fmt range; norm: RMSNorm
RMSNorm out: fmt; overflow: clamp_high_bits.; eps: u69[terms] private.
Head input: codes.; weights: fmt; scale: u7 private.; shift: nat; max_logit: nat
Linear weights: fmt; ref_row_norm: nat
CodedLinear input: fmt; bytes: pos; weights: fmt; ref_row_norm: nat
PackedLinear weights: fmt; ref_row_norm: nat
Mamba2 heads: size; groups: size; head_dim: pos; state: pos; conv: pos; precision: high. low. |; in_proj: CodedLinear;
  out_high: Linear; out_low: Linear; act: silu_tables.; dt_scale: int[heads] private.; gate_scale: int[channels] private.;
  state_floor: nat[heads] private.; norm_eps: nat private.; scan: standard. extended.; residual_scale: int private.; norm: RMSNorm
Attention heads: size; kv_heads: size; head_dim: pos; q: CodedLinear; kv: Linear; qkv_out: fmts; out: Linear; pos: none.;
  mask: causal. = causal; softmax: exp. blockwise; residual_scale: int private.; norm: RMSNorm
blockwise ^curve: exp.; chunk: pos; block: pos; own_chunk: whole.; rescale_bits: nat; guard_bits: nat
MoE experts: size; top_k: size; router: sigmoid.; router_proj: Linear; router_scale: i8[experts] private.; selection_bias: flag;
  normalize: chosen.; weight: on_output. = on_output; gain: int[experts] private.; latent: pos; latent_in: Linear; latent_out: Linear;
  expert: MLP; shared: MLP; residual_scale: int private.; norm: RMSNorm
MLP hidden: size; act: relu2_routed. relu2_shared.; up: CodedLinear |; neuron_scale: private. = -; down: Linear PackedLinear; out_scale: int[d_model] private. = -"
def general : List Constructor := models% "model numerics: int_general.; constants: none. file = none; scales: public. private. = public; vocab: pos; used_tokens: all. pos private. = all; d_model: pos var; context: pos;
  embedding: Embedding; bias_block: nat private.; head: Head; layers: layers
Embedding weights: fmt range; norm: RMSNorm
RMSNorm out: fmt; overflow: clamp_high_bits.; eps: u90 private.; min_rms: u34 private.; residual_gain: none. u44 private.
Head input: values.; weights: fmt; scale: u7 private.; shift: nat; max_logit: nat
Linear weights: fmt; ref_row_norm: implied.
CodedLinear input: fmt; bytes: pos; weights: fmt; ref_row_norm: implied.
Attention heads: size; kv_heads: size; head_dim: pos; qkv: CodedLinear; first_kv: fmt; q_norm: Scale HeadNorm |; k_norm: Scale HeadNorm |;
  pos: none. RoPE |; q_scale: u16[heads,64] private.; k_scale: u16[heads,64] private.; v_out: fmt; pair_mixing: u22[heads,2] private.;
  mask: causal. window | = causal; softmax: exp.; pv_scale: u44[heads] private.; pv_shift: pos; min_reciprocal: nat = 0;
  out: Linear; out_norm: Scale OutNorm |; norm: RMSNorm
RoPE rotation: private.; amplitude: private.; table: recurrence.; head_sets: pos
window ^length: size
Scale ^by: u20 private.
HeadNorm eps: u90 private.; target: u60 private.; weight: u22[heads,128] private.; norm_groups: u1[heads,heads] private.
OutNorm eps: u90 private.; target: u60 private.; stats: Linear; parallel: u22 private. = -
TiledMLP tile: pos; dense_tiles: size; experts: size; expert_tiles: size; top_k: size0; gate_up: CodedLinear;
  gate_scale: u7[dense_tiles] private.; expert_gate_scale: u7[expert_tiles] private.; act: piecewise_bits; expert_act: piecewise_bits;
  tile_scale: u11[dense_tiles] private.; expert_tile_scale: u11[expert_tiles] private.; down: Linear; out_norm: Scale OutNorm |; router: Router;
  residual_scale: u22 private.; norm: RMSNorm
piecewise_bits coefs: i25[tiles,3,planes] private.
Router proj: Linear; max_top_k: pos; logit_bias: u46[experts] private.; logit_offset: u46 private.; sigmoid_rank_weight: u22 private.;
  selection_bias: u22[experts] private.; routing_coefs: u38[7,max_top_k] private."
def bf16 : List Constructor := models% "model numerics: bf16.; vocab: pos; used_tokens: all. pos private. = all; d_model: pos var; ~context: pos;
  ~softmax: exact_scores. rounded_scores.; norm: RMSNorm; layers: layers
RMSNorm eps: big private.; dim: width. private. = width
Attention heads: size; kv_heads: size; head_dim: pos; pos: none. RoPE private.; temperature: none. log_position private. = none;
  scale: standard. private. = standard; mask: causal. chunked = causal; kv_map: grouped. private. = grouped
RoPE theta: real; scaling: none. llama3 = none; period: none. pos = none
llama3 factor: real; low_freq_factor: real; high_freq_factor: real; original_context: pos
chunked ^length: pos
log_position scale: real; floor: pos; offset: nat = 1; rounding: joint. apart.
MLP hidden: size; act: silu. relu2; gated: flag
relu2 min_step_bits: nat; clamp_bits: nat
MoE experts: size; top_k: size; router: sigmoid. sigmoid_lut.; selection_bias: flag; normalize: none. unit. chosen. | = none; weight: on_input. on_output.;
  latent: pos = -; gain: private. = -; shared_gain: private. = -; input_gains: separate. = -; expert: MLP; shared: MLP
Mamba2 heads: pos; groups: pos; head_dim: pos; state: pos; conv: pos; bc_bits: pos; dt_clamp: int[2]; decay_cutoff: pos; gate_grid_bits: pos; norm: RMSNorm"
def requires : List Constructor := table% "activations head_weight: pos; causal_weight: nat = 0; max: nat; tail: nat[3]; checkpoints: nat; row_scalars: nat; merge: none. nat = none
weights pair: nat[3]; last: nat[3]
causal_heads group: pos; max: nat
causal_layer group: pos"
def bits : List Constructor := table% "Probe at: private. taps; weights: fmt = bytes(2); pool: last_token. any_token. any_token mean. after_question.; window: pos = 1; min_hits: int private. = 1;
  threshold: int private.; compare: sum_at_least. mean_at_least. mean_at_most. = sum_at_least; bias: none. private. = none
any_token window: pos = 1; min_hits: int private. = 1
Question length: pos; expect: nat
Classifier prompt_length: pos; expect: nat
Regex ^pattern: text automaton; on: prompt. reply.; control: skipped. read. = skipped
automaton id: nat = -; states: pos
Saturation
Zero
Piece
Judge model: file; max_input: pos; prompt_length: pos; question_length: pos; expect: nat; start_token: any. nat = any
Scored unit_bits: nat; clip: nat; padding: nat; outlier_interval: nat; end_bound: nat; max_temperature: nat; noise: gumbel. = gumbel;
  sum_levels: levels; outlier_levels: levels"
def parameters : List Constructor := table% "protocol commitment: Commitment; work: pos; batching: whole. shared.; keys: keys; judge_key: none. Key = none; shown: shown; linked: none. pos = none
Commitment field: prime128_binary128.; code: reed_solomon.; hash: blake2b.; security: pos; proofs: pos; cards: pos = 8; toy: true. false. = false;
  circuit: search. pos[5] = search
Key name: none. text = none; length: pos; slots: pos; byte_price: usual. pos = usual; circuit: search. pos[5] = search; matrices: usual. pos[_,4] = usual"

def of : Scheme → List Constructor
  | .real => [] | .transformer => formats ++ transformer | .hybrid => formats ++ hybrid | .general => formats ++ general | .bf16 => bf16
def constraints : List Constructor := formats ++ bits
def find (language : List Constructor) (name : String) : Constructor := (language.find? (·.name = name)).getD ⟨name, []⟩
/-- All fields but numerics. In a model with variables, or in a union, used_tokens is written. -/
def model (scheme : Scheme) (family : Bool) : Constructor :=
  ⟨"model", (find (of scheme) "model").fields.tail.map fun f => if family ∧ f.key = "used_tokens" then { f with default := none } else f⟩
def protocol : Constructor := find parameters "protocol"
def automaton : Constructor := find bits "automaton"
def blocks : List Form := ["Attention", "MLP", "MoE", "Mamba2", "TiledMLP"].map .node
def items : List Form := (bits.filter (·.name.front.isUpper)).map (.node ·.name)
/-- Constructors, flags and named values of one language. They can't be bound. -/
def words (language : List Constructor) : List String := "file" :: (if language.any (·.name = "Head") then ["none", "by_layer"] else ["none"]) ++ (language.flatMap fun c =>
  c.name :: c.fields.flatMap fun f => (if f.flag then [f.key] else []) ++ f.forms.flatMap (·.words)).filter (· ∉ ["automaton", "model", "protocol"])
end Catalog

/-! ## Words for messages, and the order of variables -/

def Atom.brief : Atom → String
  | .int n => toString n
  | .real d => s!"{if d.negative then "-" else ""}{d.mantissa}e{d.exponent}"
  | .digest digits => "0x" ++ digits
  | .file digits => s!"file(0x{digits})"
  | .text string => string.quote
  | .word name => name
  | .tap layer => s!"layer[{layer}].input"

namespace Value
def brief : Value → String
  | .atom a => a.brief
  | .node name fields => if name ∈ formatNames then s!"{name}({(Value.node name fields).width})" else name
  | .list items => s!"a list of {items.length}"
  | .byLayer _ => "by_layer(..)"
  | .size v low high _ => s!"{v} (one value from {low} to {high})"
  | .upTo _ high _ => s!"private <= {high}"
  | .secret => "private"
  | .once v _ => v
  | .automaton id _ => s!"pattern {id}"
  | .choice first second => first.brief ++ " | " ++ second.brief
  | .times v .. => s!"{v} layers"

mutual
/-- The uses of variables, each behind those in its own value. -/
def uses : Value → List (String × Value)
  | .node _ fields => usesInFields fields
  | .list items => usesInItems items
  | .choice first second => first.uses ++ second.uses
  | .size v low high step => [(v, .size v low high step)]
  | .once v body => body.uses ++ [(v, .once v body)]
  | .times v low high step layer => layer.uses ++ [(v, .size v low high step)]
  | _ => []
def usesInItems : List Value → List (String × Value)
  | [] => []
  | item :: items => item.uses ++ usesInItems items
def usesInFields : List (String × Value) → List (String × Value)
  | [] => []
  | (_, value) :: fields => value.uses ++ usesInFields fields
end
def variables (value : Value) : List String := (value.uses.map (·.1)).eraseDups

mutual
/-- The blocks in the field layers. -/
def slots : Value → List Value
  | .list items => slotsIn items
  | .choice first second => first.slots ++ second.slots
  | .times _ _ _ _ layer => layer.slots
  | block => [block]
def slotsIn : List Value → List Value
  | [] => []
  | item :: items => item.slots ++ slotsIn items
end
end Value

/-- The distinct blocks, by their first use. -/
def Model.kinds (model : Model) : List Value := model.layers.slots.eraseDups
/-- The variables, by their first use in fields, blocks and layers. -/
def Model.variables (model : Model) : List (String × Value) :=
  ((((model.fields.filter (·.1 ≠ "layers")).map (·.2) ++ model.kinds ++ [model.layers]).flatMap (·.uses))).eraseDups

end KL.Dsl
