-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Blake2b
import Statements.Compiler
import Statements.Specs
set_option autoImplicit false
open KL
open KL.Dsl (Value)
namespace Statements

/-! **File digests.** A _data file_ is a string. Its _file digest_ is the hash with tag $9$ (`hash`, `tagged`) of its bytes under BLAKE2b (`blake2bHash`), in $64$ hexadecimal digits. -/
noncomputable def fileDigest (file : String) : String :=
  let bytes := (hash (tagged 9 file.toUTF8.toList)).evaluate blake2bHash
  let digits (x : UInt8) :=
    [(x.toNat / 16).digitChar, (x.toNat % 16).digitChar]
  .ofList (bytes.flatMap digits)

/-! **Class expressions encoded by data files.** The _JSON form_ of a class expression (`KL.Dsl.Value`) writes lists, constructors, strings and integers as arrays, objects, strings and numbers of JSON, without spaces or escapes. The name of a constructor is left out.
_Plain data_ are integers, strings without a quotation mark, and lists of plain data.
A data file _encodes_ itself, as a string. It also encodes each class expression whose JSON form it is, provided that the expression is a list of plain data, or a constructor `constants` whose field names and fields are plain data. -/
def jsonText : Value → String
  | .list items =>
    "[" ++ ",".intercalate (items.attach.map fun ⟨x, _⟩ => jsonText x) ++ "]"
  | .node _ fields => "{" ++ ",".intercalate (fields.attach.map
      fun ⟨(name, x), _⟩ => "\"" ++ name ++ "\":" ++ jsonText x) ++ "}"
  | .atom (.text s) => "\"" ++ s ++ "\""
  | other => toString other.integer
decreasing_by
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp at *; omega
def IsData (v : Value) : Prop := ∀ x ∈ v.parts, match x with
  | .int _ | .list _ => True
  | .atom (.text s) => '"' ∉ s.toList
  | _ => False
def FileHolds (file : String) (v : Value) : Prop :=
  v = .atom (.text file) ∨ jsonText v = file ∧ match v with
    | .list _ => IsData v
    | .node "constants" fields =>
      ∀ name x, (name, x) ∈ fields →
        IsData (.atom (.text name)) ∧ IsData x
    | _ => False

/-! **Entries of a constants file.** In a constants entry, strings are read as follows. The string `private` is the placeholder `private`. For integers $a$ and $b$ in plain decimal form, $f(a)$ is a format with a width, and $f(a, b)$ is a format with bounds. Other strings are keywords.
Take a digest $d$ and a constructor. The _field path_ of a field is its name without `[]`. Each field gives a _constants entry_, whose name is $d$, a slash and the field path. If the field's name ends in `[]`, the entry is a per-layer list. Each initial segment of the field path, up to a dot or its end, gives a further constants entry, whose name has a question mark appended and which holds the keyword `true`. -/
def wordedAtom : Value → Value
  | .atom (.text s) =>
    let format (name : String) (keys : List String) (n : List ℤ) : Value :=
      if s = s!"{name}({", ".intercalate (n.map toString)})"
      then .node name (keys.zip (n.map .int)) else .word s
    if s = "private" then .secret else
    match (s.splitOn "(").map (·.replace ")" "" |>.splitOn ", ") with
    | [[name], [a]] => format name ["width"] [a.toInt?.getD 0]
    | [[name], [a, b]] =>
      format name ["low", "high"] [a.toInt?.getD 0, b.toInt?.getD 0]
    | _ => .word s
  | other => other
def worded : Value → Value := Value.rewrite wordedAtom
def entries (d : String) : Value → List (String × Value)
  | .node _ fields =>
    let ofField : String × Value → List (String × Value)
      | (name, x) =>
        let path := name.replace "[]" ""
        let steps := path.splitOn "."
        let mark (k : ℕ) : String × Value :=
          (s!"{d}/{".".intercalate (steps.take (k + 1))}?", .word "true")
        (s!"{d}/{path}",
          if name.endsWith "[]" then .byLayer (worded x) else worded x) ::
        (List.range steps.length).map mark
    fields.flatMap ofField
  | _ => []

/-! **File references with their field paths.** This is the list of the file references in a class expression, each with the _field path_ of the place where it occurs. A field path consists of the name of the outermost constructor and the names of the fields down to that place, with dots between. It is empty outside constructors. A constructor `optional` with two fields, the first a file reference, adds nothing to the field path, and the field path of this first field has a question mark appended. -/
mutual
def namesAt (path : String) : Value → List (String × String)
  | .atom (.file name) => [(name, path)]
  | .node "optional" [(_, .atom (.file mark)), (_, x)] =>
    (mark, path ++ "?") :: namesAt path x
  | .node name fields => namesInFields (if path = "" then name else path) fields
  | .list items => namesInItems path items
  | .choice x y => namesAt path x ++ namesAt path y
  | .byLayer x | .once _ x | .times _ _ _ _ x => namesAt path x
  | _ => []
def namesInItems (path : String) : List Value → List (String × String)
  | [] => []
  | x :: rest => namesAt path x ++ namesInItems path rest
def namesInFields (path : String) :
    List (String × Value) → List (String × String)
  | [] => []
  | (name, x) :: rest =>
    namesAt (path ++ "." ++ name) x ++ namesInFields path rest
end

/-! **Model classes with their data files.** A model class (`Spec`) _has its file contents from_ a list of data files if the following holds.

Each data file encodes some class expression (`FileHolds`). The file contents are these expressions, each named by the digest of its data file (`fileDigest`) and followed by its constants entries (`entries`). Under equal names, the first expression counts.
Consider each file reference (`namesAt`) in the fields of model blocks and model variants, also in the judge class definitions. Either it has no slash and names a list or a constructor in the file contents, or it consists of the digest in the field `constants`, a slash and its field path.
A tokenizer is the keyword `none`, or a file reference that names a string in the file contents. -/
def Spec.HasFiles (s : Spec) (files : List String) : Prop :=
  (∃ values, List.Forall₂ FileHolds files values ∧
    s.contents = (files.zip values).flatMap fun (file, x) =>
      (fileDigest file, x) :: entries (fileDigest file) x) ∧
  (∀ t, t = s.toSpec ∨ (∃ d, (d, t) ∈ s.models) → ∀ m ∈ t.families,
    ∀ key x, (key, x) ∈ m.fields ++ m.variants.flatten →
    ∀ name path, (name, path) ∈ namesAt "" x →
      ('/' ∉ name.toList ∧
        s.contents.lookup name matches some (.list _) | some (.node ..)) ∨
      ∃ d, m.field "constants" = .atom (.file d) ∧ name = d ++ "/" ++ path) ∧
  ∀ b ∈ s.blocks, b.tokenizer = .word "none" ∨ ∃ d file,
    b.tokenizer = .atom (.file d) ∧
      s.contents.lookup d = some (.atom (.text file))

/-! **Regular model classes.** A model class is _regular_ if the following holds.

It has at most one constraint block (`KL.Dsl.Constraints`). The constraint declarations of this block are constructors with different names, none of which is `flag`. The revealed names differ, and each names a constraint declaration, or is `flag` if there is a flag formula. Each declaration `Scored` is the written form of a decoding rule (`KL.Eval.Constraint.written`).
Each declaration `Judge` is read as a judge model (`KL.Dsl.Judge`), and its four numbers are written as nonnegative integers.
A variable that counts layers differs from each variable with bounds and each variable with a body in the fields of its model block. -/
def Spec.IsRegular (s : Spec) : Prop :=
  (s.blocks.length ≤ 1 ∧ ∀ b ∈ s.blocks,
    let names := b.items.map fun (name, _) => name
    ("flag" :: names).Nodup ∧ b.reveal.Nodup ∧
    (∀ x ∈ b.reveal, x ∈ names ∨ x = "flag" ∧ b.flag.isSome) ∧
    ∀ x ∈ b.items, let (_, item) := x
      (item matches .node ..) ∧
      (item.isNode "Scored" → ∃ D : Eval.Scored, D.written = item)) ∧
  (∀ b ∈ s.blocks, ∀ x ∈ b.items, let (_, item) := x
    item.isNode "Judge" → (item.field "model" matches .atom (.file _)) ∧
    ∀ key ∈ ["max_input", "prompt_length", "question_length", "expect"],
      item.field key matches .int (.ofNat _)) ∧
  ∀ m ∈ s.families,
    let names (f : Value → Option String) := m.value.parts.filterMap f
    ∀ v ∈ names fun | .times v .. => v | _ => none,
      v ∉ names fun | .size v .. | .once v _ => v | _ => none

end Statements
