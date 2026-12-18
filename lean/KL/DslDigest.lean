-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslDigest.lean: canonical texts, files of numbers and their digests (spec/LANGUAGES.md). -/
import KL.DslCanonical
import KL.Hash
import FaceProof.RoundSeal
namespace KL.Dsl
open FlashProve Quick.Run

/-! ## Reading -/
/-- The spec of texts that hold its models, the line prove and its block of constraints. -/
def readWritten (texts : List String) : Except String Spec := do elaborate (← texts.mapM parse).flatten
def readModel (text : String) : Except String Spec := readWritten [text]
def readBlock (text : String) : Except String Constraints := parse text >>= elaborateBlock
def readBlocks (text : String) : Except String (List Constraints) := if text = "" then .ok [] else do (← parse text).mapM (elaborateBlock [·])
def readProtocol (text : String) : Except String (List (String × Value)) := parse text >>= elaborateProtocol
/-- The files of a spec: its texts, and the files of numbers that they name. -/
structure Files where
  texts : List String
  data : List String := []
/-- **The spec of these files.** -/
def readSpec (files : Files) : Except String Spec := readWritten files.texts
/-- **The two inputs**, as they are written. -/
def readTied (files : Files) (parameters : String) : Except String (Spec × List (String × Value)) := do return (← readSpec files, ← readProtocol parameters)

/-! ## Canonical texts -/
/-- The text of a tree, if it reads as this value. -/
def printedAs {α : Type} [DecidableEq α] (read : String → Except String α) (value : α) (tree : Source) : Except String String := let text := print tree
  if (read text).toOption = some value then .ok text else .error "the canonical form passes a limit of the syntax"
/-- **The canonical text** of a spec: model block, the line prove, block of constraints. -/
def Spec.text (spec : Spec) : Except String String := printedAs readModel spec spec.toSource
def Constraints.text (block : Constraints) : Except String String := printedAs readBlock block [block.toBlock]
def protocolText (fields : List (String × Value)) : Except String String := printedAs readProtocol fields (protocolSource fields)
def Value.fields : Value → List (String × Value) | .node _ fields => fields | _ => []
def Value.set (value : Value) (key : String) (new : Value) : Value := match value with
  | .node name fields => .node name (fields.map fun x => if x.1 = key then (key, new) else x) | other => other
/-- What a commit key names of the parameters: the value Commitment, in one line without its line feed. -/
def commitmentText (parameters : Value) : String := ((parameters.field "commitment").toExpr Catalog.parameters).print
/-- The parameters as one key names them: without other keys, the key's name, roots and links. -/
def atKey (parameters key : Value) : Value :=
  [("keys", .list [key.set "name" (.word "none")]),
    ("shown", .list ((parameters.field "shown").items.filter (· ≠ .word "roots"))), ("linked", .word "none")].foldl (fun value x => value.set x.1 x.2) parameters
def tag : String := "spec 3\n"
/-- Untrusted: the two parts of a key's text. -/
def readParts (text : String) : Except String (Spec × List (String × Value)) := match parted' "\nprotocol P {\n" (text.toList.drop 7) with
  | [spec, rest] => readTied ⟨[.ofList (spec ++ ['\n'])], []⟩ (.ofList ("protocol P {\n".toList ++ rest))
  | _ => .error "a key's text has the line spec 3, the spec and then its parameters, all in the canonical form"
/-- **The text that a key names**: the spec, and the parameters with this one key. -/
def keyText (spec : Spec) (parameters key : Value) : Except String String := do
  let own := (atKey parameters key).fields; let text := tag ++ (← spec.text) ++ (← protocolText own)
  if (readParts text).toOption = some (spec, own) ∧ atKey (.node "protocol" own) (key.set "name" (.word "none")) = .node "protocol" own ∧ own.lookup "keys" = some (.list [key.set "name" (.word "none")])
  then return text else throw "the key's text doesn't read as itself"
/-- **Spec, parameters and key of such a text.** -/
def readKey (text : String) : Except String (Spec × Value × Value) := do
  let (spec, fields) ← readParts text
  let parameters := Value.node "protocol" fields; let key := (parameters.field "keys").entry [0]
  if (keyText spec parameters key).toOption = some text then return (spec, parameters, key) else throw "a key's text is in the canonical form, with one key"

/-! ## Digests -/
/-- What is hashed. -/
def hashed (text : String) : List UInt8 := Compiler.tagged 9 (tag ++ text).toUTF8.toList
def digestOf (text : String) : List UInt8 := L (Hash.blake false (hashed text).toByteArray)
/-- **The digest of the model block.** -/
def Spec.modelDigest (spec : Spec) : Except String (List UInt8) := digestOf <$> spec.modelAlone.text
def Constraints.digest (block : Constraints) : Except String (List UInt8) := digestOf <$> block.text
def protocolDigest (fields : List (String × Value)) : Except String (List UInt8) := digestOf <$> protocolText fields
def hexOf (bytes : List UInt8) : String := .ofList (bytes.flatMap fun x => [(x.toNat / 16).digitChar, (x.toNat % 16).digitChar])
/-- The digest of a file's bytes, as a text names it. -/
def fileDigest (bytes : String) : String := hexOf (L (Hash.blake false (Compiler.tagged 9 bytes.toUTF8.toList).toByteArray))
/-- **The digest of a spec.** -/
def Spec.digest (spec : Spec) : Except String String := (fileDigest <| "spec 3 whole\n" ++ ·) <$> spec.text

/-! ## Files -/
mutual
/-- Integers, strings, arrays and objects in JSON, without spaces, behind what is written. -/
def Value.json : Value → String → String
  | .list items, text => (jsonItems items true (text.push '[')).push ']'
  | .node _ fields, text => (jsonFields fields true (text.push '{')).push '}'
  | .atom (.text s), text => (text.push '"' ++ s).push '"'
  | other, text => text ++ toString other.integer
def jsonItems : List Value → Bool → String → String
  | [], _, text => text
  | item :: items, first, text => jsonItems items false (item.json (if first then text else text.push ','))
def jsonFields : List (String × Value) → Bool → String → String
  | [], _, text => text
  | (key, value) :: fields, first, text => jsonFields fields false (value.json (((if first then text else text.push ',').push '"' ++ key) ++ "\":"))
end
/-- Untrusted: open lists, the number that is being read with its sign, and the string. -/
def readByte (state : List (List Value) × Option Nat × Bool × Option String) (c : Char) : List (List Value) × Option Nat × Bool × Option String := let (stack, digits, minus, word) := state
  let push (x : Value) := match stack with | l :: rest => (x :: l) :: rest | [] => []
  if let some s := word then if c = '"' then (push (.atom (.text s)), none, false, none) else (stack, none, false, s.push c) else if c = '"' then (stack, none, false, some "")
  else if c.isDigit then (stack, some ((10 * digits.getD 0 + (c.toNat - 48)) % 10 ^ 40), minus, none) else if c = '-' then (stack, digits, true, none) else
  let stack := digits.elim stack fun n => push (.int (if minus then -n else n))
  (match c, stack with | '[', _ | '{', _ => ([] :: stack).take 10 | ']', l :: m :: rest | '}', l :: m :: rest => (.list l.reverse :: m) :: rest | _, _ => stack, none, false, none)
def paired : List Value → List (String × Value) | .atom (.text key) :: value :: rest => (key, value) :: paired rest | _ => []
def Value.nests : Nat → Value → Bool | n + 1, .list items => items.all (nests n) | _, x => !x matches .list _
/-- A key is a path, perhaps with [] behind it; strings have small letters, digits and the signs of formats. -/
def spelt (entry : String × Value) : Bool := let path := if entry.1.endsWith "[]" then entry.1.toList.dropLast.dropLast else entry.1.toList
  path.all (fun c => c.isAlphanum || c = '_' || c = '.') && entry.2.parts.all fun | .atom (.text s) => s ≠ "" && s.all fun c => c.isLower || c.isDigit || c ∈ "_(), -".toList | _ => true
/-- **What a file holds**: an array of integers of at most 40 digits, at most 8 deep; or an object with rising keys, whose values may also be integers or have strings. -/
def readData (bytes : String) : Option Value := match (bytes.foldl readByte ([[]], none, false, none)).1 with
  | [[.list items]] => let fields := paired items
    let value : Value := if bytes.startsWith "{" then .node "constants" fields else .list items
    if value.json "" = bytes ∧ (if bytes.startsWith "{" then (fields.map (·.1)).IsChain (· < ·) ∧ fields.all fun x => x.2.nests 8 && spelt x else value.nests 8 ∧ ¬bytes.contains '"') then some value else none
  | _ => none
def readFile (bytes : String) : Value := (readData bytes).getD (.atom (.text bytes))
/-- A string in the file of constants: private, a format or a word. -/
def worded : Value → Value := Value.rewrite fun
  | .atom (.text s) => let format (name : String) (keys : List String) (n : List Int) : Value := if s = s!"{name}({", ".intercalate (n.map toString)})" then .node name (keys.zip (n.map .int)) else .word s
    if s = "private" then .secret else match (s.splitOn "(").map (·.replace ")" "" |>.splitOn ", ") with
    | [[name], [a]] => format name ["width"] [a.toInt?.getD 0]
    | [[name], [a, b]] => format name ["low", "high"] [a.toInt?.getD 0, b.toInt?.getD 0]
    | _ => .word s
  | other => other
/-- The entries of a file of constants under their paths, by layer if the key ends in []; and a mark for each start of a path. -/
def entries (digits : String) : Value → List (String × Value)
  | .node _ fields => fields.flatMap fun (key, value) => let path := key.replace "[]" ""; let steps := path.splitOn "."
    (s!"{digits}/{path}", if key.endsWith "[]" then .byLayer (worded value) else worded value) :: (List.range steps.length).map fun k => (s!"{digits}/{".".intercalate (steps.take (k + 1))}?", .word "true")
  | _ => []
def readOne (bytes : String) : List (String × Value) := let digits := fileDigest bytes; let value := readFile bytes
  ((digits, value) :: entries digits value).filter (base ·.1 = digits)
/-- **The files by their digests**, and the entries of files of constants. Other files than arrays and objects are strings. -/
def readFiles (data : List String) : List (String × Value) := data.flatMap readOne

/-! ## Proofs -/
theorem digestOf_eq (text : String) : digestOf text = (Compiler.hash (hashed text)).evaluate blake2b := by
  rw [digestOf, Hash.blake_eq, L_toByteArray]; rfl

theorem hashed_injective {a b : String} (same : hashed a = hashed b) : a = b := by
  have list (x : ByteArray) : x.toList = L x := by
    have k i r : ByteArray.toList.loop x i r = r.reverse ++ (L x).drop i := by
      fun_induction ByteArray.toList.loop x i r with
      | case1 i r h ih => rw [ih, List.drop_eq_getElem_cons (i := i) (by rwa [L_length]), get!_eq, List.getD_eq_getElem _ _ (by rwa [L_length])]; simp
      | case2 i r h => rw [List.drop_of_length_le (by rw [L_length]; omega), List.append_nil]
    exact k 0 []
  have := Compiler.tagged_inj (by omega) same
  rw [list, list] at this
  exact (String.append_right_inj _).1 (String.toByteArray_inj.1 (L_inj this))

theorem bind_ok {α β : Type} {a : Except String α} {f : α → Except String β} {y} (h : a >>= f = .ok y) : ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a with
  | error => cases h
  | ok x => exact ⟨x, rfl, h⟩

theorem ok_of {α : Type} {a : Except String α} {x} (h : a.toOption = some x) : a = .ok x := by revert h; cases a <;> simp [Except.toOption]
theorem read_printedAs {α : Type} [DecidableEq α] {read : String → Except String α} {value tree text} (h : printedAs read value tree = .ok text) : read text = .ok value := by
  unfold printedAs at h; dsimp only at h; split at h <;> cases h; exact ok_of ‹_›
/-- **The canonical text reads as the spec.** -/
theorem Spec.read_text {spec : Spec} {text : String} (h : spec.text = .ok text) : readModel text = .ok spec := read_printedAs h
theorem Constraints.read_text {block : Constraints} {text : String} (h : block.text = .ok text) : readBlock text = .ok block := read_printedAs h
theorem read_protocolText {fields} {text : String} (h : protocolText fields = .ok text) : readProtocol text = .ok fields := read_printedAs h

theorem Value.set_set (value : Value) (key new) : (value.set key new).set key new = value.set key new := by
  cases value <;> simp only [set, List.map_map]; congr 2; funext x; dsimp only [Function.comp]; split <;> simp [*]
theorem keyText_readKey {text spec parameters key} (h : readKey text = .ok (spec, parameters, key)) : keyText spec parameters key = .ok text := by
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok h; dsimp only at h; split at h <;> cases h; exact ok_of ‹_›
/-- **A key's text reads as its spec**, with the parameters at this key. -/
theorem readKey_keyText {text spec parameters key} (h : keyText spec parameters key = .ok text) :
    readKey text = .ok (spec, .node "protocol" (atKey parameters key).fields, key.set "name" (.word "none")) := by
  obtain ⟨a, x, h⟩ := bind_ok h; obtain ⟨b, y, h⟩ := bind_ok h; dsimp only at h; split at h <;> cases h
  rename_i k _; generalize (atKey parameters key).fields = own at *
  have e : ((Value.node "protocol" own).field "keys").entry [0] = key.set "name" (.word "none") := by simp [Value.field, k.2.2, Value.entry]
  have z : keyText spec (.node "protocol" own) (key.set "name" (.word "none")) = .ok (tag ++ a ++ b) := by
    unfold keyText; rw [k.2.1, Value.set_set]; simp only [Value.fields, x, y, bind, Except.bind, if_pos k]; rfl
  unfold readKey; rw [ok_of k.1]; simp only [bind, Except.bind, e, z, Except.toOption, if_true]; rfl
theorem keyText_one {text spec spec' parameters parameters' key key'} (a : keyText spec parameters key = .ok text) (b : keyText spec' parameters' key' = .ok text) : spec = spec' :=
  (Prod.mk.inj (Except.ok.inj ((readKey_keyText a).symm.trans (readKey_keyText b)))).1

/-- The two texts are hashed as different strings with one value. -/
def Collide (first second : String) : Prop := hashed first ≠ hashed second ∧ digestOf first = digestOf second

theorem same_or_collide {first second : String} (same : digestOf first = digestOf second) : first = second ∨ Collide first second :=
  (em (hashed first = hashed second)).imp hashed_injective fun other => ⟨other, same⟩

theorem map_ok {a : Except String String} {digest} (h : digestOf <$> a = .ok digest) : ∃ text, a = .ok text ∧ digestOf text = digest := by
  cases a with
  | error => cases h
  | ok text => exact ⟨text, rfl, Except.ok.inj h⟩

theorem names_one {α : Type} {read : String → Except String α} {a b : α} {s t : Except String String} {digest} (first : digestOf <$> s = .ok digest) (second : digestOf <$> t = .ok digest)
    (x : ∀ {text}, s = .ok text → read text = .ok a) (y : ∀ {text}, t = .ok text → read text = .ok b) : a = b ∨ ∃ x y, s = .ok x ∧ t = .ok y ∧ Collide x y := by
  obtain ⟨u, hu, rfl⟩ := map_ok first
  obtain ⟨v, hv, same⟩ := map_ok second
  refine (same_or_collide same.symm).imp ?_ fun collide => ⟨u, v, hu, hv, collide⟩
  rintro rfl; exact Except.ok.inj ((x hu).symm.trans (y hv))
/-- **A digest names one model block**, unless the two canonical texts are a collision of BLAKE2b. -/
theorem Spec.modelDigest_names {a b : Spec} {digest} (first : a.modelDigest = .ok digest) (second : b.modelDigest = .ok digest) :
    a.modelAlone = b.modelAlone ∨ ∃ x y, a.modelAlone.text = .ok x ∧ b.modelAlone.text = .ok y ∧ Collide x y := names_one first second read_text read_text
/-- **A digest names one block of constraints**, unless the two canonical texts are a collision. -/
theorem Constraints.digest_names {a b : Constraints} {digest} (first : a.digest = .ok digest) (second : b.digest = .ok digest) :
    a = b ∨ ∃ x y, a.text = .ok x ∧ b.text = .ok y ∧ Collide x y := names_one first second read_text read_text
theorem protocolDigest_names {a b} {digest} (first : protocolDigest a = .ok digest) (second : protocolDigest b = .ok digest) :
    a = b ∨ ∃ x y, protocolText a = .ok x ∧ protocolText b = .ok y ∧ Collide x y := names_one first second read_protocolText read_protocolText
/-- Two files with one digest. -/
def FilesCollide (first second : String) : Prop := first ≠ second ∧ fileDigest first = fileDigest second
/-- **A digest names one spec**, short of a collision. -/
theorem Spec.digest_names {a b : Spec} {digest} (first : a.digest = .ok digest) (second : b.digest = .ok digest) :
    a = b ∨ ∃ x y, a.text = .ok x ∧ b.text = .ok y ∧ FilesCollide ("spec 3 whole\n" ++ x) ("spec 3 whole\n" ++ y) := by
  unfold Spec.digest at first second
  cases x : a.text <;> rw [x] at first; · cases first
  cases y : b.text <;> rw [y] at second; · cases second
  rename_i s t; by_cases e : s = t
  · subst e; exact .inl (Except.ok.inj ((read_text x).symm.trans (read_text y)))
  · exact .inr ⟨_, _, rfl, rfl, fun k => e ((String.append_right_inj _).1 k), (Except.ok.inj first).trans (Except.ok.inj second).symm⟩

theorem json_readData {bytes value} (h : readData bytes = some value) : value.json "" = bytes := by
  unfold readData at h; split at h; swap; · cases h
  obtain ⟨k, e⟩ := Option.ite_none_right_eq_some.1 h; exact Option.some.inj e ▸ k.1
section
attribute [local irreducible] fileDigest readFile entries base
theorem base_of {bytes key x} (h : (readOne bytes).lookup key = some x) : base key = fileDigest bytes := by
  obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 h
  simpa using (List.mem_filter.1 (show (key, x) ∈ readOne bytes by rw [e]; simp)).2
theorem lookup_readFiles {data key x} (h : (readFiles data).lookup key = some x) : ∃ bytes ∈ data, (readOne bytes).lookup key = some x := by
  induction data with
  | nil => cases h
  | cons b l ih =>
    rw [readFiles, List.flatMap_cons, List.lookup_append] at h
    cases e : (readOne b).lookup key <;> rw [e] at h
    · obtain ⟨s, m, k⟩ := ih h; exact ⟨s, .tail _ m, k⟩
    · cases h; exact ⟨b, .head _, e⟩
theorem lookup_some {data bytes key} (m : bytes ∈ data) (h : ((readOne bytes).lookup key).isSome) : ((readFiles data).lookup key).isSome := by
  induction m with
  | head => rw [readFiles, List.flatMap_cons, List.lookup_append]; simp [h]
  | tail _ _ ih => rw [readFiles, List.flatMap_cons, List.lookup_append, Option.isSome_or, ← readFiles, ih, Bool.or_true]
theorem base_base (key) : base (base key) = base key := by unfold base; rw [String.toList_ofList, List.takeWhile_idem]
/-- Two sets of files that have a digest agree on it and on its entries, short of a collision. -/
theorem lookup_alike {data data' key} (a : ((readFiles data).lookup (base key)).isSome) (b : ((readFiles data').lookup (base key)).isSome) (apart : ∀ s ∈ data, ∀ t ∈ data', ¬FilesCollide s t) :
    (readFiles data).lookup key = (readFiles data').lookup key := by
  have one {data data' x} (b : ((readFiles data').lookup (base key)).isSome) (apart : ∀ s ∈ data, ∀ t ∈ data', ¬FilesCollide s t) (h : (readFiles data).lookup key = some x) : (readFiles data').lookup key = some x := by
    obtain ⟨s, m, k⟩ := lookup_readFiles h
    have same t (m' : t ∈ data') (e : base key = fileDigest t) : s = t := by_contra fun no => apart s m t m' ⟨no, (base_of k).symm.trans e⟩
    obtain ⟨_, y⟩ := Option.isSome_iff_exists.1 b; obtain ⟨t, m', y⟩ := lookup_readFiles y
    obtain rfl := same t m' ((base_base key).symm.trans (base_of y))
    obtain ⟨_, z⟩ := Option.isSome_iff_exists.1 (lookup_some m' (by rw [k]; rfl)); obtain ⟨t, m', y⟩ := lookup_readFiles z
    obtain rfl := same t m' (base_of y); rw [z, ← y, k]
  cases x : (readFiles data).lookup key; swap; · exact (one b apart x).symm
  cases y : (readFiles data').lookup key; · rfl
  exact x.symm.trans (one a (fun s m t m' k => apart t m' s m ⟨k.1.symm, k.2.symm⟩) y)
end

namespace Value
mutual
theorem rewrite_congr {f g : Value → Value} (other : ∀ x, ¬(x matches .atom _) → f x = g x) : (value : Value) → (∀ a, .atom a ∈ value.parts → f (.atom a) = g (.atom a)) → value.rewrite f = value.rewrite g
  | .atom a, h => h a (.head _)
  | .node _ fields, h => by rw [rewrite, rewrite, rewriteFields_congr other fields fun a m => h a (.tail _ m)]; exact other _ nofun
  | .list items, h => by rw [rewrite, rewrite, rewriteItems_congr other items fun a m => h a (.tail _ m)]; exact other _ nofun
  | .choice x y, h => by
    rw [rewrite, rewrite, rewrite_congr other x fun a m => h a (.tail _ (List.mem_append_left _ m)), rewrite_congr other y fun a m => h a (.tail _ (List.mem_append_right _ m))]; exact other _ nofun
  | .times _ _ _ _ x, h | .byLayer x, h | .once _ x, h => by rw [rewrite, rewrite, rewrite_congr other x fun a m => h a (.tail _ m)]; exact other _ nofun
  | .size .., _ | .upTo .., _ | .secret, _ | .automaton .., _ => other _ nofun
theorem rewriteItems_congr {f g : Value → Value} (other : ∀ x, ¬(x matches .atom _) → f x = g x) : (items : List Value) → (∀ a, .atom a ∈ partsOfItems items → f (.atom a) = g (.atom a)) → rewriteItems f items = rewriteItems g items
  | [], _ => rfl
  | x :: items, h => by rw [rewriteItems, rewriteItems, rewrite_congr other x fun a m => h a (List.mem_append_left _ m), rewriteItems_congr other items fun a m => h a (List.mem_append_right _ m)]
theorem rewriteFields_congr {f g : Value → Value} (other : ∀ x, ¬(x matches .atom _) → f x = g x) : (fields : List (String × Value)) → (∀ a, .atom a ∈ partsOfFields fields → f (.atom a) = g (.atom a)) → rewriteFields f fields = rewriteFields g fields
  | [], _ => rfl
  | (_, x) :: fields, h => by rw [rewriteFields, rewriteFields, rewrite_congr other x fun a m => h a (List.mem_append_left _ m), rewriteFields_congr other fields fun a m => h a (List.mem_append_right _ m)]
end
variable {a b : List (String × Value)}
theorem filled_congr (value : Value) (h : ∀ d, .atom (.file d) ∈ value.parts → a.lookup d = b.lookup d) : value.filled a = value.filled b :=
  rewrite_congr (fun x k => by cases x <;> first | rfl | exact absurd rfl k) value fun x m => by cases x <;> first | rfl | exact congrArg (Option.getD · _) (h _ m)
theorem parts_item {x y : Value} : {items : List Value} → x ∈ items → y ∈ x.parts → y ∈ partsOfItems items
  | _ :: _, .head _, k => List.mem_append_left _ k
  | _ :: _, .tail _ m, k => List.mem_append_right _ (parts_item m k)
theorem parts_field {x : String × Value} {y : Value} : {fields : List (String × Value)} → x ∈ fields → y ∈ x.2.parts → y ∈ partsOfFields fields
  | _ :: _, .head _, k => List.mem_append_left _ k
  | (_, _) :: _, .tail _ m, k => List.mem_append_right _ (parts_field m k)
theorem stacked_congr : (value : Value) → (∀ d, .atom (.file d) ∈ value.parts → a.lookup d = b.lookup d) → value.stacked a = value.stacked b
  | .list layers, h => congrArg Value.list (List.ext_getElem (by simp) fun i u _ => by
      rw [List.getElem_mapIdx, List.getElem_mapIdx]
      exact rewrite_congr (fun x k => by rcases x with _ | _ | _ | ⟨x⟩ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact absurd rfl k | (cases x <;> rfl)) _
        fun x m => by dsimp only; rw [filled_congr _ fun d e => by cases List.mem_singleton.1 e; exact h d (.tail _ (parts_item (List.getElem_mem _) m))])
  | .choice x y, h => by rw [stacked, stacked, stacked_congr x fun a m => h a (.tail _ (List.mem_append_left _ m)), stacked_congr y fun a m => h a (.tail _ (List.mem_append_right _ m))]
  | .atom _, h | .node .., h | .byLayer _, h | .size .., h | .upTo .., h | .secret, h | .once .., h | .automaton .., h | .times .., h => filled_congr _ h
end Value
/-- **What the semantics read depends on the named files alone.** -/
theorem Spec.filled_congr {spec : Spec} {a b : List (String × Value)} (h : ∀ d, base d ∈ spec.files → a.lookup d = b.lookup d) : spec.filled a = spec.filled b := by
  have named {x : Value} {d} (e : .atom (.file d) ∈ x.parts) : base d ∈ x.files := List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, e, rfl⟩)
  unfold filled; congr 1; swap
  · exact List.map_congr_left fun block m => by rw [Value.filled_congr _ fun d e => h d (List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨block, m, named e⟩)))]
  refine List.map_congr_left fun family m => ?_
  have k (x) (y : x ∈ (spec.proves.elim family family.variant).fields) (d) (e : .atom (.file d) ∈ x.2.parts) : a.lookup d = b.lookup d :=
    h d (List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨family, m, named (.tail _ (Value.parts_field y e))⟩)))
  unfold Model.filled; dsimp only; congr 1; refine List.map_congr_left fun x y => ?_
  rw [Value.stacked_congr _ (k x (List.mem_filter.1 y).1), Value.filled_congr _ (k x (List.mem_filter.1 y).1)]
theorem Spec.filled_alike {spec : Spec} {data data'} (a : ∀ d ∈ spec.files, ((readFiles data).lookup d).isSome) (b : ∀ d ∈ spec.files, ((readFiles data').lookup d).isSome)
    (apart : ∀ s ∈ data, ∀ t ∈ data', ¬FilesCollide s t) : spec.filled (readFiles data) = spec.filled (readFiles data') := filled_congr fun _ m => lookup_alike (a _ m) (b _ m) apart

end KL.Dsl
