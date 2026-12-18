-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalFiles.lean: typed values, read from a JSON text and the files of numbers that it names. Untrusted. -/
import KL.EvalKit
namespace KL.Eval
open Lean (Json)
/-- A tensor in a file: entries of so many bytes, the lowest first, signed or not, with the last axis running fastest. -/
structure Filed where
  data : ByteArray
  (bytes first : ℕ)
  signed : Bool
  shape : List ℕ
def Filed.wide (t : Filed) (a : ℕ) : ℤ := let x := (List.range t.bytes).foldr (fun k s => s * 256 + (t.data.get! (a + k)).toNat) 0
  if t.signed ∧ 2 ^ (8 * t.bytes - 1) ≤ x then x - 2 ^ (8 * t.bytes) else x
/-- Of one axis, on a copy that no other thread counts. Entries past its end are 0. -/
def Filed.row (t : Filed) : Vec ℤ := let n := t.shape.headD 0; let d := t.data.extract t.first (t.first + t.bytes * n); let t := { t with data := d }
  match t.bytes, t.signed with
  | 1, true => ⟨n, fun c => if c < n then (d.get! c).toInt8.toInt else 0⟩
  | 2, true => ⟨n, fun c => if c < n then ((d.get! (2 * c)).toUInt16 ||| (d.get! (2 * c + 1)).toUInt16 <<< 8).toInt16.toInt else 0⟩
  | 2, false => ⟨n, fun c => if c < n then ((d.get! (2 * c)).toUInt16 ||| (d.get! (2 * c + 1)).toUInt16 <<< 8).toNat else 0⟩
  | 4, true => ⟨n, fun c => let x (k : ℕ) := (d.get! (4 * c + k)).toUInt32; if c < n then (x 0 ||| x 1 <<< 8 ||| x 2 <<< 16 ||| x 3 <<< 24).toInt32.toInt else 0⟩
  | b, _ => ⟨n, fun c => if c < n then t.wide (b * c) else 0⟩
def Filed.part (t : Filed) (i : ℕ) : Filed := { t with first := t.first + t.bytes * t.shape.tail.prod * i, shape := t.shape.tail }
abbrev Store := Std.HashMap String ByteArray
/-- {"file", "first", "type": "i1" | "u2" | .., "shape"} -/
def Store.filed (s : Store) (j : Json) : Except String Filed := do
  let name ← j.getObjValAs? String "file"; let type ← j.getObjValAs? String "type"; let shape ← j.getObjValAs? (List ℕ) "shape"; let first ← j.getObjValAs? ℕ "first"
  let some data := s[name]? | throw s!"no file {name}"
  let some bytes := (type.drop 1).toNat? | throw s!"type {type}"
  if data.size < first + bytes * shape.prod then throw s!"{name} is too short"
  pure ⟨data, bytes, first, type.startsWith "i", shape⟩
class Load (α : Type) where
  load : Store → Json → Except String α
  /-- What stands past the end of a tensor. -/
  blank : α
  /-- How a tensor of such entries is read from a file, and its number of axes. -/
  filed : Option (ℕ × (Filed → Vec α)) := none
open Load
def within {α} (name : String) (x : Except String α) : Except String α := x.mapError (name ++ "." ++ ·)
def field {α} [Load α] (s : Store) (j : Json) (name : String) : Except String α := j.getObjVal? name >>= fun x => within name (load s x)
def only (j : Json) (names : List String) : Except String Unit := do
  if j matches .str _ then return
  for (key, _) in (← j.getObj?).toList do unless key ∈ "is" :: "layers" :: "depth" :: names do throw s!"{key}: no such field"
def mapped {α} (f : ℤ → α) (t : Filed) : Vec α := let r := t.row; ⟨r.size, fun c => f (r c)⟩
/-- A 16-bit word as a number of bf16. Exponent 255 (infinity, NaN) is read as a finite number. -/
@[noinline] def words : Array ℚ := .ofFn (n := 65536) fun w => let e := w.val / 128 % 256; let m := w.val % 128
  (if w.val < 32768 then 1 else -1) * (if e = 0 then m else 128 + m : ℕ) * 2 ^ ((max e 1 : ℕ) - 134 : ℤ)
instance : Load ℤ := ⟨fun _ j => j.getInt?, 0, some (1, Filed.row)⟩
instance : Load ℕ := ⟨fun _ j => j.getNat?, 0, some (1, mapped Int.toNat)⟩
instance : Load Bool := ⟨fun _ j => j.getBool?, false, some (1, mapped (· ≠ 0))⟩
/-- An integer, or "a/b". In files, words of bf16. -/
instance : Load ℚ := ⟨fun _ j => match j with
  | .str x => match (x.splitOn "/").mapM String.toInt? with | some [a, b] => pure (a / b) | _ => throw s!"no fraction: {x}"
  | _ => (fun x : ℤ => (x : ℚ)) <$> j.getInt?, 0, some (1, fun t => let n := t.shape.headD 0; let d := t.data; let a := t.first
    if t.bytes = 2 then ⟨n, fun c => if c < n then words.getD ((d.get! (a + 2 * c)).toNat + 256 * (d.get! (a + 2 * c + 1)).toNat) 0 else 0⟩ else mapped (words.getD ·.toNat 0) t)⟩
instance : Load String := ⟨fun _ j => j.getStr?, "", none⟩
instance : Load Unit := ⟨fun _ _ => pure (), (), none⟩
variable {α β : Type} [Load α] [Load β]
instance : Load (Option α) := ⟨fun s j => if j.isNull then pure none else some <$> load s j, none, none⟩
instance : Load (α × β) := ⟨fun s j => match j with | .arr #[a, b] => Prod.mk <$> load s a <*> load s b | _ => throw "no pair", (blank, blank), none⟩
instance : Load (Vec α) where
  load s j := match j, filed (α := α) with
    | .arr a, _ => do let a ← a.mapIdxM fun i x => within (toString i) (load s x); pure ⟨a.size, (a.getD · blank)⟩
    | _, some (n, read) => do let t ← s.filed j; if t.shape.length = n then pure (read t) else throw s!"{n} axes are due"
    | _, none => throw "no array"
  blank := ⟨0, fun _ => blank⟩
  filed := (filed (α := α)).map fun (n, read) => (n + 1, fun t => let m := t.shape.headD 0; ⟨m, fun i => if i < m then read (t.part i) else ⟨0, fun _ => blank⟩⟩)
instance : Load (Array α) := ⟨fun s j => do let v : Vec α ← load s j; pure (.ofFn (n := v.size) (v ·)), #[], none⟩
instance : Load (List α) := ⟨fun s j => Array.toList <$> load s j, [], none⟩
instance : Load (ℕ → α) := ⟨fun s j => Vec.get <$> load s j, fun _ => blank, none⟩

open Lean Elab Command Meta in
/-- A structure is an object. A value of another type names its constructor, as "is" or, without fields, alone. -/
elab "loadable " types:ident+ : command => do
  for type in types do
    let info ← getConstInfoInduct (← liftCoreM (realizeGlobalConstNoOverload type))
    let mut body ← `(throw s!"no such kind: {kind}"); let mut blank ← `(default)
    for c in info.ctors.reverse do
      let names ← liftTermElabM (forallTelescope (← getConstInfoCtor c).type fun xs _ => xs.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes)
      let names := names.mapIdx fun i x => if names.count x = 1 then x else .mkSimple s!"{x}{i}"
      let mut made ← `(only j $(quote (names.toList.map toString)) *> pure @$(mkIdent c)); blank ← `(@$(mkIdent c))
      for x in names do
        made ← `($made <*> field s j $(quote x.toString)); blank ← `($blank Load.blank)
      body ← if info.ctors.length = 1 then pure made else `(if kind = $(quote c.getString!) then $made else $body)
    elabCommand (← `(instance : Load $type := ⟨fun s j => let kind := (j.getStr? <|> j.getObjValAs? String "is").toOption.getD ""; $body, $blank, none⟩))

partial def named : Json → List String
  | .arr a => a.toList.flatMap named
  | j@(.obj o) => match j.getObjValAs? String "file" with | .ok x => [x] | _ => o.toList.flatMap (named ·.2)
  | _ => []
/-- The text, and the files beside it. -/
def readJson (path : System.FilePath) : IO (Store × Json) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path)); let mut s : Store := {}
  for name in (named j).eraseDups do s := s.insert name (← IO.FS.readBinFile (path.parent.getD "." / name))
  return (s, j)
end KL.Eval
