-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Parse.lean: the text of schedules, read and written. Untrusted: nothing rests on what it gives. -/
import KL.Guard
namespace KL.Parse
open scoped NNRat

/-- Values that were read lately, by a hash of their text, with the text's start and length. -/
structure Seen (α : Type) where
  spans : Array ℕ := #[]
  vals : Array α := #[]
/-- Ends of lists of factors, by the first factor's number and the number of the rest. -/
structure Ends where
  keys : Array ℕ := #[]
  ids : Array ℕ := #[]
  lists : Array (List Factor) := #[]
  count : ℕ := 0
structure Tabs where
  ends : Ends := {}
  affs : Seen (List Aff) := {}
  vars : Seen (List Var) := {}
  one : Seen Aff := {}
  var : Seen Var := {}
  subs : Seen (List (Var × Aff)) := {}
  factors : Array Factor := #[]
  terms : Array Term := #[]
  claims : Array Claim := #[]
  tables : Array Table := #[]
  laws : Array Law := #[]
structure St where
  a : ByteArray
  pos : USize := 0
  t : Tabs := {}
abbrev P := EStateM String St
@[inline] def byte (a : @& ByteArray) (i : USize) : UInt8 := if h : i.toNat < a.size then a.uget i h else 0
partial def line (a : @& ByteArray) (i : USize) : USize := let b := byte a i; if b = 10 ∨ b = 0 then i else line a (i + 1)
partial def skip (a : @& ByteArray) (i : USize) : USize := let b := byte a i; if b = 35 then skip a (line a i) else if b ≤ 32 ∧ b ≠ 0 then skip a (i + 1) else i
partial def stop (a : @& ByteArray) (i : USize) : USize := if byte a i ≤ 32 then i else stop a (i + 1)
partial def small (a : @& ByteArray) (i j : USize) (n : UInt64) : UInt64 :=
  if i < j then let d := byte a i - 48; if d < 10 then small a (i + 1) j (10 * n + d.toUInt64) else 0xFFFFFFFFFFFFFFFF else n
partial def key (a : @& ByteArray) (i j : USize) (n : UInt64) : UInt64 := if i < j then key a (i + 1) j ((n ^^^ (byte a i).toUInt64) * 1099511628211) else n
def text (a : ByteArray) (i j : USize) : String := String.fromUTF8! (a.extract i.toNat j.toNat)
@[noinline] def fault {α : Type} (what : String) (i : USize) : P α := fun s =>
  .error s!"line {(s.a.extract 0 i.toNat).foldl (fun n b => if b = 10 then n + 1 else n) 1}, byte {i}: {what} expected, found \"{text s.a i (stop s.a i)}\"" s
def natAt (i : USize) : P ℕ := fun s => let j := stop s.a i
  if j - i ≤ 18 then let n := small s.a i j 0; if i = j ∨ n = 0xFFFFFFFFFFFFFFFF then fault "a number" i s else .ok n.toNat { s with pos := j }
  else match (text s.a i j).toNat? with | some n => .ok n { s with pos := j } | none => fault "a number" i s
def nat : P ℕ := fun s => natAt (skip s.a s.pos) s
def int : P ℤ := fun s => let i := skip s.a s.pos; if byte s.a i = 45 then (do pure (-(← natAt (i + 1) : ℕ)) : P ℤ) s else (do pure (← natAt i : ℕ) : P ℤ) s
def word : P UInt64 := fun s => let i := skip s.a s.pos; let j := stop s.a i; .ok (key s.a i j 7) { s with pos := j }
def keyOf (w : String) : UInt64 := key w.toUTF8 0 w.utf8ByteSize.toUSize 7
@[noinline] def unknown {α : Type} (what : String) : P α := fun s => let rec back : ℕ → ℕ | 0 => 0 | n + 1 => if s.a.get! n ≤ 32 then n + 1 else back n
  fault what (back s.pos.toNat).toUSize s
def done : P Unit := fun s => let i := skip s.a s.pos; if byte s.a i = 0 then .ok () s else fault "the end" i s

class Text (α : Type) where
  get : P α
  put : α → String
export Text (get put)
@[specialize] partial def many {α : Type} (p : P α) (n : ℕ) (acc : List α) : P (List α) := if n = 0 then pure acc.reverse else do many p (n - 1) ((← p) :: acc)
instance : Text ℕ := ⟨nat, toString⟩
instance : Text ℤ := ⟨int, toString⟩
instance : Text Bool := ⟨do pure ((← nat) ≠ 0), fun b => if b then "1" else "0"⟩
instance : Text ℚ≥0 := ⟨do let a ← nat; let b ← nat; pure (a / b), fun q => s!"{q.num} {q.den}"⟩
instance {α β : Type} [Text α] [Text β] : Text (α × β) := ⟨do let a ← get; let b ← get; pure (a, b), fun q => put q.1 ++ " " ++ put q.2⟩
instance {α : Type} [Text α] : Text (List α) := ⟨do many get (← nat) [], fun l => l.foldl (fun s a => s ++ " " ++ put a) (toString l.length)⟩
@[specialize] partial def pushed {α : Type} (p : P α) (n : ℕ) (acc : Array α) : P (Array α) := if n = 0 then pure acc else do pushed p (n - 1) (acc.push (← p))
instance {α : Type} [Text α] : Text (Array α) := ⟨do let n ← nat; pushed get n (.mkEmpty (min n 16777216)), fun l => put l.toList⟩
instance {α : Type} [Text α] : Text (Option α) := ⟨do if (← word) = keyOf "none" then pure none else pure (some (← get)), fun o => o.elim "none" ("some " ++ put ·)⟩
/-- A new value behind a plus sign, or the number of an earlier one. -/
@[inline, reducible] def shared {α : Type} (t : Text α) (all : St → Array α) (add : St → α → St) : Text α where
  get s := let i := skip s.a s.pos
    if byte s.a i = 43 then (do let x ← t.get; modify (add · x); pure x : P α) { s with pos := i + 1 }
    else (do let n ← natAt i; match (all (← MonadState.get))[n]? with | some x => pure x | none => fault "the number of an earlier value" i : P α) s
  put x := "+ " ++ t.put x

partial def past (a : @& ByteArray) (i : USize) (n : UInt64) : USize := if n = 0 then i else past a (stop a (skip a i)) (n - 1)
@[inline] def count (a : @& ByteArray) (i : USize) : UInt64 := let i := skip a i; small a i (stop a i) 0 % 1048576
def pastAff (a : @& ByteArray) (i : USize) : USize := let j := past a i 1; past a j (1 + 3 * count a j)
partial def pastAffs (a : @& ByteArray) (i : USize) (n : UInt64) : USize := if n = 0 then i else pastAffs a (pastAff a i) (n - 1)
partial def pastSubs (a : @& ByteArray) (i : USize) (n : UInt64) : USize := if n = 0 then i else pastSubs a (pastAff a (past a i 2)) (n - 1)
partial def alike (a : @& ByteArray) (i j n : USize) : Bool := n = 0 || byte a i = byte a j && alike a (i + 1) (j + 1) (n - 1)
/-- Equal texts give one value. -/
@[inline, reducible] def again {α : Type} [Inhabited α] (t : Text α) (last : ByteArray → USize → USize) (see : Tabs → Seen α) (set : Tabs → (Seen α → Seen α) → Tabs) : Text α where
  get s := let i := skip s.a s.pos; let j := last s.a i; let h := (key s.a i j 7 >>> 13 % 262144).toNat; let old := (see s.t).spans.getD h 0
    if old % 4096 = (j - i).toNat ∧ i < j ∧ alike s.a i (old / 4096).toUSize (j - i) then .ok ((see s.t).vals.getD h default) { s with pos := j }
    else match t.get s with
      | .ok x ⟨a, k, u⟩ => .ok x ⟨a, k, if k = j ∧ j - i < 4096 then set u fun ⟨p, v⟩ => let (p, v) := if p.isEmpty then (Array.replicate 262144 0, Array.replicate 262144 x) else (p, v)
          ⟨p.setIfInBounds h (4096 * i.toNat + (j - i).toNat), v.setIfInBounds h x⟩ else u⟩
      | e => e
  put := t.put

/-- Words that no text has. -/
def unread : List Lean.Name := [`KL.Move.trust, `KL.Why.trust, `KL.Fact.charge, `KL.Fact.tossed, `KL.Fact.shaped, `KL.Debt.shaped]
open Lean Elab Command in
/-- T.text for an inductive type T, from its constructors. -/
elab "text_of " ts:ident* : command => do
  for t in ts do
    let T ← liftCoreM (realizeGlobalConstNoOverload t); let info ← getConstInfoInduct T; let plain := isStructure (← getEnv) T
    let (g, w, x) := (mkIdent (`_root_ ++ T ++ `getText), mkIdent (`_root_ ++ T ++ `putText), mkIdent (`_root_ ++ T ++ `text))
    let mut e ← `(unknown $(quote s!"a constructor of {T}"))
    let mut alts := #[]
    for c in info.ctors.reverse do
      let xs := (Array.range (← getConstInfoCtor c).numFields).map fun i => mkIdent (.mkSimple s!"x{i}")
      let all ← `(@$(mkIdent c) $xs*)
      let one ← xs.foldrM (fun x e => `(get >>= fun $x => $e)) (← `(pure $all))
      e ← if plain then pure one else if c ∈ unread then pure e else `(if k = $(quote (keyOf c.getString!).toNat) then $one else $e)
      let words : Array Lean.Term := (if plain then #[] else #[(quote c.getString! : Lean.Term)]) ++ (← xs.mapM fun x => `(put $x))
      alts := alts.push (← `(Parser.Term.matchAltExpr| | $all => " ".intercalate [$words,*]))
    unless plain do e ← `(word >>= fun k => $e)
    elabCommand (← `(partial def $g (s : St) : EStateM.Result String St $t := letI : Text $t := ⟨$(mkIdent (T ++ `getText)), fun _ => ""⟩; ($e : P $t) s))
    elabCommand (← `(partial def $w (y : $t) : String := letI : Text $t := ⟨$(mkIdent (T ++ `getText)), $(mkIdent (T ++ `putText))⟩; match y with $alts:matchAlt*))
    elabCommand (← `(instance $x:ident : Text $t := ⟨$(mkIdent (T ++ `getText)), $(mkIdent (T ++ `putText))⟩))
instance : Inhabited St := ⟨{ a := .empty }⟩
set_option linter.unusedVariables false
text_of Var
instance : Text Var := letI : Inhabited Var := ⟨⟨0, 0⟩⟩; again Var.text (past · · 2) (·.var) fun t f => let o := t.var; let t := { t with var := {} }; { t with var := f o }
text_of Aff Head
instance : Text Aff := letI : Inhabited Aff := ⟨⟨0, []⟩⟩; again Aff.text pastAff (·.one) fun t f => let o := t.one; let t := { t with one := {} }; { t with one := f o }
instance : Text (List Aff) := again inferInstance (fun a i => pastAffs a (past a i 1) (count a i)) (·.affs) fun t f => let o := t.affs; let t := { t with affs := {} }; { t with affs := f o }
instance : Text (List Var) := again inferInstance (fun a i => past a i (1 + 2 * count a i)) (·.vars) fun t f => let o := t.vars; let t := { t with vars := {} }; { t with vars := f o }
instance : Text (List (Var × Aff)) := again inferInstance (fun a i => pastSubs a (past a i 1) (count a i)) (·.subs) fun t f => let o := t.subs; let t := { t with subs := {} }; { t with subs := f o }
instance : Text Factor := shared inferInstance (·.t.factors) fun ⟨a, i, t⟩ x => ⟨a, i, { t with factors := t.factors.push x }⟩
partial def numbers (n : ℕ) (acc : List ℕ) : P (List ℕ) := if n = 0 then pure acc else fun s => let i := skip s.a s.pos
  if byte s.a i = 43 then match (get : P Factor) s with | .ok _ s => let k := s.t.factors.size - 1; numbers (n - 1) (k :: acc) s | .error e s => .error e s
  else match natAt i s with
    | .ok k s => if k < s.t.factors.size then numbers (n - 1) (k :: acc) s else fault "the number of an earlier value" i s
    | .error e s => .error e s
def joined (all : @& Array Factor) : List ℕ → ℕ → List Factor → Ends → List Factor × Ends
  | [], _, l, e => (l, e)
  | k :: ks, id, l, ⟨keys, ids, lists, count⟩ => let key := k <<< 31 ||| id; let h := ((key.toUInt64 * 11400714819323198485) >>> 49).toNat
    if keys.getD h 0 = key + 1 then joined all ks (ids.getD h 0) (lists.getD h []) ⟨keys, ids, lists, count⟩
    else let l := all.getD k (.tie 0, []) :: l; joined all ks (count + 1) l ⟨keys.setIfInBounds h (key + 1), ids.setIfInBounds h (count + 1), lists.setIfInBounds h l, count + 1⟩
/-- Lists that end alike share their ends. -/
instance : Text (List Factor) where
  get := do
    let ks ← numbers (← nat) []
    modifyGet fun ⟨a, i, t⟩ => let e := t.ends; let t := { t with ends := {} }
      let e := if e.keys.isEmpty ∧ 2 ^ 24 < a.size ∨ 2 ^ 31 ≤ e.count + ks.length then ⟨.replicate 32768 0, .replicate 32768 0, .replicate 32768 [], 0⟩ else e
      let (l, e) := joined t.factors ks 0 [] e; (l, ⟨a, i, { t with ends := e }⟩)
  put l := l.foldl (fun s a => s ++ " " ++ put a) (toString l.length)
text_of KL.Term
instance : Text Term := shared Term.text (·.t.terms) fun ⟨a, i, t⟩ x => ⟨a, i, { t with terms := t.terms.push x }⟩
text_of Claim
instance : Text Claim := shared Claim.text (·.t.claims) fun ⟨a, i, t⟩ x => ⟨a, i, { t with claims := t.claims.push x }⟩
text_of Rw Step Lot Made Tap Tier Strand Sieve Lots Lotted Code Close Near Word Over Halving
/-- Where elements have three words, a root has one point. Only a root that skips columns names its rest. -/
instance : Text Root := ⟨do let (f, a, z, b, (c : Code)) ← get; let m ← (if extTop = 1 then get else pure 0 : P ℕ); let r ← (if c.skip = 0 then pure 0 else get : P ℕ); pure ⟨f, a, z, b, c, m, r⟩,
  fun O => put (O.f, O.ans, O.z, O.bits, O.code) ++ (if extTop = 1 then " " ++ put O.more else "") ++ if O.code.skip = 0 then "" else " " ++ put O.early⟩
/-- The multiplicity carries 2 ^ 32 for each coefficient that answers skip. -/
instance : Text FoldCode := ⟨do let (n, len, agree, D, r) ← get; pure ⟨n, len, agree, D, r % 2 ^ 32, r / 2 ^ 32⟩, fun C => put (C.n, C.len, C.agree, C.D, C.r + 2 ^ 32 * C.skip)⟩
text_of Extent Let Ruled Chart Folded Shelf Ghost Luck Cross Exact Unfold Third Debt Props Table Law
instance : Text Table := shared Table.text (·.t.tables) fun ⟨a, i, t⟩ x => ⟨a, i, { t with tables := t.tables.push x }⟩
instance : Text Law := shared Law.text (·.t.laws) fun ⟨a, i, t⟩ x => ⟨a, i, { t with laws := t.laws.push x }⟩
/-- The kind carries 2 ^ 32 for each held column of 16. -/
instance : Text Cert := ⟨do let w ← nat; pure ⟨w % 2 ^ 32, ← get, ← get, ← get, ← get, ← get, ← get, 16 - w / 2 ^ 32⟩, fun c => put (c.kind + 2 ^ 32 * (16 - c.hashed), c.count, c.n, c.m, c.d, c.bound, c.err)⟩
text_of Listed Joined Guest Starred Lap
/-- Only a word that skips columns names its rest. -/
instance : Text Lain := ⟨do let (l, k, (O : Word), W) ← get; let r ← (if O.code.skip = 0 then pure O.ans else get : P ℕ); pure ⟨l, k, O, W, r⟩,
  fun d => put (d.lap, d.k, d.O, d.W) ++ if d.O.code.skip = 0 then "" else " " ++ put d.rest⟩
text_of Halved Fact Rule
/-- unlap may leave out the folded rest if its word skips nothing. -/
instance : Text Rule := ⟨fun s => let start := s.pos; match word s with
    | .ok k s' => if k = keyOf "unlap" then match (get : P (ℕ × ℕ × ℕ × Word)) s' with
        | .ok (w, y, g, B) s' => if B.code.skip = 0 ∧ B.code.len < B.code.n then (do let (a, b, c, d, e, f, j) ← get; pure (.unlap w y g B.ans B a b c d e f j) : P Rule) s' else Rule.text.get { s' with pos := start }
        | .error e s' => .error e s'
      else Rule.text.get { s' with pos := start }
    | .error e s' => .error e s', Rule.text.put⟩
text_of Move
/-- The word `near` follows the rules exactly when there is an index. Claims behind a first word `regrouped` count for themselves and make a last law, which gives nothing. -/
instance : Text KL.Part := ⟨do
    let more : List Law ← fun s => match word s with
      | .ok k s' => if k = keyOf "regrouped" then (do let l ← get; modify ({ · with t := s.t }); pure [⟨⟨l, []⟩, ⟨[], []⟩⟩] : P _) { s' with t := {} } else .ok [] s
      | .error .. => .ok [] s
    let (a, b, c, d, e) ← get; let d := d ++ more
    fun s => match word s with | .ok k s' => if k = keyOf "near" then (do pure ⟨a, b, c, d, e, some (← get), .shut⟩ : P KL.Part) s' else .ok ⟨a, b, c, d, e, none, .shut⟩ s | .error .. => .ok ⟨a, b, c, d, e, none, .shut⟩ s,
  fun x => put (x.data, x.own, x.tables, x.laws, x.rules) ++ x.near.elim "" (" near " ++ put ·)⟩
instance : Text UInt8 := ⟨do pure (← nat).toUInt8, toString⟩
text_of Index
/-- The value itself. -/
@[noinline] def kept {α : Type} (x : α) : α := x
/-- On a copy, which no other thread holds. -/
def read (α : Type) [Text α] (a : ByteArray) : Except String α := match (do let x ← get; done; pure x : P α) { a := a.extract 0 a.size } with | .ok x _ => .ok (kept x) | .error e _ => .error e
/-- A text, and a second one that goes on with its numbers. -/
def readTwo (α β : Type) [Text α] [Text β] (a b : ByteArray) : Except String (α × β) :=
  let next : P Unit := modify fun ⟨_, _, t⟩ => ⟨b.extract 0 b.size, 0, { t with affs := {}, vars := {}, one := {}, var := {}, subs := {} }⟩
  match (do let x ← get; done; next; let y ← get; done; pure (x, y) : P _) { a := a.extract 0 a.size } with | .ok x _ => .ok (kept x) | .error e _ => .error e
end KL.Parse
