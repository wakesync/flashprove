-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. Mathlib (Copyright (c) 2018 Johannes Hölzl; Apache-2.0) for a part. Cf. RE2 (Copyright 2006 The RE2 Authors; BSD-3-Clause) for a part.
Language/RegexText.lean: regular expressions as text. They read bytes. \m is a control token; ^ is the start of the text or the place
behind a control token, \A the start, $ and \Z the end; \b, \B, \b{start} and \b{end} test word boundaries. A character that is not ASCII
is refused after (?i).
-/
import Language.Regex
import ThirdParty.Lean.Utf8
import ThirdParty.Mathlib.Hex

set_option autoImplicit false

namespace StatementLanguage.Regex

/-- The bytes with a property, as maximal intervals in rising order. -/
def rangesOf (member : Nat → Bool) : List (Nat × Nat) :=
  (List.range 256).foldr (init := []) fun s ranges =>
    if member s then
      match ranges with
      | (low, high) :: rest => if low = s + 1 then (s, high) :: rest else (s, s) :: ranges
      | [] => [(s, s)]
    else ranges

/-- The same letter in the other case; any other byte is kept. -/
def otherCase (s : Nat) : Nat := if 65 ≤ s ∧ s ≤ 90 then s + 32 else if 97 ≤ s ∧ s ≤ 122 then s - 32 else s

def sequenceOf : List Regex → Regex
  | [] => .empty
  | [item] => item
  | item :: items => .sequence item (sequenceOf items)

def choiceOf : List Regex → Regex
  | [] => .symbols []
  | [item] => item
  | item :: items => .choice item (choiceOf items)

def byte (anyCase : Bool) (s : Nat) : Regex :=
  if anyCase && otherCase s != s then .symbols [(min s (otherCase s), min s (otherCase s)), (max s (otherCase s), max s (otherCase s))]
  else .symbols [(s, s)]

def character (anyCase : Bool) (c : Char) : Option Regex :=
  if c.toNat < 128 then some (byte anyCase c.toNat)
  else if anyCase then none else some (sequenceOf ((utf8 c.toNat).map (byte (anyCase := false))))

/-- What stands behind a backslash, or in a class. -/
inductive Member | byte (value : Nat) | bytes (ranges : List (Nat × Nat)) | character (value : Char)

def escaped : List Char → Option (Member × List Char)
  | [] => none
  | 'd' :: rest => some (.bytes [(48, 57)], rest)
  | 'D' :: rest => some (.bytes [(0, 47), (58, 255)], rest)
  | 's' :: rest => some (.bytes [(9, 13), (32, 32)], rest)
  | 'S' :: rest => some (.bytes [(0, 8), (14, 31), (33, 255)], rest)
  | 'w' :: rest => some (.bytes [(48, 57), (65, 90), (95, 95), (97, 122)], rest)
  | 'W' :: rest => some (.bytes [(0, 47), (58, 64), (91, 94), (96, 96), (123, 255)], rest)
  | 'a' :: rest => some (.byte 7, rest)
  | 'f' :: rest => some (.byte 12, rest)
  | 'n' :: rest => some (.byte 10, rest)
  | 'r' :: rest => some (.byte 13, rest)
  | 't' :: rest => some (.byte 9, rest)
  | 'v' :: rest => some (.byte 11, rest)
  | 'x' :: high :: low :: rest => (hexadecimal high).bind fun h => (hexadecimal low).map fun l => (.byte (16 * h + l), rest)
  | c :: rest => if c.isAlphanum then none else some (.character c, rest)

/-- One member of a class: a byte, or a set of bytes. -/
def classMember : List Char → Option ((Nat ⊕ List (Nat × Nat)) × List Char)
  | [] => none
  | '[' :: ':' :: _ => none
  | c :: rest =>
    (if c = '\\' then escaped rest else some (.character c, rest)).bind fun
      | (.byte value, rest) => some (.inl value, rest)
      | (.bytes ranges, rest) => some (.inr ranges, rest)
      | (.character value, rest) => if value.toNat < 128 then some (.inl value.toNat, rest) else none

/-- The members of a class up to its closing bracket. -/
def classMembers : (fuel : Nat) → (first : Bool) → List (Nat × Nat) → List Char → Option (List (Nat × Nat) × List Char)
  | 0, _, _, _ => none
  | fuel + 1, first, found, text =>
    if !first && text.head? = some ']' then some (found, text.tail) else
    (classMember text).bind fun (low, rest) =>
      if rest.head? = some '-' ∧ rest.tail ≠ [] ∧ rest.tail.head? ≠ some ']' then
        (classMember rest.tail).bind fun (high, rest) =>
          match low, high with
          | .inl low, .inl high => if low ≤ high then classMembers fuel (first := false) ((low, high) :: found) rest else none
          | _, _ => none
      else match low with
        | .inl value => classMembers fuel (first := false) ((value, value) :: found) rest
        | .inr ranges => classMembers fuel (first := false) (ranges ++ found) rest

/-- A class, after its opening bracket. -/
def characterClass (anyCase : Bool) (text : List Char) : Option (Regex × List Char) :=
  let outside := text.head? = some '^'
  (classMembers (text.length + 1) (first := true) [] (if outside then text.tail else text)).map fun (found, rest) =>
    (.symbols (rangesOf fun s => (inRanges found s || anyCase && inRanges found (otherCase s)) != decide outside), rest)

def numberOf (digits : List Char) : Nat := digits.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- The bounds {m}, {m,}, {,n} or {m,n}, after the opening brace. -/
def braces (text : List Char) : Option ((Nat × Option Nat) × List Char) :=
  let low := text.takeWhile Char.isDigit
  match text.dropWhile Char.isDigit with
  | '}' :: rest => if low = [] then none else some ((numberOf low, some (numberOf low)), rest)
  | ',' :: rest =>
    let high := rest.takeWhile Char.isDigit
    match rest.dropWhile Char.isDigit with
    | '}' :: rest =>
      if high = [] then (if low = [] then none else some ((numberOf low, none), rest))
      else if numberOf low ≤ numberOf high then some ((numberOf low, some (numberOf high)), rest) else none
    | _ => none
  | _ => none

def startsRepetition (text : List Char) : Bool := text.head?.any fun c => c = '*' || c = '+' || c = '?' || c = '{'

/-- An item with the repetition that follows it, if any. A lazy repetition matches the same pieces. -/
def withRepetition (item : Regex) (text : List Char) : Option (Regex × List Char) :=
  let bounds : Option ((Nat × Option Nat) × List Char) := match text with
    | '*' :: rest => some ((0, none), rest)
    | '+' :: rest => some ((1, none), rest)
    | '?' :: rest => some ((0, some 1), rest)
    | '{' :: rest => braces rest
    | _ => none
  if startsRepetition text then
    bounds.bind fun ((least, most), rest) =>
      let rest := if rest.head? = some '?' then rest.tail else rest
      if startsRepetition rest then none else some (.repeated item least most, rest)
  else some (item, text)

/-- An item that is not a group. -/
def item (anyCase dotAll : Bool) : List Char → Option (Regex × List Char)
  | [] => none
  | '[' :: rest => characterClass anyCase rest
  | '.' :: rest => some (.symbols (if dotAll then [(0, 255)] else [(0, 9), (11, 255)]), rest)
  | '^' :: rest => some (.anchor .pieceStart, rest)
  | '$' :: rest => some (.anchor .textEnd, rest)
  | '\\' :: 'm' :: rest => some (.symbols [(256, 256)], rest)
  | '\\' :: 'A' :: rest => some (.anchor .textStart, rest)
  | '\\' :: 'Z' :: rest => some (.anchor .textEnd, rest)
  | '\\' :: 'B' :: rest => some (.anchor .notWordBoundary, rest)
  | '\\' :: 'b' :: '{' :: 's' :: 't' :: 'a' :: 'r' :: 't' :: '}' :: rest => some (.anchor .wordStart, rest)
  | '\\' :: 'b' :: '{' :: 'e' :: 'n' :: 'd' :: '}' :: rest => some (.anchor .wordEnd, rest)
  | '\\' :: 'b' :: rest => some (.anchor .wordBoundary, rest)
  | '\\' :: rest => (escaped rest).bind fun
    | (.byte value, rest) => some (byte anyCase value, rest)
    | (.bytes ranges, rest) => some (.symbols ranges, rest)
    | (.character value, rest) => (character anyCase value).map (·, rest)
  | c :: rest => if startsRepetition [c] then none else (character anyCase c).map (·, rest)

/-- An open group: the alternatives that are closed and the items of the present one, both last first. -/
structure OpenGroup where
  closed : List Regex := []
  items : List Regex := []

def OpenGroup.close (group : OpenGroup) : Regex := choiceOf (sequenceOf group.items.reverse :: group.closed).reverse

def parseFrom (anyCase dotAll : Bool) : (fuel : Nat) → OpenGroup → (outer : List OpenGroup) → List Char → Option Regex
  | 0, _, _, _ => none
  | fuel + 1, group, outer, text =>
    match text with
    | [] => if outer.isEmpty then some group.close else none
    | '|' :: rest => parseFrom anyCase dotAll fuel { closed := sequenceOf group.items.reverse :: group.closed } outer rest
    | '(' :: '?' :: ':' :: rest => parseFrom anyCase dotAll fuel {} (group :: outer) rest
    | '(' :: '?' :: _ => none
    | '(' :: rest => parseFrom anyCase dotAll fuel {} (group :: outer) rest
    | ')' :: rest =>
      match outer with
      | [] => none
      | enclosing :: outer => (withRepetition group.close rest).bind fun (found, rest) =>
        parseFrom anyCase dotAll fuel { enclosing with items := found :: enclosing.items } outer rest
    | text => (item anyCase dotAll text).bind fun (found, rest) =>
      if (found matches .anchor _) && startsRepetition rest then none else
      (withRepetition found rest).bind fun (found, rest) =>
        parseFrom anyCase dotAll fuel { group with items := found :: group.items } outer rest

def parseCharacters (text : List Char) : Option Regex :=
  let run (anyCase dotAll : Bool) (rest : List Char) := parseFrom anyCase dotAll (rest.length + 1) {} [] rest
  match text with
  | '(' :: '?' :: 'i' :: 's' :: ')' :: rest | '(' :: '?' :: 's' :: 'i' :: ')' :: rest =>
    run (anyCase := true) (dotAll := true) rest
  | '(' :: '?' :: 'i' :: ')' :: rest => run (anyCase := true) (dotAll := false) rest
  | '(' :: '?' :: 's' :: ')' :: rest => run (anyCase := false) (dotAll := true) rest
  | text => run (anyCase := false) (dotAll := false) text

/-- **The expression that a text denotes**; none if the text is no expression. -/
def parse (text : String) : Option Regex := parseCharacters text.toList

/-! Printing. -/

def printByte (s : Nat) : List Char :=
  if (48 ≤ s ∧ s ≤ 57) ∨ (65 ≤ s ∧ s ≤ 90) ∨ (97 ≤ s ∧ s ≤ 122) ∨ s = 32 ∨ s = 95 then [Char.ofNat s]
  else ['\\', 'x', Nat.digitChar (s / 16), Nat.digitChar (s % 16)]

def printBytes : List (Nat × Nat) → List Char
  | [] => "[^\\x00-\\xff]".toList
  | [(0, 9), (11, 255)] => ['.']
  | ranges => match ranges with
    | [(low, high)] => if low = high then printByte low else '[' :: printByte low ++ '-' :: printByte high ++ [']']
    | ranges => '[' :: ranges.flatMap (fun (low, high) => if low = high then printByte low else printByte low ++ '-' :: printByte high) ++ [']']

def grouped (needed : Bool) (text : List Char) : List Char := if needed then '(' :: '?' :: ':' :: text ++ [')'] else text

/-- The level is 0 at an alternative, 1 after the first item of a sequence, 2 at its first item, 3 under a repetition. Symbols above
256 are not printed. -/
def printAt : (level : Nat) → Regex → List Char
  | level, .empty => grouped (0 < level) []
  | _, .symbols ranges =>
    let bytes := rangesOf (inRanges ranges)
    if inRanges ranges 256 then (if bytes = [] then ['\\', 'm'] else grouped true (printBytes bytes ++ ['|', '\\', 'm']))
    else printBytes bytes
  | level, .anchor condition => grouped (2 < level) <| String.toList <| match condition with
    | .textStart => "\\A" | .textEnd => "$" | .pieceStart => "^" | .wordStart => "\\b{start}" | .wordEnd => "\\b{end}"
    | .wordBoundary => "\\b" | .notWordBoundary => "\\B"
  | level, .sequence first second => grouped (1 < level) (printAt 2 first ++ printAt 1 second)
  | level, .choice first second => grouped (0 < level) (printAt 1 first ++ '|' :: printAt 0 second)
  | level, .repeated body least most => grouped (2 < level) <| printAt 3 body ++ match least, most with
    | 0, none => ['*']
    | 1, none => ['+']
    | 0, some 1 => ['?']
    | least, none => '{' :: Nat.toDigits 10 least ++ [',', '}']
    | least, some most =>
      if least = most then '{' :: Nat.toDigits 10 least ++ ['}'] else '{' :: Nat.toDigits 10 least ++ ',' :: Nat.toDigits 10 most ++ ['}']

def print (expression : Regex) : String := String.ofList (printAt 0 expression)

example : parse "(?i)ab|[^\\W_]{2,}$" = some (.choice (.sequence (.symbols [(65, 65), (97, 97)]) (.symbols [(66, 66), (98, 98)]))
    (.sequence (.repeated (.symbols [(48, 57), (65, 90), (97, 122)]) 2 none) (.anchor .textEnd))) := by decide +kernel
example : ["a**", "(a", "a)", "^*", "[a", "a{2,1}", "a{,}", "\\1", "(?=a)", "a*+", "[[:alpha:]]"].map parse = List.replicate 11 none := by
  decide +kernel
example : ["", "ab|c", "(?:^|[0-9])x{2,3}\\m", "\\Aa.*?b+$", "(?:a|b)c(?:de)*", "\\b{start}\\xc3\\xa9\\b"].all
    (fun text => ((parse text).bind fun expression => parse expression.print) = parse text && (parse text).isSome) = true := by
  decide +kernel

end StatementLanguage.Regex
