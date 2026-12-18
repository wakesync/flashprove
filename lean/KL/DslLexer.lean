-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslLexer.lean: the tokens of the spec language and their spelling. -/
import KL.DslSyntax
namespace KL.Dsl

inductive Token
  | int (value : Int) | real (value : Decimal) | text (value : String) | digest (digits : String) | name (name : String)
  | openBrace | closeBrace | openBracket | closeBracket | openParenthesis | closeParenthesis
  | comma | equals | atMost | star | plus | bar | dot
  | model | constraints | protocol | «for» | «private» | layer | flag | and | or | not | require | step | variant | prove
  deriving DecidableEq, Repr

/-- The spelling of a token. -/
def Token.characters : Token → List Char
  | .int value => (if value < 0 then ['-'] else []) ++ Nat.toDigits 10 value.natAbs
  | .real value => (if value.negative then ['-'] else []) ++ (Nat.toDigits 10 value.mantissa ++ 'e' ::
      ((if value.exponent < 0 then ['-'] else []) ++ Nat.toDigits 10 value.exponent.natAbs))
  | .text value => '"' :: (value.toList.flatMap fun c => if c = '"' ∨ c = '\\' then ['\\', c] else [c]) ++ ['"']
  | .digest digits => '0' :: 'x' :: digits.toList
  | .name s => s.toList
  | .openBrace => ['{'] | .closeBrace => ['}'] | .openBracket => ['['] | .closeBracket => [']']
  | .openParenthesis => ['('] | .closeParenthesis => [')']
  | .comma => [','] | .equals => ['='] | .atMost => ['<', '='] | .star => ['*'] | .plus => ['+'] | .bar => ['|'] | .dot => ['.']
  | .model => ['m', 'o', 'd', 'e', 'l'] | .constraints => ['c', 'o', 'n', 's', 't', 'r', 'a', 'i', 'n', 't', 's']
  | .protocol => ['p', 'r', 'o', 't', 'o', 'c', 'o', 'l'] | .«for» => ['f', 'o', 'r']
  | .«private» => ['p', 'r', 'i', 'v', 'a', 't', 'e'] | .layer => ['l', 'a', 'y', 'e', 'r'] | .flag => ['f', 'l', 'a', 'g']
  | .and => ['a', 'n', 'd'] | .or => ['o', 'r'] | .not => ['n', 'o', 't']
  | .require => "require".toList | .step => "step".toList | .variant => "variant".toList | .prove => "prove".toList

def keywords : List Token := [.model, .constraints, .protocol, .«for», .«private», .layer, .flag, .and, .or, .not, .require, .step, .variant, .prove]
def signs : List Token := [.openBrace, .closeBrace, .openBracket, .closeBracket, .openParenthesis, .closeParenthesis,
  .comma, .equals, .star, .plus, .bar, .dot]
def keyword (name : List Char) : Option Token := keywords.find? (·.characters = name)
def sign (c : Char) : Option Token := signs.find? (·.characters = [c])

def isPrintable (c : Char) : Bool := 32 ≤ c.toNat && c.toNat ≤ 126
def isNameCharacter (c : Char) : Bool := c.isAlphanum || c == '_'
def isHex (c : Char) : Bool := c.isDigit || (97 ≤ c.toNat && c.toNat ≤ 102)
/-- What follows a number or a digest: no letter, digit, underscore or dot. -/
def parted (rest : List Char) : Bool := !rest.head?.any fun c => isNameCharacter c || c == '.'

/-- Drops spaces, line feeds and comments. The first argument says whether a comment is open. -/
def skip : Bool → List Char → List Char
  | _, [] => []
  | comment, c :: rest =>
    if c = '\n' then skip false rest
    else if comment then if isPrintable c then skip true rest else c :: rest
    else if c = '#' then skip true rest else if c = ' ' then skip false rest else c :: rest

/-- The characters of a string up to its closing quotation mark. The first argument says whether a backslash was just read. -/
def textBody : Bool → List Char → Option (List Char × List Char)
  | _, [] => none
  | false, c :: rest =>
    if c = '"' then some ([], rest) else if c = '\\' then textBody true rest
    else if isPrintable c then (textBody false rest).map fun (body, after) => (c :: body, after) else none
  | true, c :: rest => if c = '"' ∨ c = '\\' then (textBody false rest).map fun (body, after) => (c :: body, after) else none

def digitsValue (digits : List Char) : Nat := Nat.ofDigitChars 10 digits 0

/-- Digits without a leading zero, and the rest. -/
def natural (characters : List Char) : Option (List Char × List Char) :=
  let digits := characters.takeWhile Char.isDigit
  if digits = [] ∨ (digits.head? = some '0' ∧ digits ≠ ['0']) then none else some (digits, characters.dropWhile Char.isDigit)

/-- Whether the text begins with this character, and the rest. -/
def after (c : Char) : List Char → Bool × List Char
  | [] => (false, [])
  | d :: rest => if d = c then (true, rest) else (false, d :: rest)

def signed (negative : Bool) (n : Nat) : Int := if negative then -n else n

/-- A number of at most 40 characters behind its sign, whose exponent has at most two digits; zero with a sign is refused. -/
def numeral (characters : List Char) : Option (Token × List Char) := do
  let (negative, rest) := after '-' characters
  let (whole, rest) ← natural rest
  let (dot, rest) := after '.' rest
  let fraction := rest.takeWhile Char.isDigit
  let (power, rest) := after 'e' (rest.dropWhile Char.isDigit)
  let (below, rest) := if power then after '-' rest else (false, rest)
  let (exponent, rest) ← if power then natural rest else some ([], rest)
  let size := whole.length + dot.toNat + fraction.length + power.toNat + below.toNat + exponent.length
  if (dot ∧ fraction = []) ∨ 40 < size ∨ 2 < exponent.length ∨ ¬parted rest then none
  else if dot ∨ power then if negative ∧ digitsValue (whole ++ fraction) = 0 then none else
    some (.real (.of negative (digitsValue (whole ++ fraction)) (signed below (digitsValue exponent) - fraction.length)), rest)
  else if negative ∧ whole = ['0'] then none
  else some (.int (signed negative (digitsValue whole)), rest)

/-- The token that begins with the character c. -/
def nextToken (c : Char) (rest : List Char) : Option (Token × List Char) :=
  if c = '0' ∧ rest.head? = some 'x' then
    let digits := rest.tail.takeWhile isHex
    if digits.length = 64 ∧ parted (rest.tail.dropWhile isHex) then some (.digest (.ofList digits), rest.tail.dropWhile isHex) else none
  else if c.isDigit ∨ c = '-' then numeral (c :: rest)
  else if c.isAlpha then
    let name := (c :: rest).takeWhile isNameCharacter
    some ((keyword name).getD (.name (.ofList name)), (c :: rest).dropWhile isNameCharacter)
  else if c = '"' then (textBody false rest).map fun (body, after) => (.text (.ofList body), after)
  else if c = '<' then if rest.head? = some '=' then some (.atMost, rest.tail) else none
  else (sign c).map fun token => (token, rest)

/-- The tokens of a text, or the number of characters that remain where no token begins. The first argument bounds the number of
tokens. -/
def lex : Nat → List Char → Except Nat (List Token)
  | 0, characters => .error characters.length
  | fuel + 1, characters =>
    match skip false characters with
    | [] => .ok []
    | c :: rest =>
      match nextToken c rest with
      | none => .error (rest.length + 1)
      | some (token, after) => (token :: ·) <$> lex fuel after

/-- The number of characters that remain at the start of token number k. -/
def remainingAt : (k : Nat) → List Char → Nat
  | 0, characters => (skip false characters).length
  | k + 1, characters =>
    match skip false characters with
    | [] => 0
    | c :: rest => match nextToken c rest with
      | none => rest.length + 1
      | some (_, after) => remainingAt k after

def lineAt (characters : List Char) (remaining : Nat) : Nat := (characters.take (characters.length - remaining)).count '\n' + 1

/-- No space stands between these two tokens. -/
def glued : Token → Token → Bool
  | .openParenthesis, _ | .openBracket, _ | .dot, _ | _, .closeParenthesis | _, .closeBracket | _, .comma
  | _, .dot | .name _, .openParenthesis | .«private», .openParenthesis | .layer, .openBracket => true
  | _, _ => false

/-- A line of tokens, with its line feed. -/
def spellLine : List Token → List Char
  | [] => ['\n']
  | [a] => a.characters ++ ['\n']
  | a :: b :: rest => a.characters ++ ((if glued a b then [] else [' ']) ++ spellLine (b :: rest))

/-- A line, behind so many times two spaces. -/
abbrev Line : Type := Nat × List Token
def spell (lines : List Line) : List Char := lines.flatMap fun line => .replicate (2 * line.1) ' ' ++ spellLine line.2

end KL.Dsl
