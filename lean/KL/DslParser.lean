-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslParser.lean: the parser and the printer of the spec language. The grammar is that of the authors of "Further work" (CREDITS.md, 1). Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslLexer
namespace KL.Dsl

/-- A message with the number of remaining tokens. -/
abbrev Parser (α : Type) : Type := List Token → Except (String × Nat) (α × List Token)

namespace Parser
variable {α : Type}

def fail (message : String) : Parser α := fun tokens => .error (message, tokens.length)
def expect (token : Token) (value : α) : Parser α
  | [] => fail (String.ofList token.characters ++ " is expected") []
  | first :: rest => if first = token then .ok (value, rest) else fail (String.ofList token.characters ++ " is expected") (first :: rest)

/-- (mark item)*, with at most so many items. -/
def many (mark : Token) (item : Parser α) : Nat → Parser (List α)
  | _, [] => .ok ([], [])
  | 0, tokens => .ok ([], tokens)
  | most + 1, first :: tokens =>
    if first = mark then do
      let (value, rest) ← item tokens
      let (others, rest) ← many mark item most rest
      return (value :: others, rest)
    else .ok ([], first :: tokens)

variable (most : Nat)

/-- item (mark item)* -/
def separated (mark : Token) (item : Parser α) : Parser (List α) := fun tokens => do
  let (value, rest) ← item tokens
  let (others, rest) ← many mark item most rest
  return (value :: others, rest)

/-- item (mark item)*, where a lone item stands for itself. -/
def chain (mark : Token) (make : List α → α) (item : Parser α) : Parser α := fun tokens => do
  match ← separated most mark item tokens with
  | ([value], rest) => return (value, rest)
  | (values, rest) => return (make values, rest)

/-- item closing -/
def closed (closing : Token) (item : Parser α) : Parser α := fun tokens => do
  let (value, rest) ← item tokens
  expect closing value rest

/-- rep ::= (nat | name) "*" atom | atom -/
def repetition (atom : Parser Expr) : Parser Expr
  | .int (.ofNat count) :: .star :: tokens => do let (body, rest) ← atom tokens; return (.times (.number count) body, rest)
  | .name count :: .star :: tokens => do let (body, rest) ← atom tokens; return (.times (.name count) body, rest)
  | tokens => atom tokens

/-- expr ::= sum ("|" sum)*, sum ::= rep ("+" rep)* -/
def alternatives (atom : Parser Expr) : Parser Expr := chain most .bar .choice (chain most .plus .join (repetition atom))

/-- arg ::= name "=" expr | expr -/
def argument (value : Parser Expr) : Parser (Option String × Expr) := fun tokens => do
  match ← value tokens with
  | (.name key, .equals :: rest) =>
    do let (value, rest) ← value rest; return ((some key, value), rest)
  | (value, rest) => return ((none, value), rest)

def arguments (atom : Parser Expr) : Parser Arguments :=
  closed .closeParenthesis (separated most .comma (argument (alternatives most atom)))

/-- ("step" nat)? -/
def stepped (make : Nat → α) : Parser α
  | .step :: .int (.ofNat step) :: rest => .ok (make step, rest)
  | tokens => .ok (make 1, tokens)

def tooDeep : Parser α := fail "brackets, parentheses and not nest over 32 deep"

/-- The first argument says how deep brackets and parentheses may still nest. -/
def atom : (room : Nat) → Parser Expr
  | room + 1, .name name :: .openParenthesis :: tokens => do
    let (values, rest) ← arguments most (atom room) tokens; return (.call name values, rest)
  | room + 1, .«private» :: .openParenthesis :: tokens => do
    let (values, rest) ← arguments most (atom room) tokens; return (.secretOf values, rest)
  | _ + 1, .openBracket :: .closeBracket :: rest => .ok (.list [], rest)
  | room + 1, .openBracket :: tokens => do
    let (values, rest) ← closed .closeBracket (separated most .comma (alternatives most (atom room))) tokens
    return (.list values, rest)
  | room + 1, .openParenthesis :: tokens => do
    let (value, rest) ← closed .closeParenthesis (alternatives most (atom room)) tokens; return (.group value, rest)
  | 0, .name _ :: .openParenthesis :: tokens | 0, .«private» :: .openParenthesis :: tokens | 0, .openBracket :: tokens
  | 0, .openParenthesis :: tokens => tooDeep tokens
  | _, .int value :: rest => .ok (.int value, rest)
  | _, .real value :: rest => .ok (.real value, rest)
  | _, .text value :: rest => .ok (.text value, rest)
  | _, .digest digits :: rest => .ok (.digest digits, rest)
  | _, .name name :: rest => .ok (.name name, rest)
  | _, .flag :: rest => .ok (.name "flag", rest)
  | _, .model :: rest => .ok (.name "model", rest)
  | _, .«private» :: .atMost :: .int (.ofNat bound) :: rest => stepped (fun step => .secretUpTo step bound step) rest
  | _, .«private» :: .int (.ofNat low) :: .atMost :: .int (.ofNat bound) :: rest => stepped (.secretUpTo low bound) rest
  | _, .«private» :: rest => .ok (.secret, rest)
  | _, .layer :: .openBracket :: .int (.ofNat layer) :: .closeBracket :: .dot :: .name "input" :: rest => .ok (.tap layer, rest)
  | _, tokens => fail "a value is expected" tokens

/-- or ::= and ("or" and)*, and ::= not ("and" not)* -/
def disjunction (negation : Parser Formula) : Parser Formula := chain most .or .or (chain most .and .and negation)

/-- not ::= "not" not | name | "flag" | "(" or ")" -/
def negation : (room : Nat) → Parser Formula
  | room + 1, .not :: tokens => do let (body, rest) ← negation room tokens; return (.not body, rest)
  | room + 1, .openParenthesis :: tokens => do
    let (body, rest) ← closed .closeParenthesis (disjunction most (negation room)) tokens; return (.group body, rest)
  | 0, .not :: tokens | 0, .openParenthesis :: tokens => tooDeep tokens
  | _, .name name :: rest => .ok (.bit name, rest)
  | _, .flag :: rest => .ok (.bit "flag", rest)
  | _, tokens => fail "the name of a bit is expected" tokens

def deepest : Nat := 32

def entry : Parser Entry
  | .«private» :: .int (.ofNat low) :: .atMost :: .name name :: .atMost :: .int (.ofNat high) :: rest => stepped (.bounded low name high) rest
  | .«private» :: .name name :: .atMost :: .int (.ofNat high) :: rest => stepped (fun step => .bounded step name high step) rest
  | .«private» :: .name name :: .equals :: tokens => do
    let (value, rest) ← alternatives most (atom most deepest) tokens; return (.once name value, rest)
  | .«private» :: .name name :: rest => .ok (.once name none, rest)
  | .require :: tokens => do let (value, rest) ← atom most deepest tokens; return (.require value, rest)
  | .name name :: .equals :: tokens => do
    let (value, rest) ← alternatives most (atom most deepest) tokens; return (.binding name value, rest)
  | .flag :: .equals :: tokens => do
    let (formula, rest) ← disjunction most (negation most deepest) tokens; return (.flag formula, rest)
  | tokens => fail "name = value or } is expected" tokens

/-- Entries of the allowed kinds, up to a closing brace or the word variant. -/
def entries (allowed : Entry → Bool) : Nat → Parser (List Entry)
  | 0, tokens => fail "} is expected" tokens
  | left + 1, tokens =>
    if tokens.head? ∈ [some .closeBrace, some .variant] then .ok ([], tokens) else do
      let (first, rest) ← entry most tokens
      if allowed first then
        let (others, rest) ← entries allowed left rest
        return (first :: others, rest)
      else fail "this block takes no such line" tokens

end Parser

def Entry.inModel : Entry → Bool | .flag _ => false | _ => true
def Entry.inConstraints : Entry → Bool | .binding .. | .flag _ => true | _ => false
def Entry.inProtocol : Entry → Bool | .binding .. => true | _ => false
def Block.isModel : Block → Bool | .model .. | .union .. => true | _ => false

namespace Parser
variable (most : Nat)

def name : Parser String
  | .name name :: rest => .ok (name, rest)
  | tokens => fail "a name is expected" tokens

def braced (allowed : Entry → Bool) : Parser (List Entry) := closed .closeBrace (entries most allowed most)

def variant : Parser (String × List Entry)
  | .name name :: .openBrace :: tokens => do let (lines, rest) ← braced most Entry.inProtocol tokens; return ((name, lines), rest)
  | tokens => fail "a name and { are expected" tokens

def block : Parser Block
  | .model :: .name name :: .openBrace :: tokens => do
    let (lines, rest) ← entries most Entry.inModel most tokens
    let (variants, rest) ← closed .closeBrace (many .variant (variant most) most) rest
    return (.model name lines variants, rest)
  | .model :: .name union :: .equals :: .name first :: .bar :: tokens => do
    match ← separated most .bar name tokens with
    | (others, .openBrace :: rest) => let (lines, rest) ← braced most (· matches .require _) rest; return (.union union (first :: others) lines, rest)
    | (others, rest) => return (.union union (first :: others) [], rest)
  | .prove :: .name model :: .dot :: .name name :: rest => .ok (.prove model name, rest)
  | .constraints :: .name name :: .«for» :: .name model :: .openBrace :: tokens => do
    let (lines, rest) ← braced most Entry.inConstraints tokens; return (.constraints name (some model) lines, rest)
  | .constraints :: .name name :: .openBrace :: tokens => do
    let (lines, rest) ← braced most Entry.inConstraints tokens; return (.constraints name none lines, rest)
  | .protocol :: .name name :: .openBrace :: tokens => do
    let (lines, rest) ← braced most Entry.inProtocol tokens; return (.protocol name lines, rest)
  | tokens => fail "model, prove, constraints or protocol, with a name, is expected" tokens

def blocks : Nat → Parser Source
  | _, [] => .ok ([], [])
  | 0, tokens => fail "the end of the text is expected" tokens
  | left + 1, tokens => do
    let (first, rest) ← block most tokens
    let (others, rest) ← blocks left rest
    return (first :: others, rest)

end Parser

/-! ## The printer -/

def Count.token : Count → Token | .number n => .int n | .name s => .name s
def stepTokens (step : Nat) : List Token := if step = 1 then [] else [.step, .int step]

namespace Expr
def keyTokens : Option String → List Token | none => [] | some key => [.name key, .equals]

mutual
def tokens : Expr → List Token
  | .int value => [.int value]
  | .real value => [.real value]
  | .text value => [.text value]
  | .digest digits => [.digest digits]
  | .name s => [if s = "flag" then .flag else .name s]
  | .secret => [.«private»]
  | .secretUpTo low n step => .«private» :: (if low = step then [] else [.int low]) ++ .atMost :: .int n :: stepTokens step
  | .tap n => [.layer, .openBracket, .int n, .closeBracket, .dot, .name "input"]
  | .secretOf values => .«private» :: .openParenthesis :: ((argumentTokens values).tail ++ [.closeParenthesis])
  | .call s values => .name s :: .openParenthesis :: ((argumentTokens values).tail ++ [.closeParenthesis])
  | .list items => .openBracket :: ((marked .comma items).tail ++ [.closeBracket])
  | .group body => .openParenthesis :: (body.tokens ++ [.closeParenthesis])
  | .times count body => count.token :: .star :: body.tokens
  | .join parts => (marked .plus parts).tail
  | .choice parts => (marked .bar parts).tail
termination_by structural value => value
/-- Each item behind the mark. -/
def marked (mark : Token) : List Expr → List Token
  | [] => []
  | item :: items => mark :: item.tokens ++ marked mark items
termination_by structural items => items
def argumentTokens : List (Option String × Expr) → List Token
  | [] => []
  | (key, value) :: others => .comma :: (keyTokens key ++ value.tokens) ++ argumentTokens others
termination_by structural values => values
end
end Expr

namespace Formula
mutual
def tokens : Formula → List Token
  | .bit s => [.name s]
  | .not body => .not :: body.tokens
  | .group body => .openParenthesis :: (body.tokens ++ [.closeParenthesis])
  | .and parts => (marked .and parts).tail
  | .or parts => (marked .or parts).tail
termination_by structural formula => formula
def marked (mark : Token) : List Formula → List Token
  | [] => []
  | item :: items => mark :: item.tokens ++ marked mark items
termination_by structural items => items
end
end Formula

def Entry.tokens : Entry → List Token
  | .bounded low name high step => [.«private», .int low, .atMost, .name name, .atMost, .int high] ++ stepTokens step
  | .once name value => .«private» :: .name name :: value.elim [] (.equals :: ·.tokens)
  | .require value => .require :: value.tokens
  | .binding name value => .name name :: .equals :: value.tokens
  | .flag formula => .flag :: .equals :: formula.tokens

def braced (head : List Token) (entries : List Entry) (depth : Nat := 0) (more : List Line := []) : List Line :=
  (depth, head ++ [.openBrace]) :: entries.map (fun entry => (depth + 1, entry.tokens)) ++ more ++ [(depth, [.closeBrace])]
def Block.lines : Block → List Line
  | .model name entries variants => braced [.model, .name name] entries 0 (variants.flatMap fun x => braced [.variant, .name x.1] x.2 1)
  | .union name members entries => let head := .model :: .name name :: .equals :: (members.flatMap fun member => [.bar, .name member]).tail
    if entries = [] then [(0, head)] else braced head entries
  | .prove served name => [(0, [.prove, .name served, .dot, .name name])]
  | .constraints name (some served) entries => braced [.constraints, .name name, .«for», .name served] entries
  | .constraints name none entries => braced [.constraints, .name name] entries
  | .protocol name entries => braced [.protocol, .name name] entries

/-- Models, the line prove and blocks of constraints, or one protocol. -/
def Source.shaped : Source → Bool
  | [.protocol ..] => true
  | source => !source.isEmpty && ((source.dropWhile Block.isModel).dropWhile (· matches .prove ..)).all (· matches .constraints ..)

def largestFile : Nat := 262144

def Source.characters (source : Source) : List Char := spell (source.flatMap Block.lines)
/-- **The text of a tree.** -/
def print (source : Source) : String := .ofList source.characters
/-- The text of one value, without a line feed. -/
def Expr.print (value : Expr) : String := .ofList (spellLine value.tokens).dropLast

def parseCharacters (characters : List Char) : Except String Source :=
  let failure (message : String) (remaining : Nat) : Except String Source :=
    .error ("line " ++ toString (lineAt characters remaining) ++ ": " ++ message)
  if largestFile < characters.length then .error "the file has over 262,144 bytes" else
  match lex (largestFile + 1) characters with
  | .error remaining => failure "not a token" remaining
  | .ok tokens =>
    match Parser.blocks largestFile largestFile tokens with
    | .ok (source, _) =>
      if source.shaped then .ok source else .error "a file has models, prove and then constraints, or one protocol"
    | .error (message, remaining) => failure message (remainingAt (tokens.length - remaining) characters)
/-- **The tree of a text.** -/
def parse (text : String) : Except String Source := parseCharacters text.toList

end KL.Dsl
