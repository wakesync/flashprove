-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslTie.lean: the check that a key's files are those of a spec and its parameters. -/
import KL.ReadConstraints
import KL.DslGuards
import KL.DslCheck
import KL.DslOuter
import KL.DslAngles
import KL.Walk
import KL.BlockApart
import KL.CardsRoom
import KL.KlvPin
import KL.CommitText
namespace KL.Dsl
open StatementLanguage (Policy Learned BatchShape)
open KL.Klv KL.Bridge
/-- A spec with the bytes of its files, the parameters and one of their keys. -/
structure Inputs where
  (spec : Spec) (parameters key : Value)
  data : List String
  given : Option (List (String × Value)) := none
namespace Inputs
variable (x : Inputs)
/-- What the files hold, unless it is given as a term. -/
def contents : List (String × Value) := match x.given with | some l => l | none => readFiles x.data
theorem contents_eq {x : Inputs} (h : x.given = none) : x.contents = readFiles x.data := by rw [contents, h]
/-- The model and the block that this key proves. A judge has a key of its own. -/
def own : Spec := x.spec.inner
def guards : Safeguards := x.own.guards
/-- **What the semantics read.** Parameters and key aren't in it. -/
def read : Spec := x.own.resolved x.contents
/-- The bytes of the tokenizer. -/
def tokens : String := match x.guards.tokenizer.filled x.contents with | .atom (.text bytes) => bytes | _ => ""
def rule : StatementLanguage.ScoredRule := decodingRule x.own x.key
/-- The decoding rule of the spec without its judges lists this score and takes this temperature. -/
def Lists (r : Ends.Request) : Prop := x.own.decoding.lists r.scoreClass ∧ r.temperature ≤ x.own.decoding.hottest
/-- The rows of the longest request, with question and prompt. -/
def rows : ℕ := x.rule.maximumLength + (x.guards.asked + x.guards.ahead)
def batch : BatchShape := let spans := ((x.key.field "length").number + 1) / 32; let count := (x.key.field "slots").number
  if x.guards.prompted.isSome then { places := count / 2 } else if (x.parameters.field "batching").isWord "shared" then { places := count * spans, chunks := some ⟨count, spans, 5⟩ } else { places := count }
variable (T : Papers) (L : Setup) (text : String)
/-- What the keys show a client beyond its request, but for the proofs of a judge. -/
def shown : List String := let seen (y : Learned) (word : String) := if y ∈ Says.learnt T L then [word] else []
  ["batch_count", "places"] ++ seen .otherLengthClasses "lengths" ++ seen .mode "program" ++ "renewals" :: if (x.parameters.field "linked").isWord "none" then [] else ["roots"]
def whole : Prop := (keyText x.spec x.parameters x.key).toOption = some text ∧ x.key ∈ (x.parameters.field "keys").items
def filed : Prop := ∀ digits ∈ x.own.files, (x.contents.lookup digits).isSome
def checked : Prop := (x.given.isNone → (x.spec.check x.contents x.parameters).toOption.isSome) ∧ x.spec.outerFaults = [] ∧ (x.given.isNone → x.read.turnsClear) ∧ (x.own.filled x.contents).turnsFound ∧ x.spec.paired.toOption.isSome
def keyed : Prop := let made := x.parameters.field "commitment"
  ((made.field "security").number = 128 ∧ (made.field "cards").number = 8 ∧ (made.field "toy").isWord "false") ∧ (x.guards.prompted.isSome → (x.parameters.field "batching").isWord "whole" ∧ (x.key.field "slots").number % 2 = 0)
def batched : Prop := (Says.rule T.terms (Says.rows T L) = x.rule ∧ (Says.stated T L text).batch = some x.batch) ∧ (x.parameters.field "shown").items.erase (.word "pairs") = (x.shown T L).map .word
def walked : Prop := (x.read.derives T L (Says.Further.ofText T L text "").fixes).toOption.isSome ∧
  (L.lineup matches .ten _ | .every .. → ∀ family ∈ x.read.families, ∀ y ∈ family.value.parts, y.isNode "RoPE" → y.field "theta" = .atom (.real (.of false (Says.baseOf text))))
/-- Only programs with public numbers tell of clamps. -/
def manner : Prop := T.terms.toManner.computing = { x.guards.manner x.spec.vocab (L.lineup matches .ten _ | .every ..) with start := x.spec.start } ∧ T.terms.anchored
def scores : Prop := let d := x.own.decoding; ((d.known ∧ d.score.isSome) ∧ d.hottest ≤ 320) ∧ (T.scores < 2 ^ 42 ∧ ∀ c < 42, T.scores.testBit c = d.lists c) ∧ T.hottest = d.hottest
/-- The stock safeguard reveals all eight. -/
def reveals : Prop := let X := Says.Further.ofText T L text ""; let n := x.spec.vocab
  (X.shown.map (Policy.named X.flags) ++ X.policy.toList ++ [.bit X.last] = x.guards.revealed.map (renamed x.guards.innerName) ∧ ∀ p ∈ x.guards.revealed, ∀ name ∈ p.names, X.place (x.guards.innerName name) = x.guards.place n name) ∧
  ((∀ P ∈ pair T L, Says.stock P.ends) → Says.Legible (Says.stated T L text) ∨ Says.Legible (Says.Menu.stated T L text) → ∀ all < 256, x.guards.shown n all = all)
def spelt : Prop := let X := Says.Further.ofText T L text x.tokens; X.expressions ≠ [] → X.takes T L text
def ordered : Prop := let told := x.guards.inner.reveal; x.guards.inner.revealed = told.dropLast.map (Policy.named x.guards.inner.formulas) ++ told.getLast?.toList.map .bit
def sized : Prop := (∀ P ∈ pair T L, (P.ends.added = x.guards.asked + x.guards.ahead ∧ x.rows ≤ Says.room P.ends) ∧ P.ends.vocabulary = x.spec.vocab ∧ P.ends.start = x.spec.start) ∧
  (L.lineup matches .menu .. → x.rows ≤ Says.rows T L) ∧ x.rows ≤ x.read.context
def framed : Prop := T.states = Says.digest text.toUTF8.toList ∧ (x.spec.modelAlone.text.toOption.any fun a => Says.Last (Says.modelFrame T L) (tag ++ a)) ∧
  x.own.guardText.toOption.any fun a => Says.Last T.guard.frame (tag ++ a) ∧ (readBlocks a).toOption = some x.own.blocks
/-- A judge has a key, and its proofs show which texts it read. -/
def judged : Prop := let key := x.parameters.field "judge_key"
  (x.spec.judges = [] ↔ key.isWord "none") ∧ (x.spec.judges = [] ↔ .word "pairs" ∉ (x.parameters.field "shown").items) ∧ x.spec.outerOffered.toOption.isSome ∧ x.spec.outerBits.all (·.front.isLower) ∧
    ∀ j ∈ x.spec.judges, j.2.max_input ≤ (key.field "length").number
instance : Decidable x.judged := by unfold judged; infer_instance
/-- Resolving keeps sizes, start token and decoding rule, keys leave room for the added tokens alone, a score is listed, and variants are the short and the long function of one frame. -/
def _root_.KL.Dsl.Spec.readsPlainly (spec : Spec) (contents : List (String × Value)) : Bool := let own := spec.inner; let read k := Spec.resolved { own with proves := k } contents; let text := read spec.proves
  ((∀ t ∈ text.blocks, ∀ y ∈ t.items, y.2 matches .node ..) ∧ (text.vocab = own.vocab ∧ own.vocab ≤ 2 ^ 32 ∧ text.start = own.start ∧ text.decoding = own.decoding) ∧
    own.guards.asked + own.guards.ahead ≤ ((text.blocksIn 0).map (·.addedTokens)).sum + 1 ∧ ∃ c < 42, own.decoding.lists c) ∧
  ((∀ x ∈ spec.families, x.variants = []) ∨ spec.proves ∈ [some 0, some 1] ∧ (read (some 0)).shelf = (read (some 1)).shelf ∧
    (read (some 0)).walk.toOption.any fun a => (read (some 1)).walk.toOption.any fun b => ¬a.afar ∧ b.afar ∧ a.framed.bytes = b.framed.bytes)
def headed : Prop := x.spec.modelAlone.text.toOption.any fun a => Says.headed T (tag ++ a) (tag ++ commitmentText x.parameters)
instance : Decidable (x.headed T) := by unfold headed; infer_instance
instance : Decidable (x.whole text) := by unfold whole; infer_instance
instance : Decidable x.filed := by unfold filed; infer_instance
instance : Decidable x.checked := by unfold checked; infer_instance
instance : Decidable x.keyed := by unfold keyed; infer_instance
instance : Decidable (x.batched T L text) := by unfold batched; infer_instance
instance : Decidable (x.walked T L text) := by unfold walked; infer_instance
instance : Decidable (x.manner T L) := by unfold manner; infer_instance
instance : Decidable (x.scores T) := by unfold scores; infer_instance
instance : Decidable (x.reveals T L text) := by unfold reveals; infer_instance
instance : Decidable (x.spelt T L text) := by unfold spelt; infer_instance
/-- The files change nothing in the join but the tokenizer. -/
def sits : Prop := (x.read.decoding = x.own.decoding ∧ { x.read.guards with tokenizer := x.guards.tokenizer } = x.guards ∧ x.read.vocab = x.spec.vocab) ∧ Eval.seated T L text x.tokens x.read
instance : Decidable (x.sits T L text) := by unfold sits; infer_instance
instance : Decidable x.ordered := by unfold ordered; infer_instance
instance : Decidable (x.sized T L) := by unfold sized; infer_instance
instance : Decidable (x.framed T L text) := by unfold framed; infer_instance
/-- **The tie** of the pinned files to the two inputs. -/
structure Ties : Prop where
  /-- The text is the canonical form of the spec and of the parameters at this key. -/
  whole : x.whole text
  /-- Program and frames name it, the model block and the constraints block. -/
  framed : x.framed T L text
  /-- Each file is there, under the digest of its bytes. -/
  filed : x.filed
  checked : x.checked
  keyed : x.keyed
  /-- Length, slots and what a batch shows are the key's. -/
  batched : x.batched T L text
  sized : x.sized T L
  /-- The rules on the model are those that the text gives. -/
  walked : x.walked T L text
  /-- The rules read the constraints' numbers as the text says, take the listed scores, and reveal the listed bits. -/
  manner : x.manner T L
  scores : x.scores T
  reveals : x.reveals T L text
  ordered : x.ordered
  /-- Public expressions are tested on the spec's own tokenizer. -/
  spelt : x.spelt T L text
  /-- Each item is the detector at its place. -/
  seated : x.sits T L text
  /-- The values of the blocks can be read off the committed rows. -/
  readable : Blocks.readFaults T L = []
  /-- And all have places of their own. -/
  roomy : Eval.roomFaults T L text x.read = []
  /-- The commit texts name the commitment's parameters, and nothing else beside the blocks. -/
  headed : x.headed T
  /-- The commitment has room for each member. -/
  holds : Cards.holdsAll T L
  judged : x.judged
  plain : x.spec.readsPlainly x.contents
def ties : Bool := x.whole text ∧ x.judged ∧ x.spec.readsPlainly x.contents ∧ x.headed T ∧ x.framed T L text ∧ x.filed ∧ x.checked ∧ x.keyed ∧ x.batched T L text ∧ x.sized T L ∧ x.walked T L text ∧ x.manner T L ∧ x.scores T ∧ x.reveals T L text ∧ x.ordered ∧
  x.spelt T L text ∧ x.sits T L text ∧
  Blocks.readFaults T L = [] ∧ Eval.roomFaults T L text x.read = [] ∧ Cards.holdsAll T L
@[noinline] def part (name : String) (f : Unit → Bool) : Task Bool := .spawn (prio := .dedicated) fun _ => let y := f (); dbgTrace s!"tie, {name}: {y}" fun _ => y
def tiesAbreast : Bool := x.whole text && [part "text" fun _ => x.judged ∧ x.headed T ∧ x.framed T L text ∧ x.filed ∧ x.keyed ∧ x.scores T ∧ x.ordered, part "plain" fun _ => x.spec.readsPlainly x.contents, part "check" fun _ => x.checked,
  part "batch" fun _ => x.batched T L text, part "sizes" fun _ => x.sized T L, part "manner" fun _ => x.manner T L,
  part "walk" fun _ => x.walked T L text, part "reveal" fun _ => x.reveals T L text, part "steps" fun _ => x.spelt T L text,
  part "seats" fun _ => x.sits T L text, part "values" fun _ => Blocks.readFaults T L = [], part "places" fun _ => Eval.roomFaults T L text x.read = [],
  part "room" fun _ => Cards.holdsAll T L].all (·.get)
attribute [local irreducible] whole judged headed framed filed checked keyed batched sized manner scores walked reveals ordered spelt Spec.readsPlainly Blocks.readFaults Eval.roomFaults Cards.holdsAll in
@[csimp] theorem ties_eq : @ties = @tiesAbreast := by
  funext x T L text; rw [Bool.eq_iff_iff]; simp only [ties, tiesAbreast, part, Task.spawn, dbgTrace, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]; tauto
theorem ties_sound {T L text} (h : x.ties T L text) : x.Ties T L text := by replace h := of_decide_eq_true h; casesm* _ ∧ _; constructor <;> with_reducible assumption
/-- Untrusted: the parts that fail. -/
def fault : String := let why (e : Except String Unit) (other : String) := match e with | .error why => why | .ok _ => other
  let rows := Blocks.readFaults T L ++ Eval.roomFaults T L text x.read; let rule := Says.rule T.terms (Says.rows T L); let fails (p : Prop) [Decidable p] (s : Unit → String) := if p then [] else [s ()]
  let all := [fails (x.framed T L text) fun _ => "program or frames name another spec, model block or block of constraints",
    fails (x.headed T) fun _ => s!"the commit texts don't begin as those of {commitmentText x.parameters}, or a text of an index names its digest otherwise",
    fails x.judged fun _ => "judge_key and pairs come just with a Judge; one is offered, with a small first letter, max_input within judge_key, and a flag of at most 12 levels",
    fails (x.spec.readsPlainly x.contents) fun _ => "no score is listed, or the variants aren't the short and the long function of one frame",
    fails x.filed fun _ => "a file hasn't the digest that names it",
    fails x.checked fun _ => why (x.spec.check x.contents x.parameters *> x.spec.paired) (x.spec.outerFaults.headD "theta gives an angle too near a tie of the rounding"),
    fails (x.batched T L text) fun _ => s!"the files take texts to {rule.maximumLength} tokens of {rule.vocabulary} (spec: {x.rule.maximumLength} of {x.rule.vocabulary}) in {T.slots} places and show {x.shown T L}",
    fails (x.sized T L) fun _ => "other sizes in the files",
    fails (x.walked T L text) fun _ => why (x.read.derives T L (Says.Further.ofText T L text "").fixes) "two values of theta",
    fails (x.manner T L) fun _ => "the rules read the constraints otherwise than the spec",
    fails (x.scores T) fun _ => "no Scored, or other scores or temperatures than the spec lists",
    fails (x.spelt T L text) fun _ => "the public steps aren't those of the expressions on this tokenizer",
    fails (x.sits T L text) fun _ => "an item of the constraints isn't the key's detector at its place",
    fails (rows = []) fun _ => s!"the rows of the constraints: {rows.take 3}",
    fails (x.reveals T L text ∧ x.ordered) fun _ => "the rules reveal other bits than the spec"].flatten
  let last := "security isn't 128, cards isn't 8, toy is set, or a Classifier has shared or odd slots"
  if all = [] then (if x.keyed then s!"no room for all members: {(Cards.memberFaults T L).take 9}" else "all ties but this: " ++ last) else "; ".intercalate (all ++ fails x.keyed fun _ => last)
/-- **Spec and parameters are those of the files**, word for word. -/
def Prepared (spec : Files) (parameters : String) : Prop := ∃ given, readSpec spec = .ok x.spec ∧ readProtocol parameters = .ok given ∧ x.parameters = .node "protocol" given ∧ x.data = spec.data ∧ x.given = none
theorem Prepared.one {x y : Inputs} {spec parameters} (a : x.Prepared spec parameters) (b : y.Prepared spec parameters) : (x.spec = y.spec ∧ x.read = y.read) ∧ x.parameters = y.parameters := by
  obtain ⟨_, a₁, a₂, a₃, a₄⟩ := a; obtain ⟨_, b₁, b₂, b₃, b₄⟩ := b
  cases a₂.symm.trans b₂; have e := Except.ok.inj (a₁.symm.trans b₁); exact ⟨⟨e, by rw [read, own, e, contents_eq a₄.2, a₄.1, ← b₄.1, ← contents_eq b₄.2]; rfl⟩, a₃.trans b₃.symm⟩
theorem prepared_iff {spec parameters} : x.Prepared spec parameters ↔ ∃ fields, readTied spec parameters = .ok (x.spec, fields) ∧ x.parameters = .node "protocol" fields ∧ x.data = spec.data ∧ x.given = none := by
  refine ⟨fun ⟨_, a, b, c⟩ => ⟨_, by rw [readTied, a, b]; rfl, c⟩, fun ⟨_, h, d⟩ => ?_⟩
  obtain ⟨_, a, h⟩ := bind_ok h; obtain ⟨_, b, h⟩ := bind_ok h; cases h; exact ⟨_, a, b, d⟩
end Inputs
/-- The inputs that the texts give, one for each key. -/
def inputsOf (spec : Files) (parameters : String) : List Inputs := match readTied spec parameters with
  | .ok (s, fields) => ((Value.node "protocol" fields).field "keys").items.map (⟨s, .node "protocol" fields, ·, spec.data, none⟩)
  | _ => []
/-- **klv keep with spec=**: the key whose text the pinned files state. -/
def tiedKey (pin : ByteArray) (texts : Main.Sources) (text : String) (spec : Files) (parameters : String) : Option Inputs :=
  Main.pinned none (fun T laid => (inputsOf spec parameters).find? (·.ties T (laidBy laid) text)) pin texts
/-- Untrusted: why no key ties. -/
def whyUntied (pin : ByteArray) (texts : Main.Sources) (text : String) (spec : Files) (parameters : String) : String :=
  Main.pinned "the texts can't be read" (fun T laid => ((inputsOf spec parameters).find? (·.whole text)).elim "spec= isn't the canonical text at one of the keys" (·.fault T (laidBy laid) text)) pin texts
/-- Untrusted: the two inputs in a key's text, and the digest of its tokenizer. -/
def partsOf (text : String) : String × String := let lines := (text.splitOn "\n").tail.span (!·.startsWith "protocol "); ("\n".intercalate lines.1, "\n".intercalate lines.2)
def tokenizerIn (text : String) : Option String := (readKey text).toOption.bind (·.1.inner.guards.tokenizer.files.head?)
end KL.Dsl
