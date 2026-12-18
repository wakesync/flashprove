-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The verifier on plain values: a tree of moves, and what it means that a run of the text plays it. -/
import Direct.World
import Direct.Wires
import Protocol.Program
noncomputable section
open scoped Classical ENNReal
namespace Readable.Direct
open KL Function FlashProve FlashProve.Compiler
/-- A reader's own arrays by number. -/
abbrev Holder := ℕ → Values

structure VouchedV where (numbers : List (List (List ℕ))) (read : List (List ArrV)) (said : List ArrV)
def _root_.Readable.Vouched.at (x : Vouched) (τ : Leaves F) : VouchedV := let v (y : Leaf) : ArrV := ⟨y.shape, τ y.id⟩; ⟨x.numbers, x.read.map (·.map v), x.said.map v⟩
inductive Tree
  /-- The verifier accepts, holding these arrays. -/
  | accept (result : List Values)
  /-- The text doesn't expand. -/
  | fail
  /-- A number that doesn't depend on the run: a choice, a name. -/
  | any (next : List ℕ → Tree)
  /-- next takes the array's number. -/
  | send (shape : List ℕ) (narrow sealed : Bool) (cover : CoverV) (next : ℕ → Values → Tree)
  | commit (n rows : ℕ) (narrow : Bool) (veil : Veil) (next : ℕ → Values → Tree)
  | query (oracle : ℕ) (word positions : Values) (t n rows : ℕ) (sealed : Bool) (next : ℕ → Values → Tree)
  | reveal (id : ℕ) (shape : List ℕ) (value : Values) (next : Values → Tree)
  | note (numbers : List ℕ) (next : Tree)
  | foretell (key numbers : List ℕ) (next : Tree)
  | vouch (x : VouchedV) (next : Tree)
  /-- A public array, of which this is true if keys and files are right. -/
  | given (fact : Values → Prop) (next : Values → Tree)
  /-- The proof names an array. -/
  | pick (id : ℕ) (shape : List ℕ) (next : Values → Tree)
  | ghost (step : Mind → Mind) (next : Tree)
  | own (passes : (ℕ → Values) → Prop) (next : Tree)
  /-- Coins may be read from here on, up to the next message. -/
  | toss (next : Tree)
  | strings (n : ℕ) (risk : ℚ≥0) (next : (ℕ → ℕ) → Tree)
  | check (passes : Prop) (next : Tree)
/-- Entries of narrow arrays are words. -/
def Narrow (narrow : Bool) (x : Values) : Prop := narrow → ∀ l, (x l).val < 2 ^ 64
def V.columns (f M : Values) (t n rows : ℕ) : Values := clip [t - 1, rows - 1] fun l => f (placeOf M n (l.headD 0) :: l.tail)
variable [Setting] {β : Type}
/-- By how much the chance, over the rest of this toss, that the goal is no longer enforced exceeds the risks of its runs. -/
def Tree.loss (goal : List Values → (Holder → Prop) → Prop) : Tree → ℝ≥0∞
  | accept result => if goal result ⊤ then 0 else 1
  | fail => 0
  | any next => ⨆ x, (next x).loss goal
  | send _ narrow _ _ next => if ∀ id x, Narrow narrow x → (next id x).loss goal = 0 then 0 else 1
  | commit _ _ narrow _ next => if ∀ id f, Narrow narrow f → (next id f).loss goal = 0 then 0 else 1
  | query _ f M t n rows _ next => ⨆ id, (next id (V.columns f M t n rows)).loss goal
  | reveal _ _ value next => (next value).loss goal
  | note _ next | ghost _ next | vouch _ next => next.loss goal
  | own passes next => next.loss fun result S => goal result (S ⊓ passes)
  | pick _ shape next => if ∃ x, (next (clip (tops shape) x)).loss goal = 0 then 0 else 1
  | foretell key x next => if Setting.future key = x then next.loss goal else 0
  | given fact next => ⨆ x, ⨆ _ : fact x, (next x).loss goal
  | toss next => if next.loss goal = 0 then 0 else 1
  | strings n risk next => mean (List.range n) (fun c => (next (rawOf [n] c 0)).loss goal) - up risk
  | check passes next => if passes then next.loss goal else 0
/-- **Round-by-round soundness**: against every prover the goal holds if the verifier accepts, but for the risks. -/
def Tree.Sound (goal : List Values → (Holder → Prop) → Prop) (t : Tree) : Prop := t.loss goal = 0

/-- The running claim, and a bound on the numbers of secrets. -/
structure State where
  known : F
  terms : ℕ × ℕ →₀ (Values → F)
  count : ℕ
  (unread : Option ℕ) (opened : Bool) (pending : List ℕ)
  reached : ℕ → ℕ := 0
def V (β : Type) := (β → State → Tree) → State → Tree
instance : Monad V where
  pure b k := k b
  bind m f k := m fun a => f a k
def listed (shape : List ℕ) (x : Main.Given) : Values := fun l => ((datumOf Setting.files Setting.layout x).val (tops shape) l : ℤ)
/-- The values of rows on (column, row) at n points, plus errors. -/
def coded (n length rows : ℕ) (points v errors : Values) : Values :=
  clip [n - 1, rows - 1] fun l => ∑ c ∈ Finset.range length, v [c, l.getD 1 0] * points [l.headD 0] ^ c + errors l
def _root_.Readable.Circuit.Holds (x : Circuit) (inputs : List Values) (outputs : Values) : Prop :=
  x.Law (x.addressIn (Setting.files x.file)) (fun r => (inputs.map (· [r])).sum) outputs
namespace V
def fail : V β := fun _ _ => .fail
def choice : V (List ℕ) := fun k s => .any (k · s)
def require (b : Prop) : V Unit := fun k s => if b then k () s else .fail
def fresh : V ℕ := fun k s => .any fun l => if s.count ≤ l.sum ∧ l.sum < 2 ^ 40 then k l.sum { s with count := l.sum + 1 } else .fail
def send (shape : List ℕ) (narrow : Bool) (cover : CoverV) : V LeafV := fun k s => if 0 ∈ shape then .fail else
  .send shape narrow false cover fun _ x => k { shape, entry := x } { s with unread := none }
def sendSealed (shape : List ℕ) (cover : CoverV) : V SealedV := fun k s => if 0 ∈ shape then .fail else
  .send shape false true cover fun id x => k ⟨⟨shape, x⟩, id⟩ { s with unread := none }
def commit (n rows : ℕ) (veil : Veil) (narrow : Bool) : V WordV := fun k s => if 0 < n ∧ n ≤ 2 ^ 35 ∧ 0 < rows then
  .commit n rows narrow veil fun id f => k ⟨{ id, n, rows }, f⟩ { s with unread := none } else .fail
def queryAs (sealed : Bool) (o : WordV) (M : LeafV) : V SealedV := fun k s => let t := M.shape.headD 0
  if M.shape = [t, o.n] ∧ 0 < t ∧ 0 < o.n ∧ 0 < o.rows then
    .query o.id o.word M t o.n o.rows sealed fun id x => k ⟨⟨[t, o.rows], x⟩, id⟩ { s with opened := true } else .fail
def query (o : WordV) (M : LeafV) : V LeafV := fun k => queryAs false o M fun x => k { toArrV := x.toArrV }
def reveal (x : SealedV) : V LeafV := fun k s => if x.shape = [] then .fail else .reveal x.id x.shape x.entry fun y => k { shape := x.shape, entry := y } s
def vouch (x : VouchedV) : V Unit := fun k s => .vouch x (k () s)
def note (numbers : List ℕ) : V Unit := fun k s => .note numbers (k () s)
def foretell (key numbers : List ℕ) : V Unit := fun k s => .foretell key numbers (k () s)
def hide (id : ℕ) (shape : List ℕ) : V (Option Values) := fun k s => .pick id shape (k · s)
def fixedArray (shape : List ℕ) (fact : Values → Prop) : V LeafV := fun k s => .given fact fun x => k { shape, entry := x } s
def given (shape : List ℕ) (x : Main.Given) : V LeafV := fixedArray shape (· = listed shape x)
def newTag (x : Values → Values) : V TagV := fresh >>= fun n => pure ⟨some n, x⟩
/-- A step of the prover alone. -/
def ghost (f : Mind → Mind) : V Unit := fun k s => .ghost f (k () s)
def checkOwn (a : (Own → LeafV) → ArrV) : V Unit := fun k s =>
  .own (fun mine => let b := a fun o => { shape := o.shape, entry := mine (o.number % (Setting.parameters.owns + 1)) }; ∀ l, In l (tops b.shape) → b l = 0) (k () s)
def toss : V Unit := fun k s => .toss (k () { s with unread := none, opened := false })
def newWork (bits : ℕ) : V Unit := fun k s => .toss (k () { s with unread := bits, opened := false })
def work (bits : ℕ) (pastOpenings : Bool) : V Unit := fun k s =>
  if s.unread.any (bits ≤ ·) && (pastOpenings || !s.opened) then k () s else newWork bits k s
def strings (n : ℕ) (risk : ℚ≥0) : V CoinV := fun k s => if 0 < n ∧ n ≤ 2 ^ 60 then .strings n risk fun x => k { size := n, raw := x } s else .fail
def coins (n : ℕ) (risk : ℚ≥0) : V CoinV := choice >>= fun pause =>
  (if pause = [] then work Setting.parameters.work false else newWork Setting.parameters.work) >>= fun _ => strings n risk
def made (k : CoinV) (how : Made) : V LeafV := fun next s => if 0 < k.size ∧ how.fits k.size then
  next ⟨⟨how.shape.map (· + 1), how.val Setting.ground.gen k.raw⟩, how⟩ s else .fail
def define (a : ArrV) : V LeafV := pure ⟨⟨a.shape, clip (tops a.shape) a⟩, none⟩
def check (a : ArrV) : V Unit := fun k s => .check (∀ l, In l (tops a.shape) → a l = 0) (k () s)
def addKnown (c : F) : V Unit := fun k s => k () { s with known := s.known + c }
def fixed (x : SecretV) : V Unit := fun k s => if x.key ∈ s.pending then .fail else k () { s with count := max s.count (x.key / 2 + 1) }
def newPending (shape : List ℕ) : V SecretV := fresh >>= fun n k s => k ⟨2 * n, shape, id, 0⟩ { s with pending := 2 * n :: s.pending }
def fix (x : SecretV) : V Unit := fun k s => if x.key ∈ s.pending then k () { s with pending := s.pending.filter (· ≠ x.key) } else .fail
def claim (x : SecretV) (w : Values → F) (power : ℕ) (upTo := x.stop) : V Unit := fixed x >>= fun _ k s =>
  k () { s with terms := s.terms + .single (x.key, power) fun y => w (x.entry y)
                reached := if power = 2 then update s.reached x.key (max upTo (s.reached x.key)) else s.reached }
def sameAll (as bs : List ℕ) : F := if as = bs then 1 else 0
def weightsOn (x : SecretV) (shape : List ℕ) (power : ℕ) : V ArrV := fun k s =>
  k ⟨shape, fun l => s.terms (x.key, power) (sameAll l)⟩ { s with terms := s.terms.erase (x.key, power) }
def absorb : V LeafV := fun k s => k ⟨⟨[], clip [] fun _ => s.known⟩, none⟩ s
def know (P : Prop) : V Unit := fun k s => .given (P ∧ · = 0) fun _ => k () s
def divideBy (c : F) : V F := pure (c ^ (prime - 2))
def reach (x : SecretV) : V ℕ := fun k s => k (s.reached x.key) s
def hasTerms (x : SecretV) (power : ℕ) : V Bool := fun k s => .any fun l =>
  if l ≠ [] ∨ s.terms (x.key, power) = 0 then k (l ≠ []) s else .fail
def noTermsLeft : V Unit := fun k s => if s.terms = 0 then k () s else .fail
end V

/-! ## Runs of the text -/
/-- The part of a transcript that the verifier runs. -/
structure Script where
  (steps : Array Step) (tosses : Array Toss) (checks : Array Claim) (covers : Array (ℕ × Covered)) (notes : Array (List ℕ)) (revealed : List ℕ)
  (foretold : List ℕ → Option (List ℕ)) (leaves : ℕ) (counts : Counts) (data : Array (ℕ × List ℕ × Main.Given)) (drawn : Array (ℕ × ℕ × Made))
  (kinds : Run.Kinds) (indexSteps : Array Step) (positions : ℕ) (fed : Array (ℕ × Leaf × ℕ)) (delegated : Option (ℕ × Circuit))
  record : Record := {}
  (marks : List Seen := []) (laid : List (List ℕ × Main.Given) := [])
def _root_.Readable.Transcript.script (s : Transcript) : Script := { s with foretold key := s.foretold[key]?, leaves := s.names.size }
namespace Script
variable (c : Script)
/-- The next number. -/
def next (narrow := false) : ℕ := 2 ^ 25 + c.counts.numbers % 2 ^ 31 + if narrow then 2 ^ 32 else 0
def computed : ℕ := 2 ^ 44 + 16 * c.leaves
def noted : Script := { c with leaves := c.leaves + 1 }
def named : Script := { c with leaves := c.leaves + 1, counts.numbers := c.counts.numbers + 1 }
def emit (x : Step) : Script := { c with steps := c.steps.push x, counts := c.counts.after 0 x, record := c.record.after x }
def cover (id : ℕ) (x : Covered) : Script := { c with covers := c.covers.push (id, x), record := c.record.cover id x }
/-- Nothing was sent since the last draw. -/
def hot : Bool := c.steps.foldl (fun hot x => match x with | .draw => true | .send .. | .commit .. => false | _ => hot) false
def last : Toss := c.tosses[c.tosses.size - 1]!
def run (n : ℕ) (use : Use) (risk : ℚ≥0) : Script :=
  { c with tosses := c.tosses.modify (c.tosses.size - 1) fun y => { y with runs := y.runs.push (n, use), risks := y.risks.push risk }
           counts := c.counts.run c.last.work n risk }
def Opened (o : ℕ) : Prop := ∃ id M s i r, .query id o M s i r ∈ c.steps
def Picked (id : ℕ) : Prop := ∃ shape, .ghost id (.such 0 shape []) ∈ c.steps
end Script
/-- The world in which this is seen, and this holds as well. -/
def World.and (ω : World) (new : List Seen) (p : (τ hid : Leaves F) → Coins F → (KL.Name → ℕ → ℕ) → Prop) : World :=
  { ω with has x := ω.has x ∧ p x.τ x.hid x.ρ x.raw, free x v i h a := ⟨ω.free x v i h a.1, a.2⟩, base x a := ω.base x a.1
           seen a := ω.seen a ∨ a ∈ new, first a h := .inl (ω.first a h) }
theorem World.le_and (ω : World) (new p) : ω ≤ ω.and new p := ⟨le_rfl, fun _ => And.left, fun _ => .inl, fun _ _ => id⟩
def World.shows (ω : World) (id : ℕ) (x : Values) (sealed := false) : World :=
  ω.and [if sealed then .sealed id else .leaf id] fun τ hid _ _ => (if sealed then hid else τ) id = x
def World.Holds (ω : World) (id : ℕ) (v : Values) : Prop := ω.seen (.leaf id) ∧ ∀ x, ω.has x → x.τ id = v
/-- The terms read what is seen or among more, and their free variables are among these. -/
def World.Scopes (ω : World) (vs : List Var) (ts : List KL.Term) (more : ℕ → Prop := ⊥) : Prop :=
  (∀ i ∈ ids ts, ω.seen (.leaf i) ∨ more i) ∧ (∀ k ∈ names ts, ∃ n, ω.seen (.coin k n)) ∧ (∀ t ∈ ts, t.free ⊆ vs) ∧ vs.Nodup
def Generates (kinds : Run.Kinds) : Prop := kinds ≠ [] → ∀ kind, kind % 2 ^ 24 < 2 ^ 22 → Setting.ground.gen kind = kinds.gen prime kind
def Script.Sized (c : Script) : Prop := ∀ a r body, c.indexSteps.back? = some (.define indexRows [a, r] body) → Setting.rows = r.top + 1
def Brought (i : ℕ) : Prop := ∃ n ≤ Setting.parameters.owns, i = ownNumber n
/-- An index's definitions read a few listed arrays that are the same for all batches, drawn ones, and each other. -/
def apartIndex (steps : Array Step) (data : Array (ℕ × List ℕ × Main.Given)) : Bool :=
  steps.all (fun | .define _ _ body => (ids body).all (2 ^ 25 ≤ ·) | _ => false) &&
    data.size ≤ 16 && data.all (!·.2.2 matches .first _ | .depth _)
/-- From script c on, in the world ω, the steps up to the last script play the tree; the result is held under these numbers. -/
inductive Plays (last : Script) (result : List ℕ) : Script → World → Tree → Prop
  | accept {ω out} : List.Forall₂ (fun i v => ω.Holds i v ∨ den ω (Picked.mk i) (some v)) result out → Plays last result last ω (.accept out)
  | any {c ω next} (x) : Plays last result c ω (next x) → Plays last result c ω (.any next)
  | tag {c ω next} (tags) : Plays last result c { ω with tags } next → Plays last result c ω next
  | send {c ω shape narrow sealed by' cover next} : 0 ∉ shape → Records ω by' cover → (let id := c.next narrow
      ∀ x, Plays last result ((c.named.emit (.send id (tops shape))).cover id by') (ω.shows id x sealed) (next id x)) →
      Plays last result c ω (.send shape narrow sealed cover next)
  | commit {c ω n rows rule narrow veil next} : (0 < n ∧ n ≤ 2 ^ 35 ∧ 0 < rows) ∧ rule = (if Setting.parameters.salted then 0 else if narrow = true ∧ veil.skip = 0 then 16 else 1) → (let id := c.next narrow
      ∀ f, Plays last result ((c.named.emit (.commit id n rows rule)).cover id (.oracle veil))
        (ω.and [.word id n rows] fun _ hid _ _ => hid id = f) (next id f)) → Plays last result c ω (.commit n rows narrow veil next)
  | query {c ω o M how f m t n rows sealed next} : 0 < t ∧ 0 < n ∧ 0 < rows → ω.seen (.word o n rows) → (∀ x, ω.has x → x.hid o = f) →
      ω.seen (.made M how) → ω.Holds M m → how = .spots n t ∨ (∃ cell, how = .cells n t cell) →
      (o = indexWord → how = .spots n t ∧ c.hot ∧ ¬c.Opened o) →
      (∀ y, Plays last result (c.named.emit (.query c.next o M (t - 1) (n - 1) (rows - 1))) (ω.shows c.next y sealed) (next c.next y)) →
      Plays last result c ω (.query o f m t n rows sealed next)
  | reveal {c ω id shape v next} : ω.seen (.sealed id) → (∀ x, ω.has x → x.hid id = v) →
      (∀ y, Plays last result { c with revealed := id :: c.revealed } (ω.shows id y) (next y)) → Plays last result c ω (.reveal id shape v next)
  | pick {c ω id shape next} : ¬c.hot → 13 ≤ id ∧ id ≠ 14 ∧ id < 2 ^ 23 → ¬c.Picked id → (∀ y, Plays last result (c.emit (.ghost id (.such 0 (tops shape) [])))
      (ω.and [.picked id] fun _ hid _ _ => hid id = y) (next y)) → Plays last result c ω (.pick id shape next)
  | tie {c ω z pre shape next} : c.steps.toList = pre ++ [.ghost 13 (.such 0 shape []), .draw] ∧ (z, 0, .points) ∈ c.last.made ∧ c.delegated = none →
      Plays last result c (ω.and [.tied z] ⊤) next → Plays last result c ω next
  /-- No run of the text makes this move. -/
  | mark {c ω a next} : ω.seen a → Plays last result { c with marks := a :: c.marks } ω next → Plays last result c ω next
  | vouch {c ω x y next} : (∀ z, ω.has z → x.at z.τ = y) ∧ (∀ l ∈ x.read.flatten ++ x.said, ω.seen (.leaf l.id)) →
      Plays last result { c with record.vouched := x :: c.record.vouched } ω next → Plays last result c ω (.vouch y next)
  | note {c ω l next} : Plays last result { c with notes := c.notes.push l } ω next → Plays last result c ω (.note l next)
  | foretell {c ω key l next} : c.foretold key = none → Plays last result { c with foretold := update c.foretold key (some l) } ω next →
      Plays last result c ω (.foretell key l next)
  | know {c ω} {P : Prop} {next} : (∀ x, ω.has x → P) → Plays last result c ω (next 0) → Plays last result c ω (.given (P ∧ · = 0) next)
  | hint {c ω f next} : Plays last result c ω next → Plays last result c ω (.ghost f next)
  | own {c ω vs ts passes next} : ω.Scopes vs ts Brought ∧ 0 < Setting.parameters.owns → (∀ x, ω.has x → (Claim.check x.τ x.ρ ⟨[], ts⟩ ↔ passes fun n => x.τ (ownNumber n))) →
      Plays last result { c with checks := c.checks.push ⟨[], ts⟩ } ω next → Plays last result c ω (.own passes next)
  | draw {c ω work next} : work ≤ 32 → Plays last result { c.emit .draw with counts := c.counts.after work .draw, tosses := c.tosses.push { work } } ω next →
      Plays last result c ω (.toss next)
  | strings {c ω n use risk next} : c.hot → c.tosses ≠ #[] → 0 < n → ((c.run n use risk).last.runs.toList.map (·.1)).sum < 2 ^ 60 →
      (c.run n use risk).last.risks.toList.sum + 1 / 2 ^ 160 ≤ 2 ^ c.last.work / 2 ^ 128 → (let k := (c.tosses.size - 1, c.last.runs.size)
      ∀ x, Plays last result (c.run n use risk) (ω.and [.coin k n] fun _ _ ρ raw => raw k = x ∧ ρ k = coinOf prime ∘ x) (next x)) →
      Plays last result c ω (.strings n risk next)
  | made {c ω n} {k : KL.Name} {how x next} : ω.seen (.coin k n) → how.fits n → (¬how matches .matrix ..) ∧ (∀ g, how.two = .far g → g = 3) → (∀ y, ω.has y → y.raw k = x) →
      Plays last result { c.named with record := c.record.make (c.next, how), tosses := c.tosses.modify k.1 fun t => { t with made := t.made.push (c.next, k.2, how) } }
        (ω.and [.leaf c.next, .made c.next how] fun τ _ _ _ => τ c.next = how.val Setting.ground.gen x) next → Plays last result c ω next
  | define {c ω vs body v next} : ω.Scopes vs body → (∀ x, ω.has x → bodyVal x.τ x.ρ vs [] body = v) →
      Plays last result (c.noted.emit (.define c.computed vs body)) (ω.shows c.computed v) next → Plays last result c ω next
  | ghost {c ω g v next} : (∀ i ∈ g.ids, ω.seen (.leaf i)) → ((Fact.is 0 g).told fun _ => true).isSome → (∀ x, ω.has x → g.val x.τ = v) →
      Plays last result (c.noted.emit (.ghost c.computed g)) (ω.shows c.computed v) next → Plays last result c ω next
  | check {c ω vs ts passes next} : ω.Scopes vs ts → (∀ x, ω.has x → (Claim.check x.τ x.ρ ⟨[], ts⟩ ↔ passes)) →
      Plays last result { c with checks := c.checks.push ⟨[], ts⟩ } ω next → Plays last result c ω (.check passes next)
  | feed {c ω x source next} : ω.seen (.leaf x.id) ∧ c.delegated = none → Plays last result { c with fed := c.fed.push (c.steps.size, x, source) } ω next →
      Plays last result c ω next
  | list {c ω shape x next} : Setting.parameters.lists x → Plays last result { c.noted with data := c.data.push (listedNumber Setting.parameters.delegates c.data.size, shape, x), laid := if isLayout x then c.laid ++ [(shape, x)] else c.laid } ω next → Plays last result c ω next
  | listed {c ω id shape x next} : (id, shape, x) ∈ c.data → (∀ y, Plays last result c (ω.shows id y) (next y)) →
      Plays last result c ω (.given (· = listed shape x) next)
  | drawn {c ω run how next} : (Setting.parameters.salted = false ∧ Setting.parameters.delegates) ∧ how matches .matrix .. → (∀ y, Plays last result { c.noted with drawn := c.drawn.push (c.computed, run, how) } (ω.shows c.computed y) (next y)) →
      Plays last result c ω (.given (· = how.val Setting.ground.gen (Setting.string run)) next)
  /-- The steps so far define the index, and later ones see only its word and answers. -/
  | index {c ω ω₀ n length rows body v} {kinds : Run.Kinds} {next : Values → Values → Tree} : c.tosses = #[] ∧ c.indexSteps = #[] ∧ c.checks = #[] ∧ c.fed = #[] ∧ c.delegated = none →
      ω₀ ≤ ω ∧ (∀ a, ω₀.seen a → a.first) ∧ c.marks = [] → (∀ x ∈ c.steps, x matches .define ..) → 0 < n ∧ 0 < length ∧ 0 < rows ∧ (n = 2 ^ 31 ∧ length = 2 ^ 27 ∧ rows ≤ 4096 ∧ (Setting.parameters.salted → kinds = [])) ∧ apartIndex (c.steps.push (.define 0 [] body)) c.data → (let vs : List Var := [⟨length - 1, 0⟩, ⟨rows - 1, 1⟩]
      ω.Scopes vs body ∧ ∀ x, ω.has x → bodyVal x.τ x.ρ vs [] body = v) →
      (∀ f a, Plays last result
        { c with steps := #[], indexSteps := c.steps.push (.define indexRows [⟨length - 1, 0⟩, ⟨rows - 1, 1⟩] body), kinds, positions := n }
        (ω₀.and [.word indexWord n rows, .leaf indexAns] fun τ hid _ _ => hid indexWord = f ∧ τ indexAns = a) (next f a)) →
      Plays last result c ω (.given (fun f => f = coded n length rows (Setting.start 0) v (Setting.start indexErrors) ∧
        Generates kinds ∧ Setting.rows = rows) fun f => .given (· = coded 2 length rows (Setting.start indexZ) v 0) (next f))
  | handOver {c ω} {X : Circuit} {ids more o next} : c.delegated = none → X.words = (if classed then some wordsNumber else none) → ¬c.hot → X.inputs = c.next :: ids → List.Forall₂ ω.Holds ids more →
      ω.Holds X.outputs o → (∀ y, Plays last result { c.named with delegated := some (c.steps.size, X), record.ahead := c.record.said } (ω.shows c.next y) (next y)) →
      Plays last result c ω (.given (fun y => Setting.parameters.direct ∨ X.Holds (y :: more) o) next)

def Tame (l : List ℕ) : Prop := Setting.parameters.lazy → ∀ i ∈ l, isHeld i
def World.advise (ω : World) (v : Values) : World := { ω.shows (2 ^ 41 + 8 * ω.advised) v with advised := ω.advised + 1 }
/-- The same in worlds that see advice (Direct/Acted). -/
inductive Acted (last : Script) (result : List ℕ) : Script → World → Tree → Prop
  | accept {ω out} : List.Forall₂ (fun i v => ω.Holds i v ∨ den ω (Picked.mk i) (some v)) result out → Acted last result last ω (.accept out)
  | any {c ω next} (x) : Acted last result c ω (next x) → Acted last result c ω (.any next)
  | tag {c ω next} (tags) : Acted last result c { ω with tags } next → Acted last result c ω next
  | send {c ω shape narrow sealed by' cover next} : 0 ∉ shape → Records ω by' cover → (let id := c.next narrow
      ∀ x, Acted last result ((c.named.emit (.send id (tops shape))).cover id by') (ω.shows id x sealed) (next id x)) →
      Acted last result c ω (.send shape narrow sealed cover next)
  | commit {c ω n rows rule narrow veil next} : (0 < n ∧ n ≤ 2 ^ 35 ∧ 0 < rows) ∧ rule = (if Setting.parameters.salted then 0 else if narrow = true ∧ veil.skip = 0 then 16 else 1) → (let id := c.next narrow
      ∀ f, Acted last result ((c.named.emit (.commit id n rows rule)).cover id (.oracle veil))
        (ω.and [.word id n rows] fun _ hid _ _ => hid id = f) (next id f)) → Acted last result c ω (.commit n rows narrow veil next)
  | query {c ω o M how f m t n rows sealed next} : 0 < t ∧ 0 < n ∧ 0 < rows → ω.seen (.word o n rows) → (∀ x, ω.has x → x.hid o = f) →
      ω.seen (.made M how) → ω.Holds M m → how = .spots n t ∨ (∃ cell, how = .cells n t cell) →
      (o = indexWord → how = .spots n t ∧ c.hot ∧ ¬c.Opened o) →
      (∀ y, Acted last result (c.named.emit (.query c.next o M (t - 1) (n - 1) (rows - 1))) (ω.shows c.next y sealed) (next c.next y)) →
      Acted last result c ω (.query o f m t n rows sealed next)
  | reveal {c ω id shape v next} : ω.seen (.sealed id) ∧ id < 2 ^ 34 → (∀ x, ω.has x → x.hid id = v) →
      (∀ y, Acted last result { c with revealed := id :: c.revealed } (ω.shows id y) (next y)) → Acted last result c ω (.reveal id shape v next)
  | pick {c ω id shape next} : ¬c.hot → 13 ≤ id ∧ id ≠ 14 ∧ id < 2 ^ 23 → ¬c.Picked id → (∀ y, Acted last result (c.emit (.ghost id (.such 0 (tops shape) [])))
      (ω.and [.picked id] fun _ hid _ _ => hid id = y) (next y)) → Acted last result c ω (.pick id shape next)
  | tie {c ω z pre shape next} : c.steps.toList = pre ++ [.ghost 13 (.such 0 shape []), .draw] ∧ (z, 0, .points) ∈ c.last.made ∧ c.delegated = none →
      Acted last result c (ω.and [.tied z] ⊤) next → Acted last result c ω next
  /-- No run of the text makes this move. -/
  | mark {c ω a next} : ω.seen a → Acted last result { c with marks := a :: c.marks } ω next → Acted last result c ω next
  | vouch {c ω x y next} : Setting.parameters.advice = false ∧ (∀ z, ω.has z → x.at z.τ = y) ∧ (∀ l ∈ x.read.flatten ++ x.said, ω.seen (.leaf l.id)) →
      Acted last result { c with record.vouched := x :: c.record.vouched } ω next → Acted last result c ω (.vouch y next)
  | note {c ω l next} : Acted last result { c with notes := c.notes.push l } ω next → Acted last result c ω (.note l next)
  | foretell {c ω key l next} : c.foretold key = none → Acted last result { c with foretold := update c.foretold key (some l) } ω next →
      Acted last result c ω (.foretell key l next)
  | advise {c ω v next} : Setting.parameters.lazy ∧ ω.advised < 2 ^ 32 → Acted last result c (ω.advise v) next → Acted last result c ω next
  | know {c ω} {P : Prop} {next} : (∀ x, ω.has x → P) → Acted last result c ω (next 0) → Acted last result c ω (.given (P ∧ · = 0) next)
  | hint {c ω f next} : Acted last result c ω next → Acted last result c ω (.ghost f next)
  | own {c ω vs ts passes next} : (Tame (ids ts) → ω.Scopes vs ts Brought) ∧ 0 < Setting.parameters.owns → (Tame (ids ts) → ∀ x, ω.has x → (Claim.check x.τ x.ρ ⟨[], ts⟩ ↔ passes fun n => x.τ (ownNumber n))) →
      Acted last result { c with checks := c.checks.push ⟨[], ts⟩ } ω next → Acted last result c ω (.own passes next)
  | draw {c ω work next} : work ≤ 32 → Acted last result { c.emit .draw with counts := c.counts.after work .draw, tosses := c.tosses.push { work } } ω next →
      Acted last result c ω (.toss next)
  | strings {c ω n use risk next} : c.hot → c.tosses ≠ #[] → 0 < n → ((c.run n use risk).last.runs.toList.map (·.1)).sum < 2 ^ 60 →
      (c.run n use risk).last.risks.toList.sum + 1 / 2 ^ 160 ≤ 2 ^ c.last.work / 2 ^ 128 → (let k := (c.tosses.size - 1, c.last.runs.size)
      ∀ x, Acted last result (c.run n use risk) (ω.and [.coin k n] fun _ _ ρ raw => raw k = x ∧ ρ k = coinOf prime ∘ x) (next x)) →
      Acted last result c ω (.strings n risk next)
  | made {c ω n} {k : KL.Name} {how x next} : ω.seen (.coin k n) → how.fits n → (¬how matches .matrix ..) ∧ (∀ g, how.two = .far g → g = 3) → (∀ y, ω.has y → y.raw k = x) →
      Acted last result { c.named with record := c.record.make (c.next, how), tosses := c.tosses.modify k.1 fun t => { t with made := t.made.push (c.next, k.2, how) } }
        (ω.and [.leaf c.next, .made c.next how] fun τ _ _ _ => τ c.next = how.val Setting.ground.gen x) next → Acted last result c ω next
  | define {c ω vs body v next} : (Tame (ids body) → ω.Scopes vs body) → (Tame (ids body) → ∀ x, ω.has x → bodyVal x.τ x.ρ vs [] body = v) →
      Acted last result (c.noted.emit (.define c.computed vs body)) (ω.shows c.computed v) next → Acted last result c ω next
  | ghost {c ω g v next} : (Tame g.ids → ∀ i ∈ g.ids, ω.seen (.leaf i)) → ((Fact.is 0 g).told fun _ => true).isSome → (Tame g.ids → ∀ x, ω.has x → g.val x.τ = v) →
      Acted last result (c.noted.emit (.ghost c.computed g)) (ω.shows c.computed v) next → Acted last result c ω next
  | check {c ω vs ts passes next} : (Tame (ids ts) → ω.Scopes vs ts) → (Tame (ids ts) → ∀ x, ω.has x → (Claim.check x.τ x.ρ ⟨[], ts⟩ ↔ passes)) →
      Acted last result { c with checks := c.checks.push ⟨[], ts⟩ } ω next → Acted last result c ω (.check passes next)
  | feed {c ω x source next} : ω.seen (.leaf x.id) ∧ c.delegated = none → Acted last result { c with fed := c.fed.push (c.steps.size, x, source) } ω next →
      Acted last result c ω next
  | list {c ω shape x next} : Setting.parameters.lists x → Acted last result { c.noted with data := c.data.push (listedNumber Setting.parameters.delegates c.data.size, shape, x), laid := if isLayout x then c.laid ++ [(shape, x)] else c.laid } ω next → Acted last result c ω next
  | listed {c ω id shape x next} : (id, shape, x) ∈ c.data ∧ Real id → (∀ y, Acted last result c (ω.shows id y) (next y)) →
      Acted last result c ω (.given (· = listed shape x) next)
  | drawn {c ω run how next} : (Setting.parameters.salted = false ∧ Setting.parameters.delegates) ∧ how matches .matrix .. → (∀ y, Acted last result { c.noted with drawn := c.drawn.push (c.computed, run, how) } (ω.shows c.computed y) (next y)) →
      Acted last result c ω (.given (· = how.val Setting.ground.gen (Setting.string run)) next)
  /-- The steps so far define the index, and later ones see only its word and answers. -/
  | index {c ω ω₀ n length rows body v} {kinds : Run.Kinds} {next : Values → Values → Tree} : c.tosses = #[] ∧ c.indexSteps = #[] ∧ c.checks = #[] ∧ c.fed = #[] ∧ c.delegated = none →
      ω₀ ≤ ω ∧ (∀ a, ω₀.seen a → ¬a.advised → a.first) ∧ c.marks = [] → (∀ x ∈ c.steps, x matches .define ..) → 0 < n ∧ 0 < length ∧ 0 < rows ∧ (n = 2 ^ 31 ∧ length = 2 ^ 27 ∧ rows ≤ 4096 ∧ (Setting.parameters.salted → kinds = [])) ∧ apartIndex (c.steps.push (.define 0 [] body)) c.data → (let vs : List Var := [⟨length - 1, 0⟩, ⟨rows - 1, 1⟩]
      Tame (ids body) → ω.Scopes vs body ∧ ∀ x, ω.has x → bodyVal x.τ x.ρ vs [] body = v) →
      (∀ f a, Acted last result
        { c with steps := #[], indexSteps := c.steps.push (.define indexRows [⟨length - 1, 0⟩, ⟨rows - 1, 1⟩] body), kinds, positions := n }
        ({ ω₀ with advised := ω.advised }.and [.word indexWord n rows, .leaf indexAns] fun τ hid _ _ => hid indexWord = f ∧ τ indexAns = a) (next f a)) →
      Acted last result c ω (.given (fun f => f = coded n length rows (Setting.start 0) v (Setting.start indexErrors) ∧
        Generates kinds ∧ Setting.rows = rows) fun f => .given (· = coded 2 length rows (Setting.start indexZ) v 0) (next f))
  | handOver {c ω} {X : Circuit} {ids more o next} : c.delegated = none → X.words = (if classed then some wordsNumber else none) → ¬c.hot → X.inputs = c.next :: ids → List.Forall₂ ω.Holds ids more →
      ω.Holds X.outputs o → (∀ y, Acted last result { c.named with delegated := some (c.steps.size, X), record.ahead := c.record.said } (ω.shows c.next y) (next y)) →
      Acted last result c ω (.given (fun y => Setting.parameters.direct ∨ X.Holds (y :: more) o) next)

def Steady (seen : Seen → Prop) (x y : Point) : Prop := (∀ i, seen (.leaf i) → x.τ i = y.τ i) ∧ ∀ k n, seen (.coin k n) → x.ρ k = y.ρ k
theorem Steady.or {a b x y} (h : Steady a x y) (g : Steady b x y) : Steady (fun z => a z ∨ b z) x y :=
  ⟨fun i m => m.elim (h.1 i) (g.1 i), fun k n m => m.elim (h.2 k n) (g.2 k n)⟩
def World.Keeps (ω : World) (x : Step) : Prop := ∀ id vs body, x = .define id vs body → Tame (ids body) → ω.Scopes vs body ∧ ∀ y, ω.has y → y.τ id = bodyVal y.τ y.ρ vs [] body
theorem World.Scopes.mono {ω ω' : World} {vs ts} (h : ω.Scopes vs ts) (le : ω ≤ ω') : ω'.Scopes vs ts :=
  ⟨fun i m => (h.1 i m).imp_left (le.2.2.1 _), fun k m => (h.2.1 k m).imp fun _ => le.2.2.1 _, h.2.2⟩
theorem World.Keeps.mono {ω ω' : World} {x} (h : ω.Keeps x) (le : ω ≤ ω') : ω'.Keeps x :=
  fun _ _ _ e t => (h _ _ _ e t).imp (·.mono le) fun g y m => g y (le.2.1 y m)
/-- The transcript's running claim and notes mean this state. -/
structure Means (ω : World) (s : Transcript) (st : State) : Prop where
  level : ω.level = 0 ∧ ∀ v, ¬ω.seen (.var v)
  parameters : s.toParameters = Setting.parameters
  plain : s.late = none ∧ ω.advised = s.advised.size ∧ (s.share != 0) = classed ∧ s.modulus = none ∧ s.classed = classed
  handed : s.handed = s.delegated.isSome
  reached : ∀ k, s.reached.getD k 0 = st.reached k
  unread : s.answered = !s.script.hot ∧ (s.script.hot → s.tosses ≠ #[]) ∧ s.unread = st.unread ∧ s.opened = st.opened
  count : st.count ≤ s.count ∧ s.pending = st.pending ∧ ∀ n, s.count ≤ n → ω.tags n = none
  toss : let t := s.script.last; s.bits = t.work ∧ t.runs.size ≤ s.drawnHere ∧ (t.runs.toList.map (·.1)).sum = s.drawnHere ∧
    t.risks.toList.sum * 2 ^ 200 ≤ (s.riskHere : ℚ≥0)
  index : (s.script.Opened indexWord → s.indexOpened) ∧ ∀ id, s.script.Picked id → id ∈ s.picked
  data : ∀ q ∈ s.data, Real q.1
  early : s.names = #[] ∧ s.steps = #[] ∧ s.indexSteps = #[] ∧ s.data = #[] → ∀ a, ω.seen a → ¬a.advised → a.first
  known : ∃ l, den ω s.known.toList l ∧ l.sum = st.known
  terms : ∀ k, ∃ l, den ω (s.terms.getD k #[]).toList l ∧ ∀ y, (l.map (· y)).sum = st.terms k y
  defined : ∀ vs ts id, s.defined[(0, vs, ts)]? = some id → Itself id ∧ ω.seen (.leaf id) ∧
    ∀ x, ω.has x → x.τ id = bodyVal (overP.T x.τ) (overP.C x.τ x.ρ) vs [] ts
  binary : ∀ vs ts id, s.defined[(1, vs, ts)]? = some id → Itself id ∧ ω.seen (.leaf id) ∧ ∀ x, ω.has x → x.τ id = (Ghost.sum vs ts).val x.τ
  late : ∀ q vs ts id, 2 ≤ q → s.defined[(q, vs, ts)]? = some id → Itself id ∧ ω.seen (.leaf id) ∧
    ∀ x, ω.has x → x.τ id = (sumIn q vs ts).val x.τ
  advised : ∀ (k : ℕ) a, s.advised[k]? = some (some a) → 0 ∉ a.shape ∧ ∃ b, den ω a b ∧ den ω (Leaf.mk (2 ^ 41 + 8 * k) a.shape) ⟨⟨b.shape, clip (tops b.shape) b⟩, none⟩
  steady : ∀ x y, ω.has x → ω.has y → Steady ω.seen x y
  steps : ∀ x ∈ s.steps, ω.Keeps x
  laid : ∀ q ∈ s.laid, ∃ a ∈ s.data, a.2 = q

/-- A monad of the text and its twin. -/
class MonadSem (m : Type → Type) (m' : outParam (Type → Type)) [Monad m] [outParam (Monad m')] where
  sem (α β) [Sem α β] : Sem (m α) (m' β)
  pure {α β} [Sem α β] {ω a b} : den ω a b → (sem α β).den ω (pure a) (pure b)
  bind {α β α' β'} [Sem α β] [Sem α' β'] {ω x y f g} : (sem α β).den ω x y →
    (∀ ω', ω ≤ ω' → ∀ a b, den ω' a b → (sem α' β').den ω' (f a) (g b)) → (sem α' β').den ω (x >>= f) (y >>= g)
instance (priority := low) {m m' α} [Monad m] [Monad m'] [MonadSem m m'] [Sem α β] : Sem (m α) (m' β) := MonadSem.sem α β
def Acts {α} [Sem α β] (ω : World) (m : P α) (v : V β) : Prop :=
  ∀ ω', ω ≤ ω' → ∀ s st a s' k last result, Means ω' s st → m s = .ok a s' →
    (∀ ω'', ω' ≤ ω'' → ∀ b st', den ω'' a b → Means ω'' s' st' → Acted last result s'.script ω'' (k b st')) →
    Acted last result s.script ω' (v k st)
instance : MonadSem P V where
  sem _ _ := ⟨Acts, fun h g _ h' => g _ (h.trans h')⟩
  pure h ω' le s st a s' k _ _ means run go := by cases run; exact go _ le_rfl _ _ (Sem.mono le h) means
  bind {_ _ _ _ _ _ _ x _ f _} h g ω' le s st a s' k _ _ means run go := by
    cases e : x s with
    | error => simp [bind, EStateM.bind, e] at run
    | ok c t => exact h _ le _ _ _ _ _ _ _ means e fun ω'' le' b st' d m => g _ (le.trans le') _ _ d _ le_rfl _ _ _ _ _ _ _ m
                  (by simpa [bind, EStateM.bind, e] using run) fun _ l => go _ (le'.trans l)
instance : MonadSem W V where
  sem _ _ := ⟨fun ω m => Acts ω (monadLift m), fun h g _ h' => g _ (h.trans h')⟩
  pure h := MonadSem.pure (m := P) h
  bind h g := MonadSem.bind (m := P) h g
instance {m m' σ σ'} [Monad m] [Monad m'] [MonadSem m m'] [Sem σ σ'] : MonadSem (StateT σ m) (StateT σ' m') where
  sem α β := inferInstanceAs (Sem (σ → m (α × σ)) (σ' → m' (β × σ')))
  pure h _ le _ _ d := MonadSem.pure ⟨Sem.mono le h, d⟩
  bind h g _ le _ _ d := MonadSem.bind (h _ le _ _ d) fun _ le' _ _ e => g _ (le.trans le') _ _ e.1 _ le_rfl _ _ e.2
instance : MonadSem Id Id := ⟨fun _ _ h => h, id, fun h g => g _ le_rfl _ _ h⟩
end Readable.Direct
