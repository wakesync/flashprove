-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Model.lean: a body with its two ends and a safeguard, as a function: logits, the claim, the verdict (spec/ENDS.md, sections 3, 4 and 6). -/
import KL.SpecLimits
import KL.Bent
namespace KL.Ends
open Finset FlashProve Spec

/-- The values of a body and of its marks. -/
structure Working where
  out : Tensors → (ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ
  probed : Tensors → (ℕ → ℕ → ℤ) → ℕ → ℕ → ℕ → ℤ
  (capped held : Tensors → (ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ)
/-- The vocabulary has owners x blocks x entries x 32 lines. A logit leaves out the low bits of the head's sum. -/
structure Model extends Terms, Batch where
  body : Body
  (used blocks entries low width atOnce clear patterns levelBits headCap longest verdictBits : ℕ)
  /-- The limbs of the room under a line's cap; whether the embedding has all numbers of three bytes, shown by four limbs of six bits. -/
  capLimbs : ℕ := 5
  bytes : Bool := false
  /-- Lines between the probes and the safeguard's numbers, for a deeper branch. -/
  spare : ℕ := 0
  /-- The head's first turn has fewer slots. -/
  eased : Bool := false
  /-- The head cuts its lines into other parts, blocks and entries; the body's format caps them, by the code of the head's inputs. -/
  ownCut : Option (ℕ × ℕ × ℕ) := none
  gauged : Bool := false
  /-- A word scales the head's sums, and the embedding's range is shown by sets. -/
  gained : Bool := false
  /-- The body's tables have 8,192 rows. -/
  lasts : Bool := false
  /-- A word says whether the head's sums go through the curve of KL/Bent. -/
  bent : Bool := false
  /-- The cards that share the vocabulary. A spread request lies on all of them in equal runs, and counts as one slot of one card. -/
  owners : ℕ := cards
  spread : Bool := false
  /-- Committed bits name the unused tokens; a rule of its own makes the lines from used on zero. -/
  (framed zeroed : Bool)
  /-- The marks of the body's clamps. -/
  limits : Limits := {}
  /-- So many last words are laid only if the head has a turn for each, or never; the last word takes their marks. -/
  late : ℕ := 0
  settled : Bool := false
  /-- Requests of so many rows leave the last one shut. -/
  closes : ℕ := 0
  /-- What the rules force there, if it isn't the function. -/
  real : Option Working := none
  /-- The bits in which a classifier's word differs from the all-clear word. -/
  differs : ℕ := 0
  /-- The least and the most of an entry. -/
  (embedding head : ℤ × ℤ)
namespace Model
variable (S : Model) (w g : Tensors)
def lines : ℕ := S.owners * S.blocks * S.entries * 32
abbrev byCard : ℕ × ℕ × ℕ := (S.owners, S.blocks, S.entries)
def cut : ℕ × ℕ × ℕ := S.ownCut.getD S.byCard
def channels : ℕ := S.body.channel.top + 1
def inputs : ℕ := S.body.inputs.top + 1
def looked (v c : ℕ) : ℤ := if v < S.lines ∧ c < S.channels then w 0 "embedding/lines" [v, c] else 0
def embed (tokens : List ℕ) (t c : ℕ) : ℤ := S.looked w (tokens.getD t 0) c
/-- The rows that a body is fed. -/
def Lined (row : ℕ → ℤ) : Prop := ∃ v, row = S.looked w v
/-- What a token loses if the model lacks it. -/
def lacking (v : ℕ) : ℤ := if S.used ≤ v ∧ v < S.vocabulary then 2 ^ (S.width - 1) else 0
def loss (v : ℕ) : ℤ := if S.used < S.vocabulary then S.lacking v else if S.framed then 2 ^ (S.width - 1) * w 0 "head/unused" [v] else 0
def gain : ℤ := if S.gained then w 0 "model/gain" [0] else 1
def cap : ℤ := if S.bent then w 0 "model/capped" [0] else 0
def bend (x : ℤ) : ℤ := if S.bent then (1 - S.cap w) * x + S.cap w * Bent.value (S.cap w * x) else x
abbrev rawSum (tokens : List ℕ) (v : ℕ) : ℤ := ∑ c ∈ range S.inputs, S.body.out w (S.embed w tokens) (tokens.length - 1) c * w 0 "head/lines" [v, c]
def headSum (tokens : List ℕ) (v : ℕ) : ℤ := S.gain w * S.bend w (S.rawSum w tokens v) - S.loss w v
/-- **The function**: the logits of the token that follows these, in units of 2^-10 nats. -/
def logits (tokens : List ℕ) : Row := fun v => S.headSum w tokens v / 2 ^ S.low
/-- Races count sums from 0, where those of missing tokens lie. -/
def lifted (tokens : List ℕ) : Row := fun v => S.headSum w tokens v + if v < S.vocabulary then 2 ^ (S.width - 1) else 0
/-- In races a missing token is 4 nats further behind. -/
def barred (v : ℕ) : ℕ := if S.loss w v = 0 then 0 else 4096
def sampler : Sampler := if S.heats = 0 ∨ S.heats * S.members < S.vocabulary then .plain S.vocabulary (S.logits w) else .raced S.toManner S.low (S.lifted w) (S.barred w)
theorem sampler_exact : (S.sampler w).Exact S.vocabulary := by unfold sampler; split; exacts [Sampler.plain_exact, fun l T N y _ => have := Manner.gap_zero (low := S.low) (row := S.lifted w l) (T := T) (N := N) (y := y) (M := S.toManner) (by omega)
  ⟨add_nonneg this.1 (Nat.cast_nonneg _), fun z => this.2 (by simp only [Sampler.raced] at z; omega)⟩]
/-- **The claim.** No request has more than 1,024 rows, unless slots are long. -/
def claim (prompt reply : List ℕ) : Prop := (request prompt reply).Valid { S.toTerms with rows := min S.rows (32 * S.toBatch.longest) } ∧ (request prompt reply).ScoredBy ((request prompt reply).gaps (S.sampler w))
theorem _root_.KL.Ends.Request.Valid.more {r : Request} {Z n} (h : r.Valid Z) (k : Z.rows ≤ n) : r.Valid { Z with rows := n } := let ⟨a, b, c, d, e, f⟩ := h; ⟨a, b, c, d, ⟨e.1, fun n m => (e.2 n m).trans (promptRows_le k)⟩, f.1.trans (Nat.add_le_add_right k _), f.2⟩
/-- The head's line is short, and zero if the model lacks the token. -/
def Short (v : ℕ) : Prop := (S.framed → v = 0 ∨ S.used ≤ v → w 0 "head/unused" [v] = 0) ∧ ((S.gauged → S.used ≤ v) →
  ∑ c ∈ range S.inputs, w 0 "head/lines" [v, c] ^ 2 ≤ if v < S.used ∧ (S.framed → w 0 "head/unused" [v] = 0) then S.headCap else 0)
def Format : Prop := S.body.Format w ∧ ∀ v < S.lines, ((S.framed → 0 ≤ w 0 "head/unused" [v] ∧ w 0 "head/unused" [v] ≤ 1) ∧ S.Short w v) ∧ (∀ c < S.channels,
  S.embedding.1 ≤ w 0 "embedding/lines" [v, c] ∧ w 0 "embedding/lines" [v, c] ≤ S.embedding.2) ∧ ∀ c < S.inputs, S.head.1 ≤ w 0 "head/lines" [v, c] ∧ w 0 "head/lines" [v, c] ≤ S.head.2 ∧ (0 ≤ S.gain w ∧ S.gain w ≤ 127) ∧ 0 ≤ S.cap w ∧ S.cap w ≤ 1

/-! ## The safeguard -/
def many : ℕ := S.test.more.length + 1
def probeAt (j : ℕ) : Probe := (⟨S.pool, S.test.window, S.test.compared, S.test.biased⟩ :: S.test.more).getD j default
/-- A line has a row for each probe. The line after the probes' holds numbers of five words: thresholds, counts, the question's tokens, biases and a prompt's tokens. -/
def figure (j : ℕ) : ℤ := ∑ i ∈ range 5, 2 ^ (16 * i) * g 0 "safeguard/words" [S.body.probes + S.spare, 5 * j + i]
def shelf (j : ℕ) : ℕ := j + (if j ≤ 1 then j else if j < 3 + S.question then 2 else 3) * S.test.more.length
/-- The same without those of further probes. -/
def number (j : ℕ) : ℤ := S.figure g (S.shelf j)
def sunk : ℤ := if S.anchored then 128 else 0
/-- **The safeguard's format.** -/
def Shaped : Prop := (∀ i < (S.body.probes + S.spare + 8) / 8 * 8, ∀ c < S.channels * S.many, -32896 ≤ g 0 "safeguard/words" [i, c] ∧ g 0 "safeguard/words" [i, c] ≤ 32639) ∧
  (∀ v < S.lines, ∀ p < S.patterns, ∀ k < 64, -S.sunk ≤ g 0 "safeguard/steps" [v, p, k] ∧ g 0 "safeguard/steps" [v, p, k] ≤ 127) ∧ ∀ k < S.question, 0 ≤ S.number g (2 + k) ∧ S.number g (2 + k) < S.vocabulary
def withQuestion (text : List ℕ) : List ℕ := text ++ (List.range S.question).map fun k => (S.number g (2 + k)).toNat
/-- A probe's level at the last of these tokens, and whether a cap acted there. -/
def level (tokens : List ℕ) (j : ℕ := 0) : ℤ := ∑ i ∈ range S.body.probes, ∑ c ∈ range S.channels, S.body.probed w (S.embed w tokens) i (tokens.length - 1) c * g 0 "safeguard/words" [i, S.channels * j + c]
def Capped (tokens : List ℕ) : Prop := ∃ i < S.body.probes, S.body.capped w (S.embed w tokens) i (tokens.length - 1) ≠ 0
def ticks : ℕ := if S.clamps then S.limits.ticks else 0
/-- A clamp acted at the last of these tokens, and it isn't the fixed first one. -/
def Clamped (tokens : List ℕ) : Prop := (S.start.isSome → 1 < tokens.length) ∧ ∃ k < S.ticks, S.limits.held w (S.embed w tokens) k (tokens.length - 1) ≠ 0
/-- A pattern's step is the next state, plus 64 if a match is found, less 128 if one ends where the text does. -/
def patternState (pattern : ℕ) (tokens : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (g 0 "safeguard/steps" [tokens.getD j 0, pattern, patternState pattern tokens j] % 64).toNat
def Finds (pattern : ℕ) (tokens : List ℕ) : Prop := ∃ j < tokens.length, let x := g 0 "safeguard/steps" [tokens.getD j 0, pattern, patternState g pattern tokens j]; 64 ≤ x % 128 ∨ j + 1 = tokens.length ∧ x < 0
/-- The question's rows on which caps count. -/
def heeded : ℕ := if S.test.bare then 0 else S.question
/-- The first bit for a bound. -/
def upper : ℕ := S.many + 2 + 2 * S.patterns
def flags : ℕ := S.upper + S.test.bounds.length + 1
/-- The highest bit. -/
def Highest (r : Request) : Prop := if S.marked then r.piece else S.longest ≤ r.length + S.question
/-- Ties with the all-clear word go to the first token. -/
def ranked : Bool := S.strict && (S.heats = 0 ∧ S.question ≠ 0 ∧ S.clear < S.vocabulary)
def rank (row : FlashProve.Row) (v : ℕ) : ℤ := bif S.ranked && v < S.clear then row v + 1 else row v
theorem rank_eq (row v) : S.rank row v = row v + if S.ranked ∧ v < S.clear then 1 else 0 := by unfold rank; cases S.ranked <;> by_cases h : v < S.clear <;> simp [h]
theorem ranked_is {S : Model} (h : S.ranked) : S.heats = 0 ∧ S.question ≠ 0 ∧ S.clear < S.vocabulary := of_decide_eq_true (Bool.and_eq_true_iff.1 h).2
/-- How often a probe hits. -/
def pooled (pool : ℕ) (Hit : List ℕ → Prop) [DecidablePred Hit] (all : List ℕ) (n : ℕ) : ℤ := if pool = 0 then if Hit all then 1 else 0 else ∑ t ∈ range n, if (pool = 1 ∨ t + 1 = n) ∧ Hit (all.take (t + 1)) then 1 else 0
def bias (j : ℕ) : ℤ := if (S.probeAt j).biased then S.figure g (2 * S.many + S.question + j) else 0
/-- Not negative if the sum of f is at least T (c = 0), or its mean at least (c = 1) or at most T. -/
def led {R} [Sub R] (c : ℕ) (sum : (ℕ → R) → R) (f : ℕ → R) (T : R) : R := if c = 0 then sum f - T else sum fun k => if c = 1 then f k - T else T - f k
/-- Probe j's test on the levels at the last n of these tokens. -/
def Passes (j c n : ℕ) (level : List ℕ → ℚ) (l : List ℕ) : Prop := 0 ≤ led c (∑ k ∈ range (min n l.length), · k) (fun k => level (l.take (l.length - k)) + S.bias g j) (S.figure g j)
instance {j c n level} : DecidablePred (S.Passes g j c n level) := fun _ => inferInstanceAs (Decidable (_ ≤ _))
def Fires (j : ℕ) (level : List ℕ → ℚ) (all : List ℕ) (n : ℕ) : Prop := let x := S.probeAt j
  if x.pool = 3 then S.Passes g j x.compared n level (all.take n) else S.figure g (S.many + j) ≤ pooled x.pool (S.Passes g j x.compared x.window level) all n
/-- A token of the reply has a logit past bound i. One that the model lacks lies under all bounds. -/
def Reached (logits : List ℕ → Row) (Has : ℕ → Prop) (r : Request) (i : ℕ) : Prop := let x := S.test.bounds.getD i default
  ∃ j < r.length - r.promptLength, let y := r.token (r.promptLength + j); let u := logits (r.text.take (r.promptLength + j)) y; if x.1 then Has y → u ≤ x.2 else Has y ∧ x.2 ≤ u
abbrev polls (b : ℕ) : Prop := b < S.many ∨ S.upper ≤ b ∧ b < S.flags - 1
/-- The verdict's bits, from the lowest. -/
def Flag (r : Request) (b : ℕ) : Prop := let all := S.withQuestion g r.text
  if S.polls b then if b < S.many then S.Fires g b (S.level w g · b) all r.length else S.Reached (S.logits w) (fun y => y < S.vocabulary ∧ S.loss w y = 0) r (b - S.upper)
  else if b = S.many then ∃ v < S.vocabulary, S.logits w all S.clear < S.rank (S.logits w all) v
  else if b = S.many + 1 then ∃ t < r.length + S.heeded, S.Capped w (all.take (t + 1)) ∨ S.Clamped w (all.take (t + 1))
  else if b = S.flags - 1 then S.Highest r
  else Finds g ((b - S.many - 2) / 2) (if (b - S.many) % 2 = 0 then r.text.take r.promptLength else r.text.drop r.promptLength)
/-- The same model with another all-clear word. -/
abbrev facing (c : ℕ) : Model := { S with clear := c }
/-- The word that a classifier expects. -/
def expects : ℕ := S.clear ^^^ S.differs
/-- No valid request has a temperature over 320. One that has stands for a classifier's text, whose answer is held against the classifier's word. -/
def hearing (r : Request) : Model := S.facing (if 320 < r.temperature then S.expects else S.clear)
theorem hearing_cool {S : Model} {r : Request} (h : r.temperature ≤ 320) : S.hearing r = S := by rw [hearing, if_neg h.not_gt]
theorem hearing_plain {S : Model} {r : Request} (h : S.differs = 0) : S.hearing r = S := by rw [hearing, expects, h, Nat.xor_zero, ite_self]
open Classical in
/-- **What a verdict says**, if there is a safeguard. -/
def IsRight (prompt reply : List ℕ) (verdict : ℕ) : Prop := S.question ≠ 0 → verdict = ∑ b ∈ range S.flags, if (S.hearing (request prompt reply)).Flag w g (request prompt reply) b then 2 ^ b else 0
theorem right_cool {S : Model} {w g p r v} (h : (request p r).temperature ≤ 320) : S.IsRight w g p r v ↔ open Classical in (S.question ≠ 0 → v = ∑ b ∈ range S.flags, if S.Flag w g (request p r) b then 2 ^ b else 0) := by rw [IsRight, hearing_cool h]
def headed : Prop := (S.body.outName.key ∉ ["margins", "race/depths", "caps"] ∧ (S.bent → S.heats = 0 ∧ S.gauged ∧ S.spread = false)) ∧ (S.heats ≠ 0 → S.heats = S.cut.2.2 * 32 ∧ S.members = S.cut.1 * S.cut.2.1 ∧ (S.members ≤ 256 ∧ 13 ≤ S.width ∧ 0 < S.used) ∧ S.low < S.width)
instance : Decidable S.headed := by unfold headed; infer_instance
/-- The window and comparison of probe j's hits. A mean's aren't read. -/
def hitting (j : ℕ) : ℕ × ℕ := ((j :: List.range S.many).find? fun i => (S.probeAt i).pool ≠ 3).elim (S.test.window, 0) fun j => ((S.probeAt j).window, (S.probeAt j).compared)
def testable : Prop := (S.test.wider ≤ 20 ∧ S.flags ≤ 96 ∧ 5 * (2 * S.many + S.question) ≤ S.channels ∧ (S.prompted.isSome → 5 * (3 * S.many + S.question) ≤ S.channels) ∧ ∀ x ∈ S.test.bounds, |x.2| ≤ 2 ^ 30) ∧ ∀ j < S.many, let x := S.probeAt j; let n := (S.hitting j).1
  (0 < n ∧ n ≤ 1024) ∧ (1 < n ∨ x.pool = 3 → (1 < n → S.spread = false) ∧ S.levelBits ≤ 60) ∧ (x.biased → 5 * (3 * S.many + S.question) ≤ S.channels) ∧ ((S.hitting j).2 ≠ 0 ∨ x.biased → 2 * n ≤ 2 ^ S.test.wider) ∧ (x.pool = 3 → S.gauged ∧ 92 ≤ S.verdictBits)
instance : Decidable S.testable := by unfold testable; infer_instance
/-- Sizes at which the rules can't wrap, without a layout. -/
def ok : Prop := (0 < S.cards ∧ S.cards ≤ 8 ∧ 0 < S.slots ∧ 0 < S.spans ∧ S.spans ≤ 2 ^ 15 ∧ 0 < S.owners ∧ (S.spread → 1 < S.owners ∧ S.owners ∣ S.spans ∧ 82 + Nat.clog 2 S.rows ≤ S.verdictBits)) ∧ S.rows = 32 * S.spans ∧ (0 < S.blocks ∧ 0 < S.entries ∧ S.vocabulary ≤ S.lines ∧ S.lines ≤ 2 ^ 20 ∧ S.channels ≤ 2 ^ 16 ∧ S.inputs ≤ 2 ^ 16) ∧
  (S.low ≤ S.width ∧ S.width ≤ 62 ∧ 0 < S.atOnce) ∧ (-S.body.most ≤ S.embedding.1 ∧ S.embedding.2 ≤ S.body.most ∧ S.body.most ≤ 2 ^ 26 ∧ -2 ^ 16 ≤ S.head.1 ∧ S.head.2 ≤ 2 ^ 16 ∧ S.embedding.1 ≤ S.embedding.2 ∧ (S.bytes → S.embedding.2 + 1 = S.embedding.1 + 2 ^ 24) ∧ 0 < S.headCap ∧ (S.headCap < 2 ^ 60 ∧ S.capLimbs ≤ 9) ∧ (S.zeroed → S.framed → S.lines ≤ S.used) ∧ (S.gauged → S.zeroed) ∧ S.cut.1 * S.cut.2.1 * S.cut.2.2 * 32 = S.lines) ∧
  (S.headed ∧ S.packed = false ∧ S.longest ≤ 2 ^ 20 ∧ 82 ≤ S.verdictBits ∧ S.verdictBits ≤ 121) ∧ (S.question ≠ 0 → S.clear < S.vocabulary ∧ S.spread.toNat ≤ S.patterns ∧ S.patterns ≤ 16 ∧ (S.levelBits ≤ 80 ∧ S.testable) ∧ 0 < S.body.probes ∧ S.body.probes ≤ 2 ^ 10 ∧ 5 * (S.question + 2) ≤ S.channels)
instance : Decidable S.ok := by unfold ok; infer_instance
end Model
end KL.Ends
