-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Request.lean: requests, noise, gaps and scores, and what a client or a verifier of bits knows (spec/ENDS.md, sections 2 and 3). -/
import Face.LanguageModel
import Face.Noise
import KL.Syntax
namespace KL.Ends
open Finset FlashProve

/-- The class of the score, the seed, the temperature in 256ths, the prompt's length, and prompt with reply. -/
structure Request where
  (scoreClass seed temperature promptLength : ℕ) (text : List ℕ)
/-- A prompt's words: the class, eight of the seed, the temperature, the tokens. -/
def request (prompt reply : List ℕ) : Request :=
  ⟨prompt.headD 0, (prompt.tail.take 8).foldr (fun word rest => word + 2 ^ 32 * rest) 0, prompt.getD 9 0, prompt.length - 10, prompt.drop 10 ++ reply⟩
/-- Where a probe is read (as below), its window, its comparison (a sum at least the threshold, a mean at least, a mean at most), and whether it has a bias. -/
structure Probe where
  (pool window compared : ℕ) (biased : Bool)
deriving DecidableEq, Inhabited
/-- The first probe's settings; further bits for sums; the all-clear word; the number of patterns; bounds on logits, true for upper ones; further probes; what is told of a verdict; the bits in which a classifier's word differs from the all-clear word; whether caps count on the text's rows alone. -/
structure Probing where
  (window : ℕ := 1) (compared : ℕ := 0) (biased : Bool := false) (wider : ℕ := 0) (clear : ℕ := 3775) (patterns : ℕ := 2) (bounds : List (Bool × ℤ) := []) (more : List Probe := []) (told : ℕ := 0) (behind : ℕ := 0) (bare : Bool := false)
deriving DecidableEq
def Probing.ofWord (n : ℕ) : Probing := let f a b := n / 2 ^ a % 2 ^ b; let k := f 43 7
  ⟨f 0 10 + 1, f 10 2, f 12 1 = 1, f 13 5, f 18 20 ^^^ 3775, f 38 5 ^^^ 2, (List.range k).map fun i => (f (56 + 33 * i) 1 = 1, f (57 + 33 * i) 32 - 2 ^ 30),
    (List.range (f 50 6)).map (fun j => let a := 56 + 33 * k + 15 * j; ⟨f a 2, f (a + 2) 10 + 1, f (a + 12) 2, f (a + 14) 1 = 1⟩), n / 2 ^ 5120, f (56 + 33 * k + 15 * f 50 6) 20, f (76 + 33 * k + 15 * f 50 6) 1 = 1⟩
/-- The question's length, 0 without a safeguard; whether verdicts mark pieces; the numbers of heats and of a heat's members, if tokens are drawn in two races. -/
structure Manner where
  question : ℕ
  marked : Bool := false
  (heats members : ℕ := 0)
  /-- Where the first probe is read: behind the question (0), at each token of the text (1), at its last (2), or over all of it (3). -/
  pool : ℕ := 0
  /-- The all-clear word must be the first of the best, and steps mark matches at a text's end. -/
  (strict anchored : Bool := false)
  /-- The bit for caps also tells of clamps on single values. -/
  clamps : Bool := false
  /-- A classifier: the later half of the slots repeats the texts behind a committed prompt of this length, on promptRows rows (1,024 under 2,048 rows). -/
  prompted : Option ℕ := none
  test : Probing := {}
  /-- The first token of each text. -/
  start : Option ℕ := none
deriving DecidableEq
/-- The rows that a text leaves free. -/
def Manner.added (M : Manner) : ℕ := M.question + M.prompted.getD 0
def lengthOf (n : ℕ) : Option ℕ := if n = 0 then none else some n
instance {n} : OfNat Manner n := ⟨{ question := n }⟩
/-- The bits of a verdict, without a classifier's. -/
def Manner.bits (q : Manner) : ℕ := q.test.more.length + 1 + 2 + 2 * q.test.patterns + q.test.bounds.length + 1
/-- The room for so many patterns. -/
def padded (least n : ℕ) : ℕ := if n = 0 then least else 2 ^ Nat.clog 2 (max n 2)
/-- What all models of a program share. -/
structure Terms extends Manner where
  (vocabulary rows : ℕ)
  /-- If not 0, no request uses this row. -/
  shut : ℕ := 0
/-- The rows that a request may use of so many. -/
def Terms.upTo (Z : Terms) (rows : ℕ) : ℕ := if Z.shut = 0 then rows else min rows Z.shut
/-- FlashProve's Gumbel noise under a key, in units of 2^-10 nats. -/
def noiseAt (seed temperature t v : ℕ) : ℕ := plainNoise 10 (keyAt 256 (seed % 2 ^ 256)) t v * temperature / 256

/-- The rows that a request has beside a classifier's prompt. -/
def promptRows (rows : ℕ) : ℕ := if rows < 2048 then 1024 else rows
theorem promptRows_le {a b} (h : a ≤ b) : promptRows a ≤ promptRows b := by unfold promptRows; split_ifs <;> omega
theorem promptRows_short {a b} (h : a < 2048) : promptRows a ≤ promptRows b := by unfold promptRows; split_ifs <;> omega
namespace Request
variable (r : Request) (vocabulary : ℕ) (logits : List ℕ → Row)
def length : ℕ := r.text.length
def token (t : ℕ) : ℕ := r.text.getD t 0
def replyLength : ℕ := r.length - r.promptLength
/-- The rows whose next token is the reply's. -/
def judged : Finset ℕ := Ico (r.promptLength - 1) (r.length - 1)
def noise (t v : ℕ) : ℕ := noiseAt r.seed r.temperature t v
/-- What noise and ties give a word against the next token. -/
def lead (t v : ℕ) : ℤ := (r.noise t v : ℤ) - r.noise t (r.token (t + 1)) + if v < r.token (t + 1) then 1 else 0
/-- How far the next token is from the function's choice, under the logits of the tokens up to row t. -/
def gap (t : ℕ) : ℤ := largest vocabulary fun v => logits (r.text.take (t + 1)) v - logits (r.text.take (t + 1)) (r.token (t + 1)) + r.lead t v
def clip : ℕ := 2816
def G : ℕ := min (r.replyLength * clip) ((r.replyLength + 128) * [0, 4, 8, 16, 32, 64].getD (r.scoreClass % 7) clip)
def K : ℕ := min r.replyLength ([0, 1 + r.replyLength / 1024].getD (r.scoreClass / 7 % 3) r.replyLength)
def E : ℕ := r.scoreClass / 21 % 2
/-- **What a yes says**, of the rows' gaps. -/
def ScoredBy (gap : ℕ → ℤ) : Prop := ∑ t ∈ r.judged, min (gap t) clip ≤ r.G ∧ #{t ∈ r.judged | clip < gap t} ≤ r.K ∧ (r.E = 1 → gap (r.length - 2) < 512)
def Scored : Prop := r.ScoredBy (r.gap vocabulary logits)
def Valid (Z : Terms) : Prop := 0 < r.promptLength ∧ r.promptLength < r.length ∧ r.temperature ≤ 320 ∧ (∀ x ∈ r.text, x < Z.vocabulary) ∧ ((∀ s ∈ Z.start, r.token 0 = s) ∧ ∀ n ∈ Z.prompted, n + r.length + Z.question ≤ promptRows Z.rows) ∧
  r.length + Z.question ≤ Z.rows + (if Z.question = 0 then 1 else 0) ∧ (Z.shut ≠ 0 → r.length + Z.added ≤ Z.shut)
instance (Z) : Decidable (r.Valid Z) := by unfold Valid; infer_instance
/-- A piece of a longer text has the largest seed. -/
abbrev piece : Prop := r.seed = 2 ^ 256 - 1
/-- The number at the question's last row. -/
def closer (M : Manner) : ℕ := if M.marked ∧ r.piece then 3 else 1
/-- What noise and ties give a heat, and from number heats on a member. -/
def entered (heats t u : ℕ) : ℤ := let y := r.token (t + 1); r.noise t u + if u < y % heats ∨ heats ≤ u ∧ u < heats + y / heats then 1 else 0
def dealt (Z : Manner) (t v : ℕ) : ℤ := if Z.heats = 0 then (if v < vocabulary then r.lead t v else 0) else if v < Z.heats + Z.members then r.entered Z.heats t v else if v = Z.heats + Z.members then r.temperature else 0
/-- A client's own numbers, by name. -/
def own (Z : Terms) (slot : ℕ) (key : String) (l : List ℕ) : ℤ := let t := l.headD 0; let judged := r.promptLength - 1 ≤ t ∧ t < r.length - 1
  if key = "number" then (if t = slot then 1 else 0) else if key = "G" then r.G else if key = "K" then r.K
  else if key = "token" then r.token t else if key = "next" then r.token (t + 1) else if key = "judged" then (if judged then 1 else 0)
  else if key = "end" then (if t = r.length - 2 then r.E else 0) else if key = "closing" then (if t = r.length + Z.question - 1 then r.closer Z.toManner else 0)
  else if key = "D" then (if judged then r.dealt Z.vocabulary Z.toManner t (l.getD 1 0) else 0) else 0
end Request
/-- A bit check's, with the verdict that it tries. -/
def unveilOwn (slot verdict : ℕ) (key : String) (l : List ℕ) : ℤ := if key = "reveal" then (if l.headD 0 = slot then 1 else 0) else if key = "verdict" then verdict else 0
/-- The own leaves in the order of the schedule's file. -/
def Terms.keys (Z : Terms) : List String :=
  if Z.question = 0 then ["number", "G", "K", "token", "next", "judged", "end", "D"] else ["number", "G", "K", "token", "next", "judged", "end", "closing", "D", "reveal", "verdict"]
def Terms.leaves {F : Type} [IntCast F] (Z : Terms) (ids : List ℕ) (own : String → List ℕ → ℤ) : Leaves F := fun id l => (own (Z.keys.getD (ids.idxOf id) "") l : ℤ)
/-- System.inputs and Guarded.unveil, from the numbers of the own leaves. -/
def Terms.inputs {F : Type} [IntCast F] (Z : Terms) (ids : List ℕ) (prompt reply : List ℕ) : Option (ℕ → Leaves F) :=
  let r := request prompt reply; if r.Valid Z then some fun slot => Z.leaves ids (r.own Z slot) else none
def Terms.unveil {F : Type} [IntCast F] (Z : Terms) (ids : List ℕ) (slot : ℕ) : Leaves F := Z.leaves ids (unveilOwn slot 0)
/-- The words of a prompt whose receipt tells this score, if it is a class. -/
def promptWords (seed : List ℕ) (temperature : ℕ) (prompt reply : List ℕ) (G K E : ℕ) : Option (List ℕ) :=
  ((List.range 42).map (· :: seed ++ temperature :: prompt)).find? fun words => let r := request words reply; r.G = G ∧ r.K = K ∧ r.E = E

theorem first_spec (n : ℕ) (row : Row) : (0 < n → firstMaximum n row < n) ∧ ∀ v < n, row v + (if v < firstMaximum n row then 1 else 0) ≤ largest n row := by
  induction n with
  | zero => simp
  | succ n ih =>
    have z : n = 0 → firstMaximum n row = 0 := by rintro rfl; rfl
    have e : firstMaximum (n + 1) row = if row n > row (firstMaximum n row) then n else firstMaximum n row := by simp [firstMaximum, List.range_succ]
    simp only [largest, e] at ih ⊢
    refine ⟨fun _ => by split_ifs <;> omega, fun v hv => ?_⟩
    by_cases h : v = n
    · subst h; split_ifs <;> omega
    · have := ih.2 v (by omega); split_ifs at this ⊢ <;> omega
theorem le_largest {n v} (row : Row) (h : v < n) : row v ≤ largest n row := by have := (first_spec n row).2 v h; split_ifs at this <;> omega
theorem largest_le {n z} {row : Row} (hn : 0 < n) (h : ∀ v < n, row v ≤ z) : largest n row ≤ z := h _ ((first_spec n row).1 hn)
theorem gumbel_le (x : ℕ) : gumbel x ≤ 2 ^ 54 := by
  have (k y) (h : k ≤ 60) : logarithmBelow k y ≤ 2 ^ 54 := by unfold logarithmBelow; dsimp only; omega
  unfold gumbel; dsimp only; split <;> exact this _ _ (by omega)
theorem noiseAt_le {s T t v} (h : T ≤ 320) : noiseAt s T t v ≤ 2 ^ 17 := by
  have : plainNoise 10 (keyAt 256 (s % 2 ^ 256)) t v ≤ 2 ^ 16 := by
    have (a b : ℕ) : (gumbel a + gumbel b) / 2 / 2 ^ (48 - 10) ≤ 2 ^ 16 := by have := gumbel_le a; have := gumbel_le b; omega
    exact this _ _
  have := Nat.mul_le_mul this h
  unfold noiseAt; omega
namespace Request
variable {voc : ℕ} {L : List ℕ → Row} {r : Request} {t : ℕ}
theorem token_lt (hv : 0 < voc) (h : ∀ x ∈ r.text, x < voc) (t) : r.token t < voc := by
  unfold token; rw [List.getD_eq_getElem?_getD]; cases e : r.text[t]? with | none => exact hv | some x => exact h x (List.mem_of_getElem? e)
end Request
end KL.Ends
