-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelHonest.lean: honest weights and safeguards, the honest values of the ends' cells, and the one-time advice. -/
import KL.ModelTop
import KL.SpecOnceFill
import KL.RequestFast
namespace KL.Ends.Model
open Finset Function FlashProve Spec
/-- The rows whose tokens a client doesn't know, for a judge. It takes 0 for them as next tokens. -/
class Hush where rows : ℕ
instance (priority := low) : Hush := ⟨0⟩
variable [Hush] (S : Model) (H : Body.Honest) (w : Tensors) (Λ : List ℕ → Row) (g : Tensors) (r : Request)
def Valid : Prop := H.Valid w ∧ S.Format w
def tableKeys : List String := ["token0", "token1", "token2", "token3", "next0", "next1", "next2", "next3", "score", "noise", "margins", "safeguard/words", "safeguard/marks", "safeguard/judged",
  "safeguard/states", "safeguard/anew", "safeguard/after", "safeguard/sums", "safeguard/hits", "safeguard/clear", "safeguard/answer", "safeguard/named", "safeguard/verdict", "safeguard/limits", "safeguard/acted",
  "race/races", "race/degrees", "race/final", "race/heats", "race/depths", "caps", "head/chosen/table", "head/clear/table", "safeguard/earlier", "safeguard/logit"]
/-- The tables that follow from the logits alone. -/
def commonKeys : List String := ["token0", "token1", "token2", "token3", "next0", "next1", "next2", "next3", "score", "noise", "safeguard/words", "safeguard/marks", "safeguard/judged",
  "safeguard/states", "safeguard/anew", "safeguard/after", "safeguard/named", "safeguard/earlier"]
def storeKeys : List String := ["race/counts", "embedded", "own_line", "caps/slope", "caps/lever", "head/chosen/slope", "head/chosen/lever", "head/clear/slope", "head/clear/lever", "noise#stored", "safeguard/steps"]
def onceKeys : List String := ["embedding/lines/limbs0", "embedding/lines/limbs1"] ++ if S.gauged then [] else ["head/lines/limbs0"]
/-- Sizes at which honest values fit; no sum of the head is larger than most. -/
def fits (most : ℕ) : Prop := ((S.gauged ∨ S.gained = false ∧ H.length ^ 2 * S.headCap ≤ most ^ 2) ∧ 2 * most + 2 ^ (S.low + 15) ≤ 2 ^ S.width ∧ (S.used < S.vocabulary ∨ S.framed → most + 2 ^ (S.low + 15) ≤ 2 ^ (S.width - 1))) ∧
  (S.used ≤ S.vocabulary ∧ 0 < S.vocabulary ∧ S.body.probes * (S.channels * (32775 * 32896)) < 2 ^ S.levelBits) ∧
  (S.embedding.2 - S.embedding.1 < 128 ^ 4 ∧ S.headCap < 128 ^ S.capLimbs) ∧ (∀ k ∈ H.keys, k ∉ tableKeys ++ storeKeys) ∧ ∀ k ∈ H.onceKeys, k ∉ S.onceKeys
/-- So many rows suit a gauged head and the counts of a verdict. -/
def bears (n : ℕ) : Prop := n ≤ 1024 ∨ S.spread ∧ (S.framed → n ≤ 2 ^ 17) ∨ (S.framed = false ∨ S.lasts) ∧ n ≤ 2 ^ 13 ∧ n * 2 ^ 82 ≤ 2 ^ S.verdictBits
theorem bears.mono {S : Model} {n k} (h : S.bears n) (le : k ≤ n) : S.bears k := h.imp le.trans (.imp (.imp_right (le.trans ∘ ·)) (.imp_right (.imp le.trans (Nat.mul_le_mul_right _ le).trans)))
/-- Where the body caps the head's lines, it owes this bound. -/
def Reaches (most : ℕ) : Prop := S.gauged → ∀ w u t v, H.Valid w → (∀ t c, |u t c| ≤ (S.body.most : ℤ)) ∧ (∀ t, S.Lined w (u t)) → t < 1024 ∨ S.spread ∧ (S.framed → t < 2 ^ 17) ∨ S.framed = false ∨ S.lasts ∧ t < 2 ^ 13 → v < S.lines →
  let x := ∑ c ∈ range S.inputs, S.body.out w u t c * w 0 "head/lines" [v, c]; let top (m : ℤ) := if S.framed ∧ w 0 "head/unused" [v] = 1 then 0 else m
  if S.bent then |S.gain w * ((1 - S.cap w) * x)| ≤ top most ∧ |S.cap w * x| ≤ top (2 ^ 36) ∧ 2 ^ 28 ≤ most else |if S.gained then w 0 "model/gain" [0] * x else x| ≤ top most
instance (most) : Decidable (S.fits H most) := by unfold fits; infer_instance

/-! ## A slot's values -/
def following (t : ℕ) : ℕ := if t + 1 < min Hush.rows r.promptLength then 0 else r.token (t + 1)
def hushed (f : String → List ℕ → ℤ) : String → List ℕ → ℤ := match Hush.rows with | 0 => f | _ + 1 => fun key l => if key = "next" then following r (l.headD 0) else f key l
theorem hushed_own (Z i key l) : hushed r (r.own Z i) key l = if key = "next" then (following r (l.headD 0) : ℤ) else r.own Z i key l := by
  unfold hushed following; cases Hush.rows; swap; rfl
  dsimp only; split; exacts [by simp [Request.own, *], rfl]
theorem following_eq {r : Request} {t} (h : r.promptLength - 1 ≤ t) : following r t = r.token (t + 1) := if_neg (by omega)
def tokenAt (t : ℕ) : ℕ := (S.withQuestion g r.text).getD t 0
abbrev upTo (t : ℕ) := fed (S.tokenAt g r) t
/-- The answer to the question: the clearing token, unless another beats it. -/
def answer (row : Row) : ℕ := if S.ranked ∨ row S.clear < largest S.vocabulary row then firstMaximum S.vocabulary row else S.clear
def nextAt (t : ℕ) : ℕ := if S.question ≠ 0 ∧ t = r.length + S.question - 1 then S.answer (Λ (S.upTo g r t)) else following r t
abbrev Judged (t : ℕ) : Prop := r.promptLength - 1 ≤ t ∧ t < r.length - 1
def noised (t v : ℕ) : ℤ := if Judged r t ∧ v < S.vocabulary then r.noise t v + if v < r.token (t + 1) then 1 else 0
  else if (S.ranked ∧ v < S.clear) ∧ t = r.length + S.question - 1 ∧ S.nextAt Λ g r t = S.clear then 1 else 0
def best (t : ℕ) : ℤ := largest S.vocabulary fun v => Λ (S.upTo g r t) v + S.noised Λ g r t v
section
variable (z : Request → ℕ → ℤ)
/-- With heats the gap is z. -/
def gapAt (t : ℕ) : ℤ := if S.heats ≠ 0 then z r t else S.best Λ g r t - (Λ (S.upTo g r t) (S.nextAt Λ g r t) + S.noised Λ g r t (S.nextAt Λ g r t))
def nearAt (t : ℕ) : ℤ := if Judged r t then min (S.gapAt Λ g r z t) 2816 else 0
def farAt (t : ℕ) : ℤ := if Judged r t ∧ 2816 < S.gapAt Λ g r z t then 1 else 0
def endAt (t : ℕ) : ℤ := if t = r.length - 2 ∧ S.gapAt Λ g r z t < 512 then r.E else 0
/-- The share of x at a judged row, in shares of at most c. -/
def share (x c : ℤ) (t : ℕ) : ℤ := if Judged r t then max 0 (min c (x - (t - (r.promptLength - 1) : ℕ) * c)) else 0
def scoreAt (t : ℕ) : List (ℕ × ℤ) := [(12, S.nearAt Λ g r z t), (12, 2816 - S.nearAt Λ g r z t - 2305 * S.endAt Λ g r z t), (S.high, S.gapAt Λ g r z t - S.nearAt Λ g r z t),
  (12, share r (r.G - ∑ t ∈ range S.rows, S.nearAt Λ g r z t) 2816 t), (1, (if Judged r t then 1 else 0) - S.farAt Λ g r z t), (1, S.farAt Λ g r z t), (1, S.endAt Λ g r z t),
  (1, share r (r.K - ∑ t ∈ range S.rows, S.farAt Λ g r z t) 1 t), (15, S.noised Λ g r t (S.nextAt Λ g r t)), (S.width + 1, z r t)]
end
def warmAt (t : ℕ) : ℕ := if Judged r t then r.temperature else 0
def enteredAt (t u : ℕ) : ℤ := if Judged r t then r.entered S.heats t u else 0
def raceAt (t : ℕ) : ℤ := let row := S.lifted w (S.upTo g r t); let N := S.enteredAt r t; let y := S.nextAt (S.logits w) g r t; let h := y % S.heats; let m := y / S.heats
  Track.bestHeat S.toManner S.low row (warmAt r t) N - N h - S.runner S.low row (warmAt r t) h / 2 ^ 6 + 8 * (Track.bestMember S.toManner S.low row N h - N (S.heats + m) - row (S.heats * m + h) / 2 ^ S.low) + S.barred w y
def trackAt (t : ℕ) : Track := .honest S.toManner S.low S.width (S.lifted w (S.upTo g r t)) (warmAt r t) (S.enteredAt r t) (S.nextAt (S.logits w) g r t % S.heats) (S.raceAt w g r t - if Judged r t then min (S.raceAt w g r t) 2816 else 0)
def marginAt (t v : ℕ) : ℤ := (if v < S.vocabulary then 2 ^ S.low * (S.best (S.logits w) g r t + 1) - 1 else 0) - S.headSum w (S.upTo g r t) v - 2 ^ S.low * S.noised (S.logits w) g r t v
def stateAt (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if t + 1 = r.promptLength then 0 else (g 0 "safeguard/steps" [S.tokenAt g r t, p, stateAt p t] % 64).toNat
def levelAt (i t j : ℕ) : ℤ := 2 ^ S.levelBits + ∑ k ∈ range i, ∑ d ∈ range S.channels, S.body.probed w (S.embed w (S.upTo g r t)) k t d * g 0 "safeguard/words" [k, S.channels * j + d]
def capsUpTo (i t : ℕ) : ℤ := ∑ k ∈ range i, S.body.capped w (S.embed w (S.upTo g r t)) k t
def heldUpTo (i t : ℕ) : ℤ := ∑ k ∈ range i, S.limits.held w (S.embed w (S.upTo g r t)) k t
abbrev when (P : Prop) [Decidable P] : ℤ := if P then 1 else 0
/-- The number that a table spells at row t and further indices a and b. -/
def shared (key : String) (t a b : ℕ) : ℤ := let x := S.tokenAt g r t; let y := S.nextAt Λ g r t
  if key = "token0" then when (a = x / (S.blocks * S.entries * 32)) else if key = "token1" then when (a = x / (S.entries * 32) % S.blocks) else if key = "token2" then when (a = x / 32 % S.entries)
  else if key = "token3" then when (a = x % 32) else if key = "next0" then when (a = y / (S.cut.2.1 * S.cut.2.2 * 32)) else if key = "next1" then when (a = y / (S.cut.2.2 * 32) % S.cut.2.1)
  else if key = "next2" then when (a = y / 32 % S.cut.2.2) else if key = "next3" then when (a = y % 32) else if key = "safeguard/earlier" then S.clear - 1 - y + 2 ^ Nat.clog 2 S.lines else if key = "noise" then S.noised Λ g r t a
  else if key = "safeguard/marks" then when (a = min (t + 1 - r.length) (S.question + 1)) else if key = "safeguard/judged" then when (if a = 0 then r.piece ∧ t = r.length + S.question - 1 else Judged r t)
  else if key = "safeguard/states" then when (b = S.stateAt g r a t) else if key = "safeguard/anew" then when (t = r.promptLength)
  else if key = "safeguard/after" then g 0 "safeguard/steps" [x, a, S.stateAt g r a t] + S.sunk else S.vocabulary - 1 - y
def numberAt (key : String) (t a : ℕ) : ℤ := if key = "margins" then S.marginAt w g r t a else if key = "safeguard/hits" then led (S.hitting a).2 (∑ k ∈ range (min (S.hitting a).1 (t + 1)), · (t - k)) (S.levelAt w g r S.body.probes · a - 2 ^ S.levelBits + S.bias g a) (S.figure g a) + 2 ^ S.hitBits
  else if key = "safeguard/acted" then S.heldUpTo w g r S.ticks t - 1 + 2 ^ 116 else if key = "safeguard/clear" then S.headSum w (S.upTo g r t) S.clear + 2 ^ 95
  else S.headSum w (S.upTo g r t) (S.nextAt (S.logits w) g r t) + 2 ^ 95 - 2 ^ S.low * ((S.headSum w (S.upTo g r t) S.clear + 2 ^ 95) / 2 ^ S.low + 1) + 2 ^ S.low * when (S.ranked ∧ S.nextAt (S.logits w) g r t < S.clear) + 2 ^ 96
variable (R : ℕ → ℕ → Request)
/-- The score ends with z. -/
def common (z : Request → ℕ → ℤ) (key : String) (i : ℕ) (l : List ℕ) : ℕ → ℤ := let r := R (l.getD 0 0) (if key ∈ ["score", "noise"] then S.first i + l.getD 1 0 else l.getD 1 0); let t := l.getD 2 0
  if key = "safeguard/words" then bit (g 0 key l + 32896) else if key = "score" then pack (S.scoreAt Λ g r z t) else bit (S.shared Λ g r key t (l.getD 3 0) (l.getD 4 0))
abbrev raised (t : ℕ) : ℤ := S.headSum w (S.upTo g r t) (S.nextAt (S.logits w) g r t) + 2 ^ S.width
def ending (t : ℕ) : ℤ := if S.heats = 0 then S.raised w g r t else S.raceAt w g r t
def racing (key : String) (i : ℕ) (l : List ℕ) : ℕ → ℤ := let A := S.trackAt w g (R (l.getD 0 0) (S.first i + l.getD 1 0)) (l.getD 2 0); let a := l.getD 3 0
  if key = "race/races" then A.races else if key = "race/degrees" then A.degrees a else if key = "race/final" then A.final a else if key = "race/heats" then A.heat a else A.depths a (l.getD 4 0)
def bentAt (key : String) (i : ℕ) (l : List ℕ) : ℕ → ℤ := let turn := key ∈ ["caps", "caps/slope", "caps/lever"]; let r := R (l.getD 0 0) (if turn then S.first i + l.getD 1 0 else l.getD 1 0); let t := l.getD 2 0
  Bent.planes (S.cap w * S.rawSum w (S.upTo g r t) (if turn then l.getD 3 0 else if key ∈ ["head/clear/table", "head/clear/slope", "head/clear/lever"] then S.clear else S.nextAt (S.logits w) g r t))
def early (key : String) (i : ℕ) (l : List ℕ) : ℕ → ℤ := let r := R (l.getD 0 0) (if key = "margins" then S.first i + l.getD 1 0 else l.getD 1 0); let t := l.getD 2 0
  if key ∈ commonKeys then S.common (S.logits w) g R (S.ending w g) key i l else if key ∈ ["race/races", "race/degrees", "race/final", "race/heats", "race/depths"] then S.racing w g R key i l
  else if key ∈ ["caps", "head/chosen/table", "head/clear/table"] then S.bentAt w g R key i l else if key = "safeguard/sums" then pack [(S.levelBits + 1, S.levelAt w g r (i + 1) t (l.getD 3 0)), (S.capBits, S.capsUpTo w g r (i + 1) t)]
  else if key = "safeguard/logit" then let y := S.nextAt (S.logits w) g r t; bit (S.headSum w (S.upTo g r t) y - 2 ^ (95 - S.width) * S.loss w y - 2 ^ S.low * S.lowest i + 2 ^ 96) else if key = "safeguard/limits" then bit (S.heldUpTo w g r (S.reached (i + 1)) t) else bit (S.numberAt w g r key t (l.getD 3 0))
def endedOf (T : String → ℕ → List ℕ → ℕ → ℤ) (c s i p t : ℕ) : ℤ :=
  if S.anchored then (if i = 0 then T "safeguard/anew" 0 [c, s, t] 0 else T "safeguard/marks" 0 [c, s, t, 1] 0) * if 1 ≤ t then 1 - T "safeguard/after" 0 [c, s, t - 1, p] 7 else 0 else 0
/-- What the verdict's bit b compares, from the planes of the other tables. -/
def excessOf (T : String → ℕ → List ℕ → ℕ → ℤ) (c s b : ℕ) (hit : ℕ := 0) (answer : ℕ := 96) (capped : ℕ := S.body.probes) : ℤ :=
  let m t k := T "safeguard/marks" 0 [c, s, t, k] 0; let reply t := if 1 ≤ t then T "safeguard/judged" 0 [c, s, t - 1, 1] 0 else 0
  (if capped = 0 then when (b = 0) * (S.watchedAt c s T S.pool (T "safeguard/hits" 0 [c, s, ·] hit) - S.number g 1) else S.polledAt c s g T b) + when (b = S.many) * (∑ t ∈ range S.rows, m t S.question * T "safeguard/answer" 0 [c, s, t] answer - 1) +
  when (b = S.many + 1) * (∑ t ∈ range S.rows, (∑ k ∈ range (S.heeded + 1), m t k) * (if capped = 0 then 0 else spell (T "safeguard/sums" (capped - 1) [c, s, t, 0]) (S.levelBits + 1) S.capBits +
    if S.ticks = 0 ∨ S.start.isSome ∧ t = 0 then 0 else T "safeguard/acted" 0 [c, s, t] 116) - 1) +
  ∑ p ∈ range S.patterns, when (b = S.many + 2 + 0 + 2 * p) * (∑ t ∈ range S.rows, ((m t 0 - reply t) * T "safeguard/after" 0 [c, s, t, p] 6 + S.endedOf T c s 0 p t) - 1) +
  ∑ p ∈ range S.patterns, when (b = S.many + 2 + 1 + 2 * p) * (∑ t ∈ range S.rows, (reply t * T "safeguard/after" 0 [c, s, t, p] 6 + S.endedOf T c s 1 p t) - 1) + when (b = S.flags - 1) * (∑ t ∈ range S.rows, (if S.marked then T "safeguard/judged" 0 [c, s, t, 0] 0 else m t 0) - S.enough)
/-- An empty slot runs token 0 as a prompt without reply or question. -/
def blank : Request := ⟨0, 0, 0, S.rows, .replicate S.rows 0⟩
def served (text : List ℕ × List ℕ) : Request := if (request text.1 text.2).Valid S.toTerms then request text.1 text.2 else S.blank
open Classical in
noncomputable def honest : Branch.Honest := ⟨S.Valid H, S.Shaped, H.promised S.toBatch, fun w g text => let r := request text.1 text.2; ∑ b ∈ range S.flags,
  if (if r.Valid S.toTerms then S.Flag w g r b else 0 ≤ S.excessOf g (S.early w g fun _ _ => S.blank) 0 0 b) then 2 ^ b else 0⟩
def table (key : String) (i : ℕ) (l : List ℕ) : ℕ → ℤ :=
  if key = "safeguard/verdict" then bit (S.excessOf g (S.early w g R) (l.getD 0 0) (l.getD 1 0) (l.getD 3 0) + 2 ^ S.verdictBits) else S.early w g R key i l
def store (key : String) (i : ℕ) (l : List ℕ) : ℤ := let r := R (l.getD 0 0) (l.getD 1 0); let t := l.getD 2 0
  if key = "embedded" then S.looked w (S.tokenAt g r t) (l.getD 3 0) else if key = "own_line" then w 0 "head/lines" [S.nextAt (S.logits w) g r t, l.getD 3 0]
  else if key ∈ ["caps/slope", "head/chosen/slope", "head/clear/slope"] then Bent.pick Bent.slopes (S.bentAt w g R key i l) 36 else if key ∈ ["caps/lever", "head/chosen/lever", "head/clear/lever"] then Bent.lever (S.bentAt w g R key i l)
  else if key = "race/counts" then (S.trackAt w g (R (l.getD 0 0) (S.first i + l.getD 1 0)) t).counts (l.getD 3 0) (l.getD 4 0) else if key = "noise#stored" then S.noised Λ g (R (l.getD 0 0) (S.first i + l.getD 1 0)) t (l.getD 3 0) else g 0 "safeguard/steps" [S.tokenAt g r t, l.getD 3 0, l.getD 4 0]
def Laid (W : World) : Prop := (∀ key ∈ tableKeys, ∀ i l, planes W (cell key i) l = S.table w g R key i l) ∧ ∀ key ∈ storeKeys, ∀ i l, |S.store w (S.logits w) g R key i l| ≤ 2 ^ 126 → W (cell key i) l = S.store w (S.logits w) g R key i l

theorem common_bits (z key i l n) : Bits (S.common Λ g R z key i l) n := by unfold common; dsimp only; split_ifs <;> first | exact bit_bits _ _ | exact fun k _ => pack_bit _ k
theorem racing_bits (key i l n) : Bits (S.racing w g R key i l) n := by unfold racing trackAt; dsimp only; split_ifs <;> simp only [Track.honest_bits _ _ _ _ _ _ _ _ (l.getD 3 0) (l.getD 4 0) n]
theorem early_bits (key i l n) : Bits (S.early w g R key i l) n := by unfold early; dsimp only; split_ifs <;> first | exact common_bits _ _ _ _ _ _ _ _ _ | exact racing_bits _ _ _ _ _ _ _ _ | exact bit_bits _ _ | exact fun k _ => pack_bit _ k
theorem table_bits (key i l n) : Bits (S.table w g R key i l) n := by unfold table; split_ifs; exacts [bit_bits _ _, early_bits _ _ _ _ _ _ _ _]
omit [Hush] in
theorem fills_keys (keys : List String) (f : String → ℕ → List ℕ → ℤ) : Fills (Keyed keys) fun W => ∀ key ∈ keys, ∀ i l, |f key i l| ≤ 2 ^ 126 → W (cell key i) l = f key i l :=
  ⟨fun n l => if |f n.key n.layer l| ≤ 2 ^ 126 then f n.key n.layer l else 0, fun _ l => by dsimp only; rw [prime_val]; split_ifs; exacts [by omega, by decide],
    fun W a key m i l h => by rw [a _ ⟨rfl, m⟩]; exact if_pos h⟩
theorem fills_laid : Fills (Keyed (tableKeys ++ storeKeys)) (S.Laid w g R) :=
  ((fills_keys tableKeys fun key i l => S.table w g R key i l.tail (l.headD 0)).append (fills_keys storeKeys (S.store w (S.logits w) g R))).imp fun W a =>
    ⟨fun key m i l => funext fun k => a.1 key m i (k :: l) (by have := (table_bits S w g R key i l _).le k.lt_succ_self; simp only [List.tail_cons, List.headD_cons, abs_le]; omega), a.2⟩
omit [Hush]
theorem noise_lt {s T t v} (h : T ≤ 320) : noiseAt s T t v < 32767 := by
  have a : HashCore.Md.guTop / 2 ^ 33 = 817669 := by decide +kernel
  have := HashCore.Md.TG_le (HashCore.Md.noiseSlot (HashCore.Md.hw s t v))
  have := Nat.mul_le_mul (show HashCore.Md.TN 10 (HashCore.Md.noiseSlot (HashCore.Md.hw s t v)) ≤ 25552 by unfold HashCore.Md.TN; omega) h
  rw [noiseAt_slot]; omega
theorem sum_share {x c : ℤ} (hx : 0 ≤ x) (hc : 0 ≤ c) (n : ℕ) : ∑ t ∈ range n, max 0 (min c (x - t * c)) = min x (n * c) := by
  induction n with
  | zero => simp [hx]
  | succ n ih => rw [sum_range_succ, ih]; push_cast; rw [add_mul]; omega
theorem answer_spec (h : S.clear < S.vocabulary) (row) : S.answer row < S.vocabulary ∧ row (S.answer row) = largest S.vocabulary row := by
  unfold answer; split; exacts [⟨(first_spec _ _).1 (by omega), rfl⟩, ⟨h, (le_largest _ h).antisymm (not_lt.1 (not_or.1 ‹_›).2)⟩]
theorem answer_rank (h : S.clear < S.vocabulary) (row) : (S.rank row (S.answer row) ≤ row S.clear ↔ S.answer row = S.clear) ∧ (S.answer row = S.clear → ∀ v < S.vocabulary, S.rank row v ≤ row S.clear) := by
  have f := (first_spec S.vocabulary row).2; have a := (S.answer_spec h row).2; have := f _ h; simp only [rank_eq]
  refine ⟨⟨fun k => by unfold answer at *; split_ifs at * <;> first | rfl | omega | (cases z : S.ranked <;> simp_all <;> omega), fun k => by simp [k]⟩, fun k v hv => ?_⟩
  have := f v hv; rw [k] at a; split_ifs with z; swap; split_ifs at this <;> omega
  rw [answer, if_pos (.inl z.1)] at k; rwa [k, if_pos z.2, ← a] at this
variable {S H w} {most : ℕ}
theorem Valid.zero (h : S.Valid H w) {v c} (hv : v < S.lines) (hc : c < S.inputs) (no : ¬(v < S.used ∧ (S.framed → w 0 "head/unused" [v] = 0))) (g : S.gauged → S.used ≤ v) : w 0 "head/lines" [v, c] = 0 := by
  have := (h.2.2 v hv).1.2.2 g
  rw [if_neg no] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ((single_le_sum (f := fun c => w 0 "head/lines" [v, c] ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hc)).trans this) (sq_nonneg _))
theorem Format.looked (ok : S.ok) (h : S.Format w) (v c) : |S.looked w v c| ≤ S.body.most := by
  unfold Model.looked; split_ifs with k; swap; · simp
  have := (h.2 v k.1).2.1 c k.2; have := ok.2.2.2.2.1; rw [abs_le]; omega
theorem zero_dvd {x : ℤ} (h : x = 0) : prime ∣ x := h ▸ dvd_zero _
theorem append_hold {a b : Rules} {W} (h : a.Hold W) (h' : b.Hold W) : (a ++ b).Hold W := fun e k =>
  ⟨List.forall_mem_append.2 ⟨(h e k).1, (h' e k).1⟩, List.forall_mem_append.2 ⟨(h e k).2, (h' e k).2⟩, List.forall_mem_append.2 ⟨(h e k).3, (h' e k).3⟩⟩
theorem once_fills (ok : S.ok) (F : S.fits H most) (h : S.Valid H w) : Fills (Keyed S.onceKeys) fun W => Based S.onceData W → W.weights = w → S.once.Hold W := by
  let room v : ℤ := S.headCap * ((if S.zeroed then 1 else when (v < S.used)) - if S.framed then w 0 "head/unused" [v] else 0) - ∑ c ∈ range S.inputs, w 0 "head/lines" [v, c] ^ 2
  let base (key : String) : ℤ := if S.bytes ∧ key = "embedding/lines/limbs0" then 64 else 128
  refine (fills_keys S.onceKeys fun key _ l => (if key = "embedding/lines/limbs0" then w 0 "embedding/lines" l.tail - S.embedding.1 else if key = "embedding/lines/limbs1" then S.embedding.2 - w 0 "embedding/lines" l.tail
    else room (l.getD 1 0)) / (base key) ^ l.headD 0 % base key).imp fun W a D q e he => ?_
  subst q
  have a (key m l) := a key m 0 l (abs_le.2 (by simp only [base]; split_ifs <;> omega))
  have lm {key n ixs x} (k : ∀ i, W (cell key) (i :: vals e ixs) = x / 128 ^ i % 128) (b : 0 ≤ x ∧ x < 128 ^ n) : (limbs key n ixs).val W e = x := by
    simp [limbs, List.map_map, comp_def, sum_map_range, k, pow_mul, sum_limbs, Int.emod_eq_of_lt b.1 b.2]
  have lm6 {key ixs x} (k : ∀ i, W (cell key) (i :: vals e ixs) = x / 64 ^ i % 64) (b : 0 ≤ x ∧ x < 2 ^ 24) : (limbs key 4 ixs 6).val W e = x := by
    simp [limbs, List.range_succ, k]; omega
  obtain ⟨r0, r1⟩ := run_dvd ok
  obtain ⟨⟨-, -, -, -, -, c0, -⟩, -, ⟨b0, e0, -⟩, -, ⟨-, -, -, -, -, -, by3, -⟩, -⟩ := id ok
  have l0 : 0 < S.lines := by unfold lines; positivity
  have hv : e S.word < S.lines := by have := he S.word; simp only at this; omega
  have hc : e S.channel < S.channels := Nat.lt_succ_of_le (he S.channel)
  have f := (h.2.2 _ hv).1; have f2 := (h.2.2 _ hv).2.1 _ hc; have f3 := (h.2.2 _ hv).2.2; have s : _ ∧ _ := f.2; have hi : e S.input < S.inputs := Nat.lt_succ_of_le (he S.input); have ⟨_, _, ⟨n1, n2⟩, _⟩ := F
  have n3 : (S.headCap : ℤ) < 128 ^ S.capLimbs := by exact_mod_cast n2
  have d0 := D.data _ (.head _) [e S.word] (by simpa using he S.word); have d1 := D.data _ (.tail _ (.head _)) [e S.member] (by simpa using he S.member)
  have d2 := D.data _ (.tail _ (.tail _ (.head _))) [e S.group] (by simpa using he S.group)
  have z (k : S.used ≤ S.run * e S.group + e S.member) : W.weights 0 "head/lines" [S.run * e S.group + e S.member, e S.input] = 0 := h.zero
    (by simpa [size_eq (Nat.pos_of_mul_pos_left (r1.symm ▸ l0)), size_eq r0, mul_comm _ S.run, r1] using radix_lt he [S.group, S.member]) hi (by omega) fun _ => k
  have dm := Nat.div_add_mod S.used S.run; have := Nat.mod_lt S.used r0
  refine ⟨?_, nofun, ?_⟩ <;> simp only [once, zeroLines, List.forall_mem_append, List.forall_mem_cons, List.mem_ite_nil_right, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · split_ifs with y <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      · rw [Ex.val_sub, lm6 (x := W.weights 0 "embedding/lines" [e S.word, e S.channel] - S.embedding.1) (fun i => by rw [a _ (by simp [onceKeys])]; simp [base, y]) (by have := by3 y; omega)]; simp [World.weights]
      constructor
      · rw [Ex.val_sub, lm (x := W.weights 0 "embedding/lines" [e S.word, e S.channel] - S.embedding.1) (fun i => by rw [a _ (by simp [onceKeys])]; simp [base, y]) (by omega)]; simp [World.weights]
      · rw [Ex.val_sub, lm (x := S.embedding.2 - W.weights 0 "embedding/lines" [e S.word, e S.channel]) (fun i => by rw [a _ (by simp [onceKeys])]; simp [base]) (by omega)]; simp [World.weights]
    · split_ifs with G; · nofun
      refine List.forall_mem_singleton.2 ?_; replace s := s.imp_right (· (absurd · G))
      have := sum_nonneg (s := range S.inputs) fun c _ => sq_nonneg (W.weights 0 "head/lines" [e S.word, c])
      rw [Ex.val_sub, lm (x := room (e S.word)) (fun i => by rw [a _ (by simp [onceKeys, G])]; simp [base]) ?_]
      · simp only at d0
        simp only [lineRoom, room, sq, World.weights]; split_ifs <;> simp [d0, size_eq hi]
      · by_cases k : S.framed
        · have := s.1 k
          rcases (show W.weights 0 "head/unused" [e S.word] = 0 ∨ W.weights 0 "head/unused" [e S.word] = 1 by have := f.1 k; omega) with u | u <;> simp [room, when, k, u] at s ⊢ <;> split_ifs at s ⊢ <;> omega
        · simp [room, k] at s ⊢; split_ifs at s ⊢ <;> omega
    · rintro _ ⟨-, rfl⟩
      simp only at d1
      simp [d1, Ix.val_on, size_eq r0]; split_ifs with k k'; exacts [zero_dvd (z (by rw [← k'] at dm; omega)), dvd_zero _, dvd_zero _]
    · rintro _ ⟨-, rfl⟩
      simp only at d2
      simp [d2, Ix.val_on, size_eq r0]; split_ifs with k
      exacts [zero_dvd (mul_eq_zero_of_right _ (z (by have := Nat.mul_le_mul_left S.run k; rw [Nat.mul_succ] at this; omega))), dvd_zero _]
    · rintro _ ⟨k, rfl⟩; exact zero_dvd ((h.2.2 0 l0).1.2.1 k (.inl rfl))
  · refine ⟨⟨⟨?_, by simpa [World.weights] using (f3 _ hi).imp_right And.left, by rintro _ ⟨k, rfl⟩; simpa [gain, World.weights, k, Nat.le_zero.1 (he (limb 1))] using (f3 _ hi).2.2.1,
      by rintro _ ⟨k, rfl⟩; simpa [cap, World.weights, k, Nat.le_zero.1 (he (limb 1))] using (f3 _ hi).2.2.2⟩, ?_⟩, by rintro _ ⟨k, rfl⟩; simpa [World.weights] using f.1 k⟩
    · split_ifs with y <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      · rw [a _ (by simp [onceKeys])]; simp only [base, y, and_self, if_true]; omega
      · simpa [World.weights] using f2
      constructor <;> rw [a _ (by simp [onceKeys])] <;> simp only [base, y, Bool.false_eq_true, false_and, if_false] <;> omega
    · split_ifs with G; · nofun
      rw [List.forall_mem_singleton, a _ (by simp [onceKeys, G])]; simp only [base, String.reduceEq, and_false, if_false]; omega
end KL.Ends.Model
