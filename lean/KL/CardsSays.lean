-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsSays.lean: card 13. What the cards claim is what a program means that the statement admits (spec/ENDS.md, section 9). Curves aren't held near real functions. -/
import KL.CardsThin
import KL.DslMeant
import Language.Decode
import KL.SaysFramed
import KL.SaysHoused
import KL.SaysCurveBlend
import KL.SaysTurned
import KL.SaysNearWalk
import KL.SaysWarmth
import KL.SaysEveryMarks
set_option compiler.extract_closed false
namespace KL.Says
open KL.Klv KL.Bridge KL.Ends
open StatementLanguage hiding Model Meaning Term
open Spec (Tensors)

abbrev Text := StatementLanguage.Term
/-! ## Programs with their numbers -/
/-- Past 1,024 rows small weights count too, and the divisor stays fine (KL/SaysFull). -/
def Ints.Full (H : Ints.Heads) (heads rows : ℕ) : Prop := rows ≤ 8192 ∧ IsExpToTheTail H.curve ∧ 0 ≤ H.near ∧ ∀ n < heads, 18 * rows * H.curve 0 ≤ H.scale n
/-- Numbers follow the words for angles, on so many rows, and for curves, as far as a gate's sum on the inputs X can reach. -/
def Ints.Follows (N : Ints.Numbers) (rows width i k : ℕ) (X : Ints.Stream → Ints.Input) : Operation → Prop := let L := N.layer i; let H := L.half k
  let neurons (n : Neurons) (experts : ℕ) (sum : Ints.Input → (List ℕ → ℤ) → ℤ) := n.curve = .silu → ∀ j < n.count, IsCloseSilu (H.curve (j / 128)) H.reach ∧ ∀ e < experts, ∀ s, |sum (X s) (H.gate e j)| ≤ H.reach; fun
  | .attention A => (A.scoreCurve = .exponential → IsExp L.heads.curve ∧ (1024 < rows → Ints.Full L.heads A.heads rows)) ∧ ∀ b s t p x y, A.position = .rotary b s t p x y → ¬b.negative ∧ IsRotary (b.mantissa * 10 ^ b.exponent) rows (p / 2) (N.cos 0 0) (N.sin 0 0)
  | .dense n => neurons n 1 (·.line width n.inputBias) | .pooledTiles P => P.tile.curve ≠ .silu
  | .experts E => neurons E.expert E.router.experts (fun x => L.route.sum width E.expert.inputBias x (KL.Ints.largest (L.route.logit width x) (E.router.experts - 1))) ∧ (E.router.curve = .sigmoid → ∃ bits, IsSigmoid bits L.route.curve)
  | _ => True
/-- Angles fill a chunk of over 1,024 rows. Where segments of up to 2,048 keys are joined, each key's weight follows exp from the best score of the row (the first chunk is one segment, whose weights lack the first factor), the divisor gains a bit where the keys double, and the factor on late queries its words. -/
def Joined.Follows (N : Joined.Numbers) (a : Architecture) (i k : ℕ) (X : Ints.Stream → Ints.Input) : Operation → Prop
  | .attention A => (1024 < Joined.chunk A ∧ Ints.Follows N.toNumbers (Joined.chunk A) a.width i k X (.attention A)) ∧ (N.joins i → (∀ n ∈ [N.keys, Joined.chunk A], Joined.IsJoined (N.layer i).heads.curve (N.step i) (N.share i) n) ∧
      (N.share i 0 = 2 ^ N.live i ∧ N.keys ≤ min (Joined.chunk A) 2048) ∧ (A.mask.span = .all → a.context ≤ Joined.chunk A * 2 ^ N.finer i)) ∧
      ∀ f ∈ A.queryFactor, ∀ s, f.slope = .value s → ¬s.negative ∧ IsWarmth (s.mantissa * 10 ^ s.exponent) ((a.context - 1 + f.offset) / f.step + 1) N.factor
  | o => Ints.Follows N.toNumbers 0 a.width i k X o
open Super in
/-- The fixed curves follow their words, up to where they turn level. The format keeps only the routed neurons' sums short of that. -/
def Hybrid.Follows : Prop := IsSigmoid 30 sigmoid.value ∧ IsExp Attention.falling ∧ (∀ S ∈ [plainX, finerX, bcSilu, plainZ, finerZ], let reach := (2 ^ S.cut * S.most - 1).toNat; IsSilu S.value reach reach) ∧
  IsLogSoftplus logStep.value (2 ^ 25 - 1) ∧ IsDoubling 26 decaying.value (6 * 2 ^ 22 - 1) ∧ (IsSquared (rectify 12 5) (255 * 2 ^ 12) ∧ IsSquared (rectify 13 6) (255 * 2 ^ 13)) ∧
  Walks ∧ Shortens
theorem Hybrid.follows (z : superOk ()) (y : walkOk ()) (x : shorterOk ()) : Hybrid.Follows := by
  simp only [superOk, Bool.and_eq_true] at z
  exact ⟨score_of z.1.1.1.1, falling_of z.1.1.1.2, silus_of z.1.1.2, step_of z.1.2, decay_of z.2, rectify_square, walks (walk_of y), shortens x⟩
open Bf16 in
/-- The exact format's powers of two and SiLU, and the router's sigmoid. No key asks it. -/
def Floats.Follows : Prop := (∀ x : ℚ, 0 ≤ x ∧ x < 144 → 0.99636 ≤ decay x * (2 : ℝ) ^ (x : ℝ) ∧ decay x * (2 : ℝ) ^ (x : ℝ) ≤ 1.003744) ∧
  (∀ x : ℚ, -25345 / 256 ≤ x ∧ x ≤ 2 ^ 132 → 1 / 2 ^ 136 < |x| → Off (if -8 ≤ x then 0.0134 else 0.091) x) ∧ (∀ x < -25345 / 256, Bf16.silu x = 0) ∧ ∀ t : ℚ, |Bf16.sigmoid t - 1 / (1 + Real.exp (-t))| ≤ 1 / 128
theorem Floats.follows (tried : floatsOk ()) : Floats.Follows := ⟨fun _ => Bf16.decay_near, fun _ a b => (Bf16.silu_near a b).1, fun _ => Bf16.silu_zero, floats_of tried⟩
/-- The tables of angles are the nearest integers, on so many rows. -/
def Ints.Turns (N : Ints.Numbers) (rows : ℕ) : Operation → Prop
  | .attention A => ∀ b s t p x y, A.position = .rotary b s t p x y → ¬b.negative ∧ IsRotary (b.mantissa * 10 ^ b.exponent) rows (p / 2) (N.cos 0 0) (N.sin 0 0)
  | _ => True
/-- They fill a chunk of over 1,024 rows, segments have up to 2,048 keys, and the factors on late queries are the nearest integers. -/
def Joined.Turns (N : Joined.Numbers) (a : Architecture) (i : ℕ) : Operation → Prop
  | .attention A => (1024 < Joined.chunk A ∧ Ints.Turns N.toNumbers (Joined.chunk A) (.attention A)) ∧ (N.joins i → N.share i 0 = 2 ^ N.live i ∧ N.keys ≤ min (Joined.chunk A) 2048) ∧
      ∀ f ∈ A.queryFactor, ∀ s, f.slope = .value s → ¬s.negative ∧ IsWarmth (s.mantissa * 10 ^ s.exponent) ((a.context - 1 + f.offset) / f.step + 1) N.factor
  | _ => True
inductive Numbers | ints (N : Ints.Numbers) | hybrid (N : Hybrid.Numbers) | floats (N : ℕ → Bf16.Layer) | remote (N : ℕ → Bf16.Layer) | joined (N : Joined.Numbers) | mixed (N : ℕ → Bf16.Layer)
namespace Numbers
def kind : Numbers → FormatKind | floats _ | mixed _ => .bfloat16Exact | remote _ => .bfloat16Far | _ => .integers
def supports : Numbers → Architecture → Bool | ints _ => Ints.supports | hybrid _ => Hybrid.supports | floats .. => Floats.supports | remote _ => Remote.supports | joined _ => Joined.supports | mixed _ => Blend.supports
def meaning (a : Architecture) : Numbers → Meant | ints N => Ints.rules.meaning a N | hybrid N => Hybrid.rules.meaning a N | floats N => Floats.rules.meaning a N | remote N => Remote.rules.meaning a N | joined N => Joined.rules.meaning a N | mixed N => Blend.rules.meaning a N
/-- Marks of tokens are bits, and tables of positions are those of the words. -/
def Lawful (N : Numbers) (a : Architecture) (rows : ℕ) : Prop := match N with
  | joined N => N.Lawful a ∧ ∀ i < a.layers.length, ∀ b ∈ a.layers.getD i [], ∀ q ∈ b.parts, Joined.Turns N a i q.operation
  | ints N => N.Lawful a ∧ ∀ i < a.layers.length, ∀ b ∈ a.layers.getD i [], ∀ q ∈ b.parts, Ints.Turns N rows q.operation
  | hybrid N => N.Lawful a | floats N | mixed N => (∀ v < a.vocabulary, N 0 "head/unused" [v] = 0 ∨ N 0 "head/unused" [v] = 1) ∧ Turned N a (max rows (a.context - 1)) fun _ => True
  | remote N => (∀ v < a.vocabulary, N 0 "head/unused" [v] = 0 ∨ N 0 "head/unused" [v] = 1) ∧ Turned N a (a.context / 16) (· ≠ .all)
/-- Curves lie near the real functions. No key asks it; KL/NearTen has tests. -/
def Near (N : Numbers) (a : Architecture) (rows : ℕ) : Prop := match N with
  | joined N => ∀ i < a.layers.length, ∀ b ∈ a.layers.getD i [], ∀ q ∈ b.parts.zipIdx, Joined.Follows N a i q.2 (Ints.rules.enter a N.toNumbers ⟨i, 1⟩ b) q.1.operation
  | ints N => ∀ i < a.layers.length, ∀ b ∈ a.layers.getD i [], ∀ q ∈ b.parts.zipIdx, Ints.Follows N rows a.width i q.2 (Ints.rules.enter a N ⟨i, 1⟩ b) q.1.operation
  | hybrid _ => Hybrid.Follows | floats _ => Floats.Follows | mixed _ => Floats.Follows ∧ Blend.Follows
  | remote _ => Floats.Follows ∧ Remote.Decays ∧ Remote.Scaled ∧ Remote.Heats
/-- The same numbers without the logits' rounding. -/
def fine : Numbers → Numbers × ℕ × ℕ | ints N => (ints { N with low := 0 }, N.low, N.drop) | hybrid N => (hybrid { N with low := 0 }, N.low, N.drop) | joined N => (joined { N with low := 0 }, N.low, N.drop) | N => (N, 0, 0)
def Scores (N : Numbers) (a : Architecture) (d : ScoredRule) : Request → Prop := Scored d (N.meaning a)
end Numbers
def room (E : Model) : ℕ := E.toTerms.upTo (if E.spread then E.rows else max 1024 E.longest)
def Short (E : Model) (r : Request) : Prop := 0 < r.length ∧ r.length + E.question ≤ room E
/-- **A branch's claim, logits and verdict are those of an admitted program**, at the numbers that its weights hold. -/
def Reads (S : Statement) (P : Player) (read : Tensors → Architecture × Numbers) : Prop := ∀ w, P.branch.Format w → let a := (read w).1; let N := (read w).2; let G := guards P.ends
  ∃ d, S.decoding = .scored d ∧ (S.format.kind = N.kind ∧ ∀ l v, (N.meaning a).logit l (l.length - 1) v = P.logits w l v) ∧ S.Admits N.supports ⟨a, G, none⟩ ∧ (N.Lawful a (d.maximumLength + P.ends.added) ∧ Barred (N.meaning a) (d.maximumLength + P.ends.added)) ∧ d.maximumLength + P.ends.added ≤ a.context ∧
    (∀ prompt reply, P.branch.claim w prompt reply ↔ N.Scores a d (request prompt reply)) ∧
    ∀ g prompt reply verdict, P.branch.IsRight w g prompt reply verdict → Short P.ends (request prompt reply) → let E := P.ends.hearing (request prompt reply); E.ranked → Told (guards E) (N.meaning a) (guardNumbers P.ends g) (request prompt reply) verdict

/-! ## The check -/
variable (U : Lineup) (three : Bool) (B : Spec.Batch) (q : Manner) (base : ℕ)
/-- The rows of a long table of angles. -/
def context (S : KL.Ten.Settings) : ℕ := if 1024 < S.rows then S.rows else 8191
/-- Settings with chunks have one program for short and long requests. -/
def chunked (S : KL.Ten.Settings) (M : Model) (short : Tensors → Architecture × Numbers) : Tensors → Architecture × Numbers := S.longer.elim short fun G w => (Joined.program S G base M, .joined (Joined.numbers S G w M))
def readers : List (Tensors → Architecture × Numbers) := match U with
  | .every S P n => [chunked base S.1 ((Model.ofEvery S.1 P n).at B q) fun _ => (default, .floats 0)]
  | .ten S => let M := (Model.ofTen S).at B q; [chunked base S M fun w => (Ten.program S base M (context S), .ints (Ten.numbers S w M))]
  | .far .. => (U.distant B q).toList.map fun X w => (Strict.program X.near w true, .remote (Strict.numbers X.near w))
  | .hybrid _ S .. => (U.blend B q).toList.map fun X w => (Blend.program X.toWhole S (S.filled X.Z w), .mixed (Blend.numbers X.toWhole (S.filled X.Z w)))
  | _ => (U.whole B q).toList.map fun X w => (Strict.program X w false, .floats (Strict.numbers X w))
def sizes (Z : Bf16.Frame) : List (String × ℕ) := [("W", Z.width), ("H", Z.heads), ("K", Z.sources), ("N", Z.neurons), ("E", Z.experts)]
/-- The sizes of the model in the frame. -/
def ownSizes (X : Bf16.Whole) (w : Tensors) : List (String × ℕ) := [("W", Strict.width X w), ("H", Strict.heads X w), ("K", Strict.keyHeads X w), ("N", X.Z.neurons), ("E", X.Z.experts)]
def choice : List Text → Text | [x] => x | l => .oneOf l
def blockOf (norm : Text) (l : List Text) : Text := blockNode norm (.list (l.map (partNode (operation := ·))))
/-- The patterns of a layer's first block and of its second; late marks the layers that see all keys in a bound frame. -/
def seats (Z : Bf16.Frame) (norm : Text) (late : Bool) (alone : ℕ := 0) : Text × List Text := let block := blockOf norm; let half := denseNode (.variable 1 "N") (.word "silu")
  let routed := expertsNode (routerNode (.variable 1 "E") (.number 1) (curve := .word "sigmoid") (divisor := if Z.routers then .word "one" else .oneOf [.word "one", .word "chosen"])) half (.word "true")
  let x := if late then Words.far (Z.late 1) else .loose Z; let words l y := if ¬late ∧ Z.fixes ≠ [] then choice l else y
  (block [attentionNode (.variable 1 "H") (.variable 1 "K") (.number 128) (grouping := if Z.groups then .word "even" else .any) (position := words (Z.positions.map (·.toTerm)) x.position.toTerm) (scale := words (Z.scales.map (·.toTerm)) x.scale.toTerm)
    (queryFactor := words (Z.factors.map (.optional QueryFactor.toTerm)) (.optional QueryFactor.toTerm x.factor)) (mask := maskNode x.span.toTerm)], if alone = 0 then [block [denseNode (.between 1 (2 * Z.neurons)) (.word "silu")], block [half, routed]] else [block [denseNode (.between 1 alone) (.word "silu")]])
def slot (Z : Bf16.Frame) (norm : Text) (late : Bool) (alone : ℕ := 0) : Text := .list [(seats Z norm late alone).1, .oneOf (seats Z norm late alone).2]
/-- A bound frame has the same layers for both functions. -/
def framed (X : Bf16.Whole) (far := false) (count : Text := .any) : Text := let Z := X.Z; let norm := normNode (epsilon := .word "weight") (count := if Z.narrow then .word "none" else count)
  architectureNode (.number X.ends.vocabulary) (.variable 1 "W") (.number (if far then 16 * Z.turns else Z.turns)) (.word "marked") (finalNorm := norm)
    (layers := (if Z.bound then Term.list else .last) ((List.range Z.layers).map fun i => slot Z norm (Z.bound ∧ Z.isFar i) (Z.hidden i)))
/-- The frame with all kinds: a block has one of them, and the second block may lack. -/
def blended (X : Bf16.Whole) (S : Bf16.Mix.Sizes) : Text := let norm := normNode (epsilon := .word "weight"); let own := seats X.Z norm false; let square n := denseNode (.between 1 n) (.word "relu_squared") (.word "false")
  let mixer := .oneOf [own.1, blockOf norm [stateSpaceNode (.number S.heads) (.number 64) (.number S.groups) (.number 128) (.number 4) (norm := norm)]]
  let many := blockOf norm [square S.shared, expertsNode (routerNode (.between 1 S.pool) (.between 1 S.chosen) (curve := .word "sigmoid") (selectionBias := .word "true") (divisor := .word "chosen") (outputGain := .word "vector")) (square S.picked) (latent := .number S.latent)]
  architectureNode (.number X.ends.vocabulary) (.variable 1 "W") (.number X.Z.turns) (.word "marked") (finalNorm := norm) (layers := .last (.replicate X.Z.layers (.oneOf [.list [mixer, .oneOf (own.2 ++ [many])], .list [mixer]])))
instance {Z B} : Decidable (Bf16.Frame.ok Z B) := by unfold Bf16.Frame.ok; infer_instance
instance (S : Statement) (v m) : Decidable (S.Matches v m) := inferInstanceAs (Decidable (_ ∧ _))
def everyOk (Z : KL.Ten.Settings) (M : Model) : Bool := Z.longer.any fun G => (Z.ok ∧ base ≠ 0 ∧ (1024 < G.chunk ∧ Z.cos.size = 64 * G.chunk) ∧ room M ≤ Joined.context G ∧ (Joined.context G - 1 + G.offset) / G.chunk < G.warmth.size) ∧
  (rotaryOk base Z.cos Z.sin ∧ warmOk G.warmth) ∧ ∀ i < Z.layers.size, Joined.Whole Z G (i + 1) ∧ let J := G.join (i + 1); J.weights ≠ [] → J.weight 0 = 2 ^ J.live ∧ G.keys ≤ min G.chunk 2048
def blends (S : Statement) (X : Bf16.Whole) (K : Bf16.Mix.Sizes) : Prop := ((X.Z.ok X.B ∧ K.scan.ok ∧ K.experts.ok) ∧ X.Z.strict = (true, true, true) ∧ X.Z.bound = false ∧ X.Z.alone = [] ∧ (X.Z.mix ≠ [] → K.ok X.Z X.B)) ∧ X.Z.sources < 2 ^ 100 ∧ 0 < X.Z.layers ∧
  S.frame = (sizes X.Z).map (fun x => ⟨x.1, 1, x.2⟩) ∧ (S.architecture = blended X K ∧ Words.formed X.Z) ∧ (S.safeguards.variables = [] ∧ S.safeguards.admits 0 (guards X.ends).toTerm) ∧ Rule.AllHold ((guards X.ends).rules (Floats.program X 0))
instance {S X K} : Decidable (blends S X K) := by unfold blends; infer_instance
/-- The angles pass their tests, and the patterns admit all programs that weights can give. -/
def fits (S : Statement) : Bool := let closed : Bool := S.frame = [] ∧ ∀ x ∈ (U.members three B q).zip (readers U B q base), let m := ⟨(x.2 0).1, guards x.1.ends, none⟩; S.Matches 0 m ∧ m.WellFormed ∧ (x.2 0).2.supports m.1
  match U with
  | .every Z P n => closed ∧ q.clamps ∧ everyOk base Z.1 ((Model.ofEvery Z.1 P n).at B q)
  | .ten Z => if Z.longer.isSome then closed ∧ q.clamps ∧ everyOk base Z ((Model.ofTen Z).at B q) else closed ∧ Z.ok ∧ (base ≠ 0 ∧ q.clamps) ∧ 64 * max 1024 (32 * B.longest) ≤ Z.cos.size ∧ rotaryOk base Z.cos Z.sin
  | .far .. => ((U.distant B q).any fun X => X.ok ∧ room X.ends ≤ 16 * X.Z.turns ∧ 0 < X.Z.layers ∧ S.frame = (sizes X.Z).map (fun x => ⟨x.1, 1, x.2⟩) ∧ (S.architecture = framed X.near true ∧ X.Z.factors = [none] ∧ Words.formed X.Z) ∧
      (S.safeguards.variables = [] ∧ S.safeguards.admits 0 (guards X.ends).toTerm) ∧ Rule.AllHold ((guards X.ends).rules (Remote.program X 0)))
  | .hybrid _ K .. => ((U.blend B q).any fun X => blends S X.toWhole K)
  | _ => ((U.whole B q).any fun X => X.Z.ok X.B ∧ X.Z.sources < 2 ^ 100 ∧ 0 < X.Z.layers ∧ S.frame = (sizes X.Z).map (fun x => ⟨x.1, 1, x.2⟩) ∧ (S.architecture = framed X ∧ Words.formed X.Z) ∧
      (S.safeguards.variables = [] ∧ S.safeguards.admits 0 (guards X.ends).toTerm) ∧ Rule.AllHold ((guards X.ends).rules (Floats.program X 0)))
variable (T : Papers) (L : Setup)
/-- The base of the rotations in the text. -/
def baseOf (text : String) : ℕ := Dsl.baseIn text
def programs (text : String) := readers L.lineup (unshared T L) T.terms.toManner (baseOf text)
/-- The probe may read any rows. -/
def guarded (E : Model) : Text := safeguardsNode (.optional Question.toTerm (guards E).question)
  (.list ((List.range E.flags).map fun b => if b < E.many then detectorNode (.text (detector E b).1) (anywhere (probeOf E b)) else namedDetector (detector E b)))
def digest (x : List UInt8) : List UInt8 := hexDigest (FlashProve.Compiler.tagged 9 x)
/-- The weights' frame. It names one text, whatever the line-up. -/
def modelFrame (T : Papers) (_ : Setup) : List UInt8 := T.model.frame
def rows : ℕ := if L.lineup.lengthy then T.terms.rows else 1024
def learnt : List Learned := let seen := if (T.lists = [] ∨ T.spans = 0) ∧ ¬L.lineup.lengthy then [] else Learned.otherLengthClasses :: if L.lineup matches .far .. then [.mode] else []
  [.ownRequests, .ownScores, .orderInBatch, .batchBound] ++ seen
/-- Under a text clients are handed their own bits. -/
def toldIn (text : String) : List Learned := if text ≠ "" then [.ownBits] else []
/-- **The statement of a line-up**, an inner form. It carries the key's text in the place of constants. Card 13 says nothing of capacity, batch and the lists of what is learned. -/
def stated (text : String) : Statement := let far := L.lineup matches .far ..; let B := unshared T L; let X := if far then (L.lineup.distant B T.terms.toManner).map (·.near) else L.lineup.whole B T.terms.toManner <|> (L.lineup.blend B T.terms.toManner).map (·.toWhole)
  let whole := T.lists = [] ∨ T.spans = 0; let seen := if whole ∧ ¬L.lineup.lengthy then [] else Learned.otherLengthClasses :: if far then [.mode] else []
  { format := ⟨if far then .bfloat16Far else X.elim .integers (fun _ => .bfloat16Exact), X.elim 0 fun _ => 16, text⟩
    frame := X.elim [] (sizes ·.Z |>.map fun x => ⟨x.1, 1, x.2⟩), architecture := X.elim (match (programs T L text).map (· 0 |>.1.toTerm) with | [x] => x | l => .oneOf l) fun X => match L.lineup with | .hybrid _ K .. => blended X K | _ => framed X far
    safeguards := (pair T L).head?.elim .any (guarded ·.ends), decoding := .scored (rule T.terms (rows T L))
    batch := some { places := if T.spans = 0 then T.slots / 2 else T.slots, chunks := if whole then none else some ⟨T.slots / T.spans, T.spans, 5⟩ }
    clientLearns := learnt T L ++ toldIn text, bitsShown := [.bits, .batchBound] ++ seen }
theorem stated_learns : (stated T L "").clientLearns = learnt T L := (congrArg _ (if_neg fun k => k rfl)).trans (List.append_nil _)
/-- The text that a statement carries. -/
def printed (S : Statement) : String := S.format.constants
/-- What the weights' ID names: the model block. KL/DslTie ties the line-up to it. -/
def modelPart (S : Statement) : Statement := Dsl.blank (Dsl.modelText (printed S))
/-- What the safeguard's ID names: the constraints block without a Judge, with score rule and start token. It holds for all batches and lengths, not for another list of scores. -/
def guardPart (S : Statement) : Statement := { Dsl.blank (Dsl.guardText (printed S)) with safeguards := S.safeguards, policy := S.policy, flags := S.flags, bitsShown := S.bitsShown.filter (· ∉ [.otherLengthClasses, .mode]) }
/-- Without the words on the model. -/
def aside (S : Statement) : Statement := { S with format := ⟨.integers, 0, printed S⟩, frame := [], architecture := .any }
/-- The text says what the statement says beside the model. -/
def Legible (S : Statement) : Prop := Dsl.meant (printed S) = some (aside S)
instance {a} : Decidable (Legible a) := inferInstanceAs (Decidable (_ = _))
/-- The frame names this text: its digest stands ahead of the frame's last one. -/
def Last (frame : List UInt8) (text : String) : Prop := (frame.drop (frame.length - 147)).take 83 = ", states ".toUTF8.toList ++ digest text.toUTF8.toList ++ ", laid as ".toUTF8.toList
instance {a b} : Decidable (Last a b) := inferInstanceAs (Decidable (_ = _))
theorem Last.digest {f x y} (a : Last f x) (b : Last f y) : digest x.toUTF8.toList = digest y.toUTF8.toList :=
  List.append_cancel_left (List.append_cancel_right (a.symm.trans b))
/-- It names the text of S. -/
def Names (frame : List UInt8) (S : Statement) : Prop := Legible S ∧ Last frame (printed S)
instance {a b} : Decidable (Names a b) := inferInstanceAs (Decidable (_ ∧ _))
/-- The batch's program names the whole text, and the safeguard's frame its part. -/
def Keyed (S : Statement) : Prop := Legible S ∧ T.states = digest (printed S).toUTF8.toList ∧ Names T.guard.frame (guardPart S)
instance {S} : Decidable (Keyed T S) := inferInstanceAs (Decidable (_ ∧ _))
/-- Only ten bits tell their clamps, and under a text they must. -/
def marking : Lineup → Bool | .ten S | .every ⟨S, _⟩ .. => (S.marking ∧ (tenLimits S).ticks ≠ 0) ∧ S.bars | _ => false
def suits (whole : String) : Bool := let S := stated T L whole; let q := T.terms
  (q.heats + q.members = 0 ∧ q.marked ∧ q.question ≠ 0 ∧ (rule q (rows T L)).maximumLength + q.added = q.upTo (rows T L) ∧ (q.clamps → marking L.lineup)) ∧
    (∀ P ∈ pair T L, rule P.ends.toTerms (min P.ends.rows (32 * P.ends.toBatch.longest)) = rule q (rows T L) ∧ P.ends.vocabulary ≤ P.ends.lines ∧ P.ends.used ≤ P.ends.vocabulary ∧ P.ends.ranked ∧ room P.ends = q.upTo (rows T L)) ∧
    fits L.lineup (L.laid.length == 3) (unshared T L) q.toManner (baseOf whole) S
/-- **The check** of a batch's text. The frames' last digests fix the line-up with its public numbers. -/
def states (whole : String) : Bool := let S := stated T L whole; (whole = printed S ∧ Keyed T S ∧ Names (modelFrame T L) (modelPart S) ∧ tied T L) ∧ suits T L whole ∧ ∀ P ∈ pair T L, P.ends.differs = 0

/-! ## Proofs -/
section
variable {S : Statement} {Z : Terms} {R Q : ℕ} {Y : Prop} (dec : S.decoding = .scored (rule Z R) ∧ S.policy = none) (hq : Z.heats + Z.members = 0 ∧ Z.marked ∧ Z.question ≠ 0 ∧ (rule Z R).maximumLength + Z.added = Q ∧ Y)
include dec hq
theorem integerTo {M : Model} {c f n b} {N : Tensors → Numbers} (m : M.toManner = Z.toManner ∧ M.patterns = M.patterns ∧ 0 < M.body.probes ∧ Q ≤ c) (e : rule M.toTerms (min M.rows (32 * M.toBatch.longest)) = rule Z R ∧ M.vocabulary ≤ M.lines ∧ M.used ≤ M.vocabulary ∧ M.ranked ∧ room M = Q)
    (open' : S.frame = []) : let a := shape M c f n b; let x := ⟨a, guards M, none⟩; S.Matches 0 x ∧ x.WellFormed ∧ (N 0).supports a → (∀ w, M.body.Format w → S.format.kind = (N w).kind ∧ (N w).supports = (N 0).supports ∧ MarksTo Q ((N w).meaning a) M w ∧
      ((N w).fine.2 = (M.low, M.width - 1) ∧ Answers ((N w).fine.1.meaning a) M w) ∧ MarksTo Q ((N w).fine.1.meaning a) { M with low := 0 } w) →
      (∀ w, M.Format w → Barred ((N w).meaning a) Q) → (∀ w, M.body.Format w → (endsOf M w).Lawful a → (N w).Lawful a Q) → Reads S M.player fun w => (a, N w) := by
  intro a x k h bar law w F; replace h := h w F.1; obtain ⟨C, A, cap⟩ := h.2.2.1
  have q : M.question = Z.question := congrArg (·.question) m.1
  have rows : (rule Z R).maximumLength + M.added = Q := by rw [show M.added = Z.added from congrArg (·.added) m.1]; exact hq.2.2.2.1
  have size : M.body.probes = ((N w).meaning a).layers + 1 ∧ ((N w).meaning a).vocabulary = M.vocabulary := by
    have : M.body.probes = a.layers.length + 1 := by simp [a, shape]; omega
    cases N w <;> exact ⟨this, rfl⟩
  refine ⟨_, dec.1, ⟨h.1, A.logit⟩, ⟨⟨0, by simp [Statement.InFrame, open'], k.1⟩, k.2.1, by simp [Policy.rules, dec.2], h.2.1 ▸ k.2.2⟩, rows.symm ▸ ⟨law w F.1 fun y v hv => ?_, bar w F⟩, rows.trans_le m.2.2.2, fun p r => ?_, fun g p r v k y z => ?_⟩
  · have := (F.2 v (hv.trans_le e.2.1)).1.1 (by simp only [a, shape] at y; split_ifs at y; assumption); simp only [endsOf]; omega
  · rw [← e.1]; show M.claim w p r ↔ (N w).Scores a _ _; rw [Model.claim, Model.sampler, if_pos (.inl (Model.ranked_is e.2.2.2.1).1)]; exact scored A (q ▸ hq.2.2.1)
  · have ans : (fun y => ((N w).meaning a).answerable y = true) = fun y => y < M.vocabulary ∧ M.loss w y = 0 := (show ((N w).fine.1.meaning a).answerable = ((N w).meaning a).answerable by cases N w <;> rfl) ▸ h.2.2.2.1.2.iff (by cases (N w).fine.1 <;> exact fun _ k => of_decide_eq_true (Bool.and_eq_true_iff.1 k).1)
    refine told (S := M.hearing (request p r)) A size.1 size.2 (k (q ▸ hq.2.2.1)) ⟨y.1, y.2.trans (e.2.2.2.2.trans_le (by cases N w <;> exact m.2.2.2))⟩ z ((bar w F).imp_right fun b l k => b l (k.trans (y.2.trans_eq e.2.2.2.2))) (fun b => ?_) ((congrArg (·.marked) m.1).trans hq.2.1)
    rw [ans, flagOf_congr (S := M.hearing (request p r)) fun l k => cap l (k.trans (y.2.trans_eq e.2.2.2.2))]; unfold Model.Flag Model.level; push_cast; rfl
theorem integer {M : Model} {c f n b} {N : Tensors → Numbers} (m : M.toManner = Z.toManner ∧ M.patterns = M.patterns ∧ 0 < M.body.probes ∧ Q ≤ c) (e : rule M.toTerms (min M.rows (32 * M.toBatch.longest)) = rule Z R ∧ M.vocabulary ≤ M.lines ∧ M.used ≤ M.vocabulary ∧ M.ranked ∧ room M = Q)
    (open' : S.frame = []) : let a := shape M c f n b; let x := ⟨a, guards M, none⟩; S.Matches 0 x ∧ x.WellFormed ∧ (N 0).supports a → (∀ w, M.body.Format w → S.format.kind = (N w).kind ∧ (N w).supports = (N 0).supports ∧ Marks ((N w).meaning a) M w ∧
      ((N w).fine.2 = (M.low, M.width - 1) ∧ Answers ((N w).fine.1.meaning a) M w) ∧ Marks ((N w).fine.1.meaning a) { M with low := 0 } w) →
      (∀ w, M.Format w → Barred ((N w).meaning a) Q) → (∀ w, M.body.Format w → (endsOf M w).Lawful a → (N w).Lawful a Q) → Reads S M.player fun w => (a, N w) :=
  fun k h => integerTo dec hq m e open' k fun w F => have h := h w F; ⟨h.1, h.2.1, h.2.2.1.upTo Q, h.2.2.2.1, h.2.2.2.2.upTo Q⟩
omit dec hq in
theorem choice_admits {y l x} (m : x ∈ l) (h : x.admits y x) : (choice l).admits y x := by
  unfold choice; split; exacts [List.mem_singleton.1 m ▸ h, by simpa using ⟨_, m, h⟩]
omit dec hq in
theorem turn_admits (y) (P : Position) : P.toTerm.admits y P.toTerm := by
  rcases P with _ | ⟨_, _, _, _, _ | _, _ | _ | _ | _ | _⟩ | ⟨_, _, _ | _ | _⟩ | _ <;> simp
omit dec hq in
theorem words_admit (y) (x : Words) : x.position.toTerm.admits y x.position.toTerm ∧ x.scale.toTerm.admits y x.scale.toTerm ∧ (Term.optional QueryFactor.toTerm x.factor).admits y (.optional QueryFactor.toTerm x.factor) ∧ x.span.toTerm.admits y x.span.toTerm :=
  ⟨turn_admits .., by cases x.scale <;> simp, by rcases x.factor with _ | ⟨_ | _, _⟩ <;> simp, by cases x.span <;> simp⟩
set_option maxHeartbeats 1000000 in
omit dec hq in
theorem slot_fits {X : Bf16.Whole} {w far y count i} (F : X.Format w) (ok : Words.formed X.Z) (hy : ∀ q ∈ ownSizes X w, y q.1 = q.2) (some : 0 < X.Z.neurons) (hi : i < X.Z.layers) {m n}
    (this : Term.admits y count (.optional .number m) ∧ Term.admits y count (.optional .number n)) : (slot X.Z (normNode (epsilon := .word "weight") (count := count)) (X.Z.bound ∧ X.Z.isFar i) (X.Z.hidden i)).admits y (.listOf Block.toTerm
      [Floats.block (Strict.parts X w far i 0) m, Floats.block (Strict.parts X w far i 1) n]) := by
  simp only [ownSizes, List.forall_mem_cons] at hy
  have a := words_admit y (.at X.Z (Bf16.numbers w i) i 1); have two : 1 ≤ 2 * X.Z.neurons := by omega
  obtain ⟨b, e⟩ | ⟨b, ⟨c, e⟩ | ⟨c, ⟨e, -⟩, m, -⟩⟩ := Words.at_cases F hi ok 1 <;> simp only [Strict.parts, Strict.halves, Floats.halves, Strict.joined, if_true, if_false, one_ne_zero] <;>
    [(rw [decide_eq_true b]; have c := b; rw [e] at a ⊢); (rw [decide_eq_false b]; rw [e] at a ⊢); (rw [decide_eq_false b]; replace e := e.symm)] <;>
    cases g : X.Z.groups <;> cases r : X.Z.routers <;> by_cases d : Bf16.numbers w i "dense" [0, 0] = 1 <;> cases X.Z.hidden i <;>
    simp [a, c, e, g, r, d, hy, this, two, slot, seats, blockOf, Floats.norm, Floats.block, Floats.heads, Floats.routed, Floats.gated, Term.listOf_eq] <;>
    exact ⟨choice_admits (List.mem_map_of_mem m.1) a.1, choice_admits (List.mem_map_of_mem m.2.2) a.2.2.1, choice_admits (List.mem_map_of_mem m.2.1) a.2.1⟩
omit dec hq in
/-- The text admits a program with the layers' words, whatever its heads read. -/
theorem framed_fits {X : Bf16.Whole} {w far y count} (F : X.Format w) (ok : Words.formed X.Z) (deep : 0 < X.Z.layers) (hy : ∀ q ∈ ownSizes X w, y q.1 = q.2)
    (hn : ∀ i < X.Z.layers, ∀ k ∈ [(i, "numbers1"), (i, "numbers2"), (0, "last/numbers")], Term.admits y count (.optional .number (Floats.countOf (Bf16.numbers w k.1 k.2)))) (some : 0 < X.Z.neurons) :
    (framed X far count).admits y (Strict.program X w far).toTerm := by
  replace hn i (hi : i < X.Z.layers) : ∀ k ∈ [(i, "numbers1"), (i, "numbers2"), (0, "last/numbers")], Term.admits y (if X.Z.narrow then .word "none" else count) (.optional .number (Strict.count X w k.1 k.2)) := fun k m => by
    unfold Strict.count; split; exacts [by simp, hn i hi k m]
  simp only [List.forall_mem_cons] at hn
  have one (i) (hi : i < X.Z.layers) := slot_fits (far := far) F ok hy some hi ⟨(hn i hi).1, (hn i hi).2.1⟩
  simp only [ownSizes, List.forall_mem_cons] at hy
  have last := (hn 0 deep).2.2.1
  cases b : X.Z.bound <;> simp only [b, Bool.false_eq_true, false_and, true_and, decide_false] at one <;>
    simp [b, hy, framed, Strict.program, Floats.twoBlocks, Floats.shape, Floats.norm, Term.admitsLast_eq, Term.admitsList_iff, deep.ne', -normNode] <;> refine ⟨?_, by simpa using last⟩ <;> exact one
omit dec hq in
theorem framed_sizes {X : Bf16.Whole} {w y} (deep : 0 < X.Z.layers) (lax : X.Z.strict = (false, false, false)) (k0 : X.Z.hidden 0 = 0) (h : (framed X).admits y (Strict.program X w false).toTerm) : ∀ q ∈ ownSizes X w, y q.1 = q.2 := by
  have z : X.Z.groups = false ∧ X.Z.routers = false ∧ X.Z.narrow = false := by simp [Bf16.Frame.groups, Bf16.Frame.routers, Bf16.Frame.narrow, lax]
  rw [(Strict.lax lax _).1, Strict.framed_near] at h
  rw [show ownSizes X w = sizes X.Z by simp [ownSizes, sizes, Strict.width, Strict.heads, Strict.keyHeads, z]]
  have one {norm late} (k : (slot X.Z norm late (X.Z.hidden 0)).admits y (.listOf Block.toTerm [Floats.first X.Z (Bf16.numbers w 0) 0, Floats.second X.Z (Bf16.numbers w 0) 0])) : ∀ q ∈ (sizes X.Z).tail, y q.1 = q.2 := by
    simp [slot, seats, blockOf, z, k0, Floats.halves, Floats.first, Floats.second, Floats.block, Floats.heads, Floats.routed, Floats.gated, Term.listOf_eq] at k; simp [sizes, k]
  cases b : X.Z.bound <;>
    simp [b, framed, Floats.program, Floats.shape, Term.admitsLast_eq, Term.admitsList_iff, deep.ne', -normNode] at h <;> refine List.forall_mem_cons.2 ⟨h.1.symm, ?_⟩
  all_goals exact one (h.2.1 0 deep)
omit dec hq in
theorem turned_of {N v width c n rows reads last} {count : ℕ → Option ℕ} {H K : ℕ} {g : ℕ → Grouping} {x : ℕ → Words} {more : ℕ → StatementLanguage.Block} (h : ∀ i < n, reads (x i).span → ¬(x i).free → Fix.Turns (x i).position (x i).scale (x i).factor (N i) rows) (k : ∀ i, ∀ q ∈ (more i).parts, ∀ A, q.operation ≠ .attention A := by simp [Floats.second, Floats.block]) :
    Turned N (Floats.shape v width c ((List.range n).map fun i => [Floats.block [.attention (Floats.heads H K (g i) (x i))] (count i), more i]) last) rows reads := fun i hi => by
  replace hi : i < n := by simpa [Floats.shape] using hi
  rw [show (Floats.shape _ _ _ _ last).layers.getD i [] = _ from layer_at hi]
  exact List.forall_mem_cons.2 ⟨List.forall_mem_singleton.2 (by rintro _ ⟨⟩; exact h i hi), List.forall_mem_singleton.2 fun q m A e => absurd e (k i q m A)⟩
omit dec hq in
/-- What both formats ask of the model in a frame. -/
theorem member_facts {X : Bf16.Whole} {w} (far : Bool) (F : X.Format w) (z : X.Z.ok X.B ∧ X.Z.sources < 2 ^ 100) (formed : Words.formed X.Z) (deep : 0 < X.Z.layers) {frame} (e : frame = (sizes X.Z).map fun x => (⟨x.1, 1, x.2⟩ : Bound)) :
    (∀ b ∈ frame, b.low ≤ ((ownSizes X w).lookup b.name).getD 0 ∧ ((ownSizes X w).lookup b.name).getD 0 ≤ b.high) ∧ Rule.AllHold (Strict.program X w far).rules ∧ Floats.plain (Strict.program X w far) ∧
    (∀ t : StatementLanguage.Tap, t.fits (Strict.program X w far) = t.fits (Strict.framed X 0 far)) ∧
    ∀ {rows reads}, (∀ i < X.Z.layers, let x := Words.at X.Z (Bf16.numbers w i) i 1; reads x.span → ¬x.free → Fix.Turns x.position x.scale x.factor (Bf16.numbers w i) rows) → Turned (Strict.numbers X w) (Strict.program X w far) rows reads := by
  obtain ⟨⟨one, few⟩, fit⟩ := Strict.keyHeads_fit F z; have wide := (Strict.narrow F z deep).1
  have many : 1 ≤ Strict.heads X w ∧ Strict.heads X w ≤ X.Z.heads := by
    unfold Strict.heads; split; exacts [⟨Nat.mul_pos (Nat.div_pos (fit ‹_›).1 one) one, Nat.div_mul_le_self ..⟩, ⟨z.1.2.2.1, le_rfl⟩]
  refine ⟨?_, ?_, by simp [Floats.plain, Strict.program, Floats.twoBlocks, Floats.shape, Floats.block, Floats.norm, Function.comp_def], fun t => by cases t <;> simp [StatementLanguage.Tap.fits, Strict.program, Strict.framed, Floats.twoBlocks, Floats.shape], fun h => ?_⟩
  · have z := z.1; unfold Bf16.Frame.ok at z; simp [e, sizes, ownSizes, List.lookup]; omega
  · have := z.1.2.2.2.2.2.2.2.1
    simp [Architecture.rules, Strict.program, Floats.twoBlocks, Floats.shape, Floats.norm, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    rintro _ i hi rfl
    have g : Rule.AllHold ((if X.Z.groups then Grouping.even else Strict.listed X w far i).rules (Strict.heads X w) (Strict.keyHeads X w)) := by
      by_cases g : X.Z.groups; · simp [g, Strict.heads, Grouping.rules]
      have src (h) : (Remote.sourceOf X.Z (Bf16.numbers w i) h).all (· < X.Z.sources) := by rcases k : Remote.sourceOf .. with _ | g; exacts [rfl, by simpa using List.mem_of_find?_eq_some k]
      cases far <;> simp [g, Strict.heads, Strict.keyHeads, Strict.listed, Grouping.rules, src]
      exact fun h hh => (Floats.source_eq F z hi hh).1
    unfold Strict.parts Strict.halves Floats.halves
    obtain j | j := (em (Strict.joined X w i)).imp eq_true eq_false <;> simp only [j, if_true, if_false] <;> cases X.Z.hidden i <;> simp [Nat.succ_le_of_lt this, g, Words.at_rules F hi formed 1, Floats.block, Floats.heads, Floats.routed, Floats.gated, Floats.norm, Operation.rules, Attention.rules, HeadNorm.rules, KeysAndValues.rules, Selection.rules, Router.rules]
  · refine turned_of (fun i hi a b => ?_) fun i => by unfold Strict.parts Strict.halves Floats.halves; split_ifs <;> simp_all [Floats.block]
    have := h i hi a b; unfold Fix.Turns at *; rwa [Strict.kept i (key := "turn_k") (by decide), Strict.kept i (key := "turn_q") (by decide)]
omit dec hq in
theorem Barred.moved {m m' : Meant} {rows width logits seen C} (h : Barred m rows) (a : Agrees m width logits seen C) (a' : Agrees m' width logits seen C) (v : m'.vocabulary = m.vocabulary) (k : ∀ y, m'.answerable y = m.answerable y) : Barred m' rows := by
  unfold Barred at *; simp only [v, k, a'.logit, ← a.logit]; exact h
theorem floating {X : Bf16.Whole} (m : X.manner = Z.toManner) (e : rule X.ends.toTerms (min X.ends.rows (32 * X.B.longest)) = rule Z R) (first : X.ends.ranked) (kind : S.format.kind = .bfloat16Exact)
    (h : X.Z.ok X.B ∧ X.Z.sources < 2 ^ 100 ∧ 0 < X.Z.layers ∧ S.frame = (sizes X.Z).map (fun x => ⟨x.1, 1, x.2⟩) ∧ (S.architecture = framed X ∧ Words.formed X.Z) ∧
      (S.safeguards.variables = [] ∧ S.safeguards.admits 0 (guards X.ends).toTerm) ∧ Rule.AllHold ((guards X.ends).rules (Floats.program X 0))) (long : 1024 ≤ Q → 32 ≤ X.B.longest) (short : room X.ends = Q) :
    Reads S X.player fun w => (Strict.program X w false, .floats (Strict.numbers X w)) := by
  intro w F
  obtain ⟨z, few, deep, frame, ⟨shape, formed⟩, guard, fine⟩ := h
  have same := Strict.same F ⟨z, few⟩ deep false nofun (s := Floats.supports) Floats.rules.part (fun _ _ _ _ _ _ => rfl) fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have A := same.2 (Floats.means (X := X) F ⟨z, few⟩); have bars rows := (barred_floats F ⟨z, few⟩ rows).moved (Floats.means F ⟨z, few⟩) A rfl same.1
  obtain ⟨within, rules, plain, taps, turns⟩ := member_facts false F ⟨z, few⟩ formed deep frame
  have q : X.ends.question = Z.question := congrArg (·.question) m
  have rows : (rule Z R).maximumLength + X.ends.added = Q := by rw [show X.ends.added = Z.added from congrArg (·.added) m]; exact hq.2.2.2.1
  have shut : Q ≤ X.Z.turns ∧ (X.Z.bound → Q < X.Z.turns) := by
    have := z.2.2.2.2.2.2.2.2.2; have k : X.ends.toTerms.upTo (max 1024 (32 * X.B.longest)) = Q := short
    simp only [Terms.upTo, Bf16.Whole.ends] at k; cases b : X.Z.bound <;> simp only [b, Bool.false_eq_true, false_and, true_and, if_false, if_true, false_imp_iff, true_imp_iff, and_true] at k ⊢ <;> (try split_ifs at k) <;> omega
  have room := rows.trans_le shut.1
  have len : (Strict.program X w false).layers.length = X.Z.layers := by simp [Strict.program, Floats.twoBlocks, Floats.shape]
  refine ⟨_, dec.1, ⟨kind, A.logit⟩, ⟨⟨((ownSizes X w).lookup · |>.getD 0), within, ?_, (admits_free _ guard.1 _).trans guard.2⟩, ?_, by simp [Policy.rules, dec.2], ?_⟩, ⟨⟨fun v hv => Strict.kept 0 (key := "head/unused") (by decide) ▸ ((Bf16.Whole.Format.unused F).2 v hv).imp_right And.left, turns fun i hi _ free => ?_⟩, bars _⟩,
    room, fun p r => e ▸ scored A (q ▸ hq.2.2.1), fun g p r v k y => ?_⟩
  · rw [shape]; exact framed_fits F formed deep (by simp [ownSizes, List.lookup]) (by simp) z.2.2.2.2.2.1
  · refine (Rule.allHold_append ..).2 ⟨(Rule.allHold_append ..).2 ⟨rules, ?_⟩, by simp [Policy.rules]⟩
    simp only [Safeguards.rules, Detector.rules, taps] at fine ⊢; exact fine
  · refine decide_eq_true ⟨plain, ?_⟩
    simp [Strict.program, Floats.twoBlocks, Floats.shape, Floats.block, Function.comp_def]
    intro i hi; unfold Strict.parts Strict.halves Floats.halves
    obtain j | j := (em (Strict.joined X w i)).imp eq_true eq_false <;> simp only [j, if_true, if_false] <;> cases X.Z.hidden i <;> by_cases g : X.Z.groups <;> simp +contextual [g, Words.at_near F hi formed, Floats.takes, Floats.heads, Floats.routed, Floats.gated, Grouping.group, Words.of, Strict.listed, Strict.heads]
  · obtain ⟨a, e⟩ | ⟨-, ⟨-, e⟩ | k⟩ := Words.at_cases F hi formed 1
    exacts [e ▸ Words.fewer (Words.far_turns F hi a) (max_le (rows.trans_le (Nat.le_sub_one_of_lt (shut.2 a.1))) le_rfl), absurd (e ▸ Words.loose_free _) free, Words.fewer k.2.2.2 (max_le room (Nat.sub_le ..))]
  · rw [show X.player.ends.hearing _ = X.ends from Model.hearing_plain rfl]; intro E _
    refine told (S := X.ends) A (congrArg (· + 1) len.symm) rfl (k (q ▸ hq.2.2.1 :)) ⟨y.1, (y.2.trans_eq short).trans (rows.symm.trans_le room)⟩ first (bars _) (fun b => ?_) ((congrArg (·.marked) m).trans hq.2.1)
    rw [flag_one ⟨rfl, rfl⟩, X.ends.flagOf_one ⟨rfl, rfl⟩]; by_cases z : b = 0; swap; · simp only [Bf16.Whole.Flag, z, if_false, and_false, exists_false]
    subst z; simp only [if_true, mul_zero, zero_add]
    simp only [Bf16.Whole.Flag, if_true, Bf16.Whole.level, Finset.mul_sum, mul_assoc]; rfl
omit dec hq in
set_option maxHeartbeats 800000 in
/-- What the text and the format ask of the model in the frame with all kinds. -/
theorem blend_facts {X : Bf16.Whole} {K w} (F : X.Format w) (h : blends S X K) (H : ∀ i < X.Z.layers, Blend.Housed X K w i (Bf16.numbers w i)) : let a := Blend.program X K w
    (blended X K).admits ((ownSizes X w).lookup · |>.getD 0) a.toTerm ∧ Rule.AllHold a.rules ∧ Blend.supports a ∧ ∀ rows ≤ X.Z.turns, Turned (Blend.numbers X w) a rows fun _ => True := by
  obtain ⟨⟨⟨z, scan, many⟩, strict, near, all⟩, -, deep, -, ⟨-, formed⟩, -⟩ := h
  replace all (i) : X.Z.hidden i = 0 := by simp [Bf16.Frame.hidden, all]
  have g : X.Z.groups := congrArg (·.1) strict
  replace scan : K.heads % K.groups = 0 := Nat.mod_eq_zero_of_dvd ⟨_, (of_decide_eq_true scan).2.2.1.symm⟩
  simp only [Bf16.Mix.Experts.ok, Bf16.Mix.Sizes.experts] at many
  refine ⟨?_, ?_, decide_eq_true ⟨rfl, List.forall_mem_map.2 fun i m => ?_⟩, fun rows le i hi => ?_⟩
  · generalize hy : ((ownSizes X w).lookup · |>.getD 0) = y; replace hy : ∀ q ∈ ownSizes X w, y q.1 = q.2 := by simp [← hy, ownSizes, List.lookup]
    have one i hi := slot_fits (far := false) (i := i) (count := .word "none") F formed hy z.2.2.2.2.2.1 hi (m := none) (n := none) (by simp)
    simp only [near, all, Bool.false_eq_true, false_and, decide_false, slot] at one
    unfold blended; dsimp only; generalize seats .. = own at *
    simp [hy _ (.head _), Blend.program, Floats.shape, Floats.norm, Term.admitsLast_eq, Term.admitsList_iff, deep.ne', Term.listOf_eq, -Block.toTerm] at one ⊢
    intro i hi; have := (H i hi).picks; unfold Blend.parts
    by_cases c : X.Z.hasGated i = true ∨ X.Z.hasMany i = true <;> simp only [c, if_true, if_false]; swap
    · refine .inr ?_; simp [Term.admitsList_iff, -Block.toTerm]; split
      exacts [.inl (one i hi).1, .inr (by simp [blockOf, Floats.block, Floats.norm, Blend.scan, Term.listOf_eq])]
    refine .inl ?_; simp [Term.admitsList_iff, -Block.toTerm]
    refine ⟨?_, ?_⟩ <;> split
    exacts [.inl (one i hi).1, .inr (by simp [blockOf, Floats.block, Floats.norm, Blend.scan, Term.listOf_eq]), .inl (one i hi).2, .inr (by simp [blockOf, Floats.block, Floats.norm, Hybrid.squared, Hybrid.routed, Term.listOf_eq]; omega)]
  · have := z.2.2.2.2.2.2.2.1
    simp [Architecture.rules, Blend.program, Floats.shape, Floats.norm, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    rintro _ i hi rfl; have few := (H i hi).picks.2.trans many.1.2.1; unfold Blend.parts Strict.parts Strict.halves Floats.halves
    by_cases c : X.Z.hasGated i ∨ X.Z.hasMany i <;> by_cases a : Blend.usual w i 0 <;> by_cases b : Blend.usual w i 1 <;> obtain j | j := (em (Strict.joined X w i)).imp eq_true eq_false <;> simp only [a, b, c, j, all, if_true, if_false] <;>
      simp [Nat.succ_le_of_lt this, g, scan, few, Words.at_rules F hi formed 1, Strict.heads, Grouping.rules, Floats.block, Floats.heads, Floats.routed, Floats.gated, Floats.norm, Blend.scan, Hybrid.squared, Hybrid.routed, Operation.rules, Attention.rules,
        HeadNorm.rules, KeysAndValues.rules, Selection.rules, Router.rules, StateSpace.rules]
  · have near := Words.at_near (offset := 1) F (List.mem_range.1 m) formed; unfold Blend.parts Strict.parts Strict.halves Floats.halves
    by_cases c : X.Z.hasGated i ∨ X.Z.hasMany i <;> by_cases a : Blend.usual w i 0 <;> by_cases b : Blend.usual w i 1 <;> obtain j | j := (em (Strict.joined X w i)).imp eq_true eq_false <;> simp only [a, b, c, j, all, if_true, if_false] <;>
      simp [g, near, show Words.near {} 0 from rfl, Blend.program, Floats.shape, Floats.block, Blend.takes, Blend.mixes, Blend.picked, Blend.scan, Hybrid.squared, Hybrid.routed, Floats.takes, Floats.heads, Floats.routed, Floats.gated, Grouping.group, Words.of]
  replace hi : i < X.Z.layers := by simpa [Blend.program, Floats.shape] using hi
  rw [show (Blend.program X K w).layers.getD i [] = _ from layer_at hi]; unfold Blend.parts Strict.parts Strict.halves Floats.halves
  refine List.forall_mem_cons.2 ⟨?_, by split_ifs <;> simp_all [Floats.block]⟩
  split <;> refine List.forall_mem_singleton.2 ?_ <;> rintro _ ⟨⟩ _ - free
  obtain ⟨a, -⟩ | ⟨-, ⟨-, e⟩ | k⟩ := Words.at_cases F hi formed 1; · simp [near] at a
  · exact absurd ((congrArg Words.free e).trans (Words.loose_free _)) free
  have := Words.fewer k.2.2.2 le; unfold Fix.Turns at *; rw [Blend.own i (key := "turn_k") (by decide), Blend.own i (key := "turn_q") (by decide)]; exact this
theorem blending {X : Bf16.Whole} {K : Bf16.Mix.Sizes} (m : X.manner = Z.toManner) (e : rule X.ends.toTerms (min X.ends.rows (32 * X.B.longest)) = rule Z R) (first : X.ends.ranked) (kind : S.format.kind = .bfloat16Exact)
    (h : blends S X K) (long : 1024 ≤ Q → 32 ≤ X.B.longest) (short : room X.ends = Q) :
    Reads S (Bf16.Mix.Whole.player ⟨X, K.laid X.Z⟩) fun w => (Blend.program X K (K.filled X.Z w), .mixed (Blend.numbers X (K.filled X.Z w))) := by
  intro w₀ F
  have ⟨⟨z, strict, near⟩, few, deep, frame, ⟨shape, formed⟩, guard, fine⟩ := h
  have H i := Blend.housed_laid (i := i) F z near.2.2 (congrArg (·.2.2) strict) fun _ => by simp [Bf16.Frame.hidden, near.2]
  have ends {key} (m : key ∈ Bf16.Mix.lastingKeys) : Bf16.numbers w₀ 0 key = Bf16.numbers (K.filled X.Z w₀) 0 key := funext fun l => by rw [Bf16.numbers_eq, Bf16.numbers_eq, Bf16.Mix.Sizes.filled_ends m]
  have seen (l i) : Bf16.Mix.Whole.seen ⟨X, K.laid X.Z⟩ w₀ l i = Blend.seen X K (K.filled X.Z w₀) l i := by
    have : X.looked w₀ = X.looked (K.filled X.Z w₀) := funext₂ fun _ _ => by rw [Bf16.Whole.looked, ends (by decide)]; rfl
    simp only [Bf16.Mix.Whole.seen, Bf16.Mix.Sizes.laid_probed, this]; rfl
  have same : Bf16.Mix.Whole.logits ⟨X, K.laid X.Z⟩ w₀ = Bf16.Mix.Whole.logits ⟨X, K.core X.Z⟩ (K.filled X.Z w₀) := funext₂ fun l v => by
    simp only [Bf16.Mix.Whole.logits, seen, ends (key := "head/lines") (by decide), ends (key := "head/unused") (by decide)]; rfl
  replace F : X.Format (K.filled X.Z w₀) := (Bf16.Mix.Sizes.whole near.2.2 F).frame
  beta_reduce; generalize K.filled X.Z w₀ = w at *
  have A := Blend.means F ⟨z.1, few⟩ strict deep H; have bars := Blend.barred F ⟨z.1, few⟩ strict deep H
  obtain ⟨admits, rules, takes, turns⟩ := blend_facts F h H
  have q : X.ends.question = Z.question := congrArg (·.question) m
  have rows : (rule Z R).maximumLength + X.ends.added = Q := by rw [show X.ends.added = Z.added from congrArg (·.added) m]; exact hq.2.2.2.1
  have room := rows.trans_le (show Q ≤ X.Z.turns by have := z.1.2.2.2.2.2.2.2.2.2; have k : X.ends.toTerms.upTo (max 1024 (32 * X.B.longest)) = Q := short; simp [Terms.upTo, Bf16.Whole.ends, near] at k; omega)
  have len : (Blend.program X K w).layers.length = X.Z.layers := by simp [Blend.program, Floats.shape]
  refine ⟨_, dec.1, ⟨kind, fun l v => (A.logit l v).trans (congrArg _ (congrFun₂ same l v).symm)⟩, ⟨⟨((ownSizes X w).lookup · |>.getD 0), (member_facts false F ⟨z.1, few⟩ formed deep frame).1, shape ▸ admits, (admits_free _ guard.1 _).trans guard.2⟩, ?_, by simp [Policy.rules, dec.2], takes⟩,
    ⟨⟨fun v hv => Blend.own 0 (key := "head/unused") (by decide) ▸ (F.unused.2 v hv).imp_right And.left, turns _ (max_le room (Nat.sub_le ..))⟩, bars _⟩,
    room, fun p r => (show Bf16.Mix.Whole.claim _ w₀ p r ↔ Bf16.Mix.Whole.claim ⟨X, K.core X.Z⟩ w p r by rw [Bf16.Mix.Whole.claim, same]; rfl).trans (e ▸ scored A (q ▸ hq.2.2.1)), fun g p r v k y => ?_⟩
  · refine (Rule.allHold_append ..).2 ⟨(Rule.allHold_append ..).2 ⟨rules, ?_⟩, by simp [Policy.rules]⟩
    have taps (t : StatementLanguage.Tap) : t.fits (Blend.program X K w) = t.fits (Floats.program X 0) := by cases t <;> simp [StatementLanguage.Tap.fits, len, Floats.program, Floats.shape]
    simp only [Safeguards.rules, Detector.rules, taps] at fine ⊢; exact fine
  · rw [show (Bf16.Mix.Whole.player ⟨X, _⟩).ends.hearing _ = X.ends from Model.hearing_plain rfl]; intro E _
    refine told (S := X.ends) A (congrArg (· + 1) len.symm) rfl (k (q ▸ hq.2.2.1 :)) ⟨y.1, (y.2.trans_eq short).trans (rows.symm.trans_le room)⟩ first (bars _) (fun b => ?_) ((congrArg (·.marked) m).trans hq.2.1)
    rw [flag_one ⟨rfl, rfl⟩, X.ends.flagOf_one ⟨rfl, rfl⟩]; by_cases z : b = 0; swap; · simp only [Bf16.Mix.Whole.Flag, z, if_false, and_false, exists_false, same]; rfl
    subst z; simp only [if_true, mul_zero, zero_add]
    simp only [Bf16.Mix.Whole.Flag, if_true, Bf16.Mix.Whole.level, Finset.mul_sum, mul_assoc, seen]; rfl
omit dec hq in
theorem fires_far {X : Far.Whole} {g} {level : List ℕ → ℚ} {all n} (k : all ≠ []) : X.ends.number g 1 ≤ Model.pooled X.ends.pool (fun l => X.Passes g (level l)) all n ↔ X.ends.Fires g 0 (2 ^ 32 * level ·) all n := by
  have p : (X.ends.probeAt 0).pool ≠ 3 := ((min_le_right ..).trans_lt (by omega)).ne
  have one (l) (h : l ≠ []) : X.Passes g (level l) ↔ X.ends.Passes g 0 X.S.test.compared 1 (2 ^ 32 * level ·) l := by
    rw [Far.Whole.Passes, Far.Whole.bar, Model.Passes, min_eq_left (List.length_pos_iff.2 h), Model.led, Model.number, Model.shelf_zero, show X.ends.bias = X.S.bias from rfl, show X.ends.figure = X.S.figure from rfl]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, List.take_length]; push_cast; split_ifs <;> first | omega | (constructor <;> intro <;> linarith)
  rw [Model.Fires, if_neg p]; refine iff_of_eq (congrArg₂ _ rfl ?_); unfold Model.pooled
  exact if_congr .rfl (if_congr (one _ k) rfl rfl) (Finset.sum_congr rfl fun t _ => if_congr (and_congr_right' (one _ (by simpa using k))) rfl rfl)
theorem remote {X : Far.Whole} (m : X.manner = Z.toManner) (e : rule X.ends.toTerms (min X.ends.rows (32 * X.ends.toBatch.longest)) = rule Z R ∧ room X.ends = Q) (first : X.ends.ranked) (kind : S.format.kind = .bfloat16Far)
    (h : X.ok ∧ room X.ends ≤ 16 * X.Z.turns ∧ 0 < X.Z.layers ∧ S.frame = (sizes X.Z).map (fun x => ⟨x.1, 1, x.2⟩) ∧ (S.architecture = framed X.near true ∧ X.Z.factors = [none] ∧ Words.formed X.Z) ∧
      (S.safeguards.variables = [] ∧ S.safeguards.admits 0 (guards X.ends).toTerm) ∧ Rule.AllHold ((guards X.ends).rules (Remote.program X 0))) : Reads S X.player fun w => (Strict.program X.near w true, .remote (Strict.numbers X.near w)) := by
  intro w F
  obtain ⟨ok, wide, deep, frame, ⟨shape, plain, formed⟩, guard, fine⟩ := h
  have z := ok.2.1.1; have few : X.near.Z.ok X.near.B ∧ X.near.Z.sources < 2 ^ 100 := ⟨z, ok.2.1.2.2.2.1.trans_lt (by norm_num)⟩
  have same := Strict.same (X := X.near) F few deep true (fun _ => ok.bound) (s := Remote.supports) Remote.rules.part (fun _ _ _ _ _ _ => rfl) fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have A := same.2 (Remote.means (X := X) F ok plain); have bars rows := (Remote.barred F ok plain rows).moved (Remote.means F ok plain) A rfl same.1
  obtain ⟨within, rules, bare, taps, turns⟩ := member_facts (X := X.near) true F few formed deep frame
  have q : X.ends.question = Z.question := congrArg (·.question) m
  have rows : (rule Z R).maximumLength + X.ends.question ≤ Q := by have := hq.2.2.2.1; unfold Manner.added at this; omega
  have len : (Strict.program X.near w true).layers.length = X.Z.layers := by simp [Strict.program, Floats.twoBlocks, Floats.shape]; rfl
  have some : 0 < X.Z.turns := by omega
  have chunk : (Strict.program X.near w true).context / 16 = X.Z.turns := Nat.mul_div_cancel_left _ (by omega)
  refine ⟨_, dec.1, ⟨kind, A.logit⟩, ⟨⟨((ownSizes X.near w).lookup · |>.getD 0), within, ?_, (admits_free _ guard.1 _).trans guard.2⟩, ?_, by simp [Policy.rules, dec.2], ?_⟩, ⟨⟨fun v hv => Strict.kept 0 (key := "head/unused") (by decide) ▸ ((Far.Whole.Format.unused F).2 v hv).imp_right And.left, chunk ▸ turns fun i hi span free => ?_⟩, bars _⟩,
    rows.trans (e.2 ▸ wide), fun p r => e.1 ▸ scored A (q ▸ hq.2.2.1), fun g p r v k y => ?_⟩
  · rw [shape]; exact framed_fits F formed deep (by simp [ownSizes, List.lookup]) (by simp) z.2.2.2.2.2.1
  · refine (Rule.allHold_append ..).2 ⟨(Rule.allHold_append ..).2 ⟨rules, ?_⟩, by simp [Policy.rules]⟩
    simp only [Safeguards.rules, Detector.rules, taps] at fine ⊢; exact fine
  · refine decide_eq_true ⟨bare, ?_⟩
    rw [chunk]; simp [Strict.program, Floats.twoBlocks, Floats.shape, Floats.block, Function.comp_def]
    intro i hi; unfold Strict.parts Strict.halves Floats.halves
    have := (Words.at_far (Bf16.numbers w i) ok.bound plain i).imp (fun k => show let x := Words.at X.Z (Bf16.numbers w i) i 1; x = .far x.factor ∧ Bf16.heated x.factor ∧ Fix.plainWords .none x.factor ∧ x.factor.all (fun f => f.step = X.Z.turns && f.offset = 1) by
      rw [k.2]; refine ⟨rfl, (of_decide_eq_true formed).1.1.2, ?_⟩; unfold Words.far Bf16.Frame.late; split <;> simp [Fix.plainWords]) fun k => And.intro k.2.1 (And.intro k.2.2 (Words.at_near (X := X.near) (offset := 1) F hi formed))
    obtain j | j := (em (Strict.joined X.near w i)).imp eq_true eq_false <;> simp only [j, if_true, if_false] <;> cases X.near.Z.hidden i <;> simp [Remote.takes, Floats.takes, Floats.heads, Floats.routed, Floats.gated, Words.of, show Words.near {} 0 from rfl] <;> exact this
  · obtain ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | k⟩ := Words.at_cases (X := X.near) F hi formed 1
    exacts [absurd (congrArg (·.span) e) span, absurd (e ▸ Words.loose_free _) free, k.2.2.2]
  · rw [show X.player.ends.hearing _ = X.ends from Model.hearing_plain rfl]; intro E _
    refine told (S := X.ends) A (congrArg (· + 1) len.symm) rfl (k (q ▸ hq.2.2.1 :)) ⟨y.1, y.2.trans wide⟩ first (bars _) (fun b => ?_) ((congrArg (·.marked) m).trans hq.2.1)
    rw [flag_one ⟨rfl, rfl⟩, X.ends.flagOf_one ⟨rfl, rfl⟩]; by_cases z : b = 0; swap; · simp only [Far.Whole.Flag, z, if_false, and_false, exists_false]
    subst z; simp only [if_true, mul_zero, zero_add]
    rw [Far.Whole.Flag, if_pos rfl, fires_far (all := X.ends.withQuestion g _) (List.append_ne_nil_of_left_ne_nil (List.length_pos_iff.1 y.1) _)]; simp only [Far.Whole.level, Far.Whole.levelOf, Finset.mul_sum, mul_assoc]; rfl
end
theorem follows {M : Model} {f : ℕ → List StatementLanguage.Block} {c n b N rows} (h : ∀ i < M.body.probes - 1, ∀ x ∈ f i, ∀ q ∈ x.parts, Ints.Turns N rows q.operation) (k : N.Lawful (shape M c f n b)) : (Numbers.ints N).Lawful (shape M c f n b) rows :=
  ⟨k, fun i hi => by replace hi : i < M.body.probes - 1 := (by simpa [shape] using hi); rw [show (shape M c f n b).layers.getD i [] = f i from layer_at hi]; exact h i hi⟩
theorem ten_turns {Z : KL.Ten.Settings} {base w M R L} (b : base ≠ 0) (c : 64 * R ≤ Z.cos.size) (r : rotaryOk base Z.cos Z.sin) : ∀ x ∈ [Ints.block [.attention (Ten.mixer base L)], Ten.second L], ∀ q ∈ x.parts, Ints.Turns (Ten.numbers Z w M) R q.operation := by
  refine List.forall_mem_cons.2 ⟨List.forall_mem_singleton.2 fun d s t p x y k => ?_, List.forall_mem_singleton.2 ?_⟩
  · simp only [Ten.mixer, Ints.forties] at k; split_ifs at k; obtain ⟨rfl, -, -, rfl, -⟩ := Position.rotary.inj k
    obtain ⟨x, y, z⟩ := Decimal.of_whole false base b
    have : IsRotary base R 64 _ _ := (rotary_of r).imp fun _ h => ⟨h.1, fun t m => h.2 t (by omega)⟩
    generalize Decimal.of false base = d at *; subst z
    rw [← Int.toNat_of_nonneg y, zpow_natCast]; push_cast at this; exact ⟨by simp [x], this⟩
  cases k : L.router <;> simp [Ints.block, Ten.second, k, Ints.Turns]
theorem joined {S : Statement} {Y : Terms} {R Q} {Z : KL.Ten.Settings} (dec : S.decoding = .scored (rule Y R) ∧ S.policy = none) {y : Prop} (hq : Y.heats + Y.members = 0 ∧ Y.marked ∧ Y.question ≠ 0 ∧ (rule Y R).maximumLength + Y.added = Q ∧ y)
    {base} {M : Model} (kind : S.format.kind = .integers) (m : M.toManner = Y.toManner ∧ M.bent = false ∧ (∀ w u t, M.limits.Acts w u t ↔ (tenLimits Z).Acts w u t) ∧ Closes Z M) (marks : (Z.marking ∧ (tenLimits Z).ticks ≠ 0) ∧ Z.bars) {short} :
    let read := chunked base Z M short; let x := ⟨(read 0).1, guards M, none⟩
    rule M.toTerms (min M.rows (32 * M.toBatch.longest)) = rule Y R ∧ M.vocabulary ≤ M.lines ∧ M.used ≤ M.vocabulary ∧ M.ranked ∧ room M = Q → S.frame = [] → S.Matches 0 x ∧ x.WellFormed ∧ (read 0).2.supports x.1 →
    everyOk base Z M → Lineup.meant M.body = Lineup.meant (Every.flat Z) → Reads S M.player read := by
  intro read x e open' k h same
  obtain ⟨G, g, h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨⟨o, b, ⟨some, c⟩, room, few⟩, ⟨r, warm⟩, h⟩ := of_decide_eq_true h
  simp only [x, read, chunked, g, Option.elim] at k ⊢; rw [e.2.2.2.2] at room
  have form {w} (F : M.body.Format w) : (KL.Ten.body Z).Format w := (congrArg (·.2.2.2.2.1 w) same).mp F
  have deep : M.body.probes = Z.layers.size + 1 := (congrArg (·.2.2.1) same).trans rfl
  have l w (F : M.body.Format w) low := Joined.marks (M := { M with low }) (base := base) g o (fun i m => (h i m).1) (form F) same m.2.1 (m.2.2.1 w) (rows := Q) fun _ => marks.1
  refine integerTo dec hq ⟨m.1, rfl, deep ▸ Nat.succ_pos _, room⟩ e open' k (fun w F => by exact ⟨kind, rfl, l w F _, ⟨rfl, answers rfl rfl fun _ => decide_eq_true_iff⟩, l w F 0⟩)
    (fun w F => (l w F.1 M.low).elim fun _ A => barred_ten A.1 F e.2.1 m.2.2.2 o (Z.passes_of (Bool.and_eq_true_iff.1 marks.1.1).1) marks.2 same Q) fun w F j => ⟨j, fun i hi => ?_⟩
  replace hi : i < M.body.probes - 1 := by simpa [shape] using hi
  rw [show (shape ..).layers.getD i [] = _ from layer_at hi]; replace hi : i < Z.layers.size := hi.trans_eq (congrArg (· - 1) deep)
  have mx : Joined.chunk (Joined.mixer G base (Z.block (i + 1))) = G.chunk := by unfold Joined.mixer; split <;> simp [Joined.heads, Joined.chunk, *]
  refine List.forall_mem_cons.2 ⟨List.forall_mem_singleton.2 ⟨⟨mx ▸ some, fun v _ _ _ _ _ u => ?_⟩, fun u => mx ▸ (h i hi).2 (of_decide_eq_true u), fun f u => ?_⟩, List.forall_mem_singleton.2 ?_⟩
  iterate 2 revert u; unfold Joined.mixer; by_cases z : (Z.block (i + 1)).rotary <;> simp only [z, Bool.false_eq_true, if_true, if_false] <;> rintro ⟨⟩; rotate_left
  · cases k : (Z.block (i + 1)).router <;> simp [Ints.block, Ten.second, k, Joined.Turns]
  · obtain ⟨x, y, z⟩ := Decimal.of_whole false base b
    have := rotary_of r; rw [c, Nat.mul_div_cancel_left _ (by omega), ← z] at this
    rw [← Int.toNat_of_nonneg y, zpow_natCast]; push_cast at this; exact ⟨by simp [x], this⟩
  · rintro _ ⟨⟩; have := warm_of warm
    refine ⟨nofun, this.1, fun k m => ?_⟩; convert this.2 k (lt_of_le_of_lt (Nat.le_of_lt_succ m) few) <;> first | rfl | norm_num
variable {T L} {whole : String}
theorem reads (h : suits T L whole) : List.Forall₂ (Reads (stated T L whole)) (pair T L) (programs T L whole) := by
  obtain ⟨hq, e, h⟩ := of_decide_eq_true h
  have dec : (stated T L whole).decoding = .scored (rule T.terms (rows T L)) ∧ (stated T L whole).policy = none := ⟨rfl, rfl⟩
  have kind : (stated T L whole).format.kind = if L.lineup matches .far .. then .bfloat16Far else (L.lineup.late (unshared T L) T.terms.toManner).elim .integers (fun _ => .bfloat16Exact) := by unfold stated; cases L.lineup <;> rfl
  have long : 1024 ≤ rows T L → 32 ≤ (unshared T L).longest := fun k => by
    have : 32 ≤ Bridge.reach T L := by
      unfold Bridge.reach; split_ifs with a b; exacts [by rw [rows, if_pos (a.elim Lineup.spread_long And.left)] at k; omega, by omega, le_rfl]
    have := (unshared T L).longest_is; dsimp only at this ⊢; omega
  generalize stated T L _ = S at *
  unfold programs pair pairAt Setup.members rows at *
  generalize unshared T L = B, (L.laid.length == 3) = three, baseOf _ = base, L.lineup = U at *
  cases U
  case exact => exact .cons (floating dec hq rfl (e _ (.head _)).1 (e _ (.head _)).2.2.2.1 kind (of_decide_eq_true h) (fun k => long (k.trans (upTo_le ..))) (e _ (.head _)).2.2.2.2) .nil
  case hybrid => exact .cons (blending dec hq rfl (e _ (.head _)).1 (e _ (.head _)).2.2.2.1 kind (of_decide_eq_true h) (fun k => long (k.trans (upTo_le ..))) (e _ (.head _)).2.2.2.2) .nil
  case far =>
    have e := e _ (.head _)
    exact .cons (remote dec hq rfl ⟨e.1, e.2.2.2.2⟩ e.2.2.2.1 kind (of_decide_eq_true h)) .nil
  case every Z P n => obtain ⟨k, y, h⟩ := of_decide_eq_true h; replace k := of_decide_eq_true k; exact .cons (joined dec hq kind ⟨rfl, rfl, spread_marks, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ (of_decide_eq_true (hq.2.2.2.2 y)) (e _ (.head _)) k.1 (k.2 _ (.head _)) h rfl) .nil
  case ten Z =>
    by_cases z : Z.longer.isSome
    · obtain ⟨k, y, h⟩ := of_decide_eq_true ((if_pos z).symm.trans h); replace k := of_decide_eq_true k
      exact .cons (joined dec hq kind ⟨rfl, rfl, fun _ _ _ => .rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ (of_decide_eq_true (hq.2.2.2.2 y)) (e _ (.head _)) k.1 (k.2 _ (.head _)) h rfl) .nil
    replace h := (if_neg z).symm.trans h; replace z := Option.not_isSome_iff_eq_none.1 z
    simp only [Lineup.members, Lineup.models, Lineup.pick, readers, chunked, z, Option.elim, Every.flat_none z] at h e ⊢
    obtain ⟨k, ok, ⟨b, y⟩, c, r⟩ := of_decide_eq_true h; replace k := of_decide_eq_true k; replace y := of_decide_eq_true (hq.2.2.2.2 y)
    have l w low F := Ten.means (w := w) (base := base) z ok B T.terms.toManner (context Z) low F fun _ => y.1
    replace c := (Nat.mul_le_mul_left 64 ((e _ (.head _)).2.2.2.2.ge.trans (upTo_le _ (max 1024 (32 * B.longest))))).trans c
    exact .cons (integer dec hq ⟨rfl, rfl, Nat.succ_pos _, (show ∀ R, 64 * R ≤ Z.cos.size → R ≤ context Z by intro R c; unfold context KL.Ten.Settings.rows; split <;> omega) _ c⟩ (e _ (.head _)) k.1 (k.2 _ (.head _)) (fun w F => by exact ⟨kind, rfl, l w _ F, ⟨rfl, answers rfl rfl fun _ => decide_eq_true_iff⟩, l w 0 F⟩)
      (fun w F => by exact barred_ten (l w _ F.1) F (e _ (.head _)).2.1 ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ ok (Z.passes_of (Bool.and_eq_true_iff.1 y.1.1).1) y.2 (by rw [Every.flat_none z]; rfl) _)
      fun w F k => follows (fun i m => by exact ten_turns b c r) (by exact k)) .nil
  all_goals cases h
variable (T L whole) in
/-- **The weights hold a program that the statement admits**, with lawful numbers, tokens barred that can't be answered and room for all requests, and this is true of its scores under the statement's rule and of its meaning. -/
def Holds (w : List ℕ → ZMod HashCore.F128.p128) (Q : (Request → Prop) → Meant → Model → Prop) : Prop := let S := stated T L whole
  ∃ P ∈ (pair T L)[L.branch w]?, ∃ read ∈ (programs T L whole)[L.branch w]?, let (a, N) := read (L.at .weight w w); ∃ d, S.decoding = .scored d ∧ S.format.kind = N.kind ∧
    S.Admits N.supports ⟨a, guards P.ends, none⟩ ∧ (N.Lawful a (d.maximumLength + P.ends.added) ∧ Barred (N.meaning a) (d.maximumLength + P.ends.added)) ∧ d.maximumLength + P.ends.added ≤ a.context ∧ Q (N.Scores a d) (N.meaning a) P.ends
/-- **13.** If the check passes, the text is the line-up's statement; the batch's program names it, the weights' frame its part on the model, the safeguard's frame its part on the safeguard. The claim of all cards is the program's score under the statement's rule, and a right verdict on a request that fits the rows has its detectors' bits. -/
theorem card (h : states T L whole) : let S := stated T L whole; (whole = printed S ∧ Keyed T S ∧ Names (modelFrame T L) (modelPart S) ∧ tied T L) ∧
    ∀ w, (pairMeaning T L).Format w → Holds T L whole w fun Scores m E => (∀ prompt reply, (pairMeaning T L).claim w prompt reply ↔ Scores (request prompt reply)) ∧
      ∀ s prompt reply verdict, (pairMeaning T L).IsRight w s prompt reply verdict → Short E (request prompt reply) → Told (guards E) m (guardNumbers E (L.at .guard w s)) (request prompt reply) verdict := by
  refine ⟨(of_decide_eq_true h).1, fun w ⟨⟨⟨_, m, F⟩, _⟩, _⟩ => ?_⟩
  obtain ⟨-, h, plain⟩ := of_decide_eq_true h
  obtain ⟨P, e, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  obtain ⟨i, rfl⟩ := List.getElem?_eq_some_iff.1 e; have j := (reads h).length_eq ▸ i
  obtain ⟨d, a, ⟨c, -⟩, x, y, z, u, v⟩ := (reads h).get i j _ F
  exact ⟨_, e, _, List.getElem?_eq_getElem j, d, a, c, x, y, z, fun p r => .trans ⟨fun ⟨_, n, k⟩ => Option.mem_unique n m ▸ k, fun k => ⟨_, m, k⟩⟩ (u p r), fun s p r t ⟨_, n, k⟩ y => by
    have := v _ p r t (Option.mem_unique n m ▸ k) y; erw [Model.hearing_plain (plain _ (List.getElem_mem i))] at this; exact this ((of_decide_eq_true h).2.1 _ (List.getElem_mem i)).2.2.2.1⟩
theorem Holds.imp {w Q Q'} (h : Holds T L whole w Q) (k : ∀ d m E, Q d m E → Q' d m E) : Holds T L whole w Q' := let ⟨_, a, _, b, _, c, e, f, g, i, j⟩ := h; ⟨_, a, _, b, _, c, e, f, g, i, k _ _ _ j⟩
/-- **13a.** A frame names one text, short of a collision. -/
theorem one_text {frame S S'} (x : Names frame S) (y : Names frame S') : digest (printed S).toUTF8.toList = digest (printed S').toUTF8.toList := x.2.digest y.2
/-- One text says one thing. -/
theorem Legible.one {S S'} (x : Legible S) (y : Legible S') (e : printed S = printed S') : aside S = aside S' := by
  unfold Legible at x y; rw [← e, x] at y; exact Option.some.inj y
theorem Legible.guards {S S'} (x : Legible (guardPart S)) (y : Legible (guardPart S')) (e : printed (guardPart S) = printed (guardPart S')) : guardPart S = guardPart S' := x.one y e
theorem length_hexDigest (u) : (hexDigest u).length = 64 := by
  have : (Quick.Run.L (Hash.blake false u.toByteArray)).length = 32 := by rw [Hash.blake_eq, FlashProve.Compiler.evaluate_hash]; exact HashCore.Dig.length_bytes _
  simp only [hexDigest, Bridge.hex, List.length_flatMap, List.length_cons, List.length_nil, List.map_const', List.sum_replicate, this]; rfl
theorem same_rule {S S' : Statement} {whole} (x : whole = printed S ∧ Legible S) (y : whole = printed S' ∧ Legible S') : S.decoding.toTerm = S'.decoding.toTerm :=
  congrArg (·.decoding.toTerm) (x.2.one y.2 (x.1.symm.trans y.1))
end KL.Says
