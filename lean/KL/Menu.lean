-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Menu.lean: one function for all models of a class: what its families share, give and owe (functions/menu). -/
import KL.SpecPass
import KL.IntsRules
namespace KL.Menu
open Finset Spec Nemotron
open Ints (three)

/-! ## Names. Layer 0 is the start and has the model's words; i + 1 is the planner's layer i. -/
/-- A frame for the members of a class: layers, its families, picks, grain, tokens in 4,096s, the longest request, the kinds laid and the limits of its budgets. -/
structure Host where
  (layers : ℕ) (ints super wide : Bool) (picks grain blocks context : ℕ) (kinds : List ℕ := []) (budgets : List (List ℕ))
def Host.numbers (z : Host) : List (List ℕ) := [z.layers, z.ints.toNat, z.super.toNat, z.wide.toNat, z.picks, z.grain, z.blocks, z.context] :: z.kinds :: z.budgets
theorem Host.numbers_inj {a b : Host} (h : a.numbers = b.numbers) : a = b := by
  have i : Function.Injective Bool.toNat := by decide
  cases a; cases b; simpa [numbers, i.eq_iff, and_assoc] using h
/-- A frame with the lines that narrow it, for requests of up to 8,192 rows or of several chunks (far). The first two serve as defaults in proofs, and no key has them. -/
inductive Grade | plain | plus | made (host : Host) (lines : String) | far (host : Host) (lines : String)
class Depth where
  grade : Grade
def Depth.plus [d : Depth] : Bool := match d.grade with | .plus => true | _ => false
def Depth.broad [d : Depth] : Bool := match d.grade with | .made z _ => z.wide | _ => false
def Depth.ints [d : Depth] : Bool := match d.grade with | .made z _ | .far z _ => z.ints | _ => true
def Depth.super [d : Depth] : Bool := match d.grade with | .made z _ | .far z _ => z.super | _ => true
def Depth.aim [Depth] : ℕ := 0
def Depth.atOnce [d : Depth] : ℕ := match d.grade with | .made z _ => min (1024 / z.blocks) 64 | .plus => 8 | _ => 16
def Depth.blocks [d : Depth] : ℕ := match d.grade with | .made z _ | .far z _ => min (z.blocks - 1) 63 + 1 | _ => 64
def tokens [Depth] : ℕ := 8 * Depth.blocks * 16 * 32
def Depth.context [d : Depth] : ℕ := match d.grade with | .made z _ | .far z _ => z.context | _ => 1024
/-- By layer, the bits of the kinds that are laid (KL/MenuCut). Empty if all are. -/
def Depth.kinds [d : Depth] : List ℕ := match d.grade with | .made z _ | .far z _ => z.kinds | _ => []
def Depth.budgets [d : Depth] : List (List ℕ) := match d.grade with | .made z _ | .far z _ => z.budgets | _ => []
theorem tokens_le [d : Depth] : 0 < tokens ∧ tokens ≤ 2 ^ 18 := by unfold tokens Depth.blocks; split <;> omega
def Depth.parted [d : Depth] : Bool := match d.grade with | .made .. | .far .. => true | _ => false
def Depth.far [d : Depth] : Bool := match d.grade with | .far .. => true | _ => false
/-- The lines that narrow the frame (KL/Narrow), with ~ for a space and ; between them. -/
def Depth.lines [d : Depth] : String := match d.grade with | .made _ s | .far _ s => s | _ => ""
/-- On lists, which Lean's kernel can run. -/
def cutAt (marks : List Char) (s : String) : List String := (s.toList.splitOnP (· ∈ marks)).map .ofList
def numberIn (s : String) : Option ℕ := let l := s.toList; if l ≠ [] ∧ l.all Char.isDigit then some (Nat.ofDigitChars 10 l 0) else none
/-- Empty if the lines only bound sizes from above, in two layers or more, and all kinds are laid. Then the least shapes with matrices of zeros must be members; else a key brings a sample. -/
def Depth.spec [d : Depth] : String := match d.grade with
  | .made z s | .far z s => if (2 ≤ z.layers ∧ z.kinds = []) ∧ (cutAt [';'] s).all fun x => x = "" ∨ x.startsWith "most~" ∨ x.startsWith "off~" ∧ (cutAt ['~'] x).getLast?.any fun y => '@' ∈ y.toList ∧ '!' ∉ y.toList then "" else s ++ ";" | _ => ""
def Depth.word (d : Depth) : String := match d.grade with
  | .plain => "" | .plus => "plus"
  | .made z s | .far z s => let all (l : List ℕ) := " ".intercalate (l.map toString); (if d.far then "far " else "made ") ++ all (z.numbers.headD []) ++ (if z.kinds = [] then "" else " kinds " ++ all (z.kinds.length :: z.kinds)) ++
    (if z.budgets = [] then "" else " budgets " ++ all (z.budgets.length :: z.budgets.flatMap fun l => l.length :: l)) ++ if s = "" then "" else " lines " ++ s
@[reducible] def Depth.reach [d : Depth] : Reach := ⟨match d.grade with | .made z _ => 1024 < z.context | .far .. => true | _ => false⟩
/-- The least window: 1,024 in each frame (made or far), where tables of positions are held to their families (KL/MenuTurns); 0 in the two defaults. -/
def Depth.least [d : Depth] : ℕ := match d.grade with | .made .. | .far .. => 1024 | _ => 0
def Depth.fixed [Depth] : Bool := Depth.least ≠ 0
/-- The most picks among latent experts with the room for them, and the grain of their neurons. -/
def Depth.picks [d : Depth] : ℕ × ℕ := match d.grade with | .made { picks := p, .. } _ | .far { picks := p, .. } _ => (min (p - 1) 23 + 1, min (p - 1) 23 + 1) | _ => (22, 32)
def Depth.grain [d : Depth] : ℕ := match d.grade with | .made { grain := g, .. } _ | .far { grain := g, .. } _ => 128 * (g / 128) | _ => 384
theorem Depth.few [d : Depth] : picks.1 ≤ 24 ∧ 128 ∣ grain := by unfold picks grain; split <;> simp
theorem Depth.picks_pos [d : Depth] : 1 ≤ picks.2 := by unfold picks; split <;> simp
def layers [d : Depth] : ℕ := match d.grade with | .plus => 64 | .made z _ | .far z _ => min (z.layers - 1) 63 + 1 | _ => 48
theorem layers_le [Depth] : 0 < layers ∧ layers ≤ 64 := by unfold layers; split <;> omega
def capped [Depth] (w : Tensors) : ℤ := if Depth.plus then w 0 "model/capped" [0] else 0
def numbers [Depth] : List (String × ℕ) := ("wide", 8) :: ("half_root", 7) :: ("turn", 14) :: ("head_cap", 44) :: ("gain", 7) :: if Depth.plus then [("capped", 1)] else []
@[simps] def channel : Var := ⟨8191, 6⟩
@[simps] def byte : Var := ⟨2, 28⟩
@[simps] def inputs : Var := ⟨3 * 8192 - 1, 32⟩
def most : ℕ := 2 ^ 22 + 128 * 257
/-- A single word; a switch has the key mask/family/kind. -/
def word (i : ℕ) (key : String) : Ex := .leaf ⟨.weight, i, key⟩ [.num 0]
/-- The planner's mask has an entry for each grain. Under its key with a star it has one for each entry of the axis. -/
structure Mask where
  (layer : ℕ) (key : String) (axis : Var) (grain : ℕ)
deriving DecidableEq
def Mask.name (m : Mask) : Nm := ⟨.weight, m.layer, m.key ++ "*"⟩
def Mask.on (m : Mask) : Ex := .leaf m.name [.on [m.axis]]
def Mask.live (m : Mask) (w : Tensors) : ℕ := #{j ∈ range (m.axis.top + 1) | w m.layer m.name.key [j] = 1}
def Mask.Runs (m : Mask) (w : Tensors) : Prop := m.grain ∣ m.live w ∧ ∀ j ≤ m.axis.top, w m.layer m.name.key [j] = if j < m.live w then 1 else 0
def wide : Mask := ⟨0, "mask/d0", channel, 512⟩
def bytes : Mask := ⟨0, "mask/head_byte", byte, 1⟩
abbrev width := wide.live
def alive (w : Tensors) (code : ℕ → ℤ) (c : ℕ) : ℤ := if c < width w then code c else 0
variable (B : Batch) (i : ℕ)
def stream : Cell := ⟨⟨.cell, i, "stream"⟩, tok B [channel]⟩
def x : Ex := .leaf ⟨.cell, i, "stream/x"⟩ (tok B [channel])
def features : Ex := .leaf ⟨.cell, i, "stream/features"⟩ (tok B [three, channel])
/-- A constant, and the factors of the code's bits. -/
abbrev Form := ℤ × List ℤ
def Form.on (f : Form) (t : Cell) : Ex := .num f.1 + t.form 0 f.2
def Form.of (f : Form) (code : ℤ) : ℤ := f.1 + weigh (bit code) 0 f.2

/-- Scores lie in the folded triangle. -/
@[reducible] def fold : Fold := ⟨true, B.spans / 2⟩
/-- The slots of a class. A request may fill its slot. -/
def seats [Reach] : Prop := B.spans = 32 ∨ Reach.long ∧ (B.spans = 128 ∨ B.spans = 256)
instance [Reach] : Decidable (seats B) := by unfold seats; infer_instance
section
attribute [local instance] Depth.reach
variable [Depth]
def tileData : Data := letI := fold B; Spec.tileData B
def suits : Prop := B.broad ∧ seats B
variable {B}
theorem suits.sizes (h : suits B) : 2 ∣ B.spans ∧ B.longest = B.spans ∧ B.spans ≤ Reach.spans ∧ B.spans ≤ 256 := by
  have := B.longest_is; have k := h.2; unfold seats at k; rcases Reach.is with ⟨q, p, -⟩ | ⟨q, p, -⟩ <;> simp only [p, q, Bool.false_eq_true, false_and, or_false, true_and] at k ⊢ <;> omega
theorem suits.tiled (h : suits B) : B.tiled := by
  have k := h.2; unfold seats at k; unfold Batch.tiled; have := h.sizes
  cases q : Reach.long <;> simp only [q, Bool.false_eq_true, false_and, or_false, true_and, cond_true, cond_false] at k ⊢; exacts [h.1.wide (by omega), ⟨h.1, by omega, by omega⟩]
theorem suits.admits (h : suits B) (L) : B.admits L := fun _ _ _ m k => (if_pos (m.trans_le (h.sizes.2.1 ▸ k))).trans_le (Nat.zero_le _)
theorem suits.folds (h : suits B) : @Folds _ (fold B) B := @Folds.mk _ (fold B) B fun _ => ⟨(Nat.mul_div_cancel' h.sizes.1).symm, h.sizes.2.2.1⟩
end

/-! ## Families -/
structure Family where
  name : String
  /-- A layer's kind; each kind with the parts of which it has just one; masks by layer; the masks that a live kind fills. -/
  whole : String
  parts : List (String × List String)
  masks : ℕ → List Mask
  needs : ℕ → List (String × Mask)
  /-- x, the three features, and the head's bytes. -/
  x : Form
  (features head : List Form)
  data : Batch → Data
  tabs : Batch → ℕ → List Tab
  rules : Batch → ℕ → Rules
  /-- The caps that the probe of this stream counts, and those for the next. -/
  (nowEx laterEx : Batch → ℕ → Ex)
  onceData : Data
  once : Rules
  Format : Tensors → Prop
  /-- The code by layer, row and channel. -/
  code : Tensors → (ℕ → ℕ → ℤ) → ℕ → ℕ → ℕ → ℤ
  (now later : Tensors → (ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ)
  /-- 4096 times a bound on the head's input squared, on words. -/
  squares : Ex
  (keys onceKeys : List String)
  promised : Batch → ℕ → Rules
  naming : Batch → Naming
  /-- A head input of one byte that the start's rules make, and its value at the last codes. -/
  ownHead : Option (Batch → Ex) := none
  headAt : Tensors → (ℕ → ℤ) → ℕ → ℤ := 0
  /-- A bit for each channel, in layer 0, and what the features are where it is set. -/
  fixed : Option (String × List ℤ) := none
namespace Family
variable (F : Family) (w : Tensors)
def key (kind : String) : String := "mask/" ++ F.name ++ "/" ++ kind
def switch (kind : String) : Ex := word i (F.key kind)
def on (kind : String) : ℤ := w i (F.key kind) [0]
def lead : String := if i = 0 then "family" else F.whole
/-- The head's input, and its square. -/
def input (code : ℕ → ℤ) (j c : ℕ) : ℤ := if F.ownHead.isSome then if j = 0 then F.headAt w (alive w code) c else 0 else (F.head.getD j (0, [])).of (code c)
def length (code : ℕ → ℤ) : ℤ := if F.ownHead.isSome then ∑ c ∈ range (width w), F.headAt w (alive w code) c ^ 2 else (F.head.map fun f => ∑ c ∈ range (width w), f.of (code c) ^ 2).sum
def feature (j c : ℕ) (code : ℤ) : ℤ := let f := (F.features.getD j (0, [])).of code; match F.fixed with | none => f | some q => f - w 0 q.1 [c] * f + q.2.getD j 0 * w 0 q.1 [c]
variable [Depth]
/-- What the common one-time rules show. -/
structure Tidy : Prop where
  width : wide.Runs w ∧ 0 < width w
  masks : ∀ i ≤ layers, ∀ m ∈ F.masks i, m.Runs w
  lead : ∀ i ≤ layers, F.on i w (F.lead i) = 0 ∨ F.on i w (F.lead i) = 1 ∧ F.on 0 w "family" = 1
  parts : ∀ i < layers, ∀ q ∈ F.parts, F.on (i + 1) w q.1 = (q.2.map (F.on (i + 1) w)).sum ∧ ∀ k ∈ q.2, F.on (i + 1) w k = 0 ∨ F.on (i + 1) w k = 1
  needs : ∀ i < layers, ∀ q ∈ F.needs (i + 1), F.on (i + 1) w q.1 = 1 → 0 < q.2.live w
  words : ∀ q ∈ numbers, 0 ≤ w 0 ("model/" ++ q.1) [0] ∧ w 0 ("model/" ++ q.1) [0] < 2 ^ q.2
  roots : Menu.width w ≤ w 0 "model/wide" [0] ^ 2 ∧ Menu.width w < 4 * (w 0 "model/half_root" [0] + 1) ^ 2
/-- The model is of this family and has d layers. -/
def Deep (d : ℕ) : Prop := d ≤ layers ∧ ∀ i ≤ layers, F.on i w (F.lead i) = if i ≤ d then 1 else 0
/-- Streams have bits, and x and the features are the family's forms of them. -/
def Streamed (W : World) : Prop := ∀ i ≤ layers, ∀ e, Ok e → let code := spell ((stream B i).bits W e) 0 14; let live := e channel < width W.weights
  Bits ((stream B i).bits W e) 14 ∧ (Menu.x B i).val W e = (if live then F.x.of code else 0) ∧ (Menu.features B i).val W e = if live then F.feature W.weights (e three) (e channel) code else 0
def Steady : Prop := ∀ q ∈ F.fixed, ∀ w, F.Tidy w → F.Format w → ∀ c ≤ channel.top, w 0 q.1 [c] = 0 ∨ w 0 q.1 [c] = 1
def Headed : Prop := ∀ h ∈ F.ownHead, ∀ L W e, Based (tileData B ++ F.data B ++ B.layout L) W → F.Tidy W.weights → F.Format W.weights → F.on 0 W.weights "family" = 1 → (F.rules B 0).Hold W → F.Streamed B W →
  Ok e → e channel < width W.weights → let y := F.headAt W.weights (alive W.weights fun c => spell ((stream B layers).bits W (Function.update e channel c)) 0 14) (e channel); (h B).val W e = y ∧ |y| ≤ 2 ^ 15
/-- **What a family owes for soundness.** -/
structure Forced : Prop where
  format : ∀ W, Based F.onceData W → F.Tidy W.weights → F.once.Hold W → F.Format W.weights
  one : ∀ L, ∀ i ≤ layers, ∀ t ∈ F.tabs B i, t.One (tileData B ++ F.data B ++ B.layout L) fun w => F.Tidy w ∧ F.Format w
  forces : ∀ L W (u : ℕ → ℕ → ℤ) a s n d, Has B a s n → Based (tileData B ++ F.data B ++ B.layout L) W → F.Tidy W.weights → F.Format W.weights → F.Deep W.weights d →
    (∀ i ≤ layers, (F.rules B i).Hold W) → F.Streamed B W → (∀ t < n, ∀ c ≤ channel.top, W embedded [a, s, t, c] = u t c ∧ |u t c| ≤ (most : ℤ)) →
    ∀ e, In B a s n e → let o := B.start L a s (row B e); let v r := u (o + r); let t := row B e - o; ∀ i ≤ d,
      (e channel < width W.weights → spell ((stream B i).bits W e) 0 14 = F.code W.weights v i t (e channel)) ∧
      ((F.nowEx B i).val W e = F.now W.weights v i t ∧ 0 ≤ F.now W.weights v i t ∧ F.now W.weights v i t < 64) ∧
      (F.laterEx B i).val W e = F.later W.weights v i t ∧ 0 ≤ F.later W.weights v i t ∧ F.later W.weights v i t < 64
  quiet : ∀ (W : World) e, F.Tidy W.weights → ∀ i ≤ layers, F.on i W.weights (F.lead i) = 0 → (F.nowEx B i).val W e = 0 ∧ (F.laterEx B i).val W e = 0
  head : F.Headed B := by exact fun _ h => (Option.not_mem_none _ h).elim
  steady : F.Steady := by exact fun _ h => (Option.not_mem_none _ h).elim
/-- **What a family owes for completeness.** The format speaks of the models of other families too. -/
structure Total : Prop where
  once : ∀ w, F.Tidy w → F.Format w → Fills (Keyed F.onceKeys) fun W => Based F.onceData W → W.weights = w → F.once.Hold W
  range : ∀ w u d, F.Tidy w → F.Format w → F.Deep w d → (∀ t c, |u t c| ≤ (most : ℤ)) → ∀ t < 32 * B.spans, (∀ i ≤ d, ∀ c < width w, 0 ≤ F.code w u i t c ∧ F.code w u i t c < 2 ^ 14) ∧
    (4096 * F.length w (F.code w u d t) ≤ F.squares.val (ofWeights w) (fun _ => 0) ∨ capped w = 1 ∧ w 0 "model/head_cap" [0] * F.length w (F.code w u d t) ≤ 4 ^ 36)
  head : F.Headed B := by exact fun _ h => (Option.not_mem_none _ h).elim
  steady : F.Steady := by exact fun _ h => (Option.not_mem_none _ h).elim
  small : ∀ h ∈ F.ownHead, ∀ w u d, F.Tidy w → F.Format w → F.Deep w d → (∀ t c, |u t c| ≤ (most : ℤ)) → ∀ t < 32 * B.spans, ∀ c < width w, |F.headAt w (alive w (F.code w u d t)) c| ≤ 2 ^ 15 := by exact fun _ h => (Option.not_mem_none _ h).elim
  live : ∀ L w (u : ℕ → ℕ → ℕ → ℕ → ℤ) d, F.Tidy w → F.Format w → F.Deep w d → (∀ a s t c, |u a s t c| ≤ (most : ℤ)) → Fills (Keyed F.keys) fun W =>
    Based (tileData B ++ F.data B ++ B.layout L) W → W.weights = w → (∀ a < B.cards, ∀ s < B.slots, ∀ t < 32 * B.spans, ∀ c ≤ channel.top, W embedded [a, s, t, c] = u a s t c) → F.Streamed B W →
    (∀ i ≤ layers, ∀ e, Ok e → e channel < width w → let o := B.start L (e B.card) (e B.slot) (row B e)
      spell ((stream B i).bits W e) 0 14 = F.code w (fun r => u (e B.card) (e B.slot) (o + r)) (min i d) (row B e - o) (e channel)) → ∀ i ≤ layers, (F.rules B i).Hold W ∧ (F.promised B i).Hold W
  off : ∀ w, F.Tidy w → F.Format w → F.on 0 w "family" = 0 → Fills (Keyed F.keys) fun W => W.weights = w → ∀ i ≤ layers, (F.rules B i).Hold W ∧ (F.promised B i).Hold W
end Family
end KL.Menu
