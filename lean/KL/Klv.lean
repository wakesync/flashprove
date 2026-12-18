-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Klv.lean: the system that the texts name, and the program that checks texts and proofs. -/
import KL.Act
import KL.DeskLink
import KL.SwiftTop
import KL.KindMade
import KL.WordMade
import KL.RequestPacked
import KL.Strand
import KL.WordDigit
import KL.Index
namespace KL.Klv
open KL.Run KL.File KL.Hash KL.Word KL.Act KL.Ends HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped NNRat

/-! ## The texts and their system -/

/-- Public data: all entries, or the place of the 1 in the last index, listed or as a digit of the 32-bit numbers of a file. -/
inductive Datum | dense (l : Array ℤ) | pick (l : Array ℕ) | digit (a : ByteArray) (low width : ℕ)
deriving DecidableEq
abbrev Data := List (ℕ × Datum)
def Data.rep (D : Data) (part : KL.Part) (i : ℕ) : Rep W := let shape := (part.data.lookup i).getD []
  match D.lookup i with | some (.dense l) => .tab shape (l.map Int.cast) | some (.pick l) => .picks shape l | some (.digit a low width) => digits a low width shape | none => .tab shape #[]
def Data.leaves (D : Data) (part : KL.Part) : Leaves Z := fun i => seen (D.rep part i)
/-- A first attempt, and a second if it differs. -/
abbrev Tries (α : Type) := α × Option α
def Tries.at {α : Type} (t : Tries α) (second : Bool) : α := if second then t.2.getD t.1 else t.1
/-- A committed word with its one-time program. -/
structure Half where
  code : Code
  (rows tail : ℕ)
  part : KL.Part
  data : Data
  ties : Tries Tie
  frame : Bytes
  /-- The program of links, if there is one. -/
  links : Option (Tries Tie) := none
  longer : Option Code := none
  bound : Bytes := []
  /-- The frame of the program's index and, under a seal, its positions, rows and root. -/
  indexFrame : Bytes := []
  root : Option (ℕ × ℕ × Bytes) := none
def Half.tries (h : Half) (linking : Bool) : Tries Tie := if linking then h.links.getD h.ties else h.ties
structure Papers where
  (model guard : Half)
  (slots classes verdicts told : ℕ)
  maskShape : List ℕ
  part : KL.Part
  data : Data
  moves : Tries (List Move)
  cards : List ℕ
  certs : List Cert
  kinds : Kinds
  describe : Bytes
  terms : Terms
  /-- If requests share slots: the spans of a slot, and the leaves that a layout makes (leaf, depth or first span, least entries). -/
  spans : ℕ := 1
  lists : List (ℕ × Bool × Array ℕ) := []
  /-- With no spans, the number of clients. -/
  room : Array ℕ := #[]
  index : Index := {}
  /-- The digest of the whole statement, and the index's frame. -/
  (states indexFrame : Bytes := [])
  /-- The scores that a proof may carry, a bit for each class, and the highest temperature. -/
  scores : ℕ := 2 ^ 42 - 1
  hottest : ℕ := 320
/-- What a yes is to mean. -/
structure Meaning where
  (Format Shaped : (List ℕ → Z) → Prop)
  claim : (weights : List ℕ → Z) → (prompt output : List Token) → Prop
  IsRight : (weights safeguard : List ℕ → Z) → (prompt output : List Token) → ℕ → Prop
namespace Papers
variable (T : Papers) (M : Meaning)
def programs (h : Half) : Programs := ⟨340282366920938463463374607393113505793, h.code, h.rows, h.tail, T.slots, T.classes, T.maskShape, h.part, T.part, T.certs, h.ties.at, (h.tries true).at, T.moves.at, T.cards, h.longer, h.bound⟩
def pair : Pair := ⟨T.programs T.model, T.programs T.guard, T.verdicts, T.told, let own := T.part.own.map (·.1); let key i := T.terms.keys.getD (own.idxOf i) ""
  (own.filter (key · ∈ ["reveal", "verdict"]), own.filter fun i => key i ∉ ["reveal", "verdict"] ∧ i ≠ T.told), T.index⟩
def own : List ℕ := T.part.own.map (·.1)
/-- **The decoding rule lists this score**, and takes this temperature. -/
def allows (prompt : List Token) : Bool := !prompt.isEmpty && T.scores.testBit (prompt.headD 0) && prompt.getD 9 0 ≤ T.hottest
def reading (inputs : List Token → List Token → Option (ℕ → Leaves Z)) : Guarded p128 :=
  { T.pair, M with
    pt := point, distinct := point_distinct, gen := T.kinds.gen p128, prime := p128_eq.symm, Mode := Unit, describe := fun _ => T.describe
    onceData := T.model.data.leaves T.model.part, batchData := fun _ => T.data.leaves T.part, guardData := T.guard.data.leaves T.guard.part
    inputs := fun _ => inputs, unveil := fun _ => T.terms.unveil T.own, claim := fun _ => M.claim, IsRight := fun _ => M.IsRight
    frame := T.model.frame, guardFrame := T.guard.frame }
def guarded : Guarded p128 := T.reading M (T.terms.inputs T.own)
def entries (b : ByteArray) : Array ℕ := (Array.range (b.size / 4)).map fun j => number (L (b.extract (4 * j) (4 * j + 4)))
/-- Each entry of a layout is its span or the entry before, and not under the least. A classifier's is empty. -/
def Fits (b : ByteArray) : Prop := let e := entries b
  b.size = (if T.spans = 0 then 0 else 4 * T.slots) ∧ (T.spans = 0 ∨ ∀ j < T.slots, (e[j]! = j % T.spans ∨ 0 < j % T.spans ∧ e[j]! = e[j - 1]!) ∧ ∀ q ∈ T.lists, q.2.2[j % T.spans]! ≤ e[j]!)
instance (b) : Decidable (T.Fits b) := by unfold Fits; extract_lets; infer_instance
def under (b : ByteArray) : Papers := let e := entries b
  { T with
    describe := T.describe ++ L b, room := if T.spans = 0 then #[T.slots / 2] else #[]
    data := (T.lists.map fun q => (q.1, .pick (if q.2.1 then e.mapIdx fun j x => j % T.spans - x else e))) ++ T.data }
/-- A mode is a layout. -/
def packed : Guarded p128 :=
  { T.reading M (T.terms.packedInputs T.spans T.room T.own) with
    Mode := {b // T.Fits b}, describe := fun b => (T.under b.1).describe, batchData := fun b => (T.under b.1).data.leaves T.part, inputs := fun b => T.terms.packedInputs T.spans (T.under b.1).room T.own
    unveil := fun _ => T.terms.unveil T.own, claim := fun _ => M.claim, IsRight := fun _ => M.IsRight }
/-- Without a safeguard. -/
def system : System p128 := (T.guarded M).toSystem
end Papers

/-! ## Ahead -/

/-- Tells how a stage ends. -/
def told {α : Type} (what : String) (x : Option α) : Option α := dbgTrace s!"{what}: {if x.isSome then "yes" else "no"}" fun _ => x
@[simp] theorem told_eq {α : Type} (what) (x : Option α) : told what x = x := rfl
def both (two : Bool) (f : Bool → Except ℕ Ahead) : Option (Ahead × Ahead) :=
  if two then let b := Task.spawn (prio := .dedicated) fun _ => f true; (f false).toOption.bind fun a => b.get.toOption.map (a, ·) else (f false).toOption.map fun a => (a, a)
def pick (q : Ahead × Ahead) (second : Bool) : Ahead := if second then q.2 else q.1
structure Ready where
  (model guard : Bool → Ahead × Ahead)
  batch : Ahead × Ahead
variable (T : Papers) (safe : Bool) (round total : ℚ≥0)
def Papers.once (guard : Bool) : Programs := if safe then T.pair.side guard else T.programs T.model
def ties (S : Programs) (h : Half) : Option (Bool → Ahead × Ahead) := (both h.ties.2.isSome (S.aheadTie false)).bind fun a =>
  (if h.links.isSome then both (h.tries true).2.isSome (S.aheadTie true) else some a).map fun b linking => if linking then b else a
/-- The kernel's yes and count. -/
def prepared : Option Ready := let U := { T with moves := ([], none) }
  let a := Task.spawn (prio := .dedicated) fun _ => told "one-time schedule" (ties (U.once safe false) U.model)
  let b := Task.spawn (prio := .dedicated) fun _ => if safe then told "safeguard's schedule" (ties (U.once safe true) U.guard) else a.get
  (told "batch's schedule" (both T.moves.2.isSome (if safe then T.pair.ahead else (T.programs T.model).aheadBatch))).bind fun c => a.get.bind fun a => b.get.bind fun b => told "sizes and count" <|
    if if safe then U.pair.sane ∧ U.pair.counted (fun g l => pick ((if g then b else a) l)) (pick c) round total
      else (U.programs U.model).sane ∧ (U.programs U.model).counted (pick <| a ·) (pick c) round total then some ⟨a, b, c⟩ else none
deriving instance DecidableEq for Index
/-- The same for texts without an index. -/
def ready : Option Ready := if T.index = {} then prepared T safe round total else none

/-! ## For each proof -/

/-- Byte b, from the n strings after the first lo if it is among them. -/
@[inline] def byteIn (c : Drawn) (lo n : ℕ) (s : ByteArray) (b : ℕ) : ℕ := if 32 * lo ≤ b ∧ b < 32 * (lo + n) then (s.get! (b - 32 * lo)).toNat else byteOf c.num b
@[inline] def digitIn (packed : Bool) (β : ℕ → ℕ) (b : ℕ) : ℕ := let o := 96 * (b / 128) + b % 128
  if packed then if b % 128 < 96 then β o % 64 else β (o - 96) / 64 + 4 * (β (o - 64) / 64) + 16 * (β (o - 32) / 64) else β b
/-- The places of a lot, run by run. -/
@[inline] def dealt (d : Lot) (β : ℕ → ℕ) : Array ℕ := let G := d.groups; if d.rows = 0 then #[d.place (digitAt d.packed β) 0] else
  (d.S * d.J1 * d.J2 * d.j).fold (fun o _ a => let j2 := o / d.j % d.J2; let u := o / d.j / d.J2; let b := d.byte (u / d.J1) (u % d.J1 * d.J2 + j2) (o % d.j) 0; let x := u * d.A
    pushAll (fun i => let v := digitIn d.packed β (b + d.S * i); let y := d.g * i; (x + if v < d.g ∧ y + v < d.A then y + v else d.drawn i v) * d.J2 + j2) G 0 a) (.mkEmpty d.rows)
/-- The places of cells, with the swaps so far in m. -/
def swapped (n cell : ℕ) (r : @& Array ℕ) : (t q : ℕ) → Std.HashMap ℕ ℕ → Array ℕ → Array ℕ
  | 0, _, _, a => a
  | t + 1, q, m, a => let x := r.getD q 0 % (n - q * cell); let j := q + x / cell; swapped n cell r t (q + 1) (m.insert j (m.getD q q)) (a.push (cell * m.getD j j + x % cell))
def made (c : Drawn) : Made → Rep W
  | .lot d => let lo := digitBytes d.packed (d.q0 * d.S) / 32 - 3; let n := (digitBytes d.packed (d.byte 0 (d.J1 * d.J2) (d.j - 1) 0) + 31) / 32 - lo; let s := c.bytes lo n
      .pick (d.rows - 1) (d.places - 1) (dealt d (byteIn c lo n s))
  | .groups n m => .pick (m - 1) (n - 1) ((c.rems 0 (m - 1 + 1) fun s => (s + 1) * n / m - s * n / m).mapIdx fun s r => s * n / m + r)
  | .spots n t => .pick (t - 1) (n - 1) (c.rems 0 (t - 1 + 1) fun _ => n)
  | .bits shape => .bits shape (c.bytes 0 ((volume shape + 255) / 256))
  | .lanes n => lanes n (c.bytes 0 (16 * ((n - 1) / 32 + 1)))
  | .cells n t cell => let r := c.rems 0 (t - 1 + 1) (n - · * cell); .pick (t - 1) (n - 1) (swapped n cell r (t - 1 + 1) 0 {} #[])
  | .wires R q => let n := R * (q - 1) - 1; let r := c.rems 0 (n / (q - 1) + 1) fun _ => q; .pick n (q - 1) ((Array.range (n + 1)).map fun s => (s % (q - 1) + r.getD (s / (q - 1)) 0) % q)
  | .bytes n m packed => .mat (byteTiles (c.bytes 0 ((digitBytes packed (n - 1 + 1) + 31) / 32)) (n - 1 + 1) (m - 1 + 1) packed m)
  | .points => .tab [1] (c.coins 0 2)
  | .far g => .tab [1] ((c.coins 0 2).map fun x => ofNat g * (x * x))
  | .many g m => .tab [m - 1] ((c.coins 0 (m - 1 + 1)).map fun x => if g = 0 then x else ofNat g * (x * x))
  | .ext n => let s := c.bytes 0 (n - 1 + 1); .tab [n - 1, extTop] (pushAll (fun j => let h := j % (extTop + 1); let x := Quick.Run.rd8 s (32 * (j / (extTop + 1)) + 8 * h)
      low (if h = extTop then 9223372036854775808 + x % 9223372036854775808 else x) 0 0) ((n - 1 + 1) * (extTop + 1)) 0 #[])
  | .late n => let s := c.bytes 0 (n - 1 + 1); .tab [n - 1] (pushAll (fun i => if i < 4294967296 then let j := 2 * i.toUInt64; low (lo s j) (hi s j &&& 0x1FFFFFFFFFFFFFFF) 0 + low 2 0 0 else ofNat (lateCoin (c.num i))) (n - 1 + 1) 0 #[])
  | m => .tab m.shape (pushAll (fun i => ofZ (m.val 0 c.num (unflat m.shape i))) (volume m.shape) 0 #[])
def maker (kinds : Kinds) : Maker := fun c all => if all.isEmpty then [] else let D := soon (all.all (!·.2.2 matches .matrix ..)) fun _ => kinds.draws (fun l => (c l).bytes) all
  all.map fun q => (q.1, match q.2.2 with
    | .matrix kind shape B => D.map (kinds.rep · q.2.1 kind shape B)
    | m => soon (m matches .points | .far _ | .spots .. | .many .. | .ext _ | .cells .. | .late _) fun _ => made (c q.2.1) m)
def bytesRep (shape : List ℕ) (bytes : Bytes) : Task (Rep W) := .pure (.tab shape (readW (volume shape) bytes.toByteArray))
/-- The public leaves that are read later. -/
def start (kinds : Kinds) (I : Index) (need : Need) (part : KL.Part) (D : Data) (rows : ℕ) (z ans : Bytes) : Held := let more := maker kinds (strands I.labels) (I.made.filter (need.ids.contains ·.1))
  ((Held.set { leaves := mapOf ((part.book.base.filter need.ids.contains).map fun i => (i, match more.lookup i with | some t => t | none => .spawn fun _ => D.rep part i)) {} } givenZ (bytesRep [1] z)).set givenAns (bytesRep [1, rows - 1] ans)).set dom (.pure domain)
/-- A one-time program's index has its points in the first bytes. -/
def Half.pointed (h : Half) (s : Held) : Held := if indexZ ∉ h.part.book.base ∧ (h.part.near.filter (·.2.exact)).isSome then s.set indexZ (bytesRep [1] (h.bound.drop (h.bound.length - 32))) else s
variable (log : Bool)
def tied (I : Index) (h : Half) (linking : Bool) (A : Ahead × Ahead) (options : Bytes) : Q ℕ Bytes := .query [dom] [0] fun found =>
  let leaf := (found.map (·.map L)).flatten.flatten; let second := Iop.isSecond options; let A := pick A second; let t := (h.tries linking).at second; let q := trim (Need.add {} [t.z, t.ans] []) A.ops
  rounds log (maker T.kinds) A.works.toArray (fun _ => (.salted 3 false, false)) (fun s => writeLeaf [1] (s.σ t.z) ++ writeLeaf [1, h.rows - 1] (s.σ t.ans))
    q.1 (h.pointed (start T.kinds I q.2 h.part h.data h.rows ((leaf.drop 32).take 32) (leaf.drop 64))) 0 0
def once (I : Index) (h : Half) (A : Ahead × Ahead) (options : Bytes) : Q ℕ Bytes := if options.getD 0 0 = 0 then tied T log I h false A options else .reject
/-- What the files' layer reads of a commitment. -/
def Half.committed (h : Half) (guard : Bool) : Committed ℕ Unit :=
  { frame := h.frame, configuration := h.bound ++ h.frame, publicFiles := [], label := if guard then "safeguard" else "weights", sampleLabel := if guard then "sample2" else "sample", sampleFrame := h.frame
    anchor := (given, ⟨h.code.n, 16 * h.rows, .salted 1 false, false⟩), copy := (if guard then guardWord else given, ⟨(h.longer.getD h.code).n, 16 * h.rows, .salted 2 false, false⟩)
    copies := 1, indexLength := 32 + 32 * h.rows, valuesLength := 0, answerLength := 32 * h.rows, sealName := dom, sealTree := 0, Randomness := Unit
    leaf := fun _ _ _ _ => ([], []), answer := fun _ _ _ _ => ([], []), rounds := fun _ _ => .reject, linked := fun _ _ _ => true }
def owning (s : Held) (masks : Bytes) (rep : ℕ → Rep W) : Held := Held.set { s with leaves := mapOf (T.own.map fun i => (i, .pure (rep i))) s.leaves } mask (bytesRep T.maskShape masks)
def passes (mine : List Body) (s : Held) (masks : Bytes) (rep : ℕ → Rep W) : Bool := (owning T s masks rep).checkHere log mine
/-- The first value of the told leaf that passes. -/
def firstPass (mine : List Body) (s : Held) (masks : Bytes) (rep : ℕ → Rep W) : Option ℕ :=
  if T.told ∈ T.own ∧ T.told ≠ mask then let h := owning T s masks rep; let checks := mine.map fun b => let q := h.rest T.told b; (q, h.slope T.told q)
    (List.range T.verdicts).find? fun v => let x := ofNat v; checks.all fun q => match q.2 with | some s => x * s.1 + s.2 = 0 | none => h.tries T.told (.fn fun _ => x) q.1
  else (List.range T.verdicts).find? fun v => passes T log mine s masks fun i => if i = T.told then .fn fun _ => ofNat v else rep i
def key (i : ℕ) : String := T.terms.keys.getD (T.own.idxOf i) ""
/-- The matrix, so many rows down. -/
def down (o : ℕ) : Rep W → Rep W
  | .wide M z => .wide ⟨fun t v => if o ≤ t then M.f (t - o) v else 0, fun left => if left then 0 else M.size false,
      fun left w => if left then .of fun _ => 0 else let u := M.times false w; .of fun t => if o ≤ t then u.get (t - o) else 0, fun left w t => by
        cases left; swap; rfl
        by_cases h : o ≤ t <;> simp [Vec.of, h, M.ok, sumFrom_zero], false, nofun, 1, fun _ => .of _, fun _ _ => rfl⟩ z
  | r => r
@[noinline] def trials (mine : List Body) (s : Held) : Tests ℕ where
  holds slot masks prompt output := let r := request prompt output; let a := r.text.toArray
    (prompt ≠ [] ∧ prompt.headD 0 < T.classes ∧ ∀ word ∈ prompt.tail.length :: output.length :: prompt.tail ++ output, word < 2 ^ 32) ∧ r.Valid T.terms ∧
      passes T log mine s masks fun i => let k := key T i
        let q := seated T.spans T.room slot; let o := 32 * (q.2 % q.1)
        if k = "D" then down o (noise r T.terms q.2 (((T.part.own.lookup i).getD []).getD 1 0 + 1)) else if k = "number" then .spot q.2 else if k = "G" then .fn fun l => (r.ownIn T.terms T.spans T.room slot k l : ℤ) else .fn fun l => (r.ownFrom a T.terms q.1 q.2 k l : ℤ)
  verdict slot masks := firstPass T log mine s masks fun i => if key T i = "reveal" then .spot slot else .tab ((T.part.own.lookup i).getD []) #[]
def tests (mine : List Body) (s : Held) : Tests ℕ := trials T log mine (s.just mine)
def online (A : Ahead × Ahead) (options index index' : Bytes) : Q ℕ (Tests ℕ) :=
  let A := pick A (Iop.isSecond options); let mine := bodies (A.checks.filter (!·.shared ((T.programs T.model).cfg true))); let q := trim (Need.all {} mine) A.ops
  let s := start T.kinds T.index q.2 T.part T.data T.model.rows index (index.drop 32)
  rounds log (maker T.kinds) A.works.toArray (fun i => treeOf ((cardsAt T.cards (Iop.isSecond options)).getD i 0)) (tests T log mine) q.1
    (if safe then (s.set guardZ (bytesRep [1] index')).set guardAns (bytesRep [1, T.guard.rows - 1] (index'.drop 32)) else s) 0 0
/-- The files that all clients of a batch share. -/
structure Shared where
  (weights names batch guardWeights guardNames : ByteArray)
variable (rule : Bool) (R : Ready)
def checked (c c' : Commitment) (f : Shared) : Option (Bytes × Tests ℕ) :=
  (told "one-time proof" (link (blake rule) (Hash.drawn rule) (T.model.committed false) (once T log {} T.model (R.model false)) c f.weights f.names)).bind fun a =>
    (if safe then told "safeguard's proof" (link (blake rule) (Hash.drawn rule) (T.guard.committed true) (once T log T.index T.guard (R.guard false)) c' f.guardWeights f.guardNames) else some noLink).bind fun b =>
      told "batch" <| batch (blake rule) (Hash.drawn rule) T.describe a b (online T safe log R.batch) f.batch
/-- The same with a safeguard and links. -/
def checkedLinked (c c' : Commitment) (f : Shared) (later : Option ByteArray × Option ByteArray) : Option (Bytes × Tests ℕ) :=
  (told "one-time proof and link" (linked (blake rule) (Hash.drawn rule) (T.model.committed false) "link" (once T log {} T.model (R.model false)) (tied T log {} T.model true (R.model true)) c f.weights later.1 f.names)).bind fun a =>
    (told "the safeguard's" (linked (blake rule) (Hash.drawn rule) (T.guard.committed true) "link2" (once T log T.index T.guard (R.guard false)) (tied T log T.index T.guard true (R.guard true)) c' f.guardWeights later.2 f.guardNames)).bind fun b =>
      told "batch" <| batch (blake rule) (Hash.drawn rule) T.describe a b (online T true log R.batch) f.batch
abbrev Client := List Token × List Token × ByteArray
def clients (found : Option (Bytes × Tests ℕ)) (all : List Client) : List Bool :=
  (all.map fun x => Task.spawn fun _ => (found.bind fun q => receipt (blake rule) T.slots (16 * volume T.maskShape) q x.1 x.2.1 x.2.2).isSome).map (·.get)
def readings (found : Option (Bytes × Tests ℕ)) (evidence : List ByteArray) : Option (List (ℕ × ℕ)) := found.bind fun q => allShownBits (blake rule) T.slots (16 * volume T.maskShape) q evidence
/-- The texts without their moves, which are not read again. -/
def Half.light (h : Half) : Half := let cut (t : Tie) : Tie := { t with moves := [] }; { h with ties := (cut h.ties.1, h.ties.2.map cut), links := h.links.map fun t => (cut t.1, t.2.map cut) }
def Papers.thin (T : Papers) : Papers := { T with model := T.model.light, guard := T.guard.light, moves := ([], none) }
def Papers.light (T : Papers) : Papers := { T.thin with spans := 1, room := #[] }
end KL.Klv
