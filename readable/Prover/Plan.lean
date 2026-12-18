-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover as the compiler runs it. say gives its messages (Prover/Said). -/
import Direct.HonestPlanReads
import KL.Any
import KL.Tail
import KL.Open
import KL.GuardProver
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
local notation "F" => ZMod prime
local notation "Values" => List ℕ → ZMod prime
/-- The late messages with their moduli, and the primes among these. -/
def lateIn (covers : List (ℕ × Covered)) : List (ℕ × ℕ) := covers.filterMap fun | (id, .late q) => some (id, q) | _ => none
def primesIn (covers : List (ℕ × Covered)) : List ℕ := (((lateIn covers).filter (width ·.1 = 16)).map (·.2)).dedup
@[irreducible] def cellSlots : ℕ := 2 ^ 44
/-- The plan's own arrays: a slot's numbers or words, a copy of the witness, and a message of words as numbers. -/
def tapeId (narrow : Bool) (s : ℕ) : ℕ := 2 ^ 44 + 8 * s + 1 + narrow.toNat
def witnessId (i : ℕ) : ℕ := 2 ^ 44 + 8 * i + 3
def draftId (i : ℕ) : ℕ := 2 ^ 44 + 8 * i + 4
/-- A slot's first six words, and the mark that a prime and masks are fair. -/
def longId (s : ℕ) : ℕ := 2 ^ 44 + 8 * s + 5
def flagId (q : ℕ) : ℕ := 2 ^ 44 + 8 * q + 6
def tapeKen (narrow : Bool) : List (ℕ × List ℕ) := (List.range cellSlots).map (tapeId narrow ·, [2 ^ 64 - 1])
def drawsOf (ms : List Move) : List (List ℕ × List (ℕ × ℕ × Made)) :=
  ms.filterMap fun | .draw _ counts made _ => some (counts, made) | _ => none
/-- Strings that give the arrays and coins of toss r. -/
def stringsFor (d : List ℕ × List (ℕ × ℕ × Made)) (r : ℕ) (τ : Leaves F) (ρ : Coins F) : Raw := Classical.epsilon fun raw =>
  (∃ c, raw = rawOf d.1 c) ∧ (∀ q ∈ d.2, τ q.1 = q.2.2.val 0 (raw q.2.1)) ∧ ∀ l, ∀ i < d.1.getD l 0, ρ (r, l) i = coinOf prime (raw l i)

/-- A program at its start. The prover holds some arrays of the start and of the witness; special messages have the compiler's
recipe; vow and mine are promises; a reader's mask is made of the tape's numbers and the arrays in maskKen. -/
structure Rig where
  (cfg : Config) (start : KL.Mind) (P : Play) (batch : Bool)
  (held wit : List (ℕ × List ℕ))
  special : List (ℕ × How) := []
  /-- By slot, an array of the start that has its first numbers, with its sizes. -/
  tails : List (ℕ × ℕ × ℕ × ℕ) := []
  (vow mine : Props := {})
  (maskShape : List ℕ := []) (maskKen : List (ℕ × List ℕ) := [])
  maskOf : (ℕ → ℕ → F) → Leaves F → Values := 0
  second : Bool := false
namespace Rig
variable (R : Rig)
abbrev again (second : Bool) : Rig := { R with second }
def fin : KL.State := (run R.cfg R.start.left R.start.z).getD R.start.z
/-- These boxes hold all that definitions and checks read. -/
def Reads (B : List (ℕ × List ℕ)) : Prop :=
  ∀ σ σ', AgreeOn B σ σ' → (∀ id ps ts, .define id ps ts ∈ R.P.moves → ∀ ρ, bodyVal σ ρ ps [] ts = bodyVal σ' ρ ps [] ts) ∧
  (∀ id g, .ghost (.is id g) ∈ R.P.moves → g.val σ = g.val σ') ∧ ∀ c ∈ R.fin.checks, ∀ ρ, c.check σ ρ = c.check σ' ρ
def shownAt (a : List Move) : List ℕ := R.P.start ++ a.flatMap showsOf
/-- What is public after these moves. -/
def ken (a : List Move) : Ken := ⟨(Classical.epsilon R.Reads ++ R.fin.fixed).filter (·.1 ∈ R.shownAt a),
  (drawsOf a).zipIdx.flatMap fun q => q.1.1.zipIdx.map fun n => ((q.2, n.2), n.1)⟩
def scene (σ : Leaves F) (ρ : Coins F) : Scene := let τ := (R.ken R.P.moves).cut σ
  ⟨τ, fun r => (drawsOf R.P.moves)[r]?.elim 0 (stringsFor · r τ ρ)⟩
def secrets : List (ℕ × List ℕ) := R.held ++ R.wit.map (Prod.map witnessId id) ++ tapeKen false ++
  (tapeKen true ++ (List.range cellSlots).map (longId ·, [5])) ++
  R.tails.map fun q => (q.2.1, [q.2.2.1 - 1, q.2.2.2 - 1])
def leaves (σ : Leaves F) : Leaves F :=
  fun i => (R.held.lookup i).elim ((R.wit.lookup i).elim 0 (clip · (σ (witnessId i)))) (clip · (σ i))
def numbers (σ : Leaves F) (s i : ℕ) : F := if Cell.ok (false, s, i) then σ (tapeId false s) [i] else 0
def number (σ : Leaves F) (s i : ℕ) : F :=
  ((R.tails.lookup s).filter fun q => i < q.2.1 * q.2.2).elim (numbers σ s i) fun q => σ q.1 [i / q.2.2, i % q.2.2]
def hid (σ : Leaves F) : Hid where
  leaves := R.leaves σ
  tape c := if !c.1 then R.number σ c.2.1 c.2.2 else
    ((if c.ok then (σ (if c.2.2 < 6 then longId c.2.1 else tapeId true c.2.1) [c.2.2]).val else R.second.toNat) % 2 ^ 64 : ℕ)
  short s i := by rw [if_neg (by simp), ZMod.val_natCast]; exact (Nat.mod_le ..).trans_lt (Nat.mod_lt _ (by decide))
instance : Nonempty Scene := ⟨⟨0, 0⟩⟩
variable (say : ℕ → Scene → Hid → Values)
/-- The message behind the moves a. -/
def recipe (a : List Move) (id : ℕ) (shape : List ℕ) : How :=
  .body (anyAxes shape) [] <| anyTerms ⟨(R.ken a).leaves ++ R.secrets, (R.ken a).coins⟩ (anyAxes shape)
  fun σ ρ => say id (Classical.epsilon fun x => R.P.Fits x ∧ R.P.Past a x (R.scene σ ρ)) (R.hid σ)
def owns (a : List Move) (m : Move) : List (ℕ × How) := match m.takes with
  | some (id, some shape) => (R.special.lookup id).elim (if width id = 16 then [(id, R.recipe say a id shape)]
      else [(draftId id, R.recipe say a id shape), (id, .narrow (draftId id) (anyAxes shape))]) fun how => [(id, how)]
  | _ => []
def firsts : List (ℕ × How) := (List.range cellSlots).map (fun s => (tapeId false s, .random s [2 ^ 64 - 1])) ++
  ((List.range cellSlots).map (fun s => (tapeId true s, .words s [2 ^ 64 - 1])) ++ (List.range cellSlots).map fun s => (longId s, .words s [5])) ++
  R.wit.map fun q => (witnessId q.1, .witness q.1)
def making (l : List (ℕ × How)) : List Act := l.map fun q => .own q.1 q.2
def along : List Move → List Move → List Act
  | _, [] => []
  | a, m :: b => making (R.owns say a m) ++ .next (m.takes.any (·.2.isSome)) 0 :: along (a ++ [m]) b
/-- A first attempt hopes that all moduli are primes, and with the first of them that all long masks are fair. -/
def primes : List ℕ := if R.second then [] else primesIn R.P.covers
def top (q : ℕ) : ℕ := if R.primes.head? = some q then 2 ^ 44 - 1 else 0
def flags : List (ℕ × How) := R.primes.map fun q => (flagId q, .fairFlag q 0 (R.top q) 352)
def raised (q : ℕ) : Debt := .within (flagId q) [] 1 1
def hopes : List Hope := R.primes.map fun q => .fair (flagId q) q 0 (R.top q) 352
def walking : List Act := making R.firsts ++ R.along say [] R.start.left ++ making R.flags ++ R.primes.map (.hope <| raised ·)
def renamed : List (ℕ × ℕ) := R.wit.map fun q => (q.1, witnessId q.1)
def lasts : List Act := [.know false (.rule R.vow R.renamed), .know false (.trust ⟨R.P.shared, []⟩)] ++
  if R.batch then [.know true (.rule R.mine R.renamed), .know true .seal, .know true (.trust ⟨R.P.reads, []⟩)] else []
def maskBody : List KL.Term := if R.batch then anyTerms ⟨R.maskKen ++ tapeKen false, []⟩ (anyAxes R.maskShape)
  fun σ _ => R.maskOf (numbers σ) (Ken.cut ⟨R.maskKen, []⟩ σ) else []
/-- **The plan.** -/
def plan : Plan := ⟨R.walking say ++ R.lasts, anyAxes R.maskShape, R.maskBody⟩
end Rig
/-- A one-time proof or a link. -/
def onceRig (S : Programs) (moves : List Move) (covers : List (ℕ × Covered)) (wit : List (ℕ × List ℕ)) (vow : Props) : Rig :=
  let t := S.offline false; let kept (id : ℕ) (b : Bool) := keptRows id (S.codeAt b).n S.rows S.code.len S.tail S.code.skip wts
  let checks := (S.last false t.moves).checks
  { cfg := S.cfg false, start := Plans.start S false false, batch := false, held := [(wts, S.shape)], wit, vow, special := [(t.ans, S.answering t.z)]
    tails := [(0, tail₀, S.tail, S.rows), (1, tail₁, S.tail, S.rows)]
    P := ⟨moves, (S.start false).shown, [], [kept KL.given false, kept KL.copy true], (givenAns, .answers KL.given givenZ) :: covers,
      checks.filter (·.shared (S.cfg false)), checks.filter (!·.shared (S.cfg false))⟩ }
/-- A batch. -/
def batchRig (S : Pair) (moves : List Move) (covers : List (ℕ × Covered)) (wit : List (ℕ × List ℕ)) (vow mine : Props)
    (maskKen : List (ℕ × List ℕ)) (maskOf : (ℕ → ℕ → F) → Leaves F → Values) : Rig :=
  let kept (O : Word) (source : ℕ) := keptRows O.f O.code.n O.rows O.code.len 0 O.code.skip source; let checks := (S.final false).checks
  { cfg := S.config, start := PairPlans.begin S false, batch := true, wit, vow, mine, maskShape := S.maskShape, maskKen, maskOf
    held := [(wts, S.shape), (givenVal, [S.code.len - 1, S.rows - 1]), (guardWts, S.guard.shape), (guardVal, [S.guard.code.len - 1, S.guard.rows - 1])]
    P := ⟨moves, S.begin.shown, S.config.own, [kept S.word givenVal, kept S.other guardVal], covers,
      checks.filter (·.shared S.config), checks.filter (!·.shared S.config)⟩ }
end Readable.Direct
