-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The steps of Protocol/Stage, for stages that may have houses. They have no pages, and none is the last. -/
import Protocol.Mixed.Houses
import Protocol.Descent
namespace Readable
open KL List

structure Lodging where
  /-- Bit and side by a table's name; this stage's tenancies by table; its houses, or between stages the copies. -/
  (sides : List (String × ℕ × ℕ) := []) (tenancies : List (ℕ × Tenancy) := []) (houses : List House := [])
  /-- The committed bits, as a part of an oracle and as numbers b, and s. The oracle may wait to close. -/
  (bits : Option (ℕ × ℕ) := none) (b s : Secret := default) (waits : Bool := false)
  /-- The bits of the last stage's houses, and their masked terms on u, whose sum is the number veiled. -/
  (owed : List ℕ := []) (onU : List Veiled := []) (veiled : Option Secret := none)
abbrev H := StateT Lodging F
def giveBits (oracle part n : ℕ) (sides : List (String × ℕ × ℕ)) : H Unit := do
  require ((← cards) ∣ n) "bits"; let b ← newSecret [n]; modify ({ · with bits := (oracle, part), b, sides })
def Lodging.tenants (s : Lodging) : List ℕ := s.houses.flatMap (·.tenants.map (·.id))
/-- The copies, with those of the tenants in place of a house's. -/
def Lodging.unhoused (s : Lodging) (copies : List Copy) : List Copy :=
  copies.flatMap fun k => (s.houses.find? (·.id = k.whole.id)).elim [k] (·.copies)
/-- The oracle of the bits closes behind the last house. -/
def Lodging.kept (s : Lodging) : List ℕ := s.bits.toList.map (·.1)
def Housed.await (opens : List ℕ) : H Unit := modify fun s => { s with waits := s.waits || opens.any (· ∈ s.kept) }
def houseOf (t : Placed) : H (Option House) := return (← get).houses.find? (·.id = t.id)
namespace Housed

/-- Tenants give way to their houses, but the fingerprint holds coded ones and their copies to their own words. -/
def begin (tables laid : List Table) : H Stage := do
  let tenancies := (← get).tenancies
  let new ← newHouses (tables.filterMap fun t => (tenancies.lookup t.id).map (⟨t, ·, 0⟩))
  let houses ← modifyGet fun s => (new ++ s.houses, { s with houses := new ++ s.houses })
  hint "houses" (new, (← get).bits)
  let housed (new : List House) (tables : List Table) :=
    (tables.map fun t => (new.find? (·.tenants.any (·.id = t.id))).elim t (·.toTable)).eraseDupsBy (·.id = ·.id)
  require (new.all (fun X => X.hashed → X.tenants.all (·.id ∈ laid.map (·.id))) ∧
    (laid.map (·.id) ++ new.map (·.id)).Nodup) "a tenant is hashed by now"
  let own := ((← get).b :: (← get).s :: (← get).veiled.toList).map (·.key)
  require ((← getThe Stages).rowValues.values.flatten.all (·.z.key ∉ own)) "row values"
  commitSigns
  let c ← cards; let s ← getThe Stages; modifyThe Stages fun s => { s with begun := s.begun + 1 }
  let tables := numbered (housed new tables ++ s.copies.map (·.pieces) ++ s.syndromes)
  let numbers := roundUp (tables.map fun t => t.chunks * t.blocks * block).sum (c * 2 * block)
  let A ← pickMatrix numbers
  let Y ← syndromeTable A 2 (largest (tables.map (·.rows))) (min s.widest 256) false; let rows := Y.J2 * Y.rows / A.width
  require (wellLaid tables A Y c 2 rows ∧ Y.slots * Y.width = Y.rows) "layout"
  hint "syndromes" ((tables, 2, numbers, rows), A, Y)
  hashTables (s.copies.map (·.pieces) ++ Y :: housed (new.filter (·.hashed)) laid) (rootA := true)
  let chain ← drawChain tables
  let fingerprint ← drawFingerprint (copies := s.copies ++ houses.flatMap (·.copies)) <| tables.flatMap fun t =>
    (houses.find? fun X => X.id = t.id ∧ X.ownWords).elim [t] (·.tenants.map (⟨·.toTable, 0⟩))
  for copy in s.copies do keep copy.whole (← foldsToU copy s.before)
  pure { tables, sides := 2, numbers, rows, A, Y, plain := none, chain, fingerprint, regions := [] }

/-- Up to the fold, tenants have row values as well. -/
def openOn (p : ℕ → Bool) : H Unit := do
  let early := (← getThe Stages).onU.isNone; let tenants := (← get).tenants
  Readable.openOn fun i => p i ∨ early ∧ i ∈ tenants
/-- The terms on s that the houses of the stage before left close with that stage's u. -/
def beginRootC (beside : List Summand) : H (Sheet × List Reduced) := do
  let sheet ← newSheet "subset sums"
  let s ← modifyGet fun s => (s, { s with owed := [], onU := [], veiled := none })
  let weight := total ((← s.veiled.toList.mapM (m := P) (weightsOn ·)).map (· []))
  let u := (← getThe Stages).before.u; hint "masked weights with tenants" ((← getThe QueryState).queries, s, weight)
  require (s.onU.isEmpty ∨ (← getThe Oracles).sheets.all fun y => y.all.key = u.key → y.maskedWeights = 2) "squares of u"
  let all ← reduce sheet (beside := beside) (masked := u)
  let (hidden, rode) := all.splitAt (all.length - beside.length)
  require (s.onU.isEmpty ∨ !hidden.isEmpty) "u waits"
  for left in hidden do
    let some x ← modifyGetThe Stages fun s => (s.onU, { s with onU := none }) | throw "no u"
    require (x.stage < (← getThe QueryState).queries.size ∧ s.onU.all fun w =>
      1 < left.length ∧ w.upTo ≤ left[1]!.weights[1]!.size * left[1]!.weights[2]!.size) "u isn't queried yet"
    let point ← (← getThe Stages).before.pointOf left.head!
    x.chain left.head! point; deferOnIndex x.syndromes point; deferOnU x.stage point
    for w in s.onU do claim s.s fun s => s [w.bit, w.side] * weight * w.form (pointOn u left[1]!) (pointOn u left[0]!)
    unless s.owed.isEmpty do hint "owed bits" s; settle s.s s.b s.owed
  pure (sheet, rode.flatten)
/-- The usual step on the bare tables, and then all entry constraints. -/
def rootC (x : Stage) (sheet : Sheet) : H AfterRootC := do
  let bare (t : Placed) := { t with rules := [], zeros := 0, slots := t.rows, width := 1, coded := [], hashed := false }
  let read ← Stage.rootC { x with tables := x.tables.map bare } sheet
  let owed := (← get).houses.flatMap (·.tenants.map (·.bit)); let s ← newSecret [largest owed + 1, 2]
  modify ({ · with s, owed })
  let grams ← x.tables.mapM fun t => do
    if let some X ← houseOf t then X.entryConstraints (← get).s else return [← entryConstraints t.toTable]
  pure { read with grams }

/-- Returns also the tenants' masked terms, and the number that stands for their sum. -/
def foldIn (l : Lodging) (x : Stage) (read : AfterRootC) (hurried : List ℕ) :
    S ((Folded × List LeftOnU) × List Veiled × Option Secret) := do
  let c ← cards; let house (t : Placed) := l.houses.find? (·.id = t.id)
  let rootE ← newSheet "u" (grain := 2 * block) (maskedWeights := if l.houses.isEmpty then 1 else 2)
  let u ← rootE.add [2, x.numbers / block, block / c]
  addFolds rootE
  let (rowValues, claims) := unzip <| ← x.tables.mapM fun t => do
    let own ← takeRowValues t.toTable
    (house t).elim (pure (own, [])) fun X => do let y ← X.takeClaims (1 + own.length); pure (own ++ y.1, y.2)
  let known := (x, read, rowValues); let lodged := (l, claims); hint "grams with tenants" (known, lodged)
  let two ← twoRows read.grams.flatten (x.tables.zip (read.chained.zipWith (· :: ·.map (·.z)) rowValues)) x.rows []
  hint "two rows with tenants" (known, lodged, two); let one ← oneRow two x.A (5 + log2 (c / 2))
  hint "one row with tenants" (known, lodged, two, one); let lanes ← bindLanes one (c / 2)
  let left := lanes.left.head!; hint "u" (x, u, one.lambda, left)
  rootE.commit
  let [high, low, _] := left.points | throw "lanes"
  let f : Folded := { x with u, lambda := one.lambda, onCard := left.weights[2]!, onLane := ← eqArray (low ++ high) 32 }
  let syndromes ← x.checkSyndromes f one lanes
  hint "weights on u" (known, two, one, left, f, syndromes)
  f.absent
  let onChunks ← f.weighValues rowValues two one left hurried
  let onU ← (x.tables.zip (claims.zip (two.onValues.zip (starts (read.grams.map length))))).flatMapM (m := P)
    fun (t, claims, r, gram) => do
    let onSquares (k : ℕ) := one.ofQ * two.onSquares k; let onTotals (k : ℕ) := one.ofL * two.onTotals k
    f.weighGram t (left.coef * onSquares gram) (left.coef * onTotals gram)
    (house t).elim (pure []) fun X => ((X.tenants.zip claims).zipIdx (gram + 1)).mapM fun ((y, claims), k) => do
      require (y.id ∉ hurried) "a tenant is hurried"
      let upTo := (x.numbers / block + t.first / block + t.chunks * t.blocks) * (block / c)
      return ⟨y.bit, y.side, upTo, ← X.fold l.s t y claims r f left one.ofL (onSquares k) (onTotals k)⟩
  let veiled ← (l.houses.take 1).mapM (m := P) fun _ => do let x ← newSecret []; claim x (· []); pure x
  let chain (r : Reduced) (point : PointOfU) : W Unit := do
    let v ← x.chain.byBlock read.onSums f.onLane r.weights[0]! (r.points[2]!.take (log2 (block / c)))
    for (t, w) in x.tables.zip onChunks do
      addKnown (sum side < 2, j1 < t.J1, j2 < t.J2, b < t.blocks;
        r.coef 1 * w.onChunk side j1 j2 * w.onChain * point.high [side, t.blockAt j1 j2 b] * v [b])
  let stage := (← getThe QueryState).queries.size
  modifyThe Stages ({ · with before := f, onU := some ⟨stage, chain, syndromes, []⟩ })
  pure ((f, onChunks), onU.reverse, veiled.head?)
def fold (x : Stage) (read : AfterRootC) (hurried : List ℕ) : H (Folded × List LeftOnU) := do
  let (y, onU, veiled) ← foldIn (← get) x read hurried; modify ({ · with onU, veiled }); pure y

/-- Behind the last house the terms on b become one claim on the bits' limbs, and their oracle closes. -/
def closeBits : H Unit := do
  let s ← get; let c ← cards
  let (some (oracle, part), true, []) := (s.bits, s.waits, s.owed) | return
  let w ← define "weights on bits of tenants" (← weightsOn s.b); let n := w.shape.prod / c
  claimRows oracle part (arr card < c, i < n; w [n * card + i]) (arr _i < 1; 1)
    (some (← constants ((range 4).map fun l => fraction (2 ^ (64 * l)) (2 ^ 133))))
  closeRows oracle; modify ({ · with bits := none, sides := [] })
def query (x : Stage) (f : Folded) : H (List Copy) := do
  openColumns
  let copies ← queryColumns f x.A.g (← getThe Stages).widest false
  let (houses, copies) := unzip <| ← copies.mapM fun copy => do
    let (some X, some _) := (← houseOf copy.queried.head!.table, copy.source) | pure ([], copy)
    let (C, copy) ← X.copy copy; pure ([C], copy)
  let q ← queriesOf ((← getThe QueryState).queries.size - 1)
  hint "copies of tenants" (q, houses.flatten); hint "copies" (q, copies)
  modifyThe Stages ({ · with copies, syndromes := [x.Y] }); modify ({ · with houses := houses.flatten })
  openFolded; closeBits
  pure ((houses.zipWith (fun C copy => C.head?.elim [copy] (·.copies)) copies).flatten.filter (·.source.isSome))
/-- The link of a copy. A tenant's offsets have the pitch of its house, whose A the copy notes for deferred terms. -/
def link (source : Grid) (c : Copy) : D ((Grid × Atom) × List Atom) := do
  let (t, link) ← linkOf source { c with queried := c.queried.map ({ · with table.A := source.table.A }) }
  let .link n _ _ _ entry := link.kind | throw "link"
  let link := { link with kind := .link n c t source entry }
  modifyGet fun s => (((t, link), []), { s with links := link :: s.links.tail })
end Housed
end Readable
