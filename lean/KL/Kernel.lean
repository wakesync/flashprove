-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Kernel.lean: the kernel's state, its moves, its count of errors, and the verifier of a schedule as an interactive oracle proof. -/
import KL.Rule
import Face.Iop
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat

/-- A branch: what is still open, and what follows if that is true (one of the goals). -/
structure Side where
  todo : Props
  goals : List Props
deriving DecidableEq, Repr
structure State where
  now : ℕ
  fixed : List (ℕ × List ℕ)
  shown : List ℕ
  oracles : List ℕ
  known : Props
  live : List Claim
  sure : List Fact
  lucky : List Fact
  sides : List Side
deriving DecidableEq, Repr
/-- A check matrix of this kind, from so many strings, lacks distance over d on the hashed ones of every 16 columns with at most this chance. -/
structure Cert where
  (kind count n m d bound : ℕ) (err : ℚ≥0)
  hashed : ℕ := 16
/-- The prime, the function's book, a client's own leaves, the number of clients' statements, the check matrices. -/
structure Config where
  p : ℕ
  book : Book
  own : List ℕ
  clients : ℕ
  certs : List Cert
  /-- The number of bit checks' statements; own leaves that are 0 at all clients, and at all bit checks. -/
  unveils : ℕ := 0
  mute : List ℕ × List ℕ := ([], [])

inductive Move
  | draw (work : ℕ) (counts : List ℕ) (made : List (ℕ × ℕ × Made)) (watch : List Fact)
  | send (id : ℕ) (shape : List ℕ)
  | commit (id n rows : ℕ)
  | query (id f M : ℕ) (s i r : Var)
  | define (id : ℕ) (params : List Var) (body : List Term)
  | ghost (f : Fact)
  | assert (d : ℕ) (P : Props) (keep : Bool)
  | pay (d : ℕ) (r : Rule)
  | claim (d i : ℕ) (x : Step)
  | merge (d i j : ℕ) (k : Name)
  | learn (r : Rule)
  | prove (c : Claim) (why : List Step)
  | forget (P : Props)
  | born (n : ℕ)
  | live (i : ℕ) (x : Option Step) (stay : Bool)
  | choose (b : List ℕ) (common : List Claim)
  | invert (id x : ℕ) (fs : List Factor)
  | trust (d : ℕ) (P : Props)

variable (cfg : Config) (z : State)
def State.ids : List ℕ := z.fixed.map (·.1)
/-- Fixed, and no client's own. -/
def State.clean (is : List ℕ) : Prop := ∀ i ∈ is, i ∈ z.ids ∧ i ∉ cfg.own
instance (is) : Decidable (z.clean cfg is) := by unfold State.clean; infer_instance
def State.fix (id : ℕ) (shape : List ℕ) (shown : Bool) : Option State :=
  if id ∈ z.ids then none else some { z with fixed := (id, shape) :: z.fixed, shown := if shown then id :: z.shown else z.shown }
def State.onSide (d : ℕ) (f : Side → Option Side) : Option State :=
  (z.sides[d]?.bind f).bind fun s => if s.todo.ids ⊆ z.ids then some { z with sides := z.sides.set d s } else none
def reduces (now : ℕ) (beside : List Claim) (c : Claim) (why : List Step) : Bool :=
  (why.foldlM (fun c x => Step.apply now beside [] c x) c).any (·.terms = [])
def Claim.shared (c : Claim) : Bool := ∀ i ∈ ids c.terms, i ∉ cfg.own
def Made.facts (id : ℕ) : Made → List Fact
  | .groups n m => [.oneHot id m n, .grouped id n m] | .spots n t | .cells n t _ | .bytes t n _ => [.oneHot id t n] | .lot d => [.oneHot id d.rows d.places] | .ext n => [.unit id n] | .third n => [.unitG id n] | .wires R q => [.oneHot id (R * (q - 1)) q, .wired id R q] | .matrix _ shape B => [.narrow id (shape.headD 0 + 1) B] | _ => []
/-- What made leaves meet. Picks by bytes go with the first leaf of their label. -/
def drawFacts (made : List (ℕ × ℕ × Made)) : List Fact := (made.flatMap fun q => q.2.2.facts q.1) ++
  (made.filter (·.2.2 matches .lot _)).filterMap fun q => (made.find? (·.2.1 = q.2.1)).map fun r => .oneToss q.1 q.2.2 r.1 r.2.2
def Made.debts (id : ℕ) : Made → List Debt | .bits shape => [.within id shape 0 1] | .lanes n => [.within id [127, n - 1] 0 1] | .late n => [.within id [n - 1] 2 (2 ^ 125 + 1)] | .expo n => [.within id [n - 1, 1] 0 (2 ^ 64 - 1)] | .prime => primeDebts id | _ => []
def ghostLeaf : Fact → Option (ℕ × List ℕ × List ℕ)
  | .isRef t => some (t.T, t.top :: tops t.rows, (ids t.terms).filter (· ∉ t.T :: t.inner))
  | .isNear X n => some (X, (n.n - 1) :: n.rows, [n.r, n.y, n.K])
  | .isValue W O => some (W, [O.code.len - 1, O.rows - 1], O.ids)
  | .isBinary b a shape w => some (b, (w - 1) :: shape, [a])
  | .is id g => some (id, g.shape, g.ids)
  | .shaped id shape => some (id, shape, [])
  | .forced id P inner _ shape => some (id, shape, P.ids.filter (· ∉ inner))
  | _ => none

/-- The ghost that the verifier computes, if what it reads is shown. -/
def Fact.told (shown : List ℕ → Bool) : Fact → Option (ℕ × Ghost)
  | .is id g => if g.plain ∧ (match g with | .sum params _ => params.Nodup | _ => true : Bool) ∧ shown g.ids then some (id, g) else none
  | _ => none

/-- The error of a fact that this draw is to make true, if it may watch it. -/
def watchErr (counts : List ℕ) (made : List (ℕ × ℕ × Made)) (f : Fact) : Option ℚ≥0 :=
  let from' (id : ℕ) (m : Made) : Option ℕ := (made.lookup id).bind fun q => if q.2 = m then some q.1 else none
  let ok (c : Bool) (err : ℚ≥0) : Option ℚ≥0 := if c then some err else none
  match f with
  | .dist K n m d => (made.lookup K).bind fun q => (cfg.certs.find? fun c =>
      q.2 = .matrix c.kind [n - 1, m - 1] c.bound ∧ c.count = counts.getD q.1 0 ∧ c.n = n ∧ c.m = m ∧ c.d = d).map (·.err)
  | .part K n m v d => (made.lookup K).bind fun q => (cfg.certs.find? fun c =>
      q.2 = .matrix c.kind [n - 1, m - 1] c.bound ∧ c.count = counts.getD q.1 0 ∧ c.n = n ∧ c.m = m ∧ c.d = d ∧ c.hashed = v).map (·.err)
  | .corners h => ok (z.clean cfg f.ids ∧ h.c.1 = z.now ∧ 2 * (h.top + 1) ≤ counts.getD h.c.2 0 ∧ (∀ l ∈ h.labels, 0 < counts.getD l 0) ∧ h.labels.Nodup ∧ h.held ≤ 2 ^ h.g ∧ h.e < cfg.p)
      (errPoints cfg.p h.k h.g h.count + errPair cfg.p h.e)
  | .sampled h _ steps q => ok (z.clean cfg f.ids ∧ q.1.1 = z.now ∧ 0 < counts.getD q.1.2 0 ∧ h.c.1 < z.now ∧ (∀ s ∈ steps, s.1.1 < z.now) ∧ steps.length < h.k + 2) (errLine cfg.p h.e)
  | .groups c parts g => (parts.mapM fun q => from' q.1 (.groups q.2.1 q.2.2)).bind fun labels =>
      ok (z.clean cfg [c.a, c.b] ∧ labels.Nodup ∧ c.e < 2 ^ 60 ∧ c.n = (parts.map (·.2.1)).sum ∧ ∀ q ∈ parts, q.2.1 ≤ g * q.2.2) (errGroups g c.e)
  | .spots all => ok (∀ q ∈ all, z.clean cfg [q.1.a, q.1.b] ∧ (from' q.2.1 (.spots q.1.n q.2.2)).isSome)
      ((all.map fun q => errSpots q.1.n q.1.e q.2.2).foldr max 0)
  | .outside f x rows C => (made.lookup x).bind fun q => (match q.2.two with | .points => some 1 | .far _ => some 4 | _ => none).bind fun n : ℕ =>
      ok (z.clean cfg [f] ∧ C.johnson) (errOutside cfg.p (n * rows) C)
  | .pinned g f x rows C => ok (z.clean cfg [g, f] ∧ C.johnson ∧ (made.lookup x).any (·.2.two = .points)) (errOutside cfg.p rows C)
  | .sets pre all w => (all.mapM fun s => from' s.x .points).bind fun labels => ok (labels.Nodup ∧ ∀ s ∈ all, z.clean cfg (s.V :: s.c :: s.parts.map (·.1)))
      (volume pre * errSets cfg.p (all.map fun s => max s.parts.size ((s.top + 1) * 2 ^ w)).sum)
  | .rowSets pre all w => ok (z.clean cfg f.ids ∧ (all.map (·.2)).Nodup ∧ ∀ s ∈ all, s.2.1 = z.now ∧ 2 * (s.1.x + 1) ≤ counts.getD s.2.2 0)
      (volume pre * errSets cfg.p (all.map fun s => max s.1.parts.size ((s.1.top + 1) * 2 ^ w)).sum)
  | .mix _ _ O _ cnt k => ok (z.clean cfg f.ids ∧ k.1 = z.now ∧ O.code.johnson ∧ 2 * cnt ≤ counts.getD k.2 0) (errMix cfg.p cnt O.code)
  | .laps x m C done todo => done.head?.elim
      ((made.lookup x).bind fun q => (match q.2 with | .many g m' => if m' = m then some g else none | _ => none).bind fun g => ok (z.clean cfg f.ids.tail ∧ lapsFit C (todo.map Prod.fst)) (errReady cfg.p g m C (todo.map Prod.fst)))
      fun s => let before := C.after (done.tail.map (·.lap)); ok (z.clean cfg f.ids ∧ s.k.1 = z.now ∧ (∀ d ∈ done.tail, d.k.1 < z.now) ∧ s.lap.cnt ≤ counts.getD s.k.2 0 ∧ 2 ≤ m ∧ before.e ≤ C.e ∧
        .laps x m C done.tail ((s.lap, s.O.f) :: todo) ∈ z.lucky) (errLap cfg.p before s.lap)
  | .subsets y A B row col blocks u u' _ => (from' A (.bits [blocks, u, row])).bind fun l => (from' B (.bits [blocks, u', col])).bind fun l' =>
      ok (z.clean cfg [y] ∧ l ≠ l') (errSubsets blocks u u')
  | .diagonals y A B row col _ => (from' A (.lanes (row + 1))).bind fun l => (from' B (.lanes (col + 1))).bind fun l' => ok (z.clean cfg [y] ∧ l ≠ l') errDiagonals
  | .luck l => (l.watch cfg.p made).bind (ok (z.clean cfg l.old))
  | .charge a b => some (a / b)
  | _ => none
/-- Every term has a factor among these leaves. -/
def Claim.mute (q : List ℕ) (c : Claim) : Bool := c.terms.all (·.fs.any fun f => match f.1 with | .leaf i => i ∈ q | _ => false)
def most (l : List ℕ) : ℕ := l.foldr max 0
def Head.recoin (r : Name → Name) : Head → Head | .vec k => .vec (r k) | .pow k i => .pow (r k) i | .bit k b => .bit (r k) b | h => h
def Claim.warm (now : ℕ) (c : Claim) : List Term := c.terms.filter fun t => ∃ k ∈ names [t], now ≤ k.1
/-- b says a once more under other coins, but for terms on past coins. -/
def Claim.twin (now : ℕ) (a b : Claim) : Bool := let pairs := (names (b.warm now)).zip (names (a.warm now)); let r (k : Name) := if k.1 < now then k else (pairs.lookup k).getD k
  a.pending = [] ∧ b.pending = [] ∧ (∀ k ∈ names a.terms, k.1 = now → k ∉ names b.terms) ∧ a.warm now = (b.warm now).map fun t => ⟨t.coef, t.bound, t.fs.map fun f => (f.1.recoin r, f.2)⟩
/-- What n holders pay for these claims. One that is said twice errs with the square. -/
def charge (now n : ℕ) (cs : List Claim) : ℕ := n * most ((cs.filter fun a => !cs.any (a.twin now)).map (·.deg now)) + (n * most (cs.map (·.deg now)) ^ 2 + (2 ^ 127 - 1)) / 2 ^ 127
def charges (now : ℕ) (own : List Claim) : ℕ := charge now cfg.clients (own.filter (!·.mute cfg.mute.1)) + charge now cfg.unveils (own.filter (!·.mute cfg.mute.2))
/-- The degrees that a draw pays: each false claim's, and for each branch the shared claims' once and the others for each client and bit check at whom they don't vanish. -/
def State.degrees : ℕ := (z.live.map (·.deg z.now)).sum + (z.sides.map fun s =>
  most ((s.todo.claims.filter (·.shared cfg)).map (·.deg z.now)) + charges cfg z.now (s.todo.claims.filter fun c => c.deg z.now ≠ 0 ∧ ¬ c.shared cfg)).sum
def drawErr (counts : List ℕ) (made : List (ℕ × ℕ × Made)) (watch : List Fact) : ℚ≥0 := slack * z.degrees cfg / cfg.p + (watch.map fun f => (watchErr cfg z counts made f).getD 0).sum

def step : Move → Option State
  | .draw work counts made watch => if work ≤ 55 ∧ counts.sum ≤ 2 ^ 60 ∧ (made.map (·.1)).Nodup ∧ (∀ q ∈ made, q.1 ∉ z.ids ∧ q.2.2.fits (counts.getD q.2.1 0)) ∧
        (∀ f ∈ watch, (watchErr cfg z counts made f).isSome) ∧ ∀ c ∈ z.live ++ z.sides.flatMap (·.todo.claims), c.covered z.now counts
      then some { z with
        now := z.now + 1, fixed := (made.map fun q => (q.1, q.2.2.shape)) ++ z.fixed, shown := made.map (·.1) ++ z.shown
        known := z.known.add ⟨[], made.flatMap fun q => q.2.2.debts q.1⟩, sure := drawFacts made ++ z.sure, lucky := watch ++ z.lucky } else none
  | .send id shape => z.fix id shape true
  | .commit id n rows => if 0 < n ∧ n ≤ 2 ^ 35 ∧ 0 < rows then (z.fix id [n - 1, rows - 1] false).map fun z' => { z' with oracles := id :: z.oracles } else none
  | .query id f M s i r => if f ∈ z.oracles ∧ z.fixed.lookup f = some [i.top, r.top] ∧ M ∈ z.shown ∧ .oneHot M (s.top + 1) (i.top + 1) ∈ z.sure ∧ [s, i, r].Nodup
      then (z.fix id [s.top, r.top] true).map fun z' => { z' with known := z.known.add ⟨[picked id (leaf M [s, i]) f s i [r]], []⟩ } else none
  | .define id params body => if z.clean cfg (ids body) ∧ closedIn z.now params [] body ∧ params.Nodup
      then (z.fix id (tops params) (ids body ⊆ z.shown)).map fun z' => { z' with known := z.known.add ⟨[equal (leaf id params) body], []⟩ } else none
  | .ghost f => (ghostLeaf f).bind fun q => if z.clean cfg q.2.2 then (z.fix q.1 q.2.1 (f.told (· ⊆ z.shown)).isSome).map fun z' => { z' with sure := f :: z.sure } else none
  | .assert d P keep => z.onSide d fun s => some ⟨P.add s.todo, if keep then s.goals.map P.add else s.goals⟩
  | .pay d r => (r.apply cfg.book (z.sure ++ z.lucky)).bind fun q => z.onSide d fun s =>
      let rest := s.todo.without (q.2.add z.known); if q.1.sub (rest.add z.known) then some ⟨rest, s.goals⟩ else none
  | .claim d i x => z.onSide d fun s => (pull i s.todo.claims).bind fun q =>
      (x.apply z.now (z.known.claims ++ q.2) z.live q.1).map fun c => ⟨⟨c :: q.2, s.todo.debts⟩, s.goals⟩
  | .merge d i j k => z.onSide d fun s => (pull i s.todo.claims).bind fun a => (pull j a.2).bind fun b =>
      (merge z.now k a.1 b.1).map fun c => ⟨⟨c :: b.2, s.todo.debts⟩, s.goals⟩
  | .learn r => (r.apply cfg.book z.sure).bind fun q => if q.1.sub z.known ∧ z.clean cfg q.2.ids then some { z with known := q.2.add z.known } else none
  | .prove c why => if reduces z.now z.known.claims c why ∧ z.clean cfg (ids c.terms) then some { z with known := z.known.add ⟨[c], []⟩ } else none
  | .forget P => some { z with known := z.known.without P }
  | .born n => if 0 < n ∧ n < 2 ^ 127 then some { z with live := ⟨[], [⟨n, [], []⟩]⟩ :: z.live } else none
  | .live i x stay => (pull i z.live).bind fun q => let rest := if stay then z.live else q.2
      match x with
      | none => some { z with live := rest }
      | some x => (x.apply z.now z.known.claims z.live q.1).bind fun c => if z.clean cfg (ids c.terms) then some { z with live := c :: rest } else none
  | .choose b common => if b = [] then some { z with sides := z.sides.take 1 } else if b.length = z.sides.length ∧ z.sides ≠ [] ∧ b ⊆ z.ids ∧ ∀ s ∈ z.sides, common ⊆ s.todo.claims then some { z with sides := [⟨⟨
        ⟨[], ⟨-1, [], []⟩ :: b.map fun x => one (leaf x [])⟩ :: common ++ (b.zip z.sides).flatMap fun q =>
          (q.2.todo.claims.filter (· ∉ common)).map fun c => ⟨c.pending, c.terms.map (Term.times (leaf q.1 []) 1)⟩,
        (z.sides.flatMap (·.todo.debts)).dedup⟩, z.sides.flatMap (·.goals)⟩] } else none
  | .invert id x fs => if [equal (leaf x []) [⟨1, [], fs⟩], equal (leaf id []) [one (.power x, [num (cfg.p - 2)])]] ⊆ z.known.claims ∧ ∀ f ∈ fs, ∃ k ∈ f.1.names, k.1 < z.now
      then some { z with known := z.known.add ⟨[⟨[], [⟨1, [], leaf id [] :: fs⟩, ⟨-1, [], []⟩]⟩], []⟩, live := zero (leaf id []) :: z.live } else none
  | .trust d P => z.onSide d fun s => some ⟨P, s.goals⟩

def run (ms : List Move) (z : State) : Option State := ms.foldlM (step cfg) z
def State.checks : List Claim := z.sides.flatMap (·.todo.claims)
def State.goals : List Props := z.sides.flatMap (·.goals)
/-- One side is left, it owes nothing, and its claims read only what is shown and a client's own leaves. -/
def State.final : Prop := z.sides.length = 1 ∧ z.sides.flatMap (·.todo.debts) = [] ∧
  ∀ c ∈ z.checks, c.pending = [] ∧ (∀ k ∈ names c.terms, k.1 < z.now) ∧ KL.ids c.terms ⊆ z.shown ++ cfg.own
instance : Decidable (z.final cfg) := by unfold State.final; infer_instance
/-- The work and the error of each draw. -/
def tosses : List Move → State → List (ℕ × ℚ≥0)
  | [], _ => []
  | m :: ms, z => match step cfg z m with
    | none => []
    | some z' => (match m with | .draw work counts made watch => [(work, drawErr cfg z counts made watch)] | _ => []) ++ tosses ms z'

/-! ## The verifier -/

variable {p : ℕ} [Big p] (G : Ground p)
def readLeaf (shape : List ℕ) (bytes : Bytes) : List ℕ → ZMod p := clip shape fun l => (number ((bytes.drop (16 * flat shape l)).take 16) : ℕ)
/-- The bytes of an entry: leaves from 2 ^ 32 on hold words. -/
def width (id : ℕ) : ℕ := if id < 4294967296 then 16 else 8
def readAt (w : ℕ) (shape : List ℕ) (bytes : Bytes) : List ℕ → ZMod p := clip shape fun l => (number ((bytes.drop (w * flat shape l)).take w) : ℕ)
def oracleAt (w n rows : ℕ) (word : List Bytes) : List ℕ → ZMod p := clip [n - 1, rows - 1] fun l => readAt w [rows - 1] (word.getD (l.headD 0) []) l.tail
def writeLeaf (shape : List ℕ) (x : List ℕ → ZMod p) : Bytes := (box shape).flatMap fun l => littleEndian 16 (x l).val
def oracleLeaf (n rows : ℕ) (word : List Bytes) : List ℕ → ZMod p := clip [n - 1, rows - 1] fun l => readLeaf [rows - 1] (word.getD (l.headD 0) []) l.tail
def column (rows : ℕ) (f : List ℕ → ZMod p) (i : ℕ) : Bytes := writeLeaf [rows - 1] fun l => f (i :: l)
def placeOf (M : List ℕ → ZMod p) (n s : ℕ) : ℕ := ((List.range n).find? fun i => M [s, i] ≠ 0).getD 0
def placesOf (M : List ℕ → ZMod p) (t n : ℕ) : List ℕ := ((List.range t).map (placeOf M n)).dedup
def columnsLeaf (w : ℕ) (M : List ℕ → ZMod p) (t n rows : ℕ) (found : List Bytes) : List ℕ → ZMod p := clip [t - 1, rows - 1] fun l =>
  readAt w [rows - 1] (found.getD ((placesOf M t n).idxOf (placeOf M n (l.headD 0))) []) l.tail
def make (raw : Raw) (made : List (ℕ × ℕ × Made)) (σ : Leaves (ZMod p)) : Leaves (ZMod p) := fun i =>
  (made.lookup i).elim (σ i) fun q => q.2.val G.gen (raw q.1)
def Claim.check (σ : Leaves (ZMod p)) (ρ : Coins (ZMod p)) (c : Claim) : Bool :=
  let free := (c.terms.flatMap Term.free).dedup; (box (tops free)).all fun l => sumT σ (envAt free l) c.terms ρ = 0

/-- The verifier of a schedule. It holds the shown leaves and the coins. -/
noncomputable def verifier {α : Type} (out : Leaves (ZMod p) → Coins (ZMod p) → α) : List Move → State → Leaves (ZMod p) → Coins (ZMod p) → Iop.Verifier ℕ α
  | [], z, σ, ρ => if z.final cfg ∧ (z.checks.filter (·.shared cfg)).all (·.check σ ρ) then .accept (out σ ρ) else .reject
  | m :: ms, z, σ, ρ => match step cfg z m with
    | none => .reject
    | some z' => match m with
      | .draw _ counts made _ => .toss counts.sum fun coins =>
          verifier out ms z' (make G (rawOf counts coins) made σ) (drawAt ρ z.now (coinsOf p (rawOf counts coins)))
      | .send id shape => .message (width id * volume shape) fun bytes => verifier out ms z' (update σ id (readAt (width id) shape bytes)) ρ
      | .commit id n rows => .oracle id ⟨n, width id * rows⟩ (verifier out ms z' σ ρ)
      | .query id f M s i r => .query [f] (placesOf (σ M) (s.top + 1) (i.top + 1)) fun found =>
          verifier out ms z' (update σ id (columnsLeaf (width f) (σ M) (s.top + 1) (i.top + 1) (r.top + 1) (found.headD []))) ρ
      | .define id params body => verifier out ms z' (if ids body ⊆ z.shown then update σ id (bodyVal σ ρ params [] body) else σ) ρ
      | .ghost f => verifier out ms z' ((f.told (· ⊆ z.shown)).elim σ fun q => update σ q.1 (q.2.val σ)) ρ
      | _ => verifier out ms z' σ ρ

/-- **The one premise on coins**: check matrices have their distance but for the listed chance. -/
def Certified (certs : List Cert) : Prop := ∀ c ∈ certs,
  Pr [c.count] (fun raw => ¬ partF ((Made.matrix c.kind [c.n - 1, c.m - 1] c.bound).val G.gen (raw 0)) c.n c.m c.hashed c.d) ≤ up c.err

/-! ## What the moves that aren't messages or coins do to all leaves, seen or not -/

noncomputable def ghostVal (σ : Leaves (ZMod p)) : Fact → List ℕ → ZMod p
  | .isRef t => t.ref σ | .isNear _ n => n.val σ | .isValue _ O => valueF G.pt (σ O.f) (σ O.ans) (σ O.z) O.rows O.code
  | .isBinary _ a shape w => binaryF (σ a) shape w | .is _ g => g.val σ | .forced _ P inner out shape => clip shape (P.world G σ inner out) | _ => 0
noncomputable def act (σ : Leaves (ZMod p)) (ρ : Coins (ZMod p)) : Move → Leaves (ZMod p)
  | .query id f M s i r => update σ id (clip [s.top, r.top] fun l => σ f (placeOf (σ M) (i.top + 1) (l.headD 0) :: l.tail))
  | .define id params body => update σ id (bodyVal σ ρ params [] body)
  | .ghost f => (ghostLeaf f).elim σ fun q => update σ q.1 (ghostVal G σ f)
  | _ => σ
/-- The leaves with those of a client. -/
def withOwn (σ mine : Leaves (ZMod p)) : Leaves (ZMod p) := fun i => if i ∈ cfg.own then mine i else σ i
/-- The holders of own leaves: clients and bit checks. -/
def Holders (all : List (Leaves (ZMod p))) : Prop := ∃ A B, all = A ++ B ∧ A.length ≤ cfg.clients ∧ B.length ≤ cfg.unveils ∧
  (∀ mine ∈ A, ∀ i ∈ cfg.mute.1, i ∈ cfg.own ∧ mine i = 0) ∧ ∀ mine ∈ B, ∀ i ∈ cfg.mute.2, i ∈ cfg.own ∧ mine i = 0

end KL
