-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Star.lean: several services on one hash function whose commitments are tied to common roots; what hiding asks; the parts of the simulator. -/
import KL.RideLinkTop
import ThirdParty.Mathlib.Each
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
variable {n : ℕ} (I : Interface) (M : Fin n → Type)
abbrev Interface.moded (Mode : Type) : Interface := { I with Mode }
/-- A mode names its service. All commitments are among the published files. -/
abbrev Interface.all : Interface := { I with Mode := Σ i, M i, Published := Fin n → Commitment × I.Published }
variable {I M}
/-- **Several services as one.** All start at the start; a part is asked by the number of the batch among all. -/
def Service.all (s : ∀ i, Service (I.moded (M i))) : Service (I.all M) where
  State := (∀ i, (s i).State) × List (Fin n)
  start := (RandomizedOracleAlgorithm.each fun i => (s i).start).bind fun a => .done (default, fun i => ((a i).1, (a i).2.1), fun i => (a i).2.2, [])
  batch σ mode requests := ((s mode.1).batch (σ.1 _) mode.2 requests).bind fun y => .done (y.1, y.2.1, Function.update σ.1 _ y.2.2, σ.2 ++ [mode.1])
  part σ turn ask := σ.2[turn]?.elim (.done (none, σ)) fun i => ((s i).part (σ.1 i) ((σ.2.take turn).count i) ask).bind fun y => .done (y.1, Function.update σ.1 i y.2, σ.2)
/-- Each service admits its batches; batches, queries and asks count over all. -/
def Limits.all (admits : ∀ i, M i → List ClientRequest → Prop) (batches queries parts : ℕ) : Limits (Σ i, M i) := ⟨fun mode => admits mode.1 mode.2, batches, queries, parts⟩
def leakOfAll {A : Type} (leak : ∀ i, Batch (M i) → A) (batch : Batch (Σ i, M i)) : A := leak batch.mode.1 ⟨batch.mode.2, batch.members⟩
end VerifiableInference
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Counted
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm

/-! ## Services, roots, bonds -/
/-- The honest side of one service with links. -/
structure Node (Report : Type) where
  T : ServiceTypes
  (Safeguard Verdict Secrets : Type)
  Tape : T.Mode → Type
  protocol : T.Mode → Protocol T.Weights Safeguard Verdict
  honest : Honest protocol Secrets Tape Report
  later : LinkStrategies protocol Secrets Tape
  budget : LinkBudget
  told : Secrets → VerifiableInference.Batch T.Mode → BatchLeak Report
  admits : T.Mode → List ClientRequest → Prop
/-- What a bond reads of a commitment: the bytes that fix it, index and values, and the tree of the copy. -/
structure Side where
  statement : Bytes
  data : Bytes × Bytes
  tree : Tree
  deriving Inhabited
def sideOf {N : Type} (a : Release N) : DA Side := do pure ⟨← a.statement 1, a.data 1, ((a.trees 1).head?.map (·.2)).getD default⟩
/-- Openings at these lists of places only. -/
def Side.cut (s : Side) (lists : List (List ℕ)) : Side := { s with tree := ⟨[], fun l => if l ∈ lists then s.tree.opening l else []⟩ }
namespace Node
variable {Report : Type} (A : Node Report)
abbrev first := A.protocol A.honest.first
def service (x : A.Secrets) : Service (Ride.Linked A.T.Mode Report) := (A.honest.linkingService A.later x).within A.budget
def leak (x : A.Secrets) := leakWithLinks fun b => PMF.pure (A.told x b)
def takes : Option A.T.Mode → List ClientRequest → Prop := fun move requests => move.elim (requests = []) (A.admits · requests)
/-- The string and the first copies. -/
def sides (x : A.Secrets) (r : A.T.Randomness) : DA (List Bytes × (Bool → Side)) := do
  let both ← released A.honest x r
  let a ← sideOf both.1
  let b ← sideOf both.2
  pure (← drawString A.first.randomString, fun second => bif second then b else a)
end Node
/-- A root: a commitment alone, without a string. -/
structure Stock where
  (Name Secret Root Drawn : Type)
  [names : DecidableEq Name]
  part : Committed Name Secret
  draw : RA Drawn
  (trees leaves : ℕ)
  committer : Root → Drawn → part.Prover
  blank : Root
attribute [instance] Stock.names
/-- The ID and two files. -/
abbrev Posted : Type := Commitment × Bytes × Bytes
def Stock.release (K : Stock) (y : K.Root) (d : K.Drawn × Salts) : DA (Posted × Side) := do
  let a ← K.part.salted.release [] ((K.committer y d.1).salted d.2)
  pure ((a.commitment, a.weightsFile, a.namesFile 1), ← sideOf a)
def Stock.make (K : Stock) (y : K.Root) : RA (K.Drawn × Posted × Side) := (withSalts K.draw K.trees K.leaves 32).bind fun d => (K.release y d).asExperimentStep.bind fun a => .done (d.1, a)
/-- A batch of one slot on two copies. Data is all that its prover knows beside its tape. -/
structure Bond where
  (Name Data Tape Outcome : Type)
  [names : DecidableEq Name]
  [finite : Fintype Tape]
  [tapes : Nonempty Tape]
  [data : Nonempty Data]
  /-- The root stands first, beside the second copy of the service; else second, beside the first. -/
  front : Bool
  copy : Bool → Name × TreeShape
  configuration : Bytes
  label : String
  (head text : Bytes)
  (trees leaves : ℕ)
  masks : Data → Tape → Bytes × Bytes × Bytes
  attempts : Data → Tape → List Bytes → Bytes × Bytes → Bytes × Bytes → Attempts Name Outcome
  /-- The contents of both copies, and the lists of places at which a kept attempt may open them. -/
  word : Data → List Bytes → Bool → ℕ → Bytes
  asked : Tosses → Bool → List (List ℕ)
attribute [instance] Bond.names Bond.finite Bond.tapes Bond.data
namespace Bond
variable (B : Bond)
def own : RA (B.Tape × Salts) := withSalts (CodeToy.uniform B.Tape) B.trees B.leaves 40
def order {α : Type} (root : α) (node : Bool → α) (second : Bool) : α := if second = B.front then node second else root
variable (D : B.Data) (o : B.Tape × Salts) (s : List Bytes) (side : Bool → Side)
def seat : Seat := let m := B.masks D o.1; ⟨[], [], o.2 (0, 0, 0), m.1, o.2 (0, 0, 1), m.2.1, o.2 (1, 0, 0), m.2.2, o.2 (1, 0, 1)⟩
def tries : Attempts B.Name B.Outcome := (B.attempts D o.1 s (side false).data (side true).data).salted o.2
def stated (slot options : Bytes) : Bytes := B.configuration ++ ((side false).statement ++ options ++ slot ++ zeros ++ (side true).statement)
/-- **The files**: proof, receipt, report. -/
def make : DA (List Bytes) := do
  let (slot, client, report) ← sealing B.head B.text (B.seat D o)
  let (options, proof, _) ← (B.tries D o s side).write true B.label (B.stated side slot) [((B.copy false).1, (side false).tree), ((B.copy true).1, (side true).tree)]
  pure [options ++ slot ++ zeros ++ proof, client, report]
end Bond
/-- Services, roots, and bonds that each tie a copy of a service to a root. -/
structure _root_.FlashProve.Compiler.Star (Report : Type) where
  (n m k : ℕ)
  node : Fin n → Node Report
  stock : Fin m → Stock
  bond : Fin k → Bond
  nodeOf : Fin k → Fin n
  stockOf : Fin k → Fin m
variable {Report : Type} (S : Star Report)
structure Secrets where
  x : ∀ i, (S.node i).Secrets
  y : ∀ j, (S.stock j).Root
  data : ∀ e, (S.node (S.nodeOf e)).T.Randomness → (S.stock (S.stockOf e)).Drawn → (S.bond e).Data
abbrev Files : Type := (Fin S.m → Posted) × (Fin S.k → List Bytes)
abbrev nodes {n} (node : Fin n → Node Report) : Interface := (Ride.Linked Unit Report).all fun i => Option (node i).T.Mode
def files (z : S.Secrets) (r : ∀ i, (S.node i).T.Randomness) : RA S.Files :=
  (each fun i => ((S.node i).sides (z.x i) (r i)).asExperimentStep).bind fun sides => (each fun j => (S.stock j).make (z.y j)).bind fun roots =>
  (each fun e => let B := S.bond e; let a := sides (S.nodeOf e); let b := roots (S.stockOf e)
    B.own.bind fun o => (B.make (z.data e (r _) b.1) o a.1 (B.order b.2.2 a.2)).asExperimentStep).bind fun made => .done (fun j => (roots j).2.1, made)
def together {n} (node : Fin n → Node Report) (x : ∀ i, (node i).Secrets) : Service (nodes node) := Service.all (I := Ride.Linked Unit Report) fun i => (node i).service (x i)
/-- **The services, with roots and bonds at the start.** -/
def service (z : S.Secrets) : Service ((nodes S.node).also S.Files) := (together S.node z.x).also fun σ => S.files z fun i => (σ.1 i).2.2.1

/-! ## A bond at coins and states that are fixed ahead -/
/-- A move with its bytes. An answer holds openings of the prover's own trees, and names those of the two copies. -/
inductive Step
  | message (bytes : Bytes)
  | root (bytes : Bytes)
  | coins (count : ℕ)
  | draw (cells : List Cell)
  | answer (parts : List (Bytes ⊕ Bool × List ℕ)) (marked : Bool)
  | work (bits : ℕ)
def values (τ : Tosses) (k count : ℕ) : List Bytes := (List.range count).map fun i => digestBytes (τ k i)
/-- The moves along given coins, from toss number k on. Only trees are hashed. -/
def steps {N α : Type} [DecidableEq N] (τ : Tosses) (a b : N) : Strategy N α → ℕ → List (N × Tree) → DA (List Step)
  | .done _, _, _ => pure []
  | .message bytes next, k, trees => do pure (.message bytes :: (← steps τ a b next k trees))
  | .oracle name shape leaves next, k, trees => do
    let tree ← shape.build leaves
    pure (.root tree.root :: (← steps τ a b next k ((name, tree) :: trees)))
  | .coins count next, k, trees => do pure (.coins count :: (← steps τ a b (next (values τ k count)) (k + 1) trees))
  | .draw cells next, k, trees => do pure (.draw cells :: (← steps τ a b (next (values τ k cells.length)) (k + 1) trees))
  | .answer names places marked next, k, trees => do
    pure (.answer (names.filterMap fun name => (trees.lookup name).elim (if name = a then some (.inr (false, places)) else if name = b then some (.inr (true, places)) else none)
      fun tree => some (.inl (tree.opening places))) marked :: (← steps τ a b next k trees))
  | .work bits next, k, trees => do pure (.work bits :: (← steps τ a b (next true) k trees))
/-- Options, seat and moves. -/
abbrev Inner : Type := Bytes × Seat × List Step
namespace Bond
variable (B : Bond) (τ : Tosses) (s : List Bytes) (side : Bool → Side) (D : B.Data)
def inner (o : B.Tape × Salts) : DA Inner := do
  pure ((B.tries D o s side false).1, B.seat D o, ← steps τ (B.copy false).1 (B.copy true).1 (B.tries D o s side false).2 0 [])
def play (t : B.Tape) := (B.attempts D t s (side false).data (side true).data false).2.play τ ([false, true].map fun c => ((B.copy c).1, (B.copy c).2, fun place => ([], B.word D s c place))) [] []
def Kept (t : B.Tape) : Prop := (B.play τ s side D t).result.2
def view (t : B.Tape) := ((B.attempts D t s (side false).data (side true).data false).1, (B.play τ s side D t).moves, B.masks D t)
/-- The lists, and each place alone. -/
def lists (c : Bool) : List (List ℕ) := B.asked τ c ++ (B.asked τ c).flatten.map ([·])
def seen (c : Bool) (place : ℕ) : Bytes := if place ∈ (B.asked τ c).flatten then B.word D s c place else []
/-- The data fit what the sides show. -/
def Fits : Prop := ∀ c, ∀ place ∈ (B.asked τ c).flatten, B.word D s c place = (((side c).tree.opening [place]).drop 32).take (B.copy c).2.leafLength
def lost : ℕ := (Finset.univ.filter fun t => ¬ B.Kept τ s side D t).card
/-- Data that fit, at which the fewest tapes are lost. -/
def pick : B.Data := Classical.epsilon fun D => B.Fits τ s side D ∧ ∀ D', B.Fits τ s side D' → B.lost τ s side D ≤ B.lost τ s side D'
end Bond

/-- The first program lies under the second, but for ε, between any programs with q queries in all. -/
def Under {Z α : Type} (q : ℕ) (ε : ℝ≥0∞) (a b : Z → RA α) : Prop := ∀ {W V : Type} (pre : RA W) (z : W → Z) (k : W → α → RA V) (p p' : ℕ), p + p' ≤ q → pre.QueryBound p → (∀ w x, (k w x).QueryBound p') →
  ∀ E, Prob (pre.bind fun w => (a (z w)).bind (k w)) E ≤ Prob (pre.bind fun w => (b (z w)).bind (k w)) E + ε
def Stock.shown (K : Stock) (y : K.Root) (lists : List (List ℕ)) : RA (Posted × Side) := (K.make y).bind fun a => .done (a.2.1, a.2.2.cut lists)
/-- String, sides, two data, and a matching of tapes. -/
abbrev Bond.Two (B : Bond) : Type := List Bytes × (Bool → Side) × B.Data × B.Data × Equiv.Perm B.Tape
def Bond.Agree (B : Bond) (τ : Tosses) (z : B.Two) (t : B.Tape) : Prop := let ⟨s, side, D, D', π⟩ := z; B.Kept τ s side D t ∧ B.Kept τ s side D' (π t) ∧ B.view τ s side D t = B.view τ s side D' (π t)
/-- The moves at the first or the other data, where both give one view. -/
def Bond.thin (B : Bond) (τ : Tosses) (other : Bool) (z : B.Two) : RA (Option Inner) := B.own.bind fun o => if B.Agree τ z o.1 then
  (bif other then B.inner τ z.1 z.2.1 z.2.2.2.1 (z.2.2.2.2 o.1, o.2) else B.inner τ z.1 z.2.1 z.2.2.1 o).asExperimentStep.bind fun a => .done (some a) else .done none

/-! ## What is asked -/
/-- The first inputs of a commitment's proofs. -/
def Begins {N A : Type} (part : Committed N A) (y : BitString) : Prop := ∃ d, y = chainInput zeros part.label (part.configuration ++ d) ∨ d.length = 32 ∧ y = chainInput zeros part.sampleLabel (d ++ part.sampleFrame)
def Plain {N A : Type} (part : Committed N A) : Prop := part.anchor.2.rule.saltLength ≠ 0 ∧ part.copy.2.rule.saltLength ≠ 0 ∧ part.publicFiles = [] ∧ part.copies = 1
def Node.Begins (A : Node Report) (y : BitString) : Prop := ∃ m, (∃ d, y = chainInput zeros (A.protocol m).label ((A.protocol m).configuration ++ d)) ∨
  ∃ p ∈ [A.protocol m, A.later.after m], Star.Begins p.model y ∨ ∃ part ∈ p.safeguard, Star.Begins part y
structure Node.Good (A : Node Report) (bounds : HidingBounds) (sizes : ProverSizes) (opens asks : ℕ) where
  hides : A.honest.Hides (fun x b => PMF.pure (A.told x b)) A.admits bounds
  form : A.honest.Form A.admits sizes
  hidesLinks : A.honest.HidesLinks A.later hides A.budget.links opens
  formLinks : A.honest.FormLinks A.later A.budget.links A.admits sizes
  room : A.budget.links * opens ≤ bounds.spare
  plain : ∀ m, Plain (A.protocol m).model ∧ ∃ part ∈ (A.protocol m).safeguard, Plain part ∧ part.copy.1 ≠ (A.protocol m).model.copy.1
  draw : A.later.draw.QueryBound 0
  even : ∀ m x r, (∀ s a b second, ((A.honest.committers m x r).model.attempts s a b second).2.EvenLeaves) ∧ (∀ part e s a b second, (((A.honest.committers m x r).safeguard part e).attempts s a b second).2.EvenLeaves) ∧
    ∀ t texts s a b second, ((A.honest.strategy m x r t texts).attempts s a b second).2.EvenLeaves
  evenLater : ∀ m x r n fresh, (∀ s a b second, ((A.later.provers m x r n fresh).1.attempts s a b second).2.EvenLeaves ∧ ((A.later.provers m x r n fresh).2.attempts s a b second).2.EvenLeaves) ∧
    ∀ t texts s a b second, ((A.later.strategy m x r fresh t texts).attempts s a b second).2.EvenLeaves
  turn : A.first.randomString.length ≤ asks ∧ ∀ x r, (Few (released A.honest x r) asks Any ∧ Few (A.sides x r) asks Any) ∧ ∀ m t texts names, Few (A.honest.prove m x r t texts names) asks Any
  turnLater : ∀ x r n fresh, Few ((A.honest.afterLink A.later n fresh).release A.honest.first x r) asks Any ∧ ∀ m t texts names, Few ((A.honest.afterLink A.later n fresh).prove m x r t texts names) asks Any
  /-- Salts are fresh at every randomness of the commitments and links, and those of the first copies have 32 bytes. -/
  seats : ∀ m x r fresh texts length replace, Protocol.Prover.Resalts length replace → FreshIn (lawOf (A.honest.seededTape m)) (A.later.strategy m x r fresh · texts) length replace
  long : ∀ x s coins, ∀ r ∈ (lawOf A.honest.sample).support, ∀ held ∈ A.honest.held A.honest.first x s coins r, ∀ place, ((held.copy 1).2.2 place).1.length = 32
structure Stock.Good (K : Stock) (room : ℕ) (abort : ℝ≥0∞) (sizes : ProverSizes) where
  draw : K.draw.QueryBound 0
  plain : Plain K.part
  table : 2 ≤ K.trees ∧ 2 ≤ K.leaves ∧ K.part.anchor.2.leaves ≤ K.leaves ∧ K.part.copy.2.leaves ≤ K.leaves
  small : ∀ y d c, let held := (K.committer y d).held [] c
    held.attempts.Small [held.anchor, held.sealed] sizes ∧ Salted held.anchor ∧ Salted held.sealed ∧ Salted (held.copy 1) ∧ ∃ shapes, FitTable shapes K.trees K.leaves ∧ (held.attempts false).2.Sends shapes
  even : ∀ y d a b second, ((K.committer y d).attempts [] a b second).2.EvenLeaves
  asks : ∀ y d σ, Few (K.part.salted.release [] ((K.committer y d).salted σ)) sizes.start Any ∧ Few (K.release y (d, σ)) (sizes.start + 2) Any
  offline : SetupCoins → PMF (Offline K.Name)
  hides : ∀ y c (places : Finset ℕ), places.card ≤ room → let held d := (K.committer y d).held [] c
    Dominated (lawOf K.draw) (fun d => ((held d).play c.tosses).result.2) (fun d => ((held d).offline c.tosses).at (Rider.only places)) ((offline c).map (·.at (Rider.only places)))
  salted : ∀ y d c position, (((K.committer y d).held [] c).play c.tosses).part position = none
  drops : ∀ y c, ∑' d, lawOf K.draw d * (((K.committer y d).held [] c).attempts false).2.dropped ≤ abort
structure Bond.Good (B : Bond) (guess : ℝ≥0∞) (moves asks : ℕ) where
  copies : (B.copy false).1 ≠ (B.copy true).1 ∧ (∀ c, (B.copy c).2.rule.saltLength ≠ 0) ∧ 2 ≤ B.trees ∧ 2 ≤ B.leaves
  label : Fit B.label ∧ B.label ∉ innerLabels
  neat : ∃ shapes, FitTable shapes B.trees B.leaves ∧ ∀ D t s a b, Neat (B.attempts D t s a b false).2 none [B.copy false, B.copy true] shapes moves asks
  within : ∀ τ c, ∀ place ∈ (B.asked τ c).flatten, place < (B.copy c).2.leaves
  /-- A kept attempt opens the copies at the lists, and its proofs of work have at most 32 bits. -/
  opened : ∀ τ s side D t, B.Kept τ s side D t → ∀ move ∈ (B.play τ s side D t).moves, match move with
    | .answer names places _ _ => ∀ c, (B.copy c).1 ∈ names → places ∈ B.asked τ c
    | .work bits => bits ≤ 32
    | _ => True
  online : Tosses → List Bytes → Bytes × Bytes → Bytes × Bytes → (Bool → ℕ → Bytes) → PMF (Bytes × List (Move B.Name) × Bytes × Bytes × Bytes)
  hides : ∀ τ s side D, Dominated (PMF.uniformOfFintype B.Tape) (B.Kept τ s side D) (B.view τ s side D) (online τ s (side false).data (side true).data (B.seen τ s D)) ∧
    Unguessable (PMF.uniformOfFintype B.Tape) (B.Kept τ s side D) (B.view τ s side D) (fun t => (B.play τ s side D t).part) (fun t => (B.play τ s side D t).Opens) guess
def Bond.Begins (B : Bond) (y : BitString) : Prop := ∃ d, y = chainInput zeros B.label (B.configuration ++ d)
/-- All lists at which the bonds open a copy of a service, or a root. -/
def atNode (τ : Fin S.k → Tosses) (i : Fin S.n) (c : Bool) : List (List ℕ) := (List.finRange S.k).flatMap fun e => if S.nodeOf e = i ∧ (S.bond e).front = c then (S.bond e).lists (τ e) c else []
def atStock (τ : Fin S.k → Tosses) (j : Fin S.m) : List (List ℕ) := (List.finRange S.k).flatMap fun e => if S.stockOf e = j then (S.bond e).lists (τ e) (!(S.bond e).front) else []
def Node.shape (A : Node Report) (c : Bool) : TreeShape := bif c then A.first.safeguard.elim A.first.model.copy.2 (·.copy.2) else A.first.model.copy.2
/-- The premises that don't name the secrets. -/
structure Good (bounds : Fin S.n → HidingBounds) (sizes : Fin S.n → ProverSizes) (opens : Fin S.n → ℕ) (room : Fin S.m → ℕ) (abort guess : ℝ≥0∞) (once : ProverSizes) (moves asks : ℕ) where
  node : ∀ i, (S.node i).Good (bounds i) (sizes i) (opens i) asks
  stock : ∀ j, (S.stock j).Good (room j) abort once
  bond : ∀ e, (S.bond e).Good guess moves asks
  shapes : ∀ e c, ((S.bond e).copy c).2 = (S.bond e).order (S.stock (S.stockOf e)).part.copy.2 (S.node (S.nodeOf e)).shape c
  few : ∀ τ, (∀ i c, (S.atNode τ i c).flatten.toFinset.card ≤ (bounds i).opens) ∧ ∀ j, (S.atStock τ j).flatten.toFinset.card ≤ room j
  apart : ∀ e y, (S.bond e).Begins y → (∀ i, ¬ (S.node i).Begins y) ∧ ∀ j, ¬ Begins (S.stock j).part y
/-- After any release the data fit the copies, and first attempts are seldom dropped. -/
def Ready (z : S.Secrets) (abort : ℝ≥0∞) : Prop := ∀ e h, ∀ r ∈ (lawOf (S.node (S.nodeOf e)).honest.sample).support, ∀ b ∈ (((S.stock (S.stockOf e)).make (z.y _)).run h).support,
    let B := S.bond e; let a := ((S.node (S.nodeOf e)).sides (z.x _) r).evaluate h; let side := B.order b.2.2 a.2; let D := z.data e r b.1
    (∀ τ, B.Fits τ a.1 side D) ∧ ∑' t, PMF.uniformOfFintype B.Tape t * (B.attempts D t a.1 (side false).data (side true).data false).2.dropped ≤ abort
structure Honestly (z : S.Secrets) (abort : ℝ≥0∞) : Prop where
  valid : ∀ i, (S.node i).honest.Valid (z.x i)
  ready : S.Ready z abort
end FlashProve.Compiler.Star
