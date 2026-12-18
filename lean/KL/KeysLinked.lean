-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysLinked.lean: KL/Keys with links: a turn renews all copies at once. Definitions. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.KeysVeil
import KL.KeysToy
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {V Report : Type}
/-- A fresh draw renews the copy; the link ties it to the anchor. -/
structure Store.Renewal (A : Store) where
  link : LinkProof ℕ
  renew : A.Drawn → A.Drawn → A.Drawn
  attempts : A.Root → A.Drawn → Bytes → Bytes → Attempts ℕ (Bytes × (ℕ → Bytes))
namespace Store.Renewal
variable {A : Store} (R : A.Renewal) (trees leaves : ℕ)
/-- The commitment with the link in the place of its first proof. -/
abbrev store : Store := ⟨A.Secret, A.Root, A.Drawn × A.Drawn, A.part.via R.link, A.draw.bind fun d => A.draw.bind fun f => .done (d, f),
  fun x d => (A.committer x d.1).via R.link (some ⟨fun _ => (A.committer x (R.renew d.1 d.2)).copy [], fun _ => R.attempts x (R.renew d.1 d.2)⟩), A.blank, fun x d => A.Fit x (R.renew d.1 d.2)⟩
def relinked (x : A.Root) (a : A.Made) (f : A.Drawn × Salts) : DA A.Made := let σ := KL.mergeSalts a.1.2 f.2
  do pure ((R.renew a.1.1 f.1, σ), ← R.store.release x ((a.1.1, f.1), σ))
def relink (x : A.Root) (a : A.Made) : RA A.Made := (withSalts A.draw trees leaves 32).bind fun f => (R.relinked x a f).asExperimentStep
/-- As Honest.HidesLinks, for one commitment. -/
structure Good (room spare opens : ℕ) (abort : ℝ≥0∞) (once : ProverSizes) where
  first : A.Good trees leaves room abort once
  later : R.store.Good trees leaves room abort once
  offline : SetupCoins → PMF (Offline ℕ)
  hides : ∀ y c (places : ℕ → Finset ℕ), (∀ n, (places n).card ≤ if n = 0 then spare else room) → let held d := (A.committer y d).held [] c
    Dominated (lawOf A.draw) (fun d => ((held d).play c.tosses).result.2) (fun d => ((held d).offline c.tosses).at places) ((offline c).map (·.at places))
  places : SetupCoins → Finset ℕ
  few : ∀ c, (places c).card ≤ opens
  law : SetupCoins → Offline ℕ → PMF (Offline ℕ)
  ties : ∀ y d setup c (shown : Finset ℕ), d ∈ (lawOf A.draw).support → (((A.committer y d).held [] setup).play setup.tosses).result.2 → c.root = setup.root → c.point = setup.point → shown.card ≤ room →
    let held f := (R.store.committer y (d, f)).held [] c
    Dominated (lawOf A.draw) (fun f => ((held f).play c.tosses).result.2) (fun f => ((held f).offline c.tosses).at (Rider.only shown))
      ((law c ((((A.committer y d).held [] setup).offline setup.tosses).at fun n => if n = 0 then places c else ∅)).map (·.at (Rider.only shown)))
end Store.Renewal
/-- It holds a copy with index and values that fit, as a release or a link leaves them at this hash function. -/
def Store.Holds (A : Store) (h : Hash) (y : A.Root) (a : A.Made) : Prop := A.Fit y a.1.1 (a.2.data 1) ∧ dataIn A.part.indexLength (posted a.2) = a.2.data 1 ∧ (∀ i, (a.1.2 i).length = 32) ∧
  a.2.trees 1 = [(A.part.copy.1, (A.part.copy.2.build (A.part.copy.2.salted ((A.committer y a.1.1).copy [] 1) (a.1.2 ⟨1, 1, ·⟩))).evaluate h)]

/-! ## Turns within a budget -/
section
variable {I : Interface} {Y F : Type} (c : Star.Layer I) (put : Y → c.State → c.State) (shown : Y → F) (budget : LinkBudget) (link : Y → ℕ → RA Y)
/-- A turn is a batch, a link, or refused. Links are made from what the start made. -/
def renewing : Star.Layer (I.withLinks F) where
  State := List Served × Y × c.State
  laid σ := c.laid σ.2.2
  batch σ b := if budget.Allows σ.1 b.mode then match b.mode with
      | some m => (c.batch σ.2.2 ⟨m, b.members⟩).bind fun u => .done ((b.mode, some (.inl u.1.2.1), u.1.2.2.map (Prod.map id some)), σ.1 ++ [.batch], σ.2.1, u.2)
      | none => (link σ.2.1 (σ.1.count .link + 1)).bind fun y => .done ((b.mode, some (.inr (shown y)), b.corrupted.map (·, none)), σ.1 ++ [.link], σ.2.1, put y σ.2.2)
    else .done ((b.mode, none, b.corrupted.map (·, none)), σ.1 ++ [.refused], σ.2)
  part σ t a := (batchAt σ.1 t).elim (.done (none, σ)) fun i => (c.part σ.2.2 i a).bind fun u => .done (u.1, σ.1, σ.2.1, u.2)
def renewed (first : RA Y) (begin : Y → Commitment × I.Published × c.State) : World RA (I.withLinks F) :=
  (renewing c put shown budget link).world (first.bind fun y => .done ((begin y).1, (begin y).2.1, [], y, (begin y).2.2))
end
variable (K : Keys V Report)
structure Links where
  model : K.model.Renewal
  guard : ∀ k, (K.guard k).Renewal
abbrev Files : Type := Posted × (Fin K.n → Posted)
abbrev linked : Interface := K.face.withLinks K.Files
variable {K} (R : K.Links) (budget : LinkBudget)
def Links.relink (x : K.Secrets) (y : K.Kept) : RA K.Kept :=
  (R.model.relink K.trees K.leaves x.1 y.2.1).bind fun a => (each fun k => (R.guard k).relink K.trees K.leaves (x.2 k) (y.2.2 k)).bind fun b => .done (y.1, a, b)
/-- **The service with links.** -/
def Links.linking (x : K.Secrets) : LinkingService K.face K.Files where
  State := K.Kept × (K.service x).State
  start := (K.begin x).bind fun y => .done (y.shown.1, y.shown.2, y, y, [])
  batch σ m requests := ((K.service x).batch σ.2 m requests).bind fun u => .done (u.1, u.2.1, σ.1, u.2.2)
  part σ t a := ((K.service x).part σ.2 t a).bind fun u => .done (u.1, σ.1, u.2)
  link σ _ := (R.relink x σ.1).bind fun y => .done (y.shown.2, σ.1, y, σ.2.2)
abbrev Links.service (x : K.Secrets) : Service K.linked := (R.linking x).within budget
/-- **The simulator's program with links**, at the secrets z. -/
def Links.program (z : K.Secrets) : Program K.linked (Option (List Bool × List ℕ)) (Option (List Report)) where
  State := List Served × K.Kept × (K.program z).State
  laid σ := σ.2.2.2.1
  start := (K.begin z).bind fun y => .done (y.shown.1, y.shown.2, [], y, y, fun _ => none, [])
  batch σ move requests told := if budget.Allows σ.1 move then match move, told with
      | some m, some told => ((K.program z).batch σ.2.2 m requests told).bind fun u => .done (some (.inl u.1), fun i => some (u.2.1 i), σ.1 ++ [.batch], σ.2.1, u.2.2)
      | _, _ => (R.relink z σ.2.1).bind fun y => .done (some (.inr y.shown.2), fun _ => none, σ.1 ++ [.link], σ.2.1, y, σ.2.2.2)
    else .done (none, fun _ => none, σ.1 ++ [.refused], σ.2)
  part σ t a told := match batchAt σ.1 t, told with
    | some i, some told => ((K.program z).part σ.2.2 i a told).bind fun u => .done (u.1, σ.1, σ.2.1, u.2)
    | _, _ => .done (none, σ)
abbrev Links.simulator := (R.program budget K.blank).simulator
variable (K) in
def tells (x : K.Secrets) : Batch (Option K.Mode) → Option (List Bool × List ℕ) × Option (List Report)
  | ⟨some m, members⟩ => (K.told x ⟨m, members⟩).map some some
  | ⟨none, _⟩ => (none, none)
variable (K) in
def takes (move : Option K.Mode) (requests : List ClientRequest) : Prop := move.elim (requests = []) (K.admits · requests)
variable (K) in
/-- The two worlds, with any makers of what is kept: the service's and that of the program at z. -/
def served (x : K.Secrets) (first : RA K.Kept) (link : K.Kept → ℕ → RA K.Kept) : World RA K.linked :=
  renewed (plainly (K.service x)) (fun y σ => (y, σ.2)) (·.shown.2) budget link first fun y => (y.shown.1, y.shown.2, y, [])
variable (K) in
def made (x z : K.Secrets) (first : RA K.Kept) (link : K.Kept → ℕ → RA K.Kept) : World RA K.linked :=
  renewed ((K.program z).layer (K.told x)) (fun y σ => ((y, σ.1.2), σ.2)) (·.shown.2) budget link first fun y => (y.shown.1, y.shown.2, (y, fun _ => none, []), [])
structure Links.Good (x : K.Secrets) (bounds : HidingBounds) (sizes once : ProverSizes) (asks opens : ℕ) where
  keys : K.Good x bounds sizes once asks
  model : R.model.Good K.trees K.leaves (bounds.opens * bounds.serves) bounds.spare opens bounds.abort once
  guard : ∀ k, (R.guard k).Good K.trees K.leaves (bounds.opens * bounds.serves) bounds.spare opens bounds.abort once
  room : budget.links * opens ≤ bounds.spare ∧ budget.batches ≤ bounds.serves

/-! ## For the proof -/
def hollowLink (name : ℕ) : (empty name).Renewal := ⟨⟨"", fun _ _ => .reject⟩, fun _ _ => (), fun _ _ _ _ _ => ([0, 0], .done (([], fun _ => []), true))⟩
def loneLinks {A : Store} (R : A.Renewal) (name : ℕ) (B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report) (verdictOf pieces trees leaves) : (lone A name B verdictOf pieces trees leaves).Links := ⟨R, fun _ => hollowLink name⟩
def linkedError (bounds : HidingBounds) (sizes once : ProverSizes) (budget : LinkBudget) (b q : ℕ) : ℝ≥0∞ :=
  hidingErrorWithLinks bounds (larger sizes once) 1 budget b q + (4 * sizes.slots * b * q : ℕ) * (1 / 2 ^ 256)
/-- The statement of the copy that the toy holds: the last one, or the one before the 66 bytes. -/
def realIn (keepLast : Bool) (data : Bytes) : Bytes := bif keepLast then data.drop (data.length - 96) else (data.drop (data.length - 258)).take 96
/-- Names by a list of statements, each with that of the hollow copy; D serves all others. -/
def namedBy (keepLast : Bool) (l : List (Bytes × Bytes)) (D : Bytes) (y : BitString) : BitString :=
  if c : First y then named keepLast ((l.lookup (realIn keepLast c.choose)).getD D) y else y
section
variable {I J : Interface} {Y F : Type} (c : Star.Layer I) (put : Y → c.State → c.State) (shown : Y → F) (budget : LinkBudget)
/-- The start and all links, made at once. -/
def aheadOf (first : RA Y) (link : Y → ℕ → RA Y) (n : ℕ) : RA (ℕ → Y) := first.bind fun y => (each fun i : Fin n => link y (i + 1)).bind fun f => .done fun i => if lt : i - 1 < n ∧ i ≠ 0 then f ⟨i - 1, lt.1⟩ else y
/-- The layer that takes its links from such a list, and its start. -/
abbrev early := renewing c (fun y : (ℕ → Y) × ℕ => put (y.1 y.2)) (fun y => shown (y.1 y.2)) budget fun y n => .done (y.1, n)
def earlyStart (all : RA (ℕ → Y)) (begin : Y → Commitment × I.Published × c.State) : RA (Commitment × I.Published × (early c put shown budget).State) :=
  all.bind fun f => .done ((begin (f 0)).1, (begin (f 0)).2.1, [], (f, 0), (begin (f 0)).2.2)
/-- Whether the adversary asks an input that is bad at that moment. -/
def flag (W : World RA J) (bad : W.State → BitString → Prop) (sched : ServiceView J → Option (Batch J.Mode)) : Adversary J → ℕ → ServiceView J → W.State → RA Bool
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => .done false
  | .query y next, n, v, σ => if bad σ y then .done true else (W.query σ y).bind fun u => flag W bad sched (next u.1) n { v with queryLog := v.queryLog ++ [(y, u.1)] } u.2
  | .sample b next, n, v, σ => (W.draw b).bind fun d => flag W bad sched (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } σ
  | .nextBatch next, n + 1, v, σ => (sched v).elim (.done false) fun b => (W.batch σ b).bind fun u => flag W bad sched (next u.1) n { v with batches := v.batches ++ [u.1] } u.2
  | .askPart t a next, n, v, σ => (W.part σ t a).bind fun u => flag W bad sched (next u.1) n { v with parts := v.parts ++ [(t, a, u.1)] } u.2
def flagged (W : World RA J) (bad : W.State → BitString → Prop) {limits} (run : Run J limits) : RA Bool :=
  W.start.bind fun s => flag W bad run.scheduler (run.adversary s.1 s.2.1) run.batchCount { commitment := s.1, published := s.2.1 } s.2.2
end
variable (K) in
/-- K.served and K.made with all copies made ahead. -/
abbrev servedEarly (x : K.Secrets) (all : RA (ℕ → K.Kept)) : World RA K.linked := let c := plainly (K.service x); let put (y : K.Kept) (σ : c.State) : c.State := (y, σ.2)
  (early c put (·.shown.2) budget).world (earlyStart c put (·.shown.2) budget all fun y => (y.shown.1, y.shown.2, y, []))
variable (K) in
abbrev madeEarly (x z : K.Secrets) (all : RA (ℕ → K.Kept)) : World RA K.linked := let c := (K.program z).layer (K.told x); let put (y : K.Kept) (σ : c.State) : c.State := ((y, σ.1.2), σ.2)
  (early c put (·.shown.2) budget).world (earlyStart c put (·.shown.2) budget all fun y => (y.shown.1, y.shown.2, (y, fun _ => none, []), []))
/-- All that is kept, by the number of the link, with the statements of all copies; none names the model. -/
structure Ahead (K : Keys V Report) where
  kept : ℕ → K.Kept
  said : ℕ → Option (Fin K.n) → Bytes
def Kept.said (y : K.Kept) : Option (Fin K.n) → DA Bytes
  | none => let p := posted y.2.1.2; statementOf K.model.part.indexLength p.1 p.2.1 p.2.2
  | some j => let p := posted (y.2.2 j).2; statementOf (K.guard j).part.indexLength p.1 p.2.1 p.2.2
def Links.ahead (z : K.Secrets) : RA (Ahead K) := (aheadOf (K.begin z) (fun y _ => R.relink z y) budget.links).bind fun f =>
  (each fun i : Fin (budget.links + 1) => ((f i).said none).asExperimentStep.bind fun a => (each fun k => ((f i).said (some k)).asExperimentStep).bind fun g => .done fun s : Option (Fin K.n) => s.elim a g).bind fun s =>
    .done ⟨f, fun i => if lt : i < budget.links + 1 then s ⟨i, lt⟩ else fun _ => []⟩
/-- A renewed copy's statement is that of an earlier copy or of another safeguard's. -/
def Ahead.Meets (v : Ahead K) (side : Option (Fin K.n)) : Prop := ∃ n, 1 ≤ n ∧ n ≤ budget.links ∧ ((∃ j < n, v.said n side = v.said j side) ∨ ∃ i ≤ budget.links, ∃ k, some k ≠ side ∧ side ≠ none ∧ v.said n side = v.said i (some k))
/-- A first state that holds the statement of a copy which isn't shown yet. -/
def Ahead.Early (v : Ahead K) (side : Option (Fin K.n)) (turns : List Served) (y : BitString) : Prop := ∃ data, y = first data ∧ ∃ n, turns.count .link < n ∧ n ≤ budget.links ∧ realIn side.isSome data = v.said n side
end FlashProve.Compiler.Keys
