-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.PickedInstallations
import Proofs.Framing.Seals
import Proofs.Joint.Adding
import Proofs.Masters.Circle
import Proofs.Own.Total
import Proofs.Sites.Shared
import Proofs.Sites.Stands

/-! The parts of an installation's service, and what it is for a server to be a seat of the implementation. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)

variable {n : ℕ} (V : Installation n) (c : Fin (V.coServices.last + 1))

section
variable {V} (y : V.Secrets)

abbrev batchProverOf (i) := (V.provers y c i).renewingService (V.server i).bound (y.own i)
abbrev Started (i : V.Server) : Type := Commitment × ProofStrings × (batchProverOf c y i).State
abbrev admitsAt (i : V.Server) (p : (V.server i).iop.BatchLayout) : List ClientRequest → Prop := (V.limits y 0).admits ⟨i, some p⟩

def startOf (shared : Bool → RandomTape × Salts) : ∀ i, RandomizedAlgorithm (Started c y i)
  | .inl i => (V.provers y c (.inl i)).startWith (y.own _) (withShared (V.offline (.inl i)) (V.coServices.member i).verifierDescription.format shared)
  | .inr j => (V.provers y c (.inr j)).startWith (y.own _) (withShared (V.offline (.inr j)) (V.judge j).judge.format shared)

def sitesStart (shared : Fin n → RandomTape × Salts) := inOrder fun i => startOf c y (shared ∘ (V.server (.inl i)).commitmentOf) (.inl i)
def judgesStart (shared : Fin n → RandomTape × Salts) := inOrder fun j => startOf c y (shared ∘ (V.server (.inr j)).commitmentOf) (.inr j)
def tiesOf (a : ∀ i, Started c y (.inl i)) (run : Fin V.ties.masters → RandomizedAlgorithm (CommitOutput × RandomTape) → RandomizedAlgorithm (CommitOutput × RandomTape) := fun _ A => A) :=
  V.ties.prove y.masters (run := run) fun i => ((a i).2.2.2.releases.1, (a i).2.2.2.ρ false)

variable {c y} in
abbrev both (a : ∀ i, Started c y (.inl i)) (b : ∀ j, Started c y (.inr j)) : ∀ i, Started c y i := Sum.rec a b

theorem run_startBy (S draw searches run h) : (V.service S y c draw searches run).start.run h = (draw.run h).bind fun shared =>
    ((sitesStart c y shared).run h).bind fun a => ((judgesStart c y shared).run h).bind fun b => ((tiesOf c y a run).run h).bind fun t =>
    (searches.run h).bind fun f => PMF.pure (fun _ => false, (fun i => ((both a b i).1, (both a b i).2.1), t, f), fun i => (both a b i).2.2, []) := by
  simp only [Installation.service, Service.publishing, Service.together, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind]
  rfl

theorem run_start (S draw searches h) : type_of% (run_startBy c y S draw searches (fun _ A => A) h) := run_startBy ..
end

abbrev fixedInner (S : Statements.Searches) (y : V.Secrets) (M : S.Secrets) := V.service S y c (inOrder fun _ => drawShared V.cells) (S.prove M)

def pickedInner {S} (R : InstallationRule S) (secrets : R.Secrets) (c : Fin (R.last + 1)) : Service R.interface :=
  let Z x shared searches := (R.pick x).service S (secrets.each x)
    (c.cast (R.choices x)) (pure shared) (pure searches)
  { State := Σ x shared searches,
      (Z x shared searches).State × List (Fin R.k → Commitment)
    start := do
      let shared ← inOrder fun _ =>
        drawShared (Finset.univ.sup fun x => (R.pick x).cells)
      let first ← S.prove (secrets.collections R.usual)
      let (_, trial, _) ← (Z R.usual shared first).start
      let x := R.values ⟨R.usual, trial⟩
      let anew ← S.prove (secrets.collections x)
      let searches j :=
        if .inr j ∈ Set.range R.named then first j else anew j
      let (C, published, state) ← (Z x shared searches).start
      pure (C, ⟨x, published⟩, ⟨x, shared, searches, state, []⟩)
    batch := fun ⟨x, a, b, state, turns⟩ ⟨y, mode⟩ requests =>
      if h : y = x then do
        let (file, package, state) ←
          (Z x a b).batch state (h ▸ mode) requests
        pure (file, package, ⟨x, a, b, state, turns ++ [y]⟩)
      else pure (none, fun _ => none, ⟨x, a, b, state, turns ++ [y]⟩)
    ask := fun ⟨x, a, b, state, turns⟩ turn what =>
      if turns[turn]? = some x then do
        let (evidence, state) ←
          (Z x a b).ask state ((turns.take turn).count x) what
        pure (evidence, ⟨x, a, b, state, turns⟩)
      else pure (none, ⟨x, a, b, state, turns⟩) }

theorem picked_eq {S} (R : InstallationRule S) (y keys) : R.service y keys = Service.drawn keys (pickedInner R y) := rfl

/-- The part of Installation.ServesBelow on shared commitments and ties. -/
def Well (h : Hash) (servers : V.Server → Commitment × ProofStrings) (ties : V.ties.Published) : Prop :=
  (∀ i g, commitmentIn (servers i) g = V.value servers ((V.server i).commitmentOf g)) ∧ V.ties.Pass h (fun i => (servers (.inl i)).1) ties

/-- At this hash function the seat's indexers make `made`, and the marks have its tags. -/
def Marked (s : Chair) (h : Hash) (marks made : KL.Stamps) : Prop := made = s.making.evaluate (ruledHash h) ∧ ∀ g, (marks g).tag = (made g).tag

/-- The page's index is that of this program and frame. -/
def IsIndex (I : Option PublicIndex) (A : KL.System p128 × Bytes) : Prop := I = if A.1.once.near.isSome then some (Iop.onceIndex A.1 A.2) else none

/-- Site k can have ties as this seat. -/
def Tieable (k : Fin V.coServices.count) (s : Chair) (T : s.Tables) (x : V.Secrets → s.Secrets) : Prop :=
  let files := (V.coServices.member k).verifierDescription
  ∀ (E : SameWeightsProverDescription files ((V.coServices.member k).proverDescription.contents 0)) σ κ, ∃ (t : s.TieBy T false) (x' : files.iop.Secrets → t.site.member.Secrets)
    (G : Masters.Grounded ((V.coServices.member k).proverDescription.contents 0) (t.site.member.footing t.tables) (V.coServices.tables c k) x'),
    t.joined = G.tie E σ κ ∧ (∀ y, t.own (x y) = x' (y.coServices.own k)) ∧
    (t.bytes = Framing.setSeal files (V.labelling k) ∧ ∀ made c f h, ((seatMore s made c f).evaluate h).1 = ((t.site.member.base.outerUnder t.bytes).paste made (c, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate h ∧
      let key g : IndexKey := if t.site.member.base.kernel.hasIndex g then .of (KL.Final.stampsOf made g) else {}; ((seatMore s made c f).evaluate h).2 = (key false, key true)) ∧
    ∀ y h marks made, Marked s h marks made → ∀ d (r : s.cast.S.Both s.planned × Salts), Drawn d r → s.keep T marks r ∈ ((s.stampedNode T marks).honest.sample.run (ruledHash h)).support →
      let a := ((s.stampedNode T marks).sides (s.hold T marks (x y)) (s.keep T marks r)).evaluate (ruledHash h); let F := t.site.member.footing t.tables
      let releases := (started (V.provers y c (.inl k)) (y.own _) h d).2.2.2.releases
      d.1 = Plans.tapesOf (t.draws r.1) ∧ a.1 = (FlashProve.Compiler.drawString t.site.member.base.kernel.index.pieces).evaluate (ruledHash h) ∧
      Masters.Lies releases.1 (a.2 false) (halfOf (files.contents 0).schedules false) ∧
      ∃ w, t.site.member.base.kernel.Shares F.planned F.tables false (x' (y.coServices.own k)) a.1 (t.draws r.1) w (a.2 false).data.1 ∧ KL.Shows (a.2 false) w

/-- At the choice c, server i is the seat s with the tables T. -/
structure Seated (i : V.Server) (s : Chair) (T : s.Tables) where
  μ : (V.server i).iop.BatchLayout → s.Places
  adder : ∀ marks (_ : KL.Stamps), Adder (s.stampedNode T marks) μ (seatAdds s marks)
  more : ∀ marks made, (adder marks made).more = seatMore s made
  formed : s.FormedOnce
  index : IsIndex (V.server i).iop.weights.index (s.onceOf false) ∧ IsIndex (V.server i).iop.safeguard.index (s.onceOf true)
  x : V.Secrets → s.Secrets
  Good : V.Secrets → (V.server i).iop.BatchLayout → Texts → Prop
  stands : ∀ y marks made, Stands (V.provers y c i) (V.server i).bound (y.own i) (admitsAt y i) (Good y) (s.hold T marks (x y)) (adder marks made) ((s.node T).tells (x y))
  fit : ∀ y p l, admitsAt y i p l → s.Fits T (x y) (μ p) (classed (V.provers y c i) (y.own i).1 l)
  papers : s.papers = (V.server i).schedules
  plans : s.plans = (V.server i).proverDescription
  budget : s.budget = srcBudget (V.server i).bound
  frame : ∀ g, s.frame g = ((V.server i).form g).2.2
  small : ∀ g, (s.half g).code.n ≤ 2 ^ 35
  size : max s.planned.size s.planned.guard.size ≤ V.cells
  renews : s.Renews
  apart : ∀ b, (∀ d ∈ (V.server i).descriptions, KL.Unrelated b d) → s.Apart b
  rows : ∀ y g string, (s.troupe T).rows g (x y) string = V.matrix y.coServices y.judge c i g string
  quiet : ∀ y, y.coServices.Quiet → s.Quiet (x y)
  start : ∀ y h marks made, Marked s h marks made → ∀ N shared (ν : Bool → Kits.Master (KL.Slot p128 N)), (∀ g, Shares (s.half g).code.n (shared g) (ν g)) →
    Coupled (fun a b => ∃ d, ∃ r : s.cast.S.Both s.planned × Salts, Matched (V.provers y c i) (y.own i) (Good y) (s.hold T marks (x y)) (adder marks made) h d (s.keep T marks r) ∧
        (∃ d', d ≍ d' ∧ Drawn d' r) ∧ a = started (V.provers y c i) (y.own i) h d ∧ b = srcStarted (s.stampedNode T marks) (s.hold T marks (x y)) (ruledHash h) (s.keep T marks r))
      ((startOf c y shared i).run h) ((Kits.outset (s.stampedNode T marks) (s.hold T marks (x y)) ((s.stampedTroupe T marks).written N ν)).run (ruledHash h))
  ties : ∀ k, i = .inl k → Tieable V c k s T x

end Proofs.Joint
