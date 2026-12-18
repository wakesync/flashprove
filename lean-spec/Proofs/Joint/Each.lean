-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Searches
import Proofs.Joint.Start

/-! The turns of an installation against any service of the implementation that passes them to its seats. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)

variable {n : ℕ} (V : Installation n) {c : Fin (V.coServices.last + 1)} (S : Statements.Searches)

/-- The first proofs and keys of the servers, and what the searches publish. -/
abbrev Notes : Type := (V.Server → Setups) × (Fin S.count → Commitment × Search.Files)

def noteAll (more : V.Server → Keyed.More) (own : V.Server → Commitment × List SrcFiles) (found : VerifiableInference.DeterministicOracleAlgorithm (Fin S.count → Commitment × Search.Files)) :
    VerifiableInference.DeterministicOracleAlgorithm (Notes V S) := do
  let a ← notes (fun k => more ((place V).symm k)) fun k => own ((place V).symm k)
  pure (fun i => a (place V i), ← found)

theorem noteAll_eq (more own found h) : (noteAll V S more own found).evaluate h = (fun i => (more i (own i).1 (firstFiles (own i).2)).evaluate h, found.evaluate h) := by
  simp only [noteAll, Src.evaluate_bind, Src.evaluate_pure, notes_eq, Equiv.symm_apply_apply]

theorem noteAll_few {more own found a b} (k : ∀ i c f, (more i c f).asExperimentStep.QueryBound a) (k' : found.asExperimentStep.QueryBound b) :
    (noteAll V S more own found).asExperimentStep.QueryBound ((V.coServices.count + V.judges) * a + b) :=
  FlashProve.Compiler.Ride.qb_bind (fun _ => FlashProve.Compiler.Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ k') _ _ (notes_few (fun _ => k _) _)

/-- What the page publishes, and each server's one-time files. -/
def readAll (own : V.Server → Commitment × List SrcFiles) (ties : (Fin V.ties.masters → Star.Posted) × (Fin V.ties.count → List Bytes)) (noted : Notes V S) :
    (V.interface S).Published × ((V.interface S).Mode → Setups) :=
  ((fun i => readOwn (noted.1 i) (own i), readTies V (fun i => (readOwn (noted.1 (.inl i)) (own (.inl i))).2) ties, noted.2), fun m => noted.1 m.1)

variable {V} (c) in
abbrev scoreOf (y : V.Secrets) (i : V.Server) := (V.provers y c i).score (y.own i).1

variable {V S}

theorem read_eq {y : V.Secrets} {a : ∀ i, Started c y i} {own : V.Server → Commitment × List SrcFiles} {u : V.Server → Setups} (same : ∀ i, ((a i).1, (a i).2.1) = readOwn (u i) (own i)) (ties found) :
    (fun i => ((a i).1, (a i).2.1), readTies V (fun i => (a (.inl i)).2.1) ties, found) = (readAll V S own ties (u, found)).1 := by
  exact congrArg (fun f : V.Server → Commitment × ProofStrings => (f, readTies V (fun i => (f (.inl i)).2) ties, found)) (funext same)

theorem leak_at (y : V.Secrets) (c b) : V.leak y b = (V.provers y c b.mode.1).renewingLeak (y.own _) ⟨b.mode.2, b.members⟩ := by
  obtain ⟨⟨_ | _, _ | _⟩, _⟩ := b <;> rfl

theorem Seated.tells {i s T} (k : Seated V c i s T) (y m members) (ok : (V.limits y 0).admits ⟨i, m⟩ (members.map (·.1))) :
    Tells (turnsBy k.μ) (fun _ => scoreOf c y i) (s.takes T (k.x y)) ((s.node T).tells (k.x y)) (fun b => V.leak y ⟨⟨i, b.mode⟩, b.members⟩) ⟨m, members⟩ := by
  simp only [leak_at y c]
  exact (k.stands y (fun _ => KL.Indexes.nothing) fun _ => KL.Indexes.nothing).tells (k.fit y) ⟨m, members⟩ ok

namespace Seating
variable (Z : Seating V c) {N : ℕ} {L} {same : Z.leaves = L} {y : V.Secrets} {x : (Z.hall N same).Secrets}

abbrev turns {Mode' : Type} (put : (Σ k, Option (Z.seat k).Places) → Mode') : Turns (Σ i, Option (V.server i).iop.BatchLayout) Mode' :=
  .all (P := fun i => (V.server i).iop) (fun i => turnsBy (Z.at' i).μ) fun i m => put ⟨place V i, m⟩

theorem own_turns {Mode' : Type} {put : _ → Mode'} (inj : put.Injective) (y : V.Secrets) : (fun m => scoreOf c y m.1).FactorsThrough (Z.turns put).mode :=
  fun _ _ e => congrArg (scoreOf c y) ((place V).injective (congrArg Sigma.fst (inj e)))

variable {Z} (x)

theorem switch : Switch (HallBy.seats x) (fun i => (((Z.hall N same).node (place V i)).service (x.held _) : Src _ (List SrcFiles))) (fun i m => ⟨place V i, m⟩)
    fun s σ log => (fun i => s.1 (place V i)) = σ ∧ s.2 = log.map (place V) :=
  switch_all (fun k => (((Z.hall N same).node k).service (x.held k) : Src _ (List SrcFiles))) (place V).injective (HallBy.seats x).start

variable {x} (holds : Z.Holds N same y x)
include holds

theorem Holds.stands (i) : Stands (V.provers y c i) (V.server i).bound (y.own i) (admitsAt y i) ((Z.at' i).Good y) (x.held (place V i)) (Z.adder i)
    (((Z.seat (place V i)).node (Z.tables _)).tells (x.own _)) := by
  unfold HallBy.Secrets.held
  erw [holds.own]; exact (Z.at' i).stands y _ _

theorem Holds.tells (b : Batch (Σ i, Option (V.server i).iop.BatchLayout)) (ok : (V.limits y 0).admits b.mode (b.members.map (·.1))) :
    Tells (Z.turns id) (fun m => scoreOf c y m.1) (plainTakes x) (plainTells x) (V.leak y) b := by
  have k := (Z.at' b.mode.1).tells y b.mode.2 b.members ok
  rw [← holds.own] at k
  exact k

omit holds in
theorem Seats.value {h ν a t b} (k : Z.Seats y x h ν a t b) (j) :
    V.value (fun i => ((a i).1, (a i).2.1)) j = ((Z.hall N same).fleet.id x.held ν j).evaluate (ruledHash h) := by
  have some : ∃ o : V.Server × Bool, (V.server o.1).commitmentOf o.2 = j := ⟨_, Z.owns j⟩
  rw [Installation.value, Function.extend_def, dif_pos some]
  exact (k.named _ _).trans (by erw [some.choose_spec])

omit holds in
theorem Seats.well {h ν a t b} (k : Z.Seats y x h ν a t b) : Well V h (fun i => ((a i).1, (a i).2.1)) t :=
  ⟨fun i g => (k.named i g).trans (k.value _).symm, k.pass⟩

omit holds in
theorem run_seats (S) (y : V.Secrets) (draw searches h) : (V.service S y c draw searches).start.run h = (draw.run h).bind fun shared => (seatsLaw c y h shared).bind fun a =>
    (searches.run h).bind fun f => PMF.pure (fun _ => false, (fun i => ((a.1 i).1, (a.1 i).2.1), a.2, f), fun i => (a.1 i).2.2, []) := by
  rw [Joint.run_start]
  simp only [seatsLaw, PMF.bind_bind, PMF.pure_bind]

variable (S Z N same) in
abbrev readSeats (p : (Z.hall N same).seated.Published × Notes V S) := readAll V S (fun i => p.1.1 (place V i)) p.1.2 p.2

omit holds in
abbrev more (Z : Seating V c) (i : V.Server) : Keyed.More := seatMore (Z.seat (place V i)) (Z.made (place V i))

omit holds in
abbrev setups (Z : Seating V c) (h : Hash) (p : V.Server → Commitment × List SrcFiles) (i : V.Server) : Setups := (Z.more i (p i).1 (firstFiles (p i).2)).evaluate (ruledHash h)

omit holds in
theorem setups_eq (Z : Seating V c) (h i c l) : (Z.adder i).setups h c l = (Z.more i c (firstFiles l)).evaluate (ruledHash h) := by rw [Adder.setups, (Z.at' i).more]

variable (S Z N same) in
abbrev seatsNoted := noting (hallAdds (Z.hall N same)) fun _ p => noteAll V S Z.more (fun i => p.1 (place V i)) (pure fun _ => (default, {}, [], []))

omit holds in
/-- What the start fixes for each server. -/
abbrev nowAt (Z : Seating V c) (h : Hash) (p : ∀ _ : V.Server, Commitment × List SrcFiles) (i : V.Server) :=
  let X := seatAdds (Z.seat (place V i)) (Z.marks (place V i))
  nowOf (turnsBy (Z.at' i).μ) h X ((X.start (p i).1 (p i).2).evaluate (ruledHash h)) fun _ => Z.setups h p i

omit holds in
theorem hall_now (h c p) : nowOf (Z.turns id) h (hallAdds (Z.hall N same)) (((hallAdds (Z.hall N same)).start c p).evaluate (ruledHash h)) (fun m => Z.setups h (fun i => p.1 (place V i)) m.1) =
    .all (P := fun i => (V.server i).iop) (Z.nowAt h fun i => p.1 (place V i)) fun i m => ⟨place V i, m⟩ := by
  have e : ((hallAdds (Z.hall N same)).start c p).evaluate (ruledHash h) = _ := VerifiableInference.DeterministicOracleAlgorithm.evaluate_each ..
  rw [e]; rfl

theorem seats_sims {h ν a t b} (k : Z.Seats y x h ν a t b) (i) : Sims (fun _ => scoreOf c y i) (A := ProofStrings) (B := List SrcFiles) (batchProverOf c y i)
    (((Z.hall N same).node (place V i)).service (x.held _)) (fun m => (V.limits y 0).admits ⟨i, m⟩) h (turnsBy (Z.at' i).μ).slots
    (Z.nowAt h (fun i => b.2.1.1 (place V i)) i) (a i).2.2 (b.2.2.1 (place V i)) := by
  have := (holds.stands i).sims (k.begun i)
  rwa [setups_eq] at this

omit holds in
theorem Seats.read {h ν a t b} (k : Z.Seats y x h ν a t b) (i) : ((a i).1, (a i).2.1) = readOwn (Z.setups h (fun i => b.2.1.1 (place V i)) i) (b.2.1.1 (place V i)) :=
  Prod.ext (k.begun i).commitment ((k.begun i).published.trans (by rw [setups_eq]; rfl))

omit holds in
theorem seats_fine (few : V.coServices.count + V.judges ≤ 16) : Fine (seatsNoted S Z N same) (2 ^ 58) :=
  ((hall_fine (Z.hall N same) Z.formed few).noting fun _ _ => noteAll_few V S (b := 0) (fun _ => more_few (Z.formed _) _) (by exact trivial)).mono (by omega)

/-- Without searches, the installation is the seats. -/
theorem seats_starts (none : S.count = 0) (M) {h} (marked : Z.Marked h) : Starts (Z.turns id) (fun m => scoreOf c y m.1) (V.service S y c (inOrder fun _ => drawShared N) (S.prove M))
    (HallBy.seats x) (V.limits y 0).admits h (seatsNoted S Z N same) (readSeats S Z N same) := by
  have empty : (S.prove M).run h = PMF.pure (fun _ => (default, {}, [], [])) := (PMF.map_id _).symm.trans
    (Eq.trans (congrArg (PMF.map · _) (funext fun _ => funext fun j => (j.cast none).elim0)) (PMF.map_const ..))
  unfold Starts
  erw [run_seats, HallBy.seats_start, run_bind']
  simp only [empty, PMF.pure_bind]
  refine (draws h same N _).bind fun shared _ ν drawn shares => ?_
  rw [← PMF.bind_pure ((HallBy.seatsFrom x ν).run _)]
  refine (seats_coupled holds h marked shares drawn).bind fun a _ b _ k => Coupled.pure ?_
  dsimp only
  erw [noting_start, noteAll_eq]
  simp only [show ∀ p k, (seatsNoted S Z N same).shows p k = (p, k.2) from fun _ _ => Prod.ext (hall_shows ..) rfl]
  refine ⟨k.commitment.symm, ?_, ?_⟩
  · rw [k.ties]; exact read_eq k.read ..
  · erw [show nowOf _ h (seatsNoted S Z N same) _ _ = _ from hall_now h b.1 b.2.1]
    exact (switch x).sims (P := fun i => (V.server i).iop) (Z := batchProverOf c y) (first := pure a.1) (admits := (V.limits y 0).admits) (seats_sims holds k) ⟨rfl, k.log⟩

end Seating
end Proofs.Joint
