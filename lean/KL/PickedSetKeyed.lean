-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetKeyed.lean: from services whose simulators are programs to the keyed arguments. After KL/KeyedHides, KeyedKitsHides and KeyedGRunKitsHides, with no log of first answers. -/
import KL.PickedSetAt
import KL.PickedSetWraps
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference
variable {I : Interface} {F A B X : Type}
/-- A program that also makes links. -/
structure LinkProgram (I : Interface) (F A B : Type) extends Star.Program I A B where
  link : State → ℕ → RandomizedOracleAlgorithm (F × State)
namespace LinkProgram
variable (P : LinkProgram I F A B)
def «at» (h : Hash) : LinkingSimulator I F A B := { P.toProgram.at h with link σ n := (P.link σ n).run h }
/-- As LinkingSimulator.within. -/
def within (budget : LinkBudget) : Star.Program (I.withLinks F) (Option A) (Option B) where
  State := List Served × P.State
  laid σ := P.laid σ.2
  start := P.start.bind fun y => .done (y.1, y.2.1, [], y.2.2)
  batch := fun (turns, σ) move requests told =>
    if budget.Allows turns move then match move, told with
      | some mode, some told => (P.batch σ mode requests told).bind fun y => .done (some (.inl y.1), fun i => some (y.2.1 i), turns ++ [.batch], y.2.2)
      | _, _ => (P.link σ (turns.count .link + 1)).bind fun y => .done (some (.inr y.1), fun _ => none, turns ++ [.link], y.2)
    else .done (none, fun _ => none, turns ++ [.refused], σ)
  part := fun (turns, σ) turn ask told => match batchAt turns turn, told with
    | some batch, some told => (P.part σ batch ask told).bind fun y => .done (y.1, turns, y.2)
    | _, _ => .done (none, turns, σ)
theorem within_at (budget h) : (P.within budget).at h = (P.at h).within budget := by
  simp only [Star.Program.at, within, «at», LinkingSimulator.within, Ride.run_map, PMF.pure_map]
  congr
  · funext ⟨t, σ⟩ m r a; dsimp only; split; swap; · rfl
    cases m <;> cases a <;> exact Ride.run_bind ..
  · funext ⟨t, σ⟩ i x b; dsimp only; cases batchAt t i <;> cases b <;> first | rfl | exact Ride.run_map ..
omit P in
/-- A first step, and then the program at its value. -/
def behind (first : RandomizedOracleAlgorithm X) (P : X → LinkProgram I F A B) : LinkProgram I F A B :=
  { Star.Program.behind first fun x => (P x).toProgram with link σ n := ((P σ.1).link σ.2 n).bind fun y => .done (y.1, ⟨σ.1, y.2⟩) }
end LinkProgram
theorem sure_links {M : Type} {leak : VerifiableInference.Batch M → PMF (A × B)} (k : ∀ b, ∃ x, leak b = .pure x) : ∀ b, ∃ x, leakWithLinks leak b = .pure x
  | ⟨none, _⟩ => ⟨_, rfl⟩
  | ⟨some _, _⟩ => let ⟨_, e⟩ := k _; ⟨_, (congrArg (PMF.map _) e).trans (PMF.pure_map ..)⟩
theorem sure_trimmed {M : Type} {leak : VerifiableInference.Batch M → PMF (A × B)} {less : B → B} (k : ∀ b, ∃ x, leak b = .pure x) (b) : ∃ x, trimmedLeak less leak b = .pure x := let ⟨_, e⟩ := k b; ⟨_, (congrArg (PMF.map _) e).trans (PMF.pure_map ..)⟩
end FlashProve.Compiler
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
/-- Proof.Hides.repeating, which repeats nothing. -/
def passing {I : Interface} (W : World PMF I) : World PMF I := { Proof.Hides.repeating W with query state input := (W.query state.1 input).map fun out => (out.1, out.2, state.2) }
theorem passing_experiment {I : Interface} (W : World PMF I) (sched D n) : (passing W).experiment sched D n = W.experiment sched D n :=
  experiment_map W (passing W) (·, []) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) ..
theorem inTurn_passing {I : Interface} (W : World PMF I) : ∀ l s, Proof.Turns.inTurn (passing W) l s = Proof.Turns.inTurn (Proof.Hides.repeating W) l s
  | [], _ => rfl
  | _ :: l, _ => congrArg _ (funext fun _ => congrArg _ (inTurn_passing W l _))
variable {l : QueryLog}
section
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Admits : Mode → List ClientRequest → Prop}
variable (modes part Fits provider key) in
/-- Keyed.simulator, which repeats no answer. -/
def unlogged (inner : LinkingSimulator (face Mode) (List ProofFiles) (List Bool × List ℕ) (List ℕ)) (turns : ℕ) : (linking modes part Fits provider key).Simulator Unit :=
  { simulator modes part Fits provider key inner turns with answer := fun (state, rest) input => (inner.query state input).map fun (answer, state) => (answer, state, rest) }
namespace Proof.Hides
variable (V : (linked modes part Fits provider key).Watcher) (Z : (linked modes part Fits provider key).Environment) {budget : LinkBudget} {turns : ℕ} {weights : Weights} {safeguard : Safeguard}
  (fair : CommitAndProve.Preprocessing.Fair (relation key Valid IsVerdict Admits).withLinks (linked modes part Fits provider key) (renewing budget.links budget.batches turns) weights safeguard Z) {inner : LinkingSimulator (face Mode) (List ProofFiles) (List Bool × List ℕ) (List ℕ)}
include fair
theorem passing_eq {tells : VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)}
    (told : ∀ name request, (relation key Valid IsVerdict Admits).holds name weights safeguard request → Admits (key name).1 [alone (key name).2 request] → ∃ reports,
      tells ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits]) :
    CommitAndProve.Preprocessing.idealExp (relation key Valid IsVerdict Admits).withLinks (linked modes part Fits provider key) (unlogged modes part Fits provider key inner turns).linked weights safeguard V Z =
      ((passing ((inner.within budget).world (firstTold tells) turns)).experiment (scheduler V Z) (watching V Z) turns).map fun u => some (rebuilt V Z u) := by
  have loop := fun commitment files state => loop_eq (A := linked modes part Fits provider key) (reads modes part key) Z (passing ((inner.within budget).world (firstTold tells) turns))
    (unlogged modes part Fits provider key inner turns).linked (fun x => (relation key Valid IsVerdict Admits).withLinks.shown x.1 weights safeguard x.2)
    (fun now w s => w.1.1.1 = kinds now ∧ w.1.2.length = now.length ∧ s = (last now, w.1.1.2, w.2, (kinds now).count .batch, (kinds now).count .link)) (fewer Z fair)
    (fun m => rfl) (by
      rintro now ⟨⟨⟨_, w⟩, later⟩, log⟩ _ q ⟨rfl, count, rfl⟩ γ f g same
      simp only [passing, repeating, unlogged, ServiceSimulator.world, LinkingSimulator.within, Linking.Simulator.linked, simulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, rfl, count, rfl⟩))
    (by
      rintro v ⟨⟨⟨_, w⟩, later⟩, log⟩ _ x chosen ⟨rfl, count, rfl⟩
      exact ideal_turn v.sessions x w later log count (allows (fair v x chosen).2.2)
        fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem))
    (rebuilt V Z) (V (opening modes part Fits provider key commitment files)) ⟨opening modes part Fits provider key commitment files, [], [], []⟩ { commitment, published := files } turns ((([], state), []), []) _
    (Nat.zero_add _) ⟨rfl, rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..)))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)

end Proof.Hides
open Proof.Hides in
theorem hiddenBy (starts : Starts provider) {budget : LinkBudget} {turns most} {admits : Weights → Safeguard → Mode → List ClientRequest → Prop} (few : turns ≤ most)
    (takes : ∀ weights safeguard, Takes key Valid Admits (admits weights safeguard) weights) {P : LinkProgram (face Mode) (List ProofFiles) (List Bool × List ℕ) (List ℕ)} {tells : Weights → Safeguard → VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)} {error} (sure : ∀ w s b, ∃ x, tells w s b = .pure x)
    (told : ∀ weights safeguard name request, (relation key Valid IsVerdict Admits).holds name weights safeguard request → Admits (key name).1 [alone (key name).2 request] → ∃ reports,
      tells weights safeguard ⟨(key name).1, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ weights safeguard, Given.Close l ((P.within budget).simulatorFrom (l.lookup ·)) ((running provider budget weights safeguard).trimming (Compiler.firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakWithLinks (tells weights safeguard))) (Limits.withLinks ⟨admits weights safeguard, turns, most, most⟩) error) :
    HidesBy l (relation key Valid IsVerdict Admits).withLinks (linking modes part Fits provider key).argument (renewing budget.links budget.batches turns) (fun f => (unlogged modes part Fits provider key (P.at f) turns).linked)
      fun queries => if queries ≤ most then error else 1 := fun w s t V Z fair bound => by
  dsimp only; split; swap; · exact Below.one
  let run : Run _ (Limits.withLinks ⟨admits w s, turns, most, most⟩) := ⟨scheduler V Z, watching V Z, turns, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (rebuilt V Z u)).map (reads modes part key).batch = some batch from mem)
      · rfl
      · exact takes w s name request ((fair _ _ chosen).1 request rfl).1 ((fair _ _ chosen).2.1 request rfl),
    fun _ _ => bounded _ Z (fewer Z fair) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› few, le_rfl⟩
  erw [funext fun f => passing_eq (inner := P.at f) V Z fair (told w s)]
  simp only [passing_experiment, ← LinkProgram.within_at]
  exact (hides w s).below (sure_trimmed (sure_links (sure w s))) run _ (real_eq V Z fair starts)
end
variable {K : Kits} {Key : Type} {key : Key → K.Place × ℕ}
/-- Kits.simulator, which repeats no answer. -/
def Kits.unlogged (provider : K.Provider) (key : Key → K.Place × ℕ) (inner : K.Inner) (count : ℕ) : (Kits.linking provider key).Simulator Unit :=
  { Kits.simulator provider key inner count with answer := fun (state, rest) input => (inner.query state input).map fun (answer, state) => (answer, state, rest) }
/-- Kits.seatedByKit, which repeats no answer. -/
def Kits.seatedUnlogged (provider : K.Provider) (key : Key → K.Place × ℕ) (inner : K.BySlot) (seating : Seating K.Place) (count : ℕ) : (Kits.byKit provider key).Simulator Unit :=
  { Kits.seatedByKit provider key inner seating count with answer := fun (state, rest) input => (inner.query state input).map fun (answer, state) => (answer, state, rest) }
namespace Proof.Turns
open Hides (repeating)
variable {provider : K.Provider} {model : K.Model} {safeguards : K.Safeguards} {inner : K.Inner} {leak : VerifiableInference.Batch K.wholeFace.Mode → PMF (Option (List Bool × List ℕ) × Option (List ℕ))} {count : ℕ}
  (V : (linked provider key).Watcher) (Z : (linked provider key).Environment) {R : Relation Key K.Model K.Safeguards Request Unit} {most N turns : ℕ} (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked provider key) (renewing most N turns) model safeguards Z) (few : turns * (K.last + 1) ≤ count)
include fair few
theorem passing_eq (quiet : ∀ kit, ∃ later, leak (linkTurn kit) = PMF.pure (none, later)) (told : ∀ name request, R.holds name model safeguards request → R.takes name request → Told leak (key name) request) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked provider key) (Kits.unlogged provider key inner count).linked model safeguards V Z =
      ((passing (inner.world leak count)).experiment (scheduler V Z) (watching V Z) count).map fun u => some (rebuilt V Z u).1 := by
  have loop := fun commitment published state => loop_eq (A := linked provider key) (reads key) Z (passing (inner.world leak count))
    (Kits.unlogged provider key inner count).linked (fun x => R.withLinks.shown x.1 model safeguards x.2)
    (fun now w s => w.1.2.length = seen (reads key) now ∧ s = (last now, w.1.1, w.2, seen (reads key) now)) (fewer Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨w, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [passing, repeating, Kits.unlogged, ServiceSimulator.world, Linking.Simulator.linked, Kits.simulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨w, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      rw [turn, inTurn_passing]
      exact ideal_turn quiet v.sessions x w later log long fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem))
    (rebuilt V Z) (V (opening provider key published)) ⟨opening provider key published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)

end Proof.Turns
namespace Proof.Dealing
open Hides (repeating)
open ByKit (kitOf linked linksOf opening)
open AsRun.Proof (loop_eq Told)
variable {w : K.Model} {s : K.Safeguards} {P : K.Provider} {inner : K.BySlot} {count : ℕ} {tells : ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {seating : Seating K.Place}
  {company : K.Place → ClientRequest → ℕ → List ClientRequest} (V : (linked P key).Watcher) (Z : (linked P key).Environment) {R : Relation Key K.Model K.Safeguards Request Unit} {most N : K.Kit → ℕ} {turns : ℕ}
theorem passing_eq (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked P key) (byGroup (kitOf key) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
    (told : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, Told (tells m.1) m.2 a request.bits (company m a r) (seating.slot m a r)) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((Kits.seatedUnlogged P key inner seating count).linked (kitOf key)) w s V Z =
      ((passing (inner.perAsk.world (leak tells) count)).experiment (scheduler seating company V Z) (watching seating company V Z) count).map fun u => some (rebuilt seating company V Z u) := by
  have loop := fun commitment published state => loop_eq (A := linked P key) (reads key seating company) Z (passing (inner.perAsk.world (leak tells) count))
    ((Kits.seatedUnlogged P key inner seating count).linked (kitOf key)) (fun x => R.withLinks.shown x.1 w s x.2)
    (fun now u σ => u.1.2.length = now.length ∧ σ = (linksOf (kitOf key) now, u.1.1, u.2, now.length)) (fewer Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨u, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [passing, repeating, Kits.seatedUnlogged, ServiceSimulator.world, ServiceSimulator.perAsk, LinkingByKey.Simulator.linked, Kits.seatedByKit, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨u, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      exact ideal_turn v.sessions x u later log long fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem))
    (rebuilt seating company V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
end Proof.Dealing
namespace Kits
omit K Key key in
open Keyed.Proof.Turns in
theorem hiddenBy {K : Kits} {provider : K.Provider} {Key : Type} {key : Key → K.Place × ℕ} {Drawn : Type} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset}
    (starts : Kits.Starts provider budget draw outset) {R : Relation Key K.Model K.Safeguards Request Unit} {links N turns count most parts : ℕ} (within : ∀ kit, links ≤ (budget kit).links ∧ N ≤ (budget kit).batches)
    (few : turns * (K.last + 1) ≤ count ∧ count ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {P : Star.Program K.wholeFace (Option (List Bool × List ℕ)) (Option (List ℕ))} {error} (sure : ∀ w s kit b, ∃ x, tells w s kit b = .pure x)
    (told : ∀ model safeguards name request, R.holds name model safeguards request → R.takes name request → admits model safeguards (key name).1.1 (key name).1.2 [alone (key name).2 request] ∧ ∃ reports,
      tells model safeguards _ ⟨(key name).1.2, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ model safeguards, Given.Close l (P.simulatorFrom (l.lookup ·)) (((provider.whole budget draw outset model safeguards).underRule endRule).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks (tells model safeguards kit))) (Limits.all (fun kit move requests => move.elim (requests = []) (admits model safeguards kit · requests)) count most parts) error) :
    HidesBy l R.withLinks (Kits.linking provider key).argument (CommitAndProve.Preprocessing.renewing links N turns) (fun f => (Kits.unlogged provider key (P.at f) count).linked)
      fun queries => if queries ≤ most then error else 1 := by
  intro model safeguards t V Z fair bound
  dsimp only; split; swap; · exact Below.one
  let run : Run K.wholeFace (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits model safeguards kit · requests)) count most parts) := ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, request⟩, chosen, found⟩ := Option.bind_eq_some_iff.1 (show (Z (rebuilt V Z u).1).bind (fun x => ((reads key).batches x)[(rebuilt V Z u).2]?) = some batch from mem)
      replace found := List.mem_of_getElem? found
      rcases request with _ | request
      · obtain ⟨kit, -, rfl⟩ := List.mem_map.1 found; rfl
      · obtain rfl := List.mem_singleton.1 found
        exact (told _ _ name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1,
    fun _ _ => bounded _ Z (fewer Z fair few.1) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› few.2, le_rfl⟩
  erw [funext fun f => passing_eq (inner := P.at f) (leak := trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks (tells model safeguards kit))) V Z fair few.1 (fun _ => ⟨_, PMF.pure_map ..⟩) fun name request a b => ?_]
  · simp only [passing_experiment]
    exact (hides model safeguards).below (sure_trimmed fun b => sure_links (sure _ _ _) _) run _ (real_eq V Z fair few.1 starts within)
  obtain ⟨-, reports, e, first⟩ := told model safeguards name request a b
  refine ⟨some (reports.take 1), ?_, fun bits m => congrArg some (first bits m)⟩
  exact (congrArg (PMF.map _) ((congrArg (PMF.map _) e).trans (PMF.pure_map ..))).trans (PMF.pure_map ..)
variable {X Drawn : Type} {n : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (n + 1) → X → K.Provider} {plan : KeyPlan K.Turn}
  {seating : Seating K.Place} {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest}
open Keyed.Proof.FromKeys in open AsRun.Proof (bounded marked_all) in open Keyed.Proof.Dealing (reads rebuilt scheduler watching) in
theorem fromKeysBy {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset} (P : K.Provider)
    (begun : ∀ i x, Begun (p i x) budget draw (outset i x)) (still : ∀ w s i x kit, ((p i x).service w s kit).Still) {R : Relation Key K.Model K.Safeguards Request Unit} {links N : K.Kit → ℕ} {turns count most parts : ℕ}
    (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches) (few : turns ≤ count ∧ count ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {Q : Star.Program K.slotFace (Option (List Bool × List ℕ)) (Option (List ℕ))} {error} (sure : ∀ w s kit b, ∃ x, tells w s kit b = .pure x)
    (told : ∀ w s name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, admits w s m.1 m.2 (company w s m a r) ∧ AsRun.Proof.Told (tells w s m.1) m.2 a request.bits (company w s m a r) (seating.slot m a r))
    (hides : ∀ w s, Given.Close l (Q.perAsk.simulatorFrom (l.lookup ·)) (derived first p budget draw outset plan w s) (slotLeak (leakOfAll fun kit => leakWithLinks (tells w s kit)))
      (Limits.all (fun kit move requests => move.elim (requests = []) (admits w s kit · requests)) count most parts) error) :
    let T := Steps.fromKeys first p plan seating company; let kitOf name := (key name).1.1
    HidesBy l R.withLinks ((T.byKit P key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) (fun f => (T.under (seatedUnlogged P key (Q.at f) seating count)).linked kitOf)
      fun queries => if queries ≤ most then error else 1 := by
  intro T kitOf w s t V Z fair bound
  have ideal f : CommitAndProve.Preprocessing.idealExp R.withLinks ((T.byKit P key).argument kitOf) ((T.under (seatedUnlogged P key (Q.at f) seating count)).linked kitOf) w s V Z =
      CommitAndProve.Preprocessing.idealExp R.withLinks (Keyed.Proof.ByKit.linked P key) ((seatedUnlogged P key (Q.at f) seating count).linked kitOf) w s V Z := by
    simp only [CommitAndProve.Preprocessing.idealExp, CommitAndProve.Preprocessing.Wraps.ideal_loop]; exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => rfl)
  rw [funext ideal]
  dsimp only; split; swap; · exact Below.one
  let F := rebuilt (P := P) (key := key) seating (company w s) V Z
  let run : Run _ (Limits.all (fun kit move requests => Option.elim move (requests = []) (admits w s kit · requests)) count most parts) := ⟨scheduler (P := P) (key := key) seating (company w s) V Z, watching (P := P) (key := key) seating (company w s) V Z, count, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (F u)).map ((reads key seating (company w s)).next · u.randomSamples) = some batch from mem)
      · rfl
      · exact (congrArg (admits w s _ _) (marked_all ..)).mpr (told w s name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl) _ (min_le_right ..)).1,
    fun _ _ => bounded _ Z (Keyed.Proof.Dealing.fewer (P := P) (key := key) Z fair few.1) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› few.2, le_rfl⟩
  erw [funext fun f => Keyed.Proof.Dealing.passing_eq (inner := Q.at f) (P := P) (key := key) V Z fair few.1 fun n r a b i l => (told w s n r a b i l).2]
  simp only [passing_experiment]
  exact (hides w s).below (fun b => let ⟨_, e⟩ := sure_links (sure w s b.mode.1) ⟨b.mode.2, b.members⟩; ⟨_, (congrArg (PMF.map _) e).trans (PMF.pure_map ..)⟩) run _ (real_eq V Z fair few.1 begun (still w s) within fun n r a b i l => (told w s n r a b i l).2)
theorem derivedBy {A B : Type} {budget} {draw : RandomizedOracleAlgorithm Drawn} {outset} (plan : KeyPlan K.Turn) {w s more a b}
    (few : first.asExperimentStep.QueryBound more) (asks : ∀ i x, ((p i x).whole budget draw (outset i x) w s).AsksAtMost a b 0) {S : ServiceSimulator K.slotFace A B} {leak admits turns q parts ε}
    (zk : Given.Close l S (slotService first p budget draw outset w s) leak (Limits.all admits turns q parts) ε) :
    Given.Close l S (Keyed.Proof.FromKeys.derived first p budget draw outset plan w s) leak (Limits.all admits turns q parts) (ε + KeyPlan.price (q + l.length + (more + a) + turns * b) turns + stuckAt l) :=
  (zk.derived _ (drawn_asks fun i => asks_behind few (asks i)) (AsRun.Proof.costs (I := K.slotFace) _ plan _ _ _)).underRule
end Kits
end KL.Keyed
