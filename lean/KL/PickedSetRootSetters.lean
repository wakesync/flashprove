-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetRootSetters.lean: the simulators under a root as programs that ask the oracle and set answers. After KL/PickedSetters and PickedSetKeyed. -/
import KL.PickedSetters
import KL.PickedRootWraps
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve.Preprocessing
open RandomizedOracleAlgorithm (run_toCommitAndProve)
section
variable {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} {M : LinkingByKey A Group}
def Pins.setterByKey (P : Pins L) (read : M.Link × M.LinkProof → P.Link) (S : M.Setter Shown) : (P.byKey M read).Setter Shown where
  State := A.Published × S.State
  start := S.start.bind fun o => .pure (o.map fun a => ((P.keys a.1.1, P.published a.1.2), a.1.2, a.2))
  set st := S.set st.2
  prove st x shown := (S.prove st.2 x shown).bind fun out => .pure ((P.brought x.1 st.1, out.1), st.1, out.2)
  renew group st := (S.renew group st.2).bind fun out => .pure ((out.1, ()), st.1, out.2)
theorem Pins.setterByKey_at (P : Pins L) (read) (S : M.Setter Shown) (f) : (P.setterByKey read S).at f = P.simulatorByKey read (S.at f) :=
  LinkingByKey.Setter.at_eq _ (CommitAndProve.run_bind ..) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => CommitAndProve.run_bind ..) fun _ _ => CommitAndProve.run_bind ..
def _root_.CommitAndProve.Preprocessing.Prover.setter (T : Prover M) (S : M.Setter Shown) : T.linking.Setter Shown := ⟨⟨S.State, S.start, S.set, S.prove⟩, S.renew⟩
theorem _root_.CommitAndProve.Preprocessing.Prover.setter_at (T : Prover M) (S : M.Setter Shown) (f) : (T.setter S).at f = T.simulator (S.at f) := rfl
end
variable {K : Kits} {T : K.Root} {Key : Type}
namespace Kits.Root
variable (provider : T.Provider)
section
variable (key : Key → K.Place × ℕ)
/-- Root.simulator, which repeats no answer. -/
def unlogged (inner : T.Inner) (count : ℕ) : (linking provider key).Simulator Unit :=
  { simulator provider key inner count with answer := fun (state, rest) input => (inner.query state input).map fun (answer, state) => (answer, state, rest) }
/-- Root.seatedByKit, which repeats no answer. -/
def seatedUnlogged (inner : T.BySlot) (seating : Seating K.Place) (count : ℕ) : (byKit provider key).Simulator Unit :=
  { seatedByKit provider key inner seating count with answer := fun (state, rest) input => (inner.query state input).map fun (answer, state) => (answer, state, rest) }
/-- Keys and files, from what the service publishes. -/
def begun (published : (K.wholeFace.also T.Files).Published) : (argument provider key).Keys × (argument provider key).Published := ((((), ()), fun name => (key name, key name)), (Keyed.Proof.Turns.Rooted.opening provider key published).2)
variable (P : Star.Program (K.wholeFace.also T.Files) (Option (List Bool × List ℕ)) (Option (List ℕ))) (Q : Star.Program T.slotFace (Option (List Bool × List ℕ)) (Option (List ℕ))) (seating : Seating K.Place)
def rootless : Star.Program K.wholeFace (Option (List Bool × List ℕ)) (Option (List ℕ)) := { P with start := P.start.bind fun y => .done (y.1, y.2.1.1, y.2.2) }
theorem linkSteps_run (f) : ∀ l state, (linkSteps (rootless P) l state).run f = linkTurns (Inner.without (P.at f)) l state
  | [], _ => rfl
  | _ :: l, _ => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => (Ride.run_bind ..).trans (congrArg (PMF.bind · _) (linkSteps_run f l _))))
/-- Root.simulator over a program. -/
def setter : (linking provider key).Setter Unit := let S := Kits.setter provider.kits key (rootless P)
  ⟨⟨S.State, (P.start.bind fun y => .done (some (begun provider key y.2.1, y.2.2, [], 0))).toCommitAndProve, S.set, S.prove⟩, S.renew⟩
theorem setter_at (count f) : (setter provider key P).at f = unlogged provider key (P.at f) count :=
  Linking.Setter.at_eq _ ((run_toCommitAndProve ..).trans (Ride.run_bind ..)) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => (run_toCommitAndProve ..).trans (ran_then fun _ => (Ride.run_bind ..).trans (by dsimp only; split <;> rfl))) fun _ => (run_toCommitAndProve ..).trans ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (linkSteps_run ..)))
/-- Root.seatedByKit over a program. -/
def seatedSetter : (byKit provider key).Setter Unit := let S := Kits.seatedSetter provider.kits key { Q with start := Q.start.bind fun y => .done (y.1, y.2.1.1, y.2.2) } seating
  ⟨⟨S.State, (Q.start.bind fun y => .done (some (begun provider key y.2.1, y.2.2, [], 0))).toCommitAndProve, S.set, S.prove⟩, S.renew⟩
theorem seatedSetter_at (count f) : (seatedSetter provider key Q seating).at f = seatedUnlogged provider key (Q.at f) seating count :=
  LinkingByKey.Setter.at_eq _ ((run_toCommitAndProve ..).trans (Ride.run_bind ..)) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => (run_toCommitAndProve ..).trans (congrArg _ (funext fun _ => ran_then fun _ => (Ride.run_bind ..).trans (by dsimp only; split <;> rfl)))) fun _ _ => (run_toCommitAndProve ..).trans (Ride.run_bind ..)
end
section
variable (X : K.Seals) (key : Key → X.Place × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed X.Tag))
def core (S : Setter (argument provider (X.names key)) Unit) : Setter (sealedBy provider X key index endRule) Unit where
  State := (Key → Paths.Indexed X.Tag) × Seals.Heads K × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (asking (S.set st) index).bind fun made =>
    .pure (some (((((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)), files), made, (files.1.1.2, files.2.1.2), st))
  set st := S.set st.2.2
  prove := fun (made, heads, st) (name, request) _ => (S.prove st ((name, (made name).tag), request) ()).bind fun out => (asking (S.set out.2) (X.pasted (key name).1 (made name) heads out.1)).bind fun proof => .pure (proof, made, heads, out.2)
def sealedSetter (S : (linking provider (X.names key)).Setter Unit) : (sealedLinking provider X key index).Setter Unit :=
  ⟨core provider X key index S.toSetter, fun (made, heads, st) => (S.renew st).bind fun out => .pure (out.1, made, Seals.onLink heads out.1.1, out.2)⟩
theorem sealedSetter_at (S f) : (sealedSetter provider X key index S).at f = sealedSimulator provider X key index (S.at f) :=
  Linking.Setter.at_eq _ (run_then fun | none => rfl | some _ => ask_then fun _ _ => rfl) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => run_then fun _ => ask_then fun _ _ => rfl) fun _ => CommitAndProve.run_bind ..
def setterByKit (S : (byKit provider (X.names key)).Setter Unit) : (sealedByKit provider X key index endRule).Setter Unit :=
  ⟨core provider X key index S.toSetter, fun kit (made, heads, st) => (S.renew kit st).bind fun out => .pure (out.1, made, Seals.onLinkAt heads kit out.1.1, out.2)⟩
theorem setterByKit_at (S f) : (setterByKit provider X key index S).at f = simulatorByKit provider X key index (S.at f) :=
  LinkingByKey.Setter.at_eq _ (run_then fun | none => rfl | some _ => ask_then fun _ _ => rfl) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => run_then fun _ => ask_then fun _ _ => rfl) fun _ _ => CommitAndProve.run_bind ..
end
omit provider
variable {Y : K.Outers} (compare : Twinned Y) (P : T.Providers Y.Made) (key : Key → Y.seals.Place × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag))
/-- **The simulator under commit keys.** -/
def onceSetter (S : (linking (P.behind Y.make) (Y.seals.names key)).Setter Unit) : (ahead compare P key index).linking.Setter Unit := (ahead compare P key index).setter (sealedSetter _ Y.seals key index S)
theorem onceSetter_at (S f) : (onceSetter compare P key index S).at f = (ahead compare P key index).simulator (sealedSimulator _ Y.seals key index (S.at f)) := (CommitKeys.setter_at ..).trans (congrArg _ (sealedSetter_at ..))
/-- The simulator of pinnedByKit. -/
def pinnedWith (S : (byKit (P.behind Y.make) (Y.seals.names key)).Simulator Unit) : ((pins compare P key index).byKey (onceByKit compare P key index) id).Simulator Unit :=
  (pins compare P key index).simulatorByKey (M := onceByKit compare P key index) id ((ahead compare P key index).simulatorByKey checkLinkAt (simulatorByKit _ Y.seals key index S))
/-- **The same under pins**, with links by kit. -/
def pinnedSetter (S : (byKit (P.behind Y.make) (Y.seals.names key)).Setter Unit) : ((pins compare P key index).byKey (onceByKit compare P key index) id).Setter Unit :=
  (pins compare P key index).setterByKey (M := onceByKit compare P key index) id ((ahead compare P key index).setterByKey checkLinkAt (setterByKit _ Y.seals key index S))
theorem pinnedSetter_at (S f) : (pinnedSetter compare P key index S).at f = pinnedWith compare P key index (S.at f) := (Pins.setterByKey_at ..).trans (congrArg _ ((CommitKeys.setterByKey_at ..).trans (congrArg _ (setterByKit_at ..))))
end Kits.Root
variable {key : Key → K.Place × ℕ} {count turns : ℕ} {R : Relation Key T.Rows K.Safeguards Request Unit}
namespace Proof.Turns.Rooted
open Hides (Coupled repeating)
variable {provider : T.Provider} {rows : T.Rows} {safeguards : K.Safeguards} {inner : T.Inner} {leak : VerifiableInference.Batch K.wholeFace.Mode → PMF (Option (List Bool × List ℕ) × Option (List ℕ))}
  (V : (linked provider key).Watcher) (Z : (linked provider key).Environment) {most N : ℕ} (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked provider key) (renewing most N turns) rows safeguards Z) (few : turns * (K.last + 1) ≤ count)
include fair few
theorem passing_eq (quiet : ∀ kit, ∃ later, leak (linkTurn kit) = PMF.pure (none, later)) (told : ∀ name request, R.holds name rows safeguards request → R.takes name request → Told leak (key name) request) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked provider key) (Kits.Root.unlogged provider key inner count).linked rows safeguards V Z =
      ((passing (ServiceSimulator.world inner leak count)).experiment (scheduler V Z) (watching V Z) count).map fun u => some (rebuilt V Z u).1 := by
  have loop := fun commitment published state => loop_eq (A := linked provider key) (reads T key) Z (passing (ServiceSimulator.world inner leak count))
    (Kits.Root.unlogged provider key inner count).linked (fun x => R.withLinks.shown x.1 rows safeguards x.2)
    (fun now w s => w.1.2.length = seen (Turns.reads key) now ∧ s = (last now, w.1.1, w.2, seen (Turns.reads key) now)) (fewer Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨w, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [passing, repeating, Kits.Root.unlogged, ServiceSimulator.world, Linking.Simulator.linked, Kits.Root.simulator, Kits.simulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨w, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      refine (congrArg (Coupled · _ _) (turn_also (Turns.reads key) (passing (inner.without.world leak count)) ..)).mpr ?_
      rw [turn, inTurn_passing]
      have := ideal_turn (provider := provider.kits) (inner := inner.without) (count := count) quiet v.sessions x w later log long fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem)
      obtain ⟨_, _ | _⟩ := x <;> exact this)
    (rebuilt V Z) (V (opening provider key published)) ⟨opening provider key published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
end Proof.Turns.Rooted
namespace Proof.DealingRooted
open Hides (Coupled repeating)
open ByKit (kitOf linksOf)
open AsRun.Proof (loop_eq Told)
open Dealing (reads leak ideal_turn)
variable {w : T.Rows} {s : K.Safeguards} {P : T.Provider} {inner : T.BySlot} {tells : ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {seating : Seating K.Place}
  {company : K.Place → ClientRequest → ℕ → List ClientRequest} (V : (linked P key).Watcher) (Z : (linked P key).Environment) {most N : K.Kit → ℕ}
theorem passing_eq (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked P key) (byGroup (kitOf key) turns fun kit => renewing (most kit) (N kit) turns) w s Z) (few : turns ≤ count)
    (told : ∀ name request, R.holds name w s request → R.takes name request → let m := (key name).1; let a := alone (key name).2 request
      ∀ r ≤ seating.bound m a, Told (tells m.1) m.2 a request.bits (company m a r) (seating.slot m a r)) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked P key) ((Kits.Root.seatedUnlogged P key inner seating count).linked (kitOf key)) w s V Z =
      ((passing (inner.perAsk.world (leak tells) count)).experiment (scheduler seating company V Z) (watching seating company V Z) count).map fun u => some (rebuilt seating company V Z u) := by
  have loop := fun commitment published state => loop_eq (A := linked P key) (rooted T key seating company) Z (passing (inner.perAsk.world (leak tells) count))
    ((Kits.Root.seatedUnlogged P key inner seating count).linked (kitOf key)) (fun x => R.withLinks.shown x.1 w s x.2)
    (fun now u σ => u.1.2.length = now.length ∧ σ = (linksOf (kitOf key) now, u.1.1, u.2, now.length)) (fewer Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨u, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [passing, repeating, Kits.Root.seatedUnlogged, ServiceSimulator.world, ServiceSimulator.perAsk, LinkingByKey.Simulator.linked, Kits.Root.seatedByKit, Kits.seatedByKit, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨u, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      refine (congrArg (Coupled · _ _) (turn_also (reads key seating company) (passing (inner.without.perAsk.world (leak tells) count)) ..)).mpr ?_
      have := ideal_turn (P := P.kits) (inner := inner.without) (count := count) v.sessions x u later log long fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem)
      obtain ⟨_, _ | _⟩ := x <;> exact this)
    (rebuilt seating company V Z) (V (opening P key published)) ⟨opening P key published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)
end Proof.DealingRooted
end KL.Keyed
