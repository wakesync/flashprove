-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetters.lean: the simulators of the keyed arguments as programs that ask the oracle and set answers. At each oracle they are the simulators below. -/
import KL.PickedSetKeyed
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open VerifiableInference Given Setting Wrap
section
variable {α Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request}
def Linking.Setter.at {L : Linking A} (S : L.Setter Shown) (f : Oracle 256) : L.Simulator Shown := ⟨S.toSetter.at f, fun st => (S.renew st).run f⟩
def LinkingByKey.Setter.at {L : LinkingByKey A Group} (S : L.Setter Shown) (f : Oracle 256) : L.Simulator Shown := ⟨S.toSetter.at f, fun g st => (S.renew g st).run f⟩
theorem Linking.Setter.linked_at {L : Linking A} (S : L.Setter Shown) : S.linked.at = fun f => (S.at f).linked := funext fun f => by
  simp only [Setter.at, Preprocessing.Setter.at, linked, Simulator.linked, run_bind, PMF.pure_map]
  congr; funext st ⟨_, r⟩ shown; cases r <;> cases shown <;> exact run_bind ..
theorem LinkingByKey.Setter.linked_at {L : LinkingByKey A Group} (S : L.Setter Shown) (group) : (S.linked group).at = fun f => (S.at f).linked group := funext fun f => by
  simp only [Setter.at, Preprocessing.Setter.at, linked, Simulator.linked, run_bind, PMF.pure_map]
  congr; funext st ⟨_, r⟩ shown; cases r <;> cases shown <;> exact run_bind ..
/-- A step on the oracle with these answers in place. -/
def asking (set : RandomOracleDomain → Option (Digest 256)) : DeterministicOracleAlgorithm α → OracleAlgorithm 256 α
  | .done a => .pure a
  | .query q k => ((set q).elim (OracleAlgorithm.query q .pure) .pure).bind fun r => asking set (k r)
theorem asking_run (set f) : ∀ d : DeterministicOracleAlgorithm α, (asking set d).run f = .pure (d.evaluate fun q => (set q).getD (f q))
  | .done _ => rfl
  | .query q k => by
    rw [asking, run_bind, DeterministicOracleAlgorithm.evaluate, ← asking_run set f]; cases set q <;> exact PMF.pure_bind ..
def logOf (h : Hash) : DeterministicOracleAlgorithm α → Trace 256
  | .done _ => []
  | .query q k => (q, h q) :: logOf h (k (h q))
theorem on_set {St : Type} (h : St → Hash) (st) : ∀ d : DeterministicOracleAlgorithm α, on (fun st q => PMF.pure (h st q, st)) d st = .pure (d.evaluate (h st), logOf (h st) d, st)
  | .done _ => rfl
  | .query q k => by rw [on, PMF.pure_bind, on_set h st, PMF.pure_map]; rfl
theorem run_then {β f} {a : OracleAlgorithm 256 α} {k : α → OracleAlgorithm 256 β} {k' : α → PMF β} (e : ∀ x, (k x).run f = k' x) : (a.bind k).run f = (a.run f).bind k' := (run_bind ..).trans (congrArg _ (funext e))
theorem ask_then {β St f} {set : St → RandomOracleDomain → Option (Digest 256)} {st} {d : DeterministicOracleAlgorithm α} {k : α → OracleAlgorithm 256 β} {k' : α × Trace 256 × St → PMF β} (e : ∀ x log, (k x).run f = k' (x, log, st)) :
    ((asking (set st) d).bind k).run f = (on (fun st q => PMF.pure ((set st q).getD (f q), st)) d st).bind k' := by
  rw [run_bind, asking_run, on_set fun st q => (set st q).getD (f q), PMF.pure_bind, PMF.pure_bind, e]
theorem ran_then {β f} {a : RandomizedOracleAlgorithm α} {k : α → RandomizedOracleAlgorithm β} {k' : α → PMF β} (e : ∀ x, (k x).run f = k' x) : (a.bind k).run f = (a.run f).bind k' := (FlashProve.Compiler.Ride.run_bind ..).trans (congrArg _ (funext e))
theorem Linking.Setter.at_eq {L : Linking A} (S : L.Setter Shown) {f start answer prove renew} (a : S.start.run f = start) (b : ∀ st q, PMF.pure ((S.set st q).getD (f q), st) = answer st q) (c : ∀ st x shown, (S.prove st x shown).run f = prove st x shown)
    (d : ∀ st, (S.renew st).run f = renew st) : S.at f = ⟨⟨S.State, start, answer, prove⟩, renew⟩ := by rw [← a, ← funext₂ b, ← funext₃ c, ← funext d]; rfl
theorem LinkingByKey.Setter.at_eq {L : LinkingByKey A Group} (S : L.Setter Shown) {f start answer prove renew} (a : S.start.run f = start) (b : ∀ st q, PMF.pure ((S.set st q).getD (f q), st) = answer st q) (c : ∀ st x shown, (S.prove st x shown).run f = prove st x shown)
    (d : ∀ g st, (S.renew g st).run f = renew g st) : S.at f = ⟨⟨S.State, start, answer, prove⟩, renew⟩ := by rw [← a, ← funext₂ b, ← funext₃ c, ← funext₂ d]; rfl
variable {R : Relation Key Model Safeguards Request Bool} (T : Try R A) (tried : Key → Key) {L : LinkingByKey A Group} (S : L.Setter Unit)
def Try.setterByKey : (T.byKey tried L).Setter Bool :=
  { S with
    start := S.start.bind fun o => .pure (o.map fun started => ((T.keys tried started.1.1, started.1.2), started.2))
    prove := fun st x bit => (S.prove st (ranAt tried x.1 bit, x.2) ()).bind fun out => .pure ((bit, out.1), out.2) }
theorem Try.setterByKey_at (f) : (T.setterByKey tried S).at f = T.simulatorByKey tried (S.at f) :=
  LinkingByKey.Setter.at_eq _ (run_bind ..) (fun _ _ => rfl) (fun _ _ _ => run_bind ..) fun _ _ => rfl
/-- It gives no keys. -/
def Linking.Setter.none (L : Linking A) : L.Setter Shown := ⟨⟨Empty, .pure .none, nofun, nofun⟩, nofun⟩
def LinkingByKey.Setter.none (L : LinkingByKey A Group) : L.Setter Shown := ⟨⟨Empty, .pure .none, nofun, nofun⟩, nofun⟩
end
variable {C : Claims} {n most : ℕ} {ε ζ c : ℝ≥0∞} (small : ε + c * (1 / 2 ^ 250) ≤ ζ)
include small
theorem HashedScheme.hidesBySetting {X : HashedScheme 256 C} {S} (digests : ∀ pp, (X.digests pp).QueryBound n) (each : ∀ spec par d, let pp := X.derive spec par; Coinless n (X.argument pp d).index ∧ ∀ l, l.length ≤ most + 2 * n →
      let ζ t := if t ≤ most then ε + c * stuckAt l else 1
      HidesBy l (C.relation pp) (X.argument pp d) (upTo (X.requests par)) (fun f => ((S pp d).at f).toSimulator) ζ ∧ HidesBy l (C.relation pp).withLinks (X.linking pp d).argument (renewing (X.links par) (X.requests par) (X.turns par)) (fun f => ((S pp d).at f).linked) ζ) :
    X.HidesBySetting S fun t => if t ≤ most then ζ else 1 :=
  ⟨Family.bySetting (F := X.onInputs) (fun i => ⟨digests _, fun d => (each i.1 i.2 d).1⟩) small fun i d l le => ((each i.1 i.2 d).2 l le).1,
    Family.bySetting (F := X.onInputs.linked _) (fun i => ⟨digests _, fun d => (each i.1 i.2 d).1.map _⟩) small fun i d l le => Linking.Setter.linked_at _ ▸ ((each i.1 i.2 d).2 l le).2⟩
theorem Family.hidesBySetting {Input : Type} {Key Model Safeguards Request Shown : Input → Type} {F : Family 256 Key Model Safeguards Request} {R budget} (brief : F.Brief n) {S : F.Setter Shown}
    (each : ∀ i x l, l.length ≤ most + 2 * n → HidesBy l (R i) (F.argument i x) (budget i) (S i x).at fun t => if t ≤ most then ε + c * stuckAt l else 1) : F.HidesBySetting R budget S fun t => if t ≤ most then ζ else 1 :=
  ⟨bySetting brief small each, bySetting (F := F.counting budget) (fun i => ⟨(brief i).1, fun x => Coinless.map ((brief i).2 x) _⟩) small fun i x l le => counting_at (S i x) ▸ HidesBy.counting (each i x l le)⟩
attribute [local irreducible] HidesBy in
theorem HashedByKey.hidesBySetting {X : HashedByKey 256 C} {S} (digests : ∀ pp, (X.digests pp).QueryBound n) (each : ∀ spec par d, let pp := X.derive spec par; Coinless n (X.argument pp d).index ∧ ∀ l, l.length ≤ most + 2 * n →
      HidesBy l (C.relation pp).withLinks ((X.linking pp d).argument (X.group pp)) (byGroup (X.group pp) (X.turns par) fun g => renewing (X.links pp g) (X.requests pp g) (X.turns par)) (fun f => ((S pp d).at f).linked (X.group pp)) fun t => if t ≤ most then ε + c * stuckAt l else 1) :
    X.HidesBySetting S fun t => if t ≤ most then ζ else 1 :=
  ⟨Family.hidesBySetting small (F := X.onInputs) (fun i => ⟨digests _, fun d => (each i.1 i.2 d).1⟩) fun i d l le => HidesBy.coreByKey ((each i.1 i.2 d).2 l le),
    Family.hidesBySetting small (F := X.onInputs.byKey _ _) (fun i => ⟨digests _, fun d => (each i.1 i.2 d).1.map _⟩) fun i d l le => (congrArg (HidesBy l _ _ _ · _) (LinkingByKey.Setter.linked_at ..)).mpr ((each i.1 i.2 d).2 l le)⟩
end CommitAndProve.Preprocessing
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm)
open CommitAndProve.Preprocessing
open RandomizedOracleAlgorithm (run_toCommitAndProve)
local notation "Det" => DeterministicOracleAlgorithm
namespace CommitKeys
variable {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} (O : CommitKeys L)
def opened (S : Setter A Shown) : OracleAlgorithm 256 (Option ((O.argument.Keys × O.argument.Published) × S.State)) := S.start.bind fun started => started.elim (.pure none) fun a => (asking (S.set a.2) (O.opening a.1)).bind fun r => .pure (some (r, a.2))
def setter (S : L.Setter Shown) : O.linking.Setter Shown := { S with start := O.opened S.toSetter }
theorem setter_at (S : L.Setter Shown) (f) : (O.setter S).at f = O.simulator (S.at f) :=
  Linking.Setter.at_eq _ (run_then fun | none => rfl | some _ => ask_then fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl
variable {M : LinkingByKey A Group} (check : O.ModelKey × O.SafeguardsKey → Group → A.Commitment → A.Commitment → M.Link → M.LinkProof → Check Unit)
def setterByKey (S : M.Setter Shown) : (O.byKey M check).Setter Shown := { S with start := O.opened S.toSetter }
theorem setterByKey_at (S : M.Setter Shown) (f) : (O.setterByKey check S).at f = O.simulatorByKey check (S.at f) :=
  LinkingByKey.Setter.at_eq _ (run_then fun | none => rfl | some _ => ask_then fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ => rfl
end CommitKeys
section
variable {Mode Weights Safeguard Key : Type} (modes : Modes Mode Weights Safeguard ℕ) (part : Committed modes.Name Safeguard) (Fits : Mode → List Token → List Token → Prop) (provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode × ℕ)
  (P : LinkProgram (face Mode) (List ProofFiles) (List Bool × List ℕ) (List ℕ))
/-- Keyed.simulator over a program. -/
def setter : (linking modes part Fits provider key).Setter Unit where
  State := P.State × QueryLog × ℕ × ℕ
  start := (P.start.bind fun (commitment, files, state) => let one := files.headD CodeToy.Argument.noFiles
    .done (some (((((), ()), fun name => (key name, key name)), cut (headLength modes.model) (commitment, one.weights), cut (headLength part) (one.safeguardCommitment, one.safeguardWeights)), state, [], 0, 0))).toCommitAndProve
  set st := P.laid st.1
  prove := fun (state, log, batches, links) (name, request) _ => ((P.batch state (key name).1 [alone (key name).2 request] ([true], [0])).bind fun (file, package, state) =>
    (if request.bits.isSome then P.part state batches () request.bits.toList else .done (none, state)).bind fun (part, state) => .done (proofOf file.1 (package 0).2 part, state, log, batches + 1, links)).toCommitAndProve
  renew := fun (state, log, batches, links) => ((P.link state (links + 1)).bind fun (files, state) => .done (linkOf modes part files, state, log, batches, links + 1)).toCommitAndProve
theorem setter_at (turns f) : (setter modes part Fits provider key P).at f = unlogged modes part Fits provider key (P.at f) turns :=
  Linking.Setter.at_eq _ ((run_toCommitAndProve ..).trans (Ride.run_bind ..)) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => (run_toCommitAndProve ..).trans (ran_then fun _ => (Ride.run_bind ..).trans (by dsimp only; split <;> rfl))) fun _ => (run_toCommitAndProve ..).trans (Ride.run_bind ..)
end
section
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} (X : Sealing (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop)
  (provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode × ℕ) (index : Det (Key → Paths.Indexed Tag)) (S : (Indexed.directLinks part Fits provider place key).Setter Unit)
def Indexed.setter : (Indexed.linking X part Fits provider key index).Setter Unit where
  State := (Key → Paths.Indexed Tag) × (Sealed × Sealed) × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (asking (S.set st) index).bind fun made =>
    .pure (some (((((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)), files), made, (files.1.1, files.2.1), st))
  set st := S.set st.2.2
  prove := fun (made, heads, st) (name, request) _ => (S.prove st ((name, (made name).tag), request) ()).bind fun out =>
    (asking (S.set out.2) (Indexed.pasted X part (key name).1 (made name) heads.1 heads.2 out.1)).bind fun proof => .pure (proof, made, heads, out.2)
  renew := fun (made, heads, st) => (S.renew st).bind fun out => .pure (out.1, made, ((heads.1.1, out.1.1.1), (heads.2.1, out.1.1.2)), out.2)
theorem Indexed.setter_at (f) : (Indexed.setter X part Fits provider key index S).at f = Indexed.simulator X part Fits provider key index (S.at f) :=
  Linking.Setter.at_eq _ (run_then fun | none => rfl | some _ => ask_then fun _ _ => rfl) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => run_then fun _ => ask_then fun _ _ => rfl) fun _ => CommitAndProve.run_bind ..
def Late.setter : (Late.linking X part Fits provider key).Setter Unit where
  State := (Sealed × Sealed) × S.State
  start := S.start.bind fun o => .pure (o.map fun ((_, files), st) => (((((), ()), fun name => (key name, key name)), files), (files.1.1, files.2.1), st))
  set st := S.set st.2
  prove := fun (heads, st) (name, request) _ => (asking (S.set st) (X.make (key name).1)).bind fun made => (S.prove st ((name, made.tag), request) ()).bind fun out =>
    (asking (S.set out.2) (Indexed.pasted X part (key name).1 made heads.1 heads.2 out.1)).bind fun proof => .pure (((made.tag, made.sealed), proof), heads, out.2)
  renew := fun (heads, st) => (S.renew st).bind fun out => .pure (out.1, ((heads.1.1, out.1.1.1), (heads.2.1, out.1.1.2)), out.2)
theorem Late.setter_at (f) : (Late.setter X part Fits provider key S).at f = Late.simulator X part Fits provider key (S.at f) :=
  Linking.Setter.at_eq _ (CommitAndProve.run_bind ..) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => ask_then fun _ _ => run_then fun _ => ask_then fun _ _ => rfl) fun _ => CommitAndProve.run_bind ..
end
namespace Kits
variable {K : Kits} {Key : Type}
section
variable (provider : K.Provider) (key : Key → K.Place × ℕ)
/-- Keys and files, from what the service publishes. -/
def begun (published : K.wholeFace.Published) : (Kits.argument provider key).Keys × (Kits.argument provider key).Published := let one kit := (published kit).2.headD CodeToy.Argument.noFiles
  let model kit := cut (headLength (K.modes kit).model) ((published kit).1, (one kit).weights); let safeguard kit := cut (headLength (K.part kit)) ((one kit).safeguardCommitment, (one kit).safeguardWeights)
  ((((), ()), fun name => (key name, key name)), ((model · |>.1), (model · |>.2)), (safeguard · |>.1), (safeguard · |>.2))
variable (P : Star.Program K.wholeFace (Option (List Bool × List ℕ)) (Option (List ℕ)))
def linkSteps : List K.Kit → P.State → RandomizedOracleAlgorithm ((K.Kit → List ProofFiles) × P.State)
  | [], state => .done (fun _ => [], state)
  | kit :: rest, state => (P.batch state ⟨kit, none⟩ [] none).bind fun y => (linkSteps rest y.2.2).bind fun z => .done (Function.update z.1 kit ((y.1.bind Sum.getRight?).getD []), z.2)
theorem linkSteps_run (f) : ∀ l state, (linkSteps P l state).run f = linkTurns (P.at f) l state
  | [], _ => rfl
  | _ :: l, _ => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => (Ride.run_bind ..).trans (congrArg (PMF.bind · _) (linkSteps_run f l _))))
/-- Kits.simulator over a program. -/
def setter : (Kits.linking provider key).Setter Unit where
  State := P.State × QueryLog × ℕ
  start := (P.start.bind fun y => .done (some (begun provider key y.2.1, y.2.2, [], 0))).toCommitAndProve
  set st := P.laid st.1
  prove := fun (state, log, turns) (name, request) _ => ((P.batch state ⟨(key name).1.1, some (key name).1.2⟩ [alone (key name).2 request] (some ([true], [0]))).bind fun (file, package, state) =>
    (if request.bits.isSome then P.part state turns () (some request.bits.toList) else .done (none, state)).bind fun (part, state) =>
      .done (proofOf ((file.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)) ((package 0).bind (·.2)) part, state, log, turns + 1)).toCommitAndProve
  renew := fun (state, log, turns) => ((linkSteps P (List.finRange _) state).bind fun (files, state) => let link kit := linkOf (K.modes kit) (K.part kit) (files kit)
    .done (((link · |>.1), (link · |>.2)), state, log, turns + (K.last + 1))).toCommitAndProve
theorem setter_at (count f) : (setter provider key P).at f = unlogged provider key (P.at f) count :=
  Linking.Setter.at_eq _ ((run_toCommitAndProve ..).trans (Ride.run_bind ..)) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => (run_toCommitAndProve ..).trans (ran_then fun _ => (Ride.run_bind ..).trans (by dsimp only; split <;> rfl))) fun _ => (run_toCommitAndProve ..).trans ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (linkSteps_run ..)))
omit P
variable (Q : Star.Program K.slotFace (Option (List Bool × List ℕ)) (Option (List ℕ))) (seating : Seating K.Place)
/-- Kits.seatedByKit over a program. -/
def seatedSetter : (Kits.byKit provider key).Setter Unit where
  State := Q.State × QueryLog × ℕ
  start := (Q.start.bind fun y => .done (some (begun provider key y.2.1, y.2.2, [], 0))).toCommitAndProve
  set st := Q.laid st.1
  prove := fun (state, log, turn) (name, request) _ => let place := (key name).1; let x := alone (key name).2 request
    (RandomizedOracleAlgorithm.sample (seating.bound place x) fun r => let slot := seating.slot place x r
      (Q.batch state ⟨place.1, some place.2⟩ [x] (some ([true], [slot]))).bind fun (file, package, state) =>
        (if request.bits.isSome then Q.part state turn (some slot) (some request.bits.toList) else .done (none, state)).bind fun (part, state) =>
          .done (proofOf ((file.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)) ((package 0).bind (·.2)) part, state, log, turn + 1)).toCommitAndProve
  renew := fun kit (state, log, turn) => ((Q.batch state ⟨kit, none⟩ [] none).bind fun (file, _, state) => .done (linkOf (K.modes kit) (K.part kit) ((file.bind Sum.getRight?).getD []), state, log, turn + 1)).toCommitAndProve
theorem seatedSetter_at (count f) : (seatedSetter provider key Q seating).at f = seatedUnlogged provider key (Q.at f) seating count :=
  LinkingByKey.Setter.at_eq _ ((run_toCommitAndProve ..).trans (Ride.run_bind ..)) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => (run_toCommitAndProve ..).trans (congrArg _ (funext fun _ => ran_then fun _ => (Ride.run_bind ..).trans (by dsimp only; split <;> rfl)))) fun _ _ => (run_toCommitAndProve ..).trans (Ride.run_bind ..)
end
namespace Seals
variable (X : K.Seals) (provider : K.Provider) (key : Key → X.Place × ℕ) (index : Det (Key → Paths.Indexed X.Tag))
def core (S : Setter (Kits.argument provider (X.names key)) Unit) : Setter (X.argumentBy provider key index endRule) Unit where
  State := (Key → Paths.Indexed X.Tag) × Heads K × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (asking (S.set st) index).bind fun made =>
    .pure (some (((((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)), files), made, (files.1.1, files.2.1), st))
  set st := S.set st.2.2
  prove := fun (made, heads, st) (name, request) _ => (S.prove st ((name, (made name).tag), request) ()).bind fun out => (asking (S.set out.2) (X.pasted (key name).1 (made name) heads out.1)).bind fun proof => .pure (proof, made, heads, out.2)
def setter (S : (Kits.linking provider (X.names key)).Setter Unit) : (X.linking provider key index).Setter Unit :=
  ⟨core X provider key index S.toSetter, fun (made, heads, st) => (S.renew st).bind fun out => .pure (out.1, made, onLink heads out.1.1, out.2)⟩
theorem setter_at (S f) : (setter X provider key index S).at f = X.simulator provider key index (S.at f) :=
  Linking.Setter.at_eq _ (run_then fun | none => rfl | some _ => ask_then fun _ _ => rfl) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => run_then fun _ => ask_then fun _ _ => rfl) fun _ => CommitAndProve.run_bind ..
def setterByKit (S : (Kits.byKit provider (X.names key)).Setter Unit) : (X.byKit provider key index endRule).Setter Unit :=
  ⟨core X provider key index S.toSetter, fun kit (made, heads, st) => (S.renew kit st).bind fun out => .pure (out.1, made, onLinkAt heads kit out.1.1, out.2)⟩
theorem setterByKit_at (S f) : (setterByKit X provider key index S).at f = X.simulatorByKit provider key index (S.at f) :=
  LinkingByKey.Setter.at_eq _ (run_then fun | none => rfl | some _ => ask_then fun _ _ => rfl) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => run_then fun _ => ask_then fun _ _ => rfl) fun _ _ => CommitAndProve.run_bind ..
end Seals
variable (Y : K.Outers) (provider : Y.Made → K.Provider) (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag)) (S : (Outers.Own.linksBelow Y provider key index).Setter Unit)
open Outers.Own in
def Outers.Own.setterByKit : (Outers.Own.byKit Y provider key index).Setter Unit where
  State := (Files K × Files K) × S.State
  start := S.start.bind fun o => .pure (o.map fun ((below, (c, π), c', π'), st) => let files := (joined c π, joined c' π')
    ((keys Y provider key index below, ([(c 0).1], (some <| files.1 ·)), .ofFn fun master => (c' (K.keeper master)).1, (some <| files.2 ·)), files, st))
  set st := S.set st.2
  prove := fun (files, st) x shown => (S.prove st x shown).bind fun out => let kit := (key x.1).1.1; .pure (((files.1 kit, files.2 kit), out.1), files, out.2)
  renew := fun kit (files, st) => (S.renew kit st).bind fun out => .pure (out.1, files, out.2)
theorem Outers.Own.setterByKit_at (f) : (Outers.Own.setterByKit Y provider key index S).at f = Outers.Own.simulatorByKit Y provider key index (S.at f) :=
  LinkingByKey.Setter.at_eq _ (CommitAndProve.run_bind ..) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ => CommitAndProve.run_bind ..) fun _ _ => CommitAndProve.run_bind ..
variable (T : K.Steps) (model safeguards)
/-- Under the steps of another prover. -/
def Steps.ownSetter (S₀) : (T.ownNamed Y provider key index model safeguards S₀).linking.Setter Unit := let S := Outers.Own.setterByKit Y provider key index S; ⟨⟨S.State, S.start, S.set, S.prove⟩, S.renew⟩
theorem Steps.ownSetter_at (S₀ f) : (T.ownSetter Y provider key index S model safeguards S₀).at f = T.ownWith Y provider key index model safeguards S₀ (S.at f) :=
  congrArg (fun S : (Outers.Own.byKit Y provider key index).Simulator Unit => (⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩ : (T.ownNamed Y provider key index model safeguards S₀).linking.Simulator Unit)) (Outers.Own.setterByKit_at ..)
end Kits
end KL.Keyed
