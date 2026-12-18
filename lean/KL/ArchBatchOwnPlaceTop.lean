-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchOwnPlaceTop.lean: in each scheme of KL.Arch.InBatches an honest part names its own place (KL/ArchBatchOwnPlace). A client's file holds the number of its slot, and a part without a file is refused. No error term.
Limits. It holds for the providers of the tops: by a rule, and drawn with keys. It speaks of the honest provider alone; what a cheating one can't do is OneAtEachPlace. -/
import KL.ArchBatchOwnPlace
import KL.ArchBatchSharedTop
import KL.ArchBatchAnyTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm mem_after mem_ended)
open CommitAndProve.Preprocessing
open Keyed.Proof.Serving
/-- Each file that the service gives to a client holds the client's number. -/
def Numbered {M : Type} (S : LinkingService (face M) (List ProofFiles)) : Prop :=
  ∀ state mode requests h, ∀ made ∈ ((S.batch state mode requests).run h).support, ∀ j < 2 ^ 32, ∀ file ∈ (made.2.1 j).2, number ((file.drop 1).take 4) = j
/-- The same of a step for a batch, where a part may lack its file. -/
def Marks {Sh St : Type} (step : OracleAlgorithm 256 ((Sh × (ℕ → Own)) × St)) : Prop := ∀ f, ∀ out ∈ (step.run f).support, ∀ i < 2 ^ 32, placeOf (out.1.2 i) = i ∨ (out.1.2 i).1 = []
namespace Proof.Placed
theorem honest {T : ServiceTypes} {G X : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G ℕ} (honest : Honest protocol X Tape ℕ) (secrets) (slot : ∀ mode (tape : Tape mode) j, honest.slot tape j = j)
    (state mode requests h) : ∀ made ∈ (((honest.service secrets).batch state mode requests).run h).support, ∀ j < 2 ^ 32, ∀ file ∈ (made.2.1 j).2, number ((file.drop 1).take 4) = j := by
  intro made m j lt file is
  obtain ⟨r, bitChecks⟩ := state
  obtain ⟨tape, -, m₁⟩ := mem_bind.1 m
  obtain ⟨files, u, m₂⟩ := mem_bind.1 m₁
  cases mem_pure.1 m₂
  rw [Ride.run_step] at u; cases (PMF.mem_support_pure_iff ..).1 u
  obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 is
  simp only [slot, Strategies.prove, Protocol.prove, evaluate_bind, evaluate_pure, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  rw [List.take_left' (by simp [littleEndian])]
  exact (CodeToy.number_littleEndian 4 j).trans (Nat.mod_eq_of_lt lt)
theorem ofHonest {Weights Safeguard : Type} {T : ServiceTypes} {G X : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G ℕ} {side : Weights → Safeguard → Honest protocol X Tape ℕ} {later secrets sample first model part has}
    (slot : ∀ w s mode (tape : Tape mode) j, (side w s).slot tape j = j) (w s) : Numbered ((Provider.ofHonest side later secrets sample first model part has).service w s) := by
  rintro ⟨now, state⟩ mode requests h made m
  obtain ⟨y, m', e⟩ := mem_bind.1 m; cases mem_pure.1 e
  rcases now with _ | ⟨n, f⟩
  · exact honest (side w s) (secrets w s) (slot w s) state mode requests h y m'
  · exact honest ((side w s).afterLink (later w s) n f) (secrets w s) (fun mode tape j => slot w s mode tape j) state mode requests h y m'
theorem behind {M X : Type} {first : RandomizedOracleAlgorithm X} {S : X → LinkingService (face M) (List ProofFiles)} (k : ∀ x, Numbered (S x)) : Numbered (.behind first S) := by
  intro state mode requests h made m
  obtain ⟨y, m', e⟩ := mem_bind.1 m; cases mem_pure.1 e; exact k _ _ _ _ _ y m'
theorem fromKeys {M W S A B : Type} {P : Provider M W S A B} {keys w s} (k : Numbered (P.service w s)) : Numbered ((P.fromKeys keys).service w s) := by
  intro state mode requests h made m
  obtain ⟨y, m', e⟩ := mem_bind.1 m; cases mem_pure.1 e; exact k _ _ _ _ y.1 (AsRun.Proof.derive_support _ _ _ _ _ y m')
theorem atPlace {package : ℕ → ℕ × Option Bytes} {i requests bits} (k : ∀ file ∈ (package i).2, number ((file.drop 1).take 4) = i) : placeOf (ownAt requests package bits i) = i ∨ (ownAt requests package bits i).1 = [] := by
  unfold placeOf ownAt; revert k; cases (package i).2
  exacts [fun _ => .inr rfl, fun k => .inl (k _ rfl)]
theorem after {Sh St Sh' St' : Type} {step : OracleAlgorithm 256 ((Sh × (ℕ → Own)) × St)} {rest : _ → OracleAlgorithm 256 ((Sh' × (ℕ → Own)) × St')} (k : Marks step) (same : ∀ f o, ∀ out ∈ ((rest o).run f).support, out.1.2 = o.1.2) : Marks (step.bind rest) :=
  fun f out m i lt => let ⟨o, u, v⟩ := mem_after m; same f o out v ▸ k f o u i lt
theorem ended {Sh St Sh' St' : Type} {step : OracleAlgorithm 256 ((Sh × (ℕ → Own)) × St)} {g : _ → Sh'} {g' : _ → St'} (k : Marks step) : Marks (step.bind fun o => .pure ((g o, o.1.2), g' o)) := after k fun _ _ _ m => mem_ended m ▸ rfl
theorem pasting {Sh St Sh' St' Z : Type} {step : OracleAlgorithm 256 ((Sh × (ℕ → Own)) × St)} {more : _ → OracleAlgorithm 256 Z} {g : Z → Sh'} {g' : _ → St'} (k : Marks step) : Marks (step.bind fun o => (more o).bind fun z => .pure ((g z, o.1.2), g' o)) :=
  after k fun _ _ _ m => let ⟨_, _, v⟩ := mem_after m; mem_ended v ▸ rfl
variable {M Mode Tag W S Key : Type} {modes : Modes M W S ℕ} {place : Mode × Tag → M} {part : Committed modes.Name S} {Fits : M → List Token → List Token → Prop}
theorem direct {P key} (k : ∀ w s, Numbered (P.service w s)) (mode st l) : Marks ((directBatches (Key := Key) modes part Fits P key).prove mode st l) := by
  intro f out m i lt
  obtain ⟨y, u, m₁⟩ := mem_bind.1 ((run_ruled f _) ▸ m :)
  obtain ⟨z, -, m₂⟩ := mem_bind.1 m₁; cases mem_pure.1 m₂
  exact atPlace (k _ _ _ _ _ _ y u i lt)
/-- **A part without a file is refused.** -/
theorem noFile {X : Sealing (Indexed.paired modes place)} {h mode sealed score model safeguard request} {proof : Keyed.Proof} (e : proof.client = []) : Check.at h (Indexed.checkRequest X part Fits mode sealed score model safeguard request proof) ≠ some () := fun yes => by
  obtain ⟨-, found, -, client, -⟩ := Indexed.Proof.request_iff.1 yes
  rw [e, asClient, Reading.at_whole, Reading.at_bind, Reading.at_read, if_neg (by simp)] at client
  cases client
theorem refused {f} {check : Check Unit} (no : ∀ h, Check.at h check ≠ some ()) : true ∉ ((decides check).run f).support := fun m => by
  rw [Keyed.Proof.Sound.run_decides] at m
  exact no _ (Keyed.Proof.Sound.isSome_unit.1 ((PMF.mem_support_pure_iff ..).1 m).symm)
theorem later {α : Type} {h} {first : Check α} {rest : α → Check Unit} (no : ∀ a, Check.at h (rest a) ≠ some ()) : Check.at h (first >>= rest) ≠ some () := fun yes =>
  let ⟨a, _, v⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans yes); no a v
variable {Y : Outer (Indexed.paired modes place)} {provider : (Bool → Paths.Indexed Tag) → Provider M W S modes.model.Randomness part.Randomness} {key : Key → Mode} (k : ∀ x w s, Numbered ((provider x).service w s))
include k
theorem ahead {index model safeguard inner count} : (batched Y part Fits provider key index model safeguard inner count).byKey.Numbers (2 ^ 32) := fun f _ _ _ out m i lt =>
  (pasting (g := id) (direct (P := .behind Y.make provider) (fun w s => behind (k · w s)) _ _ _) f out m i lt).imp_right fun e _ _ _ _ _ _ => ⟨refused fun _ => noFile e, fun _ => refused fun _ => noFile e⟩
theorem late {model safeguard inner count} : (Late.batched Y part Fits provider key model safeguard inner count).byKey.Numbers (2 ^ 32) := fun f _ _ _ out m i lt =>
  let ⟨made, _, m⟩ := mem_after m
  (pasting (g := ((made.tag, made.sealed), ·)) (direct (P := .behind Y.make provider) (fun w s => behind (k · w s)) _ _ _) f out m i lt).imp_right fun e _ _ _ _ _ _ => ⟨refused fun _ => later fun _ => noFile e, fun _ => refused fun _ => later fun _ => noFile e⟩
omit k
section
variable {K : Keyed.Kits} {Y : K.Outers}
theorem kitsDirect {P : K.Provider} {key : Key → K.Place} (k : ∀ w s kit, Numbered (P.service w s kit)) (pk st l) : Marks ((Kits.directBatches P key).prove pk st l) := by
  intro f out m i lt
  obtain ⟨y, u, m₁⟩ := mem_bind.1 ((run_ruled f _) ▸ m :)
  obtain ⟨z, -, m₂⟩ := mem_bind.1 m₁; cases mem_pure.1 m₂
  exact atPlace (k _ _ _ _ _ _ _ y u i lt)
theorem noFileAt {h vk c c' heads request} {proof : (Bytes × Bytes) × Keyed.Proof} (e : proof.2.client = []) : Check.at h (Keyed.Kits.Outers.Own.checkAt (Y := Y) vk c c' heads request proof) ≠ some () := later fun _ => later fun _ => noFile e
theorem kits {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place} {index model safeguards inner count} (k : ∀ x w s kit, Numbered ((provider x).service w s kit)) :
    (Kits.batched Y provider key index model safeguards inner count).Numbers (2 ^ 32) := fun f _ _ _ out m i lt =>
  (ended (pasting (g := id) (kitsDirect (P := .behind Y.make provider) (fun w s kit => behind (k · w s kit)) _ _ _)) f out m i lt).imp_right fun e _ _ _ _ _ _ => ⟨refused fun _ => noFileAt e, fun _ => refused fun _ => noFileAt e⟩
theorem steps {T : Kits.Steps K} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place} {index model safeguards inner count} (k : ∀ place st l, Marks (T.batch place st l)) :
    (T.batched Y provider key index model safeguards inner count).Numbers (2 ^ 32) := fun f _ _ _ out m i lt =>
  (ended (pasting (g := id) (k _ _ _)) f out m i lt).imp_right fun e _ _ _ _ _ _ => ⟨refused fun _ => noFileAt e, fun _ => refused fun _ => noFileAt e⟩
theorem kitsFromKeys {X count first keys} {p : Fin (count + 1) → X → K.Provider} (k : ∀ i x w s kit, Numbered ((p i x).service w s kit)) (place st l) : Marks ((Kits.Steps.fromKeys first p keys).batch place st l) := by
  intro f out m i lt
  obtain ⟨x, j, st, held⟩ := st
  obtain ⟨y, u, m₁⟩ := mem_bind.1 ((run_ruled f _) ▸ m :)
  obtain ⟨z, -, m₂⟩ := mem_bind.1 m₁; cases mem_pure.1 m₂
  exact atPlace (k _ _ _ _ _ _ _ _ _ y.1 (AsRun.Proof.derive_support _ _ _ _ _ y u) i lt)
variable {R : K.Root}
theorem rooted {T : Rooted.Steps R} {compare P} {key : Key → Y.seals.Place} {index rows safeguards inner count} (k : ∀ place st l, Marks (T.prove place st l)) :
    (Rooted.batched T compare P key index rows safeguards inner count).Numbers (2 ^ 32) := fun f _ _ _ out m i lt =>
  (ended (pasting (g := id) (k _ _ _)) f out m i lt).imp_right fun e _ _ _ _ _ _ => ⟨refused fun _ => later fun _ => later fun _ => later fun _ => noFileAt e, fun _ => refused fun _ => later fun _ => later fun _ => later fun _ => noFileAt e⟩
theorem rootedFromKeys {X count first keys} {D : R.Several X count} (k : ∀ i x w s kit, Numbered ((D.kits i x).service w s kit)) (place st l) : Marks ((Rooted.Steps.fromKeys D first keys).prove place st l) := by
  intro f out m i lt
  obtain ⟨x, j, st, held⟩ := st
  obtain ⟨y, u, m₁⟩ := mem_bind.1 ((run_ruled f _) ▸ m :)
  obtain ⟨z, -, m₂⟩ := mem_bind.1 m₁; cases mem_pure.1 m₂
  exact atPlace (k _ _ _ _ _ _ _ _ _ y.1 (AsRun.Proof.derive_support _ _ _ _ _ y u) i lt)
end
section
open KL.Klv KL.Final
theorem short (setup : Setup) {places l} (k : setup.Admitted places (List.map Asked.client l)) : l.length ≤ 2 ^ 32 :=
  (List.length_map _).ge.trans ((AsRun.Proof.short k).trans (slotted setup (places, someTag)).slots)
variable [Lifetime]
theorem forSetup {pp : Keyed.OneSetup.PublicParameters} {passes : pp.Passes} (rule : Keyed.OneSetup.Rule passes) (made w s) : Numbered ((Keyed.Once.OneSetup.provider rule made).service w s) := ofHonest (fun _ _ _ _ _ => rfl) w s
theorem forRooms {pp : Keyed.Rooms.PublicParameters} {passes : pp.Passes} (rule : passes.Rule) (made w s) : Numbered ((Keyed.Once.Rooms.serving passes rule made).service w s) := by
  rw [AsRun.Rooms.Proof.serving_eq made rule ⟨w⟩]; exact ofHonest (fun _ _ _ _ _ => rfl) w s
theorem forAny {pp : Keyed.Any.PublicParameters} {passes : pp.Passes} (rule : passes.Rule) (made w s) : Numbered ((Keyed.Once.Any.serving passes rule made).service w s) := by
  rw [AsRun.Any.Proof.serving_eq made rule ⟨w⟩]; exact ofHonest (fun _ _ _ _ _ => rfl) w s
omit [Lifetime] in
theorem forKit {J : Final.Beside} (rule : Keyed.Beside.Rule J) (kit N w s) : Numbered ((rule.namedAt kit N).service w s) :=
  let staff := (J.site kit).provider.toStaff; let C := staff.tagged.named N
  ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (first := staff.someTagged)
    (side := fun w s => Cards.Rooms.sideUnder (rule.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) N) (secrets := fun w (s : Keyed.Beside.Safeguards J) => (w.1 kit, s.1 kit)) (model := fun w => Once.modelProver C.S C.H { rule.model w kit with } (w.1 kit))
    (part := (C.firstAt staff.someTagged).safeguard.get rfl) (has := rfl) (later := fun w s => Cards.Rooms.renewalsUnder (rule.routines w s kit).tagged staff.links staff.someTagged (w.1 kit, s.1 kit) N)
    (sample := withSalts (CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32) (fun _ _ _ _ _ => rfl) w s
omit [Lifetime] in
theorem onTree {T : Keyed.Tree} (run : OnTree.Rules T) : ∀ keys place st l, Marks ((run.steps keys).prove place st l)
  | none, _, _, _ => kitsDirect (P := (run.providers.behind (Keyed.Beside.outers T.beside).make).kits) (fun w s kit => behind fun _ => behind fun i => forKit (run.kits i) kit _ w s) _ _ _
  | some _, _, _, _ => rootedFromKeys (D := run.several) (fun i _ w s kit => forKit (run.kits i) kit _ w s) _ _ _
end
end Proof.Placed
end KL.Keyed.InBatches
namespace KL.Arch.InBatches
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve.Architecture.FromKeyed (byKeyInBatches_names)
open KL.Keyed.InBatches (Asked Numbered)
open KL.Keyed.InBatches.Proof
namespace Proof
theorem movedNames {Mode Room Group W S Told : Type} [Inhabited Told] {X : BatchedByKey 256 Mode W S Asked Told Group} {room : Mode → Room} {placing : Placing room} {allows : Room → List Token → Bool} {P : RoomKeys X.argument room}
    (faithful : P.Faithful) {Admits : Mode → List ClientRequest → Prop} (k : X.Names fun mode l => Admits mode (l.map Asked.client)) : (X.moved (placing.seats allows) P).Names (placing.takes Admits) :=
  (k.moved (Q := placing.seats allows) faithful).mono fun _ _ y r le => (congrArg (Admits _) List.map_map).mpr (y r le)
variable [Lifetime]
theorem placeInSetup {providers : OneSetup.Providers} (k : ∀ pp passes x w s, Numbered ((providers pp passes x).service w s)) (placings planner) : (OneSetup.scheme providers placings planner).PartsNameTheirPlace :=
  byKeyInBatches_names fun pp => BatchedByKey.ifPasses_names fun passes => (movedNames (P := OneSetup.roomKeys passes.toPasses _) (Admits := pp.files.Admitted) (faithful fun _ _ => by rw [Keyed.InBatches.OneSetup.index, through_evaluate_bind]; rfl)
    ((Placed.ahead (modes := pp.files.tagged) (place := id) (k pp _)).names fun _ _ => Placed.short passes.toPasses.setup)).mono fun _ _ y => y.2
theorem placeInRooms {providers : Rooms.Providers} (k : ∀ pp passes x w s, Numbered ((providers pp passes x).service w s)) (placings planner) : (Rooms.scheme providers placings planner).PartsNameTheirPlace :=
  byKeyInBatches_names fun pp => BatchedByKey.ifPasses_names fun passes => (movedNames (P := Rooms.roomKeys passes.toPasses _) (Admits := pp.Admitted) (faithful fun _ _ => Arch.Proof.inRooms passes.rooms _ _ (by rfl))
    ((Placed.ahead (modes := Keyed.Indexed.Rooms.modes passes.rooms) (place := Keyed.Indexed.Rooms.place _) (k pp _)).names fun m _ y => Placed.short (passes.rooms.setup m.1) y.2)).mono fun _ _ y => y.2
theorem placeInAny {providers : Any.Providers} (k : ∀ pp passes x w s, Numbered ((providers pp passes x).service w s)) (placings planner) : (Any.scheme providers placings planner).PartsNameTheirPlace :=
  byKeyInBatches_names fun pp => BatchedByKey.ifPasses_names fun passes => (movedNames (P := Any.roomKeys passes.toPasses _) (Admits := pp.Admitted) (Arch.Proof.faithful_of fun _ => ⟨_, Keyed.CommitKeys.index_run rfl, fun _ => rfl⟩)
    ((Placed.late (modes := Keyed.Late.Any.modes passes.keys) (place := Keyed.Late.Any.place _) (k pp _)).names fun m _ y => Placed.short (passes.keys.setup m.1) y.2)).mono fun _ _ y => y.2
theorem shortInKits {pp : Keyed.OwnCounts.PublicParameters} (each : ∀ kit, (pp.kit kit).Passes) (place l) (y : Keyed.InBatches.Joined.hasRoom pp place l) : l.length ≤ 2 ^ 32 := Placed.short ((each place.1).rooms.setup place.2.1) y.2
theorem placeInKits {copies order} {steps : ∀ pp, pp.Passes copies → Shared.Steps pp} (k : ∀ pp passes, (steps pp passes).keys.Faithful ∧ (steps pp passes).below.Names (Keyed.InBatches.Joined.hasRoom pp)) (placings kept planner) :
    (Shared.scheme order steps placings kept planner).PartsNameTheirPlace :=
  byKeyInBatches_names fun pp => BatchedByKey.ifPasses_names fun passes => (movedNames (Admits := fun place => (pp.kit place.1).Admitted place.2) (k pp passes.once).1 (k pp passes.once).2).mono fun _ _ y => y.2
end Proof
variable [Lifetime]
/-- **An honest part names its own place**, for one setup and for rooms: by a rule, and with drawn tables and keys. -/
theorem partsNameTheirPlace :
    (∀ planner placings, (∀ rules, (OneSetup.scheme (OneSetup.byRule rules) placings planner).PartsNameTheirPlace) ∧ ∀ runs, (OneSetup.scheme (OneSetup.fromKeys runs) placings planner).PartsNameTheirPlace) ∧
    ∀ planner placings, (∀ rule, (Rooms.scheme (Rooms.byRule rule) placings planner).PartsNameTheirPlace) ∧ ∀ runs, (Rooms.scheme (Rooms.fromKeys runs) placings planner).PartsNameTheirPlace :=
  ⟨fun _ _ => ⟨fun _ => Proof.placeInSetup (fun _ _ => Placed.forSetup _) _ _, fun runs => Proof.placeInSetup (fun pp passes x w s => Placed.fromKeys (Placed.behind fun i => Placed.forSetup ((runs pp passes).rules i) x w s)) _ _⟩,
    fun _ _ => ⟨fun _ => Proof.placeInRooms (fun _ _ => Placed.forRooms _) _ _, fun runs => Proof.placeInRooms (fun pp passes x w s => Placed.fromKeys (Placed.behind fun i => Placed.forRooms ((runs pp passes).rules i) x w s)) _ _⟩⟩
theorem partsNameTheirPlace_forAnyKeys (planner placings) :
    (∀ rule, (Any.scheme (Any.byRule rule) placings planner).PartsNameTheirPlace) ∧ ∀ runs, (Any.scheme (Any.fromKeys runs) placings planner).PartsNameTheirPlace :=
  ⟨fun _ => Proof.placeInAny (fun _ _ => Placed.forAny _) _ _, fun runs => Proof.placeInAny (fun pp passes x w s => Placed.fromKeys (Placed.behind fun i => Placed.forAny ((runs pp passes).rules i) x w s)) _ _⟩
open Keyed.InBatches in
/-- **The same for kits that share a commitment**, with fresh draws and with keys, **and under a pinned root**, for every try. -/
theorem partsNameTheirPlace_forKits {copies order} :
    (∀ {kept} (provider : Joined.Provider copies order kept) placings planner, (Shared.scheme order (Shared.fresh provider) placings kept planner).PartsNameTheirPlace) ∧
    (∀ {kept} (provider : Joined.WithKeys.Provider copies order kept) placings planner, (Shared.scheme order (Shared.fromKeys provider) placings kept planner).PartsNameTheirPlace) ∧
    ∀ {kept} (provider : UnderRoot.Provider copies order kept) placings planner, (Rooted.scheme provider placings planner).PartsNameTheirPlace := by
  refine ⟨fun provider _ _ => Proof.placeInKits (fun pp passes => ⟨Joined.faithful provider passes, ?_⟩) _ _ _, fun provider _ _ => Proof.placeInKits (fun pp passes => ⟨Joined.WithKeys.faithful provider passes, ?_⟩) _ _ _,
    fun provider _ _ => byKeyInBatches_names fun pp => BatchedByKey.ifPasses_names fun passes => (Proof.movedNames (Admits := fun place => (pp.kits.kit place.1).Admitted place.2) (UnderRoot.faithful provider passes.once) ?_).mono fun _ _ y => y.2⟩
  · exact BatchedByKey.Numbers.inOrder (X := Joined.own passes (provider.rules pp passes)) (Placed.kits (Y := Keyed.Beside.outers passes.beside) fun _ w s kit => Placed.behind fun i => Placed.forKit (provider.rules pp passes i) kit _ w s) (Proof.shortInKits passes.each)
  · exact BatchedByKey.Numbers.inOrder (X := Joined.WithKeys.own passes (provider.rules pp passes) (provider.keys pp passes))
      (Placed.steps (Y := Keyed.Beside.outers passes.beside) (Placed.kitsFromKeys (p := fun i => (provider.rules pp passes i).onceProvider) fun i _ w s kit => Placed.forKit (provider.rules pp passes i) kit _ w s)) (Proof.shortInKits passes.each)
  · exact BatchedByKey.Numbers.inOrder (X := UnderRoot.own passes.once (provider.runs pp passes.once) (provider.keys pp passes.once))
      (Placed.rooted (R := passes.once.tree.rooted) (Y := Keyed.Beside.outers passes.once.tree.beside) (Placed.onTree _ _)) (Proof.shortInKits passes.once.each)
end KL.Arch.InBatches
