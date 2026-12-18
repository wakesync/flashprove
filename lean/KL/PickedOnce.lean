-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedOnce.lean: completeness and zero knowledge of the single theorems for one setup, for rooms and for any keys, where inputs and secrets are picked after queries. After KL/OnceSchemeSetup, OnceSchemeRooms and OnceSchemeKeys. -/
import KL.PickedWraps
import KL.OnceSchemeSetup
import KL.OnceSchemeRooms
import KL.OnceSchemeKeys
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open VerifiableInference.Given Picked
section
variable {Key Model Safeguards Request Shown : Type} {Passes : Prop} {keyed : Passes → Named 256 Key Model Safeguards Request Shown}
/-- A simulator where the indexer's check passes. -/
def Named.simulatorIf (S : ∀ passes, (keyed passes).linking.Simulator Shown) : (Named.ifPasses Passes keyed).linking.Simulator Shown :=
  if passes : Passes then cast (by rw [Named.ifPasses, dif_pos passes]) (S passes) else (Named.ifPasses Passes keyed).simulator
theorem Named.ifPasses_cases {S : ∀ passes, (keyed passes).linking.Simulator Shown} (P : ∀ X : Named 256 Key Model Safeguards Request Shown, X.linking.Simulator Shown → Prop) (yes : ∀ passes, P _ (S passes)) (no : P .refusing Named.refusing.simulator) : P _ (Named.simulatorIf S) := by
  have move {X Y : Named 256 Key Model Safeguards Request Shown} (e : X = Y) {a b} (u : a ≍ b) (k : P X a) : P Y b := by cases e; cases u; exact k
  by_cases passes : Passes
  · exact move (dif_pos passes).symm ((heq_of_eq (dif_pos passes : Named.simulatorIf S = _)).trans (cast_heq ..)).symm (yes passes)
  · exact move (dif_neg passes).symm ((heq_of_eq (dif_neg passes : Named.simulatorIf S = _)).trans (by rw [Named.ifPasses, dif_neg passes])).symm no
end
/-- The indexer asks few queries and draws no coins. -/
def Coinless {α : Type} (n : ℕ) (index : OracleAlgorithm 256 α) : Prop := index.QueryBound n ∧ ∀ f, ∃ keys, index.run f = .pure keys
theorem Coinless.map {α β : Type} {n} {index : OracleAlgorithm 256 α} (k : Coinless n index) (g : α → β) : Coinless n (index.bind fun a => .pure (g a)) :=
  ⟨Proof.queryBound_map _ _ _ k.1, fun f => let ⟨a, e⟩ := k.2 f; ⟨g a, by rw [run_bind, e, PMF.pure_bind]; rfl⟩⟩
/-- **All picks after queries**, from perfect completeness and from hiding with links after each short table. -/
theorem HashedScheme.servesAndHides {C : Claims} {X : HashedScheme 256 C} {S n most} {ε ζ c : ℝ≥0∞} (digests : ∀ pp, (X.digests pp).QueryBound n) (small : ε + c * (1 / 2 ^ 250) ≤ ζ)
    (each : ∀ spec par d, let pp := X.derive spec par; let L := X.linking pp d; let budget := renewing (X.links par) (X.requests par) (X.turns par)
      Coinless n (X.argument pp d).index ∧ (Completeness (C.relation pp) (X.argument pp d) (upTo (X.requests par)) 0 ∧ Completeness (C.relation pp).withLinks L.argument budget 0) ∧ ∀ l, l.length ≤ most + 2 * n →
        let ζ t := if t ≤ most then ε + c * stuckAt l else 1; HidesAt l (C.relation pp) (X.argument pp d) (upTo (X.requests par)) (S pp d l).toSimulator ζ ∧ HidesAt l (C.relation pp).withLinks L.argument budget (S pp d l).linked ζ) :
    X.ServesAndHides S 0 fun t => if t ≤ most then ζ else 1 :=
  have a : X.onInputs.Brief n := fun i => ⟨digests _, fun d => (each i.1 i.2 d).1⟩
  have b : (X.onInputs.linked (X.linking <| X.at' ·)).Brief n := fun i => ⟨digests _, fun d => (each i.1 i.2 d).1.map _⟩
  ⟨⟨Family.completeness a fun i d => (each i.1 i.2 d).2.1.1, picked a small fun i d l le => ((each i.1 i.2 d).2.2 l le).1⟩, Family.completeness b fun i d => (each i.1 i.2 d).2.1.2, picked b small fun i d l le => ((each i.1 i.2 d).2.2 l le).2⟩
/-- The same for arguments behind an indexer's check. -/
theorem Named.servesAndHides {C : Claims} {derive : C.Spec → C.Par → C.PublicParameters} {Passes : C.PublicParameters → Prop} {keyed : ∀ pp, Passes pp → Named 256 _ _ _ _ _} {requests links turns : C.Par → ℕ} {S : ∀ pp passes, Trace 256 → (keyed pp passes).linking.Simulator (C.Shown pp)}
    {n most} {ε ζ c : ℝ≥0∞} {β δ η} (small : ε + c * (1 / 2 ^ 250) ≤ ζ) (each : ∀ spec par passes, let pp := derive spec par; let X := keyed pp passes
      (Coinless n X.argument.index ∧ requests par ≤ turns par) ∧ X.Secure (C.relation pp) (requests par) (links par) (turns par) 0 β δ η ∧ ∀ l, l.length ≤ most + 2 * n →
        HidesAt l (C.relation pp).withLinks X.linking.argument (renewing (links par) (requests par) (turns par)) (S pp passes l).linked fun t => if t ≤ most then ε + c * stuckAt l else 1) :
    (Named.scheme derive (fun pp => .ifPasses (Passes pp) (keyed pp)) requests links turns).hashed.ServesAndHides (fun pp _ l => Named.simulatorIf (S pp · l)) 0 fun t => if t ≤ most then ζ else 1 := by
  refine HashedScheme.servesAndHides (n := n) (fun _ => trivial) small fun spec par _ => ⟨?_, ?_, fun l le => ?_⟩
  · exact Named.ifPasses_cases (S := (S _ · [])) (fun X _ => Coinless n X.argument.index) (fun p => (each spec par p).1.1) ⟨trivial, fun _ => ⟨_, rfl⟩⟩
  · exact have k := Named.ifPasses_secure fun p => (each spec par p).2.1; ⟨k.core.completeness, k.linked.completeness⟩
  exact Named.ifPasses_cases (fun X S => HidesAt l _ X.argument _ S.toSimulator _ ∧ HidesAt l _ X.linking.argument _ S.linked _) (fun p => have k := (each spec par p).2.2 l le; ⟨HidesAt.core (each spec par p).1.2 k, k⟩)
    ⟨HidesAt.refused rfl rfl, HidesAt.refused rfl (PMF.pure_map ..)⟩
end CommitAndProve.Preprocessing
namespace KL.Keyed.Once
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128 Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open Lifetime (turns)
variable {l : QueryLog}
theorem plainKeys {Key W G Rq : Type} {A : Argument 256 Key W G Rq} {L : Linking A} {O : CommitKeys L} {a b P} (below : Coinless a A.index) (plain : O.index.underRule endRule = O.index) (few : FewAlg O.index b P) : Coinless (a + b) O.argument.index := by
  refine ⟨?_, fun f => let ⟨o, e⟩ := below.2 f; by cases o; exacts [⟨none, by simp only [CommitKeys.argument, CommitAndProve.run_bind, e, PMF.pure_bind]; rfl⟩, ⟨_, CommitKeys.index_run e⟩]⟩
  have k {α β} {g : α → CommitAndProve.OracleAlgorithm 256 β} (u : ∀ x, (g x).QueryBound b) : ∀ (c : CommitAndProve.OracleAlgorithm 256 α) a, c.QueryBound a → (c.bind g).QueryBound (a + b) := fun c => by
    induction c with
    | pure x => exact fun a _ => Nat.add_comm .. ▸ Wraps.more _ (u x) a
    | query _ _ ih => rintro (_ | a) v; exacts [v.elim, by rw [Nat.add_right_comm]; exact fun r => ih r a (v r)]
    | sample _ _ ih => intro a v; have := fun r => ih r a (by cases a <;> exact v r); generalize a + b = m at this; cases m <;> exact this
  refine k (fun | none => by cases b <;> trivial | some _ => ?_) _ _ below.1
  simp only [Indexed.reading, plain]; exact CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ ((RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 few.queryBound)
theorem plainReading {α : Type} {d : DeterministicOracleAlgorithm α} {n P} (plain : d.underRule endRule = d) (few : FewAlg d n P) : Coinless n (Indexed.reading endRule d) :=
  ⟨by rw [Indexed.reading, plain]; exact (RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 few.queryBound, fun _ => ⟨_, Indexed.Proof.run_reading ..⟩⟩
theorem Coinless.more {α : Type} {a b} {c : CommitAndProve.OracleAlgorithm 256 α} (k : Coinless a c) (le : a ≤ b) : Coinless b c := ⟨Nat.add_sub_cancel' le ▸ Wraps.more _ k.1 _, k.2⟩
section
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {Y : Paths.Outer (Indexed.paired modes place)} {part Fits provider} {key : Key → Mode × ℕ} {n} (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make)
include once
theorem aheadPlain {index m} (plain : index.underRule endRule = index) (few : FewAlg index m Any) : Coinless (m + n) (ahead Y part Fits provider key index).argument.index :=
  plainKeys (P := Any) (.map (plainReading plain few) _) ((Proof.ruled_bind ..).trans (by rw [once.2]; rfl)) (Indexed.Proof.few_map _ once.1)
theorem latePlain : Coinless (0 + n) (late Y part Fits provider key).argument.index :=
  plainKeys (P := Any) ⟨trivial, fun _ => ⟨_, rfl⟩⟩ ((Proof.ruled_bind ..).trans (by rw [once.2]; rfl)) (Indexed.Proof.few_map _ once.1)
end
/-- The queries that the service meets after the commitments; those before are in the table. -/
abbrev later [Lifetime] : ℕ := 2 ^ 65 + turns * (15 * 2 ^ 46)
abbrev earlier [Lifetime] : ℕ := turns * 2 ^ 46 + 2 ^ 42
theorem both_eq [Lifetime] : later + earlier = Indexed.Proof.most + 2 ^ 42 := by unfold later earlier Indexed.Proof.most; omega
/-- The error without the searches that may fail. -/
def plainError [Lifetime] : ℝ≥0∞ := linkBound (2 ^ 15) turns (Indexed.Proof.most + 2 ^ 42) (2 ^ 51) + Indexed.Proof.most * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))
theorem plainError_le [Lifetime] : plainError + 3 * (1 / 2 ^ 250) ≤ Lifetime.error (25 * 2 ^ 47) := le_of_eq_of_le (by unfold plainError; ring) (Proof.sums le_rfl (.inr rfl))
theorem sumsAt [Lifetime] {links hashes : ℕ} (few : links ≤ 2 ^ 15) (m : hashes = 2 ^ 48 ∨ hashes = 2 ^ 51) {ρ : ℝ≥0∞} :
    linkBound links turns (later + earlier) hashes + ρ + later * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + ρ + ρ ≤ plainError + 3 * ρ := by
  have : hashes ≤ 2 ^ 51 := by omega
  have a : linkBound links turns (later + earlier) hashes ≤ linkBound (2 ^ 15) turns (Indexed.Proof.most + 2 ^ 42) (2 ^ 51) := by rw [both_eq]; simp only [linkBound]; gcongr
  have b : later ≤ Indexed.Proof.most := by unfold later Indexed.Proof.most; omega
  exact le_of_le_of_eq (by grw [a, b]) (by unfold plainError; ring)
section
variable (S : Spun p128) (H : PairPlans) (x : Names S.Mode) (L : PairLinks) (trees n : ℕ) (first : S.Mode × Tag)
/-- innerAt, begun on given answers. -/
def innerFrom (frames : Bool → Bytes) (W : S.Witnesses) (l : QueryLog) : LinkingSimulator (face (S.Mode × Tag)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  slotFrom ((S.named x).makeOnce frames).asExperimentStep (U := Spun.dressedTypes (S.tagged 0) H) (fun made => S.dressedTagged H W first trees (stamped S x made) n) (fun made => S.laterTagged H W L first trees (stamped S x made) n) l
variable {S H x L n first} {tables : S.model.Weights → S.Bare → S.Witnesses} {model : S.model.Weights → Witness S.model} {W₀ : S.Witnesses} {w s round all certs tails}
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem hidesFrom (c : S.Vouched round all) (h : S.Planned H W₀ certs tails) (own : S.MeetsAt H W₀.admits (tables w s) (w, s)) (F : S.Formed) (free : H.unkeyed) (links : L.passes S.toPair H)
    {tails' ε} (hopes : (S.after H L).hopeful S.atLink.toPair certs tails') (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε) {budget : LinkBudget} (room : budget.links * L.opens ≤ H.spare) (F' : S.FormedOnce) (small : S.slots ≤ 2 ^ 24) (frames first₀ count q more)
    (le : l.length + 2 ^ 42 ≤ more) : let trees := max S.forest S.atLink.forest
    Hidden l ((innerFrom S H x L trees n first₀ frames W₀ l).within budget) ((running (.behind ((S.named x).makeOnce frames) (providerAt S H x L trees n first tables model)) budget w s).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakWithLinks fun batch => S.tells (tables w s) (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(W₀.admits ·.1), count, q, q⟩)
      (S.linkError H ε budget count (q + more) + stuckAt l + q * ((count * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) :=
  slotFrom_hides (U := Spun.dressedTypes (S.tagged 0) H) ((Spun.formedOnceNamed x F').few_make frames).queryBound (fun _ _ => small) (Mix.real_within _ budget) le
    fun made => Spun.linkedFrom first (stamped S x made) n first₀ c h own F free links hopes rare room more count q q
end
namespace OneSetup
open Keyed.OneSetup (Planner PublicParameters Rules)
open Keyed.OneSetup.Proof Final.Proof
open Indexed.OneSetup.Proof (counted)
variable [Lifetime] {pp : PublicParameters}
def innerFrom (passes : pp.Passes) (x : Names pp.files.kernel.Mode) (n : ℕ) (frames : Bool → Bytes) (l : QueryLog) : LinkingSimulator (face (pp.files.Places × Tag)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  if served : ∃ provider : Final.Provider passes.setup, provider.plans = pp.plans then let standIn := passes.setup.standIn pp.plans served
    Once.innerFrom pp.files.kernel pp.planned x (pp.plans.links pp.files.schedules.pair) pp.trees n (standIn.somePlaces, someTag) frames standIn.tables l
  else Keyed.OneSetup.idle
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem hidesBy {setup : Setup} (formed : setup.FormedOnce) (P : Final.Provider setup) {plans : Scrolls} (same : P.plans = plans) (routine : ∀ w s, Final.Routine setup plans s w) {model first budget} (renews : P.Renews budget) (w s x n frames) (le : l.length + 2 ^ 42 ≤ earlier) :
    let S := setup.kernel; let T := setup.schedules; let H := plans.plans T.pair; let L := plans.links T.pair; let trees := max S.forest S.atLink.forest
    Hidden l ((Once.innerFrom S H x L trees n (P.somePlaces, someTag) frames P.tables l).within budget)
      ((running (.behind ((S.named x).makeOnce frames) (providerAt S H x L trees n first (fun w s => ((routine w s).tables :)) model)) budget w s).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakWithLinks fun batch => S.tells (routine w s).tables (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(setup.Admitted ·.1), turns, later, later⟩)
      (linkBound budget.links turns (later + earlier) (tier T.pair) + stuckAt l + later * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  subst same
  obtain ⟨⟨-, u, v, -, y⟩, k⟩ := links_plain (S := setup.kernel) (planned P) renews.1 rfl rfl rfl renews.2.2.2 turns (later + earlier)
  have := hidesFrom (x := x) (n := n) (first := first) (model := model) (tables := fun w s => (routine w s).tables) (checked setup.accepted).1 (plannedAll P).1 (ownMeets P (routine w s)) formed.1 (Final.Keyed.Proof.plansFree P) u v y renews.2.1 formed.2.1
    (Klv.honest_plain (S := setup.kernel) (planned P) rfl rfl rfl).2.2.2.2.1 frames (P.somePlaces, someTag) turns later _ le
  rw [show P.tables.admits = setup.Admitted from funext₂ fun _ _ => propext (P.admits ..)] at this
  exact Hidden.mono this (add_le_add (add_le_add k le_rfl) le_rfl)
/-- **The simulator**, begun on given answers. It reads no rule. -/
def simulatorFrom {passes : pp.Passes} (rule : Keyed.OneSetup.Rule passes) (l : QueryLog) : (keyed rule).linking.Simulator Unit :=
  let Y : Paths.Outer (Indexed.paired pp.files.tagged id) := pp.files.outer; let part := pp.files.safeguardPart; let Fits (_ : pp.files.Places × Tag) := pp.files.WellFormed
  let index := Indexed.OneSetup.index passes; let P := serving Y part (provider rule)
  (ahead Y part Fits (provider rule) pp.key index).simulator (Indexed.simulator Y.inner part Fits P pp.key index (Keyed.simulator pp.files.tagged part Fits P _ (innerFrom passes pp.files.kernel.ownNames pp.files.schedules.describe.length pp.files.onceFrame l) turns))
theorem hidesAt (passes : Passes pp) (rule : Keyed.OneSetup.Rule passes.toPasses) (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) :
    HidesAt l pp.relation.withLinks (keyed rule).linking.argument (renewing pp.par.links pp.par.requests turns) (simulatorFrom rule l).linked fun t => if t ≤ 2 ^ 64 then plainError + 3 * stuckAt l else 1 := by
  have formed := passes.formed; have c := checked passes.accepted; have := Lifetime.least
  have hidden := hiddenAt (l := l) (modes := pp.files.tagged) (part := pp.files.safeguardPart) (Fits := fun _ => pp.files.WellFormed) (provider := .behind pp.files.outer.make (provider rule)) (key := Indexed.OneSetup.Proof.names pp) (Valid := fun _ => pp.files.ValidOutput) (Admits := (pp.files.Admitted ·.1)) (IsVerdict := fun _ => pp.files.IsVerdict)
    (budget := budget pp) (turns := turns) (most := later) (tells := fun w s batch => pp.files.kernel.tells (rule.routine w s).tables (w, s) ⟨batch.mode.1, batch.members⟩) (inner := innerFrom passes.toPasses pp.files.kernel.ownNames pp.files.schedules.describe.length pp.files.onceFrame l)
    (Once.Proof.starts (Proof.starts rule)) (by unfold later; omega) (fun w _ => Indexed.OneSetup.Proof.takes w) (fun w s name => Keyed.OneSetup.Proof.told rule w s name.1) fun w s => by
      have some := served passes.toPasses w
      rw [innerFrom, dif_pos some]
      exact hidesBy (l := l) (setup := passes.toPasses.setup) formed _ some.choose_spec rule.routine (renews some.choose_spec) w s _ _ _ (by unfold earlier; omega)
  refine HidesAt.upTo (aheadAt (modes := pp.files.tagged) (place := id) (Y := pp.files.outer) (Valid := fun _ => pp.files.ValidOutput) (IsVerdict := fun _ => pp.files.IsVerdict) (Admits := pp.files.Admitted) (Valid' := fun _ => pp.files.ValidOutput) (IsVerdict' := fun _ => pp.files.IsVerdict) (Admits' := (pp.files.Admitted ·.1)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (Once.Proof.fewOnce formed.2.1 pp.files.onceFrame).1 (Once.Proof.fewPastesBy (x := pp.files.kernel.ownNames) · c.1.passes c.2.1 formed.2.1) hidden (counted (passes := passes.toPasses) formed.1)) fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega)]
  exact sumsAt passes.links.2.2 (Lifetime.tiers _)
theorem plain (passes : Passes pp) (rule : Keyed.OneSetup.Rule passes.toPasses) : Coinless (2 ^ 56) (keyed rule).argument.index :=
  Coinless.more (aheadPlain (modes := pp.files.tagged) (place := id) (Y := pp.files.outer) (Once.Proof.fewOnce passes.formed.2.1 pp.files.onceFrame) (Credit.Only.ruled (Q := Any) ((Final.Keyed.Proof.plainIndex passes.formed.1 _).seq fun _ _ => trivial))
    (counted (passes := passes.toPasses) passes.formed.1).1) (by norm_num)
end OneSetup
namespace Rooms
open Keyed.Rooms (Planner PublicParameters)
open Indexed.Rooms (Tagged place modes)
open Keyed.Rooms.Proof (slots)
open Indexed.Rooms.Proof (told counted)
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds}
def innerBelow (staff : rooms.Staff) (first : DeterministicOracleAlgorithm Stamps) (N : Stamps → Names staff.tagged.Mode) (l : QueryLog) : LinkingSimulator (face (Tagged rooms)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  slotFrom first.asExperimentStep (U := staff.tagged.best.dressedTypes) (G := rooms.Safeguard) (V := ℕ) (Z := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (protocol := fun made => (staff.tagged.best.named (N made)).firstAt)
    (fun made => Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (N made)) (fun made => Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (N made)) l
attribute [local irreducible] ZeroKnowledgeAtValuesBy Sealed.FromTables in
theorem hidesBy [Lifetime] (formed : rooms.FormedOnce) {w : rooms.Weights} {s : rooms.Safeguard} (C standIn : rooms.Staff) (same : standIn.plans = C.plans) {budget} (renews : C.Renews budget) {first : DeterministicOracleAlgorithm Stamps} (few : first.asExperimentStep.QueryBound (2 ^ 42)) (N : Stamps → Names (Σ i, (rooms.setup i).Places × Tag)) {t}
    (mix : Mix.Real first.asExperimentStep t fun made => Cards.Rooms.unruledUnder C.tagged C.links C.someTagged C.blank budget (N made) (w, s)) (le : l.length + 2 ^ 42 ≤ earlier) :
    Hidden l ((innerBelow standIn first N l).within budget) ((t.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) (leakWithLinks (C.tagged.best.tells (w, s)))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, later, later⟩)
      (linkBound budget.links turns (later + earlier) (2 ^ 51) + stuckAt l + later * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  have across made : Sealed.FromTables (I := turnsAt C.tagged.Mode) earlier (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (N made)) (Cards.Rooms.unruledUnder C.tagged C.links C.someTagged C.blank budget (N made) (w, s))
      (leakWithLinks (C.tagged.best.tells (w, s))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, later, later⟩) (linkBound budget.links turns (later + earlier) (2 ^ 51)) := by
    obtain ⟨-, a, b⟩ := Rooms.Proof.steady C; have r := Final.Keyed.Proof.steady formed.1 C; have r₀ := Final.Keyed.Proof.steady formed.1 standIn; have e := Final.Keyed.Proof.idle formed.1 standIn
    generalize standIn.blank = z at e ⊢
    obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
    exact Cards.Rooms.acrossUnder (C := C.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := C.tagged.verdict) r r₀ a b e renews.1 renews.2.2 _ turns later later (w, s) _
  exact slotFrom_hides (U := standIn.tagged.best.dressedTypes) (most := 2 ^ 24) few (fun _ m => (slots standIn ⟨m.1, m.2.1⟩).2) mix le across
end
variable [Lifetime] {pp : PublicParameters}
def innerFrom (passes : pp.Passes) (l : QueryLog) : LinkingSimulator (face (Tagged passes.rooms)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  if some : Nonempty pp.Weights then innerBelow (passes.staff some) passes.rooms.outer.make passes.rooms.namesAt l else Keyed.OneSetup.idle
/-- **The simulator**, begun on given answers. It reads no rule. -/
def simulatorFrom (passes : pp.Passes) (rule : passes.Rule) (l : QueryLog) : (keyed passes rule).linking.Simulator Unit :=
  let Y : Paths.Outer (Indexed.paired (modes passes.rooms) (place _)) := passes.rooms.outer; let part := (pp.room 0).safeguardPart; let Fits (m : Tagged passes.rooms) := (pp.room m.1).WellFormed
  let P := Once.serving Y part (serving passes rule); let index := Indexed.Rooms.index passes.rooms fun name : pp.Key => name.1.1
  (ahead Y part Fits (serving passes rule) pp.key index).simulator (Indexed.simulator Y.inner part Fits P pp.key index (Keyed.simulator (modes passes.rooms) part Fits P _ (innerFrom passes l) turns))
theorem hidesAt (passes : Passes pp) (rule : passes.toPasses.Rule) (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) :
    HidesAt l pp.relation.withLinks (keyed passes.toPasses rule).linking.argument (renewing pp.par.links pp.par.requests turns) (simulatorFrom passes.toPasses rule l).linked fun t => if t ≤ 2 ^ 64 then plainError + 3 * stuckAt l else 1 := by
  let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := passes.formed; have := Lifetime.least; have := Lifetime.most
  let P := serving passes.toPasses rule; let part := (pp.room 0).safeguardPart; let Fits (m : Tagged rooms) := (pp.room m.1).WellFormed
  let names (name : pp.Key × Tag) : Tagged rooms × ℕ := (place rooms ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let flat (m : Tagged rooms) : pp.Mode := ⟨m.1, m.2.1⟩; let Admitted := pp.Admitted
  have e some x : P x = provider (rule some) x := dif_pos some
  have e' some : innerFrom passes.toPasses l = _ := dif_pos some
  have renews some : (passes.toPasses.staff some).Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  have begins x : Starts (P x) := fun w => (e ⟨w⟩ x ▸ Proof.starts (rule ⟨w⟩) x : Starts (P x)) w
  let own w s := Rooms.Proof.adopting ((rule ⟨w⟩).routine w s)
  have service x w s : ((P x).service w s).within budget = (own w s).bareAt budget x (w, s) := by rw [e ⟨w⟩, ← Final.Rooms.Once.At.adopted]; rfl
  have fit w s (m : Tagged rooms) l (k : Admitted (flat m) l) := Rooms.Proof.fitted (own w s) (flat m) (w, s) l (absurd · k.1) k.2
  have takes w s : Takes names (pp.Valid <| flat ·) (Admitted <| flat ·) ((own w s).tagged.Fits (w, s)) w := fun name _ _ k => (Final.Keyed.Proof.fits formed.1 ..).2 (fit w s (names name).1 _ k)
  let A := rooms.setup 0
  have c := Final.Proof.checked A.accepted; have F := (formed.2 0).1.2.1
  have hidden := hiddenAt (l := l) (modes := modes rooms) (part := part) (provider := .behind rooms.outer.make P) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) (most := later) (inner := innerFrom passes.toPasses l)
    (tells := fun w s => (own w s).tagged.best.tells (w, s)) (Once.Proof.starts begins) (by unfold later; omega) takes
    (fun w s name request v ok => (told (own w s) name.1.1 name.2 (fit w s (names name).1 _ ok) v.1.2).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked).2) fun w s => by
      rw [e' ⟨w⟩]
      exact hidesBy (l := l) formed (own w s) (passes.toPasses.staff ⟨w⟩) rfl (renews ⟨w⟩) (Once.Proof.fewOnce F A.onceFrame).1.queryBound _ ((funext (service · w s) ▸ Mix.real_within (fun x => (P x).service w s) budget : Mix.Real _ _ fun x => (own w s).bareAt budget x (w, s))) (by unfold earlier; omega)
  refine HidesAt.upTo (aheadAt (modes := modes rooms) (place := place rooms) (Y := rooms.outer) (part := part) (provider := P) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (Admitted <| flat ·))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (Once.Proof.fewOnce F A.onceFrame).1 (Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := rooms.fronts 0) · c.1.passes c.2.1 F) hidden ⟨Proof.fewIndex formed _, (counted formed.1 fun name : pp.Key => name.1.1).2⟩) fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega)]
  exact sumsAt passes.links.2 (.inr rfl)
theorem plain (passes : Passes pp) (rule : passes.toPasses.Rule) : Coinless (2 ^ 56) (keyed passes.toPasses rule).argument.index := let rooms := passes.rooms
  Coinless.more (aheadPlain (modes := modes rooms) (place := place rooms) (Y := rooms.outer) (Once.Proof.fewOnce (passes.formed.2 0).1.2.1 (rooms.setup 0).onceFrame)
    (Credit.Only.ruled (Q := Any) ((Credit.Only.each fun i _ => Final.Keyed.Proof.plainIndex (passes.formed.1 i).1 _).seq fun _ _ => trivial)) (Proof.fewIndex passes.formed _)) (by norm_num)
end Rooms
namespace Any
open Keyed.Any (Planner PublicParameters)
open Late.Any (Tagged place modes)
open Keyed.Any.Proof (slots)
open Late.Any.Proof (told counted)
section
variable {Name : Type} {keys : Final.Keys Name}
def innerBelow (staff : keys.Staff) (first : DeterministicOracleAlgorithm Stamps) (N : Stamps → Names staff.tagged.Mode) (l : QueryLog) : LinkingSimulator (face (Tagged keys)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  slotFrom first.asExperimentStep (U := staff.tagged.best.dressedTypes) (G := keys.Safeguard) (V := ℕ) (Z := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (protocol := fun made => (staff.tagged.best.named (N made)).firstAt)
    (fun made => Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (N made)) (fun made => Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (N made)) l
attribute [local irreducible] ZeroKnowledgeAtValuesBy Sealed.FromTables in
theorem hidesBy [Lifetime] (formed : keys.FormedOnce) {w : keys.Weights} {s : keys.Safeguard} (C standIn : keys.Staff) (same : standIn.plans = C.plans) {budget} (renews : C.Renews budget) {first : DeterministicOracleAlgorithm Stamps} (few : first.asExperimentStep.QueryBound (2 ^ 42)) (N : Stamps → Names (Σ i, (keys.setup i).Places × Tag)) {t}
    (mix : Mix.Real first.asExperimentStep t fun made => Cards.Rooms.unruledUnder C.tagged C.links C.someTagged C.blank budget (N made) (w, s)) (le : l.length + 2 ^ 42 ≤ earlier) :
    Hidden l ((innerBelow standIn first N l).within budget) ((t.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) (leakWithLinks (C.tagged.best.tells (w, s)))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, later, later⟩)
      (linkBound budget.links turns (later + earlier) (2 ^ 51) + stuckAt l + later * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  have across made : Sealed.FromTables (I := turnsAt C.tagged.Mode) earlier (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (N made)) (Cards.Rooms.unruledUnder C.tagged C.links C.someTagged C.blank budget (N made) (w, s))
      (leakWithLinks (C.tagged.best.tells (w, s))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, later, later⟩) (linkBound budget.links turns (later + earlier) (2 ^ 51)) := by
    obtain ⟨-, a, b⟩ := Keys.Proof.steady C; have r := Final.Keys.Keyed.Proof.steady formed.1 C; have r₀ := Final.Keys.Keyed.Proof.steady formed.1 standIn; have e := Final.Keys.Keyed.Proof.idle formed.1 standIn
    generalize standIn.blank = z at e ⊢
    obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
    exact Cards.Rooms.acrossUnder (C := C.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := C.tagged.verdict) r r₀ a b e renews.1 renews.2.2 _ turns later later (w, s) _
  exact slotFrom_hides (U := standIn.tagged.best.dressedTypes) (most := 2 ^ 24) few (fun _ m => (slots standIn ⟨m.1, m.2.1⟩).2) mix le across
end
variable [Lifetime] {pp : PublicParameters}
def innerFrom (passes : pp.Passes) (l : QueryLog) : LinkingSimulator (face (Tagged passes.keys)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  if some : Nonempty pp.Weights then innerBelow (passes.staff some) passes.keys.outer.make passes.keys.namesAt l else Keyed.OneSetup.idle
/-- **The simulator**, begun on given answers. It reads no rule. -/
def simulatorFrom (passes : pp.Passes) (rule : passes.Rule) (l : QueryLog) : (keyed passes rule).linking.Simulator Unit :=
  let Y : Paths.Outer (Indexed.paired (modes passes.keys) (place _)) := passes.keys.outer; let part := (pp.publicFiles pp.base).safeguardPart; let Fits (m : Tagged passes.keys) := (pp.publicFiles m.1).WellFormed
  let P := Once.serving Y part (serving passes rule)
  (late Y part Fits (serving passes rule) pp.key).simulator (Late.simulator Y.inner part Fits P pp.key (Keyed.simulator (modes passes.keys) part Fits P _ (innerFrom passes l) turns))
theorem hidesAt (passes : Passes pp) (rule : passes.toPasses.Rule) (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) :
    HidesAt l pp.relation.withLinks (keyed passes.toPasses rule).linking.argument (renewing pp.par.links pp.par.requests turns) (simulatorFrom passes.toPasses rule l).linked fun t => if t ≤ 2 ^ 64 then plainError + 3 * stuckAt l else 1 := by
  let keys := passes.keys; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := passes.formed; have := Lifetime.least; have := Lifetime.most
  let P := serving passes.toPasses rule; let part := (pp.publicFiles pp.base).safeguardPart; let Fits (m : Tagged keys) := (pp.publicFiles m.1).WellFormed
  let names (name : pp.Key × Tag) : Tagged keys × ℕ := (place keys ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let flat (m : Tagged keys) : pp.Mode := ⟨m.1, m.2.1⟩; let Admitted := pp.Admitted
  have e some x : P x = provider (rule some) x := dif_pos some
  have e' some : innerFrom passes.toPasses l = _ := dif_pos some
  have renews some : (passes.toPasses.staff some).Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  have begins x : Starts (P x) := fun w => (e ⟨w⟩ x ▸ Proof.starts (rule ⟨w⟩) x : Starts (P x)) w
  let own w s := Keys.Proof.adopting ((rule ⟨w⟩).routine w s)
  have service x w s : ((P x).service w s).within budget = (own w s).bareAt budget x (w, s) := by rw [e ⟨w⟩, ← Final.Keys.Once.Serve.adopted]; rfl
  have fit w s (m : Tagged keys) l (k : Admitted (flat m) l) := Keys.Proof.fitted (own w s) (flat m) (w, s) l (absurd · k.1) k.2
  have takes w s : Takes names (pp.Valid <| flat ·) (Admitted <| flat ·) ((own w s).tagged.Fits (w, s)) w := fun name _ _ k => (Final.Keys.Keyed.Proof.fits formed.1 ..).2 (fit w s (names name).1 _ k)
  let A := keys.setup keys.base
  have c := Final.Proof.checked A.accepted; have F := (formed.2 keys.base).1.2.1
  have hidden := hiddenAt (l := l) (modes := modes keys) (part := part) (provider := .behind keys.outer.make P) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) (most := later) (inner := innerFrom passes.toPasses l)
    (tells := fun w s => (own w s).tagged.best.tells (w, s)) (Once.Proof.starts begins) (by unfold later; omega) takes
    (fun w s name request v ok => (told (own w s) name.1.1 name.2 (fit w s (names name).1 _ ok) v.1.2).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked).2) fun w s => by
      rw [e' ⟨w⟩]
      exact hidesBy (l := l) formed (own w s) (passes.toPasses.staff ⟨w⟩) rfl (renews ⟨w⟩) (Once.Proof.fewOnce F A.onceFrame).1.queryBound _ ((funext (service · w s) ▸ Mix.real_within (fun x => (P x).service w s) budget : Mix.Real _ _ fun x => (own w s).bareAt budget x (w, s))) (by unfold earlier; omega)
  refine HidesAt.upTo (lateAt (modes := modes keys) (place := place keys) (Y := keys.outer) (part := part) (provider := P) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (Admitted <| flat ·))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (Once.Proof.fewOnce F A.onceFrame).1 (Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := keys.fronts keys.base) · c.1.passes c.2.1 F) hidden someTag (counted formed.1)) fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47) + 2 ^ 48) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega)]
  exact sumsAt passes.links.2 (.inr rfl)
theorem plain (passes : Passes pp) (rule : passes.toPasses.Rule) : Coinless (2 ^ 56) (keyed passes.toPasses rule).argument.index := let keys := passes.keys
  Coinless.more (latePlain (modes := modes keys) (place := place keys) (Y := keys.outer) (Once.Proof.fewOnce (passes.formed.2 keys.base).1.2.1 (keys.setup keys.base).onceFrame)) (by norm_num)
end Any
end KL.Keyed.Once
