-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetOnce.lean: zero knowledge of the single theorems for one setup, rooms and any keys, with picks after queries, by simulators that ask the oracle and set answers. After KL/PickedOnce. -/
import KL.PickedSetNode
import KL.PickedSetKits
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Once
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given HashCore.F128
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
open Lifetime (turns)
variable {l : QueryLog}
/-- With the seals that are set where the adversary asked before. -/
def setError [Lifetime] : ℝ≥0∞ := plainError + (4 * 2 ^ 24 * turns * (later + earlier) : ℕ) * (1 / 2 ^ 256)
theorem setError_le [Lifetime] : setError + 3 * (1 / 2 ^ 250) ≤ Lifetime.error (27 * 2 ^ 47) := by
  have : ((4 * 2 ^ 24 * turns * (later + earlier) : ℕ) * (1 / 2 ^ 256) : ℝ≥0∞) + Lifetime.error (25 * 2 ^ 47) ≤ Lifetime.error (27 * 2 ^ 47) := by rw [both_eq]; simp only [Indexed.Proof.most]; over_turns
  exact le_trans (by rw [setError, add_right_comm, add_comm]; exact add_le_add le_rfl plainError_le) this
theorem setSums [Lifetime] {links hashes : ℕ} (few : links ≤ 2 ^ 15) (m : hashes = 2 ^ 48 ∨ hashes = 2 ^ 51) {ρ : ℝ≥0∞} :
    linkBound links turns (later + earlier) hashes + (4 * 2 ^ 24 * turns * (later + earlier) : ℕ) * (1 / 2 ^ 256) + ρ + later * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + ρ + ρ ≤ setError + 3 * ρ :=
  le_of_eq_of_le (by ac_rfl) ((add_le_add (sumsAt few m (ρ := ρ)) (le_refl ((4 * 2 ^ 24 * turns * (later + earlier) : ℕ) * (1 / 2 ^ 256) : ℝ≥0∞))).trans_eq (by rw [setError, add_right_comm]))
def idle {M : Type} : LinkProgram (face M) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  ⟨⟨Unit, fun _ _ => none, .done (default, [], ()), fun _ _ _ _ => .done ((CodeToy.Argument.noFiles, default), default, ()), fun _ _ _ _ => .done (none, ())⟩, fun _ _ => .done ([], ())⟩
section
variable (S : Spun p128) (H : PairPlans) (x : Names S.Mode) (L : PairLinks) (trees n : ℕ) (first : S.Mode × Tag)
/-- innerAt, as a program. -/
def programAt (frames : Bool → Bytes) (W : S.Witnesses) (budget : LinkBudget) : LinkProgram (face (S.Mode × Tag)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  slotProgram ((S.named x).makeOnce frames).asExperimentStep (U := Spun.dressedTypes (S.tagged 0) H) (fun made => S.dressedTagged H W first trees (stamped S x made) n) (fun made => S.laterTagged H W L first trees (stamped S x made) n) budget
variable {S H x L n first} {tables : S.model.Weights → S.Bare → S.Witnesses} {model : S.model.Weights → Witness S.model} {W₀ : S.Witnesses} {w s round all certs tails}
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem closeFrom (c : S.Vouched round all) (h : S.Planned H W₀ certs tails) (own : S.MeetsAt H W₀.admits (tables w s) (w, s)) (F : S.Formed) (free : H.unkeyed) (links : L.passes S.toPair H)
    {tails' ε} (hopes : (S.after H L).hopeful S.atLink.toPair certs tails') (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε) {budget : LinkBudget} (room : budget.links * L.opens ≤ H.spare) (F' : S.FormedOnce) (small : S.slots ≤ 2 ^ 24) (frames first₀ count q more)
    (le : l.length + 2 ^ 42 ≤ more) : let trees := max S.forest S.atLink.forest
    Given.Close l (((programAt S H x L trees n first₀ frames W₀ budget).within budget).simulatorFrom (l.lookup ·)) ((running (.behind ((S.named x).makeOnce frames) (providerAt S H x L trees n first tables model)) budget w s).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakWithLinks fun batch => S.tells (tables w s) (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(W₀.admits ·.1), count, q, q⟩)
      (S.linkError H ε budget count (q + more) + (4 * 2 ^ 24 * count * (q + more) : ℕ) * (1 / 2 ^ 256) + stuckAt l + q * ((count * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) :=
  slotProgram_hides (U := Spun.dressedTypes (S.tagged 0) H) ((Spun.formedOnceNamed x F').few_make frames).queryBound (fun made => have k := Afterwards.spun (S.under (stamped S x made) n) H ((W₀.named _).tagged n) first₀ _ (le_max_left S.forest S.atLink.forest); ⟨fun _ => small, fun r m => ⟨k r m, fun _ => k _ m⟩⟩) (Mix.real_within _ budget) le (sure_links fun _ => ⟨_, rfl⟩)
    fun made => Spun.linkedFrom first (stamped S x made) n first₀ c h own F free links hopes rare room more count q q
end
namespace OneSetup
open Keyed.OneSetup (Planner PublicParameters Rules)
open Keyed.OneSetup.Proof Final.Proof
open Indexed.OneSetup.Proof (counted)
variable [Lifetime] {pp : PublicParameters}
def program (passes : pp.Passes) (x : Names pp.files.kernel.Mode) (n : ℕ) (frames : Bool → Bytes) : LinkProgram (face (pp.files.Places × Tag)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  if served : ∃ provider : Final.Provider passes.setup, provider.plans = pp.plans then let standIn := passes.setup.standIn pp.plans served
    programAt pp.files.kernel pp.planned x (pp.plans.links pp.files.schedules.pair) pp.trees n (standIn.somePlaces, someTag) frames standIn.tables (budget pp)
  else idle
attribute [local irreducible] Given.Close in
theorem closeBy {setup : Setup} (formed : setup.FormedOnce) (P : Final.Provider setup) {plans : Scrolls} (same : P.plans = plans) (routine : ∀ w s, Final.Routine setup plans s w) {model first budget} (renews : P.Renews budget) (w s x n frames) (le : l.length + 2 ^ 42 ≤ earlier) :
    let S := setup.kernel; let T := setup.schedules; let H := plans.plans T.pair; let L := plans.links T.pair; let trees := max S.forest S.atLink.forest
    Given.Close l (((programAt S H x L trees n (P.somePlaces, someTag) frames P.tables budget).within budget).simulatorFrom (l.lookup ·))
      ((running (.behind ((S.named x).makeOnce frames) (providerAt S H x L trees n first (fun w s => ((routine w s).tables :)) model)) budget w s).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakWithLinks fun batch => S.tells (routine w s).tables (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(setup.Admitted ·.1), turns, later, later⟩)
      (linkBound budget.links turns (later + earlier) (tier T.pair) + (4 * 2 ^ 24 * turns * (later + earlier) : ℕ) * (1 / 2 ^ 256) + stuckAt l + later * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  subst same
  obtain ⟨⟨-, u, v, -, y⟩, k⟩ := links_plain (S := setup.kernel) (planned P) renews.1 rfl rfl rfl renews.2.2.2 turns (later + earlier)
  have := closeFrom (x := x) (n := n) (first := first) (model := model) (tables := fun w s => (routine w s).tables) (checked setup.accepted).1 (plannedAll P).1 (ownMeets P (routine w s)) formed.1 (Final.Keyed.Proof.plansFree P) u v y renews.2.1 formed.2.1
    (Klv.honest_plain (S := setup.kernel) (planned P) rfl rfl rfl).2.2.2.2.1 frames (P.somePlaces, someTag) turns later _ le
  rw [show P.tables.admits = setup.Admitted from funext₂ fun _ _ => propext (P.admits ..)] at this
  exact Given.Close.mono this (add_le_add (add_le_add (add_le_add k le_rfl) le_rfl) le_rfl)
end OneSetup
namespace Rooms
open Keyed.Rooms (Planner PublicParameters)
open Indexed.Rooms (Tagged place modes)
open Keyed.Rooms.Proof (slots)
open Indexed.Rooms.Proof (told counted)
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds}
def programBelow (staff : rooms.Staff) (first : DeterministicOracleAlgorithm Stamps) (N : Stamps → Names staff.tagged.Mode) (budget : LinkBudget) : LinkProgram (face (Tagged rooms)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  slotProgram first.asExperimentStep (U := staff.tagged.best.dressedTypes) (G := rooms.Safeguard) (V := ℕ) (Z := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (protocol := fun made => (staff.tagged.best.named (N made)).firstAt)
    (fun made => Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (N made)) (fun made => Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (N made)) budget
attribute [local irreducible] Given.Close Sealed.FromTables in
theorem closeBy [Lifetime] (formed : rooms.FormedOnce) {w : rooms.Weights} {s : rooms.Safeguard} (C standIn : rooms.Staff) (same : standIn.plans = C.plans) {budget} (renews : C.Renews budget) {first : DeterministicOracleAlgorithm Stamps} (few : first.asExperimentStep.QueryBound (2 ^ 42)) (N : Stamps → Names (Σ i, (rooms.setup i).Places × Tag)) {t}
    (mix : Mix.Real first.asExperimentStep t fun made => Cards.Rooms.unruledUnder C.tagged C.links C.someTagged C.blank budget (N made) (w, s)) (le : l.length + 2 ^ 42 ≤ earlier) :
    Given.Close l (((programBelow standIn first N budget).within budget).simulatorFrom (l.lookup ·)) ((t.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) (leakWithLinks (C.tagged.best.tells (w, s)))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, later, later⟩)
      (linkBound budget.links turns (later + earlier) (2 ^ 51) + (4 * 2 ^ 24 * turns * (later + earlier) : ℕ) * (1 / 2 ^ 256) + stuckAt l + later * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  have across made : Sealed.FromTables (I := turnsAt C.tagged.Mode) earlier (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (N made)) (Cards.Rooms.unruledUnder C.tagged C.links C.someTagged C.blank budget (N made) (w, s))
      (leakWithLinks (C.tagged.best.tells (w, s))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, later, later⟩) (linkBound budget.links turns (later + earlier) (2 ^ 51)) := by
    obtain ⟨-, a, b⟩ := Rooms.Proof.steady C; have r := Final.Keyed.Proof.steady formed.1 C; have r₀ := Final.Keyed.Proof.steady formed.1 standIn; have e := Final.Keyed.Proof.idle formed.1 standIn
    generalize standIn.blank = z at e ⊢
    obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
    exact Cards.Rooms.acrossUnder (C := C.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := C.tagged.verdict) r r₀ a b e renews.1 renews.2.2 _ turns later later (w, s) _
  have k made r (m : standIn.tagged.Mode) : let h := Cards.Rooms.sideUnder standIn.tagged standIn.someTagged standIn.blank (N made); Later.Seated (h.seededTape m) fun t => h.strategy m h.blank r t [] :=
    Afterwards.seated _ (by exact fun _ => trivial) ((slots standIn ⟨m.1, m.2.1⟩).2.trans (by norm_num)) _ r
  exact slotProgram_hides (U := standIn.tagged.best.dressedTypes) (most := 2 ^ 24) few (fun made => ⟨fun m => (slots standIn ⟨m.1, m.2.1⟩).2, fun r m => ⟨k made r m, fun _ => k made _ m⟩⟩) mix le (sure_links fun _ => ⟨_, rfl⟩) across
end
end Rooms
namespace Any
open Keyed.Any (Planner PublicParameters)
open Late.Any (Tagged place modes)
open Keyed.Any.Proof (slots)
open Late.Any.Proof (told counted)
section
variable {Name : Type} {keys : Final.Keys Name}
def programBelow (staff : keys.Staff) (first : DeterministicOracleAlgorithm Stamps) (N : Stamps → Names staff.tagged.Mode) (budget : LinkBudget) : LinkProgram (face (Tagged keys)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  slotProgram first.asExperimentStep (U := staff.tagged.best.dressedTypes) (G := keys.Safeguard) (V := ℕ) (Z := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (protocol := fun made => (staff.tagged.best.named (N made)).firstAt)
    (fun made => Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (N made)) (fun made => Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (N made)) budget
attribute [local irreducible] Given.Close Sealed.FromTables in
theorem closeBy [Lifetime] (formed : keys.FormedOnce) {w : keys.Weights} {s : keys.Safeguard} (C standIn : keys.Staff) (same : standIn.plans = C.plans) {budget} (renews : C.Renews budget) {first : DeterministicOracleAlgorithm Stamps} (few : first.asExperimentStep.QueryBound (2 ^ 42)) (N : Stamps → Names (Σ i, (keys.setup i).Places × Tag)) {t}
    (mix : Mix.Real first.asExperimentStep t fun made => Cards.Rooms.unruledUnder C.tagged C.links C.someTagged C.blank budget (N made) (w, s)) (le : l.length + 2 ^ 42 ≤ earlier) :
    Given.Close l (((programBelow standIn first N budget).within budget).simulatorFrom (l.lookup ·)) ((t.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) (leakWithLinks (C.tagged.best.tells (w, s)))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, later, later⟩)
      (linkBound budget.links turns (later + earlier) (2 ^ 51) + (4 * 2 ^ 24 * turns * (later + earlier) : ℕ) * (1 / 2 ^ 256) + stuckAt l + later * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  have across made : Sealed.FromTables (I := turnsAt C.tagged.Mode) earlier (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (N made)) (Cards.Rooms.unruledUnder C.tagged C.links C.someTagged C.blank budget (N made) (w, s))
      (leakWithLinks (C.tagged.best.tells (w, s))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, later, later⟩) (linkBound budget.links turns (later + earlier) (2 ^ 51)) := by
    obtain ⟨-, a, b⟩ := Keys.Proof.steady C; have r := Final.Keys.Keyed.Proof.steady formed.1 C; have r₀ := Final.Keys.Keyed.Proof.steady formed.1 standIn; have e := Final.Keys.Keyed.Proof.idle formed.1 standIn
    generalize standIn.blank = z at e ⊢
    obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
    exact Cards.Rooms.acrossUnder (C := C.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := C.tagged.verdict) r r₀ a b e renews.1 renews.2.2 _ turns later later (w, s) _
  have k made r (m : standIn.tagged.Mode) : let h := Cards.Rooms.sideUnder standIn.tagged standIn.someTagged standIn.blank (N made); Later.Seated (h.seededTape m) fun t => h.strategy m h.blank r t [] :=
    Afterwards.seated _ (by exact fun _ => trivial) ((slots standIn ⟨m.1, m.2.1⟩).2.trans (by norm_num)) _ r
  exact slotProgram_hides (U := standIn.tagged.best.dressedTypes) (most := 2 ^ 24) few (fun made => ⟨fun m => (slots standIn ⟨m.1, m.2.1⟩).2, fun r m => ⟨k made r m, fun _ => k made _ m⟩⟩) mix le (sure_links fun _ => ⟨_, rfl⟩) across
end
end Any
end KL.Keyed.Once
