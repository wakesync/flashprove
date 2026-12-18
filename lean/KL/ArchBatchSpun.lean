-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchSpun.lean: completeness and zero knowledge of batches whose verifier holds the index, for one setup and for rooms: by one rule, and by drawn rules with all draws from keys. After KL/KeyedGRunSecure. -/
import KL.ArchBatchServes
import KL.ArchBatchWrap
import KL.KeyedGRunSecure
noncomputable section
namespace KL.Keyed.InBatches
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open CommitAndProve (BatchOf)
open CommitAndProve.Preprocessing
open Keyed.Once (stamped providerAt)
open AsRun (Begins)
open Lifetime (turns)
open scoped ENNReal Classical
namespace Proof
open AsRun.Proof InBatches.Proof.Hides
theorem real_asking {I : Interface} {F X Ask : Type} (first : RandomizedOracleAlgorithm X) (s : X → LinkingService I F) (budget ask) (cut : Ask → I.Part → I.Part) :
    Mix.Real first (((LinkingService.behind first s).within budget).asking ask cut) fun x => ((s x).within budget).asking ask cut := by
  refine Mix.real_of (fun x σ => (σ.1, ⟨x, σ.2⟩)) (fun h => ?_) (fun h x σ m l => ?_) fun h x σ i a => ?_
  · simp only [Service.asking, LinkingService.within, LinkingService.behind, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  · simp only [Service.asking, LinkingService.within, LinkingService.behind]; split; swap; · exact Eq.symm (PMF.pure_map ..)
    cases m <;> simp only [bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  · simp only [Service.asking, LinkingService.within, LinkingService.behind]; cases batchAt σ.1 i
    · exact Eq.symm (PMF.pure_map ..)
    simp only [Option.elim_some, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
theorem stillBehind {M W S A B X : Type} {first : DeterministicOracleAlgorithm X} {p : X → Provider M W S A B} (k : ∀ x, Begins (p x)) (w s) : ((Provider.behind first p).service w s).Still := by
  rintro ⟨x, σ⟩ i a
  obtain ⟨q, e⟩ := (k x w s).2.1 σ i a
  exact ⟨q, by simp only [Provider.behind, LinkingService.behind, e]; rfl⟩
attribute [local irreducible] ZeroKnowledgeBy in
/-- As AsRun.Proof.hides, for one provider with fresh draws. -/
theorem hidesBehind {T : ServiceTypes} {G Z X W S A B : Type} {Tape : T.Mode → Type} {protocol : X → T.Mode → Protocol T.Weights G ℕ} (honest : ∀ x, Honest (protocol x) Z Tape ℕ) (later : ∀ x, LinkStrategies (protocol x) Z Tape)
    {first : DeterministicOracleAlgorithm X} {p : X → Provider T.Mode W S A B} {budget w s most more turns q tells admits ε} (small : ∀ x mode, (protocol x mode).slots ≤ most) (few : first.asExperimentStep.QueryBound more)
    (still : ∀ x, (((p x).service w s).within budget).Still)
    (zk : ∀ x, Sealed.FromTables more (fun table => ((honest x).linkingSimulator (later x) table).within budget) (((p x).service w s).within budget) (leakWithLinks tells) (Limits.withLinks ⟨admits, turns, q, q + turns⟩) ε) :
    ZeroKnowledgeBy (ServiceSimulator.behind first.asExperimentStep fun x table => (honest x).slotsSimulator (later x) table budget).perAsk (bySlot (.behind first p) budget w s) (slotLeak (leakWithLinks tells)) (Limits.withLinks ⟨admits, turns, q, q⟩)
      (ε + (q + turns * most : ℕ) * ((turns * most : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 250) :=
  (Mix.hides (real_asking _ (fun x => (p x).service w s) budget () slotPart) (Mix.ideal_behind fun x table => ((honest x).slotsSimulator (later x) table budget).perAsk) (Sealed.hides few fun x l le =>
    OwnSlot.hides_bySlot (honest x) (later x) (l.lookup ·) budget most (small x) (limits := Limits.withLinks ⟨admits, turns, q, q⟩) (parts := q) (still x) (.withLinks _) (zk x l le))).underRule endRule_rare
theorem sums [Lifetime] {links hashes : ℕ} (few : links ≤ 2 ^ 15) (m : hashes = 2 ^ 48 ∨ hashes = 2 ^ 51) : let most := Indexed.Proof.most
    linkBound links turns (most + 2 ^ 42) hashes + (most + turns * 2 ^ 24 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ Lifetime.error (25 * 2 ^ 47) := by
  obtain rfl | rfl := m <;> (simp only [linkBound, Indexed.Proof.most]; grw [few]; over_turns)
/-- Two more steps cost 2^-250 each; with keys this is AsRun.Proof.back. -/
theorem back [Lifetime] : let ζ := Lifetime.error (25 * 2 ^ 47); ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ := by
  intro ζ
  have two : 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ := le_trans (by rw [add_assoc _ (1 / 2 ^ 250)]; exact le_add_self) (sums (links := 0) (by omega) (.inl rfl))
  rw [tsub_add_cancel_of_le (ENNReal.le_sub_of_add_le_right (by finiteness) two), tsub_add_cancel_of_le (le_self_add.trans two)]
theorem less {a ζ : ℝ≥0∞} (k : a + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ) : a ≤ ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 := ENNReal.le_sub_of_add_le_right (by finiteness) (ENNReal.le_sub_of_add_le_right (by finiteness) k)
theorem asksFit [Lifetime] : turns * 2 ^ 24 ≤ Indexed.Proof.most := by have : turns * 2 ^ 24 ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega
theorem client_at {batch : BatchOf Asked} {m} (mem : m ∈ batch.marked) : (batch.requests.map Asked.client)[m.2]? = some m.1.client := (List.getElem?_map ..).trans (congrArg _ (request_at mem))
theorem length_eq (batch : BatchOf Asked) : (batch.requests.map Asked.client).length = batch.length := by simp [BatchOf.requests]
end Proof
/-- The marked requests are right. -/
def Right {W S : Type} (Valid : W → List Token → List Token → Prop) (IsVerdict : W → S → List Token → List Token → ℕ → Prop) (w : W) (s : S) (batch : BatchOf Asked) : Prop :=
  ∀ m ∈ batch.marked, let prompt := m.1.score :: m.1.words; Valid w prompt m.1.reply ∧ ∀ bits ∈ m.1.bits, IsVerdict w s prompt m.1.reply bits
variable [Lifetime]

/-! ## One setup -/

namespace OneSetup.Proof
open Keyed.OneSetup (PublicParameters)
open Keyed.OneSetup.Proof Final.Proof AsRun.Proof InBatches.Proof InBatches.Proof.Hides
open Keyed.Once.OneSetup (provider)
variable {pp : PublicParameters} {passes : pp.Passes} {Key : Type} {key : Key → pp.files.Places} {R : Relation Key pp.files.Weights pp.files.Safeguard (BatchOf Asked) Unit}
variable (key R) in
/-- What is asked is admitted, and its marked requests are right. -/
def Asks : Prop := ∀ w s name batch, R.holds name w s batch → R.takes name batch → pp.files.Admitted (key name) (batch.requests.map Asked.client) ∧ Right pp.files.ValidOutput pp.files.IsVerdict w s batch
omit [Lifetime] in
theorem asks : Asks key (batchRelation key (fun _ => pp.files.ValidOutput) (fun _ => pp.files.IsVerdict) pp.files.Admitted) := fun _ _ _ _ a b => ⟨b, a⟩
/-- Drawn rules, with all draws from keys. -/
abbrev drawn {count} (rules : Fin (count + 1) → Keyed.OneSetup.Rule passes) (keys : KeyPlan (Turn (pp.files.Places × Tag) pp.files.Weights pp.files.Safeguard)) (made : Stamps) :
    Provider (pp.files.Places × Tag) pp.files.Weights pp.files.Safeguard pp.files.tagged.model.Randomness pp.files.safeguardPart.Randomness := (Provider.drawn fun i => provider (rules i) made).fromKeys keys
theorem told (P : Final.Provider passes.setup) {w s} {m : pp.files.Places × Tag} {batch : BatchOf Asked} (ok : pp.files.Admitted m.1 (batch.requests.map Asked.client)) (right : Right pp.files.ValidOutput pp.files.IsVerdict w s batch) :
    InBatches.Told (fun batch => pp.files.kernel.tells P.tables (w, s) ⟨batch.mode.1, batch.members⟩) m batch := by
  refine ⟨pp.files.kernel.reports P.tables (w, s) m.1 (batch.requests.map Asked.client), ?_, fun x mem b asked => ?_⟩
  · simp only [Spun.tells, marked_eq, members_eq]; simp only [List.map_map (l := batch.marked), Function.comp_def]
    exact congrArg (fun l => PMF.pure ((l, _), _)) (List.map_congr_left fun x mem => decide_eq_true ((relation_iff passes.setup w ..).2 (right x mem).1))
  · have sits := client_at mem
    have lt : x.2 < pp.files.schedules.slots := (List.getElem?_eq_some_iff.1 sits).1.trans_le (AsRun.Proof.short ok)
    have k := (shownRight P w s _ _ ok x.2 lt).2; rw [textAt sits] at k
    refine (List.getElem?_map.trans (congrArg _ (List.getElem?_range lt))).trans (congrArg some ((P.verdicts ..).trans ?_))
    exact (oneVerdict passes.setup w s (right x mem).1.1).unique (k (right x mem).1) ((right x mem).2 b asked)
theorem few (P : Final.Provider passes.setup) {m} {batch : BatchOf Asked} (ok : pp.files.Admitted m (batch.requests.map Asked.client)) : batch.length ≤ 2 ^ 24 :=
  ((length_eq batch).ge.trans (AsRun.Proof.short ok)).trans (Klv.honest_plain (S := passes.setup.kernel) (planned P) rfl rfl rfl).2.2.2.2.1
section
variable {setup : Setup} (formed : setup.FormedOnce) (P : Final.Provider setup) {plans : Scrolls} (same : P.plans = plans) (routine : ∀ w s, Final.Routine setup plans s w) {model first budget} (renews : P.Renews budget) (w s)
include formed same renews
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesBy (q) : let S := setup.kernel; let T := setup.schedules; let H := plans.plans T.pair; let L := plans.links T.pair; let trees := max S.forest S.atLink.forest; let n := T.describe.length; let one := (P.somePlaces, someTag)
    let p := providerAt S H S.ownNames L trees n first (fun w s => (routine w s).tables) model
    (∀ x, Begins (p x)) → ZeroKnowledgeBy (ServiceSimulator.behind ((S.named S.ownNames).makeOnce setup.onceFrame).asExperimentStep fun made table => let N := stamped S S.ownNames made
        (S.dressedTagged H P.tables one trees N n).slotsSimulator (S.laterTagged H P.tables L one trees N n) table budget).perAsk
      (bySlot (.behind setup.outer.make p) budget w s) (slotLeak (leakWithLinks fun batch => S.tells P.tables (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(setup.Admitted ·.1), turns, q, q⟩)
      (linkBound budget.links turns (q + 2 ^ 42) (tier T.pair) + (q + turns * 2 ^ 24 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 250) := by
  subst same
  intro S T H L trees n one p begins
  obtain ⟨⟨-, u, v, -, y⟩, le⟩ := links_plain (S := setup.kernel) (planned P) renews.1 rfl rfl rfl renews.2.2.2 turns (q + 2 ^ 42)
  have c := (checked setup.accepted).1
  refine hidesBehind (T := Spun.dressedTypes (S.tagged 0) H) (fun made => S.dressedTagged H P.tables one trees (stamped S S.ownNames made) n) (fun made => S.laterTagged H P.tables L one trees (stamped S S.ownNames made) n)
    (fun _ _ => (Klv.honest_plain (S := setup.kernel) (planned P) rfl rfl rfl).2.2.2.2.1) ((Spun.formedOnceNamed S.ownNames formed.2.1).few_make _).queryBound (fun x => still_within (begins x w s).2.1 _) fun x => ?_
  have := fromLe (Spun.linkedFrom first (stamped S S.ownNames x) n one c (plannedAll P).1 (ownMeets P (routine w s)) formed.1 (Final.Keyed.Proof.plansFree P) u v y renews.2.1 (2 ^ 42) turns q (q + turns)) le
  rw [ownTells P, show P.tables.admits = setup.Admitted from funext₂ fun _ _ => propext (P.admits ..)] at this
  exact this
end
variable (formed : pp.files.FormedOnce) (asked : Asks key R)
include formed asked
theorem completeBy {ι} (rules : ι → Keyed.OneSetup.Rule passes) (made : Stamps) {P} (X : Follows P fun i => provider (rules i) made) (opened : Opens (modes := pp.files.tagged) (part := pp.files.safeguardPart) P) :
    Completeness (withTags Tag R).withLinks (directLinked (Paths.held pp.files.tagged (pp.files.outer.direct made)) (Paths.Direct.part (pp.files.outer.direct made true) pp.files.safeguardPart) (fun _ => pp.files.WellFormed) P (tagged id key)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most
  refine directServes (modes := Paths.held pp.files.tagged (pp.files.outer.direct made)) (part := Paths.Direct.part (pp.files.outer.direct made true) pp.files.safeguardPart) (Valid := fun _ => pp.files.ValidOutput) (IsVerdict := fun _ => pp.files.IsVerdict)
    (budget := budget pp) (admits := fun _ _ _ => (pp.files.Admitted ·.1)) X rfl (fun i => Keyed.Once.OneSetup.Proof.starts (rules i) made) opened (fun i => AsRun.OneSetup.Proof.inOrder made (rules i)) ⟨passes.requests.1, by omega⟩
    (fun _ w s name => asked w s name.1) (fun _ _ _ => ⟨(passes.first, someTag), Keyed.OneSetup.Proof.idle _⟩) (fun _ _ _ _ valid => valid.1) (fun _ w s _ _ _ _ valid => (oneVerdict passes.setup w s valid.1).unique) fun i w s => ?_
  obtain ⟨P, same⟩ := served passes w
  exact Keyed.Once.OneSetup.Proof.servesBy (setup := passes.setup) formed P same (rules i).routine (renews same) w s made _
theorem complete (rule : Keyed.OneSetup.Rule passes) (made : Stamps) : Completeness (withTags Tag R).withLinks (directLinked (Paths.held pp.files.tagged (pp.files.outer.direct made)) (Paths.Direct.part (pp.files.outer.direct made true) pp.files.safeguardPart)
    (fun _ => pp.files.WellFormed) (provider rule made) (tagged id key)).argument (renewing pp.par.links pp.par.requests turns) 0 :=
  completeBy formed asked (fun _ => rule) made (.same _) (Keyed.Once.OneSetup.Proof.opens rule made)
omit formed asked in
theorem openedFromKeys {count} (rules : Fin (count + 1) → Keyed.OneSetup.Rule passes) (keys made) : Opens (modes := pp.files.tagged) (part := pp.files.safeguardPart) (drawn rules keys made) := opensFromKeys fun i => Keyed.Once.OneSetup.Proof.opens (rules i) made
theorem completeFromKeys {count} (rules : Fin (count + 1) → Keyed.OneSetup.Rule passes) (keys made) : Completeness (withTags Tag R).withLinks (directLinked (Paths.held pp.files.tagged (pp.files.outer.direct made)) (Paths.Direct.part (pp.files.outer.direct made true) pp.files.safeguardPart)
    (fun _ => pp.files.WellFormed) (drawn rules keys made) (tagged id key)).argument (renewing pp.par.links pp.par.requests turns) 0 :=
  completeBy formed asked rules made (.fromKeys _ keys) (openedFromKeys rules keys made)
omit formed in
theorem hiddenBy {P ζ} {T : _ → _ → Service (slotTurns _)} (X : ∀ w s hash, Mirrors P (budget pp) w s (T w s) hash) (hides : ∀ w s, let stand := passes.setup.standIn pp.plans (served passes w)
      ZeroKnowledgeBy (AsRun.OneSetup.inner passes).perAsk (T w s) (slotLeak (leakWithLinks fun batch => pp.files.kernel.tells stand.tables (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(pp.files.Admitted ·.1), turns, Indexed.Proof.most, Indexed.Proof.most⟩) ζ) :
    ZeroKnowledge (withTags Tag R).withLinks (directLinked pp.files.tagged pp.files.safeguardPart (fun _ => pp.files.WellFormed) P (tagged id key)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator pp.files.tagged _ _ P (tagged id key) (AsRun.OneSetup.inner passes) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ else 1 :=
  directHides (budget := budget pp) X (admits := fun _ _ => (pp.files.Admitted ·.1)) asksFit (fun w s name batch a b => let k := asked w s name.1 batch a b; let stand := passes.setup.standIn pp.plans (served passes w)
    ⟨⟨k.1, few stand k.1⟩, told stand k.1 k.2⟩) hides
theorem hidden (rule : Keyed.OneSetup.Rule passes) : let P := Provider.behind pp.files.outer.make (provider rule)
    ZeroKnowledge (withTags Tag R).withLinks (directLinked pp.files.tagged pp.files.safeguardPart (fun _ => pp.files.WellFormed) P (tagged id key)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator pp.files.tagged _ _ P (tagged id key) (AsRun.OneSetup.inner passes) turns).linked fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine hiddenBy asked (Mirrors.plain (modes := pp.files.tagged) (part := pp.files.safeguardPart) (Keyed.Once.Proof.starts (Keyed.Once.OneSetup.Proof.starts rule)) (stillBehind (AsRun.OneSetup.Proof.begins rule)) _) fun w s => ?_
  have some := served passes w
  have k := hidesBy (setup := passes.setup) formed _ some.choose_spec rule.routine (renews some.choose_spec) w s Indexed.Proof.most (AsRun.OneSetup.Proof.begins rule)
  rw [AsRun.OneSetup.inner, dif_pos some]
  exact ZeroKnowledgeBy.mono' k (less (InBatches.Proof.sums passes.links.2.2 (Lifetime.tiers _)))
theorem hiddenFromKeys {count} (rules : Fin (count + 1) → Keyed.OneSetup.Rule passes) (keys) : let P := Provider.behind pp.files.outer.make (drawn rules keys)
    ZeroKnowledge (withTags Tag R).withLinks (directLinked pp.files.tagged pp.files.safeguardPart (fun _ => pp.files.WellFormed) P (tagged id key)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator pp.files.tagged _ _ P (tagged id key) (AsRun.OneSetup.inner passes) turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine hiddenBy asked (Mirrors.derived (modes := pp.files.tagged) (part := pp.files.safeguardPart) (first := pp.files.outer.make) (p := fun i => provider (rules i)) (keys := keys) (fun i => AsRun.OneSetup.Proof.begins (rules i)) _) fun w s => ?_
  have some := served passes w
  obtain ⟨a, u, b, v, k⟩ := AsRun.OneSetup.Proof.hidesBy (setup := passes.setup) formed _ some.choose_spec (fun i => (rules i).routine) (renews some.choose_spec) w s keys Indexed.Proof.most fun i => AsRun.OneSetup.Proof.begins (rules i)
  rw [AsRun.OneSetup.inner, dif_pos some]
  exact ZeroKnowledgeBy.mono' k (less (AsRun.Proof.sums passes.links.2.2 (Lifetime.tiers _) u v))
end OneSetup.Proof

/-! ## Rooms -/

namespace Rooms.Proof
open Keyed.Rooms (PublicParameters)
open Keyed.Rooms.Proof (right slots)
open Keyed.Once.Rooms (serving)
open Indexed.Rooms (Tagged place modes)
open AsRun.Rooms.Proof (own service fit across begins starts inOrder opens)
open AsRun.Proof InBatches.Proof InBatches.Proof.Hides
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} {w : rooms.Weights} {s : rooms.Safeguard}
theorem told (C : rooms.Staff) (m : rooms.Places) (tag) {batch : BatchOf Asked} (fits : C.troupe.Fits (w, s) m (batch.requests.map Asked.client))
    (ok : Right (fun w : rooms.Weights => (rooms.setup m.1).ValidOutput (w.at m.1)) (fun w (s : rooms.Safeguard) => (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) w s batch) :
    InBatches.Told (C.tagged.best.tells (w, s)) (place rooms (m, tag)) batch := by
  have rel x (mem : x ∈ batch.marked) := (Final.Rooms.Proof.relation_iff C w m.1 m.2 _ _).2 (ok x mem).1
  refine ⟨C.tagged.best.reports (w, s) (place rooms (m, tag)) (batch.requests.map Asked.client), ?_, fun x mem b is => ?_⟩
  · simp only [Troupe.tells, marked_eq, members_eq]; simp only [List.map_map (l := batch.marked), Function.comp_def]
    exact congrArg (fun l => PMF.pure ((l, _), _)) (List.map_congr_left fun x mem => decide_eq_true (rel x mem))
  have sits := client_at mem
  have lt := (List.getElem?_eq_some_iff.1 sits).1.trans_le (fits.met []).1
  have r := (Final.Rooms.Proof.steady C).1.1; have k := r.1 [] (w, s); have c := k.each m.1
  have shown := Guarded.verdict_at _ _ _ c.passes c.rights (k.branch m.1 w) (fits.met []) lt
  have e := (r.2 m.1 (C.troupe.S.full s.1 (C.troupe.W.index [] (w, s))) (clip_clip _ _)).2 m.2 w.1
  erw [Guarded.bare_full (S := C.troupe.S) s] at e
  dsimp only at shown; rw [textAt sits] at shown
  have good : C.troupe.best.right (w, s) m x.1.client.prompt x.1.client.output (C.troupe.best.verdict m (w, s) (System.texts (batch.requests.map Asked.client)) x.2) := Eq.mp (congrFun₃ e _ _ _).symm (shown (rel x mem))
  exact (List.getElem?_map.trans (congrArg _ (List.getElem?_range lt))).trans (congrArg some ((Final.Proof.oneVerdict _ _ _ (ok x mem).1.1).unique (right C good) ((ok x mem).2 b is)))
theorem few (C : rooms.Staff) (m : rooms.Places) {batch : BatchOf Asked} (fits : C.troupe.Fits (w, s) m (batch.requests.map Asked.client)) : batch.length ≤ 2 ^ 24 := ((length_eq batch).ge.trans (fits.met []).1).trans (slots C m).2
end
variable {pp : PublicParameters} {Key ι : Type} {key : Key → pp.Mode} {R : Relation Key pp.Weights pp.Safeguard (BatchOf Asked) Unit}
variable (key R) in
/-- **What is asked fits the tables of each rule**, also in a first room, and its marked requests are right. -/
def Asks {passes : pp.Passes} (rules : ι → passes.Rule) : Prop := ∀ w s name batch, R.holds name w s batch → R.takes name batch →
  (∀ i, (own (rules i) w s).troupe.Fits (w, s) (key name) (batch.requests.map Asked.client)) ∧ Right (pp.Valid (key name)) (pp.IsVerdict (key name)) w s batch
theorem asks {passes : pp.Passes} (rules : ι → passes.Rule) : Asks key (batchRelation key pp.Valid pp.IsVerdict pp.Admitted) rules := fun w s _ _ a b => ⟨fun i => fit (rules i) w s _ _ b, a⟩
abbrev drawn {passes : pp.Passes} {count} (rules : Fin (count + 1) → passes.Rule) (keys : KeyPlan (Turn (Tagged passes.rooms) pp.Weights pp.Safeguard)) (made : Stamps) :
    Provider (Tagged passes.rooms) pp.Weights pp.Safeguard (modes passes.rooms).model.Randomness (pp.room 0).safeguardPart.Randomness := (Provider.drawn fun i => serving passes (rules i) made).fromKeys keys
theorem openedFromKeys {passes : pp.Passes} {count} (rules : Fin (count + 1) → passes.Rule) (keys made) : Opens (modes := modes passes.rooms) (part := (pp.room 0).safeguardPart) (drawn rules keys made) := opensFromKeys fun i => opens made (rules i)
variable (passes : Keyed.Once.Rooms.Passes pp)
theorem completeBy {rules : ι → passes.toPasses.Rule} (asked : Asks key R rules) (made : Stamps) {P} (X : Follows P fun i => serving passes.toPasses (rules i) made) (opened : Opens (modes := modes passes.rooms) (part := (pp.room 0).safeguardPart) P) :
    let D := passes.rooms.outer.direct made
    Completeness (withTags Tag R).withLinks (directLinked (Paths.held (modes passes.rooms) D) (Paths.Direct.part (D true) (pp.room 0).safeguardPart) (fun m => (pp.room m.1).WellFormed) P (tagged (place passes.rooms) key)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most; have formed := passes.formed
  intro D; let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; let flat := AsRun.Rooms.flat passes.toPasses
  refine directServes (modes := Paths.held (modes rooms) D) (part := Paths.Direct.part (D true) (pp.room 0).safeguardPart) (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget)
    (admits := fun i w s => (own (rules i) w s).tagged.Fits (w, s)) X rfl (fun i => starts made (rules i)) opened (fun i => inOrder made (rules i)) ⟨passes.requests.1, by omega⟩
    (fun i w s name batch a b => (asked w s name.1 batch a b).imp_left fun k => (Final.Keyed.Proof.fits formed.1 ..).2 (k i))
    (fun i w s => ⟨place rooms (passes.toPasses.first, someTag), AsRun.Rooms.Proof.fitTagged (rules i) formed w s _ _ ⟨(Final.Rooms.Proof.sizes passes.planned).1, Keyed.OneSetup.Proof.idle _⟩⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (rooms.setup m.1) _ _ v.2.1).unique x.2 y.2) fun i w s => ?_
  rw [running, service]
  exact Keyed.Once.Rooms.Proof.serves (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) formed made (own (rules i) w s) (turns + 1) (fun _ _ _ ⟨_, v⟩ => v) fun _ _ _ _ v => ⟨passes.toAreRooms, v⟩
theorem complete {rule : passes.toPasses.Rule} (asked : Asks key R fun _ : Unit => rule) (made : Stamps) : let D := passes.rooms.outer.direct made
    Completeness (withTags Tag R).withLinks (directLinked (Paths.held (modes passes.rooms) D) (Paths.Direct.part (D true) (pp.room 0).safeguardPart) (fun m => (pp.room m.1).WellFormed) (serving passes.toPasses rule made) (tagged (place passes.rooms) key)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := completeBy passes asked made (.same _) (opens made rule)
theorem completeFromKeys {count} {rules : Fin (count + 1) → passes.toPasses.Rule} (asked : Asks key R rules) (keys made) : let D := passes.rooms.outer.direct made
    Completeness (withTags Tag R).withLinks (directLinked (Paths.held (modes passes.rooms) D) (Paths.Direct.part (D true) (pp.room 0).safeguardPart) (fun m => (pp.room m.1).WellFormed) (drawn rules keys made) (tagged (place passes.rooms) key)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := completeBy passes asked made (.fromKeys _ keys) (openedFromKeys rules keys made)
theorem hiddenBy {rules : ι → passes.toPasses.Rule} (i₀ : ι) (asked : Asks key R rules) {P ζ} {T : _ → _ → Service (slotTurns _)} (X : ∀ w s hash, Mirrors P ⟨pp.par.links, pp.par.requests⟩ w s (T w s) hash)
    (hides : ∀ w s, ZeroKnowledgeBy (AsRun.Rooms.inner passes.toPasses).perAsk (T w s) (slotLeak (leakWithLinks ((passes.toPasses.staff ⟨w⟩).tagged.best.tells (w, s))))
      (Limits.withLinks ⟨fun m l => ∀ i, (own (rules i) w s).tagged.Fits (w, s) m l, turns, Indexed.Proof.most, Indexed.Proof.most⟩) ζ) :
    ZeroKnowledge (withTags Tag R).withLinks (directLinked (modes passes.rooms) (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) P (tagged (place passes.rooms) key)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator (modes passes.rooms) _ _ P (tagged (place passes.rooms) key) (AsRun.Rooms.inner passes.toPasses) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ else 1 :=
  directHides (budget := ⟨pp.par.links, pp.par.requests⟩) X asksFit (fun w s name batch a b => let k := asked w s name.1 batch a b
    ⟨⟨fun i => (Final.Keyed.Proof.fits passes.formed.1 ..).2 (k.1 i), few _ _ (k.1 i₀)⟩, told (own (rules i₀) w s) (key name.1) name.2 (k.1 i₀) fun m y => ⟨(k.2 m y).1.2, fun b is => ((k.2 m y).2 b is).2⟩⟩) hides
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidden {rule : passes.toPasses.Rule} (asked : Asks key R fun _ : Unit => rule) : let P := Provider.behind passes.rooms.outer.make (serving passes.toPasses rule)
    ZeroKnowledge (withTags Tag R).withLinks (directLinked (modes passes.rooms) (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) P (tagged (place passes.rooms) key)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator (modes passes.rooms) _ _ P (tagged (place passes.rooms) key) (AsRun.Rooms.inner passes.toPasses) turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine hiddenBy passes () asked (Mirrors.plain (modes := modes passes.rooms) (part := (pp.room 0).safeguardPart) (Keyed.Once.Proof.starts (starts · rule)) (stillBehind (begins rule)) _) fun w s => ?_
  let rooms := passes.rooms; let B := passes.toPasses.staff ⟨w⟩; have formed := passes.formed
  have renews : B.Renews ⟨pp.par.links, pp.par.requests⟩ := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [AsRun.Rooms.inner, dif_pos ⟨w⟩]
  refine ZeroKnowledgeBy.mono' (hidesBehind (T := B.tagged.best.dressedTypes) (G := rooms.Safeguard) (Z := B.troupe.Secrets) (Tape := fun _ => B.troupe.S.Reel B.troupe.H × Salts) (protocol := fun made => (B.tagged.best.named (rooms.namesAt made)).firstAt)
    (fun made => Cards.Rooms.sideUnder B.tagged B.someTagged B.blank (rooms.namesAt made)) (fun made => Cards.Rooms.renewalsUnder B.tagged B.links B.someTagged B.blank (rooms.namesAt made))
    (fun _ m => (slots B ⟨m.1, m.2.1⟩).2) (PublicFiles.cheap (formed.2 0).1 (rooms.accepted 0)).1 (fun x => still_within (begins rule x w s).2.1 _) fun x => ?_) (less (InBatches.Proof.sums passes.links.2 (.inr rfl)))
  erw [service]; exact fewerBatches (across formed (own rule w s) B rfl renews x _ _) fun _ _ k => k ()
attribute [local irreducible] ZeroKnowledgeBy in
theorem hiddenFromKeys {count} {rules : Fin (count + 1) → passes.toPasses.Rule} (asked : Asks key R rules) (keys) : let P := Provider.behind passes.rooms.outer.make (drawn rules keys)
    ZeroKnowledge (withTags Tag R).withLinks (directLinked (modes passes.rooms) (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) P (tagged (place passes.rooms) key)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator (modes passes.rooms) _ _ P (tagged (place passes.rooms) key) (AsRun.Rooms.inner passes.toPasses) turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine hiddenBy passes 0 asked (Mirrors.derived (modes := modes passes.rooms) (part := (pp.room 0).safeguardPart) (first := passes.rooms.outer.make) (p := fun i => serving passes.toPasses (rules i)) (keys := keys) (fun i => begins (rules i)) _) fun w s => ?_
  let rooms := passes.rooms; let B := passes.toPasses.staff ⟨w⟩; have formed := passes.formed
  have renews : B.Renews ⟨pp.par.links, pp.par.requests⟩ := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [AsRun.Rooms.inner, dif_pos ⟨w⟩]
  refine ZeroKnowledgeBy.mono' (hides (T := B.tagged.best.dressedTypes) (G := rooms.Safeguard) (Z := B.troupe.Secrets) (Tape := fun _ => B.troupe.S.Reel B.troupe.H × Salts) (protocol := fun made => (B.tagged.best.named (rooms.namesAt made)).firstAt)
    (fun made => Cards.Rooms.sideUnder B.tagged B.someTagged B.blank (rooms.namesAt made)) (fun made => Cards.Rooms.renewalsUnder B.tagged B.links B.someTagged B.blank (rooms.namesAt made)) keys (a := 2 ^ 48) (b := 2 ^ 54)
    (fun _ m => (slots B ⟨m.1, m.2.1⟩).2) (PublicFiles.cheap (formed.2 0).1 (rooms.accepted 0)).1 (fun i x => ?_) (fun i x => still_within (begins (rules i) x w s).2.1 _) fun i x => ?_)
    (less (AsRun.Proof.sums passes.links.2 (.inr rfl) (by norm_num) (by norm_num)))
  · erw [service]; exact AsRun.Rooms.Proof.asks formed ..
  · erw [service]; exact fewerBatches (across formed (own (rules i) w s) B rfl renews x _ _) fun _ _ k => k i
end Rooms.Proof
end KL.Keyed.InBatches
