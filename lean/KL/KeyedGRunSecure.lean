-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunSecure.lean: all four properties for the provider of KL/KeyedGRun, for one setup and for rooms. After KL/OnceSchemeSetup and OnceSchemeRooms. -/
import KL.KeyedGRunBelow
import KL.KeyedGRunServed
import KL.KeyedGRunDealers
noncomputable section
namespace KL.Keyed.AsRun
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open CommitAndProve.Preprocessing
open Keyed.Once (tagged stamped providerAt secureAhead)
open Lifetime (turns)
open scoped ENNReal Classical
theorem Proof.textAt {l : List ClientRequest} {slot x} (e : l[slot]? = some x) : (System.texts l).getD slot ([], []) = (x.prompt, x.output) := by simp [System.texts, List.getD_eq_getElem?_getD, e]
theorem Proof.fromLe {I : Interface} {A B n sim s leak limits ε ε'} (k : Sealed.FromTables (I := I) (A := A) (B := B) n sim s leak limits ε) (le : ε ≤ ε') : Sealed.FromTables n sim s leak limits ε' := fun l m run => (k l m run).imp_left (·.trans le)
variable [Lifetime]
namespace OneSetup.Proof
open Keyed.OneSetup (PublicParameters)
open Keyed.OneSetup.Proof Final.Proof AsRun.Proof
variable {pp : PublicParameters} {passes : pp.Passes} {seating} (run : Run passes seating)
theorem begins (rule : Keyed.OneSetup.Rule passes) (made) : Begins (Keyed.Once.OneSetup.provider rule made) := let S := pp.files.kernel
  begins_ofHonest (fun _ _ => rfl) (withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _) (fun _ _ => rfl) Nat.one_pos fun w s r =>
    (congrArg (fun t : Witness S.model => Keyed.Once.modelProver (S.under (stamped S S.ownNames made) pp.files.schedules.describe.length) pp.planned { t with } w r) (rule.weightsAlone w s) :)
omit run in
theorem told (P : Final.Provider passes.setup) {w s m x bits l slot} (valid : pp.files.ValidOutput w x.prompt x.output) (right : ∀ b ∈ bits, pp.files.IsVerdict w s x.prompt x.output b) (ok : pp.files.Admitted m.1 l) (sits : l[slot]? = some x) :
    Told (fun batch => pp.files.kernel.tells P.tables (w, s) ⟨batch.mode.1, batch.members⟩) (m : pp.files.Places × Tag) x bits l slot := by
  have lt : slot < pp.files.schedules.slots := (List.getElem?_eq_some_iff.1 sits).1.trans_le (short ok)
  refine ⟨sits, pp.files.kernel.reports P.tables (w, s) m.1 l, ?_, fun b asked => ?_⟩
  · simp only [Spun.tells, marked_shown sits, marked_all, List.map_cons, List.map_nil]
    exact congrArg (fun bit => PMF.pure (([bit], [slot]), _)) (decide_eq_true ((relation_iff passes.setup w ..).2 valid))
  · have k := (shownRight P w s _ _ ok slot lt).2; rw [textAt sits] at k
    refine (List.getElem?_map.trans (congrArg _ (List.getElem?_range lt))).trans (congrArg some ((P.verdicts ..).trans ?_))
    exact (oneVerdict passes.setup w s valid.1).unique (k valid) (right b asked)
section
omit run
variable {setup : Setup} (formed : setup.FormedOnce) (P : Final.Provider setup) {plans : Scrolls} (same : P.plans = plans) {count} (routine : Fin (count + 1) → ∀ w s, Final.Routine setup plans s w) {model : Fin (count + 1) → _} {first budget} (renews : P.Renews budget) (w s)
include formed same renews
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesBy (keys q) : let S := setup.kernel; let T := setup.schedules; let H := plans.plans T.pair; let L := plans.links T.pair; let trees := max S.forest S.atLink.forest; let n := T.describe.length; let one := (P.somePlaces, someTag)
    let p i := providerAt S H S.ownNames L trees n first (fun w s => (routine i w s).tables) (model i)
    (∀ i x, Begins (p i x)) → ∃ a ≤ 2 ^ 60, ∃ b ≤ 2 ^ 55,
    ZeroKnowledgeBy (ServiceSimulator.behind ((S.named S.ownNames).makeOnce setup.onceFrame).asExperimentStep fun made table => let N := stamped S S.ownNames made
        (S.dressedTagged H P.tables one trees N n).slotsSimulator (S.laterTagged H P.tables L one trees N n) table budget).perAsk
      (derived (modes := setup.tagged) (part := setup.safeguardPart) setup.outer.make p keys budget w s) (slotLeak (leakWithLinks fun batch => S.tells P.tables (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(setup.Admitted ·.1), turns, q, q⟩)
      (linkBound budget.links turns (q + 2 ^ 42) (tier T.pair) + (q + turns * 2 ^ 24 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + KeyPlan.price (q + a + turns * b) turns + 1 / 2 ^ 250) := by
  subst same
  intro S T H L trees n one p begins
  obtain ⟨⟨-, u, v, -, y⟩, le⟩ := links_plain (S := setup.kernel) (planned P) renews.1 rfl rfl rfl renews.2.2.2 turns (q + 2 ^ 42)
  have c := (checked setup.accepted).1; have k := efforts P; have k' := (of_decide_eq_true (Bool.and_eq_true_iff.1 renews.1).2).2.2.2
  refine ⟨2 ^ 42 + S.toPair.sizes.start, (Nat.add_le_add_left k.1 _).trans (by norm_num), S.toPair.batchEffort + S.atLink.toPair.sizes.start, (add_le_add k.2 k').trans (by norm_num), ?_⟩
  refine hides (T := Spun.dressedTypes (S.tagged 0) H) (fun made => S.dressedTagged H P.tables one trees (stamped S S.ownNames made) n) (fun made => S.laterTagged H P.tables L one trees (stamped S S.ownNames made) n) keys
    (fun _ _ => (Klv.honest_plain (S := setup.kernel) (planned P) rfl rfl rfl).2.2.2.2.1) ((Spun.formedOnceNamed S.ownNames formed.2.1).few_make _).queryBound (fun i x => ?_) (fun i x => still_within (begins i x w s).2.1 _) fun i x => ?_
  · obtain ⟨c', r, _⟩ := Spun.readyTagged (stamped S S.ownNames x) n c (plannedAll P).1 (ownMeets P (routine i w s)) formed.1 (Final.Keyed.Proof.plansFree P)
    exact Spun.asksWithLinks (S := S.under (stamped S S.ownNames x) n) first _ c'.passes (Pair.atLink_passes c'.passes (Spun.some_rule r.plans r.meets)) _ budget
  · have := fromLe (Spun.linkedFrom first (stamped S S.ownNames x) n one c (plannedAll P).1 (ownMeets P (routine i w s)) formed.1 (Final.Keyed.Proof.plansFree P) u v y renews.2.1 (2 ^ 42) turns q (q + turns)) le
    rw [ownTells P, show P.tables.admits = setup.Admitted from funext₂ fun _ _ => propext (P.admits ..)] at this
    exact this
end
theorem secure (passes : Keyed.Once.OneSetup.Passes pp) {seating} (run : Run passes.toPasses seating) : (keyed run).Secure (relation pp) pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 := by
  have formed := passes.formed; have once := Final.Keyed.Proof.opensOnce passes.toPasses.setup; have counted := Indexed.OneSetup.Proof.counted (passes := passes.toPasses) formed.1; have few := Keyed.Once.Proof.fewOnce formed.2.1 pp.files.onceFrame; have c := checked passes.accepted
  let stand w := passes.toPasses.setup.standIn pp.plans (served passes.toPasses w)
  let ζ := Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195
  have hidden := AsRun.zeroKnowledge (modes := pp.files.tagged) (part := pp.files.safeguardPart) (Fits := fun _ => pp.files.WellFormed) (key := Indexed.OneSetup.Proof.names pp) (Valid := fun _ => pp.files.ValidOutput) (IsVerdict := fun _ => pp.files.IsVerdict)
    (Admits := (HasRoom pp.files.Admitted ·.1)) (first := pp.files.outer.make) (p := fun i => Keyed.Once.OneSetup.provider (run.rules i)) (keys := run.keys) (seating := seating.on (·.1)) (company := fun w s m => run.dealer.batch w s m.1)
    (fun i => begins (run.rules i)) (budget := budget pp) (turns := turns) (most := Indexed.Proof.most) (by unfold Indexed.Proof.most; omega) (admits := fun _ _ => (pp.files.Admitted ·.1)) (inner := inner passes.toPasses)
    (tells := fun w s batch => pp.files.kernel.tells (stand w).tables (w, s) ⟨batch.mode.1, batch.members⟩) (error := ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250)
    (fun w s name request right room r le => let k := run.dealer.fits w s _ _ room r le; ⟨k.1, told (stand w) right.1 right.2 k.1 k.2⟩) fun w s => by
      have some := served passes.toPasses w
      obtain ⟨a, u, b, v, k⟩ := hidesBy (setup := passes.toPasses.setup) formed _ some.choose_spec (fun i => (run.rules i).routine) (renews some.choose_spec) w s run.keys Indexed.Proof.most fun i => begins (run.rules i)
      rw [inner, dif_pos some]
      exact ZeroKnowledgeBy.mono' k (ENNReal.le_sub_of_add_le_right (by finiteness) (ENNReal.le_sub_of_add_le_right (by finiteness) (AsRun.Proof.sums passes.links.2.2 (Lifetime.tiers _) u v)))
  refine secureAhead (modes := pp.files.tagged) (place := id) (Y := pp.files.outer) (part := pp.files.safeguardPart) (Valid := fun _ => pp.files.ValidOutput) (IsVerdict := fun _ => pp.files.IsVerdict) (Admits := HasRoom pp.files.Admitted) (model := pp.files.extractor) (safeguard := pp.files.safeguardExtractor)
    (β := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) rfl (Keyed.Once.Proof.honestAt formed.2.1 _ _ _ _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) passes.requests.2.2 few (Keyed.Once.Proof.fewPastesBy (x := pp.files.kernel.ownNames) · c.1.passes c.2.1 formed.2.1) (opened run) (complete run · formed)
    ⟨oneModel (modes := pp.files.tagged) (model := pp.files.extractor) (ε := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) (sample := .done (fun _ => 0, fun _ => [])) (next := fun _ _ => none) (prove := fun _ _ _ _ => .done ((passes.toPasses.first, someTag), CodeToy.Argument.noFiles, none, none)) (once.1 (.done (fun _ => 0, fun _ => []))), oneSafeguard (modes := pp.files.tagged) once.2⟩
    hidden counted (fun x => Indexed.Proof.fewPasted (modes := Paths.held pp.files.tagged (pp.files.outer.direct x)) (place := id) (X := pp.files.sealing.held _) (Keyed.Once.Proof.fewHeld (x := pp.files.kernel.ownNames) x c.1.passes c.2.1 formed.1 _))
    (Credit.Only.ruled (Q := Any) ((Final.Keyed.Proof.plainIndex formed.1 _).seq fun _ _ => trivial)) (Indexed.OneSetup.Proof.honest formed.1) (Final.Keyed.Proof.opensWithin (by norm_num))
    (Final.Once.Proof.afterOne passes.toPasses.setup formed (made := [passes.toPasses.first]) (by simp) ((Keyed.Once.Proof.few_both counted.1 few.1).mono (fun _ => id) (by norm_num))
      fun h => (Keyed.Once.Proof.asks_both ..).trans (congrArg (· ++ _) ((asks_bind ..).trans (by simp [Compiler.asks])))) fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact back
theorem givesKeys {passes : pp.Passes} {seating} {run : Run passes seating} : (keyed run).argument.GivesKeys := CommitKeys.givesKeys fun f => ⟨_, by simp only [Indexed.argumentBy, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl⟩
end OneSetup.Proof
namespace Rooms.Proof
open Keyed.Rooms (PublicParameters Routines)
open Keyed.Rooms.Proof (right slots)
open Indexed.Rooms (Tagged place modes)
open AsRun.Proof
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} {w : rooms.Weights} {s : rooms.Safeguard}
omit [Lifetime] in
theorem beginsBy {staff : rooms.Staff} (routines : Routines staff) (made) : Begins (Keyed.Once.Rooms.provider routines made) :=
  begins_ofHonest (fun _ _ => rfl) (withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _) (fun _ _ => rfl) Nat.one_pos fun w s r => let C := staff.tagged.named (rooms.namesAt made)
    (congrArg (fun t : Witness (rooms.setup 0).kernel.model => Keyed.Once.modelProver C.S C.H { t with } w r) (routines.weightsAlone w s) :)
theorem told (C : rooms.Staff) (m : rooms.Places) (tag) {x bits l slot} (fits : C.troupe.Fits (w, s) m l) (valid : (rooms.setup m.1).ValidOutput (w.at m.1) x.prompt x.output)
    (asked : ∀ b ∈ bits, (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1) x.prompt x.output b) (sits : l[slot]? = some x) : Told (C.tagged.best.tells (w, s)) (place rooms (m, tag)) x bits l slot := by
  have lt := (List.getElem?_eq_some_iff.1 sits).1.trans_le (fits.met []).1
  have rel := (Final.Rooms.Proof.relation_iff C w m.1 m.2 _ _).2 valid
  refine ⟨sits, C.tagged.best.reports (w, s) (place rooms (m, tag)) l, ?_, fun b is => ?_⟩
  · simp only [Troupe.tells, marked_shown sits, marked_all, List.map_cons, List.map_nil]
    exact congrArg (fun bit => PMF.pure (([bit], [slot]), _)) (decide_eq_true rel)
  have r := (Final.Rooms.Proof.steady C).1.1; have k := r.1 [] (w, s); have c := k.each m.1
  have shown := Guarded.verdict_at _ _ _ c.passes c.rights (k.branch m.1 w) (fits.met []) lt
  have e := (r.2 m.1 (C.troupe.S.full s.1 (C.troupe.W.index [] (w, s))) (clip_clip _ _)).2 m.2 w.1
  erw [Guarded.bare_full (S := C.troupe.S) s] at e
  dsimp only at shown; rw [textAt sits] at shown
  have ok : C.troupe.best.right (w, s) m x.prompt x.output (C.troupe.best.verdict m (w, s) (System.texts l) slot) := Eq.mp (congrFun₃ e _ _ _).symm (shown rel)
  exact (List.getElem?_map.trans (congrArg _ (List.getElem?_range lt))).trans (congrArg some ((Final.Proof.oneVerdict _ _ _ valid.1).unique (right C ok) (asked b is)))
variable (formed : rooms.FormedOnce)
include formed
theorem across (C standIn : rooms.Staff) (same : standIn.plans = C.plans) {budget} (renews : C.Renews budget) (made q u) :
    Sealed.FromTables (I := turnsAt C.tagged.Mode) (2 ^ 42) (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (rooms.namesAt made)) (C.bareAt budget made (w, s))
      (leakWithLinks (C.tagged.best.tells (w, s))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, q, u⟩) (linkBound budget.links turns (q + 2 ^ 42) (2 ^ 51)) := by
  obtain ⟨-, a, b⟩ := Final.Rooms.Proof.steady C; have r := Final.Keyed.Proof.steady formed.1 C; have r₀ := Final.Keyed.Proof.steady formed.1 standIn; have e := Final.Keyed.Proof.idle formed.1 standIn
  generalize standIn.blank = z at e ⊢
  obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
  exact Cards.Rooms.acrossUnder (C := C.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := C.tagged.verdict) r r₀ a b e renews.1 renews.2.2 _ turns q u (w, s) _
omit [Lifetime] in
theorem asks (C : rooms.Staff) (budget made) : (C.bareAt budget made (w, s)).AsksAtMost (2 ^ 48) (2 ^ 54) 0 := by
  have r := Final.Keyed.Proof.steady formed.1 C; obtain ⟨-, -, a, b⟩ := Final.Rooms.Proof.steady C
  exact asks_more (Cards.Rooms.foundUnder (C := C.tagged) (first := C.someTagged) (blank := C.blank) (budget := budget) (rooms.namesAt made) (Final.Proof.facts (rooms.setup 0)).2.1.some r.1 r.2 (Final.Rooms.Keyed.Proof.staffWork C)
    (fun i => (Final.Rooms.Proof.own C i ▸ (Final.Rooms.Proof.vouched i).passes : (C.troupe.room i).passes)) 0 0 0 (w, s)).2 a ((add_le_add (add_le_add_left a _) b).trans (by norm_num))
end
variable {pp : PublicParameters}
theorem begins {passes : pp.Passes} (rule : passes.Rule) (made) : Begins (Keyed.Once.Rooms.serving passes rule made) := fun w =>
  (serving_eq made rule ⟨w⟩ ▸ beginsBy (rule ⟨w⟩) made : Begins (Keyed.Once.Rooms.serving passes rule made)) w
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidden (passes : Keyed.Once.Rooms.Passes pp) {seating} (run : Run passes.toPasses seating) (w s) : let rooms := passes.rooms; let q := Indexed.Proof.most
    ZeroKnowledgeBy (inner passes.toPasses).perAsk (derived (modes := modes rooms) (part := (pp.room 0).safeguardPart) rooms.outer.make (fun i => Keyed.Once.Rooms.serving passes.toPasses (run.rules i)) run.keys ⟨pp.par.links, pp.par.requests⟩ w s)
      (slotLeak (leakWithLinks ((passes.toPasses.staff ⟨w⟩).tagged.best.tells (w, s)))) (Limits.withLinks ⟨(pp.Admitted <| flat passes.toPasses ·), turns, q, q⟩)
      (linkBound pp.par.links turns (q + 2 ^ 42) (2 ^ 51) + (q + turns * 2 ^ 24 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + KeyPlan.price (q + (2 ^ 42 + 2 ^ 48) + turns * 2 ^ 54) turns + 1 / 2 ^ 250) := by
  intro rooms q
  let B := passes.toPasses.staff ⟨w⟩; have formed := passes.formed
  have renews : B.Renews ⟨pp.par.links, pp.par.requests⟩ := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [inner, dif_pos ⟨w⟩]
  refine hides (T := B.tagged.best.dressedTypes) (G := rooms.Safeguard) (Z := B.troupe.Secrets) (Tape := fun _ => B.troupe.S.Reel B.troupe.H × Salts) (protocol := fun made => (B.tagged.best.named (rooms.namesAt made)).firstAt)
    (fun made => Cards.Rooms.sideUnder B.tagged B.someTagged B.blank (rooms.namesAt made)) (fun made => Cards.Rooms.renewalsUnder B.tagged B.links B.someTagged B.blank (rooms.namesAt made)) run.keys
    (fun _ m => (slots B ⟨m.1, m.2.1⟩).2) (PublicFiles.cheap (formed.2 0).1 (rooms.accepted 0)).1 (fun i x => ?_) (fun i x => still_within (begins (run.rules i) x w s).2.1 _) fun i x => ?_
  · erw [service]; exact asks formed ..
  · erw [service]; exact fewerBatches (across formed (own (run.rules i) w s) B rfl renews x q _) (fitTagged (run.rules i) formed w s)
theorem secure (passes : Keyed.Once.Rooms.Passes pp) {seating} (run : Run passes.toPasses seating) : (keyed run).Secure (relation pp) pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 := by
  let rooms := passes.rooms; have formed := passes.formed; have := Lifetime.least; have := Lifetime.most
  let part := (pp.room 0).safeguardPart; let Fits (m : Tagged rooms) := (pp.room m.1).WellFormed; let flat := flat passes.toPasses
  let names (name : pp.Key × Tag) : Tagged rooms × ℕ := (place rooms ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let ζ := Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195
  have hidden := AsRun.zeroKnowledge (modes := modes rooms) (part := part) (Fits := Fits) (key := names) (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) (Admits := (HasRoom pp.Admitted <| flat ·)) (first := rooms.outer.make)
    (p := fun i => Keyed.Once.Rooms.serving passes.toPasses (run.rules i)) (keys := run.keys) (seating := seating.on flat) (company := fun w s m => run.dealer.batch w s (flat m)) (fun i => begins (run.rules i))
    (budget := ⟨pp.par.links, pp.par.requests⟩) (turns := turns) (most := Indexed.Proof.most) (by unfold Indexed.Proof.most; omega) (admits := fun _ _ => (pp.Admitted <| flat ·)) (inner := inner passes.toPasses)
    (tells := fun w s => (passes.toPasses.staff ⟨w⟩).tagged.best.tells (w, s)) (error := ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250)
    (fun w s name request v room r le => let k := run.dealer.fits w s _ _ room r le
      ⟨k.1, told (passes.toPasses.staff ⟨w⟩) name.1.1 name.2 (Final.Rooms.Proof.fitted _ _ (w, s) _ (absurd · k.1.1) k.1.2) v.1.2 (fun b is => (v.2 b is).2) k.2⟩) fun w s =>
      ZeroKnowledgeBy.mono' (hidden passes run w s) (ENNReal.le_sub_of_add_le_right (by finiteness) (ENNReal.le_sub_of_add_le_right (by finiteness) (AsRun.Proof.sums passes.links.2 (.inr rfl) (by norm_num) (by norm_num))))
  let A := rooms.setup 0
  have once := Final.Keyed.Proof.opensOnce A; have c := Final.Proof.checked A.accepted; have F := (formed.2 0).1.2.1
  refine secureAhead (modes := modes rooms) (place := place rooms) (Y := rooms.outer) (part := part) (provider := provider run) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := HasRoom pp.Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (HasRoom pp.Admitted <| flat ·))
    (model := rooms.extractor) (safeguard := rooms.safeguardExtractor) (β := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) rfl (Keyed.Once.Rooms.Proof.honest formed) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (le_min_iff.1 passes.requests.2).2 (Keyed.Once.Proof.fewOnce F A.onceFrame)
    (Keyed.Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := rooms.fronts 0) · c.1.passes c.2.1 F) (opened run) (complete run · formed)
    ⟨oneModel (modes := modes rooms) (model := rooms.extractor) (ε := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) (sample := .done (fun _ => 0, fun _ => [])) (next := fun _ _ => none) (prove := fun _ _ _ _ => .done (place _ (passes.toPasses.first, someTag), CodeToy.Argument.noFiles, none, none)) (once.1 (.done (fun _ => 0, fun _ => []))),
      oneSafeguard (modes := modes rooms) once.2⟩ hidden ⟨Keyed.Once.Rooms.Proof.fewIndex formed _, (Indexed.Rooms.Proof.counted formed.1 fun name : pp.Key => name.1.1).2⟩
    (fun x => Indexed.Proof.fewPasted (modes := Paths.held (modes rooms) (rooms.outer.direct x)) (place := place rooms) (X := rooms.sealing.held _) (Keyed.Once.Rooms.Proof.fewHeld formed x))
    (Credit.Only.ruled (Q := Any) ((Credit.Only.each fun i _ => Final.Keyed.Proof.plainIndex (formed.1 i).1 _).seq fun _ _ => trivial)) (fun h name => Indexed.Rooms.Proof.honest formed.1 (fun name : pp.Key => name.1.1) h name name.1.2) (Final.Keyed.Proof.opensWithin (by norm_num)) ?_ fun q le => ?_
  · rw [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreRooms), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreRooms)]
    exact Keyed.Once.Rooms.Proof.after formed _
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact back
theorem givesKeys {passes : pp.Passes} {seating} {run : Run passes seating} : (keyed run).argument.GivesKeys := CommitKeys.givesKeys fun f => ⟨_, by simp only [Indexed.argumentBy, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl⟩
end Rooms.Proof
end KL.Keyed.AsRun
