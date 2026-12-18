-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedKeys.lean: the batches of KL/ArchBatchPickedSetup, Rooms and Any with drawn tables and all draws from keys. Keys add turns^2 / 2^195 to zero knowledge; the other errors stay.
Limits. Those of the three files, but that tables follow one rule with fresh draws; and those on keys at the head of KL/KeyedGRunTop. Rules and key schedules are fixed ahead, as functions of the public parameters. -/
import KL.ArchBatchPickedRooms
import KL.ArchBatchPickedAny
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve (BatchOf Trace)
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open Keyed.Once (stamped providerAt later earlier plainError)
open KL.Picked (Quiet FallsByKey Wins)
open AsRun.Proof
open Lifetime (turns)
section
variable {T : ServiceTypes} {G Z X W S : Type} {Tape : T.Mode → Type} {protocol : X → T.Mode → Protocol T.Weights G ℕ} (honest : ∀ x, Honest (protocol x) Z Tape ℕ) (later' : ∀ x, LinkStrategies (protocol x) Z Tape)
  {modes : Modes T.Mode W S ℕ} {part : Committed modes.Name S} {count : ℕ} {first : DeterministicOracleAlgorithm X} {p : Fin (count + 1) → X → Provider T.Mode W S modes.model.Randomness part.Randomness} (keys : KeyPlan (Turn T.Mode W S))
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem keysFrom_hides [Lifetime] {l : QueryLog} {budget w s a b tells admits ε} (small : ∀ x mode, (protocol x mode).slots ≤ 2 ^ 24) (few : first.asExperimentStep.QueryBound (2 ^ 42)) (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) (u : a ≤ 2 ^ 60) (v : b ≤ 2 ^ 55)
    (asks : ∀ i x, (((p i x).service w s).within budget).AsksAtMost a b 0) (still : ∀ i x, (((p i x).service w s).within budget).Still)
    (zk : ∀ i x, Sealed.FromTables earlier (fun table => ((honest x).linkingSimulator (later' x) table).within budget) (((p i x).service w s).within budget) (leakWithLinks tells) (Limits.withLinks ⟨admits, turns, later, later + turns⟩) ε) :
    Hidden l (slotsFrom first honest later' budget l).perAsk (derived first p keys budget w s) (slotLeak (leakWithLinks tells)) (Limits.withLinks ⟨admits, turns, later, later⟩)
      (ε + (later + turns * 2 ^ 24 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + Lifetime.square / 2 ^ 195 + stuckAt l) := by
  have := Lifetime.least
  have each i := Given.behind (l := l) (c := 0) (S := fun x table => ((honest x).slotsSimulator (later' x) table budget).perAsk) few (real_keeping _ fun x => (((p i x).service w s).within budget).asking () slotPart)
    (Mix.ideal_behind fun x table => ((honest x).slotsSimulator (later' x) (Given.joined l table) budget).perAsk) fun x l' y => Hidden.mono
      (OwnSlot.hides_bySlot (honest x) (later' x) (l'.lookup ·) budget (2 ^ 24) (small x) (limits := Limits.withLinks ⟨admits, turns, later, later⟩) (parts := later) (still i x) (.withLinks _) (zk i x l' (y.trans (by unfold earlier; omega)))) le_self_add
  simp only [zero_mul, add_zero] at each
  refine Hidden.mono ((Given.drawn each).derived _ (drawn_asks fun i => asks_keeping few (asks i)) (costs (I := slotTurns T.Mode) _ keys _ _ _)).underRule (add_le_add (add_le_add le_rfl ?_) le_rfl)
  show KeyPlan.price (later + l.length + (2 ^ 42 + a) + turns * b) turns ≤ _
  rw [show later + l.length + (2 ^ 42 + a) + turns * b = 2 ^ 65 + l.length + (2 ^ 42 + a) + turns * (15 * 2 ^ 46 + b) by unfold later; ring]
  exact Lifetime.price_le (by omega) (by omega)
end
variable [Lifetime]
theorem sumsWithKeys {links hashes : ℕ} (few : links ≤ 2 ^ 15) (m : hashes = 2 ^ 48 ∨ hashes = 2 ^ 51) (ρ : ℝ≥0∞) :
    linkBound links turns (later + earlier) hashes + (later + turns * 2 ^ 24 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + Lifetime.square / 2 ^ 195 + ρ + ρ + ρ ≤ plainError + Lifetime.square / 2 ^ 195 + 3 * ρ :=
  le_of_eq_of_le (by ring) ((add_le_add (sumsAt (ρ := ρ) few m) (le_refl (Lifetime.square / 2 ^ 195 : ℝ≥0∞))).trans_eq (add_right_comm ..))
namespace OneSetup.FromKeys
open Keyed.OneSetup (PublicParameters)
open Keyed.OneSetup.Proof Final.Proof
open KL.Keyed.InBatches.OneSetup.Under (begins quiet indexed)
open KL.Picked.OneSetup (Checked provider)
variable {pp : PublicParameters} {passes : pp.Passes} (bytes : Seal) (run : Arch.InBatches.OneSetup.Run passes)
abbrev drawn (made : Stamps) := (Provider.drawn fun i => provider bytes (run.rules i) made).fromKeys run.keys
def keyed : BatchedAfter 256 pp.files.Places pp.files.Weights pp.files.Safeguard Asked Unit Unit :=
  madeAfter (modes := pp.files.modesUnder bytes) (place := id) (pp.files.outerUnder bytes) (pp.files.partUnder bytes) (fun _ => pp.files.WellFormed) (drawn bytes run) id (Under.index passes bytes)
    (pp.files.extractorUnder bytes) (pp.files.safeguardExtractorUnder bytes) (Under.inner passes bytes) turns
theorem opened (made) : Opens (modes := pp.files.modesUnder bytes) (part := pp.files.partUnder bytes) (drawn bytes run made) := opensFromKeys fun _ => Once.Proof.opensAt (x := pp.files.names bytes) made
omit run bytes
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem hidesBy {l : QueryLog} {setup : Setup} (formed : setup.FormedOnce) (P : Final.Provider setup) {plans : Scrolls} (same : P.plans = plans) {count} (routine : Fin (count + 1) → ∀ w s, Final.Routine setup plans s w) {model : Fin (count + 1) → _} {first budget} (renews : P.Renews budget) (w s x n frames)
  (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) (keys) : let S := setup.kernel; let T := setup.schedules; let H := plans.plans T.pair; let L := plans.links T.pair; let trees := max S.forest S.atLink.forest; let one := (P.somePlaces, someTag)
    let p i := providerAt S H x L trees n first (fun w s => (routine i w s).tables) (model i)
    (∀ i y, AsRun.Begins (p i y)) → Hidden l (slotsFrom (T := Spun.dressedTypes (S.tagged 0) H) ((S.named x).makeOnce frames) (fun made => S.dressedTagged H P.tables one trees (stamped S x made) n) (fun made => S.laterTagged H P.tables L one trees (stamped S x made) n) budget l).perAsk
      (derived (modes := S.modesAt x n) (part := Once.partAt S x n) ((S.named x).makeOnce frames) p keys budget w s) (slotLeak (leakWithLinks fun batch => S.tells P.tables (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(setup.Admitted ·.1), turns, later, later⟩)
      (linkBound budget.links turns (later + earlier) (tier T.pair) + (later + turns * 2 ^ 24 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + Lifetime.square / 2 ^ 195 + stuckAt l) := by
  subst same
  intro S T H L trees one p begins
  obtain ⟨⟨-, u, v, -, y⟩, bound⟩ := links_plain (S := setup.kernel) (planned P) renews.1 rfl rfl rfl renews.2.2.2 turns (later + earlier)
  have c := (Final.Proof.checked setup.accepted).1; have e := Final.Proof.efforts P; have e' := (of_decide_eq_true (Bool.and_eq_true_iff.1 renews.1).2).2.2.2
  refine keysFrom_hides (T := Spun.dressedTypes (S.tagged 0) H) _ _ keys (fun _ _ => (Klv.honest_plain (S := setup.kernel) (planned P) rfl rfl rfl).2.2.2.2.1) ((Spun.formedOnceNamed x formed.2.1).few_make _).queryBound le (a := S.toPair.sizes.start) (b := S.toPair.batchEffort + S.atLink.toPair.sizes.start)
    (e.1.trans (by norm_num)) ((add_le_add e.2 e').trans (by norm_num)) (fun i z => ?_) (fun i z => still_within (begins i z w s).2.1 _) fun i z => ?_
  · obtain ⟨c', r, _⟩ := Spun.readyTagged (stamped S x z) n c (plannedAll P).1 (ownMeets P (routine i w s)) formed.1 (Final.Keyed.Proof.plansFree P)
    exact Spun.asksWithLinks (S := S.under (stamped S x z) n) first _ c'.passes (Pair.atLink_passes c'.passes (Spun.some_rule r.plans r.meets)) _ budget
  have := fromLe (Spun.linkedFrom first (stamped S x z) n one c (plannedAll P).1 (ownMeets P (routine i w s)) formed.1 (Final.Keyed.Proof.plansFree P) u v y renews.2.1 earlier turns later (later + turns)) bound
  rw [ownTells P, show P.tables.admits = setup.Admitted from funext₂ fun _ _ => propext (P.admits ..)] at this
  exact this
variable (bytes : Seal)
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem hides (checked : Checked pp) (run : Arch.InBatches.OneSetup.Run checked.toPasses) : (keyed bytes run).named.Hides (forBatches pp) (fun _ => ()) (fun _ => pp.par.requests) (fun _ => pp.par.links) turns (2 ^ 56) (2 ^ 64) (plainError + Lifetime.square / 2 ^ 195) 3 := by
  have formed := checked.formed; have c := Final.Proof.checked checked.accepted; let passes := checked.toPasses; let Y := pp.files.outerUnder bytes
  have one := quiet bytes checked; have once := Quiet.onceUnder bytes formed.2.1; have := Lifetime.least; have := Lifetime.most
  refine hidesAfter (modes := pp.files.modesUnder bytes) (place := id) (Y := Y) (each := 4 + (2 ^ 49 + 4 + 2 ^ 47)) (most := later) rfl (KL.Picked.OneSetup.Proof.honest bytes checked) ⟨once.few, once.plain⟩
    (Once.Proof.fewPastesBy (x := pp.files.names bytes) · c.1.passes c.2.1 formed.2.1)
    ⟨one.few, Indexed.Proof.fewPasted (modes := pp.files.modesUnder bytes) (place := id) (X := pp.files.sealingUnder bytes) (Once.Proof.fewPasteAt (x := pp.files.names bytes) c.1.passes c.2.1 formed.1 _)⟩
    (KL.Picked.OneSetup.Proof.pastes bytes checked) one.plain (indexed bytes checked) (opened bytes run) (fun made => ?_) (by norm_num)
    (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega) (fun l le => ?_) (sumsWithKeys passes.links.2.2 (Lifetime.tiers pp.files.schedules.pair))
  · let D := Y.direct made
    refine directServes (modes := Paths.held (pp.files.modesUnder bytes) D) (part := Paths.Direct.part (D true) (pp.files.partUnder bytes)) (Valid := fun _ => pp.files.ValidOutput) (IsVerdict := fun _ => pp.files.IsVerdict)
      (budget := budget pp) (admits := fun _ _ _ => (pp.files.Admitted ·.1)) (.fromKeys _ run.keys) rfl (fun i => Once.Proof.startsAt made (run.rules i).weightsAlone) (opened bytes run made) (fun _ => inOrder_ofHonest fun _ _ _ _ _ => rfl) ⟨passes.requests.1, by omega⟩
      (fun _ w s name => OneSetup.Proof.asks w s name.1) (fun _ _ _ => ⟨(passes.first, someTag), Keyed.OneSetup.Proof.idle _⟩) (fun _ _ _ _ valid => valid.1) (fun _ w s _ _ _ _ valid => (oneVerdict passes.setup w s valid.1).unique) fun i w s => ?_
    obtain ⟨P, same⟩ := served passes w
    exact KL.Picked.OneSetup.Proof.servesBy bytes (setup := passes.setup) checked.formed P same (run.rules i).routine (renews same) w s made _
  refine directHidesAt (budget := budget pp) (Mirrors.derived (modes := pp.files.modesUnder bytes) (part := pp.files.partUnder bytes) (first := Y.make) (p := fun i => provider bytes (run.rules i)) (keys := run.keys) (fun i => begins bytes (run.rules i)) _)
    (admits := fun _ _ => (pp.files.Admitted ·.1)) slotsFit (fun w s name batch a b => let k := OneSetup.Proof.asks w s name.1 batch a b; let stand := passes.setup.standIn pp.plans (served passes w)
      ⟨⟨k.1, OneSetup.Proof.few stand k.1⟩, OneSetup.Proof.told stand k.1 k.2⟩) fun w s => ?_
  have some := served passes w
  rw [Under.inner, dif_pos some]
  exact hidesBy (l := l) (setup := passes.setup) formed _ some.choose_spec (fun i => (run.rules i).routine) (renews some.choose_spec) w s _ _ _ le run.keys fun i => begins bytes (run.rules i)
omit bytes
open KL.Picked.Proof in
theorem falls {d} (takes : KL.Picked.OneSetup.Takes pp d) (run) {Ok : Hash → Prop} (ok : ∀ h, Ok h → (Final.Once.tie (KL.Picked.OneSetup.picked takes.1.toPasses d.1)).evaluate h = true) :
    FallsByKey (keyed d.1 (passes := takes.1.toPasses) run).named (forBatches pp) (fun _ => ()) (8 + 0) 6 (2 ^ 49) Ok Wins (OpensOther model) (OpensOther guard) Wins :=
  let x : Final.Once.Brings := ⟨KL.Picked.OneSetup.picked takes.1.toPasses d.1, takes.2.2, Final.Once.Proof.unlistedAt takes.1.unlisted⟩
  fallsAfter (modes := pp.files.modesUnder d.1) (place := id) (Y := pp.files.outerUnder d.1) rfl (KL.Picked.OneSetup.Proof.honest d.1 takes.1) (fun h name => (indexed d.1 takes.1 h name).taken)
    (((quiet d.1 takes.1).both (Quiet.onceUnder d.1 takes.1.formed.2.1)).mono le_rfl (by norm_num)).pays (by decide)
    (fun c m => some ⟨x, c, KL.Picked.Proof.moved d.1 m⟩) (fun h yes _ _ _ k => ⟨_, rfl, ⟨⟨.head _, .tail _ (.head _)⟩, ok h yes⟩, wrong_moved k⟩)
    (fun w r => some ⟨x.1, w, r⟩) (fun _ _ _ _ _ _ k => ⟨_, rfl, otherModel x.1 k⟩) (fun w (r : KL.Picked.Proof.Coins) => some ⟨x.1, w, r⟩) fun _ _ _ _ _ _ k => ⟨_, rfl, otherGuard x.1 k⟩
end OneSetup.FromKeys
namespace Rooms.FromKeys
open Keyed.Rooms (PublicParameters)
open Indexed.Rooms (Tagged place)
open KL.Picked.Kits (modes part weightsOf safeguardOf)
open KL.Picked.Rooms (Checked serving)
open AsRun.Rooms.Proof (own fit fitTagged)
open KL.Keyed.InBatches.Rooms.Under (starts begins inOrder service across)
omit [Lifetime] in
theorem asks {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} (formed : rooms.FormedOnce) {w : rooms.Weights} {s : rooms.Safeguard} (C : rooms.Staff) (bytes budget) : (C.bareUnder bytes budget (w, s)).AsksAtMost (2 ^ 48) (2 ^ 54) 0 := by
  have r := Final.Keyed.Proof.steady formed.1 C; obtain ⟨-, -, a, b⟩ := Final.Rooms.Proof.steady C
  exact asks_more (Cards.Rooms.foundUnder (C := C.tagged) (first := C.someTagged) (blank := C.blank) (budget := budget) (rooms.namesTagged bytes) (Final.Proof.facts (rooms.setup 0)).2.1.some r.1 r.2 (Final.Rooms.Keyed.Proof.staffWork C)
    (fun i => (Final.Rooms.Proof.own C i ▸ (Final.Rooms.Proof.vouched i).passes : (C.troupe.room i).passes)) 0 0 0 (w, s)).2 a ((add_le_add (add_le_add_left a _) b).trans (by norm_num))
variable {pp : PublicParameters} {passes : pp.Passes} (bytes : passes.rooms.Seal) (run : Arch.InBatches.Rooms.Run passes)
abbrev drawn (made : Stamps) := (Provider.drawn fun i => serving passes bytes (run.rules i) made).fromKeys run.keys
def keyed : BatchedAfter 256 pp.Mode pp.Weights pp.Safeguard Asked Unit Unit :=
  madeAfter (modes := modes bytes) (place := place _) (passes.rooms.outerUnder bytes) (part bytes) (fun m => (pp.room m.1).WellFormed) (drawn bytes run) id (Under.index passes bytes) (weightsOf bytes) (safeguardOf bytes) (Under.inner passes bytes) turns
theorem opened (made) : Opens (modes := modes bytes) (part := part bytes) (drawn bytes run made) := opensFromKeys fun i => KL.Picked.Rooms.Proof.opened passes bytes (run.rules i) made
omit passes bytes run
variable (checked : Checked pp) (bytes : checked.toPasses.rooms.Seal) (run : Arch.InBatches.Rooms.Run checked.toPasses)
theorem held (made) : let passes := checked.toPasses; let D := (passes.rooms.outerUnder bytes).direct made
    Completeness (withTags Tag (forBatches pp)).withLinks (directLinked (Paths.held (modes bytes) D) (Paths.Direct.part (D true) (part bytes)) (fun m => (pp.room m.1).WellFormed) (drawn bytes run made) (tagged (place passes.rooms) id)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most; have formed := checked.formed
  intro passes D; let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; let flat := KL.Picked.Rooms.Proof.flat passes; let rules := run.rules
  refine directServes (modes := Paths.held (modes bytes) D) (part := Paths.Direct.part (D true) (part bytes)) (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget)
    (admits := fun i w s => (own (rules i) w s).tagged.Fits (w, s)) (.fromKeys _ run.keys) rfl (fun i => starts passes bytes (rules i) made) (opened bytes run made) (fun i => inOrder passes bytes (rules i) made) ⟨passes.requests.1, by omega⟩
    (fun i w s name batch a b => ⟨(Final.Keyed.Proof.fits formed.1 ..).2 (fit (rules i) w s name.1 _ b), a⟩)
    (fun i w s => ⟨place rooms (passes.first, someTag), fitTagged (rules i) formed w s _ _ ⟨(Final.Rooms.Proof.sizes passes.planned).1, Keyed.OneSetup.Proof.idle _⟩⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (rooms.setup m.1) _ _ v.2.1).unique x.2 y.2) fun i w s => ?_
  rw [running, service, show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreRooms), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreRooms)]
  exact KL.Picked.Kits.serves bytes made formed (own (rules i) w s) budget (turns + 1)
attribute [local irreducible] ZeroKnowledgeAtValuesBy Sealed.FromTables in
theorem hides : (keyed bytes run).named.Hides (forBatches pp) (fun _ => ()) (fun _ => pp.par.requests) (fun _ => pp.par.links) turns (2 ^ 56) (2 ^ 64) (plainError + Lifetime.square / 2 ^ 195) 3 := by
  let passes := checked.toPasses; let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := checked.formed; let rules := run.rules; have := Lifetime.least
  let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := rooms.outerUnder bytes; let A := rooms.setup 0
  have once := KL.Picked.Kits.quietMake bytes formed; have c := Final.Proof.checked A.accepted; have F := (formed.2 0).1.2.1
  have one := KL.Picked.Rooms.Proof.quietIndex bytes formed fun name : pp.Mode => name.1
  refine hidesAfter (modes := modes bytes) (place := place rooms) (Y := Y) (each := 4 + (2 ^ 49 + 4 + 2 ^ 47)) (most := later) rfl (KL.Picked.Kits.honestOnce bytes formed) ⟨once.few, once.plain⟩
    (Once.Proof.fewPastesBy (x := A.names (bytes.at 0)) (n := (bytes.batch 0).length) · c.1.passes c.2.1 F) ⟨one.few, Indexed.Proof.fewPasted (modes := modes bytes) (place := place rooms) (X := Y.inner) (KL.Picked.Kits.fewPaste bytes formed)⟩
    (fun x => Indexed.Proof.fewPasted (modes := Paths.held (modes bytes) (Y.direct x)) (place := place rooms) (X := Y.inner.held _) (KL.Picked.Kits.fewHeld bytes formed x)) one.plain
    (fun h name => KL.Picked.Rooms.Proof.indexed bytes formed (fun name : pp.Mode => name.1) h name name.2) (opened bytes run) (held checked bytes run) (by norm_num)
    (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega) (fun l le => ?_) (sumsWithKeys passes.links.2 (.inr rfl))
  refine directHidesAt (budget := budget) (Mirrors.derived (modes := modes bytes) (part := part bytes) (first := Y.make) (p := fun i => serving passes bytes (rules i)) (keys := run.keys) (fun i => begins passes bytes (rules i)) _)
    (admits := fun w s m l => ∀ i, (own (rules i) w s).tagged.Fits (w, s) m l) (tells := fun w s => (passes.staff ⟨w⟩).tagged.best.tells (w, s)) slotsFit (fun w s name batch a b => let k i := fit (rules i) w s name.1 _ b
      ⟨⟨fun i => (Final.Keyed.Proof.fits formed.1 ..).2 (k i), Rooms.Proof.few _ _ (k 0)⟩, Rooms.Proof.told (own (rules 0) w s) name.1 name.2 (k 0) fun m y => ⟨(a m y).1.2, fun b is => ((a m y).2 b is).2⟩⟩) fun w s => ?_
  let B := passes.staff ⟨w⟩
  have renews : B.Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [Under.inner, dif_pos ⟨w⟩]
  refine keysFrom_hides (T := B.tagged.best.dressedTypes) _ _ run.keys (a := 2 ^ 48) (b := 2 ^ 54) (fun _ m => (Keyed.Rooms.Proof.slots B ⟨m.1, m.2.1⟩).2) once.few.queryBound le (by norm_num) (by norm_num) (fun i x => ?_)
    (fun i x => still_within (begins passes bytes (rules i) x w s).2.1 _) fun i x => ?_
  · erw [service]; exact asks formed ..
  · erw [service]; exact fewerBatches (across formed (own (rules i) w s) B rfl renews ..) fun _ _ k => k i
omit checked bytes run
open KL.Picked.Proof KL.Picked.Rooms.Proof in
theorem falls {d} (takes : KL.Picked.Rooms.Takes pp d) (run) {Ok : Hash → Prop} (ok : ∀ h, Ok h → ∀ room, (Final.Once.tie (KL.Picked.Rooms.picked takes.toPasses (d.1 takes.toAreRooms) room)).evaluate h = true) :
    FallsByKey (keyed (passes := takes.toPasses) (d.1 takes.toAreRooms) run).named (forBatches pp) (fun _ => ()) (8 + 0) 68 (2 ^ 53 + 2 ^ 42) Ok Wins (OpensOther model) (OpensOther guard) Wins := by
  let rooms := takes.toPasses.rooms; let bytes := d.1 takes.toAreRooms
  let x (i) : Final.Once.Brings := ⟨KL.Picked.Rooms.picked takes.toPasses bytes i, takes.sealed i, Final.Once.Proof.unlistedAt (takes.unlisted i)⟩
  refine fallsAfter (modes := modes bytes) (place := place rooms) (Y := rooms.outerUnder bytes) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) rfl (KL.Picked.Kits.honestOnce bytes takes.formed) (fun h name => (indexed bytes takes.formed (fun name : pp.Mode => name.1) h name name.2).taken) (quiet bytes takes.formed _).pays (by decide)
    (fun c m => some ⟨x (inRoom m).1, c, KL.Picked.Proof.moved _ (inRoom m).2⟩) (fun h yes _ _ m k => ⟨_, rfl, ⟨⟨.head _, .tail _ (.head _)⟩, ok h yes _⟩, wrong_moved (wrong_inRoom takes.formed ?_)⟩)
    (fun w r => some ⟨(x 0).1, w, r⟩) (fun _ _ _ _ _ _ k => ⟨_, rfl, otherModel (x 0).1 k⟩) (fun w (r : KL.Picked.Proof.Coins) => some ⟨(x 0).1, w, r⟩) fun _ _ _ _ _ _ k => ⟨_, rfl, otherGuard (x 0).1 k⟩
  rwa [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true takes.toAreRooms), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true takes.toAreRooms)] at k
end Rooms.FromKeys
namespace Any.FromKeys
open Keyed.Any (PublicParameters)
open Keyed.Late.Any (Tagged place)
open Final.Keys.Under (modes part)
open KL.Picked.Any (Checked serving weightsOf safeguardOf)
open AsRun.Any.Proof (own fit fitTagged)
open KL.Keyed.InBatches.Any.Under (starts begins inOrder service across)
omit [Lifetime] in
theorem asks {Name : Type} {keys : Final.Keys Name} (formed : keys.FormedOnce) {w : keys.Weights} {s : keys.Safeguard} (C : keys.Staff) (bytes budget) : (C.bareUnder bytes budget (w, s)).AsksAtMost (2 ^ 48) (2 ^ 54) 0 := by
  have r := Final.Keys.Keyed.Proof.steady formed.1 C; obtain ⟨-, -, a, b⟩ := Final.Keys.Proof.steady C
  exact asks_more (Cards.Rooms.foundUnder (C := C.tagged) (first := C.someTagged) (blank := C.blank) (budget := budget) (keys.namesTagged bytes) (Final.Proof.facts (keys.setup keys.base)).2.1.some r.1 r.2 (AsRun.Any.Proof.staffWork C)
    (fun i => (Final.Keys.Proof.own C i ▸ (Final.Keys.Proof.vouched i).passes : (C.troupe.room i).passes)) 0 0 0 (w, s)).2 a ((add_le_add (add_le_add_left a _) b).trans (by norm_num))
variable {most : ℕ} {pp : PublicParameters} {passes : pp.Passes} (bytes : passes.keys.Seal) (run : Arch.InBatches.Any.Run passes)
abbrev drawn (made : Stamps) := (Provider.drawn fun i => serving passes bytes (run.rules i) made).fromKeys run.keys
def keyed : BatchedAfter 256 pp.Mode pp.Weights pp.Safeguard Asked Unit Unit :=
  Late.madeAfter (modes := modes bytes) (place := place _) (passes.keys.outerUnder bytes) (part bytes) (fun m => (pp.publicFiles m.1).WellFormed) (drawn bytes run) id (weightsOf bytes) (safeguardOf bytes) (Under.inner passes bytes) turns
theorem opened (made) : Opens (modes := modes bytes) (part := part bytes) (drawn bytes run made) := opensFromKeys fun i => KL.Picked.Any.Proof.opened passes bytes (run.rules i) made
omit passes bytes run
variable (checked : Checked most pp) (bytes : checked.toPasses.keys.Seal) (run : Arch.InBatches.Any.Run checked.toPasses)
theorem held (made) : let passes := checked.toPasses; let D := (passes.keys.outerUnder bytes).direct made
    Completeness (withTags Tag (forBatches pp)).withLinks (directLinked (Paths.held (modes bytes) D) (Paths.Direct.part (D true) (part bytes)) (fun m => (pp.publicFiles m.1).WellFormed) (drawn bytes run made) (tagged (place passes.keys) id)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most; have formed := checked.formed
  intro passes D; let keys := passes.keys; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; let flat := KL.Picked.Any.Proof.flat passes; let rules := run.rules
  refine directServes (modes := Paths.held (modes bytes) D) (part := Paths.Direct.part (D true) (part bytes)) (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget)
    (admits := fun i w s => (own (rules i) w s).tagged.Fits (w, s)) (.fromKeys _ run.keys) rfl (fun i => starts passes bytes (rules i) made) (opened bytes run made) (fun i => inOrder passes bytes (rules i) made) ⟨passes.requests.1, by omega⟩
    (fun i w s name batch a b => ⟨(Final.Keys.Keyed.Proof.fits formed.1 ..).2 (fit (rules i) w s name.1 _ b), a⟩)
    (fun i w s => ⟨place keys (passes.first, someTag), fitTagged (rules i) formed w s _ _ ⟨(Final.Keys.Proof.sizes passes.planned).1, Keyed.OneSetup.Proof.idle _⟩⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (keys.setup m.1) _ _ v.2.1).unique x.2 y.2) fun i w s => ?_
  rw [running, service, show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreKeys), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreKeys)]
  exact Final.Keys.Under.serves bytes made formed (own (rules i) w s) budget (turns + 1)
attribute [local irreducible] ZeroKnowledgeAtValuesBy Sealed.FromTables in
theorem hides : (keyed bytes run).named.Hides (forBatches pp) (fun _ => ()) (fun _ => pp.par.requests) (fun _ => pp.par.links) turns (2 ^ 56) (2 ^ 64) (plainError + Lifetime.square / 2 ^ 195) 3 := by
  let passes := checked.toPasses; let keys := passes.keys; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := checked.formed; let rules := run.rules; have := Lifetime.least
  let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := keys.outerUnder bytes; let A := keys.setup keys.base
  have once := Final.Keys.Under.quietMake bytes formed; have c := Final.Proof.checked A.accepted; have F := (formed.2 keys.base).1.2.1
  refine Late.hidesAfter (modes := modes bytes) (place := place keys) (Y := Y) (most := later) rfl (Final.Keys.Under.honestOnce bytes formed) someTag ⟨once.few, once.plain⟩ (Once.Proof.fewPastesBy (x := A.names (bytes.at keys.base)) (n := (bytes.batch keys.base).length) · c.1.passes c.2.1 F)
    (KL.Picked.Any.Proof.pasting checked bytes) (fun x => Indexed.Proof.fewPasted (modes := Paths.held (modes bytes) (Y.direct x)) (place := place keys) (X := Y.inner.held _) (Final.Keys.Under.fewHeld bytes formed x)) (Final.Keys.Under.honest bytes formed) (opened bytes run) (held checked bytes run) (by norm_num)
    (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47) + 2 ^ 48) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega) (fun l le => ?_) (sumsWithKeys passes.links.2 (.inr rfl))
  refine directHidesAt (budget := budget) (Mirrors.derived (modes := modes bytes) (part := part bytes) (first := Y.make) (p := fun i => serving passes bytes (rules i)) (keys := run.keys) (fun i => begins passes bytes (rules i)) _)
    (admits := fun w s m l => ∀ i, (own (rules i) w s).tagged.Fits (w, s) m l) (tells := fun w s => (passes.staff ⟨w⟩).tagged.best.tells (w, s)) slotsFit (fun w s name batch a b => let k i := fit (rules i) w s name.1 _ b
      ⟨⟨fun i => (Final.Keys.Keyed.Proof.fits formed.1 ..).2 (k i), Any.Proof.few _ _ (k 0)⟩, Any.Proof.told (own (rules 0) w s) name.1 name.2 (k 0) fun m y => ⟨(a m y).1.2, fun b is => ((a m y).2 b is).2⟩⟩) fun w s => ?_
  let B := passes.staff ⟨w⟩
  have renews : B.Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [Under.inner, dif_pos ⟨w⟩]
  refine keysFrom_hides (T := B.tagged.best.dressedTypes) _ _ run.keys (a := 2 ^ 48) (b := 2 ^ 54) (fun _ m => (Keyed.Any.Proof.slots B ⟨m.1, m.2.1⟩).2) once.few.queryBound le (by norm_num) (by norm_num) (fun i x => ?_)
    (fun i x => still_within (begins passes bytes (rules i) x w s).2.1 _) fun i x => ?_
  · erw [service]; exact asks formed ..
  · erw [service]; exact fewerBatches (across _ formed (own (rules i) w s) B rfl renews ..) fun _ _ k => k i
omit checked bytes run
open KL.Picked.Proof KL.Picked.Any.Proof in
theorem falls {d} (takes : KL.Picked.Any.Takes most pp d) (run) {Ok : Hash → Prop} (ok : ∀ h, Ok h → ∀ room, (Final.Once.tie (KL.Picked.Any.picked takes.toPasses (d.1 takes.toAreKeys) room)).evaluate h = true) :
    FallsByKey (keyed (passes := takes.toPasses) (d.1 takes.toAreKeys) run).named (forBatches pp) (fun _ => ()) (8 + 0) 4 (2 ^ 42) Ok Wins (OpensOther model) (OpensOther guard) Wins := by
  let keys := takes.toPasses.keys; let bytes := d.1 takes.toAreKeys
  let x (i) : Final.Once.Brings := ⟨KL.Picked.Any.picked takes.toPasses bytes i, takes.sealed i, Final.Once.Proof.unlistedAt (takes.unlisted i)⟩
  refine Late.fallsAfter (modes := modes bytes) (place := place keys) (Y := keys.outerUnder bytes) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) rfl (Final.Keys.Under.honestOnce bytes takes.formed) (Final.Keys.Under.quietMake bytes takes.formed).pays (by decide)
    (fun c m => some ⟨x (inRoom m).1, c, KL.Picked.Proof.moved _ (inRoom m).2⟩) (fun h yes _ _ m k => ⟨_, rfl, ⟨⟨.head _, .tail _ (.head _)⟩, ok h yes _⟩, wrong_moved (wrong_inRoom takes.formed ?_)⟩)
    (fun w r => some ⟨(x keys.base).1, w, r⟩) (fun _ _ _ _ _ _ k => ⟨_, rfl, otherModel (x keys.base).1 k⟩) (fun w (r : KL.Picked.Proof.Coins) => some ⟨(x keys.base).1, w, r⟩) fun _ _ _ _ _ _ k => ⟨_, rfl, otherGuard (x keys.base).1 k⟩
  rwa [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true takes.toAreKeys), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true takes.toAreKeys)] at k
end Any.FromKeys
end KL.Keyed.InBatches
namespace KL.Arch.InBatches.Picked.OneSetup.WithKeys
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve CommitAndProve.Preprocessing
open CommitAndProve.Architecture.FromKeyed (hashedInBatches hashedInBatches_isSecure)
open KL.Picked (broughtGame openGame pickedError FallsByKey)
open Keyed.OneSetup (Planner PublicParameters Rules)
open KL.Picked.OneSetup (Sealer digests Admitted)
open InBatches.OneSetup (Placings onBatches Run)
open Keyed.InBatches.OneSetup
open Lifetime (turns)
variable [Lifetime] {pp : PublicParameters} {passes : pp.Passes}
def roomKeys (bytes : Seal) (run : Run passes) : RoomKeys (FromKeys.keyed bytes run).argument fun _ => () := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (fun _ => passes.first) id (.refl _) (.refl _)
def keyed (bytes : Seal) (run : Run passes) (placing : Placing fun _ : pp.files.Places => ()) : BatchedAfter 256 Unit pp.files.Weights pp.files.Safeguard Request (List (pp.files.Places × Unit)) Unit :=
  (FromKeys.keyed bytes run).moved (placing.seats fun _ => pp.files.allows) (roomKeys bytes run)
def named (rules : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) (placings : Placings) (pp : PublicParameters) (d : Seal × Bool) : BatchedAfter 256 Unit pp.files.Weights pp.files.Safeguard Request (List (pp.files.Places × Unit)) Unit :=
  .ifPasses (KL.Picked.OneSetup.Takes pp d) fun takes => keyed d.1 (rules pp takes.1.toPasses) (placings pp takes.1.toPasses)
/-- **The scheme**, for any planner, sealer, rules to draw from, key schedule and law of the places. -/
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rules : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) (placings : Placings) : Architecture.HashedBatches 256 (onBatches placings) :=
  hashedInBatches _ (fun spec par => ⟨planner spec par, spec, par⟩) (fun pp => (digests sealer pp).asExperimentStep.toCommitAndProve) (fun _ _ => ()) (named rules placings) (fun pp _ => pp.par.requests) (fun pp _ => pp.par.links) fun _ => turns
theorem faithful (bytes : Seal) (run : Run passes) : (roomKeys bytes run).Faithful :=
  InBatches.Proof.faithful (modes := pp.files.modesUnder bytes) (place := id) (model := pp.files.extractorUnder bytes) (safeguard := pp.files.safeguardExtractorUnder bytes) (inner := Under.inner passes bytes []) (count := turns) fun _ _ => by rw [Under.index, through_evaluate_bind]; rfl
/-- **Batches for one setup, with all picks after queries and all draws from keys.** -/
theorem isSecure (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rules : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) (placings : Placings) : let ε a b := pickedError (asks + 144) (a + b)
    (scheme planner sealer rules placings).IsSecure (fun spec par => Admitted sealer ⟨planner spec par, spec, par⟩) 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 := by
  refine hashedInBatches_isSecure (t := 0) (loud := 6) (all := 2 ^ 49) (v := 2 ^ 51) (n := 2 ^ 56) (β := pickedError (asks + 144)) (ε := pickedError (asks + 144)) (broughtGame 0) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (broughtGame 0)
    (fun pp => .step (.of (KL.Picked.OneSetup.Proof.tested sealer pp).queryBound)) (by omega) (fun q => ?_) (le_of_eq_of_le (add_right_comm ..) (add_le_add Keyed.Once.plainError_le le_rfl)) (fun pp d => ?_) fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
      ⟨(congrArg (fun X : BatchedAfter .. => X.argument.GivesKeys) (BatchedAfter.ifPasses_pos takes)).mpr ((Moves.givesKeys _).2 Keyed.InBatches.keysAfter), ⟨⟨()⟩, fun _ => ⟨(), rfl⟩⟩, InBatches.Proof.some, fun _ => takes.1.requests.1⟩⟩
  · have a := (KL.Picked.Proof.within (paid := asks + 144) (q := q) (a := asks + 138 + 6) (n := asks + 138 + 2 ^ 49) (by omega) (by omega))
    have b := (KL.Picked.Proof.within (paid := asks + 144) (q := q) (a := 0) (n := asks + 138 + 2 ^ 49 + 7 * 2 ^ 48) (by omega) (by omega)).2
    exact ⟨⟨a.1, a.2, a.2⟩, a.1, by rwa [show q + (asks + 138 + 2 ^ 49 + 7 * 2 ^ 48) + 2 ^ 48 = q + (asks + 138 + 2 ^ 49) + 2 ^ 51 by omega] at b⟩
  refine BatchedAfter.ifPasses_cases (fun X => FallsByKey X.named _ _ _ _ _ _ _ _ _ _ ∧ X.named.Hides _ _ _ _ _ _ _ _ _ ∧ X.Blind ∧ X.Apart _ _) (fun takes => ?_) ⟨BatchedAfter.refusing_falls, BatchedAfter.refusing_hides, BatchedAfter.refusing_blind, BatchedAfter.refusing_apart⟩
  have passes := takes.1.toPasses
  simp only [Architecture.FromKeyed.below, onBatches, dif_pos passes, exists_prop_of_true passes]
  exact movedAfter (R := Keyed.InBatches.relation id (fun _ => pp.files.ValidOutput) (fun _ => pp.files.IsVerdict) pp.files.Admitted) (R' := Arch.OneSetup.relation Arch.OneSetup.alone pp) (placing := placings pp passes) (allows := fun _ => pp.files.allows) (group := fun _ => ())
    (faithful d.1 _) (fun _ _ _ _ => Arch.Proof.holds_iff) ⟨FromKeys.falls takes _ fun _ => KL.Picked.OneSetup.Proof.tied takes, FromKeys.hides d.1 takes.1 _, Keyed.InBatches.blindAfter,
      Keyed.InBatches.apartAfter (modes := pp.files.modesUnder d.1) (place := id) (Y := pp.files.outerUnder d.1) (Keyed.InBatches.slottedUnder passes.setup d.1) (Keyed.InBatches.fewBatchUnder passes.setup takes.1.formed.1 d.1) le_rfl⟩
end KL.Arch.InBatches.Picked.OneSetup.WithKeys
namespace KL.Arch.InBatches.Picked.Rooms.WithKeys
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve CommitAndProve.Preprocessing
open CommitAndProve.Architecture.FromKeyed (hashedInBatches hashedInBatches_isSecure)
open KL.Picked (broughtGame openGame pickedError FallsByKey)
open Keyed.Rooms (Planner PublicParameters)
open KL.Picked.Rooms (Sealer Digests digests Admitted)
open InBatches.Rooms (Placings onBatches Run)
open Keyed.InBatches.Rooms
open Lifetime (turns)
variable [Lifetime] {pp : PublicParameters} {passes : pp.Passes}
def roomKeys (bytes : passes.rooms.Seal) (run : Run passes) : RoomKeys (FromKeys.keyed bytes run).argument (·.1) := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (Arch.Rooms.home passes) id (.refl _) (.refl _)
def keyed (bytes : passes.rooms.Seal) (run : Run passes) (placing : Placing fun mode : pp.Mode => mode.1) : BatchedAfter 256 pp.Room pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  (FromKeys.keyed bytes run).moved (placing.seats fun ρ => (pp.room ρ).allows) (roomKeys bytes run)
def named (rules : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) (placings : Placings) (pp : PublicParameters) (d : Digests pp) : BatchedAfter 256 pp.Room pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  .ifPasses (KL.Picked.Rooms.Takes pp d) fun takes => keyed (d.1 takes.toAreRooms) (rules pp takes.toPasses) (placings pp takes.toPasses)
/-- **The scheme**, for any planner, sealer, rules to draw from, key schedule and law of the places. -/
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rules : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) (placings : Placings) : Architecture.HashedBatches 256 (onBatches placings) :=
  hashedInBatches _ planner.derive (fun pp => (digests sealer pp).asExperimentStep.toCommitAndProve) (fun _ _ => ()) (named rules placings) (fun pp _ => pp.par.requests) (fun pp _ => pp.par.links) fun _ => turns
theorem faithful (bytes : passes.rooms.Seal) (run : Run passes) : (roomKeys bytes run).Faithful :=
  InBatches.Proof.faithful (modes := KL.Picked.Kits.modes bytes) (place := Keyed.Indexed.Rooms.place _) (model := KL.Picked.Kits.weightsOf bytes) (safeguard := KL.Picked.Kits.safeguardOf bytes) (inner := Under.inner passes bytes []) (count := turns)
    fun _ _ => by unfold Under.index KL.Picked.Rooms.index; erw [through_evaluate_bind]; rfl
/-- **Batches for rooms, with all picks after queries and all draws from keys.** -/
theorem isSecure (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rules : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) (placings : Placings) : let ε a b := pickedError (asks + 4484) (a + b)
    (scheme planner sealer rules placings).IsSecure (fun spec par => Admitted sealer (planner.derive spec par)) 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 := by
  refine hashedInBatches_isSecure (t := 0) (loud := 68) (all := 2 ^ 53 + 2 ^ 42) (v := 2 ^ 51) (n := 2 ^ 56) (β := pickedError (asks + 4484)) (ε := pickedError (asks + 4484)) (broughtGame 0) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (broughtGame 0)
    (fun pp => .step (.of (KL.Picked.Rooms.Proof.tested sealer pp).queryBound)) (by omega) (fun q => ?_) (le_of_eq_of_le (add_right_comm ..) (add_le_add Keyed.Once.plainError_le le_rfl)) (fun pp d => ?_) fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
      ⟨(congrArg (fun X : BatchedAfter .. => X.argument.GivesKeys) (BatchedAfter.ifPasses_pos takes)).mpr ((Moves.givesKeys _).2 Keyed.InBatches.keysAfter), ⟨⟨(0 : Fin _)⟩, fun _ => ⟨(0 : Fin _), rfl⟩⟩, InBatches.Proof.some, fun _ => takes.requests.1⟩⟩
  · have a := (KL.Picked.Proof.within (paid := asks + 4484) (q := q) (a := asks + 4416 + 68) (n := asks + 4416 + (2 ^ 53 + 2 ^ 42)) (by omega) (by omega))
    have b := (KL.Picked.Proof.within (paid := asks + 4484) (q := q) (a := 0) (n := asks + 4416 + (2 ^ 53 + 2 ^ 42) + 7 * 2 ^ 48) (by omega) (by omega)).2
    exact ⟨⟨a.1, a.2, a.2⟩, a.1, by rwa [show q + (asks + 4416 + (2 ^ 53 + 2 ^ 42) + 7 * 2 ^ 48) + 2 ^ 48 = q + (asks + 4416 + (2 ^ 53 + 2 ^ 42)) + 2 ^ 51 by omega] at b⟩
  refine BatchedAfter.ifPasses_cases (fun X => FallsByKey X.named _ _ _ _ _ _ _ _ _ _ ∧ X.named.Hides _ _ _ _ _ _ _ _ _ ∧ X.Blind ∧ X.Apart _ _) (fun takes => ?_) ⟨BatchedAfter.refusing_falls, BatchedAfter.refusing_hides, BatchedAfter.refusing_blind, BatchedAfter.refusing_apart⟩
  have passes := takes.toPasses; let bytes := d.1 takes.toAreRooms
  simp only [Architecture.FromKeyed.below, onBatches, dif_pos passes, exists_prop_of_true passes]
  exact movedAfter (R := Keyed.InBatches.relation id pp.Valid pp.IsVerdict pp.Admitted) (R' := Arch.Rooms.relation Arch.Rooms.alone pp) (placing := placings pp passes) (allows := fun ρ => (pp.room ρ).allows) (group := fun _ => ())
    (faithful bytes _) (fun _ _ _ _ => Arch.Proof.holds_iff) ⟨FromKeys.falls takes _ fun _ => KL.Picked.Rooms.Proof.tied takes, FromKeys.hides takes.toChecked bytes _, Keyed.InBatches.blindAfter,
      Keyed.InBatches.apartAfter (modes := KL.Picked.Kits.modes bytes) (place := Keyed.Indexed.Rooms.place _) (Y := passes.rooms.outerUnder bytes) (slottedUnder bytes) (fewBatchUnder bytes takes.formed.1) le_rfl⟩
end KL.Arch.InBatches.Picked.Rooms.WithKeys
namespace KL.Arch.InBatches.Picked.Any.WithKeys
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve CommitAndProve.Preprocessing
open CommitAndProve.Architecture.FromKeyed (hashedInBatches hashedInBatches_isSecure)
open KL.Picked (broughtGame openGame pickedError FallsByKey)
open Keyed.Any (Planner PublicParameters)
open KL.Picked.Any (Sealer Digests digests Admitted)
open InBatches.Any (Placings onBatches Run)
open Keyed.InBatches.Any
open Lifetime (turns)
variable [Lifetime] (most : ℕ) {pp : PublicParameters} (passes : pp.Passes) (bytes : passes.keys.Seal)
/-- Prover and verifier key are the number of the setup alone. -/
def roomKeys (run : Run passes) : RoomKeys (FromKeys.keyed bytes run).argument (·.1) := ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => name, fun name _ => name⟩
def keyed (run : Run passes) (placing : Placing fun mode : pp.Mode => mode.1) : BatchedAfter 256 pp.Name pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  (FromKeys.keyed bytes run).moved (placing.seats fun ρ => (pp.publicFiles ρ).allows) (roomKeys passes bytes run)
omit passes bytes
def named (rules : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) (placings : Placings) (pp : PublicParameters) (d : Digests pp) : BatchedAfter 256 pp.Name pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  .ifPasses (KL.Picked.Any.Takes most pp d) fun takes => keyed takes.toPasses (d.1 takes.toAreKeys) (rules pp takes.toPasses) (placings pp takes.toPasses)
/-- **The scheme**, for any planner, sealer, rules to draw from, key schedule and law of the places. -/
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rules : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) (placings : Placings) : Architecture.HashedBatches 256 (onBatches placings) :=
  hashedInBatches _ planner.derive (fun pp => (digests most sealer pp).asExperimentStep.toCommitAndProve) (fun _ _ => ()) (named most rules placings) (fun pp _ => pp.par.requests) (fun pp _ => pp.par.links) fun _ => turns
variable {most}
/-- **Batches for any keys whose numbers lie below a bound, with all picks after queries and all draws from keys.** -/
theorem isSecure (planner : Planner) {asks} (few : asks + 138 * most ≤ 2 ^ 40) (sealer : Sealer asks) (rules : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) (placings : Placings) : let ε a b := pickedError (asks + 138 * most + 4) (a + b)
    (scheme most planner sealer rules placings).IsSecure (fun spec par => Admitted most sealer (planner.derive spec par)) 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 := by
  let paid := asks + 138 * most + 4
  refine hashedInBatches_isSecure (t := 0) (loud := 4) (all := 2 ^ 42) (v := 2 ^ 51) (n := 2 ^ 56) (β := pickedError paid) (ε := pickedError paid) (broughtGame 0) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (broughtGame 0)
    (fun pp => .step (.of (KL.Picked.Any.Proof.tested sealer pp).queryBound)) (by omega) (fun q => ?_) (le_of_eq_of_le (add_right_comm ..) (add_le_add Keyed.Once.plainError_le le_rfl)) (fun pp d => ?_) fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
      ⟨(congrArg (fun X : BatchedAfter .. => X.argument.GivesKeys) (BatchedAfter.ifPasses_pos takes)).mpr ((Moves.givesKeys _).2 Keyed.InBatches.Late.keysAfter),
        ⟨⟨Keyed.Any.PublicParameters.base _⟩, fun _ => ⟨Keyed.Any.PublicParameters.base _, rfl⟩⟩, InBatches.Proof.some, fun _ => takes.requests.1⟩⟩
  · have a := KL.Picked.Proof.within (paid := paid) (q := q) (a := asks + 138 * most + 4) (n := asks + 138 * most + 2 ^ 42) le_rfl (by omega)
    have b := (KL.Picked.Proof.within (paid := paid) (q := q) (a := 0) (n := asks + 138 * most + 2 ^ 42 + 7 * 2 ^ 48) (by omega) (by omega)).2
    exact ⟨⟨a.1, a.2, a.2⟩, a.1, by rwa [show q + (asks + 138 * most + 2 ^ 42 + 7 * 2 ^ 48) + 2 ^ 48 = q + (asks + 138 * most + 2 ^ 42) + 2 ^ 51 by omega] at b⟩
  refine BatchedAfter.ifPasses_cases (fun X => FallsByKey X.named _ _ _ _ _ _ _ _ _ _ ∧ X.named.Hides _ _ _ _ _ _ _ _ _ ∧ X.Blind ∧ X.Apart _ _) (fun takes => ?_) ⟨BatchedAfter.refusing_falls, BatchedAfter.refusing_hides, BatchedAfter.refusing_blind, BatchedAfter.refusing_apart⟩
  have passes := takes.toPasses; let bytes := d.1 takes.toAreKeys
  simp only [Architecture.FromKeyed.below, onBatches, dif_pos passes, exists_prop_of_true passes]
  exact movedAfter (R := Keyed.InBatches.relation id pp.Valid pp.IsVerdict pp.Admitted) (R' := Arch.Any.relation Arch.Any.alone pp) (placing := placings pp passes) (allows := fun ρ => (pp.publicFiles ρ).allows) (group := fun _ => ()) (P := roomKeys passes bytes (rules pp passes))
    (Arch.Proof.faithful_of fun _ => ⟨_, Keyed.CommitKeys.index_run rfl, fun _ => rfl⟩) (fun _ _ _ _ => Arch.Proof.holds_iff) ⟨FromKeys.falls takes _ fun _ => KL.Picked.Any.Proof.tied takes, FromKeys.hides takes.toChecked bytes _, Keyed.InBatches.Late.blindAfter,
      Keyed.InBatches.Late.apartAfter (modes := Final.Keys.Under.modes bytes) (place := Keyed.Late.Any.place _) (Y := passes.keys.outerUnder bytes) (Under.slotted bytes) (Under.fewBatch bytes takes.formed) le_rfl⟩
end KL.Arch.InBatches.Picked.Any.WithKeys
