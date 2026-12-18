-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRequestMet.lean: the theorems of KL/ArchRequestTop aren't empty. Behind the programs' yeses the checks pass, and each listed score has right and wrong requests at each allowed temperature (Met). Each accepted spec has a listed score. Laws of the places exist, and the premise on the bit of a try can always be met.
Limits. A wrong reply is shown at scores that allow no gap; at the others only wrong bits, and score 20 takes every well-formed reply. Premises and limits are those of the statements that these come from. -/
import KL.ArchRequestTop
import KL.KeyedGJoinedMet
import KL.PathsSchemeKeysSame
import KL.KeyedTopKits
import KL.FinalSpecRows
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch
open KL.Klv hiding turns
open KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open KL.Arch.Proof
open KL.Keyed.InOrder (itsFirst)
open KL.Keyed.OneSetup (Pinned)
namespace Proof
/-- At any temperature up to 320, on the prompt of a well-formed text: a right reply at each score, and one that is wrong at each score that allows no gap. -/
theorem warm [Lifetime] (setup : Setup) (w : setup.Weights) {c words reply} (fit : setup.WellFormed (c :: words) reply) {heat : ℕ} (mild : heat ≤ 320) : ∃ x : Request, x.temperature = heat ∧ (∀ score, setup.ValidOutput w (Request.text { x with score }) x.reply) ∧
    ∃ other, ∀ score < 42, setup.WellFormed (score :: x.words) other ∧ (score % 7 = 0 → ¬setup.ValidOutput w (score :: x.words) other) := by
  have long : 9 < words.length := by have := fit.2.2.1; simp only [Ends.request, List.length_cons] at this; omega
  obtain ⟨a, b, c', d, e, f, g, h, t, rest, rfl⟩ : ∃ a b c d e f g h t rest, words = a :: b :: c :: d :: e :: f :: g :: h :: t :: rest :=
    match words, long with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  have cold : setup.WellFormed (c :: a :: b :: c' :: d :: e :: f :: g :: h :: heat :: rest) reply :=
    ⟨fit.1, fun x m => by have k := fit.2.1 x; simp only [List.tail_cons, List.mem_cons] at m k; rcases m with m | m | m | m | m | m | m | m | rfl | m <;> first | exact k (by simp [m]) | exact mild.trans_lt (by norm_num),
      fit.2.2.1, fit.2.2.2.1, mild, fit.2.2.2.2.2⟩
  obtain ⟨token, own⟩ := Keyed.OneSetup.Proof.ownReply setup w cold
  have two := (Final.Proof.facts setup).2.2.2.2.1.1
  have one := own 0 (by decide)
  refine ⟨⟨rest, [token], ![a, b, c', d, e, f, g, h], heat, 0, 0⟩, rfl, fun s => own s s.2, [if token = 0 then 1 else 0], fun score lt => ⟨Keyed.OneSetup.Proof.anyClass (c := 0) ?_ lt, fun exact valid => ?_⟩⟩
  · obtain ⟨u, v, p, q, r, s, ⟨y, z⟩, k⟩ := one.1
    have some : 0 < rest.length := by simpa [Ends.request] using p
    refine ⟨u, v, p, by simp [Ends.request, Ends.Request.length, Request.words], r, fun x m => ?_, ⟨fun i m => (y i m).symm ▸ ?_, by simpa [Ends.request, Ends.Request.length, Request.words] using z⟩, by simpa [Ends.request, Ends.Request.length, Request.words] using k⟩
    · obtain m | m := List.mem_append.1 m; · exact s x (List.mem_append_left _ m)
      rw [List.mem_singleton.1 m]; split; exacts [two, Nat.zero_lt_two.trans_le two]
    · exact (List.getD_append _ _ _ _ some).trans (List.getD_append _ _ _ _ some).symm
  · have i := (validOutput_atExactClass setup w 0 rfl ..).1 one 0 (by simp); have j := (validOutput_atExactClass setup w score exact ..).1 valid 0 (by simp)
    have := Option.some.inj (i.symm.trans j); simp only [List.getElem_cons_zero] at this; split at this <;> rename_i z; exacts [Nat.zero_ne_one (z.symm.trans this), z this]
theorem allowed {files : PublicFiles} {x : Request} (mild : x.temperature ≤ files.schedules.hottest) (listed : files.schedules.scores.testBit x.score) : files.allows x.text := by
  have : x.text.getD 9 0 = x.temperature := by simp [Request.text, Request.words, List.ofFn_succ]
  simp only [PublicFiles.allows, Papers.allows, this]; simpa [Request.text, mild] using listed
variable [Lifetime]
theorem met {Room W S Sh : Type} {R : Relation Room W S Request Sh} {ρ total} (setup : Setup) (at' : W → setup.Weights) (on : S → setup.Safeguard) (same : ∀ w s x, R.holds ρ w s x ↔ setup.Holds (at' w) (on s) x.asked)
    (takes : total → ∀ x : Request, setup.WellFormed x.text x.reply → setup.allows x.text → R.takes ρ x) (text : W → S → ∃ words reply, setup.WellFormed (0 :: words) reply) : Met R ρ total setup := by
  refine ⟨takes, fun w s score heat listed mild => ?_⟩
  obtain ⟨_, _, fit⟩ := text w s; obtain ⟨x, rfl, right, other, wrong⟩ := warm setup (at' w) fit (le_min_iff.1 mild).2
  have ok reply bits : setup.allows (Request.text { x with score, reply, bits }) := allowed (le_min_iff.1 mild).1 listed
  refine ⟨?_, fun exact => ⟨{ x with score, reply := other }, ⟨rfl, rfl⟩, ok .., (wrong score score.2).1, fun _ k => (wrong score score.2).2 exact ((same ..).1 k).2.1⟩⟩
  obtain ⟨bits, is, one⟩ := Final.Proof.oneVerdict setup (at' w) (on s) (right score).1
  exact ⟨{ x with score, bits }, ⟨rfl, rfl⟩, (same ..).2 ⟨ok .., right score, is⟩, fun t => takes t _ (right score).1 (ok ..), bits + 1, fun k => absurd (one _ ((same ..).1 k).2.2) (Nat.succ_ne_self bits)⟩
end Proof
/-- **The files list a score of the spec.** The highest temperature is at most 320. Score 0, which allows no gap, is listed or, without Scored, score 20. -/
def ListsAScore (spec : Dsl.Files) (files : PublicFiles) : Prop := files.schedules.hottest ≤ 320 ∧ ∃ read, Dsl.readSpec spec = .ok read ∧ files.schedules.scores.testBit (if read.inner.decoding.score.isSome then 0 else 20)
namespace Proof
variable [Lifetime]
omit [Lifetime] in
theorem listsAScore (setup : Setup) {pinned : Pinned} {spec par} (states : pinned.States setup spec par) : ListsAScore spec setup := by
  obtain ⟨x, -, ⟨⟨_, read, -⟩, -⟩, tie, -⟩ := Keyed.Top.Proof.overTheSpec setup states
  exact ⟨tie.scores.2.2 ▸ tie.scores.1.2, _, read, Final.Proof.listed' tie⟩
omit [Lifetime] in
/-- In a room the relation is that of its files. -/
theorem inRoom {pp : Keyed.Rooms.PublicParameters} (are : pp.AreRooms) (ρ w s) (x : Request) : ((pp.room ρ).allows x.text ∧ Rooms.Valid pp ρ w x.text x.reply ∧ Rooms.IsVerdict pp ρ w s x.text x.reply x.bits) ↔
    (are.rooms.setup ρ).Holds (Final.Rooms.Weights.at (rooms := are.rooms) w ρ) (Final.Rooms.Safeguard.at (rooms := are.rooms) s ρ) x.asked :=
  ⟨fun ⟨a, ⟨_, b⟩, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨are, b⟩, are, c⟩⟩
theorem metInRoom {Room W S Sh : Type} {R : Relation Room W S Request Sh} {ρ total} {pp : Keyed.Rooms.PublicParameters} (are : pp.AreRooms) (i : pp.Room) (at' : W → pp.Weights) (on : S → pp.Safeguard)
    (same : ∀ w s x, R.holds ρ w s x ↔ (pp.room i).allows x.text ∧ Rooms.Valid pp i (at' w) x.text x.reply ∧ Rooms.IsVerdict pp i (at' w) (on s) x.text x.reply x.bits)
    (takes : total → ∀ x : Request, (pp.room i).WellFormed x.text x.reply → (pp.room i).allows x.text → R.takes ρ x) (text : W → S → ∃ words reply, (pp.room i).WellFormed (0 :: words) reply) : Met R ρ total (pp.room i) :=
  met (are.rooms.setup i) _ _ (fun _ _ _ => (same ..).trans (inRoom are ..)) takes text
omit [Lifetime] in
theorem onePlace (files : PublicFiles) (whole : ¬files.shared) : Subsingleton files.Places := by
  obtain ⟨_, _, _ | _⟩ := files; exacts [inferInstanceAs (Subsingleton Unit), absurd rfl whole]
/-- Beside a first room each room has one choice of places, and without one no try is kept. -/
theorem evenInKits {W : Type} {pp : Keyed.OwnCounts.PublicParameters} (each : ∀ kit, (pp.kit kit).Passes) {order : Keyed.InOrder.OwnCounts.Order} {R : Relation pp.Key W pp.Safeguards Keyed.Request Unit} {R' : Relation (Shared.Room pp) W pp.Safeguards Request Unit}
    (placing : Placing Shared.room R.takes) {kept : pp.Key → W → pp.Safeguards → Keyed.Request → Bool} (same : ∀ mode w s x, R'.holds (Shared.room mode) w s x → R.holds (mode, x.score) w s x.below) (takes : ∀ ρ x, R'.takes ρ x → SomePlaces Shared.room R.takes ρ x)
    (none : ∀ key w s r, R.holds key w s r → R.takes key r → ¬(pp.kit key.1.1).first (order pp key.1.1 key.1.2).1 → kept key w s r = false) :
    placing.Even (R'.showing fun ρ w s x => kept (placing.place ρ x 0, x.score) w s x.below) kept := by
  intro ρ w s x a b r le
  by_cases first : ∃ room, (pp.kit ρ.1).first room
  · have one (m m' : pp.Place) (e : Shared.room m = ρ) (e' : Shared.room m' = ρ) : m = m' := by
      obtain ⟨_, _, p⟩ := m; obtain ⟨_, _, q⟩ := m'; cases e; cases e'
      cases (onePlace _ (Keyed.InOrder.wholeBesideFirst (each _) first _)).elim p q; rfl
    rw [one _ _ (placing.stays ρ x r) (placing.stays ρ x 0)]; rfl
  · have k r (le : r ≤ placing.draws ρ x) := none (placing.place ρ x r, x.score) w s x.below (same _ _ _ _ ((placing.stays ..).symm ▸ a)) (placing.fits ρ x (takes _ _ b) r le)
      fun y => first (congrArg Sigma.fst (placing.stays ρ x r) ▸ (⟨_, y⟩ : ∃ room, (pp.kit (placing.place ρ x r).1).first room) :)
    exact (k r le).trans (k 0 (Nat.zero_le _)).symm
/-- As Rostered.ordered, with a request at a given temperature. The room asked has one choice of places. -/
theorem triedCool {pp : Keyed.Rooms.PublicParameters} (passes : pp.Passes) (klr : Keyed.InOrder.Rostered passes.toAreRooms) (w s i) (first : pp.first i) : ∃ asked : pp.Mode, (itsFirst pp asked).1 = i ∧ (∀ spot, ⟨asked.1, spot⟩ = asked) ∧ ∀ (c : Fin 42), ∀ heat ≤ 320, ∃ x : Request,
    (x.score = c ∧ x.temperature = heat) ∧ (pp.relation.holds (asked, c) w s x.below ∧ pp.relation.takes (asked, c) x.below) ∧ (pp.room (itsFirst pp asked).1).Admitted (itsFirst pp asked).2 [Keyed.alone c x.below] := by
  have terms := (klr.ordered passes).1.terms
  obtain ⟨_, _, lined, yes⟩ := klr.yes; let rooms := passes.rooms; have each := (roomsChecker_givesStaff rooms lined yes).2
  obtain ⟨t, total, same⟩ := (each i).1.1; obtain ⟨places, takes⟩ := Keyed.Rooms.somePlaces_takeAll passes ⟨w⟩ t total
  obtain ⟨_, _, fit, -⟩ := (Keyed.OneSetup.Proof.both _ _ (Final.Rooms.Safeguard.at (rooms := rooms) s t) ((each t).2.2 (Final.Rooms.Weights.at (rooms := rooms) w t)).2).2
  have some : ∃ other : pp.Mode, pp.first other.1 ∧ (pp.files other.1).schedules.terms = (pp.files t).schedules.terms := ⟨⟨i, (Final.Proof.facts (rooms.setup i)).2.1.some⟩, first, same.symm⟩
  have e : itsFirst pp ⟨t, places⟩ = some.choose := dif_pos some
  have whole := Keyed.InOrder.wholeBesideFirst passes ⟨i, first⟩
  refine ⟨⟨t, places⟩, e ▸ (each i).1.2 _ (some.choose_spec.2.trans same) (some.choose_spec.1.trans first.symm), fun _ => congrArg _ ((onePlace (pp.room t) (whole t)).elim ..), fun c heat mild => ?_⟩
  obtain ⟨x, cold, right, -⟩ := warm _ (Final.Rooms.Weights.at (rooms := rooms) w t) fit mild
  obtain ⟨v, is, -⟩ := Final.Proof.oneVerdict (rooms.setup t) _ (Final.Rooms.Safeguard.at (rooms := rooms) s t) (right c).1
  have taken := takes c (Request.below { x with score := c, bits := v }) (right c).1
  refine ⟨{ x with score := c, bits := v }, ⟨rfl, cold⟩, ⟨⟨⟨passes.toAreRooms, right c⟩, by rintro _ ⟨⟩; exact ⟨passes.toAreRooms, is⟩⟩, taken⟩, ?_⟩
  have k {a b : PublicFiles} (x : ¬a.shared) (y : ¬b.shared) (e : b.schedules.terms = a.schedules.terms) (n : 0 < b.schedules.slots) {m m' r} (v : a.Admitted m [r]) : b.Admitted m' [r] := by
    obtain ⟨_, _, _ | _⟩ := a <;> obtain ⟨_, _, _ | _⟩ := b <;> first | exact ⟨n, e ▸ v.2⟩ | exact absurd rfl x | exact absurd rfl y
  exact k (whole t) (whole _) (terms _) (Keyed.Rooms.Proof.slots (passes.staff ⟨w⟩) (itsFirst pp ⟨t, places⟩)).1 taken.2
omit [Lifetime] in
theorem atPlace {pp : Keyed.OwnCounts.PublicParameters} {Takes} (placing : Placing (Shared.room (pp := pp)) Takes) {kit} {asked : (pp.kit kit).Mode} (one : ∀ spot, ⟨asked.1, spot⟩ = asked) (x r) : placing.place ⟨kit, asked.1⟩ x r = ⟨kit, asked⟩ := by
  obtain ⟨i, spot⟩ := asked
  have at' := placing.stays ⟨kit, i⟩ x r
  generalize placing.place ⟨kit, i⟩ x r = m at at' ⊢
  obtain ⟨_, _, p⟩ := m; cases at'; exact congrArg _ (one p)
end Proof
namespace Top
variable [Lifetime]

/-! ## Laws of the places, and bits -/

/-- **Laws exist**, among them rules without a draw, whatever the provider below takes. -/
theorem placingsExist {copies : ℕ} : (∀ Takes, ∃ placings : OneSetup.Placings Takes, ∀ pp passes, (placings pp passes).draws = 0) ∧ (∀ Takes, ∃ placings : Rooms.Placings Takes, ∀ pp passes, (placings pp passes).draws = 0) ∧
    (∀ Takes, ∃ placings : Any.Placings Takes, ∀ pp passes, (placings pp passes).draws = 0) ∧ (∃ placings : Kits.Placings copies, ∀ pp passes, (placings pp passes).draws = 0) ∧
    (∃ placings : Shared.Placings copies, ∀ pp passes, (placings pp passes).draws = 0) ∧ ∃ placings : Rooted.Placings copies, ∀ pp passes, (placings pp passes).draws = 0 := by
  refine ⟨fun Takes => ?_, fun Takes => ?_, fun Takes => ?_, ?_, ?_, ?_⟩
  · choose placings k using fun (pp : Keyed.OneSetup.PublicParameters) (passes : pp.Passes) => placed (Takes := Takes pp) (room := fun _ => ()) fun _ => ⟨passes.first, rfl⟩; exact ⟨placings, k⟩
  · choose placings k using fun (pp : Keyed.Rooms.PublicParameters) (passes : pp.Passes) => placed (Takes := Takes pp) (room := (·.1)) fun ρ => ⟨Rooms.home passes ρ, rfl⟩; exact ⟨placings, k⟩
  · choose placings k using fun (pp : Keyed.Any.PublicParameters) (passes : pp.Passes) => placed (Takes := Takes pp) (room := (·.1)) fun ρ => ⟨Any.home passes ρ, rfl⟩; exact ⟨placings, k⟩
  · choose placings k using fun (pp : Keyed.SeveralKits.PublicParameters) (passes : pp.Passes copies) => placed (Takes := pp.relation.takes) (room := Kits.room) fun ρ => ⟨⟨ρ.1, Rooms.home (passes.each ρ.1) ρ.2⟩, rfl⟩; exact ⟨placings, k⟩
  · choose placings k using fun (pp : Keyed.OwnCounts.PublicParameters) (passes : pp.Passes copies) => placed (Takes := Shared.among pp) (room := Shared.room) fun ρ => ⟨(Shared.home passes ρ).1, rfl⟩; exact ⟨placings, k⟩
  · choose placings k using fun (pp : Keyed.OwnRoot.PublicParameters) (passes : pp.Passes copies) => placed (Takes := Shared.among pp.kits) (room := Shared.room) fun ρ => ⟨(Rooted.home passes ρ).1, rfl⟩; exact ⟨placings, k⟩
/-- **The premise on the bit can always be met**, for every provider and law: take the bit at the places of draw 0. -/
theorem bitsExist {copies : ℕ} {seatings order} :
    (∀ {kept} (_ : Keyed.Joined.WithKeys.Provider copies seatings order kept) (placings : Shared.Placings copies), ∃ bit : Shared.Bit, ∀ pp (passes : pp.Passes copies), let placing := placings pp passes
      placing.Even ((Shared.relation pp).showing (bit pp)) (kept pp) ∧ ∀ ρ weights safeguards x, bit pp ρ weights safeguards x = kept pp (placing.place ρ x 0, x.score) weights safeguards x.below) ∧
    ∀ {kept} (_ : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept) (placings : Rooted.Placings copies), ∃ bit : Rooted.Bit, ∀ pp (passes : pp.Passes copies), let placing := placings pp passes
      placing.Even ((Rooted.relation pp).showing (bit pp)) (kept pp) ∧ ∀ ρ rows safeguards x, bit pp ρ rows safeguards x = kept pp (placing.place ρ x 0, x.score) rows safeguards x.below := by
  refine ⟨fun {kept} provider placings => ⟨fun pp => if passes : pp.Passes copies then fun ρ w s x => kept pp ((placings pp passes).place ρ x 0, x.score) w s x.below else fun _ _ _ _ => false, fun pp passes => ?_⟩,
    fun {kept} provider placings => ⟨fun pp => if passes : pp.Passes copies then fun ρ w s x => kept pp ((placings pp passes).place ρ x 0, x.score) w s x.below else fun _ _ _ _ => false, fun pp passes => ?_⟩⟩ <;> simp only [dif_pos passes, implies_true, and_true]
  · exact evenInKits (R := Keyed.AsRun.Kits.relation pp) passes.each _ (fun _ _ _ _ k => ((sharedHolds ..).1 k).2) (fun _ _ => And.right) fun _ _ _ _ => Keyed.Joined.WithKeys.noBitWithoutFirst provider passes
  · exact evenInKits (R := Keyed.Joined.UnderRoot.relation pp) passes.each _ (fun _ _ _ _ k => ((rootedHolds ..).1 k).2) (fun _ _ => And.right) fun _ _ _ _ a b total => Bool.eq_false_iff.2 fun k => total (provider.fits pp passes _ _ _ _ a b k).1

/-! ## Behind the programs -/

/-- **Where the check passes, the files list a score of the spec** (ListsAScore). Each kit is rooms that pass. -/
theorem aScoreIsListed : (∀ pp : Keyed.OneSetup.PublicParameters, pp.Passes → ListsAScore pp.spec pp.files) ∧ (∀ pp : Keyed.Rooms.PublicParameters, pp.Passes → ∀ room, ListsAScore pp.spec (pp.room room)) ∧
    ∀ pp : Keyed.Any.PublicParameters, pp.Passes → ∀ name : pp.Name, ListsAScore (pp.spec name) (pp.publicFiles name) :=
  ⟨fun _ passes => listsAScore passes.setup passes.toStates, fun _ passes room => listsAScore (passes.rooms.setup room) (passes.stated room), fun _ passes name => listsAScore (passes.keys.setup name) (passes.stated name)⟩
/-- **One setup**, behind klv's keep with a spec, its seal and klq's yes, for both provers. -/
theorem notEmpty : (Nonempty Keyed.OneSetup.Rules ∧ ∃ seatings, Nonempty (Keyed.AsRun.OneSetup.Runs seatings)) ∧ ∀ {pin texts statement tokens certificates oneTimeNames batchNames build kept sealed out plans veil report inputs} (spec : Dsl.Files) (parameters : String),
    Dsl.tiedKey pin texts statement spec parameters = some inputs → Entry.keep pin texts certificates oneTimeNames batchNames (some statement) tokens build = some kept → Entry.sealingAll build (blake false kept) kept sealed = some out →
    Klp.checks certificates oneTimeNames batchNames plans veil (some statement) tokens pin texts = some report → report.yes →
    ∃ setup : Setup, setup.KeptAs build kept ∧ setup.Beside certificates oneTimeNames batchNames ∧ Nonempty setup.Weights ∧
      (2 ^ 13 ≤ report.serves ∧ 1 ≤ report.links ∧ Nonempty setup.Safeguard ∧ ∀ requests links,
      let pp : Keyed.OneSetup.PublicParameters := ⟨⟨⟨pin, texts, statement, tokens⟩, setup, plans⟩, spec, parameters, requests, links⟩
      (1 ≤ requests → requests ≤ min report.serves Lifetime.turns → links ≤ min report.links (2 ^ 15) → Keyed.Once.OneSetup.Passes pp) ∧
      Met (OneSetup.relation OneSetup.alone pp) () True setup ∧ Met (OneSetup.relation OneSetup.among pp) () True setup) := by
  refine ⟨⟨Keyed.Once.OneSetup.notEmpty.1, Keyed.AsRun.Proof.notEmpty.1.imp fun _ => And.left⟩, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ spec parameters a b c d e
  obtain ⟨setup, f, g, h, i, j, k, places, l⟩ := Keyed.Once.OneSetup.notEmpty.2 spec parameters a b c d e
  refine ⟨setup, f, g, h, i, j, k, fun requests links => ?_⟩
  intro pp; obtain ⟨passes, m⟩ := l requests links
  have text w s : ∃ words reply, setup.WellFormed (0 :: words) reply := let ⟨r, _, fit, _⟩ := (m.2 w s).2; ⟨_, _, fit⟩
  exact ⟨passes, met setup id id (fun _ _ _ => .rfl) (fun _ x fit ok => ⟨ok, places, rfl, m.1 x.score x.below fit⟩) text,
    met setup id id (fun _ _ _ => .rfl) (fun _ x fit ok => ⟨ok, places, rfl, (Keyed.AsRun.sameRelation.1 pp).2 _ _ (m.1 x.score x.below fit)⟩) text⟩
/-- **Rooms**, behind the tie, a seal on each room's kept file and klr's yeses, short of a collision among the digests of the indexes. -/
theorem notEmpty_forRooms : (Nonempty Keyed.Rooms.Rule ∧ ∃ seatings, Nonempty (Keyed.AsRun.Rooms.Runs seatings)) ∧ ∀ {kinds} (rooms : Final.Rooms kinds) (pinned : rooms.Room → Pinned) (spec : Dsl.Files) (parameters : String),
    (∀ i, let own := pinned i; (rooms.setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement spec parameters).isSome) → ∀ {build : rooms.Room → String}, (∀ i, (rooms.setup i).SealedAllAs (build i)) →
    (∀ room other, IndexesApart (rooms.setup room) (rooms.setup other)) →
    ∀ {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Klp.Rooms.Line}, (∀ i, let files := rooms.files i; let own := pinned i
      Klp.Rooms.room files.certificates files.oneTimeNames files.batchNames (plans i) (first i) (some own.statement) own.tokens own.pin own.texts = some (lines i)) →
    Klp.Rooms.alike (List.ofFn lines) ∧ Klp.Rooms.fit (List.ofFn lines) →
    ∃ checked, (∀ i, (plans i).map Klp.Rooms.wide = some (checked i)) ∧ (2 ^ 13 ≤ (lines 0).serves ∧ 1 ≤ (lines 0).links) ∧ (Nonempty rooms.Weights ∧ Nonempty rooms.Safeguard) ∧
      ∀ requests links, 1 ≤ requests → requests ≤ min (lines 0).serves Lifetime.turns → links ≤ min (lines 0).links (2 ^ 15) →
        let pp : Keyed.Rooms.PublicParameters := ⟨⟨rooms.last, kinds, pinned, rooms.files, rooms.further, checked, first⟩, spec, parameters, requests, links⟩
        Keyed.Once.Rooms.Passes pp ∧ ∀ i, (∃ total, ¬first total ∧ (rooms.files total).schedules.terms = (rooms.files i).schedules.terms) ∧
          Met (Rooms.relation Rooms.alone pp) i (¬first i) (pp.room i) ∧ Met (Rooms.relation Rooms.among pp) i (¬first i) (pp.room i) := by
  refine ⟨⟨Keyed.Once.Rooms.notEmpty.1, Keyed.AsRun.Proof.notEmpty.2.imp fun _ => And.left⟩, ?_⟩
  intro _ rooms pinned spec parameters a _ b c _ first _ d e
  refine (Keyed.Once.Rooms.notEmpty.2 rooms pinned spec parameters a b c d e).imp fun checked => .imp_right (.imp_right (.imp_right fun k requests links x y z => ?_))
  intro pp; obtain ⟨passes, k⟩ := k requests links x y z; refine ⟨passes, fun i => (k i).imp_right fun ⟨spot, m⟩ => ?_⟩
  have text w s : ∃ words reply, (pp.room i).WellFormed (0 :: words) reply := let ⟨r, _, fit, _⟩ := (m.2 w s).2; ⟨_, _, fit⟩
  exact ⟨metInRoom passes.toAreRooms i id id (fun _ _ _ => .rfl) (fun t x fit ok => ⟨ok, ⟨i, spot⟩, rfl, m.1 t x.score x.below fit⟩) text,
    metInRoom passes.toAreRooms i id id (fun _ _ _ => .rfl) (fun t x fit ok => ⟨ok, ⟨i, spot⟩, rfl, (Keyed.AsRun.sameRelation.2 pp).2 _ _ (m.1 t x.score x.below fit)⟩) text⟩
/-- **Any keys.** The check passes by Keyed.Once.Any.notEmpty; then each key behind klr is met. -/
theorem notEmpty_forAnyKeys {pp : Keyed.Any.PublicParameters} (passes : Keyed.Once.Any.Passes pp) (some : Nonempty pp.Weights) : (Nonempty Keyed.Any.Rule ∧ Nonempty pp.Safeguard ∧ ¬pp.first 0) ∧ ∀ (name : pp.Name) line, Keyed.Late.Any.Rostered pp line name →
    Met (Any.relation Any.alone pp) name (¬pp.first name) (pp.publicFiles name) ∧ Met (Any.relation Any.among pp) name (¬pp.first name) (pp.publicFiles name) := by
  obtain ⟨⟨a, b, -, c⟩, k⟩ := Keyed.Late.Any.requestsExist passes.toPasses some
  refine ⟨⟨a, b, c⟩, fun name line klr => ?_⟩
  obtain ⟨places, m, n⟩ := k name
  have are := passes.toAreKeys
  have text w s : ∃ words reply, (pp.publicFiles name).WellFormed (0 :: words) reply := let ⟨r, _, fit, _⟩ := (n line klr w s).2; ⟨_, _, fit⟩
  have both {Takes} (takes) : Met (Any.relation Takes pp) name (¬pp.first name) (pp.publicFiles name) := met (are.keys.setup name) (Keys.Weights.at (keys := are.keys) · name) (Keys.Safeguard.at (keys := are.keys) · name)
    (fun _ _ _ => ⟨fun ⟨a, ⟨_, b⟩, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨are, b⟩, are, c⟩⟩) takes text
  exact ⟨both fun t x fit ok => ⟨ok, ⟨name, places⟩, rfl, m t x.score x.below fit⟩, both fun t x fit ok => ⟨ok, ⟨name, places⟩, rfl, Keyed.AsRun.Proof.hasRoom (Admits := pp.Admitted) (m t x.score x.below fit)⟩⟩
open Klp.Rooms in
/-- **Kits**, behind klv's keep of each room with the tie, klr's yeses and klr beside. From this check to that with seals: Keyed.Once.Kits.notEmpty_forKits. -/
theorem notEmpty_forKits : (∀ copies, Nonempty (Keyed.SeveralKits.Rule copies)) ∧ ∀ {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit)) (pinned : ∀ kit, (sets kit).Room → Pinned) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String),
    (∀ kit i, let own := pinned kit i; ((sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) →
    ∀ {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line}, (∀ kit i, let files := (sets kit).files i; let own := pinned kit i
      room files.certificates files.oneTimeNames files.batchNames (plans kit i) (first kit i) (some own.statement) own.tokens own.pin own.texts = some (lines kit i)) →
    (∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit))) → ∀ {links : ℕ}, beside (List.ofFn fun kit => (lines kit 0, links)) →
    (∀ kit branch, ((sets kit).setup 0).Unfixed branch) → Sets.Kept sets → ∀ masters : Final.Beside.Masters sets (lines · 0), masters.count ≤ 16 →
    ∃ checked : ∀ kit, (sets kit).Room → Scrolls, (∀ kit i, (plans kit i).map Klp.Rooms.wide = some (checked kit i)) ∧ (∀ kit, 2 ^ 13 ≤ (lines kit 0).serves ∧ 1 ≤ (lines kit 0).links) ∧
      ∀ requests turns, 1 ≤ requests → (∀ kit, requests ≤ min (lines kit 0).serves (2 ^ 15)) → requests ≤ turns → turns * (last + 1) ≤ Lifetime.turns →
        let pp : Keyed.SeveralKits.PublicParameters := ⟨⟨last, masters.count, fun kit => let rooms := sets kit; ⟨rooms.last, kinds kit, pinned kit, rooms.files, rooms.further, checked kit, first kit⟩, masters.of, masters.keeper⟩,
          List.ofFn spec, List.ofFn parameters, requests, links, turns⟩
        pp.Passes ((last + 1) * (links + 1)) ∧ (Nonempty pp.Model ∧ Nonempty pp.Safeguards ∧ ∀ kit, ¬first kit 0) ∧ ∀ kit i, Met (Kits.relation pp) ⟨kit, i⟩ (¬first kit i) ((pp.kit kit).room i) := by
  refine ⟨fun _ => Keyed.Top.notEmpty_forKits.1, ?_⟩
  intro _ _ sets pinned spec parameters a _ first _ b c _ d e f masters g
  refine ((Keyed.Top.notEmpty_forKits (copies := 0)).2 sets pinned spec parameters a b c d e f masters g).imp fun checked => .imp_right (.imp_right fun k requests turns w x y z => ?_)
  intro pp; obtain ⟨passes, some', k⟩ := k requests turns w x y z; refine ⟨passes, ⟨passes.weights, some'⟩, fun kit i => ?_⟩
  obtain ⟨places, m⟩ := k kit i
  exact metInRoom (passes.each kit).toAreRooms i (·.1 kit) (·.1 kit) (fun _ _ _ => .rfl) (fun t x fit ok => ⟨ok, ⟨kit, i, places⟩, rfl, m.1 t x.score x.below fit⟩) fun w s => let ⟨r, _, fit, _⟩ := (m.2 w s).2; ⟨_, _, fit⟩
open Keyed.Own.ByKit (besideSaysYes) in
/-- **Kits that share a commitment**: yeses and premises as in Keyed.Joined.notEmpty. -/
theorem notEmpty_forSharedCommitments {last : ℕ} {size : Fin (last + 1) → ℕ} (given : ∀ kit, Fin (size kit + 1) → Keyed.Own.Given) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String)
    (yes : ∀ kit room, (given kit room).Yes (spec kit) (parameters kit)) {own} {links : Fin (last + 1) → ℕ} (beside : besideSaysYes own (List.ofFn fun kit => List.ofFn fun room => (given kit room).line) (List.ofFn links)) :
    ∃ setup : ∀ kit, Fin (size kit + 1) → Setup, (∀ kit room, let x := given kit room
      (setup kit room).Read x.pin x.texts (some x.statement) x.tokens ∧ (setup kit room).Beside x.certificates x.oneTimeNames x.batchNames ∧ (setup kit room).KeptAs x.build x.kept) ∧ let head kit := (given kit 0).line
    (Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ (given kit room).hashed (setup kit room)} →
    ((∀ kit, (head kit).copy.2.2.idle) ∨ ∀ kit, (head kit).copy.2 = (head 0).copy.2) → ∑ kit, (size kit + 1) ≤ 32 →
    ∀ guards ≤ 16, ∀ (guardOf : Fin (last + 1) → Fin guards) keeper, (∀ master, guardOf (keeper master) = master) → (own → guardOf.Injective) → (∀ i j, guardOf i = guardOf j → (head i).shares (head j) true) →
    ∃ (kinds : Fin (last + 1) → ℕ → Bool) (checked : ∀ kit, Fin (size kit + 1) → Scrolls), (∀ kit room, (given kit room).plans.map Klp.Rooms.wide = some (checked kit room)) ∧ (∀ kit, 2 ^ 13 ≤ (head kit).serves ∧ 1 ≤ (head kit).links) ∧
      ∀ (requests : Fin (last + 1) → ℕ) turns, (∀ kit, 1 ≤ requests kit ∧ requests kit ≤ min (head kit).serves (2 ^ 15)) → 1 ≤ turns → turns ≤ Lifetime.turns →
        let pp : Keyed.OwnCounts.PublicParameters := ⟨⟨last, guards, fun kit => ⟨size kit, kinds kit, (given kit · |>.toPinned), (setup kit · |>.toFiles), (setup kit · |>.further), checked kit, (given kit · |>.first)⟩, guardOf, keeper⟩,
          List.ofFn spec, List.ofFn fun kit => ⟨parameters kit, requests kit, links kit⟩, turns⟩
        (∃ passes : Keyed.InOrder.OwnCounts.Passes (∑ kit, (links kit + 1)) (fun pp kit => itsFirst (pp.kit kit)) pp, ∀ kit, Keyed.InOrder.Rostered (passes.once.each kit).toAreRooms ∧ ∀ room, (passes.once.each kit).rooms.setup room = setup kit room) ∧
        (Nonempty pp.Model ∧ Nonempty pp.Safeguards ∧ ∀ kit, ¬(given kit 0).first) ∧ ∀ kit i, Met (Shared.relation pp) ⟨kit, i⟩ (¬(given kit i).first) ((pp.kit kit).room i)) := by
  obtain ⟨setup, read, k⟩ := Keyed.Joined.notEmpty given spec parameters yes beside
  refine ⟨setup, read, fun no fixes rooms guards few guardOf keeper keeps alone shares => ?_⟩
  obtain ⟨kinds, checked, planned, sizes, k⟩ := k no fixes rooms guards few guardOf keeper keeps alone shares
  refine ⟨kinds, checked, planned, sizes, fun requests turns a b c => ?_⟩
  intro pp; obtain ⟨passes, some', each, -⟩ := k requests turns a b c
  refine ⟨passes, some', fun kit i => ?_⟩
  obtain ⟨spot, m⟩ := each kit i
  obtain ⟨passes, -⟩ := passes
  exact metInRoom (passes.once.each kit).toAreRooms i (·.1 kit) (·.1 kit) (fun _ _ _ => .rfl) (fun t x fit ok => ⟨ok, ⟨kit, i, spot⟩, rfl, (Keyed.AsRun.Kits.sameRelation pp).2 _ _ (m.1 t x.score x.below fit)⟩) fun w s => let ⟨r, _, fit, _⟩ := (m.2 w s).2; ⟨_, _, fit⟩
open Klp.Rooms Keyed.OwnRoot in
/-- **Under a pinned root**: yeses and premises as in Keyed.Joined.UnderRoot.passes_ofPrograms. -/
theorem notEmpty_underAPinnedRoot : ∀ {G : Final.Group} (yes : G.Checked), yes.rooted.Level → G.Apart → ∀ (guards : Keyed.UnderRoot.Guards G) (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count),
    (∀ kit, G.twins.memberOf (twinOf kit) = kit) ∧ (∀ e, G.twins.rootOf e = root) →
    (let bytes kit := (G.twins.root (twinOf kit)).bytes ((G.sets kit).setup 0).schedules ((G.sets kit).setup 0).layout; ∀ kit, Bridge.hexDigest (bytes kit) = Bridge.hexDigest (bytes 0) → bytes kit = bytes 0) →
    (∀ kit, ((G.sets kit).files 0).schedules.model.frame = ((G.sets 0).files 0).schedules.model.frame) → (∀ kit room, ∃ build, ((G.sets kit).setup room).SealedAllAs build) →
    (∀ kit guard, ((G.sets kit).setup 0).kernel.hasIndex guard = ((G.sets 0).setup 0).kernel.hasIndex guard) → Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((G.sets kit).setup room).onceDigested} →
    ∑ kit, ((G.sets kit).last + 1) ≤ 32 ∧ 2 * (G.last + 1) + guards.count ≤ 35 → ∀ (pinned : ∀ kit, (G.sets kit).Room → Pinned) (spec : Fin (G.last + 1) → Dsl.Files) (parameters : Fin (G.last + 1) → String),
    (∀ kit i, let own := pinned kit i; let files := (G.sets kit).files i; (((G.sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) ∧
      room files.certificates files.oneTimeNames files.batchNames (some (G.plans kit i)) (G.first kit i) (some own.statement) own.tokens own.pin own.texts = some (yes.lines kit i)) →
    ∀ klo : Fin (G.last + 1) → Keyed.UnderRoot.Pinned.Given, (∀ kit, (klo kit).Yes (pinned kit 0) ((G.sets kit).setup 0) (G.twins.root (twinOf kit))) →
    Set.InjOn Bridge.hexDigest {x | ∃ kit, (∃ i, x ∈ Bridge.Tie.digested (pinned kit i).texts ((G.sets kit).files i).schedules ((G.sets kit).files i).layout) ∨
      x ∈ [1, 2].flatMap (Compiler.asks blake2b <| Bridge.Tie.firstDigest (klo kit).texts ((G.twins.root (twinOf kit)).on ((G.sets kit).setup 0).schedules false) ·)} →
    ∀ {turns : ℕ}, (∀ kit, 1 ≤ (G.budget kit).batches) ∧ 1 ≤ turns ∧ turns ≤ Lifetime.turns →
    let pp := ofGroup G guards root twinOf pinned spec parameters turns
    (∃ passes : Keyed.Joined.UnderRoot.Passes (∑ kit, ((G.budget kit).links + 1)) (fun pp kit => itsFirst (pp.kit kit)) pp, ∀ kit, Keyed.InOrder.Rostered (passes.once.each kit).toAreRooms) ∧ ((Nonempty pp.Model ∧ Nonempty pp.kits.Safeguards) ∧ ∀ kit, ¬G.first kit 0) ∧
      ∀ kit i, Met (Rooted.relation pp) ⟨kit, i⟩ (¬G.first kit i) ((pp.kits.kit kit).room i) := by
  intro G yes a b guards root twinOf c d e f g h i pinned spec parameters j klo k l _ m pp
  obtain ⟨⟨passes, klr⟩, some', each⟩ := Keyed.Joined.UnderRoot.passes_ofPrograms yes a b guards root twinOf c d e f g h i pinned spec parameters j klo k l m
  refine ⟨⟨passes, klr⟩, some', fun kit i => ?_⟩
  obtain ⟨spot, m⟩ := each kit i
  choose weights of using (rowsAndWeights passes.once.toAreTwins).1
  exact metInRoom (passes.once.each kit).toAreRooms i (fun rows => (weights rows).1 kit) (·.1 kit)
    (fun rows s x => (rootedHolds ⟨kit, i, spot⟩ rows s x).trans ((and_congr_right' (holds_atWeights passes.once.toAreTwins (of rows) ..)).trans (sharedHolds (pp := pp.kits) ⟨kit, i, spot⟩ (weights rows) s x).symm))
    (fun t x fit ok => ⟨ok, ⟨kit, i, spot⟩, rfl, (Keyed.AsRun.Kits.sameRelation pp.kits).2 _ _ (m.1 t x.score x.below fit)⟩) fun w s => let ⟨r, _, fit, _⟩ := (m.2 w s).2; ⟨_, _, fit⟩
/-- **Tries are kept.** There are providers that, under every law of the places, keep a try in each first room behind klr, at each score and temperature that the room asked allows, for some weights and all safeguards. -/
theorem triesAreKept {copies : ℕ} : let order : Keyed.InOrder.OwnCounts.Order := fun pp kit => itsFirst (pp.kit kit)
    (∃ seatings kept, Nonempty (Keyed.Joined.WithKeys.Provider copies seatings order kept) ∧ ∀ placings : Shared.Placings copies, ∃ bit : Shared.Bit, ∀ pp (passes : pp.Passes copies), let R := Shared.relation pp
      (placings pp passes).Even (R.showing (bit pp)) (kept pp) ∧ ((∀ kit, Keyed.InOrder.Rostered (passes.each kit).toAreRooms) → ∃ weights, ∀ safeguards kit room, (pp.kit kit).first room →
        ∃ asked, (∀ places, (order pp kit ⟨asked, places⟩).1 = room) ∧ ∀ (score : Fin 42) temperature, let files := (pp.kit kit).room asked; files.schedules.scores.testBit score → temperature ≤ min files.schedules.hottest 320 →
          ∃ x, (x.score = score ∧ x.temperature = temperature) ∧ R.holds ⟨kit, asked⟩ weights safeguards x ∧ R.takes ⟨kit, asked⟩ x ∧ bit pp ⟨kit, asked⟩ weights safeguards x)) ∧
    ∃ seatings kept, Nonempty (Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept) ∧ ∀ placings : Rooted.Placings copies, ∃ bit : Rooted.Bit, ∀ pp (passes : pp.Passes copies), let R := Rooted.relation pp
      (placings pp passes).Even (R.showing (bit pp)) (kept pp) ∧ ((∀ kit, Keyed.InOrder.Rostered (passes.each kit).toAreRooms) → ∃ rows, ∀ safeguards kit room, (pp.kits.kit kit).first room →
        ∃ asked, (∀ places, (order pp.kits kit ⟨asked, places⟩).1 = room) ∧ ∀ (score : Fin 42) temperature, let files := (pp.kits.kit kit).room asked; files.schedules.scores.testBit score → temperature ≤ min files.schedules.hottest 320 →
          ∃ x, (x.score = score ∧ x.temperature = temperature) ∧ R.holds ⟨kit, asked⟩ rows safeguards x ∧ R.takes ⟨kit, asked⟩ x ∧ bit pp ⟨kit, asked⟩ rows safeguards x) := by
  intro order
  let All (pp : Keyed.OwnCounts.PublicParameters) (m : pp.Place) := ((pp.kit m.1).room m.2.1).Admitted m.2.2
  let dealer (pp : Keyed.OwnCounts.PublicParameters) := (Keyed.AsRun.Proof.reaching_deals (Admits := All pp) (fun m => ((pp.kit m.1).room m.2.1).schedules.slots) pp.Model pp.Safeguards).some
  let seatings (pp : Keyed.OwnCounts.PublicParameters) := Keyed.AsRun.Proof.reaching (All pp) fun m => ((pp.kit m.1).room m.2.1).schedules.slots
  constructor
  · obtain ⟨rule⟩ := Keyed.OwnCounts.Proof.rulesExist (copies := copies); obtain ⟨keys⟩ := Keyed.AsRun.Kits.WithKeys.notEmpty (copies := copies)
    let runs : Keyed.AsRun.Kits.Runs copies seatings := fun pp passes => ⟨0, fun _ => rule pp passes, (dealer pp).batch, fun w s m x room r le => ((dealer pp).fits w s m x (fun y u => (room y u).imp fun _ => .imp_left And.right) r le).imp_left (⟨(room _ (.head _)).choose_spec.1.1, ·⟩)⟩
    let provider := Keyed.Joined.WithKeys.keepingAll order runs keys
    refine ⟨seatings, _, ⟨provider⟩, fun placings => (bitsExist.1 provider placings).imp fun bit k pp passes => ⟨(k pp passes).1, fun klr => ?_⟩⟩
    obtain ⟨w, quiet⟩ := Final.Beside.someQuiet passes.oneFrame
    refine ⟨w, fun s kit i first => ?_⟩
    obtain ⟨asked, ran, one, each⟩ := triedCool (passes.each kit) (klr kit) (w.1 kit) (s.1 kit) i first
    refine ⟨asked.1, fun spot => (one spot).symm ▸ ran, fun c heat listed mild => ?_⟩
    obtain ⟨x, ⟨rfl, rfl⟩, ⟨right, taken⟩, fits⟩ := each c heat (le_min_iff.1 mild).2
    have ok := allowed (le_min_iff.1 mild).1 listed
    refine ⟨x, ⟨rfl, rfl⟩, (sharedHolds ⟨kit, asked⟩ ..).2 ⟨ok, right⟩, ⟨ok, ⟨kit, asked⟩, rfl, (Keyed.AsRun.Kits.sameRelation pp).2 _ _ taken⟩, ((k pp passes).2 ..).trans ?_⟩
    rw [atPlace _ one]; cases ran
    exact decide_eq_true ⟨passes, first, fun r le => ((dealer pp).fits w s _ _ (Keyed.AsRun.Proof.hasRoom (Admits := All pp) fits) r le).imp_left fun y _ =>
      (congrFun₂ (Keyed.InOrder.Rooms.Proof.adopts _) ..).mp (Final.Rooms.Proof.fitted _ _ (w.1 kit, s.1 kit) _ (fun _ => quiet s.1 kit _ first) y)⟩
  · have each (q : Keyed.OwnRoot.PublicParameters) (y : q.Passes copies) : ∃ (rule : y.tree.Rule) (rows : _), ∀ s, Final.Beside.Quiet (Final.Beside.secrets s (rule.weights rows)) := by
      obtain ⟨w, quiet⟩ := Final.Beside.someQuiet y.oneFrame; obtain ⟨rows, equal⟩ := Keyed.Tree.someRows (T := y.tree) w; obtain ⟨base⟩ := (Keyed.Beside.rules y.common fun _ _ _ _ _ => rfl).1
      obtain ⟨rule, -, b⟩ := Keyed.Tree.rules (T := y.tree) base (fun r => if r = rows then w else r.2.choose) fun r => by split <;> rename_i e; exacts [e ▸ equal, r.2.choose_spec]
      exact ⟨rule, rows, by rw [show rule.weights rows = w from (congrFun b rows).trans (if_pos rfl)]; exact quiet⟩
    choose rule rows quiet using each
    obtain ⟨keys⟩ := Keyed.Joined.UnderRoot.WithKeys.notEmpty (copies := copies)
    let runs : Keyed.Joined.UnderRoot.Runs copies seatings := fun pp P => ⟨⟨0, fun _ => (rule pp P).kits, (dealer pp.kits).batch, fun w s m x room r le => ((dealer pp.kits).fits w s m x (fun y u => (room y u).imp fun _ => .imp_left And.right) r le).imp_left
      (⟨(room _ (.head _)).choose_spec.1.1, ·⟩)⟩, (rule pp P).weights, (rule pp P).hand, (rule pp P).rows⟩
    let provider := Keyed.Joined.UnderRoot.WithKeys.keepingAll order runs keys
    refine ⟨seatings, _, ⟨provider⟩, fun placings => (bitsExist.2 provider placings).imp fun bit k pp P => ⟨(k pp P).1, fun klr => ⟨rows pp P, fun s kit i first => ?_⟩⟩⟩
    let w := (rule pp P).weights (rows pp P)
    obtain ⟨asked, ran, one, each⟩ := triedCool (P.each kit) (klr kit) (w.1 kit) (s.1 kit) i first
    refine ⟨asked.1, fun spot => (one spot).symm ▸ ran, fun c heat listed mild => ?_⟩
    obtain ⟨x, ⟨rfl, rfl⟩, ⟨right, taken⟩, fits⟩ := each c heat (le_min_iff.1 mild).2
    have ok := allowed (le_min_iff.1 mild).1 listed
    refine ⟨x, ⟨rfl, rfl⟩, (rootedHolds ⟨kit, asked⟩ ..).2 ⟨ok, (Keyed.OwnRoot.holds_atWeights P.toAreTwins ((rule pp P).of _) ..).2 right⟩, ⟨ok, ⟨kit, asked⟩, rfl, (Keyed.AsRun.Kits.sameRelation pp.kits).2 _ _ taken⟩, ((k pp P).2 ..).trans ?_⟩
    rw [atPlace _ one]; cases ran
    exact decide_eq_true ⟨P, first, fun r le => ((dealer pp.kits).fits w s _ _ (Keyed.AsRun.Proof.hasRoom (Admits := All pp.kits) fits) r le).imp_left fun y _ =>
      (congrFun₂ (Keyed.InOrder.Rooms.Proof.adopts _) ..).mp (Final.Rooms.Proof.fitted _ _ (w.1 kit, s.1 kit) _ (fun _ => quiet pp P s.1 kit _ first) y)⟩
end Top
end KL.Arch
