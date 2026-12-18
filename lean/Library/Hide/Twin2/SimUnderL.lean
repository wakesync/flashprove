-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SimUnderL.lean: world I with links at the blank secrets lies under the ideal world of the linking simulator (blank_under_linking). No probability of an abort is
bounded here.
-/
import Hide.Twin2.LifeL
import Hide.Twin2.SimConsL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

/-! ## 1. The simulator's maker, step by step -/

section blank
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)
  (draws : honest.sample.QueryBound 0 ∧ ∀ mode, (honest.seededTape mode).QueryBound 0) (leak : Batch T.Mode → PMF (Told Report))
include draws

theorem start_blank : (makerOf honest.drafter leak).start = (honest.maker unasked honest.blank (fun _ => []) fun batch _ => leak batch).start :=
  eq_of_heq (Maker.mk.inj (maker_blank honest draws leak)).2.1

theorem draft_blank : (makerOf honest.drafter leak).draft = (honest.maker unasked honest.blank (fun _ => []) fun batch _ => leak batch).draft :=
  eq_of_heq (Maker.mk.inj (maker_blank honest draws leak)).2.2

end blank

theorem lifted_under {A S : Type} (p : PMF (A × S)) : Under ((p.map some).map (Option.map fun x => (x.1, id x.2))) p := by
  rw [PMF.map_comp]; exact Under.of_map p

theorem withLinks_congr {m : Type → Type} [Monad m] {I : Interface} {LinkFile σ : Type} {start start' draw query query' part part'} {batch batch' : σ → Batch I.Mode → m (Shown I × σ)}
    {link link' : σ → ℕ → m (LinkFile × σ)} (h₁ : start = start') (h₂ : query = query') (h₃ : batch = batch') (h₄ : part = part') (h₅ : link = link') (budget : LinkBudget) :
    (World.mk σ start draw query batch part : World m I).withLinks link budget = (World.mk σ start' draw query' batch' part' : World m I).withLinks link' budget := by
  subst h₁ h₂ h₃ h₄ h₅; rfl

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)
  (leak : Batch T.Mode → PMF (Told Report))

/-- The maker of the linking simulator. -/
abbrev simMaker : Maker T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report := makerOf (honest.linkingDrafter later).toDrafter leak

/-- Its link, on a table. -/
def simLink (k : (simMaker honest later leak).Kept) (n : ℕ) (t : Table) : PMF ((List ProofFiles × (simMaker honest later leak).Kept) × Table) :=
  ((honest.linkingDrafter later).link k n).answeredBy Table.answer t

/-- **The ideal world of the linking simulator** is the drafted world of its maker, with links. -/
theorem linkingSimulator_drafted (table : Table) (budget : LinkBudget) (count : ℕ) (scheduler adversary n) :
    (((honest.linkingSimulator later table).within budget).world (leakWithLinks leak) count).experiment scheduler adversary n =
      ((drafted (honest.linkingDrafter later).toDrafter (simMaker honest later leak) table (fun mode => (protocol mode).slots)
        (protocol honest.first).slots).withLinks (linkOn (simLink honest later leak)) budget).experiment scheduler adversary n := by
  rw [simulator_withLinks]
  have worlds := simulator_world (honest.linkingDrafter later).toDrafter table (fun mode => (protocol mode).slots) (protocol honest.first).slots leak count
  have links : (fun (s : ((honest.linkingSimulator later table).toServiceSimulator.world leak count).State) number =>
      ((honest.linkingSimulator later table).link s.1 number).map fun made => (made.1, made.2, s.2)) = linkOn (simLink honest later leak) :=
    funext fun s => funext fun number => PMF.map_comp _ _ _
  obtain ⟨-, start, -, query, batch, part⟩ := World.mk.inj worlds
  refine congrArg (fun W : World PMF _ => W.experiment scheduler adversary n) ?_
  exact withLinks_congr (eq_of_heq start) (eq_of_heq query) (eq_of_heq batch) (eq_of_heq part) links budget

/-! ## 2. The two makers and their links -/

variable {links : ℕ} {sizes : ProverSizes} {admits : T.Mode → List ClientRequest → Prop} (form : honest.Form admits sizes) (formLinks : honest.FormLinks later links admits sizes)
  {string : List Bytes} (pieces : Coins (protocol honest.first).randomString.length string) (drawn : Drawn (protocol honest.first).randomString string)
  {table : Table} (le : Within (stringValues (protocol honest.first).randomString string) table)

/-- The simulator's side in lives. -/
abbrev blankL : Side (T := livesTypes later) protocol Report := blankSide (T := livesTypes later) (protocol := protocol) leak

include form in
theorem sim_start (t : Table) : (simMaker honest later leak).start t = (lawOf honest.sample).bind fun r =>
    (onTable ((startProgram honest honest.blank r).withValues unasked) t).map fun y => ((y.1.1, y.1.2.1, (none, y.1.2.2)), y.2) := by
  show RandomizedOracleAlgorithm.answeredBy Table.answer (honest.drafter.start.bind _) t = _
  rw [VerifiableInference.answeredBy_bind, show honest.drafter.start.answeredBy Table.answer t = _ from
    congrFun (start_blank honest form.draws leak) t]
  exact PMF.bind_bind _ _ _

theorem startProgram_lives (secrets : Secrets) (r : T.Randomness) (v : BitString → Option Digest) (t : Table) :
    onTable ((startProgram (honest.lives later links) secrets (none, r)).withValues v) t =
      (onTable ((startProgram honest secrets r).withValues v) t).map fun y => ((y.1.1, y.1.2.1, (none, r)), y.2) := by
  rw [startProgram_eq, startProgram_eq, skip_bind, skip_bind, onTable_bind, onTable_bind, PMF.map_bind]
  simp only [skip_pure, onTable_pure, PMF.pure_map]
  rfl

theorem startProgram_randomness (secrets : Secrets) (r : T.Randomness) (v : BitString → Option Digest) (t : Table) :
    ∀ y ∈ (onTable ((startProgram honest secrets r).withValues v) t).support, y.1.2.2 = r := by
  intro y mem
  rw [startProgram_eq, skip_bind, onTable_bind] at mem
  obtain ⟨z, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp mem
  rfl

include formLinks in
theorem sim_link {n : ℕ} (one : 1 ≤ n) (le : n ≤ links) (current) (r : T.Randomness) (t : Table) : simLink honest later leak (current, r) n t = (lawOf later.draw).bind fun fresh =>
    (onTable ((startProgram (honest.afterLink later n fresh) honest.blank r).withValues unasked) t).map fun y => ((y.1.2.1, (some (n, fresh), r)), y.2) := by
  have quiet := draw_quiet honest later links sizes formLinks one le
  show RandomizedOracleAlgorithm.answeredBy Table.answer ((RandomizedOracleAlgorithm.withValues unasked (later.draw.bind _)).bind _) t = _
  rw [VerifiableInference.answeredBy_bind, withValues_bind, withValues_of_quiet _ _ quiet, answeredBy_quiet_bind _ quiet, PMF.bind_bind]
  refine congrArg _ (funext fun fresh => ?_)
  show (RandomizedOracleAlgorithm.answeredBy Table.answer (RandomizedOracleAlgorithm.withValues unasked (RandomizedOracleAlgorithm.bind _ _)) t).bind _ = _
  rw [withValues_bind, VerifiableInference.answeredBy_bind, withValues_step, PMF.bind_bind]
  show _ = PMF.map _ (onTable (DeterministicOracleAlgorithm.withValues unasked ((honest.afterLink later n fresh).release honest.first honest.blank r >>= _)) t)
  rw [skip_bind, onTable_bind, PMF.map_bind]
  refine congrArg _ (funext fun z => ?_)
  exact (PMF.pure_bind _ _).trans (Eq.symm ((PMF.pure_map _ ((z.1.1, z.1.2, r), z.2)).trans rfl))

include form formLinks pieces drawn le in
theorem sim_start_under : Under ((fileU table (startLaw (honest.lives later links) (releaseBox honest sizes) unasked (lettersAt (honest.lives later links) sizes honest.blank string).ok
      (lettersAt (honest.lives later links) sizes honest.blank string).cls honest.blank string)).map (Option.map fun r => ((r.1.1, r.1.2.1, r.1.2.2.randomness), r.2)))
    ((lawOf honest.sample).bind fun r => (onTable ((startProgram honest honest.blank r).withValues unasked) table).map fun y => ((y.1.1, y.1.2.1, (none, r)), y.2)) := by
  obtain ⟨known, same⟩ := string_known drawn le unasked_quiet
  have clean := cleanStart (honest.lives later links) (form_lives honest later form formLinks).toSmall ⟨Or.inr rfl, pieces⟩ drawn.evaluate unasked_quiet
    (ok := startOk (honest.lives later links)) fun _ _ h => h
  have same' : ((drawString (protocol (honest.lives later links).first).randomString).withValues unasked).evaluate (asHash table) = string := same
  have h := start_under (honest.lives later links) (releaseBox honest sizes) unasked (lettersAt (honest.lives later links) sizes honest.blank string).ok
    (lettersAt (honest.lives later links) sizes honest.blank string).cls honest.blank known (by rw [same']; exact clean)
  rw [same', lawOf_lives, PMF.bind_map] at h
  exact le_of_eq_of_under (congrArg (PMF.bind _) (funext fun r => startProgram_lives honest later honest.blank r unasked table)) h

/-- What the simulator keeps, from what world I keeps. -/
def simKept (k : KeptI (livesTypes later) × ℕ) : Option (ℕ × later.Fresh) × T.Randomness := (k.1.randomness.1.map (k.2, ·), k.1.randomness.2)

include form formLinks pieces drawn le in
theorem sim_start_numbered : Under ((fileU table (mapFile (fun r => (r.1, r.2.1, r.2.2, (0 : ℕ))) (startLaw (honest.lives later links) (releaseBox honest sizes) unasked
      (lettersAt (honest.lives later links) sizes honest.blank string).ok (lettersAt (honest.lives later links) sizes honest.blank string).cls honest.blank string))).map
      (Option.map fun r => ((r.1.1, r.1.2.1, simKept later r.1.2.2), r.2))) ((simMaker honest later leak).start table) := by
  rw [fileU_mapFile, sim_start honest later leak form table]
  have h := under_step (sim_start_under honest later form formLinks pieces drawn le) (fun r => ((r.1.1, r.1.2.1, r.1.2.2, (0 : ℕ)), r.2))
    (fun r => ((r.1.1, r.1.2.1, simKept later r.1.2.2), r.2))
    (fun y => ((y.1.1, y.1.2.1, ((y.1.2.2.1.map ((0 : ℕ), ·), y.1.2.2.2) : Option (ℕ × later.Fresh) × T.Randomness)), y.2)) fun _ => rfl
  refine le_of_eq_of_under ?_ h
  rw [PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [PMF.map_comp]
  refine PMF.map_congr_support fun y mem => ?_
  rw [startProgram_randomness honest honest.blank r unasked table y mem]
  rfl

/-- **The maker of world I with the links' numbers lies under the linking simulator's maker.** -/
def simUnder : MakerUnder (makerNumbered honest later links sizes honest.blank string (blankL later leak)) (simMaker honest later leak).lift table fun _ => True where
  kept := simKept later
  holds := InLife honest later links honest.blank string unasked
  lasts _ _ _ le h := h.lasts le
  start := sim_start_numbered honest later leak form formLinks pieces drawn le
  started r mass := by
    obtain ⟨known, same⟩ := string_known drawn le unasked_quiet
    have clean := cleanStart (honest.lives later links) (form_lives honest later form formLinks).toSmall ⟨Or.inr rfl, pieces⟩ drawn.evaluate unasked_quiet
      (ok := startOk (honest.lives later links)) fun _ _ h => h
    have mass : fileU table (mapFile (fun r => (r.1, r.2.1, r.2.2, (0 : ℕ))) (makerLate honest later links sizes honest.blank string (blankL later leak)).start) (some r) ≠ 0 := mass
    rw [fileU_mapFile] at mass
    obtain ⟨y, hy, rfl⟩ := map_support mass
    exact inLife_start known same clean hy
  draft k t b _ h := by
    refine toA ?_
    unfold simKept
    cases life : k.1.randomness.1 with
    | none =>
      have holds := h.first life
      have e : k.1.randomness = (none, k.1.randomness.2) := Prod.ext life rfl
      have u := draft_under (honest.lives later links) (form_lives honest later form formLinks).toSmall (batchBox sizes) unasked honest.blank (blankL later leak)
        (fun batch _ => leak batch) (fun _ _ => rfl) k.1 t b ⟨by rw [e]; exact holds.asked, by rw [e]; exact holds.value, holds.log⟩
      refine le_of_eq_of_under ?_ u
      rw [e]
      exact (congrFun (congrFun (congrFun (draft_blank (honest.lives later links) (form_lives honest later form formLinks).draws leak) _) b) t).symm
    | some fresh =>
      obtain ⟨one, le', -, holds⟩ := h.after fresh life
      have u := draft_under (honest.atLink later k.2) (formLinks.after k.2 ⟨one, le'⟩).toSmall (batchBox sizes) unasked honest.blank ((blankL later leak).after later)
        (fun batch _ => leak batch) (fun _ _ => rfl) (k.1.atLink later fresh) t b ⟨holds.asked, holds.value, holds.log⟩
      rw [← valueOf_after honest later links honest.blank life (one.trans le') k.2, ← draftLaw_after honest later links k.2] at u
      refine le_of_eq_of_under ?_ u
      exact (congrFun (congrFun (congrFun (draft_blank (honest.atLink later k.2) (formLinks.after k.2 ⟨one, le'⟩).draws leak) _) b) t).symm

include formLinks pieces drawn in
theorem sim_link_under (k : KeptI (livesTypes later) × ℕ) (t : Table) {n : ℕ} (one : 1 ≤ n) (le' : n ≤ links) (h : InLife honest later links honest.blank string unasked k t) :
    Under ((fileU t (mapFile (fun r => (r.1, r.2, n)) (lateLaw honest later sizes honest.blank string k.1 n))).map (Option.map fun r => ((r.1.1, simKept later r.1.2), r.2)))
      (simLink honest later leak (k.1.randomness.1.map (k.2, ·), k.1.randomness.2) n t) := by
  rw [fileU_mapFile, sim_link honest later leak formLinks one le']
  have clean := cleanLink formLinks one le' ⟨Or.inr rfl, pieces⟩ drawn.evaluate unasked_quiet h.drawn
  have u := under_step (link_under (releaseBox honest sizes) n h.based h.held clean) (fun r => ((r.1.1, r.1.2, n), r.2)) (fun r => ((r.1.1, simKept later r.1.2), r.2))
    (fun y => ((y.1.1, ((y.1.2.1.map (n, ·), y.1.2.2) : Option (ℕ × later.Fresh) × T.Randomness)), y.2)) fun _ => rfl
  refine le_of_eq_of_under ?_ u
  rw [PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun fresh => PMF.map_comp _ _ _)

include formLinks pieces drawn in
theorem sim_linked (k : KeptI (livesTypes later) × ℕ) (t : Table) {n : ℕ} (one : 1 ≤ n) (le' : n ≤ links) (h : InLife honest later links honest.blank string unasked k t) (r)
    (mass : fileU t (mapFile (fun r => (r.1, r.2, n)) (lateLaw honest later sizes honest.blank string k.1 n)) (some r) ≠ 0) :
    InLife honest later links honest.blank string unasked r.1.2 r.2 := by
  rw [fileU_mapFile] at mass
  obtain ⟨y, hy, rfl⟩ := map_support mass
  exact (inLife_link h one le' (cleanLink formLinks one le' ⟨Or.inr rfl, pieces⟩ drawn.evaluate unasked_quiet h.drawn) hy).1

theorem simLinks : LinkUnder (simUnder honest later leak form formLinks pieces drawn le) (linkNumbered honest later sizes honest.blank string) (simLink honest later leak) links :=
  ⟨fun k t _ one le' h => sim_link_under honest later leak formLinks pieces drawn k t one le' h, fun k t _ r one le' h mass => sim_linked honest later formLinks pieces drawn k t one le' h r mass⟩

/-! ## 3. Under the linking simulator -/

omit links in
/-- **World I with links at the blank secrets lies under the ideal world of the linking simulator.** -/
theorem blank_under_linking (budget : LinkBudget) (form : honest.Form admits sizes) (formLinks : honest.FormLinks later budget.links admits sizes)
    (pieces : Coins (protocol honest.first).randomString.length string) (drawn : Drawn (protocol honest.first).randomString string)
    (le : Within (stringValues (protocol honest.first).randomString string) table) (count : ℕ) (scheduler adversary n) :
    Under ((worldL honest later sizes honest.blank string budget table (blankL later leak)).experiment scheduler adversary n).run
      ((((honest.linkingSimulator later table).within budget).world (leakWithLinks leak) count).experiment scheduler adversary n) := by
  rw [linkingSimulator_drafted]
  refine UnderA.under (worldL_late honest later sizes honest.blank string budget table (blankL later leak) scheduler adversary n) ?_
  rw [← numbered_late]
  have first := (draftedI_withLinks (simUnder honest later leak form formLinks pieces drawn le) (programs_drafter (honest.lives later budget.links))
    (fun mode => (protocol mode).slots) (protocol honest.first).slots budget (simLinks honest later leak form formLinks pieces drawn le)).experiment
      (scheduler := scheduler) (fun _ _ _ _ _ => trivial) adversary n
  have second := (WorldUnder.withLinks (draftedA_world ((honest.lives later budget.links).drafter) (simMaker honest later leak).start
    (fun k b t => ((simMaker honest later leak).draft k b t).map some) (simMaker honest later leak).draft (fun _ => True) (fun _ _ _ _ => Under.of_map _) table
    (fun mode => (protocol mode).slots) (protocol honest.first).slots)
    (link := fun s number => OptionT.mk ((linkOn (simLink honest later leak) s number).map some)) (link' := linkOn (simLink honest later leak)) budget
    (fun s _ number _ _ => lifted_under (linkOn (simLink honest later leak) s number))
    fun _ _ _ _ _ _ _ => trivial).experiment (scheduler := scheduler) (fun _ _ _ _ _ => trivial) adversary n
  exact UnderA.under first second

end FlashProve.Compiler.Twin2
