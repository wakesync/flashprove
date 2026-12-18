-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RealUnderL.lean: world I with links, at the secrets, each link drawn at its turn, lies under the drafted world of the service's cut maker in lives with the real links
(Hide/Twin2/SealsL, LinkSeals): real_under_cutL. In each life the kept value is tied to that life's honest side, whose Honest.Small gives the cut's options and bound on questions.
No probability of an abort is bounded here. About definitions, not programs.
-/
import Hide.Twin2.LifeL
import Hide.Twin2.LinkSeals

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (secrets : Secrets)

/-! ## 1. A draft under the cut, from facts on its first attempt -/

/-- Two bytes of options and at most so many questions, at the kept string and data. -/
def FirstSmall {Weights : Type} (one : Protocol Weights Safeguard Verdict) (kept : Kept) (prover : one.Prover) (asks : ℕ) : Prop :=
  let attempts := prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy)
  (attempts false).1.length = 2 ∧ ∀ statement trees, (attempts.write false one.label statement trees).asExperimentStep.QueryBound asks

theorem firstSmall_of_tied {admits sizes} (small : honest.Small admits sizes) (valid : honest.Valid secrets) {string : List Bytes}
    (pieces : Coins (protocol honest.first).randomString.length string) (k : KeptI T) (tied : Tied honest secrets string k)
    (b : Batch T.Mode) (ok : admits b.mode (b.members.map (·.1))) {tape} (drawnTape : tape ∈ (lawOf (honest.seededTape b.mode)).support)
    (one : 1 ≤ (Seals.dealt honest secrets b k.randomness tape).1.copy) (le : (Seals.dealt honest secrets b k.randomness tape).1.copy ≤ (protocol b.mode).model.copies) :
    FirstSmall (protocol b.mode) k.kept (Seals.dealt honest secrets b k.randomness tape).1 sizes.batch := by
  let before : Before T Secrets := ⟨secrets, string, b, coinsAt honest k.labels, k.randomness⟩
  have runs : honest.Runs before admits := ⟨Or.inl ⟨valid, ok⟩,
    (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => x.1.randomString.length) (small.oneRelease b.mode secrets k.randomness) :) ▸ pieces,
    tied.drawn, tied.kept b.mode⟩
  obtain ⟨⟨two, -⟩, bound⟩ := small.online before runs tape drawnTape
  obtain ⟨model, safeguard⟩ := tied.data b.mode _ one le
  have same : (Seals.dealt honest secrets b k.randomness tape).1.attempts k.kept.string (k.kept.model.data (Seals.dealt honest secrets b k.randomness tape).1.copy)
      (k.kept.safeguard.data (Seals.dealt honest secrets b k.randomness tape).1.copy) = honest.attempts before tape := by
    rw [tied.pieces, model, safeguard]
    rfl
  unfold FirstSmall
  rw [same]
  exact ⟨two, bound⟩

theorem draft_under_small (quiet : ∀ mode, (honest.seededTape mode).QueryBound 0) (asks : ℕ) (S : T.Mode → Finset Bd) (k : KeptI T) (t : Table) (b : Batch T.Mode)
    (heads : ∀ copy, (statementsOf k.kept copy).withValues unasked = statementsOf k.kept copy)
    (facts : ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, 1 ≤ (Seals.dealt honest secrets b k.randomness tape).1.copy →
      (Seals.dealt honest secrets b k.randomness tape).1.copy ≤ (protocol b.mode).model.copies → FirstSmall (protocol b.mode) k.kept (Seals.dealt honest secrets b k.randomness tape).1 asks) :
    UnderA (fileU t (draftLaw honest S unasked (cutSide honest secrets) (valueOf honest secrets k) b))
      ((Seals.serviceCut honest secrets asks).draft (k.kept, k.randomness) b t) := by
  show UnderA _ (((honest.seededTape b.mode).answeredBy Table.answer t).bind _)
  rw [answeredBy_quiet Table.answer (fun _ _ => false) _ _ (quiet _), PMF.bind_map]
  unfold draftLaw draftFrom seatedAt
  rw [PMF.bind_map, fileU_bind]
  refine bind_underA' _ fun tape drawnTape => ?_
  show UnderA (fileU t ((PMF.pure (Seals.toldAt honest secrets b (honest.slot tape))).bind _))
    (Seals.cutFrom honest secrets b asks k.kept (Seals.dealt honest secrets b k.randomness tape) t)
  rw [PMF.pure_bind, cutFrom_eq, fileU_bind]
  refine bind_underA _ fun drawn => ?_
  rw [fileU_map]
  refine draft_core_cut S unasked b.mode (valueOf honest secrets k) (Seals.dealt honest secrets b k.randomness tape).1 _ drawn
    (Seals.FollowsAt honest secrets b (Seals.dealt honest secrets b k.randomness tape)) asks t (heads _) fun one le => ?_
  obtain ⟨two, bound⟩ := facts tape drawnTape one le
  refine ⟨two, fun slots statements => ?_⟩
  show (attempt ((Seals.dealt honest secrets b k.randomness tape).1.attempts k.kept.string (k.kept.model.data _) (k.kept.safeguard.data _)) _ _ _ false).asExperimentStep.QueryBound _
  rw [← write_false]
  exact bound _ _

/-! ## 2. In lives -/

variable (later : LinkStrategies protocol Secrets Tape) (links : ℕ) (string : List Bytes)

/-- What is kept is tied to the honest side of its life. -/
structure TiedL (k : KeptI (livesTypes later) × ℕ) : Prop where
  first : k.1.randomness.1 = none → Tied (honest.lives later links) secrets string k.1
  after : ∀ fresh, k.1.randomness.1 = some fresh → Tied (honest.atLink later k.2) secrets string (k.1.atLink later fresh)

theorem linkLaw_none (L : LinkLetters later) (S : Finset At) (k n) :
    linkLaw honest later unasked L secrets string S k n = linkLaw honest later (fun _ => none) L secrets string S k n := by
  unfold linkLaw
  refine congrArg (PMF.map · _) (funext fun x => ?_)
  unfold linkAt
  rw [skip_preOf, withValues_none]

variable {links string}

theorem draft_underL {admits sizes} (form : honest.Form admits sizes) (formLinks : honest.FormLinks later links admits sizes) (valid : honest.Valid secrets)
    (pieces : Coins (protocol honest.first).randomString.length string) (S : T.Mode → Finset Bd) {k : KeptI (livesTypes later) × ℕ} {t : Table}
    (life : InLife honest later links secrets string (fun _ => none) k t) (tied : TiedL honest secrets later links string k)
    (b : Batch T.Mode) (ok : admits b.mode (b.members.map (·.1))) :
    UnderA (fileU t (draftLaw (honest.lives later links) S unasked (cutSide (honest.lives later links) secrets) (valueOf (honest.lives later links) secrets k.1) b))
      ((Seals.serviceCut (honest.lives later links) secrets sizes.batch).draft (k.1.kept, k.1.randomness) b t) := by
  cases e : k.1.randomness.1 with
  | none => exact draft_under_cut (honest.lives later links) secrets (form_lives honest later form formLinks).toSmall valid pieces S k.1 (tied.first e) t b ok
  | some fresh =>
    obtain ⟨one, le, -, -⟩ := life.after fresh e
    have at_ := tied.after fresh e
    refine draft_under_small (honest.lives later links) secrets form.draws.2 sizes.batch S k.1 t b at_.heads fun tape drawnTape => ?_
    have prover : (Seals.dealt (honest.lives later links) secrets b k.1.randomness tape).1 =
        later.strategy b.mode secrets k.1.randomness.2 fresh tape (b.members.map fun member => (member.1.prompt, member.1.output)) := by
      obtain ⟨⟨⟨current, r⟩, kept, labels, log⟩, n⟩ := k
      obtain rfl : current = some fresh := e
      exact if_pos (one.trans le)
    rw [prover]
    exact fun lo hi => firstSmall_of_tied (honest.atLink later k.2) secrets (formLinks.after k.2 ⟨one, le⟩).toSmall valid pieces (k.1.atLink later fresh) at_ b ok drawnTape lo hi

section numbered
variable {Mode Published Outcome LinkFile A B : Type} {M : MakerI Mode Published Outcome Report} {above : MakerA Mode Published Outcome Report} {table : Table} {ok : Batch Mode → Prop}

theorem mapped_file_support {p : PMF (Option A)} {f : A → B} {x : B} (h : (p.map (Option.map f)) (some x) ≠ 0) : ∃ r, p (some r) ≠ 0 ∧ x = f r := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 h)
  cases o with
  | none => cases e
  | some r => exact ⟨r, (PMF.mem_support_iff _ _).1 ho, (Option.some.inj e).symm⟩

theorem under_mapped_file {C : Type} {t : Table} {law : FileLaw A} (κ : A → B) (g : B × Table → C) {q : PMF C}
    (h : Under ((fileU t law).map (Option.map fun r => g (κ r.1, r.2))) q) : Under ((fileU t (mapFile κ law)).map (Option.map g)) q := by
  rw [fileU_mapFile, maps_one]
  exact h

theorem support_mapped_file {t : Table} {law : FileLaw A} (κ : A → B) {x : B × Table} (h : fileU t (mapFile κ law) (some x) ≠ 0) :
    ∃ r, fileU t law (some r) ≠ 0 ∧ x = (κ r.1, r.2) := by
  rw [fileU_mapFile] at h
  exact mapped_file_support h

/-- The tie of a maker, for the maker that keeps a number beside, under another invariant. -/
def MakerUnder.numbered (h : MakerUnder M above table ok) (holds : M.Kept × ℕ → Table → Prop) (lasts : ∀ k t u, t.Within u → holds k t → holds k u)
    (started : ∀ r, fileU table M.start (some r) ≠ 0 → holds (r.1.2.2, 0) r.2)
    (draft : ∀ k t b, ok b → holds k t → UnderA (fileU t (M.draft k.1 b)) (above.draft (h.kept k.1) b t)) : MakerUnder M.numbered above table ok where
  kept k := h.kept k.1
  holds := holds
  lasts := lasts
  start := under_mapped_file (fun r : Commitment × Published × M.Kept => ((r.1, r.2.1, r.2.2, (0 : ℕ)) : Commitment × Published × M.Kept × ℕ))
    (fun r => ((r.1.1, r.1.2.1, h.kept r.1.2.2.1), r.2)) h.start
  started x mass := by
    obtain ⟨r, mass', rfl⟩ := support_mapped_file (fun r : Commitment × Published × M.Kept => ((r.1, r.2.1, r.2.2, (0 : ℕ)) : Commitment × Published × M.Kept × ℕ)) mass
    exact started r mass'
  draft := draft

theorem linkUnder_numbered (h : MakerUnder M above table ok) {holds : M.Kept × ℕ → Table → Prop} {lasts started draft} {link : M.Kept → ℕ → FileLaw (LinkFile × M.Kept)}
    {link' : above.Kept → ℕ → Table → PMF ((LinkFile × above.Kept) × Table)} {links : ℕ}
    (under : ∀ k t n, 1 ≤ n → n ≤ links → holds k t → Under ((fileU t (link k.1 n)).map (Option.map fun r => ((r.1.1, h.kept r.1.2), r.2))) (link' (h.kept k.1) n t))
    (linked : ∀ k t n r, 1 ≤ n → n ≤ links → holds k t → fileU t (link k.1 n) (some r) ≠ 0 → holds (r.1.2, n) r.2) :
    LinkUnder (h.numbered holds lasts started draft) (numberedLink link) link' links where
  under k t n one le hk := under_mapped_file (fun r : LinkFile × M.Kept => ((r.1, r.2, n) : LinkFile × M.Kept × ℕ)) (fun r => ((r.1.1, h.kept r.1.2.1), r.2)) (under k t n one le hk)
  linked k t n x one le hk mass := by
    obtain ⟨r, mass', rfl⟩ := support_mapped_file (fun r : LinkFile × M.Kept => ((r.1, r.2, n) : LinkFile × M.Kept × ℕ)) mass
    exact linked k t n r one le hk mass'

end numbered

variable {admits : T.Mode → List ClientRequest → Prop} {sizes : ProverSizes} (form : honest.Form admits sizes) (formLinks : honest.FormLinks later links admits sizes)
  (valid : honest.Valid secrets) (pieces : Coins (protocol honest.first).randomString.length string) (drawn : Drawn (protocol honest.first).randomString string)
  {table : Table} (le : Within (stringValues (protocol honest.first).randomString string) table)

/-- **The maker of world I in lives lies under the service's cut maker in lives.** -/
def makerUnderCutL : MakerUnder (makerNumbered honest later links sizes secrets string (cutSide (honest.lives later links) secrets))
    (Seals.serviceCut (T := livesTypes later) (honest.lives later links) secrets sizes.batch) table fun b => admits b.mode (b.members.map (·.1)) :=
  (makerUnderCut (honest.lives later links) secrets (form_lives honest later form formLinks).toSmall valid pieces drawn (batchBox sizes) le).numbered
    (fun k t => InLife honest later links secrets string (fun _ => none) k t ∧ TiedL honest secrets later links string k)
    (fun _ _ _ within h => ⟨h.1.lasts within, h.2⟩)
    (fun r mass => by
      have small := (form_lives honest later form formLinks).toSmall
      have tied := (makerUnderCut (honest.lives later links) secrets small valid pieces drawn (batchBox sizes) le).started r mass
      obtain ⟨known, same⟩ := string_known drawn le (v := fun _ => none) fun _ _ => rfl
      have life : InLife honest later links secrets string (fun _ => none) (r.1.2.2, 0) r.2 := by
        refine inLife_start (cls := fun both ω => classOf (honest.lives later links) ω (heldOf (honest.lives later links) secrets string ω both).1) known same
          (cleanStart (honest.lives later links) small ⟨Or.inl valid, pieces⟩ drawn.evaluate (fun _ _ => rfl) fun _ _ h => h) ?_
        rw [← startLaw_none]
        exact mass
      exact ⟨life, fun _ => tied, fun fresh e => absurd (life.after fresh e).1 (by simp)⟩)
    fun k t b ok holds => draft_underL honest secrets later form formLinks valid pieces (batchBox sizes) holds.1 holds.2 b ok

include formLinks valid pieces drawn in
theorem link_under_whole {k : KeptI (livesTypes later) × ℕ} {t : Table} {n : ℕ} (one : 1 ≤ n) (le' : n ≤ links)
    (life : InLife honest later links secrets string (fun _ => none) k t) :
    Under ((fileU t (lateLaw honest later sizes secrets string k.1 n)).map (Option.map fun r => ((r.1.1, r.1.2.kept, r.1.2.randomness), r.2)))
      (tabled (Seals.wholeLink honest later secrets (k.1.kept, k.1.randomness) n) t) := by
  have clean := cleanLink (v := fun _ => none) formLinks one le' ⟨Or.inl valid, pieces⟩ drawn.evaluate (fun _ _ => rfl) life.drawn
  have h := link_under_kept _ n life.based life.held clean
  rw [← linkLaw_none] at h
  refine le_of_eq_of_under ?_ h
  show _ = RandomizedOracleAlgorithm.answeredBy Table.answer (later.draw.bind _) t
  rw [answeredBy_quiet_bind _ (draw_quiet honest later links sizes formLinks one le')]
  refine congrArg _ (funext fun fresh => ?_)
  rw [VerifiableInference.answeredBy_bind, withValues_none]
  exact (PMF.bind_pure_comp _ _).symm

include formLinks valid pieces drawn in
theorem link_tied {k : KeptI (livesTypes later) × ℕ} {t : Table} {n : ℕ} (one : 1 ≤ n) (le' : n ≤ links)
    (before : InLife honest later links secrets string (fun _ => none) k t) {r} (mass : fileU t (lateLaw honest later sizes secrets string k.1 n) (some r) ≠ 0) :
    InLife honest later links secrets string (fun _ => none) (r.1.2, n) r.2 ∧ TiedL honest secrets later links string (r.1.2, n) := by
  have clean := cleanLink (v := fun _ => none) formLinks one le' ⟨Or.inl valid, pieces⟩ drawn.evaluate (fun _ _ => rfl) before.drawn
  rw [lateLaw, linkLaw_none] at mass
  obtain ⟨life, y, ok, e⟩ := inLife_link before one le' clean mass
  refine ⟨life, fun q => ?_, fun fresh q => ?_⟩
  · change r.1.2.randomness.1 = none at q
    rw [e] at q
    cases q
  · obtain ⟨-, -, hf, -⟩ := life.after fresh q
    change r.1.2.randomness.1 = some fresh at q
    have same : y.1 = fresh := by rw [e] at q; exact Option.some.inj q
    subst same
    have mem : (k.1.randomness.2, y.1) ∈ (lawOf (honest.atLink later n).sample).support := by
      rw [lawOf_atLink]
      exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, before.drawn, (PMF.mem_support_map_iff _ _ _).2 ⟨y.1, hf, rfl⟩⟩
    obtain ⟨kept, data, heads⟩ := startRun_tied (honest.atLink later n) (formLinks.after n ⟨one, le'⟩).toSmall ⟨Or.inl valid, pieces⟩ mem (linkLabels later k.1 y)
      (hashesOn honest (fun _ => none) t) ok
    show Tied (honest.atLink later n) secrets string (r.1.2.atLink later y.1)
    rw [e]
    exact ⟨rfl, mem, kept, data, heads⟩

/-- **Its links lie under the real links.** -/
theorem linkUnderCut : LinkUnder (makerUnderCutL honest secrets later form formLinks valid pieces drawn le) (linkNumbered honest later sizes secrets string)
    (fun kept number table => tabled (Seals.wholeLink honest later secrets kept number) table) links :=
  linkUnder_numbered _ (fun _ _ _ one le' holds => link_under_whole honest secrets later formLinks valid pieces drawn one le' holds.1)
    fun _ _ _ _ one le' holds mass => link_tied honest secrets later formLinks valid pieces drawn one le' holds.1 mass

/-- **World I with links at the secrets, each link drawn at its turn, lies under the drafted world of the cut maker in lives with the real links.** -/
theorem real_under_cutL {limits : Limits T.Mode} {sizes : ProverSizes} {budget : LinkBudget} (form : honest.Form limits.admits sizes)
    (formLinks : honest.FormLinks later budget.links limits.admits sizes) (valid : honest.Valid secrets) {string : List Bytes}
    (pieces : Coins (protocol honest.first).randomString.length string) (drawn : Drawn (protocol honest.first).randomString string) {table : Table}
    (le : Within (stringValues (protocol honest.first).randomString string) table)
    (run : Run ((proofsOnly T.Mode (List ProofFiles) Report).withLinks (List ProofFiles)) limits.withLinks) :
    UnderA ((worldLate honest later sizes secrets string budget table (realSide (honest.lives later budget.links) secrets)).experiment run.scheduler run.adversary run.batchCount).run
      (((draftedA (Seals.tailer (honest.lives later budget.links)) (Seals.serviceCut (T := livesTypes later) (honest.lives later budget.links) secrets sizes.batch) table
        (fun mode => (protocol mode).slots) (protocol honest.first).slots).withLinks (Seals.draftedLink (Seals.wholeLink honest later secrets)) budget).experiment
          run.scheduler run.adversary run.batchCount).run := by
  rw [← numbered_late]
  refine (draftedI_withLinks (makerUnderCutL honest secrets later form formLinks valid pieces drawn le) (programs_drafter (honest.lives later budget.links)) _ _ budget
    (linkUnderCut honest secrets later form formLinks valid pieces drawn le)).experiment (fun view b mem mode is => ?_) run.adversary run.batchCount
  have fits := run.fits view b mem
  obtain ⟨move, members⟩ := b
  obtain rfl : move = some mode := is
  exact fits

end FlashProve.Compiler.Twin2
