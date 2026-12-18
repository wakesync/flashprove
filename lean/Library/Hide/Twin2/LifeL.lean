-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LifeL.lean: what both sides need of world I with links that are drawn at their turns. The maker that also keeps the number of the current link (makerNumbered)
has the same experiment; InLife says what the table and the kept value hold in each life; it holds after the start and after each link, and it lasts.
-/
import Hide.Twin2.MakerL
import Hide.Twin2.ImageL
import Hide.Twin2.LinkUnder

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

variable {α β γ : Type}

/-! ## 1. Files through maps -/

theorem mapFile_mapFile (κ : β → γ) (κ' : α → β) (law : FileLaw α) : mapFile κ (mapFile κ' law) = mapFile (κ ∘ κ') law := by
  haveI := lawful
  unfold mapFile
  rw [maps_one]
  refine congrArg (fun f => PMF.map (Option.map f) law) (funext fun program => ?_)
  exact bind_assoc program (fun f => pure (⟨κ' f.result, f.now, f.shut, f.again⟩ : Filed β)) fun f => pure (⟨κ f.result, f.now, f.shut, f.again⟩ : Filed γ)

theorem mapFile_id (law : FileLaw α) : mapFile id law = law := by
  haveI := lawful
  unfold mapFile
  have : (fun program : Alg (Filed α) => program.bind fun f => .done ⟨id f.result, f.now, f.shut, f.again⟩) = id := funext fun program => bind_pure program
  rw [this, show (Option.map id : Option (Alg (Filed α)) → _) = id from funext fun o => by cases o <;> rfl, PMF.map_id]

theorem mapFile_back (κ : β → α) (κ' : α → β) (e : ∀ a, κ (κ' a) = a) (law : FileLaw α) : mapFile κ (mapFile κ' law) = law := by
  rw [mapFile_mapFile, show κ ∘ κ' = id from funext e, mapFile_id]

theorem fileU_mapFile (κ : α → β) (t : Table) (law : FileLaw α) : fileU t (mapFile κ law) = (fileU t law).map (Option.map fun r => (κ r.1, r.2)) := by
  unfold fileU mapFile
  rw [obind_mapped, obind_map]
  refine congrArg (obind law) (funext fun program => ?_)
  show (onTable (program >>= fun f => pure (⟨κ f.result, f.now, f.shut, f.again⟩ : Filed β)) t).map _ = ((onTable program t).map _).map _
  rw [onTable_bind, PMF.map_bind, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  rw [onTable_pure, PMF.pure_map]
  refine congrArg PMF.pure ?_
  show (if z.1.Goes z.2 then _ else _) = Option.map _ (if z.1.Goes z.2 then _ else _)
  split <;> rfl

theorem fileU_support {t : Table} {law : FileLaw α} {r : α × Table} (mass : fileU t law (some r) ≠ 0) :
    ∃ program z, law (some program) ≠ 0 ∧ z ∈ (onTable program t).support ∧ r = (z.1.result, add z.2 (z.1.now ++ z.1.shut)) := by
  obtain ⟨program, hp, mass⟩ := obind_support mass
  obtain ⟨z, hz, e⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr mass)
  split at e
  · exact ⟨program, z, hp, hz, (Option.some.inj e).symm⟩
  · cases e

theorem quiet_first {f : α → RandomizedOracleAlgorithm β} : ∀ a : RandomizedOracleAlgorithm α, (a.bind f).QueryBound 0 → a.QueryBound 0 ∧ ∃ x, (f x).QueryBound 0
  | .done x, h => ⟨trivial, x, h⟩
  | .query _ _, h => h.elim
  | .sample _ k, h => ⟨fun d => (quiet_first (k d) (h d)).1, (quiet_first (k 0) (h 0)).2⟩

/-! ## 2. The number of the current link -/

section numbered
variable {Mode Published Outcome Verdict Report LinkFile : Type} {verdictOf : Report → Option Verdict}

/-- The maker that keeps a number beside what is kept. -/
def MakerI.numbered (M : MakerI Mode Published Outcome Report) : MakerI Mode Published Outcome Report :=
  ⟨M.Kept × ℕ, mapFile (fun r => (r.1, r.2.1, r.2.2, (0 : ℕ))) M.start, fun k => M.draft k.1⟩

/-- Its links set the number. -/
def numberedLink {K : Type} (link : K → ℕ → FileLaw (LinkFile × K)) (k : K × ℕ) (m : ℕ) : FileLaw (LinkFile × K × ℕ) := mapFile (fun r => (r.1, r.2, m)) (link k.1 m)

theorem numbered_eq (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (programmed : BitString → Prop) (M : MakerI Mode Published Outcome Report)
    (link : M.Kept → ℕ → FileLaw (LinkFile × M.Kept)) (budget : LinkBudget) (table slotsOf slots scheduler adversary n) :
    (((draftedI drafter programmed M.numbered table slotsOf slots).withLinks (linkI programmed (numberedLink link)) budget).experiment scheduler adversary n).run =
      (((draftedI drafter programmed M table slotsOf slots).withLinks (linkI programmed link) budget).experiment scheduler adversary n).run := by
  have start : mapFile (fun r : Commitment × Published × M.Kept × ℕ => (r.1, r.2.1, r.2.2.1)) M.numbered.start = M.start :=
    mapFile_back (fun r : Commitment × Published × M.Kept × ℕ => (r.1, r.2.1, r.2.2.1)) (fun r => (r.1, r.2.1, r.2.2, (0 : ℕ))) (fun _ => rfl) M.start
  have same : ∀ (k : M.Kept × ℕ) m, mapFile (fun r : LinkFile × M.Kept × ℕ => (r.1, r.2.1)) (numberedLink link k m) = link k.1 m := fun k m =>
    mapFile_back (fun r : LinkFile × M.Kept × ℕ => (r.1, r.2.1)) (fun r => (r.1, r.2, m)) (fun _ => rfl) (link k.1 m)
  exact draftedI_imageL drafter programmed (M' := M.numbered) (M := M) Prod.fst (fun _ => True) (link' := numberedLink link) (link := link) budget
    start (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => rfl) (fun k _ m _ _ => same k m) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) table slotsOf slots scheduler adversary n

end numbered

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape)
  (links : ℕ) (sizes : ProverSizes) (secrets : Secrets) (string : List Bytes) (side : Side (T := livesTypes later) protocol Report)

theorem draw_quiet {admits} (formLinks : honest.FormLinks later links admits sizes) {n : ℕ} (one : 1 ≤ n) (le : n ≤ links) : later.draw.QueryBound 0 := by
  obtain ⟨-, r, h⟩ := quiet_first honest.sample (formLinks.after n ⟨one, le⟩).draws.1
  exact (quiet_first later.draw h).1

/-- The maker that draws at the turn and keeps the number of the current link. -/
abbrev makerNumbered : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report := (makerLate honest later links sizes secrets string side).numbered

abbrev lateLaw := linkLaw honest later unasked (linkLetters honest later secrets string) secrets string (releaseBox honest sizes)

abbrev linkNumbered : KeptI (livesTypes later) × ℕ → ℕ → FileLaw (List ProofFiles × KeptI (livesTypes later) × ℕ) :=
  numberedLink (lateLaw honest later sizes secrets string)

theorem numbered_late (budget : LinkBudget) (table : Table) (side : Side (T := livesTypes later) protocol Report) (scheduler adversary n) :
    ((worldOver honest later budget table (makerNumbered honest later budget.links sizes secrets string side) (linkNumbered honest later sizes secrets string)).experiment
      scheduler adversary n).run = ((worldLate honest later sizes secrets string budget table side).experiment scheduler adversary n).run :=
  let M := makerLate honest later budget.links sizes secrets string side
  numbered_eq ((honest.lives later budget.links).drafter) (HasUse [6, 23, 24, 26]) M
    (lateLaw honest later sizes secrets string) budget table (fun mode => (protocol mode).slots) (protocol honest.first).slots scheduler adversary n

/-- What is kept after link n, as the honest side at that link keeps it. -/
def KeptI.atLink (k : KeptI (livesTypes later)) (fresh : later.Fresh) : KeptI (linkTypes later) := ⟨(k.randomness.2, fresh), k.kept, k.labels, k.log⟩

theorem valueOf_after {k : KeptI (livesTypes later)} {fresh : later.Fresh} (life : k.randomness.1 = some fresh) (one : 1 ≤ links) (n : ℕ) :
    (valueOf (honest.lives later links) secrets k).after later = valueOf (honest.atLink later n) secrets (k.atLink later fresh) := by
  obtain ⟨⟨current, r⟩, kept, labels, log⟩ := k
  obtain rfl : current = some fresh := life
  refine congrArg (fun p => Value.mk kept p log) (funext fun mode => funext fun tape => funext fun texts => ?_)
  show proverVia _ _ _ (if 1 ≤ links then later.strategy mode secrets r fresh tape texts else _) = _
  rw [if_pos one]
  rfl

/-! ## 3. What holds in each life -/

variable (v : BitString → Option Digest)

/-- The table holds the current release and what a link needs; after a link its number is in range. -/
structure InLife (k : KeptI (livesTypes later) × ℕ) (t : Table) : Prop where
  based : Based honest later v secrets string k.1 t
  drawn : k.1.randomness.2 ∈ (lawOf honest.sample).support
  first : k.1.randomness.1 = none → Holding honest v secrets k.1.plain t
  after : ∀ fresh, k.1.randomness.1 = some fresh → 1 ≤ k.2 ∧ k.2 ≤ links ∧ fresh ∈ (lawOf later.draw).support ∧ Holding (honest.afterLink later k.2 fresh) v secrets k.1.plain t

variable {honest later links sizes secrets string v}

theorem InLife.lasts {k t u} (le : Within t u) (h : InLife honest later links secrets string v k t) : InLife honest later links secrets string v k u :=
  ⟨h.based.lasts le, h.drawn, fun e => (h.first e).lasts _ le, fun fresh e => ⟨(h.after fresh e).1, (h.after fresh e).2.1, (h.after fresh e).2.2.1, (h.after fresh e).2.2.2.lasts _ le⟩⟩

theorem InLife.held {k t} (h : InLife honest later links secrets string v k t) : Holds t (logEntries k.1.log) := by
  cases e : k.1.randomness.1 with
  | none => exact (h.first e).log
  | some fresh => exact (h.after fresh e).2.2.2.log

theorem inLife_start {S : Finset At} {cls} {t : Table} (known : Asked t ((drawString (protocol honest.first).randomString).withValues v))
    (value : ((drawString (protocol honest.first).randomString).withValues v).evaluate (asHash t) = string)
    (clean : CleanStart (honest.lives later links) S v (fun both ω => startOk (honest.lives later links) ω (heldOf (honest.lives later links) secrets string ω both).1) secrets string)
    {r} (mass : fileU t (startLaw (honest.lives later links) S v (fun both ω => startOk (honest.lives later links) ω (heldOf (honest.lives later links) secrets string ω both).1)
      cls secrets string) (some r) ≠ 0) : InLife honest later links secrets string v (r.1.2.2, 0) r.2 := by
  have holds : Holding (honest.lives later links) v secrets r.1.2.2 r.2 := by
    subst value
    exact started (honest.lives later links) S v _ cls secrets known clean r mass
  obtain ⟨both, drawn, ω, hashes, -, e⟩ := startLaw_support (honest.lives later links) mass
  have life : r.1.2.2.randomness = both := by rw [e]; rfl
  obtain ⟨none', drawn'⟩ := mem_lives honest later drawn
  obtain ⟨program, z, hp, hz, rfl⟩ := fileU_support mass
  refine ⟨(based_start S _ cls known value clean (fun _ _ h => found_of_played h) hp hz).lasts (within_add _ _), life ▸ drawn', fun _ => ⟨holds.asked, holds.value, holds.log⟩,
    fun fresh h => ?_⟩
  have h : z.1.result.2.2.randomness.1 = some fresh := h
  rw [show z.1.result.2.2.randomness = both from life, none'] at h
  cases h

theorem inLife_link {S : Finset At} {k t n r} (h : InLife honest later links secrets string v k t) (one : 1 ≤ n) (le : n ≤ links)
    (clean : CleanLink honest later v (linkLetters honest later secrets string) secrets string S n k.1.randomness.2)
    (mass : fileU t (linkLaw honest later v (linkLetters honest later secrets string) secrets string S k.1 n) (some r) ≠ 0) :
    InLife honest later links secrets string v (r.1.2, n) r.2 ∧ ∃ x : LinkDraw later, (linkLetters honest later secrets string).ok n x.1 k.1.randomness.2 (linkLabels later k.1 x) ∧
      r.1 = (linkFiled honest later (linkLetters honest later secrets string) secrets string k.1 n x (hashesOn honest v t)).result := by
  obtain ⟨x, drawn, ok, e, -, holds, based⟩ := linked S n h.based h.held clean r mass
  have life : r.1.2.randomness = (some x.1, k.1.randomness.2) := by rw [e]; rfl
  refine ⟨⟨based, by rw [show (r.1.2, n).1.randomness = _ from life]; exact h.drawn, fun q => ?_, fun fresh q => ?_⟩, x, ok, e⟩
  · rw [show (r.1.2, n).1.randomness = _ from life] at q
    cases q
  · rw [show (r.1.2, n).1.randomness = _ from life] at q
    obtain rfl := Option.some.inj q
    exact ⟨one, le, drawn, holds⟩

end FlashProve.Compiler.Twin2
