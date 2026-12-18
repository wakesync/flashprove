-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LivesAt.lean: the simulator's laws and the honest views by life, from Hides and HidesLinks; world I with links under one J but for overload; and how often a one-time proof is dropped.
-/
import Hide.Twin2.ViewBridgeL
import Hide.Twin2.DraftView

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report Outcome LinkFile : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape}
  {leak admits bounds} {hides : honest.Hides leak admits bounds} {links opens : ℕ} (linked : honest.HidesLinks later hides links opens) (string : List Bytes)

/-- The laws of batches by life. -/
def livesOf : Lives (protocol := protocol) bounds where
  places life mode := if inside : life ∈ Set.Icc 1 links then (linked.after life inside).places mode string else hides.places mode string
  few life mode tosses i := by
    split_ifs with inside
    exacts [(linked.after life inside).few _ _ _ _, hides.few _ _ _ _]
  shared life mode := if inside : life ∈ Set.Icc 1 links then (linked.after life inside).online mode string else hides.online mode string

variable (honest later) in
/-- The honest views by life. -/
def seenL (secrets : Secrets) (members : Batch T.Mode → List (ClientRequest × Bool)) (told : Batch T.Mode → (ℕ → ℕ) → PMF (Told Report)) (coins : ℕ → ℕ → SetupCoins)
    (x : T.Randomness × (ℕ → later.Fresh)) (life : ℕ) (b : Batch T.Mode) (tosses : Tosses) : PMF (Option (View (protocol := protocol) (Report := Report) b.mode)) :=
  if life = 0 then seenBy honest string secrets members told (coins 0) x.1 b tosses else seenBy (honest.atLink later life) string secrets members told (coins life) (x.1, x.2 life) b tosses

theorem lawOf_atLink (number : ℕ) : lawOf (honest.atLink later number).sample = (lawOf honest.sample).bind fun r => (lawOf later.draw).map (r, ·) := by
  show RandomizedOracleAlgorithm.run _ (honest.sample >>= fun r => later.draw >>= fun f => pure (r, f)) = _
  simp only [run_bind, run_pure]
  rfl

theorem draws_mem {K X : Type} [Inhabited X] (q : PMF X) {a : K} : ∀ {l : List K}, a ∈ l → ∀ σ ∈ (draws q l).support, σ a ∈ q.support
  | b :: l, mem, σ, h => by
    obtain ⟨σ', h', h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    by_cases e : a = b
    · subst e; simpa using hx
    · rw [Function.update_of_ne e]
      exact draws_mem q ((List.mem_cons.1 mem).resolve_left e) σ' h'

variable {string} {secrets : Secrets} {coins : ℕ → ℕ → SetupCoins} {x : T.Randomness × (ℕ → later.Fresh)}

theorem ahead_mem (mass : keptLaw (aheadLaw honest later links) (KeptAll honest later links secrets string coins) id (some x) ≠ 0) :
    x.1 ∈ (lawOf honest.sample).support ∧ (∀ m ∈ List.range' 1 links, (x.1, x.2 m) ∈ (lawOf (honest.atLink later m).sample).support) ∧ KeptAll honest later links secrets string coins x := by
  obtain ⟨y, mem, e⟩ := (PMF.mem_support_map_iff _ _ _).1 mass
  split_ifs at e with kept
  obtain rfl : y = x := Option.some.inj e
  obtain ⟨r, hr, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
  obtain ⟨σ, hσ, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
  exact ⟨hr, fun m inside => lawOf_atLink m ▸ (PMF.mem_support_bind_iff _ _ _).2 ⟨r, hr, (PMF.mem_support_map_iff _ _ _).2 ⟨_, draws_mem _ inside σ hσ, rfl⟩⟩, kept⟩

variable {sizes} (small : honest.Small admits sizes) (formL : honest.FormLinks later links admits sizes) (pieces : Coins (protocol honest.first).randomString.length string)
  (mass : keptLaw (aheadLaw honest later links) (KeptAll honest later links secrets string coins) id (some x) ≠ 0)

/-- From a statement on one honest side to all lives. -/
theorem seenL_under {members told} {told' : Batch T.Mode → PMF (BatchLeak Report)} {b : Batch T.Mode} {tosses}
    (first : Under (seenBy honest string secrets members told (coins 0) x.1 b tosses) (online hides string told' (honest.offline honest.first secrets string (coins 0) x.1) b tosses))
    (after : ∀ m inside, Under (seenBy (honest.atLink later m) string secrets members told (coins m) (x.1, x.2 m) b tosses)
      (online (linked.after m inside) string told' ((honest.atLink later m).offline honest.first secrets string (coins m) (x.1, x.2 m)) b tosses)) :
    ∀ life ≤ links, Under (seenL honest later string secrets members told coins x life b tosses)
      ((livesOf linked string).online told' life (familyOf honest later links secrets string coins x life) b tosses) := by
  intro life le
  by_cases zero : life = 0
  · subst zero
    simp only [seenL, if_true, familyOf, Function.update_self, Twin.Lives.online, Twin.Lives.at, livesOf, dif_neg (show ¬ (0 ∈ Set.Icc 1 links) from fun h => by cases h.1)]
    exact first
  · have inside : life ∈ Set.Icc 1 links := ⟨by omega, le⟩
    simp only [seenL, if_neg zero, familyOf, Function.update_of_ne zero, objectsOf, if_pos (show life ∈ List.range' 1 links from List.mem_range'_1.2 ⟨inside.1, by omega⟩), Twin.Lives.online, Twin.Lives.at, livesOf, dif_pos inside]
    exact after life inside

include small formL pieces mass

theorem realL_under (valid : honest.Valid secrets) {b : Batch T.Mode} (ok : admits b.mode (b.members.map (·.1))) (tosses) : ∀ life ≤ links,
    Under (seenL honest later string secrets (·.members) (fun b slot => PMF.pure (toldAt honest secrets b slot)) coins x life b tosses)
      ((livesOf linked string).online (leak secrets) life (familyOf honest later links secrets string coins x life) b tosses) := by
  obtain ⟨drawn, drawn', kept, kept'⟩ := ahead_mem mass
  refine seenL_under linked ?_ fun m inside => ?_
  · have := realSeen_under hides small pieces (.inl ⟨valid, ok⟩) drawn kept tosses
    rwa [realSeen_eq] at this
  · have mem : m ∈ List.range' 1 links := List.mem_range'_1.2 ⟨inside.1, by have := inside.2; omega⟩
    have := realSeen_under (linked.after m inside) (formL.after m inside).toSmall pieces (.inl ⟨valid, ok⟩) (drawn' m mem) (kept' m mem) tosses
    rwa [realSeen_eq] at this

omit mass in
theorem blankL_under (mass : keptLaw (aheadLaw honest later links) (KeptAll honest later links honest.blank string coins) id (some x) ≠ 0) (told) (b : Batch T.Mode) (tosses) : ∀ life ≤ links,
    Under (seenL honest later string honest.blank (fun _ => []) (fun b _ => told b) coins x life b tosses)
      ((livesOf linked string).online told life (familyOf honest later links honest.blank string coins x life) b tosses) := by
  obtain ⟨drawn, drawn', kept, kept'⟩ := ahead_mem mass
  refine seenL_under linked ?_ fun m inside => ?_
  · have := blankSeen_under hides told small b pieces drawn kept tosses
    rwa [blankSeen_eq] at this
  · have mem : m ∈ List.range' 1 links := List.mem_range'_1.2 ⟨inside.1, by have := inside.2; omega⟩
    have := blankSeen_under (linked.after m inside) told (formL.after m inside).toSmall b pieces (drawn' m mem) (kept' m mem) tosses
    rwa [blankSeen_eq] at this

omit small formL pieces mass

variable {verdictOf : Report → Option Verdict} (R : RenderL honest Outcome LinkFile) (drafter : Drafter T.Mode (List ProofFiles) Outcome Verdict Report verdictOf) (slotsOf : T.Mode → ℕ) (slots : ℕ)
  (told : Batch T.Mode → PMF (BatchLeak Report)) (budget : LinkBudget)

variable (string) in
/-- **J with links.** -/
def idealL (scheduler : ServiceView ((Files (T := T) (Report := Report)).withLinks LinkFile) → Option (Batch (Option T.Mode)))
    (adversary : Commitment → List ProofFiles → Adversary ((Files (T := T) (Report := Report)).withLinks LinkFile)) (n : ℕ) : PMF (ServiceView ((Files (T := T) (Report := Report)).withLinks LinkFile)) :=
  (R.law.bind fun ahead => (familyLaw linked string (R.coins ahead)).bind fun o =>
    ((((R.frame drafter slotsOf slots).read (livesOf linked string) told budget (fun _ => False) ahead).at o).experiment scheduler adversary n).run).map (·.getD { commitment := default, published := [] })

/-- **World I with links lies under J but for an overload in each life.** -/
theorem slackL {budget : LinkBudget} (linked : honest.HidesLinks later hides budget.links opens) (room : budget.links * opens ≤ bounds.spare) (starts : honest.Starts secrets string)
    (same : ∀ ahead m i, (R.coins ahead m i).root = (R.coins ahead 0 i).root ∧ (R.coins ahead m i).point = (R.coins ahead 0 i).point) {seen M link table ok} (programmed)
    (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft)
    (h : MakerViewsL R (fun ahead => keptLaw (aheadLaw honest later budget.links) (KeptAll honest later budget.links secrets string (R.coins ahead)) id)
      (fun ahead => familyOf honest later budget.links secrets string (R.coins ahead)) seen slotsOf M link table ok budget.links)
    (under : ∀ ahead x, keptLaw (aheadLaw honest later budget.links) (KeptAll honest later budget.links secrets string (R.coins ahead)) id (some x) ≠ 0 → ∀ life ≤ budget.links, ∀ b, ok b → ∀ tosses,
      Under (seen ahead x life b tosses) ((livesOf linked string).online told life (familyOf honest later budget.links secrets string (R.coins ahead) x life) b tosses))
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b) (adversary) {n most : ℕ} (few : n ≤ most) (event) :
    (∑' a, Set.indicator event (fun a => (((draftedI drafter programmed M table slotsOf slots).withLinks (linkI programmed link) budget).experiment scheduler adversary n).run (some a)) a) ≤
      eventProbability (idealL linked string R drafter slotsOf slots told budget scheduler adversary n) event +
        (budget.links + 1 : ℕ) * overload (protocol honest.first).model.copies bounds.serves (min most budget.batches) := by
  have first := (h.world drafter slotsOf slots programmed salts budget).experiment fits adversary n
  refine le_trans (ENNReal.tsum_le_tsum fun a => ?_) (plain_slackL (livesOf linked string) (R.frame drafter slotsOf slots) told budget fits (fun ahead => placesL linked string (R.coins ahead))
    (fun _ => placesL_more linked string _) (fun _ => placesL_mono linked string _)
    (fun ahead => familyLaw linked string (R.coins ahead)) (object := fun ahead => keptLaw (aheadLaw honest later budget.links) (KeptAll honest later budget.links secrets string (R.coins ahead))
      (familyOf honest later budget.links secrets string (R.coins ahead))) (fun ahead => ?_)
    (fun ahead read within g reads => family_under linked starts (same ahead) room within g reads) under adversary few event)
  · exact Set.indicator_le_indicator (first a)
  · rw [keptLaw, keptLaw, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun x => by dsimp only [Function.comp]; split_ifs <;> rfl)

/-! ## Dropped one-time proofs -/

theorem draws_at {K X : Type} [Inhabited X] (q : PMF X) {a : K} (f : X → ℝ≥0∞) : ∀ {l : List K}, a ∈ l → avg (draws q l) (fun σ => f (σ a)) = avg q f
  | b :: l, mem => by
    rw [draws, avg_bind]
    by_cases e : a = b
    · subst e
      simp only [avg_map, Function.update_self, avg_const]
    · simp only [avg_map, Function.update_of_ne e, avg_const]
      exact draws_at q f ((List.mem_cons.1 mem).resolve_left e)

/-- A frame of coins alone. -/
def coinFrame (honest : Honest protocol Secrets Tape Report) {A : Type} (law : PMF A) (coins : A → ℕ → SetupCoins) : Frame honest :=
  ⟨A, fun _ => Unit, Unit, law, fun _ => PMF.pure (), coins, fun _ _ => default, fun _ _ => PMF.pure (default, [], ()),
    fun _ _ => PMF.pure (default, ()), fun _ b _ _ => PMF.pure ((b.mode, (⟨[], [], [], [], default, [], []⟩, [], default), []), ()), fun _ _ _ => PMF.pure (none, ())⟩

end FlashProve.Compiler.Twin2
