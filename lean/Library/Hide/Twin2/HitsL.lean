-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/HitsL.lean: questions at the hidden inputs of the one-time proofs, with links. The loose world lies under the honest views; there a hit on a link's proof costs a guess for each
public entry, and a hit on the setup's proof the same once the links are replaced by their laws, which costs an overload in each later life.
-/
import Hide.Twin2.LivesAt
import Hide.Twin2.StartHits
import Hide.Twin2.LooseL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

/-! ## 1. Tools -/

/-- Marks.steps at the states of an invariant. -/
theorem marks_inv {I : Interface} {W : World (OptionT PMF) I} {t : Test W} {marked inv : W.State → Prop} {ok : Batch I.Mode → Prop}
    (query : ∀ s x y, inv s → (W.query s x).run (some y) ≠ 0 → inv y.2 ∧ (t.query s x y ∨ marked s → marked y.2))
    (batch : ∀ s x y, inv s → ok x → (W.batch s x).run (some y) ≠ 0 → inv y.2 ∧ (t.batch s x y ∨ marked s → marked y.2))
    (part : ∀ s n x y, inv s → (W.part s n x).run (some y) ≠ 0 → inv y.2 ∧ (t.part s n x y ∨ marked s → marked y.2))
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary : Adversary I) : ∀ (n : ℕ) (view : ServiceView I) (s : W.State), inv s →
    ((World.tested W t).steps scheduler adversary n view s).run none ≤ (W.steps scheduler adversary n view s).run none + endsMarked W marked scheduler adversary n view s ∧
    (marked s → 1 ≤ (W.steps scheduler adversary n view s).run none + endsMarked W marked scheduler adversary n view s) := by
  have fin : ∀ (view : ServiceView I) (s : W.State), marked s →
      1 ≤ (pure view : OptionT PMF _).run none + ∑' z, (pure (view, s) : OptionT PMF (ServiceView I × W.State)).run (some z) * if marked z.2 then 1 else 0 := fun view s m => by
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (ENNReal.le_tsum (view, s))
    show 1 ≤ (PMF.pure (some (view, s))) (some (view, s)) * _
    simp [m]
  have sure : ∀ {Z : Type} {p : PMF (Option Z)} {n e : Z → ℝ≥0∞}, (∀ a, p (some a) ≠ 0 → 1 ≤ n a + e a) →
      1 ≤ (p none + ∑' a, p (some a) * n a) + ∑' a, p (some a) * e a := fun {Z p n e} ih => by
    have := fired_step (p := p) (bad := fun _ => True) (c := fun _ => 0) (n := n) (e := e) fun a ha => by simpa using ih a ha
    simp only [if_true, mul_one] at this
    rwa [add_comm (p none), tsum_some] at this
  induction adversary with
  | stop => intro n view s hs; exact ⟨le_self_add, fin view s⟩
  | query x next ih =>
    intro n view s hs
    simp only [World.steps, endsMarked, traced, Twin.run_bind, tsum_obind]
    rw [obind_none (W.query s x).run]
    refine ⟨le_trans (le_of_eq (failing_none _ _ _)) (fired_step fun a ha => ?_), fun m => sure fun a ha => (ih a.1 n _ a.2 (query s x a hs ha).1).2 ((query s x a hs ha).2 (.inr m))⟩
    split
    · exact (ih a.1 n _ a.2 (query s x a hs ha).1).2 ((query s x a hs ha).2 (.inl ‹_›))
    · exact (ih a.1 n _ a.2 (query s x a hs ha).1).1
  | sample bound next ih =>
    intro n view s hs
    simp only [World.steps, endsMarked, traced, Twin.run_bind, tsum_obind]
    rw [obind_none (W.draw bound).run]
    refine ⟨?_, fun m => sure fun a _ => (ih a n _ s hs).2 m⟩
    show obind (W.draw bound).run _ none ≤ _
    rw [obind_none, add_assoc, ← ENNReal.tsum_add]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun a => ?_)
    rw [← mul_add]
    exact mul_le_mul' le_rfl (ih a n _ s hs).1
  | askPart i ask next ih =>
    intro n view s hs
    simp only [World.steps, endsMarked, traced, Twin.run_bind, tsum_obind]
    rw [obind_none (W.part s i ask).run]
    refine ⟨le_trans (le_of_eq (failing_none _ _ _)) (fired_step fun a ha => ?_), fun m => sure fun a ha => (ih a.1 n _ a.2 (part s i ask a hs ha).1).2 ((part s i ask a hs ha).2 (.inr m))⟩
    split
    · exact (ih a.1 n _ a.2 (part s i ask a hs ha).1).2 ((part s i ask a hs ha).2 (.inl ‹_›))
    · exact (ih a.1 n _ a.2 (part s i ask a hs ha).1).1
  | nextBatch next ih =>
    intro n view s hs
    cases n with
    | zero => exact ⟨le_self_add, fin view s⟩
    | succ n =>
      simp only [World.steps, endsMarked, traced]
      cases hv : scheduler view with
      | none => exact ⟨le_self_add, fin view s⟩
      | some bt =>
        simp only [Option.elim, Twin.run_bind, tsum_obind]
        rw [obind_none (W.batch s bt).run]
        refine ⟨le_trans (le_of_eq (failing_none _ _ _)) (fired_step fun a ha => ?_), fun m => sure fun a ha => (ih a.1 n _ a.2 (batch s bt a hs (fits view bt hv) ha).1).2 ((batch s bt a hs (fits view bt hv) ha).2 (.inr m))⟩
        split
        · exact (ih a.1 n _ a.2 (batch s bt a hs (fits view bt hv) ha).1).2 ((batch s bt a hs (fits view bt hv) ha).2 (.inl ‹_›))
        · exact (ih a.1 n _ a.2 (batch s bt a hs (fits view bt hv) ha).1).1

theorem WorldUnderA.traced {I : Interface} {below above : World (OptionT PMF) I} {φ inv ok} (h : WorldUnderA below above φ inv ok) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    (adversary : Adversary I) (n view s) (hs : inv s) :
    UnderA ((traced below scheduler adversary n view s).run.map (Option.map fun x => (x.1, φ x.2))) (traced above scheduler adversary n view (φ s)).run := by
  have stop (view : ServiceView I) (s : below.State) : UnderA ((pure (view, s) : OptionT PMF _).run.map (Option.map fun x => (x.1, φ x.2))) (pure (view, φ s) : OptionT PMF _).run :=
    le_of_eq_underA (PMF.pure_map (Option.map fun x : ServiceView I × below.State => (x.1, φ x.2)) (some (view, s)))
  induction adversary generalizing n view s with
  | stop => exact stop view s
  | query x next ih => simp only [Twin.traced, Twin.run_bind, obind_map]; exact UnderA.via (h.query s hs x) fun y hy => ih y.1 n _ y.2 (h.queried s hs x y hy)
  | sample b next ih => simp only [Twin.traced, Twin.run_bind, obind_map]; exact (h.draw b).obind fun y _ => ih y n _ s hs
  | askPart i a next ih => simp only [Twin.traced, Twin.run_bind, obind_map]; exact UnderA.via (h.part s hs i a) fun y hy => ih y.1 n _ y.2 (h.parted s hs i a y hy)
  | nextBatch next ih =>
    cases n with
    | zero => exact stop view s
    | succ n =>
      simp only [Twin.traced]
      cases chosen : scheduler view with
      | none => exact stop view s
      | some b =>
        simp only [Option.elim, Twin.run_bind, obind_map]
        exact UnderA.via (h.batch s hs b (fits view b chosen)) fun y hy => ih y.1 n _ y.2 (h.batched s hs b (fits view b chosen) y hy)

theorem map_some_eq {α : Type} (p : PMF α) (a : α) : p a = (p.map some) (some a) := by
  rw [PMF.map_apply, tsum_eq_single a fun b ne => by simp [ne.symm]]
  simp

theorem massA_mapped {α β : Type} (p : PMF (Option α)) (g : α → β) (k : β → ℝ≥0∞) : massA (p.map (Option.map g)) k = massA p fun a => k (g a) := tsum_map_some p g k

theorem massA_under {α : Type} {p q : PMF (Option α)} (h : UnderA p q) (f : α → ℝ≥0∞) : massA p f ≤ massA q f := ENNReal.tsum_le_tsum fun a => mul_le_mul_left (h a) _

theorem massA_mono {α : Type} (p : PMF (Option α)) {f g : α → ℝ≥0∞} (h : ∀ a, p (some a) ≠ 0 → f a ≤ g a) : massA p f ≤ massA p g := ENNReal.tsum_le_tsum fun a => by
  by_cases zero : p (some a) = 0
  · simp [zero]
  · exact mul_le_mul_right (h a zero) _

/-- The answered inputs, if they are few. -/
def listed (N : ℕ) (t : Table) : List BitString := if few : Sparse N t then few.choose else []

theorem listed_length (N t) : (listed N t).length ≤ N := by unfold listed; split_ifs with few; exacts [few.choose_spec.1, Nat.zero_le _]

/-- kernel_guess for kernels that agree where w agrees, and may abort. -/
theorem fibre_guess {Y W Z : Type} (m : Y → ℝ≥0∞) (w : Y → W) (hidden : Y → Set BitString) (K : Y → PMF (Option Z)) (same : ∀ y y', m y ≠ 0 → m y' ≠ 0 → w y = w y' → K y = K y')
    (table : Z → Table) (N : ℕ) {ε : ℝ≥0∞} (guess : ∀ g : W → BitString, ∑' y, m y * (if g (w y) ∈ hidden y then 1 else 0) ≤ ε) :
    ∑' y, m y * massA (K y) (fun z => if ∃ x ∈ listed N (table z), x ∈ hidden y then 1 else 0) ≤ N * ε := by
  refine le_trans (ENNReal.tsum_le_tsum fun y => ?_) (kernel_guess m w hidden (fun a => if h : ∃ y, m y ≠ 0 ∧ w y = a then K h.choose else PMF.pure none)
    (fun o => o.elim [] fun z => listed N (table z)) (fun o => by cases o; exacts [Nat.zero_le _, listed_length _ _]) guess)
  by_cases zero : m y = 0
  · simp [zero]
  have found : ∃ y', m y' ≠ 0 ∧ w y' = w y := ⟨y, zero, rfl⟩
  rw [dif_pos found, same _ y found.choose_spec.1 zero found.choose_spec.2]
  exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (Option.some_injective Z)
    fun o => K y o * if ∃ x ∈ o.elim [] fun z => listed N (table z), x ∈ hidden y then 1 else 0) _

/-! ## 2. The loose world under the honest views -/

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report Outcome LinkFile : Type} {Tape : T.Mode → Type} {verdictOf : Report → Option Verdict}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}

section loose
variable {R : RenderL honest Outcome LinkFile} (drafter : Drafter T.Mode (List ProofFiles) Outcome Verdict Report verdictOf) (programmed : BitString → Prop) {slotsOf : T.Mode → ℕ} (slots : ℕ)
  {X : Type} {law : R.Ahead → PMF (Option X)} {family seen} {M : MakerI T.Mode (List ProofFiles) Outcome Report} {link : M.Kept → ℕ → FileLaw (LinkFile × M.Kept)} {table : Table}
  {ok : Batch T.Mode → Prop} {budget : LinkBudget} (h : MakerViewsL R law family seen slotsOf M link table ok budget.links)
  (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft)

def MakerViewsL.pubState (s : PubL Outcome Report × M.Kept × Entries) : (R.Ahead × X) × ℕ × DraftedState R.Kept Outcome Report :=
  (h.origin s.2.1, h.life s.2.1, (s.1.table, h.pub s.2.1, s.1.drafts.map fun d => (trim 0 d.1, d.2)), s.1.reports)

theorem public_under {α β γ : Type} {t : Table} {law : FileLaw α} {ψ : α × Table → β} {q : PMF (Option β)} (h : UnderA ((fileP t law).map (Option.map ψ)) q) (f : Filed α × Table × List BitString → γ)
    (g : β → γ) (e : ∀ r, f r = g (ψ (r.1.result, add r.2.1 (r.1.now ++ r.1.again)))) : UnderA ((fileB t law).map (Option.map f)) (q.map (Option.map g)) := by
  rw [← fileB_public] at h
  have := UnderA.map h g
  rwa [PMF.map_comp, PMF.map_comp, show (Option.map g ∘ Option.map ψ) ∘ Option.map (fun r : Filed α × Table × List BitString => (r.1.result, add r.2.1 (r.1.now ++ r.1.again))) = Option.map f from
    funext fun o => by cases o; exacts [rfl, congrArg some (e _).symm]] at this

theorem public_mass {α : Type} {t : Table} {law : FileLaw α} {r} (ne : fileB t law (some r) ≠ 0) : fileP t law (some (r.1.result, add r.2.1 (r.1.now ++ r.1.again))) ≠ 0 := by
  rw [← fileB_public]
  exact map_mass _ ne

include salts in
theorem loose_base : WorldUnderA (looseI drafter programmed M table slotsOf slots) ((R.frame drafter slotsOf slots).base law family seen) h.pubState (fun s => h.good s.2.1) ok where
  start := by
    show UnderA (PMF.map _ (looseStart programmed M table)) _
    rw [loose_start, PMF.map_comp]
    erw [Option.map_comp_map]
    refine (public_under h.start _ (fun x => (x.1.1.1, x.1.1.2.1, x.2.1, x.2.2, ((x.1.2, x.1.1.2.2, []), []))) fun _ => rfl).trans (le_of_eq_underA ?_)
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ahead => ?_)
    rw [obind_map]
    exact congrArg (obind _) (funext fun r => (PMF.map_comp _ _ _).trans (Eq.symm ((PMF.map_comp _ _ _).trans rfl)))
  started x ne := by
    replace ne : looseStart programmed M table (some x) ≠ 0 := ne
    rw [loose_start] at ne
    obtain ⟨r, mass, rfl⟩ := map_support ne
    exact h.started _ (public_mass mass)
  draw _ := UnderA.refl _
  query s _ x := le_of_eq_underA ((PMF.map_comp _ _ _).trans ((PMF.map_comp _ _ _).trans (Eq.symm ((PMF.map_comp _ _ _).trans rfl))))
  queried s good x y ne := by obtain ⟨_, -, rfl⟩ := map_support ne; exact good
  batch s good b okb := by
    show UnderA (PMF.map _ (PMF.map _ ((looseSteps drafter programmed M slotsOf slots).batch s.2 s.1 b))) _
    rw [loose_batch, PMF.map_comp, PMF.map_comp]
    erw [Option.map_comp_map, Option.map_comp_map]
    refine (public_under (h.draft s.2.1 good b okb s.1.table) _ (fun made => ((tailP drafter slotsOf (h.pubState s).2.2 b made).1, h.origin s.2.1, h.life s.2.1,
      (tailP drafter slotsOf (h.pubState s).2.2 b made).2)) fun r => ?_).trans (le_of_eq_underA ?_)
    · simp only [tailP_trim]
      simp only [tailP, tail, MakerViewsL.pubState, afterFile, Function.comp, List.map_append]
      rfl
    · rw [PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun own => ?_)
      rw [obind_map]
      exact congrArg (obind _) (funext fun v => (PMF.map_comp _ _ _).trans (Eq.symm ((PMF.map_comp _ _ _).trans rfl)))
  batched s good b _ y ne := by obtain ⟨_, -, rfl⟩ := map_support ne; exact good
  part s _ n ask := by
    show UnderA (PMF.map _ (PMF.map _ (match s.1.reports[n]? with | none => _ | some later => _))) (PMF.map _ ((s.1.reports[n]?).elim _ _))
    refine le_of_eq_underA ?_
    cases s.1.reports[n]? with
    | none => rw [PMF.pure_map, PMF.pure_map]; exact Eq.symm ((PMF.pure_map _ _).trans rfl)
    | some later =>
      rw [PMF.map_comp, PMF.map_comp]
      dsimp only [Option.elim]
      unfold bitCheckI bitCheckP
      simp only [MakerViewsL.pubState, PubL.full, List.getElem?_map]
      rcases s.1.drafts[n]? with _ | ⟨draft, _ | files⟩
      · exact (PMF.pure_map _ _).trans (Eq.symm ((PMF.pure_map _ _).trans rfl))
      · simp only [Option.map_some, salts, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun salted => ?_)
        exact congrArg (fun l => some (_, h.origin s.2.1, h.life s.2.1, (_, h.pub s.2.1, l), s.1.reports)) List.map_set
      · exact (PMF.pure_map _ _).trans (Eq.symm ((PMF.pure_map _ _).trans rfl))
  parted s good n ask y ne := by obtain ⟨_, -, rfl⟩ := map_support ne; exact good

include salts in
theorem loose_plain : WorldUnderA (looseL drafter programmed M table slotsOf slots link budget) ((R.frame drafter slotsOf slots).plain budget law family seen)
    (fun s => (s.1, h.pubState s.2)) (fun s => h.good s.2.2.1) (okWithLinks ok) := by
  refine WorldUnderA.withLinks (loose_base drafter programmed slots h salts) budget (fun s good n one le => ?_) fun s good n x one le ne => ?_
  · show UnderA (PMF.map _ (PMF.map _ _)) _
    rw [PMF.map_comp]
    erw [Option.map_comp_map]
    refine (public_under (q := PMF.map some _) (fun a => (h.link s.2.1 good n one le s.1.table a).trans_eq (map_some_eq _ a)) _
      (fun x => (x.1.1.1, x.2.1, x.2.2, (x.1.2, x.1.1.2, s.1.drafts.map fun d => (trim 0 d.1, d.2)), s.1.reports)) fun _ => rfl).trans (le_of_eq_underA ?_)
    exact (PMF.map_comp _ _ _).trans ((PMF.map_comp _ _ _).trans (Eq.symm ((PMF.map_comp _ _ _).trans rfl)))
  · obtain ⟨r, mass, rfl⟩ := map_support ne
    exact h.linked s.2.1 good n one le _ _ (public_mass mass)

/-- A step keeps the answers, and answers what it asks. -/
def Grows {Kept : Type} (s y : PubL Outcome Report × Kept × Entries) : Prop := Within s.1.table y.1.table ∧ ∀ x ∈ y.1.asked, y.1.table x ≠ none

omit h in
theorem grows_query {s x y} (mass : ((looseI drafter programmed M table slotsOf slots).query s x).run (some y) ≠ 0) : y.2.2 = s.2 ∧ Grows s y.2 := by
  obtain ⟨z, ne, rfl⟩ := map_support mass
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ne
  obtain rfl := Option.some.inj e
  refine ⟨rfl, (answer_support hr).1, fun x' asked => ?_⟩
  obtain rfl : x' = x := by dsimp only at asked; split_ifs at asked <;> simp_all
  dsimp only; rw [(answer_support hr).2]; nofun

omit h in
theorem grows_batch {s b y} (mass : ((looseI drafter programmed M table slotsOf slots).batch s b).run (some y) ≠ 0) : y.2.2 = s.2 ∧ Grows s y.2 := by
  obtain ⟨z, ne, rfl⟩ := map_support mass
  rw [loose_batch] at ne
  obtain ⟨r, ne', rfl⟩ := map_support ne
  have grows := (within_add (r.1.now ++ r.1.again) r.2.1).trans (within_programAll
    (batchPoints drafter (slotsOf b.mode) b.mode b.corrupted (r.1.result.2.1.1, inside (slotsOf b.mode) r.1.result.2.1.2) r.1.result.1) _)
  exact ⟨rfl, (fileB_asked ne').1.trans grows, fun x asked => Within.ne grows ((fileB_asked ne').2 x asked)⟩

omit h in
theorem grows_part {s n a y} (mass : ((looseI drafter programmed M table slotsOf slots).part s n a).run (some y) ≠ 0) : y.2.2 = s.2 ∧ Within s.1.table y.2.1.table := by
  obtain ⟨z, ne, rfl⟩ := map_support mass
  refine ⟨rfl, ?_⟩
  change (match s.1.reports[n]? with | none => _ | some later => _ : PMF _) (some z) ≠ 0 at ne
  split at ne
  · obtain rfl := Option.some.inj (pure_mass ne); exact Within.refl _
  · obtain ⟨r, mem, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ne
    obtain rfl := Option.some.inj e
    unfold bitCheckI at mem
    split at mem
    · obtain rfl := pure_mass mem; exact Within.refl _
    · obtain rfl := pure_mass mem; exact Within.refl _
    · obtain ⟨salted, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
      exact within_programAll _ _

theorem link_origin {k n t r} (good : h.good k) (one : 1 ≤ n) (le : n ≤ budget.links) (mass : fileB t (link k n) (some r) ≠ 0) : h.origin r.1.result.2 = h.origin k := by
  have := h.link k good n one le t (((r.1.result.1, h.pub r.1.result.2), add r.2.1 (r.1.now ++ r.1.again)), h.origin r.1.result.2, h.life r.1.result.2)
  obtain ⟨made, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 fun zero => map_mass (fun r => (((r.1.1, h.pub r.1.2), r.2), h.origin r.1.2, h.life r.1.2)) (public_mass mass) (le_antisymm (zero ▸ this) zero_le)
  exact (congrArg (·.2.1) e).symm

include salts in
/-- **A question at a hidden input of the class leaves it in the last table of the honest views.** -/
theorem first_plain (H : R.Ahead × X → Set BitString) (cls : M.Kept × Entries → BitString → Prop) (tied : M.Kept × Entries → Prop)
    (tiedStart : ∀ r, fileB table M.start (some r) ≠ 0 → tied (r.1.result.2.2, r.1.shut))
    (tiedLink : ∀ g n t r, h.good g.1 → tied g → 1 ≤ n → n ≤ budget.links → fileB t (link g.1 n) (some r) ≠ 0 → tied (r.1.result.2, g.2 ++ r.1.shut))
    (sub : ∀ g x, h.good g.1 → tied g → x ∈ inputs g.2 → cls g x → x ∈ H (h.origin g.1)) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b) (adversary n) {N : ℕ}
    (count : ∀ z, (tracedExperiment (looseL drafter programmed M table slotsOf slots link budget) scheduler adversary n).run (some z) ≠ 0 → Sparse N z.2.2.1.table) :
    ((watchedL drafter programmed M table slotsOf slots link budget (firstW cls)).experiment scheduler adversary n).run none ≤
      ((looseL drafter programmed M table slotsOf slots link budget).experiment scheduler adversary n).run none +
        massA (tracedExperiment ((R.frame drafter slotsOf slots).plain budget law family seen) scheduler adversary n).run
          fun z => if ∃ x ∈ listed N z.2.2.2.2.1.1, x ∈ H z.2.2.1 then 1 else 0 := by
  have W := loose_plain drafter programmed slots h salts
  let marked (s : (looseL drafter programmed M table slotsOf slots link budget).State) : Prop := ∃ x ∈ H (h.origin s.2.2.1), s.2.1.table x ≠ none
  let inv (s : (looseL drafter programmed M table slotsOf slots link budget).State) : Prop := h.good s.2.2.1 ∧ tied s.2.2
  have file {s y : (looseL drafter programmed M table slotsOf slots link budget).State} (hs : inv s) (same : h.origin y.2.2.1 = h.origin s.2.2.1) (grows : Grows s.2 y.2)
      (fired : (∃ x ∈ y.2.1.asked, x ∈ inputs s.2.2.2 ∧ cls s.2.2 x) ∨ marked s) : marked y := by
    rcases fired with ⟨x, asked, hidden, c⟩ | ⟨x, mem, old⟩
    exacts [⟨x, same ▸ sub _ x hs.1 hs.2 hidden c, grows.2 x asked⟩, ⟨x, same ▸ mem, grows.1.ne old⟩]
  have steps := fun c p => marks_inv (W := looseL drafter programmed M table slotsOf slots link budget) (t := Watch.linked _ _ budget (firstW cls)) (marked := marked) (inv := inv) (ok := okWithLinks ok)
    (fun s x y hs mass => by
      obtain ⟨z, ne, rfl⟩ := map_support ((congrFun (congrArg DFunLike.coe (run_then _ _)) _).symm.trans_ne mass)
      obtain ⟨e, grows⟩ := grows_query drafter programmed slots ne
      exact ⟨⟨e ▸ hs.1, e ▸ hs.2⟩, file hs (by rw [show z.2.2.1 = s.2.2.1 from congrArg (·.1) e]) grows⟩)
    (fun s ⟨move, members⟩ y hs _ mass => by
      by_cases allowed : budget.Allows s.1 move
      · cases move with
        | none =>
          erw [run_link _ _ _ _ _ allowed] at mass
          obtain ⟨z, ne, rfl⟩ := map_support mass
          obtain ⟨r, ne', rfl⟩ := map_support ne
          have le : s.1.count .link + 1 ≤ budget.links := allowed
          refine ⟨⟨h.linked _ hs.1 _ (by omega) le _ _ (public_mass ne'), tiedLink _ _ _ r hs.1 hs.2 (by omega) le ne'⟩, fun fired => file hs (link_origin h hs.1 (by omega) le ne') ?_ (fired.imp_left (·.2))⟩
          exact ⟨(fileB_asked ne').1.trans (within_add _ _), fun x asked => Within.ne (within_add _ _) ((fileB_asked ne').2 x asked)⟩
        | some mode =>
          erw [run_batch _ _ _ _ _ allowed] at mass
          obtain ⟨z, ne, rfl⟩ := map_support mass
          obtain ⟨e, grows⟩ := grows_batch drafter programmed slots ne
          exact ⟨⟨e ▸ hs.1, e ▸ hs.2⟩, fun fired => file hs (by rw [show z.2.2.1 = s.2.2.1 from congrArg (·.1) e]) grows (fired.imp_left (·.2))⟩
      · erw [withLinks_refused _ _ _ _ _ allowed] at mass
        obtain rfl := Option.some.inj (pure_mass mass)
        exact ⟨hs, fun fired => fired.resolve_left fun f => allowed f.1⟩)
    (fun s turn ask y hs mass => by
      cases at_ : batchAt s.1 turn with
      | none =>
        erw [withLinks_part_none _ _ _ _ at_] at mass
        obtain rfl := Option.some.inj (pure_mass mass)
        exact ⟨hs, fun fired => fired.resolve_left id⟩
      | some i =>
        erw [run_part _ _ _ _ at_] at mass
        obtain ⟨z, ne, rfl⟩ := map_support mass
        obtain ⟨e, grows⟩ := grows_part drafter programmed slots ne
        refine ⟨⟨e ▸ hs.1, e ▸ hs.2⟩, fun fired => ?_⟩
        obtain ⟨x, mem, old⟩ := fired.resolve_left id
        exact ⟨x, by rwa [show z.2.2.1 = s.2.2.1 from congrArg (·.1) e], grows.ne old⟩) fits (adversary c p) n
  rw [watchedL, World.experiment, World.experiment, tracedExperiment, Twin.run_bind, Twin.run_bind, Twin.run_bind, massA_obind]
  refine (failing_none _ _ _).trans_le (le_trans ?_ (add_le_add (lost_obind _ _).ge ((massA_mapped _ _ _).ge.trans (massA_under W.start _))))
  rw [add_assoc]
  refine add_le_add_right (le_trans (ENNReal.tsum_le_tsum fun y => ?_) ENNReal.tsum_add.le) _
  by_cases zero : (looseL drafter programmed M table slotsOf slots link budget).start.run (some y) = 0
  · exact (mul_eq_zero_of_left zero _).trans_le zero_le
  refine le_trans (mul_le_mul_right ?_ _) (mul_add _ _ _).le
  have hs : inv y.2.2 := by
    obtain ⟨z, ne, rfl⟩ := map_support ((congrFun (congrArg DFunLike.coe (run_then _ _)) _).symm.trans_ne zero)
    replace ne : looseStart programmed M table (some z) ≠ 0 := ne
    rw [loose_start] at ne
    obtain ⟨r, mass, rfl⟩ := map_support ne
    exact ⟨h.started _ (public_mass mass), tiedStart r mass⟩
  refine (if_neg id).trans_le ((steps y.1 y.2.1 _ y.2.2 hs).1.trans (add_le_add_right ?_ _))
  refine le_trans ?_ ((massA_mapped _ _ _).ge.trans (massA_under (W.traced fits _ n _ y.2.2 hs.1) _))
  refine massA_mono _ fun z ne => ?_
  split_ifs with yes no
  · exact le_rfl
  · obtain ⟨x, mem, known⟩ := yes
    have few := count z (by
      rw [tracedExperiment, Twin.run_bind, obind_some]
      exact fun e => mul_ne_zero zero ne (ENNReal.tsum_eq_zero.1 e y))
    refine (no ⟨x, ?_, mem⟩).elim
    simp only [listed, MakerViewsL.pubState, dif_pos few]
    exact few.choose_spec.2 x known
  · exact zero_le
  · exact le_rfl

end loose

/-! ## 3. Hits among the honest views -/

theorem traced_same {I : Interface} {O O' σ : Type} {A : Reader O I σ} {B : Reader O' I σ} {o o'} {inv : σ → Prop} (draw : A.draw = B.draw)
    (query : ∀ s, inv s → ∀ x, A.query o s x = B.query o' s x ∧ ∀ y, (A.query o s x).run (some y) ≠ 0 → inv y.2)
    (batch : ∀ s, inv s → ∀ b, A.batch o s b = B.batch o' s b ∧ ∀ y, (A.batch o s b).run (some y) ≠ 0 → inv y.2)
    (part : ∀ s, inv s → ∀ n a, A.part o s n a = B.part o' s n a ∧ ∀ y, (A.part o s n a).run (some y) ≠ 0 → inv y.2) (scheduler) (adversary : Adversary I) :
    ∀ n view s, inv s → (traced (A.at o) scheduler adversary n view s).run = (traced (B.at o') scheduler adversary n view s).run := by
  induction adversary with
  | stop => exact fun _ _ _ _ => rfl
  | query x next ih => intro n view s hs; simp only [traced, Twin.run_bind, ← (query s hs x).1]; exact obind_congr_mass fun y hy => ih _ n _ _ ((query s hs x).2 y hy)
  | sample b next ih => intro n view s hs; simp only [traced, Twin.run_bind, ← draw]; exact obind_congr_mass fun y _ => ih _ n _ _ hs
  | askPart i a next ih => intro n view s hs; simp only [traced, Twin.run_bind, ← (part s hs i a).1]; exact obind_congr_mass fun y hy => ih _ n _ _ ((part s hs i a).2 y hy)
  | nextBatch next ih =>
    intro n view s hs
    cases n with
    | zero => rfl
    | succ n =>
      simp only [traced]
      cases scheduler view with
      | none => rfl
      | some b => simp only [Option.elim, Twin.run_bind, ← (batch s hs b).1]; exact obind_congr_mass fun y hy => ih _ n _ _ ((batch s hs b).2 y hy)

section plain
variable {bounds : HidingBounds} (V : Lives (protocol := protocol) bounds) (F : FrameL honest LinkFile) (told : Batch T.Mode → PMF (BatchLeak Report)) (budget : LinkBudget)
  (scheduler : ServiceView ((Files (T := T) (Report := Report)).withLinks LinkFile) → Option (Batch (Option T.Mode)))
  (adversary : Commitment → List ProofFiles → Adversary ((Files (T := T) (Report := Report)).withLinks LinkFile)) (n : ℕ)

/-- The run after the start over a family; the first life may be overloaded. -/
def readFrom (ahead : F.Ahead) (z : Commitment × List ProofFiles × F.State) (o : Twin.Family honest) :
    PMF (Option (ServiceView ((Files (T := T) (Report := Report)).withLinks LinkFile) × List VerifiableInference.Served × ℕ × F.State × (ℕ → Log))) :=
  (traced ((F.read V told budget (· = 0) ahead).at o) scheduler (adversary z.1 z.2.1) n { commitment := z.1, published := z.2.1 } ([], 0, z.2.2, fun _ => [])).run

/-- The steps keep a relation to the state after the start. -/
structure Stays (near : F.State → F.State → Prop) : Prop where
  refl : ∀ s, near s s
  query : ∀ s₀ s x, near s₀ s → ∀ z ∈ (F.query s x).support, near s₀ z.2
  batch : ∀ s₀ s b own v, near s₀ s → ∀ z ∈ (F.batch s b own v).support, near s₀ z.2
  part : ∀ s₀ s i a, near s₀ s → ∀ z ∈ (F.part s i a).support, near s₀ z.2
  link : ∀ s₀ ahead s m o, near s₀ s → ∀ z ∈ (F.link ahead s m o).support, near s₀ z.2

variable {F}

theorem readFrom_same {near} (stays : Stays F near) {a a' : F.Ahead} {z} {o : Twin.Family honest}
    (links : ∀ s, near z.2.2 s → ∀ m, 1 ≤ m → m ≤ budget.links → F.link a s m (cutAt (fun _ _ => ∅) (o m)) = F.link a' s m (cutAt (fun _ _ => ∅) (o m))) :
    readFrom V F told budget scheduler adversary n a z o = readFrom V F told budget scheduler adversary n a' z o := by
  have sure {A B C : Type} {p : PMF A} {g : A → B} {f : B → C} {y} (ne : ((OptionT.mk (p.map fun a => some (g a)) : OptionT PMF B) >>= fun b => pure (f b)).run (some y) ≠ 0) :
      ∃ a ∈ p.support, y = f (g a) := by
    obtain ⟨b, hb, rfl⟩ := map_support ((congrFun (congrArg DFunLike.coe (run_then _ _)) _).symm.trans_ne ne)
    obtain ⟨a, mem, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
    exact ⟨a, mem, Option.some.inj e ▸ rfl⟩
  refine traced_same (A := F.read V told budget (· = 0) a) (B := F.read V told budget (· = 0) a') (inv := fun s => near z.2.2 s.2.2.1) rfl (fun s hs x => ⟨rfl, fun y ne => ?_⟩) (fun s hs ⟨move, members⟩ => ?_) (fun s hs i ask => ⟨rfl, fun y ne => ?_⟩) _ _ _ _ _ (stays.refl _)
  · obtain ⟨r, mem, rfl⟩ := sure ne
    exact stays.query _ _ _ hs r mem
  · simp only [FrameL.read, World.withLinks]
    split_ifs with allowed
    · cases move with
      | none =>
        refine ⟨by simp only [FrameL.readLink, links _ hs _ (Nat.le_add_left ..) allowed], fun y ne => ?_⟩
        obtain ⟨r, mem, rfl⟩ := sure ne
        exact stays.link _ _ _ _ _ hs r mem
      | some mode =>
        refine ⟨rfl, fun y ne => ?_⟩
        obtain ⟨b, hb, rfl⟩ := map_support ((congrFun (congrArg DFunLike.coe (run_then _ _)) _).symm.trans_ne ne)
        obtain ⟨own, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
        obtain ⟨v, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
        split_ifs at mem
        · obtain ⟨r, mem', e⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
          exact Option.some.inj e ▸ stays.batch _ _ _ _ _ hs r mem'
        · simp at mem
    · exact ⟨rfl, fun y ne => Option.some.inj (pure_mass ne) ▸ hs⟩
  · simp only [FrameL.read, World.withLinks] at ne
    cases at_ : batchAt s.1 i with
    | none => rw [at_] at ne; exact Option.some.inj (pure_mass ne) ▸ hs
    | some j =>
      rw [at_] at ne
      obtain ⟨r, mem, rfl⟩ := sure ne
      exact stays.part _ _ _ _ hs r mem

variable (F) {X : Type} (law : F.Ahead → PMF (Option X)) (family : F.Ahead → X → Twin.Family honest) (table : F.State → Table) (N : ℕ)

/-- The start, with what is drawn ahead. -/
def startsL : PMF (Option ((F.Ahead × X) × Commitment × List ProofFiles × F.State)) :=
  F.law.bind fun ahead => obind (law ahead) fun x => (F.start ahead (cutAt (fun _ _ => ∅) (family ahead x 0))).map fun z => some ((ahead, x), z)

/-- The mass of the runs over the honest family whose last table meets H. -/
def hitsL (H : F.Ahead × X → Set BitString) : ℝ≥0∞ := massA (startsL F law family) fun y =>
  massA (readFrom V F told budget scheduler adversary n y.1.1 y.2 (family y.1.1 y.1.2)) fun z => if ∃ x ∈ listed N (table z.2.2.2.1), x ∈ H y.1 then 1 else 0

variable {F law family scheduler}

theorem plain_hits {seen ok} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b)
    (under : ∀ ahead x, law ahead (some x) ≠ 0 → ∀ life ≤ budget.links, ∀ b, ok b → ∀ tosses, Under (seen ahead x life b tosses) (V.online told life (family ahead x life) b tosses))
    {most : ℕ} (few : n ≤ most) (H : F.Ahead × X → Set BitString) :
    massA (tracedExperiment (F.plain budget law family seen) scheduler adversary n).run (fun z => if ∃ x ∈ listed N (table z.2.2.2.2), x ∈ H z.2.2.1 then 1 else 0) ≤
      hitsL V F told budget scheduler adversary n law family table N H + budget.links * overload (protocol honest.first).model.copies bounds.serves (min most budget.batches) := by
  rw [tracedExperiment, Twin.run_bind, massA_obind, hitsL, startsL, massA_bind, ← avg_add_const]
  refine (massA_then _ _ _).trans_le ((massA_bind _ _ _).trans_le (avg_mono _ fun ahead _ => ?_))
  rw [massA_obind, massA_obind]
  refine le_trans (massA_mono _ (g := fun x => massA ((F.start ahead (cutAt (fun _ _ => ∅) (family ahead x 0))).map fun z => some ((ahead, x), z)) (fun y =>
    massA (readFrom V F told budget scheduler adversary n y.1.1 y.2 (family y.1.1 y.1.2)) fun z => if ∃ x ∈ listed N (table z.2.2.2.1), x ∈ H y.1 then 1 else 0) +
      budget.links * overload (protocol honest.first).model.copies bounds.serves (min most budget.batches)) fun x mass => sure_le (F.start ahead _) _ (fun z => ((ahead, x), z)) fun z => ?_) ?_
  · refine le_trans (plain_stepsL V F told budget (· = 0) fits (under ahead x mass) (f := fun _ a s => if ∃ x ∈ listed N (table s), x ∈ H a then 1 else 0) (fun _ _ _ => by split_ifs <;> simp) _ n _ [] 0 z.2.2
      (fun _ => []) few rfl (Nat.zero_le _) (fun _ _ => rfl) nofun) (add_le_add_right (le_of_eq ?_) _)
    rw [still, if_pos (show ([] : List VerifiableInference.Served).count .link = 0 from rfl), zero_add, crowd_zero]
    rfl
  · simp only [massA, mul_add, ENNReal.tsum_add]
    refine add_le_add_right ?_ _
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' (le_self_add.trans (tsum_some _).le)

theorem hits_split (H : F.Ahead × X → Set BitString) (part : ℕ → F.Ahead × X → Set BitString) (s : Finset ℕ) (cover : ∀ a, ∀ x ∈ H a, ∃ m ∈ s, x ∈ part m a) :
    hitsL V F told budget scheduler adversary n law family table N H ≤ ∑ m ∈ s, hitsL V F told budget scheduler adversary n law family table N (part m) := by
  have sums {α : Type} (p : PMF (Option α)) (f : ℕ → α → ℝ≥0∞) : massA p (fun a => ∑ m ∈ s, f m a) = ∑ m ∈ s, massA p (f m) := by
    simp only [massA, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  unfold hitsL
  rw [← sums]
  refine massA_mono _ fun y _ => ?_
  rw [← sums]
  refine massA_mono _ fun z _ => ?_
  split_ifs with hit
  · obtain ⟨x, mem, inside⟩ := hit
    obtain ⟨m, hm, here⟩ := cover _ x inside
    exact le_trans (if_pos ⟨x, mem, here⟩).ge (Finset.single_le_sum (f := fun m => if ∃ x ∈ listed N (table z.2.2.2.1), x ∈ part m y.1 then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hm)
  · exact zero_le

/-- **Hits that a guess from w bounds**, if w fixes the start, the family in full and the links' steps. -/
theorem hits_fibre {near} (stays : Stays F near) (H : F.Ahead × X → Set BitString) {W : Type} (w : (F.Ahead × X) × Commitment × List ProofFiles × F.State → W)
    (fibre : ∀ y y', startsL F law family (some y) ≠ 0 → startsL F law family (some y') ≠ 0 → w y = w y' → y.2 = y'.2 ∧ family y.1.1 y.1.2 = family y'.1.1 y'.1.2 ∧
      ∀ s, near y.2.2.2 s → ∀ m, 1 ≤ m → m ≤ budget.links → F.link y.1.1 s m (cutAt (fun _ _ => ∅) (family y.1.1 y.1.2 m)) = F.link y'.1.1 s m (cutAt (fun _ _ => ∅) (family y.1.1 y.1.2 m)))
    {ε : ℝ≥0∞} (guess : ∀ g : W → BitString, ∑' y, startsL F law family (some y) * (if g (w y) ∈ H y.1 then 1 else 0) ≤ ε) :
    hitsL V F told budget scheduler adversary n law family table N H ≤ N * ε :=
  fibre_guess _ w (fun y => H y.1) (fun y => readFrom V F told budget scheduler adversary n y.1.1 y.2 (family y.1.1 y.1.2)) (fun y y' a b e => by
    obtain ⟨same, same', links⟩ := fibre y y' a b e
    rw [← same, ← same']
    exact readFrom_same V told budget scheduler adversary n stays links) (fun z => table z.2.2.2.1) N guess

variable {later : LinkStrategies protocol Secrets Tape} {leak admits} {hides : honest.Hides leak admits bounds} {opens : ℕ} (linked : honest.HidesLinks later hides budget.links opens)
  {secrets : Secrets} {string : List Bytes}

variable (F secrets string) in
/-- The start alone. -/
def startsZero : PMF (Option ((F.Ahead × T.Randomness) × Commitment × List ProofFiles × F.State)) :=
  F.law.bind fun ahead => obind (keptLaw (lawOf honest.sample) (honest.KeptOffline honest.first secrets string (F.coins ahead 0)) id) fun r =>
    (F.start ahead (cutAt (fun _ _ => ∅) (honest.offline honest.first secrets string (F.coins ahead 0) r))).map fun z => some ((ahead, r), z)

include linked in
/-- **Hits on what the setup hides**: the links are replaced by their laws, so w need only fix the start, the setup's proofs in full, the coins and the links' steps. -/
theorem hits_setup (starts : honest.Starts secrets string) (same : ∀ ahead m i, (F.coins ahead m i).root = (F.coins ahead 0 i).root ∧ (F.coins ahead m i).point = (F.coins ahead 0 i).point)
    {near} (stays : Stays F near) (H : F.Ahead × T.Randomness → Set BitString) {W : Type} (w : (F.Ahead × T.Randomness) × Commitment × List ProofFiles × F.State → W)
    (fibre : ∀ y y', startsZero F secrets string (some y) ≠ 0 → startsZero F secrets string (some y') ≠ 0 → w y = w y' → y.2 = y'.2 ∧ F.coins y.1.1 = F.coins y'.1.1 ∧
      honest.offline honest.first secrets string (F.coins y.1.1 0) y.1.2 = honest.offline honest.first secrets string (F.coins y'.1.1 0) y'.1.2 ∧
      ∀ s, near y.2.2.2 s → ∀ m, 1 ≤ m → m ≤ budget.links → ∀ o, F.link y.1.1 s m o = F.link y'.1.1 s m o)
    {ε : ℝ≥0∞} (guess : ∀ g : W → BitString, ∑' y, startsZero F secrets string (some y) * (if g (w y) ∈ H y.1 then 1 else 0) ≤ ε) :
    hitsL V F told budget scheduler adversary n (fun ahead => keptLaw (aheadLaw honest later budget.links) (KeptAll honest later budget.links secrets string (F.coins ahead)) id)
      (fun ahead => familyOf honest later budget.links secrets string (F.coins ahead)) table N (fun a => H (a.1, a.2.1)) ≤ N * ε := by
  let setup (ahead : F.Ahead) (r : T.Randomness) := honest.offline honest.first secrets string (F.coins ahead 0) r
  let ideal (ahead : F.Ahead) (r : T.Randomness) := drawsBy (fun m => linked.law m string (F.coins ahead m) (knownTo linked string (F.coins ahead) m (setup ahead r))) (List.range' 1 budget.links)
  refine le_trans ?_ (fibre_guess (fun y => startsZero F secrets string (some y)) w (fun y => H y.1)
    (fun y => (ideal y.1.1 y.1.2).bind fun τ => readFrom V F told budget scheduler adversary n y.1.1 y.2 (Function.update τ 0 (setup y.1.1 y.1.2))) (fun y y' a b e => ?_)
    (fun z => table z.2.2.2.1) N guess)
  swap
  · obtain ⟨e₁, e₂, e₃, links⟩ := fibre y y' a b e
    have e₃ : setup y.1.1 y.1.2 = setup y'.1.1 y'.1.2 := e₃
    simp only [ideal, ← e₁, ← e₂, ← e₃]
    exact congrArg _ (funext fun τ => readFrom_same V told budget scheduler adversary n stays fun s hs m one le => links s hs m one le _)
  refine (massA_bind _ _ _).trans_le (le_trans (avg_mono _ fun ahead _ => ?_) (massA_bind _ _ _).ge)
  rw [massA_obind, massA_obind, massA, massA, keptLaw_sum, keptLaw_sum]
  refine (avg_bind _ _ _).trans_le (avg_mono _ fun r drawn => ?_)
  rw [avg_map]
  split_ifs with kept
  swap
  · exact avg_le _ fun σ _ => (if_neg fun both => kept both.1).le
  simp only [id, massA_sure, familyOf, Function.update_self]
  refine le_trans (le_of_eq (?_ : _ = avg (F.start ahead (cutAt (fun _ _ => ∅) (setup ahead r))) fun z => avg (draws (lawOf later.draw) (List.range' 1 budget.links)) fun σ =>
    if KeptAll honest later budget.links secrets string (F.coins ahead) (r, σ) then massA (readFrom V F told budget scheduler adversary n ahead z
      (familyOf honest later budget.links secrets string (F.coins ahead) (r, σ))) (fun t => if ∃ x ∈ listed N (table t.2.2.2.1), x ∈ H (ahead, r) then 1 else 0) else 0)) (avg_mono _ fun z _ => ?_)
  · simp only [avg, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun σ => ?_
    split_ifs
    · rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun z => mul_left_comm ..
    · simp
  · have reads := (read_localL V F told budget (· = 0) (fun read => read) (fun _ _ _ _ => subset_rfl) (fun _ _ le => le) ahead).traced (scheduler := scheduler) (fun _ _ _ => trivial)
      (adversary z.1 z.2.1) n { commitment := z.1, published := z.2.1 } ([], 0, z.2.2, fun _ => []) fun _ _ => ⟨nofun, fun _ => Nat.zero_le _⟩
    have swap := exchange_traces (p := keptLaw (draws (lawOf later.draw) (List.range' 1 budget.links)) (fun σ => KeptAll honest later budget.links secrets string (F.coins ahead) (r, σ))
        fun σ => familyOf honest later budget.links secrets string (F.coins ahead) (r, σ)) (q := (ideal ahead r).map (Function.update · 0 (setup ahead r)))
      (F := readFrom V F told budget scheduler adversary n ahead z) _ _ (fun o t ne => (reads.2 o t ne).1) reads.1 fun t within g respects => by
        rw [keptLaw_sum]
        refine le_trans (le_trans (avg_mono _ fun σ _ => le_of_eq ?_) (family_sum (lawOf later.draw)
          (fun m fresh => (honest.afterLink later m fresh).KeptOffline honest.first secrets string (F.coins ahead m) r)
          (fun m fresh => (honest.afterLink later m fresh).offline honest.first secrets string (F.coins ahead m) r) _ (fun m => cutAt (readBy (t.2.2.2.2 m))) _ List.nodup_range'
          (fun m mem => linked.link m (by have := List.mem_range'_1.1 mem; exact ⟨this.1, by omega⟩) secrets string (F.coins ahead 0) (F.coins ahead m) r _ ⟨starts, drawn, kept, same ahead m⟩
            fun i copy => ?_) (fun τ => g (Function.update τ 0 (setup ahead r))) fun a a' e => respects _ _ fun life => ?_)) (avg_map _ _ _).ge
        · simp only [KeptAll, kept, true_and]
          rfl
        · have w := within m (by have := List.mem_range'_1.1 mem; omega)
          refine (readBy_card _ (fun e mem => (w.1 e mem).2) i copy).trans ?_
          split_ifs with zero
          · rw [List.countP_eq_zero.2 fun entry mem => by simpa [zero] using (w.1 entry mem).1]
            exact le_rfl
          · exact Nat.mul_le_mul_left _ (w.2 copy)
        · by_cases zero : life = 0
          · subst zero; simp
          · simpa [zero] using e life
    have := massA_under swap fun t => if ∃ x ∈ listed N (table t.2.2.2.1), x ∈ H (ahead, r) then 1 else 0
    rwa [massA_obind, massA, keptLaw_sum, PMF.bind_map] at this

end plain

end FlashProve.Compiler.Twin2
