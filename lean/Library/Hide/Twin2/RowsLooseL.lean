-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RowsLooseL.lean: the loose world with links under the test on rows, over letters: what is kept is a function of a ghost fixed at the start and of public data that links change.
About definitions, not programs.
-/
import Hide.Twin2.RowsLoose
import Hide.Twin2.StopL
import Hide.Twin2.LooseL
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin
local notation "Alg" => DeterministicOracleAlgorithm
variable {α LinkFile Mode Published Outcome Verdict Report G C K Note : Type} {verdictOf : Report → Option Verdict}

theorem Stable.tsum {J : Type} {w : J → G → ℝ≥0∞} {res : G → PMF G} (h : ∀ j, Stable (w j) res) : Stable (fun g => ∑' j, w j g) res := fun f => by
  simp only [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, tsum_congr fun j => h j f, ENNReal.tsum_comm]

/-- Near, with a relation on the hidden entries. -/
def NearBy (R : Entries → Entries → Prop) (o o' : Option (Alg (Filed α))) : Prop := o = none ∧ o' = none ∨ ∃ (X : Type) (pre : Alg X) (F F' : X → Filed α),
  o = some (pre.bind fun x => .done (F x)) ∧ o' = some (pre.bind fun x => .done (F' x)) ∧
    ∀ x, (F x).result = (F' x).result ∧ R (F x).shut (F' x).shut ∧ ∀ e, e ∈ (F x).now ++ (F x).again ↔ e ∈ (F' x).now ++ (F' x).again

theorem NearBy.file {β : Type} {R} {o o' : Option (Alg (Filed α))} (h : NearBy R o o') (t : Table) (k : α → Table → Entries → List BitString → β) (hk : ∀ a t s s' q, R s s' → k a t s q = k a t s' q) :
    (fileB t (PMF.pure o)).map (Option.map fun r => k r.1.result (add r.2.1 (r.1.now ++ r.1.again)) r.1.shut r.2.2) =
      (fileB t (PMF.pure o')).map (Option.map fun r => k r.1.result (add r.2.1 (r.1.now ++ r.1.again)) r.1.shut r.2.2) := by
  obtain ⟨rfl, rfl⟩ | ⟨X, pre, F, F', rfl, rfl, h⟩ := h
  · rfl
  simp only [fileB, fileO, obind, PMF.pure_bind, Option.elim, runL_done, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  obtain ⟨a, b, c⟩ := h r.1
  have f : Functional ((F r.1).now ++ (F r.1).again) ↔ Functional ((F' r.1).now ++ (F' r.1).again) := by simp only [Functional, c]
  simp only [Function.comp, Option.bind_some, f]
  split_ifs with z
  · simp only [Option.map_some, a, hk _ _ _ _ _ b, add_same (f.2 z) c]
  · rfl

variable (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (programmed : BitString → Prop) (maker : MakerI Mode Published Outcome Report) (table : Table)
  (slotsOf : Mode → ℕ) (slots : ℕ) (link : maker.Kept → ℕ → FileLaw (LinkFile × maker.Kept)) (budget : LinkBudget) (cls : maker.Kept × Entries → BitString → Prop)

/-- One kind of file over the ghost, with its note. -/
structure Files (good : C → List Note → G → Prop) (shown : List Note → K → Prop) (res : K → G → PMF G) (rows : List Note → G → Set BitString) (row : G → BitString → Prop) (B : Type) (A : Type) (R : Entries → Entries → Prop) where
  Ω : B → Type
  D : G → C → ∀ b, PMF (Ω b)
  h : G → C → ∀ b, Ω b → Option (Alg (Filed A))
  note : G → C → ∀ b, Ω b → Note
  keeps : ∀ g g' c κ b l, good c l g → ¬ shown l κ → res κ g g' ≠ 0 → D g' c b = D g c b ∧ ∀ d, note g' c b d = note g c b d ∧ (¬ shown (l ++ [note g c b d]) κ → NearBy R (h g' c b d) (h g c b d))
  shows : ∀ g c b d program t r l, good c l g → h g c b d = some program → r ∈ (runL program t).support →
    (∀ x ∈ rows (l ++ [note g c b d]) g, x ∈ rows l g ∨ ∃ e ∈ r.1.now ++ r.1.again, e.1 = x) ∧ ∀ x ∈ r.2.2, ¬ row g x

structure NotedL (G C K Note : Type) (ε : ℝ≥0∞) where
  f : G → C → maker.Kept
  s : PMF (Option (Commitment × Published × (PubL Outcome Report × C × List Note) × G))
  good : C → List Note → G → Prop
  shown : List Note → K → Prop
  res : K → G → PMF G
  rows : List Note → G → Set BitString
  row : G → BitString → Prop
  drafts : Files good shown res rows row (Batch Mode) (Draft Outcome × Told Report) Eq
  links : Files good shown res rows row (Set.Icc 1 budget.links) (LinkFile × C) fun _ _ => True
  start : (looseStart programmed maker table).map (Option.map fun y => (y.1, y.2.1, y.2.2.1.erase, y.2.2.2.1)) = s.map (Option.map fun y => (y.1, y.2.1, y.2.2.1.1.erase, f y.2.2.2 y.2.2.1.2.1))
  started : ∀ c u p, Unread shown res p.2.2 (fun g => s (some (c, u, p, g))) ∧ ∀ g, s (some (c, u, p, g)) ≠ 0 → good p.2.1 p.2.2 g ∧ ∀ x ∈ rows p.2.2 g, p.1.table x ≠ none
  draft : ∀ g c b, maker.draft (f g c) b = (drafts.D g c b).map (drafts.h g c b)
  link : ∀ g c (n : Set.Icc 1 budget.links), link (f g c) n = mapFile (fun y => (y.1, f g y.2)) ((links.D g c n).map (links.h g c n))
  linked : ∀ g c l n d program t r, good c l g → links.h g c n d = some program → r ∈ (runL program t).support → good r.1.result.2 (l ++ [links.note g c n d]) g
  grows : ∀ c l n g, good c l g → good c (l ++ [n]) g
  mono : ∀ l n κ, shown l κ → shown (l ++ [n]) κ
  isRow : ∀ g c es x, cls (f g c, es) x → row g x
  hit : ∀ c l m x, (∀ g, m g ≠ 0 → good c l g) → Unread shown res l m → ∑' g, m g * {g | row g x ∧ x ∉ rows l g}.indicator 1 g ≤ ε * ∑' g, m g

section files
variable {good : C → List Note → G → Prop} {shown : List Note → K → Prop} {res : K → G → PMF G} {rows : List Note → G → Set BitString} {row : G → BitString → Prop} {B A Z : Type} {Rel : Entries → Entries → Prop} (F : Files good shown res rows row B A Rel)

/-- A file's step: k makes what is shown and the state of result, table, hidden entries and questions. -/
def Files.step (g : G) (c : C) (l : List Note) (t : Table) (b : B) (k : A → Table → Entries → List BitString → Z × PubL Outcome Report × C) : PMF (Option (Z × PubL Outcome Report × C × List Note)) :=
  (F.D g c b).bind fun d => (fileB t (PMF.pure (F.h g c b d))).map (Option.map fun r =>
    let z := k r.1.result (add r.2.1 (r.1.now ++ r.1.again)) r.1.shut r.2.2; (z.1, z.2.1, z.2.2, l ++ [F.note g c b d]))

theorem Files.mass {g c l t b} {k : A → Table → Entries → List BitString → Z × PubL Outcome Report × C} {z} (h : F.step g c l t b k (some z) ≠ 0) : ∃ d program, ∃ r ∈ (runL program t).support,
    F.h g c b d = some program ∧ let y := k r.1.result (add r.2.1 (r.1.now ++ r.1.again)) r.1.shut r.2.2; z = (y.1, y.2.1, y.2.2, l ++ [F.note g c b d]) := by
  obtain ⟨d, -, m⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨r, m₁, rfl⟩ := map_support m
  obtain ⟨program, a, m₃⟩ := fileB_mass m₁
  exact ⟨d, program, r, m₃, (pure_mass a).symm, rfl⟩

theorem Files.next (mono : ∀ l n κ, shown l κ → shown (l ++ [n]) κ) {m c l t b} {k : A → Table → Entries → List BitString → Z × PubL Outcome Report × C} (un : Unread shown res l m)
    (i : ∀ g, m g ≠ 0 → good c l g ∧ ∀ x ∈ rows l g, t x ≠ none) (grow : ∀ a u s q y, u y ≠ none → (k a u s q).2.1.table y ≠ none)
    (hk : ∀ a t s s' q, Rel s s' → k a t s q = k a t s' q) (z) :
    Unread shown res z.2.2.2 (fun g => m g * F.step g c l t b k (some z)) ∧ ∀ g, m g * F.step g c l t b k (some z) ≠ 0 → ∀ x ∈ rows z.2.2.2 g, z.2.1.table x ≠ none := by
  refine ⟨fun κ no => ?_, fun g nz y r => ?_⟩
  · by_cases e : ∃ n, z.2.2.2 = l ++ [n]
    · obtain ⟨n, e⟩ := e
      refine Stable.mul' (un κ fun s => no (e ▸ mono _ n κ s)) fun g g' nz rz => ?_
      obtain ⟨a, w⟩ := F.keeps g g' c κ b l (i g nz).1 (fun s => no (e ▸ mono _ n κ s)) rz
      simp only [Files.step, a, PMF.bind_apply, (w _).1]
      refine tsum_congr fun d => congrArg _ ?_
      by_cases q : F.note g c b d = n
      · exact congrFun (congrArg DFunLike.coe (((w d).2 (q ▸ e ▸ no)).file t (fun x t s a => let z := k x t s a; (z.1, z.2.1, z.2.2, l ++ [F.note g c b d])) fun a t s s' q r => by rw [hk a t s s' q r])) (some z)
      · have : ∀ o, ((fileB t (PMF.pure o)).map (Option.map fun r => let z := k r.1.result (add r.2.1 (r.1.now ++ r.1.again)) r.1.shut r.2.2
            (z.1, z.2.1, z.2.2, l ++ [F.note g c b d]))) (some z) = 0 := fun o => by_contra fun nz => by obtain ⟨_, -, rfl⟩ := map_support nz; exact q (by simpa using e)
        rw [this, this]
    · have : ∀ g, F.step g c l t b k (some z) = 0 := fun g => by_contra fun nz => by obtain ⟨d, _, _, -, -, q⟩ := F.mass nz; exact e ⟨_, congrArg (·.2.2.2) q⟩
      exact fun _ => by simp [this]
  · obtain ⟨d, program, x, u, w, rfl⟩ := F.mass (right_ne_zero_of_mul nz)
    have i := i g (left_ne_zero_of_mul nz)
    exact grow _ _ _ _ _ (add_keeps (((F.shows g c b d program _ x l i.1 w u).1 y r).imp_left fun a => runL_keeps _ _ x u (i.2 y a)))
end files

variable {programmed maker table link budget cls} {ε : ℝ≥0∞} (R : NotedL programmed maker table link budget cls G C K Note ε)

def batchK (p : PubL Outcome Report × C × List Note) (b : Batch Mode) (a : Draft Outcome × Told Report) (t : Table) (s : Entries) (q : List BitString) :
    Shown (proofsOnly Mode Published Report) × PubL Outcome Report × C :=
  let z := afterFile (Published := Published) drafter programmed slotsOf p.1 ((), []) b (⟨a, [], s, []⟩, t, q); (z.1, z.2.erase, p.2.1)

def NotedL.steps : Steps (proofsOnly Mode Published Report) (PubL Outcome Report × C × List Note) G where
  query g p x := ((looseSteps drafter programmed maker slotsOf slots).query (R.f g p.2.1, []) p.1 x).map (Option.map fun z => (z.1, z.2, p.2))
  batch g p b := R.drafts.step g p.2.1 p.2.2 p.1.table b (batchK (programmed := programmed) drafter slotsOf p b)
  part g p n a := ((looseSteps drafter programmed maker slotsOf slots).part (R.f g p.2.1, []) p.1 n a).map (Option.map fun z => (z.1, z.2, p.2))

def NotedL.linkStep (g : G) (p : PubL Outcome Report × C × List Note) (n : ℕ) : PMF (Option (LinkFile × PubL Outcome Report × C × List Note)) :=
  if h : n ∈ Set.Icc 1 budget.links then R.links.step g p.2.1 p.2.2 p.1.table ⟨n, h⟩ fun a t _ q => (a.1, ⟨t, p.1.later, p.1.drafts, p.1.reports, q, [], False⟩, a.2) else PMF.pure none

def NotedL.hits (p : PubL Outcome Report) (x : BitString) : Set G := {g | p.table x = none ∧ R.row g x}

def NotedL.tested : Steps (proofsOnly Mode Published Report) (PubL Outcome Report × C × List Note) G where
  query g p x := if g ∈ R.hits p.1 x then PMF.pure none else (R.steps drafter slotsOf slots).query g p x
  batch := (R.steps drafter slotsOf slots).batch
  part := (R.steps drafter slotsOf slots).part

def NotedL.Inv (p : PubL Outcome Report × C × List Note) (m : G → ℝ≥0∞) : Prop := Unread R.shown R.res p.2.2 m ∧ ∀ g, m g ≠ 0 → R.good p.2.1 p.2.2 g ∧ ∀ x ∈ R.rows p.2.2 g, p.1.table x ≠ none

theorem NotedL.still {Z : Type} {p m} (i : R.Inv p m) {k : G → PMF (Option (Z × PubL Outcome Report))} (same : ∀ g g', k g' = k g) (grow : ∀ g z y, k g (some z) ≠ 0 → p.1.table y ≠ none → z.2.table y ≠ none) (z) :
    R.Inv z.2 fun g => m g * ((k g).map (Option.map fun z => (z.1, z.2, p.2))) (some z) := by
  by_cases e : z.2.2 = p.2
  · refine ⟨fun κ un => (i.1 κ (e ▸ un)).mul fun g g' _ => by simp only [same g g'], fun g nz => ⟨e ▸ (i.2 g (left_ne_zero_of_mul nz)).1, fun y r => ?_⟩⟩
    obtain ⟨a, u, rfl⟩ := map_support (right_ne_zero_of_mul nz)
    exact grow g a y u ((i.2 g (left_ne_zero_of_mul nz)).2 y r)
  · have : ∀ g, ((k g).map (Option.map fun z => (z.1, z.2, p.2))) (some z) = 0 := fun g => by_contra fun nz => by obtain ⟨_, -, rfl⟩ := map_support nz; exact e rfl
    exact ⟨fun _ _ _ => by simp [this], fun g nz => absurd (by simp [this]) nz⟩

theorem NotedL.stops : Stops (R.tested drafter slotsOf slots) (R.steps drafter slotsOf slots) R.Inv (fun _ => True) ε 0 0 where
  scale p m c i := ⟨i.1.scale c, fun g z => i.2 g (left_ne_zero_of_mul z)⟩
  query p m x i := More.of_hit (Inv := R.Inv) (E := R.hits p.1 x) (k₀ := fun g => (R.steps drafter slotsOf slots).query g p x) (le_trans (ENNReal.tsum_le_tsum fun g => by
      by_cases z : m g = 0
      · simp [z]
      · exact mul_le_mul' le_rfl (Set.indicator_apply_le' (fun (a : _ ∧ _) => (Set.indicator_of_mem (by exact ⟨a.2, fun r => (i.2 g z).2 x r a.1⟩) (1 : G → ℝ≥0∞)).ge) fun _ => zero_le))
      (R.hit p.2.1 p.2.2 m x (fun g z => (i.2 g z).1) i.1)) (R.still i (k := fun g => (looseSteps drafter programmed maker slotsOf slots).query (R.f g p.2.1, []) p.1 x) (fun _ _ => rfl) fun g z y u k => by
        obtain ⟨b, w, q⟩ := (PMF.mem_support_map_iff ..).1 u; cases q; exact answer_keeps w k)
  part p m n a i := More.same (k₀ := fun g => (R.steps drafter slotsOf slots).part g p n a) (R.still i (k := fun g => (looseSteps drafter programmed maker slotsOf slots).part (R.f g p.2.1, []) p.1 n a) (fun _ _ => loose_part drafter slotsOf slots _ _ p.1 p.1 rfl n a) fun _ _ _ u k =>
    loose_part_keeps drafter slotsOf slots u k)
  batch p m b _ i := More.same (k₀ := fun g => (R.steps drafter slotsOf slots).batch g p b) fun z => by
    have := R.drafts.next R.mono (b := b) i.1 i.2 (k := batchK (programmed := programmed) drafter slotsOf p b)
      (fun a u s q y h => by dsimp only [batchK, afterFile, PubL.erase]; rw [programAll_eq]; exact add_keeps (.inl h)) (fun _ _ _ _ _ e => e ▸ rfl) z
    refine ⟨this.1, fun g nz => ⟨?_, this.2 g nz⟩⟩
    obtain ⟨_, _, _, -, -, e⟩ := R.drafts.mass (k := batchK (programmed := programmed) drafter slotsOf p b) (right_ne_zero_of_mul nz)
    exact (congrArg (fun y => R.good y.2.2.1 y.2.2.2 g) e).mpr (R.grows _ _ _ _ (i.2 g (left_ne_zero_of_mul nz)).1)

theorem NotedL.images (s : PubL Outcome Report × maker.Kept × Entries) (t : (PubL Outcome Report × C × List Note) × G) (e : (s.1.erase, s.2.1) = (t.1.1.erase, R.f t.2 t.1.2.1)) : (∀ x,
      ((looseI drafter programmed maker table slotsOf slots).query s x).run.map (Option.map fun y => (y.1, y.2.1.erase, y.2.2.1)) =
        (((R.steps drafter slotsOf slots).world R.s).query t x).run.map (Option.map fun y => (y.1, y.2.1.1.erase, R.f y.2.2 y.2.1.2.1))) ∧ (∀ x,
      ((looseI drafter programmed maker table slotsOf slots).batch s x).run.map (Option.map fun y => (y.1, y.2.1.erase, y.2.2.1)) =
        (((R.steps drafter slotsOf slots).world R.s).batch t x).run.map (Option.map fun y => (y.1, y.2.1.1.erase, R.f y.2.2 y.2.1.2.1))) ∧ (∀ n x,
      ((looseI drafter programmed maker table slotsOf slots).part s n x).run.map (Option.map fun y => (y.1, y.2.1.erase, y.2.2.1)) =
        (((R.steps drafter slotsOf slots).world R.s).part t n x).run.map (Option.map fun y => (y.1, y.2.1.1.erase, R.f y.2.2 y.2.1.2.1))) ∧ ∀ n, 1 ≤ n → n ≤ budget.links →
      (looseLink drafter programmed maker table slotsOf slots link s n).run.map (Option.map fun y => (y.1, y.2.1.erase, y.2.2.1)) =
        (ghostLink (R.steps drafter slotsOf slots) R.s R.linkStep t n).run.map (Option.map fun y => (y.1, y.2.1.1.erase, R.f y.2.2 y.2.1.2.1)) := by
  obtain ⟨⟨u, l, d, r, a₁, _, _⟩, k, es⟩ := s
  obtain ⟨⟨⟨u', l', d', r', a₀, o₀, m₀⟩, c, ns⟩, g⟩ := t
  obtain ⟨e, rfl⟩ := Prod.mk.inj e
  cases e
  refine ⟨fun x => ?_, fun b => ?_, fun n a => ?_, fun n one le => ?_⟩
  · show PMF.map _ (PMF.map _ (PMF.map _ _)) = PMF.map _ (PMF.map _ (PMF.map _ (PMF.map _ _)))
    simp only [PMF.map_comp]; rfl
  · show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ (PMF.bind _ _))
    simp only [loose_batch, R.draft, fileB, fileO, obind, PMF.bind_map, PMF.map_bind, PMF.pure_bind, PMF.map_comp]
    refine congrArg _ (funext fun d => congrArg (PMF.map · _) (funext fun o => ?_))
    cases o with
    | none => rfl
    | some r => simp only [Function.comp, Option.bind_some]; split_ifs <;> rfl
  · show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ (PMF.map _ _))
    dsimp only
    rw [loose_part drafter slotsOf slots (R.f g c, es) (R.f g c, []) _ ⟨u, l, d, r, a₁, o₀, m₀⟩ (by rfl)]
    simp only [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)
  · show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ (dite _ _ _))
    rw [dif_pos ⟨one, le⟩, R.link g c ⟨n, one, le⟩]
    simp only [Files.step, mapFile, fileB, fileO, obind, PMF.bind_map, PMF.map_bind, PMF.pure_bind, PMF.map_comp]
    refine congrArg _ (funext fun d => ?_)
    simp only [Function.comp]
    cases R.links.h g c ⟨n, one, le⟩ d with
    | none => simp only [Option.map_none, Option.elim, PMF.pure_map]; rfl
    | some program =>
      simp only [Option.map_some, Option.elim, runL_done, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun r => ?_)
      simp only [Function.comp, Option.bind_some]; split_ifs <;> rfl

include R in
/-- **The test on rows costs ε a question, with links.** -/
theorem NotedL.bound (scheduler) {adversary : Commitment → Published → Adversary ((proofsOnly Mode Published Report).withLinks LinkFile)} {q n : ℕ} (bounded : ∀ c u, (adversary c u).Bounded q n 0) (b : ℕ) :
    ((watchedL drafter programmed maker table slotsOf slots link budget (firstW cls)).experiment scheduler adversary b).run none ≤
      ((looseL drafter programmed maker table slotsOf slots link budget).experiment scheduler adversary b).run none + q * ε := by
  have im := R.images drafter slotsOf slots
  have down : Less ((R.steps drafter slotsOf slots).world R.s) (looseI drafter programmed maker table slotsOf slots) (fun t => (t.1.1.erase, R.f t.2 t.1.2.1)) (fun s => (s.1.erase, s.2.1))
      (fun t s => (t.1.1.erase, R.f t.2 t.1.2.1) = (s.1.erase, s.2.1)) fun _ => True :=
    ⟨le_of_eq_underA R.start, fun _ _ _ _ e => e, fun _ => .refl _, fun t s e x => le_of_eq_underA ((im s t e.symm).1 x), fun _ _ _ _ _ _ _ _ e => e, fun t s e x _ => le_of_eq_underA ((im s t e.symm).2.1 x),
      fun _ _ _ _ _ _ _ _ _ e => e, fun t s e n x => le_of_eq_underA ((im s t e.symm).2.2.1 n x), fun _ _ _ _ _ _ _ _ _ e => e⟩
  have stay : ∀ {Z : Type} {t : (PubL Outcome Report × C × List Note) × G} {k : PMF (Option (Z × PubL Outcome Report))} {y}, ((k.map (Option.map fun z => (z.1, z.2, t.1.2))).map (Option.map fun z => (z.1, z.2, t.2))) (some y) ≠ 0 →
      R.good t.1.2.1 t.1.2.2 t.2 → R.good y.2.1.2.1 y.2.1.2.2 y.2.2 := fun m g => by obtain ⟨_, m', rfl⟩ := map_support m; obtain ⟨_, -, rfl⟩ := map_support m'; exact g
  have up : Less (World.tested _ ((firstW cls).test (looseI drafter programmed maker table slotsOf slots))) ((R.tested drafter slotsOf slots).world R.s) (fun s => (s.1.erase, s.2.1)) (fun t => (t.1.1.erase, R.f t.2 t.1.2.1))
      (fun s t => (s.1.erase, s.2.1) = (t.1.1.erase, R.f t.2 t.1.2.1) ∧ R.good t.1.2.1 t.1.2.2 t.2) fun _ => True := by
    refine ⟨UnderA.trans (le_of_eq_underA R.start.symm) (le_of_eq_underA (congrArg (PMF.map _) (failing_never fun _ _ => id).symm)), fun _ y _ m e => ⟨e, ((R.started y.1 y.2.1 y.2.2.1).2 _ m).1⟩, fun _ => .refl _,
      fun s t e x => ?_, fun _ t e x _ y _ m e' => ⟨e', ?_⟩, fun s t e b _ => ?_, fun _ t e b _ _ y _ m e' => ⟨e', ?_⟩, fun s t e n x => ?_, fun _ _ e _ _ _ _ _ m e' => ⟨e', stay m e.2⟩⟩
    · show UnderA (PMF.map _ (PMF.map _ (ite _ _ _))) (PMF.map _ (failing _ _))
      split_ifs with hit
      · simp only [PMF.pure_map]; exact UnderA.abort _
      · refine UnderA.trans (le_of_eq_underA ((im s t e.1).1 x).symm) (le_of_eq_underA (congrArg (PMF.map _) (failing_never fun a m ⟨y, u, _, w⟩ => hit ?_).symm))
        obtain ⟨z, m', rfl⟩ := map_support m
        obtain ⟨r, -, c⟩ := (PMF.mem_support_map_iff ..).1 m'
        cases c
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj e.1
        dsimp only at u
        split_ifs at u with c
        · exact ⟨congrArg (·.table x) e₁ ▸ c, R.isRow _ _ s.2.2 _ (List.mem_singleton.1 u ▸ (congrArg (fun k => cls (k, s.2.2) y) e₂).mp w)⟩
        · cases u
    · replace m : (PMF.map _ (ite _ _ _) : PMF (Option _)) (some y) ≠ 0 := m
      split_ifs at m
      · simp [PMF.pure_map] at m
      · exact stay m e.2
    · refine UnderA.trans (le_of_eq_underA ((im s t e.1).2.1 b).symm) (le_of_eq_underA (congrArg (PMF.map _) (failing_never fun a m ⟨y, u, _, w⟩ => ?_).symm))
      obtain ⟨z, m', rfl⟩ := map_support m
      obtain ⟨-, e₂⟩ := Prod.mk.inj e.1
      rw [loose_batch, e₂, R.draft] at m'
      obtain ⟨r, m₁, rfl⟩ := map_support m'
      obtain ⟨program, a, m₃⟩ := fileB_mass m₁
      obtain ⟨d, -, c⟩ := (PMF.mem_support_map_iff ..).1 a
      exact (R.drafts.shows _ _ b d program _ r _ e.2 c m₃).2 y u (R.isRow _ _ s.2.2 _ ((congrArg (fun k => cls (k, s.2.2) y) e₂).mp w))
    · obtain ⟨_, m', rfl⟩ := map_support m
      obtain ⟨_, _, _, -, -, q⟩ := R.drafts.mass (k := batchK (programmed := programmed) drafter slotsOf t.1 b) m'
      exact (congrArg (fun y => R.good y.2.2.1 y.2.2.2 t.2) q).mpr (R.grows _ _ _ _ e.2)
    · exact UnderA.trans (le_of_eq_underA ((im s t e.1).2.2.1 n x).symm) (le_of_eq_underA (congrArg (PMF.map _) (failing_never fun _ _ => id).symm))
  have goodL : ∀ g p n z, R.good p.2.1 p.2.2 g → R.linkStep g p n (some z) ≠ 0 → R.good z.2.2.1 z.2.2.2 g := fun g p n z a m => by
    unfold NotedL.linkStep at m; split_ifs at m with h
    · obtain ⟨d, program, r, u, w, rfl⟩ := R.links.mass m; exact R.linked g _ _ _ d program _ r a w u
    · simp at m
  unfold watchedL looseL
  rw [tested_withLinks]
  refine ((less_withLinks up (fun _ _ e => e.1) budget (lb := ghostLink (R.tested drafter slotsOf slots) R.s R.linkStep) (fun s t e n one le => ?_) fun _ t e n _ _ _ y _ m e' => ⟨e', ?_⟩).experiment
    (fun _ _ _ _ _ => trivial) adversary b).trans ((stops_links (R.stops drafter slotsOf slots) (fun J p w h => ⟨fun κ un => Stable.tsum fun j => (h j).1 κ un, fun g nz => ?_⟩)
      (fun p => ⟨fun _ _ _ => by simp, fun _ z => absurd rfl z⟩) (fun p m n one le i z => ?_) (fun c u p => R.started c u p) scheduler bounded b).trans (add_le_add
        ((less_withLinks down (fun _ _ e => e) budget (fun t s e n one le => le_of_eq_underA ((im s t e.symm).2.2.2 n one le)) fun _ _ _ _ _ _ _ _ _ _ e => e).experiment (fun _ _ _ _ _ => trivial) adversary b) le_rfl))
  · refine UnderA.trans (le_of_eq_underA ((im s t e.1).2.2.2 n one le).symm) (le_of_eq_underA (congrArg (PMF.map _) (failing_never fun a m ⟨y, u, _, w⟩ => ?_).symm))
    obtain ⟨-, e₂⟩ := Prod.mk.inj e.1
    obtain ⟨r, m₁, rfl⟩ := map_support m
    rw [e₂, R.link _ _ ⟨n, one, le⟩] at m₁
    obtain ⟨program, a, m₃⟩ := fileB_mass m₁
    obtain ⟨program', a', rfl⟩ := map_support a
    obtain ⟨d, -, c⟩ := (PMF.mem_support_map_iff ..).1 a'
    rw [runL_done] at m₃
    obtain ⟨r', m₄, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₃
    exact (R.links.shows _ _ _ d program' _ r' _ e.2 c m₄).2 y u (R.isRow _ _ s.2.2 _ ((congrArg (fun k => cls (k, s.2.2) y) e₂).mp w))
  · obtain ⟨z, m', rfl⟩ := map_support m
    exact goodL _ _ n z e.2 m'
  · obtain ⟨j, a⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 nz)
    exact (h j).2 g a
  · have := R.links.next R.mono (b := ⟨n, one, le⟩) i.1 i.2 (k := fun a t _ q => (a.1, (⟨t, p.1.later, p.1.drafts, p.1.reports, q, [], False⟩ : PubL Outcome Report), a.2)) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => rfl) z
    have e : ∀ g, R.linkStep g p n = _ := fun g => dif_pos ⟨one, le⟩
    exact ⟨by simpa only [e] using this.1, fun g nz => ⟨goodL g p n z (i.2 g (left_ne_zero_of_mul nz)).1 (right_ne_zero_of_mul nz), this.2 g (e g ▸ nz)⟩⟩

end FlashProve.Compiler.Twin2
