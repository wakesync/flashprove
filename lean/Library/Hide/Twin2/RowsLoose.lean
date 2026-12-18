-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RowsLoose.lean: the loose world under a test on hidden inputs of the start that later files show. If a file doesn't read what it and earlier files leave unshown, a question meets
such an input with the probability at a fixed string. Over letters. About definitions, not programs.
-/
import Hide.Twin2.LooseI
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin
variable {α Mode Published Outcome Verdict Report G K Note : Type} {verdictOf : Report → Option Verdict}

theorem Stable.mul' {m k : G → ℝ≥0∞} {res : G → PMF G} (h : Stable m res) (hk : ∀ g g', m g ≠ 0 → res g g' ≠ 0 → k g' = k g) : Stable (fun g => m g * k g) res := fun f => by
  simp only [mul_assoc]
  rw [h fun g => k g * f g]
  refine tsum_congr fun g => ?_
  by_cases o : m g = 0
  · simp [o]
  rw [← ENNReal.tsum_mul_left (a := k g)]
  refine congrArg _ (tsum_congr fun g' => ?_)
  by_cases z : res g g' = 0
  · simp [z]
  · rw [hk g g' o z, mul_left_comm]

theorem answer_keeps {t : Table} {x y : BitString} {r : Digest × Table} (h : r ∈ (t.answer x).support) (k : t y ≠ none) : r.2 y ≠ none := by
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨e, q⟩ := Option.ne_none_iff_exists'.1 k
  exact Option.ne_none_iff_exists'.2 ⟨e, within_add [(x, d)] t y e q⟩

theorem runL_keeps {y : BitString} : ∀ (program : DeterministicOracleAlgorithm α) (t : Table), ∀ r ∈ (runL program t).support, t y ≠ none → r.2.1 y ≠ none
  | .done _, _, _, m, k => (PMF.mem_support_pure_iff ..).1 m ▸ k
  | .query x next, t, _, m, k => by
    obtain ⟨a, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨z, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact runL_keeps _ _ z w (answer_keeps u k)

theorem add_keeps {t : Table} {l : Entries} {y : BitString} (k : t y ≠ none ∨ ∃ e ∈ l, e.1 = y) : add t l y ≠ none := by
  rw [add_apply]
  rcases k with k | ⟨e, m, rfl⟩
  · cases h : t y <;> simp_all
  · cases t e.1 <;> simp only [Option.none_or, Option.some_or, ne_eq, reduceCtorEq, not_false_eq_true, List.lookup_eq_none_iff, not_forall]
    exact ⟨e, m, by simp⟩

theorem fileB_mass {t : Table} {law : FileLaw α} {r} (h : fileB t law (some r) ≠ 0) : ∃ program, law (some program) ≠ 0 ∧ r ∈ (runL program t).support := by
  obtain ⟨o, m, e⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain _ | r' := o
  · cases e
  obtain rfl : r' = r := by simp only [Option.bind_some] at e; split_ifs at e; exact Option.some.inj e
  obtain ⟨program, a, m₂⟩ := obind_support m
  obtain ⟨_, m₃, c⟩ := (PMF.mem_support_map_iff some (runL program t) (some r')).1 m₂
  cases c; exact ⟨program, a, m₃⟩

theorem runL_done {β : Type} (F : α → β) : ∀ (pre : DeterministicOracleAlgorithm α) (t : Table), runL (pre.bind fun x => .done (F x)) t = (runL pre t).map fun r => (F r.1, r.2)
  | .done _, _ => by simp only [DeterministicOracleAlgorithm.bind, runL, PMF.pure_map]
  | .query x next, t => by
    simp only [DeterministicOracleAlgorithm.bind, runL, runL_done F, PMF.map_bind, PMF.map_comp]; rfl

/-- The same file but for the order and number of the entries that are shown again. -/
def Near (o o' : Option (DeterministicOracleAlgorithm (Filed α))) : Prop := o = none ∧ o' = none ∨ ∃ (X : Type) (pre : DeterministicOracleAlgorithm X) (F F' : X → Filed α),
  o = some (pre.bind fun x => .done (F x)) ∧ o' = some (pre.bind fun x => .done (F' x)) ∧
    ∀ x, (F x).result = (F' x).result ∧ (F x).shut = (F' x).shut ∧ ∀ e, e ∈ (F x).now ++ (F x).again ↔ e ∈ (F' x).now ++ (F' x).again

theorem Near.file {β : Type} {o o' : Option (DeterministicOracleAlgorithm (Filed α))} (h : Near o o') (t : Table) (k : α → Table → Entries → List BitString → β) :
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
  · simp only [Option.map_some, a, b, add_same (f.2 z) c]
  · rfl

def PubL.erase (p : PubL Outcome Report) : PubL Outcome Report := { p with own := [], misfit := False }

variable (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (programmed : BitString → Prop) (maker : MakerI Mode Published Outcome Report) (table : Table)
  (slotsOf : Mode → ℕ) (slots : ℕ) (cls : maker.Kept → BitString → Prop)

/-- The start and the drafts over a ghost, each draft with a note of what it shows. -/
structure Noted (G K Note : Type) (ok : Batch Mode → Prop) (ε : ℝ≥0∞) where
  f : G → maker.Kept × Entries
  s : PMF (Option (Commitment × Published × (PubL Outcome Report × List Note) × G))
  Ω : Batch Mode → Type
  D : G → ∀ b, PMF (Ω b)
  h : G → ∀ b, Ω b → Option (DeterministicOracleAlgorithm (Filed (Draft Outcome × Told Report)))
  note : G → ∀ b, Ω b → Note
  good : G → Prop
  shown : List Note → K → Prop
  res : K → G → PMF G
  rows : List Note → G → Set BitString
  start : (looseStart programmed maker table).map (Option.map fun y => (y.1, y.2.1, y.2.2.1.erase, y.2.2.2)) = s.map (Option.map fun y => (y.1, y.2.1, y.2.2.1.1.erase, f y.2.2.2))
  started : ∀ c u p, Unread shown res p.2 (fun g => s (some (c, u, p, g))) ∧ ∀ g, s (some (c, u, p, g)) ≠ 0 → good g ∧ rows p.2 g = ∅
  draft : ∀ g b, maker.draft (f g).1 b = (D g b).map (h g b)
  mono : ∀ l n κ, shown l κ → shown (l ++ [n]) κ
  keeps : ∀ g g' κ b l, good g → ok b → ¬ shown l κ → res κ g g' ≠ 0 → D g' b = D g b ∧ ∀ d, note g' b d = note g b d ∧ (¬ shown (l ++ [note g b d]) κ → Near (h g' b d) (h g b d))
  shows : ∀ g b d program t r l, good g → ok b → h g b d = some program → r ∈ (runL program t).support →
    (∀ x ∈ rows (l ++ [note g b d]) g, x ∈ rows l g ∨ ∃ e ∈ r.1.again, e.1 = x) ∧ ∀ x ∈ r.2.2, ¬ cls (f g).1 x
  hit : ∀ l m x, (∀ g, m g ≠ 0 → good g) → Unread shown res l m → ∑' g, m g * {g | cls (f g).1 x ∧ x ∉ rows l g}.indicator 1 g ≤ ε * ∑' g, m g

variable {programmed maker table cls} {ok : Batch Mode → Prop} {ε : ℝ≥0∞} (R : Noted programmed maker table cls G K Note ok ε)

/-- The loose steps over the ghost, with the notes. -/
def Noted.steps : Steps (proofsOnly Mode Published Report) (PubL Outcome Report × List Note) G where
  query g p x := ((looseSteps drafter programmed maker slotsOf slots).query (R.f g) p.1 x).map (Option.map fun z => (z.1, z.2, p.2))
  batch g p b := (R.D g b).bind fun d => (fileB p.1.table (PMF.pure (R.h g b d))).map (Option.map fun r =>
    let z := afterFile (Published := Published) drafter programmed slotsOf p.1 ((), []) b r; (z.1, z.2.erase, p.2 ++ [R.note g b d]))
  part g p n a := ((looseSteps drafter programmed maker slotsOf slots).part (R.f g) p.1 n a).map (Option.map fun z => (z.1, z.2, p.2))

def Noted.hits (p : PubL Outcome Report) (x : BitString) : Set G := {g | p.table x = none ∧ cls (R.f g).1 x}

def Noted.tested : Steps (proofsOnly Mode Published Report) (PubL Outcome Report × List Note) G where
  query g p x := if g ∈ R.hits p.1 x then PMF.pure none else (R.steps drafter slotsOf slots).query g p x
  batch := (R.steps drafter slotsOf slots).batch
  part := (R.steps drafter slotsOf slots).part

def Noted.Inv (p : PubL Outcome Report × List Note) (m : G → ℝ≥0∞) : Prop := Unread R.shown R.res p.2 m ∧ ∀ g, m g ≠ 0 → R.good g ∧ ∀ x ∈ R.rows p.2 g, p.1.table x ≠ none

theorem loose_part (g g' : maker.Kept × Entries) (p p' : PubL Outcome Report) (e : p.erase = p'.erase) (n a) :
    (looseSteps drafter programmed maker slotsOf slots).part g p n a = (looseSteps drafter programmed maker slotsOf slots).part g' p' n a := by
  obtain ⟨t, l, d, r, _, _, _⟩ := p
  obtain ⟨t', l', d', r', _, _, _⟩ := p'
  cases e
  simp only [looseSteps, bitCheckI, PubL.full]
  split
  · rfl
  · split <;> simp only [PMF.pure_map, PMF.map_comp, Function.comp_def]

theorem loose_part_keeps {g : maker.Kept × Entries} {p : PubL Outcome Report} {n a z y} (h : (looseSteps drafter programmed maker slotsOf slots).part g p n a (some z) ≠ 0) (k : p.table y ≠ none) :
    z.2.table y ≠ none := by
  simp only [looseSteps, bitCheckI, PubL.full] at h
  split at h
  · cases pure_mass h; exact k
  · split at h <;> simp only [PMF.pure_map, PMF.map_comp] at h
    · cases pure_mass h; exact k
    · cases pure_mass h; exact k
    · obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h
      cases e; dsimp only; rw [programAll_eq]; exact add_keeps (.inl k)

theorem batch_support {g p b z} (h : (R.steps drafter slotsOf slots).batch g p b (some z) ≠ 0) : ∃ d program, ∃ r ∈ (runL program p.1.table).support, R.h g b d = some program ∧
    z.2 = ((afterFile (Published := Published) drafter programmed slotsOf p.1 ((), []) b r).2.erase, p.2 ++ [R.note g b d]) := by
  obtain ⟨d, -, m⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨r, m₁, rfl⟩ := map_support m
  obtain ⟨program, a, m₃⟩ := fileB_mass m₁
  exact ⟨d, program, r, m₃, (pure_mass a).symm, rfl⟩

theorem Noted.stops : Stops (R.tested drafter slotsOf slots) (R.steps drafter slotsOf slots) R.Inv ok ε 0 0 where
  scale p m c i := ⟨i.1.scale c, fun g z => i.2 g (left_ne_zero_of_mul z)⟩
  query p m x i := More.of_hit (Inv := R.Inv) (E := R.hits p.1 x) (k₀ := fun g => (R.steps drafter slotsOf slots).query g p x) (le_trans (ENNReal.tsum_le_tsum fun g => by
      by_cases z : m g = 0
      · simp [z]
      · exact mul_le_mul' le_rfl (Set.indicator_apply_le' (fun (a : _ ∧ _) => (Set.indicator_of_mem (by exact ⟨a.2, fun r => (i.2 g z).2 x r a.1⟩) (1 : G → ℝ≥0∞)).ge) fun _ => zero_le))
      (R.hit p.2 m x (fun g z => (i.2 g z).1) i.1)) fun z => by
    by_cases e : z.2.2 = p.2
    · refine ⟨fun κ un => (i.1 κ (e ▸ un)).mul fun _ _ _ => rfl, fun g nz => ⟨(i.2 g (left_ne_zero_of_mul nz)).1, fun y r => ?_⟩⟩
      obtain ⟨a, u, rfl⟩ := map_support (right_ne_zero_of_mul nz)
      obtain ⟨b, w, q⟩ := (PMF.mem_support_map_iff ..).1 u
      cases q; exact answer_keeps w ((i.2 g (left_ne_zero_of_mul nz)).2 y r)
    · have : ∀ g, (R.steps drafter slotsOf slots).query g p x (some z) = 0 := fun g => by_contra fun nz => by obtain ⟨_, -, rfl⟩ := map_support nz; exact e rfl
      exact ⟨fun _ _ _ => by simp [this], fun g nz => absurd (by simp [this]) nz⟩
  part p m n a i := More.same (k₀ := fun g => (R.steps drafter slotsOf slots).part g p n a) fun z => by
    by_cases e : z.2.2 = p.2
    · refine ⟨fun κ un => (i.1 κ (e ▸ un)).mul fun g g' _ => by simp only [Noted.steps, loose_part drafter slotsOf slots (R.f g') (R.f g) p.1 p.1 rfl], fun g nz => ⟨(i.2 g (left_ne_zero_of_mul nz)).1, fun y r => ?_⟩⟩
      obtain ⟨a, u, rfl⟩ := map_support (right_ne_zero_of_mul nz)
      exact loose_part_keeps drafter slotsOf slots u ((i.2 g (left_ne_zero_of_mul nz)).2 y r)
    · have : ∀ g, (R.steps drafter slotsOf slots).part g p n a (some z) = 0 := fun g => by_contra fun nz => by obtain ⟨_, -, rfl⟩ := map_support nz; exact e rfl
      exact ⟨fun _ _ _ => by simp [this], fun g nz => absurd (by simp [this]) nz⟩
  batch p m b okb i := More.same (k₀ := fun g => (R.steps drafter slotsOf slots).batch g p b) fun z => by
    refine ⟨fun κ un => ?_, fun g nz => ⟨(i.2 g (left_ne_zero_of_mul nz)).1, fun y r => ?_⟩⟩
    · by_cases e : ∃ n, z.2.2 = p.2 ++ [n]
      · obtain ⟨n, e⟩ := e
        refine Stable.mul' (i.1 κ fun s => un (e ▸ R.mono _ n κ s)) fun g g' nz rz => ?_
        obtain ⟨a, k⟩ := R.keeps g g' κ b p.2 (i.2 g nz).1 okb (fun s => un (e ▸ R.mono _ n κ s)) rz
        simp only [Noted.steps, a, PMF.bind_apply, (k _).1]
        refine tsum_congr fun d => congrArg _ ?_
        by_cases q : R.note g b d = n
        · exact congrFun (congrArg DFunLike.coe (((k d).2 (q ▸ e ▸ un)).file p.1.table fun x t s a => let z := afterFile (Published := Published) drafter programmed slotsOf p.1 ((), []) b (⟨x, [], s, []⟩, t, a)
            (z.1, z.2.erase, p.2 ++ [R.note g b d]))) (some z)
        · have : ∀ o, ((fileB p.1.table (PMF.pure o)).map (Option.map fun r => let z := afterFile (Published := Published) drafter programmed slotsOf p.1 ((), []) b r
              (z.1, z.2.erase, p.2 ++ [R.note g b d]))) (some z) = 0 := fun o => by_contra fun nz => by
            obtain ⟨_, -, rfl⟩ := map_support nz; exact q (by simpa using e)
          rw [this, this]
      · have : ∀ g, (R.steps drafter slotsOf slots).batch g p b (some z) = 0 := fun g => by_contra fun nz => by
          obtain ⟨d, _, _, -, -, q⟩ := batch_support drafter slotsOf slots R nz; exact e ⟨_, congrArg Prod.snd q⟩
        exact fun _ => by simp [this]
    · obtain ⟨d, program, x, u, w, q⟩ := batch_support drafter slotsOf slots R (right_ne_zero_of_mul nz)
      have i := i.2 g (left_ne_zero_of_mul nz)
      rw [q] at r ⊢
      dsimp only [afterFile, PubL.erase]
      rw [programAll_eq]
      refine add_keeps (.inl (add_keeps ?_))
      exact ((R.shows g b d program _ x p.2 i.1 okb w u).1 y r).imp (fun a => runL_keeps _ _ x u (i.2 y a)) fun ⟨e, a, c⟩ => ⟨e, List.mem_append_right _ a, c⟩

theorem batch_image (g : G) (p : PubL Outcome Report) (p' : PubL Outcome Report × List Note) (e : p.erase = p'.1.erase) (b) :
    ((looseSteps drafter programmed maker slotsOf slots).batch (R.f g) p b).map (Option.map fun z => (z.1, z.2.erase)) =
      ((R.steps drafter slotsOf slots).batch g p' b).map (Option.map fun z => (z.1, z.2.1.erase)) := by
  obtain ⟨t, l, d, r, _, _, _⟩ := p
  obtain ⟨⟨t', l', d', r', _, _, _⟩, n⟩ := p'
  cases e
  simp only [loose_batch, R.draft, Noted.steps, fileB, fileO, obind, PMF.bind_map, PMF.map_bind, PMF.pure_bind, PMF.map_comp, Function.comp_def, Option.map_map]
  refine congrArg _ (funext fun d => ?_)
  cases R.h g b d <;> simp only [Option.elim, PMF.pure_map, PMF.map_comp, Function.comp_def] <;> rfl

theorem query_image (g : G) (p : PubL Outcome Report) (p' : PubL Outcome Report × List Note) (e : p.erase = p'.1.erase) (x) :
    (looseSteps drafter programmed maker slotsOf slots).query (R.f g) p x = (looseSteps drafter programmed maker slotsOf slots).query (R.f g) p'.1 x := by
  obtain ⟨t, l, d, r, _, _, _⟩ := p
  obtain ⟨⟨t', l', d', r', _, _, _⟩, n⟩ := p'
  cases e; rfl

theorem failing_never {bad : α → Prop} {p : PMF (Option α)} (h : ∀ a, p (some a) ≠ 0 → ¬ bad a) : failing bad p = p :=
  (PMF.map_congr_support (g := id) fun o m => by cases o with
    | none => rfl
    | some a => exact if_neg (h a m)).trans (PMF.map_id p)

theorem ghost_stays {P Z : Type} {k : PMF (Option (Z × P))} {g : G} {b : Z × P × G} (h : (k.map (Option.map fun z => (z.1, z.2, g))) (some b) ≠ 0) : b.2.2 = g := by
  obtain ⟨_, -, rfl⟩ := map_support h; rfl

theorem Noted.less : Less ((R.steps drafter slotsOf slots).world R.s) (looseI drafter programmed maker table slotsOf slots) (fun t => (t.1.1.erase, R.f t.2)) (fun s => (s.1.erase, s.2))
    (fun t s => (t.1.1.erase, R.f t.2) = (s.1.erase, s.2)) ok ∧ Less (looseI drafter programmed maker table slotsOf slots) ((R.steps drafter slotsOf slots).world R.s) (fun s => (s.1.erase, s.2))
    (fun t => (t.1.1.erase, R.f t.2)) (fun s t => (s.1.erase, s.2) = (t.1.1.erase, R.f t.2)) ok := by
  have q : ∀ (s : PubL Outcome Report × maker.Kept × Entries) (t : (PubL Outcome Report × List Note) × G), (s.1.erase, s.2) = (t.1.1.erase, R.f t.2) → (∀ x,
      ((looseI drafter programmed maker table slotsOf slots).query s x).run.map (Option.map fun y => (y.1, y.2.1.erase, y.2.2)) =
        (((R.steps drafter slotsOf slots).world R.s).query t x).run.map (Option.map fun y => (y.1, y.2.1.1.erase, R.f y.2.2))) ∧ (∀ x,
      ((looseI drafter programmed maker table slotsOf slots).batch s x).run.map (Option.map fun y => (y.1, y.2.1.erase, y.2.2)) =
        (((R.steps drafter slotsOf slots).world R.s).batch t x).run.map (Option.map fun y => (y.1, y.2.1.1.erase, R.f y.2.2))) ∧ ∀ n x,
      ((looseI drafter programmed maker table slotsOf slots).part s n x).run.map (Option.map fun y => (y.1, y.2.1.erase, y.2.2)) =
        (((R.steps drafter slotsOf slots).world R.s).part t n x).run.map (Option.map fun y => (y.1, y.2.1.1.erase, R.f y.2.2)) := by
    rintro ⟨p, _⟩ ⟨p', g⟩ e
    obtain ⟨e, rfl⟩ := Prod.mk.inj e
    refine ⟨fun x => ?_, fun b => ?_, fun n a => ?_⟩
    · show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ (PMF.map _ _))
      simp only [PMF.map_comp, Function.comp_def, Option.map_map, query_image drafter slotsOf slots R g p p' e]
      exact congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)
    · have := congrArg (PMF.map (Option.map fun z => (z.1, z.2, R.f g))) (batch_image drafter slotsOf slots R g p p' e b)
      show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ _)
      simp only [PMF.map_comp] at this ⊢
      exact (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)).trans (this.trans (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)))
    · show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ (PMF.map _ _))
      simp only [PMF.map_comp, Function.comp_def, Option.map_map, loose_part drafter slotsOf slots (R.f g) (R.f g) p p'.1 e]
      exact congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)
  exact ⟨⟨le_of_eq_underA R.start, fun _ _ _ _ e => e, fun _ => .refl _, fun t s e x => le_of_eq_underA ((q s t e.symm).1 x), fun _ _ _ _ _ _ _ _ e => e,
      fun t s e x _ => le_of_eq_underA ((q s t e.symm).2.1 x), fun _ _ _ _ _ _ _ _ _ e => e, fun t s e n x => le_of_eq_underA ((q s t e.symm).2.2 n x), fun _ _ _ _ _ _ _ _ _ e => e⟩,
    ⟨le_of_eq_underA R.start.symm, fun _ _ _ _ e => e, fun _ => .refl _, fun s t e x => le_of_eq_underA ((q s t e).1 x).symm, fun _ _ _ _ _ _ _ _ e => e,
      fun s t e x _ => le_of_eq_underA ((q s t e).2.1 x).symm, fun _ _ _ _ _ _ _ _ _ e => e, fun s t e n x => le_of_eq_underA ((q s t e).2.2 n x).symm, fun _ _ _ _ _ _ _ _ _ e => e⟩⟩

theorem Noted.less_tested : Less (World.tested _ (firstTest drafter programmed maker table slotsOf slots cls)) ((R.tested drafter slotsOf slots).world R.s) (fun s => (s.1.erase, s.2))
    (fun t => (t.1.1.erase, R.f t.2)) (fun s t => (s.1.erase, s.2) = (t.1.1.erase, R.f t.2) ∧ R.good t.2) ok := by
  have L := (R.less drafter slotsOf slots).2
  refine ⟨?_, fun _ y _ m e => ⟨e, ((R.started y.1 y.2.1 y.2.2.1).2 _ m).1⟩, fun _ => .refl _, fun s t e x => ?_, fun _ _ e _ _ _ _ m e' => ⟨e', ghost_stays m ▸ e.2⟩, fun s t e b okb => ?_,
    fun _ _ e _ _ _ _ _ m e' => ⟨e', ghost_stays m ▸ e.2⟩, fun s t e n x => ?_, fun _ _ e _ _ _ _ _ m e' => ⟨e', ghost_stays m ▸ e.2⟩⟩
  · show UnderA _ (PMF.map _ (failing _ _))
    exact UnderA.trans L.start (le_of_eq_underA (congrArg (PMF.map _) (failing_never fun _ _ => id).symm))
  · show UnderA (PMF.map _ (PMF.map _ (ite _ _ _))) (PMF.map _ (failing _ _))
    split_ifs with hit
    · simp only [PMF.pure_map]; exact UnderA.abort _
    · refine UnderA.trans (L.query s t e.1 x) (le_of_eq_underA (congrArg (PMF.map _) (failing_never fun a m ⟨y, u, _, w⟩ => hit ?_).symm))
      obtain ⟨z, m', rfl⟩ := map_support m
      obtain ⟨r, -, c⟩ := (PMF.mem_support_map_iff ..).1 m'
      cases c
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e.1
      dsimp only at u
      split_ifs at u with c
      · exact ⟨congrArg (·.table x) e₁ ▸ c, e₂ ▸ List.mem_singleton.1 u ▸ w⟩
      · cases u
  · show UnderA _ (PMF.map _ (failing _ _))
    refine UnderA.trans (L.batch s t e.1 b okb) (le_of_eq_underA (congrArg (PMF.map _) (failing_never fun a m ⟨y, u, _, w⟩ => ?_).symm))
    obtain ⟨z, m', rfl⟩ := map_support m
    obtain ⟨-, e₂⟩ := Prod.mk.inj e.1
    rw [loose_batch, e₂, R.draft] at m'
    obtain ⟨r, m₁, rfl⟩ := map_support m'
    obtain ⟨program, a, m₃⟩ := fileB_mass m₁
    obtain ⟨d, -, c⟩ := (PMF.mem_support_map_iff ..).1 a
    exact (R.shows _ b d program _ r [] e.2 okb c m₃).2 y u (e₂ ▸ w)
  · show UnderA _ (PMF.map _ (failing _ _))
    exact UnderA.trans (L.part s t e.1 n x) (le_of_eq_underA (congrArg (PMF.map _) (failing_never fun _ _ => id).symm))

include R in
/-- **The test on rows costs ε a question.** -/
theorem Noted.bound {scheduler : ServiceView (proofsOnly Mode Published Report) → Option (Batch Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    {adversary : Commitment → Published → Adversary (proofsOnly Mode Published Report)} {q n : ℕ} (bounded : ∀ c u, (adversary c u).Bounded q n 0) (b : ℕ) :
    ((World.tested _ (firstTest drafter programmed maker table slotsOf slots cls)).experiment scheduler adversary b).run none ≤
      ((looseI drafter programmed maker table slotsOf slots).experiment scheduler adversary b).run none + q * ε :=
  ((R.less_tested drafter slotsOf slots).experiment fits adversary b).trans (((R.stops drafter slotsOf slots).experiment fits
    (fun c u p => ⟨(R.started c u p).1, fun g z => ⟨((R.started c u p).2 g z).1, fun x m => by rw [((R.started c u p).2 g z).2] at m; cases m⟩⟩) bounded b).trans
      (add_le_add ((R.less drafter slotsOf slots).1.experiment fits adversary b) (by simp)))

end FlashProve.Compiler.Twin2
