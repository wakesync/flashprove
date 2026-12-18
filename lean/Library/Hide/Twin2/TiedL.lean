-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/TiedL.lean: the hidden entries of the maker ahead, after its start and after each link, are rows or shut inputs of a one-time proof of some life (HiddenTied of Hide/Twin2/ShutL).
"Row" is a letter: it reads labels, randomness, salts and the links' draws only, and holds the entries of anchors, seals and copies.
-/
import Hide.Twin2.ShutL
import Hide.Twin2.LinkFit
import Hide.Twin2.RowsL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

theorem inputs_of_mem {l : Entries} {e : BitString × Digest} (h : e ∈ l) : e.1 ∈ inputs l := by
  obtain ⟨d, q⟩ := lookup_some_of_mem (show (e.1, e.2) ∈ l from h)
  exact fun z => by rw [tableOf, q] at z; cases z

/-- An address that is not public at once is a row's, a copy's, or a shut one of a proof. -/
theorem hidden_cases {Name : Type} [DecidableEq Name] (held : ℕ → Option (Held Name)) (tosses) {a : At} (later : ¬ startClass held tosses a = .now) :
    linkRow a ∨ (∃ s c b, a = At.copy s c b) ∨ (∃ s b x, a = At.proof s b x) ∧ startClass held tosses a = .shut := by
  cases a with
  | anchor s b => exact .inl trivial
  | «seal» s b => exact .inl trivial
  | copy s c b => exact .inr (.inl ⟨s, c, b, rfl⟩)
  | proof s b x => exact .inr (.inr ⟨⟨s, b, x, rfl⟩, class_shut held tosses later nofun⟩)
  | _ => exact absurd rfl later

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape} {links : ℕ} {secrets : Secrets} {string : List Bytes} {keys : List HeldKey}
  {admits sizes} (form : honest.Form admits sizes) (formL : honest.FormLinks later links admits sizes) (starts : honest.Starts secrets string) (nodup : keys.Nodup)
  (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) {v : BitString → Option Digest} (quiet : ∀ x, Quiet4 x → v x = none)
  (Row : KeptS later × (ℕ → LinkDrawS later) → BitString → Prop)

local notation "boxS" => box (startBound sizes (Committed.copies (Protocol.model (protocol (Honest.first honest)))))

variable (honest later links secrets string keys) in
/-- What is asked of the letter Row. -/
structure RowLetter : Prop where
  same : ∀ k k', k'.1.1 = k.1.1 → k'.2 = k.2 → ∀ y, Row k y → Row k' y
  start : ∀ k hashes, let H := (saltBoth honest keys k.1.1.2.2 (setupHolds honest secrets string (coinsAt honest k.1.1.1) k.1.1.2.1)).1
    DrawnL honest links (k.1.1.2.1, fun n => (k.2 n).1) → startOk honest k.1.1.1 H → ∀ e ∈ (labRun k.1.1.1 (bothHeld (protocol honest.first) H hashes)).2,
      (linkRow e.1 ∨ ∃ s c a, e.1 = At.copy s c a) → Row k e.2.1
  link : ∀ k n hashes, n ∈ Set.Icc 1 links → let d := linkData honest later secrets string keys k.1.1 n (k.2 n)
    DrawnL honest links (k.1.1.2.1, fun n => (k.2 n).1) → startOk honest d.1 d.2.1 → ∀ e ∈ (labRun d.1 (bothHeld (later.after honest.first) d.2.1 hashes)).2,
      (∃ s c a, e.1 = At.copy s c a) → Row k e.2.1

include form formL starts in
/-- The rows of all lives are such a letter. -/
theorem rowLetter (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) :
    RowLetter honest later links secrets string keys fun k => isRowL honest later links secrets string (k, []) where
  same k k' a b y h := by
    unfold isRowL at h ⊢
    dsimp only at h ⊢
    rw [a, b]
    exact h
  start _ _ fresh ok _ m at_ := rowStart form.toSmall formL starts covers [] fresh ok m at_
  link _ _ _ life fresh ok _ m at_ := rowLink form.toSmall formL starts covers [] fresh life ok m at_

theorem drawnL_of_mem {x} (mem : x ∈ (aheadLaw honest later links).support) : DrawnL honest links x := by
  obtain ⟨ρ, hρ, rest⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
  obtain ⟨fresh, hf, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 rest
  exact ⟨hρ, fun n inside => ((draws_support _ _ _).1 hf).1 n (List.mem_range'_1.2 ⟨inside.1, by have := inside.2; omega⟩)⟩

variable {Row} (rows : RowLetter honest later links secrets string keys Row)

include form starts nodup drawn quiet rows in
/-- **After the start.** -/
theorem tied_start {table : Table} {r} (mass : fileB table (startAS honest later links v secrets string boxS keys) (some r) ≠ 0) :
    HiddenTied honest later links secrets string keys boxS sizes.start Row (r.1.result.2.2, r.1.shut) := by
  obtain ⟨program, hp, run⟩ := fileB_some mass
  obtain ⟨ω, hω, hp⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hp)
  obtain ⟨x, hx, hp⟩ := (PMF.mem_support_bind_iff _ _ _).1 hp
  obtain ⟨σ₀, hσ₀, hp⟩ := (PMF.mem_support_bind_iff _ _ _).1 hp
  obtain ⟨σ, hσ, hp⟩ := (PMF.mem_support_bind_iff _ _ _).1 hp
  simp only [startV, mapFile_pure] at hp
  simp only [mapFile, PMF.pure_map, PMF.mem_support_pure_iff, fileV] at hp
  split_ifs at hp with ok
  swap
  · cases hp
  obtain rfl := Option.some.inj hp
  erw [runL_map, runL_map] at run
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 run
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  have fresh := drawnL_of_mem hx
  obtain ⟨len, inside, -⟩ := start_neat form starts v table nodup drawn quiet ω.1 (both_pos hω).1 x.1 fresh.1 σ₀ hσ₀ z hz ok.1
  have key : ∀ value : ValueL later, ∀ e ∈ (labRun ω.1 (bothHeld (protocol honest.first) (saltBoth honest keys σ₀ (setupHolds honest secrets string (coinsAt honest ω.1) x.1)).1 z.1)).2,
      (linkRow e.1 ∨ ∃ s c a, e.1 = At.copy s c a) → Row (((ω.1, x.1, σ₀), 0, value), fun n => (x.2 n, ω.2 n, σ n)) e.2.1 :=
    fun value => rows.start (((ω.1, x.1, σ₀), 0, value), fun n => (x.2 n, ω.2 n, σ n)) z.1 fresh ok.1
  refine ⟨(PMF.mem_support_bind_iff _ _ _).2 ⟨ω, hω, (PMF.mem_support_bind_iff _ _ _).2 ⟨σ₀, hσ₀, (PMF.mem_support_map_iff _ _ _).2 ⟨σ, hσ, rfl⟩⟩⟩, fun input mem => ?_⟩
  obtain ⟨entry, listed, rfl⟩ := shut_mem mem
  obtain ⟨e, filtered, rfl⟩ := List.mem_map.1 listed
  obtain ⟨he, hidden⟩ := List.mem_filter.1 filtered
  rcases hidden_cases _ _ (of_decide_eq_true hidden) with row | copy | ⟨proof, shut⟩
  · exact .inl (key _ e he (.inl row))
  · exact .inl (key _ e he (.inr copy))
  · exact .inr ⟨0, Nat.zero_le _, ok.1, z.1, len, inside, e, he, proof, shut, rfl⟩

include formL starts nodup drawn quiet rows in
/-- **After a link.** -/
theorem tied_link {g : (KeptS later × (ℕ → LinkDrawS later)) × Entries} (good : GoodA honest later links string secrets g.1)
    (tied : HiddenTied honest later links secrets string keys boxS sizes.start Row g) {n : ℕ} (one : 1 ≤ n) (le : n ≤ links) {t : Table} {r}
    (mass : fileB t (linkAhead (linkAtS honest later v secrets string keys) g.1 n) (some r) ≠ 0) :
    HiddenTied honest later links secrets string keys boxS sizes.start Row (r.1.result.2, g.2 ++ r.1.shut) := by
  obtain ⟨program, hp, run⟩ := fileB_some mass
  have hp := (PMF.mem_support_iff _ _).2 hp
  simp only [linkAhead, linkAtS, fileLV, mapFile, PMF.pure_map, PMF.mem_support_pure_iff] at hp
  split_ifs at hp with ok
  swap
  · cases hp
  obtain rfl := Option.some.inj hp
  erw [runL_map, runL_map, runL_map] at run
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 run
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
  have fresh : DrawnL honest links (g.1.1.1.2.1, fun m => (g.1.2 m).1) := by
    obtain ⟨x, hx, e⟩ := (PMF.mem_support_map_iff _ _ _).1 good.1
    split_ifs at e
    obtain rfl : x = (originA later g.1).2 := Option.some.inj e
    exact drawnL_of_mem hx
  have mem : n ∈ List.range' 1 links := List.mem_range'_1.2 ⟨one, by omega⟩
  have both := (ahead_mem good.1).2.1 n mem
  obtain ⟨ω, hω, rest⟩ := (PMF.mem_support_bind_iff _ _ _).1 tied.1
  obtain ⟨σ₀, hσ₀, rest⟩ := (PMF.mem_support_bind_iff _ _ _).1 rest
  obtain ⟨σ, hσ, e⟩ := (PMF.mem_support_map_iff _ _ _).1 rest
  have labels : joinL linkOwn g.1.1.1.1 (g.1.2 n).2.1 ∈ (labLaw boxS).support := by
    have a : g.1.1.1.1 = ω.1 := (congrArg (·.1.1) e).symm
    have b : (g.1.2 n).2.1 = ω.2 n := (congrArg (·.1.2 n) e).symm
    rw [a, b]
    exact joinL_support (both_pos hω).1 (((draws_support _ _ _).1 (both_pos hω).2).1 n mem)
  have salts : joinS linkOwnS g.1.1.1.2.2 (g.1.2 n).2.2 ∈ (saltsLaw keys).support := by
    have a : g.1.1.1.2.2 = σ₀ := (congrArg (·.2.1) e).symm
    have b : (g.1.2 n).2.2 = σ n := (congrArg (·.2.2 n) e).symm
    rw [a, b]
    exact joinS_support hσ₀ (((draws_support _ _ _).1 hσ).1 n mem)
  have coins : coinsAt (honest.atLink later n) (joinL linkOwn g.1.1.1.1 (g.1.2 n).2.1) = coinsAt honest (joinL linkOwn g.1.1.1.1 (g.1.2 n).2.1) :=
    congrArg (coinsOf · _) (anchorShapes_via _ _ _)
  have held : (saltBoth (honest.atLink later n) keys (joinS linkOwnS g.1.1.1.2.2 (g.1.2 n).2.2)
      (heldOf (honest.atLink later n) secrets string (joinL linkOwn g.1.1.1.1 (g.1.2 n).2.1) (g.1.1.1.2.1, (g.1.2 n).1))).1 =
      (linkData honest later secrets string keys g.1.1.1 n (g.1.2 n)).2.1 := by
    unfold heldOf
    rw [coins]
    rfl
  have neat : ∀ L, (saltBoth (honest.atLink later n) keys (joinS linkOwnS g.1.1.1.2.2 (g.1.2 n).2.2)
      (heldOf (honest.atLink later n) secrets string (joinL linkOwn g.1.1.1.1 (g.1.2 n).2.1) (g.1.1.1.2.1, (g.1.2 n).1))).1 = L →
      (∀ entry ∈ L.zipIdx, Played (joinL linkOwn g.1.1.1.1 (g.1.2 n).2.1) entry.2 entry.1) →
      (labRun (joinL linkOwn g.1.1.1.1 (g.1.2 n).2.1) (bothHeld (later.after honest.first) L z.1)).2.length ≤ sizes.start ∧
        ∀ e ∈ (labRun (joinL linkOwn g.1.1.1.1 (g.1.2 n).2.1) (bothHeld (later.after honest.first) L z.1)).2, e.1 ∈ boxS := by
    rintro L rfl played
    have h := start_neat (formL.after n ⟨one, le⟩) starts v t nodup drawn quiet _ labels _ both _ salts z hz played
    exact ⟨h.1, h.2.1⟩
  obtain ⟨len, inside⟩ := neat _ held ok
  have again : ∀ (value : ValueL later) y, Row g.1 y → Row ((g.1.1.1, n, value), g.1.2) y := fun value y => rows.same g.1 ((g.1.1.1, n, value), g.1.2) rfl rfl y
  have key := rows.link g.1 n z.1 ⟨one, le⟩ fresh ok
  refine ⟨tied.1, fun input asked => ?_⟩
  obtain ⟨entry, listed, rfl⟩ := shut_mem asked
  rcases List.mem_append.1 listed with old | new
  · exact (tied.2 _ (inputs_of_mem old)).imp (again _ _) id
  · obtain ⟨e, filtered, rfl⟩ := List.mem_map.1 new
    obtain ⟨he, test⟩ := List.mem_filter.1 filtered
    obtain ⟨own, hidden⟩ := of_decide_eq_true test
    rcases hidden_cases _ _ hidden with row | copy | ⟨proof, shut⟩
    · exact absurd own (by revert row; cases e.1 <;> simp [linkRow, linkOwn])
    · exact .inl (again _ _ (key e he copy))
    · refine .inr ⟨n, le, ?_⟩
      unfold shutAt
      rw [if_neg (by omega)]
      exact ⟨ok, z.1, len, inside, e, he, proof, shut, rfl⟩

end FlashProve.Compiler.Twin2
