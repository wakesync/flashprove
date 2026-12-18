-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkRender.lean: the render with links at the salted maker ahead, and MakerViewsL for it.
-/
import Hide.Twin2.LinkShown

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape) (links : ℕ) (v : BitString → Option Digest) (string : List Bytes)
  (S : Finset At) (S' : T.Mode → Finset Bd) (keys : List HeldKey) (oracles : ℕ) (table : Table)

/-- Labels and salts of the setup and of the links. -/
abbrev AheadL : Type := ((At → Digest) × (ℕ → At → Digest)) × Salts2 × (ℕ → Salts2)

def aheadLawL : PMF AheadL := (labelsLaw links S).bind fun ω => (saltsLaw keys).bind fun σ₀ => (draws (saltsLaw keys) (List.range' 1 links)).map fun σ => (ω, σ₀, σ)

def labelsAt (a : AheadL) (life : ℕ) : At → Digest := if life = 0 then a.1.1 else joinL linkOwn a.1.1 (a.1.2 life)
def saltsAt' (a : AheadL) (life : ℕ) : Salts2 := if life = 0 then a.2.1 else joinS linkOwnS a.2.1 (a.2.2 life)

def startJL (a : AheadL) (o : Object honest) : PMF ((Commitment × List ProofFiles × Shelf) × Table) :=
  (onTable ((preOf (protocol honest.first)).withValues v) table).map fun r =>
    let kept := keptJ (protocol honest.first) string a.1.1 a.2.1 o r.1
    (((published (protocol honest.first).model.copies kept).1, (published (protocol honest.first).model.copies kept).2, shelfOf a.1.1 a.2.1 kept), add r.2 (nowJ (protocol honest.first) a.1.1 a.2.1 o r.1))

def linkJ (ω : At → Digest) (σ : Salts2) (o : Object honest) (t : Table) : PMF ((List ProofFiles × Shelf) × Table) :=
  (onTable ((preOf (later.after honest.first)).withValues v) t).map fun r =>
    let kept := keptJ (later.after honest.first) string ω σ o r.1
    (((published (protocol honest.first).model.copies kept).2, shelfOf ω σ kept), add r.2 (linkNowJ (later.after honest.first) ω σ o r.1))

/-- **The render with links.** -/
@[reducible] def renderL : RenderL honest (Σ mode, (protocol mode).Outcome) (List ProofFiles) where
  Ahead := AheadL
  AheadOf _ := Bd → Digest
  Kept := Shelf
  law := aheadLawL links S keys
  lawAt mode := labLaw (S' mode)
  coins a := coinsBy honest a.1.1 a.1.2
  tosses _ ω := tossesAt ω Bd.proof
  start := startJL honest v string table
  draft := draftJ oracles v
  link a _ n o t := linkJ honest later v string (joinL linkOwn a.1.1 (a.1.2 n)) (joinS linkOwnS a.2.1 (a.2.2 n)) o t

variable (secrets : Secrets)

def originA (k : KeptS later × (ℕ → LinkDrawS later)) : AheadL × T.Randomness × (ℕ → later.Fresh) :=
  (((k.1.1.1, fun n => (k.2 n).2.1), k.1.1.2.2, fun n => (k.2 n).2.2), k.1.1.2.1, fun n => (k.2 n).1)

def pubA (k : KeptS later × (ℕ → LinkDrawS later)) : Shelf := shelfOf (labelsAt (originA later k).1 k.1.2.1) (saltsAt' (originA later k).1 k.1.2.1) (noTrees k.1.2.2.kept)

/-- All was drawn and kept, and the value lies on the shelf of its life. -/
def GoodA (k : KeptS later × (ℕ → LinkDrawS later)) : Prop :=
  keptLaw (aheadLaw honest later links) (KeptAll honest later links secrets string (coinsBy honest (originA later k).1.1.1 (originA later k).1.1.2)) id (some (originA later k).2) ≠ 0 ∧ k.1.2.1 ≤ links ∧
  (k.1.2.1 = 0 → Shelved (honest.lives later links) k.1.2.2 (pubA later k) secrets string (coinsAt honest k.1.1.1) (none, k.1.1.2.1)) ∧
  (k.1.2.1 ≠ 0 → Shelved (honest.atLink later k.1.2.1) (k.1.2.2.after later) (pubA later k) secrets string (coinsAt honest (labelsAt (originA later k).1 k.1.2.1)) (k.1.1.2.1, (k.2 k.1.2.1).1))

theorem kept_salted {Name : Type} [DecidableEq Name] (l : List (Held Name)) (ω : At → Digest) (σ σ' : HeldKey → Bytes)
    (h : ∀ entry ∈ (((l.map Held.trim).modify 0 (saltHeld keys σ)).modify 1 (saltHeld keys σ')).zipIdx, (heldPlay ω entry.2 entry.1).result.2 = true) :
    ∀ entry ∈ l.zipIdx, (entry.1.play (tossesAt ω (At.proof entry.2 false))).result.2 = true := by
  refine (kept_trim l ω).1 fun ⟨held, i⟩ mem => ?_
  have at_ := List.mem_zipIdx_iff_getElem?.1 mem
  dsimp only at at_ ⊢
  rcases i with _ | _ | i
  · have := h (saltHeld keys σ held, 0) (List.mem_zipIdx_iff_getElem?.2 (by simp [at_]))
    rwa [heldPlay, play_saltHeld] at this
  · have := h (saltHeld keys σ' held, 1) (List.mem_zipIdx_iff_getElem?.2 (by simp [at_]))
    rwa [heldPlay, play_saltHeld] at this
  · exact h (held, i + 2) (List.mem_zipIdx_iff_getElem?.2 (by simp [at_]))

variable {honest later links string keys secrets} {admits sizes} (form : honest.Form admits sizes) (formL : honest.FormLinks later links admits sizes) (starts : honest.Starts secrets string)
  (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (side : Side (T := livesTypes later) protocol Report)

include form starts covers in
theorem kept_all {a : AheadL} {x} (drawn : x ∈ (aheadLaw honest later links).support)
    (ok : startOk honest a.1.1 (saltBoth honest keys a.2.1 (setupHolds honest secrets string (coinsAt honest a.1.1) x.1)).1 ∧
      linksOk honest (dataOf honest a.1.1 a.1.2 (familySalted honest later secrets string links (coinsBy honest a.1.1 a.1.2) keys x a.2.1 a.2.2).2)) :
    x.1 ∈ (lawOf honest.sample).support ∧ KeptAll honest later links secrets string (coinsBy honest a.1.1 a.1.2) x := by
  obtain ⟨r, hr, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 drawn
  obtain ⟨σ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
  refine ⟨hr, (both_shown (protocol honest.first) string a.1.1 a.2.1 default (honest.committers honest.first secrets r) covers (fit_of honest string secrets form.toSmall starts hr _) ok.1).1, fun m mem => ?_⟩
  have ne : m ≠ 0 := by have := (List.mem_range'_1.1 mem).1; omega
  have := ok.2 m _ (by rw [dataOf_salted]; simp only [onList, if_pos mem]; rfl)
  rw [coinsBy, if_neg ne]
  exact kept_salted keys _ _ _ _ this

include form starts covers in
theorem start_pointL {a : AheadL} {x} (drawn : x ∈ (aheadLaw honest later links).support) :
    let law := mapFile (fun r => (r.1, r.2.1, (((a.1.1, x.1, a.2.1), 0, r.2.2.1) : KeptS later), fun n => ((x.2 n, a.1.2 n, a.2.2 n) : LinkDrawS later)))
      (startV honest later links v string a.1.1 a.1.2 (familySalted honest later secrets string links (coinsBy honest a.1.1 a.1.2) keys x a.2.1 a.2.2))
    UnderA ((fileP table law).map (Option.map fun r => (((r.1.1, r.1.2.1, pubA later r.1.2.2), r.2), originA later r.1.2.2, r.1.2.2.1.2.1)))
      (if KeptAll honest later links secrets string (coinsBy honest a.1.1 a.1.2) x then
        (startJL honest v string table a (cutAt (fun _ _ => ∅) (familyOf honest later links secrets string (coinsBy honest a.1.1 a.1.2) x 0))).map fun made => some (made, (a, x), 0) else PMF.pure none) ∧
    ∀ r, fileP table law (some r) ≠ 0 → GoodA honest later links string secrets r.1.2.2 := by
  intro law
  simp only [law, startV, mapFile_pure]
  simp only [fileP, mapFile, PMF.pure_map, obind, PMF.pure_bind, fileV]
  by_cases ok : startOk honest a.1.1 (saltBoth honest keys a.2.1 (setupHolds honest secrets string (coinsAt honest a.1.1) x.1)).1 ∧
      linksOk honest (dataOf honest a.1.1 a.1.2 (familySalted honest later secrets string links (coinsBy honest a.1.1 a.1.2) keys x a.2.1 a.2.2).2)
  swap
  · erw [if_neg ok]
    simp only [Option.map_none, Option.elim_none, PMF.pure_map]
    exact ⟨UnderA.abort _, fun r ne => (ne (by simp)).elim⟩
  obtain ⟨hr, all⟩ := kept_all form starts covers drawn ok
  have shown := fun hashes => both_shown (protocol honest.first) string a.1.1 a.2.1 hashes (honest.committers honest.first secrets x.1) covers (fit_of honest string secrets form.toSmall starts hr _) ok.1
  erw [if_pos ok, if_pos all]
  simp only [Option.map_some, Option.elim_some]
  erw [DOA.bind_assoc, onTable_bind]
  constructor
  · simp only [PMF.map_bind, startJL, PMF.map_comp, familyOf, Function.update_self]
    refine Twin.UnderA.bind _ fun z _ => ?_
    obtain ⟨-, files, now, -⟩ := shown z.1
    erw [PMF.pure_map]
    dsimp only [Function.comp]
    split_ifs with functional
    · erw [List.append_nil] at functional
      refine le_of_eq_underA (congrArg PMF.pure ?_)
      simp only [pubA, originA, labelsAt, saltsAt', Option.map_some, if_true]
      erw [List.append_nil, add_same functional fun e => now.mem_iff, ← files]
      rfl
    · exact UnderA.abort _
  · intro r mass
    obtain ⟨y, mem, e⟩ := (PMF.mem_support_map_iff _ _ _).1 mass
    obtain ⟨z, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 mem
    split_ifs at e
    obtain rfl := Option.some.inj e
    obtain ⟨-, -, -, copies⟩ := shown z.1
    have each := fun mode c a' (b : c ≤ (protocol mode).model.copies) => (congrArg (fun p : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => OnShelf p.1 string p.2 (coinsAt honest a.1.1) _ _ _ c)
      (form.oneRelease mode secrets x.1)).mpr (copies c a' ((congrArg (·.1.model.copies) (form.oneRelease mode secrets x.1) :) ▸ b))
    exact ⟨(PMF.mem_support_map_iff _ _ _).2 ⟨x, drawn, if_pos all⟩, Nat.zero_le _,
      fun _ => ⟨rfl, rfl, rfl, fun mode c a b => (each mode c a b).1, fun mode c a b => (each mode c a b).2.1, fun mode c a b => (each mode c a b).2.2⟩, fun ne => (ne rfl).elim⟩

include form starts covers in
theorem start_viewsL : UnderA ((fileP table (startAS honest later links v secrets string S keys)).map (Option.map fun r => (((r.1.1, r.1.2.1, pubA later r.1.2.2), r.2), originA later r.1.2.2, r.1.2.2.1.2.1)))
      ((aheadLawL links S keys).bind fun a => obind (keptLaw (aheadLaw honest later links) (KeptAll honest later links secrets string (coinsBy honest a.1.1 a.1.2)) id) fun x =>
        (startJL honest v string table a (cutAt (fun _ _ => ∅) (familyOf honest later links secrets string (coinsBy honest a.1.1 a.1.2) x 0))).map fun made => some (made, (a, x), 0)) ∧
    ∀ r, fileP table (startAS honest later links v secrets string S keys) (some r) ≠ 0 → GoodA honest later links string secrets r.1.2.2 := by
  have bind {A B : Type} (p : PMF A) (f : A → FileLaw B) : fileP table (p.bind f) = p.bind fun a => fileP table (f a) := PMF.bind_bind _ _ _
  simp only [startAS, bind]
  constructor
  · simp only [aheadLawL, obind, keptLaw, PMF.bind_bind, PMF.map_bind, PMF.bind_map]
    refine Twin.UnderA.bind _ fun ω _ => ?_
    rw [PMF.bind_comm]
    refine Twin.UnderA.bind _ fun σ₀ _ => ?_
    rw [PMF.bind_comm]
    refine Twin.UnderA.bind _ fun σ _ => Twin.UnderA.bind _ fun x drawn => ((start_pointL v table form starts covers (a := (ω, σ₀, σ)) drawn).1).trans (le_of_eq_underA ?_)
    dsimp only [Function.comp]
    split_ifs <;> rfl
  · intro r mass
    obtain ⟨ω, -, mass⟩ := (PMF.mem_support_bind_iff _ _ _).1 mass
    obtain ⟨x, drawn, mass⟩ := (PMF.mem_support_bind_iff _ _ _).1 mass
    obtain ⟨σ₀, -, mass⟩ := (PMF.mem_support_bind_iff _ _ _).1 mass
    obtain ⟨σ, -, mass⟩ := (PMF.mem_support_bind_iff _ _ _).1 mass
    exact (start_pointL v table form starts covers (a := (ω, σ₀, σ)) drawn).2 r mass

variable (members : Batch T.Mode → List (ClientRequest × Bool)) (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
  (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = [])

include form formL starts texts may in
theorem draft_viewsL {k} (good : GoodA honest later links string secrets k) {b} (okb : ok b) (t : Table) :
    UnderA ((fileP t (draftLaw (T := livesTypes later) (honest.lives later links) S' v side k.1.2.2 b)).map (Option.map fun r => ((trim (protocol b.mode).slots r.1.1, r.1.2), r.2)))
      ((labLaw (S' b.mode)).bind fun own => obind (seenL honest later string secrets members side.told (coinsBy honest (originA later k).1.1.1 (originA later k).1.1.2) (originA later k).2 k.1.2.1 b
        (tossesAt own Bd.proof)) fun view => (draftJ (T := T) (protocol := protocol) sizes.oracles v (pubA later k) b own view t).map fun made => some ((made.1, view.2.2), made.2)) := by
  obtain ⟨mass, le, first, after⟩ := good
  obtain ⟨drawn, drawn', kept, kept'⟩ := ahead_mem mass
  by_cases zero : k.1.2.1 = 0
  · simp only [seenL, if_pos zero]
    have runs := runs_of form starts members ok may drawn kept okb
    exact draft_views (form_lives honest later form formL) (first zero) S' v side members b (texts b)
      ⟨runs.1, runs.2.1, lawOf_lives honest later links ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨_, drawn, rfl⟩, runs.2.2.2⟩ t
  · have inside : k.1.2.1 ∈ Set.Icc 1 links := ⟨by omega, le⟩
    have mem : k.1.2.1 ∈ List.range' 1 links := List.mem_range'_1.2 ⟨inside.1, by omega⟩
    have kept := kept' _ mem
    simp only [seenL, if_neg zero, coinsBy] at kept ⊢
    have shelved := after zero
    rw [labelsAt, if_neg zero] at shelved
    exact draft_views_after (formL.after _ inside) shelved S' v side members b (texts b)
      (runs_of (honest := honest.atLink later k.1.2.1) (formL.after _ inside) starts members ok may (drawn' _ mem) kept okb) t

theorem cutKept_same {W : Type} (p : Protocol W Safeguard Verdict) (l a kept) : cutKept (p.via l a) kept = cutKept p kept := by
  unfold cutKept
  rw [copyShape_via]

include formL starts covers in
theorem link_pointL {k} (good : GoodA honest later links string secrets k) {n} (one : 1 ≤ n) (le : n ≤ links) (t : Table) :
    Under ((fileP t (linkAhead (linkAtS honest later v secrets string keys) k n)).map (Option.map fun r => (((r.1.1, pubA later r.1.2), r.2), originA later r.1.2, r.1.2.1.2.1)))
      ((linkJ honest later v string (joinL linkOwn k.1.1.1 (k.2 n).2.1) (joinS linkOwnS k.1.1.2.2 (k.2 n).2.2)
        (cutAt (fun _ _ => ∅) (familyOf honest later links secrets string (coinsBy honest (originA later k).1.1.1 (originA later k).1.1.2) (originA later k).2 n)) t).map fun made => (made, originA later k, n)) ∧
    ∀ r, fileP t (linkAhead (linkAtS honest later v secrets string keys) k n) (some r) ≠ 0 → GoodA honest later links string secrets r.1.2 := by
  have inside : n ∈ Set.Icc 1 links := ⟨one, le⟩
  have mem : n ∈ List.range' 1 links := List.mem_range'_1.2 ⟨one, by omega⟩
  have ne : n ≠ 0 := by omega
  have drawn := (ahead_mem good.1).2.1 n mem
  simp only [linkAhead, linkAtS, fileLV, fileP, mapFile, PMF.pure_map, obind, PMF.pure_bind]
  by_cases ok : startOk honest (linkData honest later secrets string keys k.1.1 n (k.2 n)).1 (linkData honest later secrets string keys k.1.1 n (k.2 n)).2.1
  swap
  · simp only [if_neg ok, Option.map_none, Option.elim_none, PMF.pure_map]
    exact ⟨Under.abort _, fun r ne => (ne (by simp)).elim⟩
  have coins : coinsOf (anchorShapes (later.after honest.first)) (joinL linkOwn k.1.1.1 (k.2 n).2.1) = coinsAt honest (joinL linkOwn k.1.1.1 (k.2 n).2.1) := congrArg (coinsOf · _) (anchorShapes_via _ _ _)
  have fit := fit_of (honest.atLink later n) string secrets (formL.after n inside).toSmall starts drawn (coinsAt honest (joinL linkOwn k.1.1.1 (k.2 n).2.1))
  have shown := fun hashes => both_shown (later.after honest.first) string (joinL linkOwn k.1.1.1 (k.2 n).2.1) (joinS linkOwnS k.1.1.2.2 (k.2 n).2.2) hashes
    ((honest.afterLink later n (k.2 n).1).committers honest.first secrets k.1.1.2.1) covers
  have shown' := fun hashes => link_shown (later.after honest.first) string (joinL linkOwn k.1.1.1 (k.2 n).2.1) (joinS linkOwnS k.1.1.2.2 (k.2 n).2.2) hashes
    ((honest.afterLink later n (k.2 n).1).committers honest.first secrets k.1.1.2.1) covers
  simp only [coins, cutKept_same] at shown shown'
  simp only [if_pos ok, Option.map_some, Option.elim_some]
  erw [DOA.bind_assoc, DOA.bind_assoc, onTable_bind]
  constructor
  · simp only [PMF.map_bind, linkJ, PMF.map_comp, familyOf, Function.update_of_ne ne, objectsOf, if_pos mem, coinsBy, if_neg ne]
    rw [PMF.map]
    refine Under.bind_left _ fun z _ => ?_
    obtain ⟨-, files, -, -⟩ := shown z.1 fit ok
    have now := shown' z.1 fit ok
    erw [PMF.pure_map]
    dsimp only [Function.comp]
    split_ifs with functional
    · refine fun a => le_trans (le_of_eq (congrArg (fun o => PMF.pure o (some a)) ?_)) (Under.pure _ a)
      simp only [pubA, originA, labelsAt, saltsAt', Option.map_some, if_neg ne]
      erw [add_same functional fun e => now.mem_iff, ← files]
      rfl
    · exact Under.abort _
  · intro r mass
    obtain ⟨y, mem', e⟩ := (PMF.mem_support_map_iff _ _ _).1 mass
    obtain ⟨z, -, mem'⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem'
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 mem'
    split_ifs at e
    obtain rfl := Option.some.inj e
    obtain ⟨-, -, -, copies⟩ := shown z.1 fit ok
    have release := fun mode => (formL.after n inside).oneRelease mode secrets (k.1.1.2.1, (k.2 n).1)
    have each := fun mode c a' (b : c ≤ (later.after mode).model.copies) => (congrArg (fun p : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers =>
      OnShelf p.1 string p.2 (coinsAt honest (joinL linkOwn k.1.1.1 (k.2 n).2.1)) _ _ _ c) (release mode)).mpr (copies c a' ((congrArg (·.1.model.copies) (release mode) :) ▸ b))
    refine ⟨good.1, le, fun zero => (ne zero).elim, fun _ => ?_⟩
    simp only [pubA, originA, labelsAt, saltsAt', if_neg ne]
    exact ⟨rfl, rfl, rfl, fun mode c a b => (each mode c a b).1, fun mode c a b => (each mode c a b).2.1, fun mode c a b => (each mode c a b).2.2⟩

/-- **MakerViewsL at the salted maker ahead.** -/
def makerViewsL : MakerViewsL (renderL honest later links v string S S' keys sizes.oracles table)
    (fun a => keptLaw (aheadLaw honest later links) (KeptAll honest later links secrets string (coinsBy honest a.1.1 a.1.2)) id)
    (fun a => familyOf honest later links secrets string (coinsBy honest a.1.1 a.1.2)) (fun a => seenL honest later string secrets members side.told (coinsBy honest a.1.1 a.1.2))
    (fun mode => (protocol mode).slots) (makerAS honest later links v secrets string S S' side keys) (linkAhead (linkAtS honest later v secrets string keys)) table ok links where
  pub := pubA later
  origin := originA later
  life k := k.1.2.1
  good := GoodA honest later links string secrets
  started := (start_viewsL v S table form starts covers).2
  start := (start_viewsL v S table form starts covers).1
  draft _ good _ okb t := draft_viewsL v S' form formL starts side members texts ok may good okb t
  linked _ good _ one le t := (link_pointL v formL starts covers good one le t).2
  link _ good _ one le t := (link_pointL v formL starts covers good one le t).1

include form formL starts covers texts may in
/-- **World I at the salted maker ahead lies under J but for overload.** -/
theorem makerAS_slack {leak bounds opens} {hides : honest.Hides leak admits bounds} {budget : LinkBudget} (same : links = budget.links) (linked : honest.HidesLinks later hides budget.links opens)
    (room : budget.links * opens ≤ bounds.spare) (told)
    (under : ∀ coins x, keptLaw (aheadLaw honest later budget.links) (KeptAll honest later budget.links secrets string coins) id (some x) ≠ 0 → ∀ life ≤ budget.links, ∀ b, ok b → ∀ tosses,
      Under (seenL honest later string secrets members side.told coins x life b tosses) ((livesOf linked string).online told life (familyOf honest later budget.links secrets string coins x life) b tosses))
    (slots programmed) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b) (adversary) {n most : ℕ} (few : n ≤ most) (event) :
    (∑' a, Set.indicator event (fun a => (((draftedI (Mode := T.Mode) ((honest.lives later budget.links).drafter) programmed (makerAS honest later budget.links v secrets string S S' side keys) table
      (fun mode => (protocol mode).slots) slots).withLinks (linkI programmed (linkAhead (K := KeptS later) (linkAtS honest later v secrets string keys))) budget).experiment scheduler adversary n).run (some a)) a) ≤
      eventProbability (idealL linked string (renderL honest later budget.links v string S S' keys sizes.oracles table) ((honest.lives later budget.links).drafter)
        (fun mode => (protocol mode).slots) slots told budget scheduler adversary n) event +
        (budget.links + 1 : ℕ) * overload (protocol honest.first).model.copies bounds.serves (min most budget.batches) := by
  subst same
  exact slackL (renderL honest later budget.links v string S S' keys sizes.oracles table) _ _ _ told linked room starts (fun a => coinsBy_same honest a.1.1 a.1.2) programmed (fun _ => rfl)
    (makerViewsL v S S' table form formL starts covers side members texts ok may) (fun a => under _) fits adversary few event

end FlashProve.Compiler.Twin2
