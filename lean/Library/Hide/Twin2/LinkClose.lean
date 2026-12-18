-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkClose.lean: the late link aborts at a state only by failed searches and misfits: at most the start's error at the inputs known.
-/
import Hide.Twin2.LinkFit
import Hide.Twin2.LinkNew

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report} {secrets : Secrets} {string : List Bytes} {keys : List HeldKey}
  {admits : T.Mode → List ClientRequest → Prop} {sizes : ProverSizes}

/-! ## 1. Searches -/

/-- The moves of a one-time proof at labels. -/
def movesAt (honest : Honest protocol Secrets Tape Report) (secrets : Secrets) (string : List Bytes) (r : T.Randomness) (i : ℕ) (ω : At → Digest) : List (Move (protocol honest.first).Name) :=
  ((honest.held honest.first secrets string (coinsAt honest ω) r)[i]?.map fun held => (heldPlay ω i held).moves).getD []

/-- At joined labels the searches of a proof fail rarely, whatever the randomness is. -/
theorem finds_joined (small : honest.Small admits sizes) (starts : honest.Starts secrets string) {r} (mem : r ∈ (lawOf honest.sample).support) (S : Finset At) (ω₀ : At → Digest) (i : ℕ)
    (tries : ∀ k < sizes.moves, ∀ n < 2 ^ 64, At.proof i false (.try k n) ∈ S) :
    eventProbability (labLaw S) {ω | ¬ HashCore.Hide.Twin2.Finds (joinL linkOwn ω₀ ω) (At.proof i false) (movesAt honest secrets string r i (joinL linkOwn ω₀ ω)) 0} ≤ sizes.states / 2 ^ 369 := by
  have := finds_le (p := Addr.labLaw S) (i := At.proof i false) (fun _ _ _ e => by cases e; rfl) (g := fun _ => 1) (moves := fun ω => movesAt honest secrets string r i (joinL linkOwn ω₀ ω))
    (M := min sizes.moves sizes.states) (fun _ _ _ _ => rfl) (fun ω w n d => ?_) (fun ω _ => ?_) fun k lt n lt' => labLaw_resamples (tries k (lt.trans_le (min_le_left ..)) n lt')
  · rw [Prob.expect_const, ← mul_div_assoc, mul_one] at this
    refine le_trans (le_of_eq ?_) (this.trans (ENNReal.div_le_div_right (Nat.cast_le.2 (min_le_right sizes.moves sizes.states)) _))
    rw [event_eq_avg]
    refine tsum_congr fun ω => congrArg _ ?_
    have same : ∀ m : List (Move (protocol honest.first).Name), HashCore.Hide.Twin2.Finds (joinL linkOwn ω₀ ω) (At.proof i false) m 0 ↔ HashCore.Hide.Twin2.Finds ω (At.proof i false) m 0 := fun m =>
      (finds_congr (ω' := ω) (fun _ _ => (if_pos trivial).symm) m 0).symm.trans (finds_congr (fun _ _ => rfl) m 0)
    simp only [Set.mem_setOf_eq, same, one_mul, ite_not]
  · have join : ∀ inst : DecidableEq At, joinL linkOwn ω₀ (@Function.update _ _ inst ω (At.proof i false (.try w n)) d) =
        Function.update (joinL linkOwn ω₀ ω) (At.proof i false (.try w n)) d := fun _ => funext fun a => by
      by_cases e : a = At.proof i false (.try w n)
      · subst e; simp [joinL, linkOwn]
      · simp [joinL, e]
    simp only [join]
    generalize joinL linkOwn ω₀ ω = ω
    have tree (s) : TL.of (Function.update ω (At.proof i false (.try w n)) d) (At.anchor s) 0 = TL.of ω (At.anchor s) 0 := by simp [TL.of]
    have coins : coinsAt honest (Function.update ω (At.proof i false (.try w n)) d) = coinsAt honest ω := funext fun s => by simp [coinsAt, coinsOf, tree]
    have tosses := blind_tosses (i := At.proof i false) (fun _ _ _ _ => nofun) ω w n d
    simp only [movesAt, heldPlay] at tosses ⊢
    convert congrArg₂ (fun c τ => ((honest.held honest.first secrets string c r)[i]?.map fun held => (held.play τ).moves).getD []) coins tosses
  · generalize joinL linkOwn ω₀ ω = ω
    simp only [movesAt]
    cases found : (honest.held honest.first secrets string (coinsAt honest ω) r)[i]? with
    | none => exact ⟨trivial, Nat.zero_le _⟩
    | some held =>
      obtain ⟨⟨-, regular, few⟩, -⟩ := (small.offline secrets string _ starts r mem).2 held (List.mem_of_getElem? found)
      obtain ⟨new, e, r⟩ := regular_moves (tossesAt ω (At.proof i false)) [held.anchor, held.sealed] _ _ _ [] [] regular
      exact ⟨(congrArg (RegularMoves · 0) e).mpr r, le_min ((List.length_filterMap_le ..).trans (few _).1) ((works_le_states _ _).trans (few _).2.1)⟩

/-- With salts that can be drawn, kept first attempts whose searches find their numbers pass the cut. -/
theorem salted_ok (form : honest.Form admits sizes) (starts : honest.Starts secrets string) (nodup : keys.Nodup) {r σ} (hr : r ∈ (lawOf honest.sample).support)
    (hσ : σ ∈ (saltsLaw keys).support) (ω : At → Digest) (kept : KeptData honest (ω, saltBoth honest keys σ (heldOf honest secrets string ω r)))
    (finds : ∀ i < 2, HashCore.Hide.Twin2.Finds ω (At.proof i false) (movesAt honest secrets string r i ω) 0) :
    startOk honest ω (saltBoth honest keys σ (heldOf honest secrets string ω r)).1 := by
  have stable : ((lawOf honest.sample).map (heldOf honest secrets string ω)).bind (fun x => (saltsLaw keys).map fun σ => saltBoth honest keys σ x) =
      (lawOf honest.sample).map (heldOf honest secrets string ω) := by
    have each := fun i => held_stable (p := (lawOf honest.sample).map (heldOf honest secrets string ω)) i nodup fun replace r =>
      FreshIn.stable (form.saltsOffline secrets string (coinsAt honest ω) i replace r)
    refine Eq.trans (congrArg (PMF.bind _) (funext fun x => ?_)) ((each 0).then (each 1)).law
    simp only [saltsLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp]; rfl
  have mem : saltBoth honest keys σ (heldOf honest secrets string ω r) ∈ ((lawOf honest.sample).map (heldOf honest secrets string ω)).support := by
    rw [← stable]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩, (PMF.mem_support_map_iff _ _ _).2 ⟨σ, hσ, rfl⟩⟩
  obtain ⟨r', hr', same⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
  intro entry inside
  have found := List.mem_zipIdx_iff_getElem?.1 inside
  have other := found
  rw [← same] at other
  simp only [heldOf, List.getElem?_map, Option.map_eq_some_iff] at other
  obtain ⟨held', found', e'⟩ := other
  obtain ⟨p, hp, -⟩ := like_at _ _ _ found'
  have two := (partAt_lt hp).1
  refine ⟨e' ▸ ((form.offline secrets string _ starts r' hr').2 held' (List.mem_of_getElem? found')).1.2.1, ?_, kept entry inside⟩
  have get := salted_get (protocol honest.first) keys (honest.held honest.first secrets string (coinsAt honest ω) r) σ two
  obtain ⟨held, here, e⟩ := Option.map_eq_some_iff.1 (get.symm.trans found)
  have regular := ((form.offline secrets string _ starts r hr).2 held (List.mem_of_getElem? here)).1.2.1
  have := finds entry.2 (by omega)
  simp only [movesAt, here, Option.map_some, Option.getD_some, heldPlay] at this
  rw [← e, heldPlay, play_saltHeld, play_trim regular]
  exact this

/-! ## 2. The late link at a state -/

variable {later : LinkStrategies protocol Secrets Tape} {links n : ℕ} (formLinks : honest.FormLinks later links admits sizes) (one : 1 ≤ n) (le : n ≤ links)
  (starts : honest.Starts secrets string) (nodup : keys.Nodup) {v : BitString → Option Digest} {k : KeptS later}
  (tagged : startDraws honest (box (startBound sizes (protocol honest.first).model.copies)) keys k.1 ≠ 0)

include formLinks one le starts nodup tagged in
/-- **The late link is cut** only where a search fails. -/
theorem link_cut : ((linkDrawsS later (box (startBound sizes (protocol honest.first).model.copies)) keys).map (linkAtS' honest later v secrets string keys k n)) none ≤
    2 * ((sizes.states : ℝ≥0∞) / 2 ^ 369) := by
  obtain ⟨ω₀, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 tagged
  obtain ⟨r, hr, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨σ₀, hσ₀, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  have tries : ∀ i < 2, ∀ a < sizes.moves, ∀ b < 2 ^ 64, At.proof i false (.try a b) ∈ box (startBound sizes (protocol honest.first).model.copies) := fun i two a lt b lt' =>
    mem_box ⟨by unfold startBound; omega, by unfold startBound; omega, by unfold startBound; omega⟩
  generalize box (startBound sizes (protocol honest.first).model.copies) = S at tries
  have at_ : ∀ fresh ∈ (lawOf later.draw).support, (r, fresh) ∈ (lawOf (honest.atLink later n).sample).support := fun fresh hf => by
    rw [lawOf_atLink]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨r, hr, (PMF.mem_support_map_iff _ _ _).2 ⟨fresh, hf, rfl⟩⟩
  let E (i : ℕ) : Set (LinkDrawS later) := {x | x.1 ∈ (lawOf later.draw).support ∧ ¬ HashCore.Hide.Twin2.Finds (joinL linkOwn ω₀ x.2.1) (At.proof i false)
    (movesAt (honest.atLink later n) secrets string (r, x.1) i (joinL linkOwn ω₀ x.2.1)) 0}
  have each : ∀ i < 2, eventProbability (linkDrawsS later S keys) (E i) ≤ sizes.states / 2 ^ 369 := fun i two => both_le_fst fun fresh => both_le fun σ => by
    by_cases hf : fresh ∈ (lawOf later.draw).support
    · exact (event_support _ fun ω _ h => h.2).trans (finds_joined (formLinks.after n ⟨one, le⟩).toSmall starts (at_ fresh hf) S ω₀ i (tries i two))
    · exact (event_support _ (F := ∅) fun ω _ h => (hf h.1).elim).trans (by simp [eventProbability])
  rw [← PMF.toOuterMeasure_apply_singleton, two_mul]
  refine le_trans (le_of_eq (event_map _ _ _)) ((event_or _ (E := E 0) (E' := E 1) fun x cut nz => ?_).trans (add_le_add (each 0 (by omega)) (each 1 (by omega))))
  obtain ⟨hf, rest⟩ := both_pos nz
  by_contra no
  have finds : ∀ i < 2, HashCore.Hide.Twin2.Finds (joinL linkOwn ω₀ x.2.1) (At.proof i false) (movesAt (honest.atLink later n) secrets string (r, x.1) i (joinL linkOwn ω₀ x.2.1)) 0 := fun i two => by
    by_contra miss
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [no (.inl ⟨hf, miss⟩), no (.inr ⟨hf, miss⟩)]
  have data : (linkData honest later secrets string keys k.1 n x).2.1 =
      (saltBoth (honest.atLink later n) keys (joinS linkOwnS σ₀ x.2.2) (heldOf (honest.atLink later n) secrets string (joinL linkOwn ω₀ x.2.1) (r, x.1))).1 := by
    simp only [linkData, saltBoth, linkHolds, heldOf, coinsAt, anchorShapes_via, ← e]
    rfl
  have labels : (linkData honest later secrets string keys k.1 n x).1 = joinL linkOwn ω₀ x.2.1 := by rw [← e]; rfl
  simp only [Set.mem_preimage, Set.mem_singleton_iff, linkAtS', linkAtS, fileLV] at cut
  split_ifs at cut with kept ok
  · cases cut
  refine ok ?_
  rw [KeptData, data, labels] at kept
  rw [data, labels]
  exact salted_ok (formLinks.after n ⟨one, le⟩) starts nodup (at_ _ hf) (joinS_support hσ₀ (both_pos rest).2) _ kept finds

variable {leak bounds opens} {hides : honest.Hides leak admits bounds} (hidesLinks : honest.HidesLinks later hides links opens) (form : honest.Form admits sizes)
  (covers : Covers keys (protocol honest.first).model.copies sizes.oracles) (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h)
  (kept : honest.KeptOffline honest.first secrets string (coinsAt honest k.1.1) k.1.2.1)

include formLinks one le starts nodup tagged hidesLinks form covers drawn kept in
/-- **The late link misfits rarely** at a table that knows the hashes and, with the hidden entries, at most m inputs. -/
theorem link_misfit {t : Table} (first : Entries) (pre : Asked t ((preOf (protocol honest.first)).withValues v)) {m : ℕ} (sparse : Sparse m (layer t (tableOf first))) :
    eventProbability (fileO t ((linkDrawsS later (box (startBound sizes (protocol honest.first).model.copies)) keys).map (linkAtS' honest later v secrets string keys k n)))
      (Misfit (HasUse [6, 23, 24, 26]) first) ≤
      startApart (protocol honest.first).model.copies (2 * (sizes.states + 2)) (startTrees (protocol honest.first).model.copies sizes.oracles).length (startPos sizes.oracles sizes.start).card
          sizes.start bounds.guess +
        m * startNew (protocol honest.first).model.copies (2 * (sizes.states + 2)) (startTrees (protocol honest.first).model.copies sizes.oracles).length
          (startPos sizes.oracles sizes.start).card sizes.start bounds.guess := by
  refine link_misfit_of _ k n first pre ?_
  obtain ⟨h, hh⟩ := hashesOn_given (honest := honest) (v := v) t
  rw [hh, linkDrawsS_eq _ k.1.2.1, event_map, add_comm]
  have hr : k.1.2.1 ∈ (lawOf honest.sample).support := by
    obtain ⟨ω₀, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 tagged
    obtain ⟨r, hr, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    obtain ⟨σ₀, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    exact e ▸ hr
  obtain ⟨model, safeguard⟩ := roomy_of_small honest form.toSmall starts (Nat.lt_succ_self (2 ^ 40))
  have pos : ∀ s, 0 < lowWidth (anchorShapes (later.after honest.first) s) := fun s => lowWidth_pos (by
    rw [anchorShapes_via]
    unfold anchorShapes
    split_ifs
    · exact model.anchor.1
    · cases e : (protocol honest.first).safeguard with
      | none => exact model.anchor.1
      | some part => exact (safeguard part e).anchor.1)
  have copies : 0 < (later.after honest.first).model.copies := by
    obtain ⟨-, -, -, a, b, -⟩ := (form.offline secrets string (coinsAt honest k.1.1) starts _ hr).2 _ List.mem_cons_self
    exact a
  have held := linkHeld_at hidesLinks formLinks ⟨one, le⟩ starts hr pos (base := k.1.1) (by rw [anchorShapes_via]; exact kept)
  generalize hS : box (startBound sizes (protocol honest.first).model.copies) = S
  generalize hH : (preOf (protocol honest.first)).evaluate h = hashes
  let E : Set (Twin.Drawn (T.Randomness × later.Fresh) (ℕ × Tr) At) := {z | startOk honest (joinL linkOwn k.1.1 z.2.2) (linkData honest later secrets string keys k.1 n (linkOfZ z)).2.1}
  have facts := fun z (m : z ∈ E) nz => link_fits formLinks one le starts nodup covers drawn h tagged (z := z) nz m
  rw [hS, hH] at facts
  have fits : ∀ z ∈ E, Twin.drawn ((lawOf later.draw).map (k.1.2.1, ·)) (startKeys keys) S z ≠ 0 →
      LinkFits (later.after honest.first) (heldsOf (honest.atLink later n) secrets string) sizes.oracles sizes.start sizes.states keys hashes k.1.1 k.1.2.2 S z := fun z m nz =>
    ⟨(facts z m nz).2.2, _, _, start_laid (facts z m nz).2.2 fun a b => startWood_ok (formLinks.after n ⟨one, le⟩).toSmall starts keys _ (facts z m nz).2.1 a b⟩
  let own (z : Twin.Drawn (T.Randomness × later.Fresh) (ℕ × Tr) At) : Entries := logEntries ((labRun (joinL linkOwn k.1.1 z.2.2) (bothHeld (later.after honest.first)
    (saltedAt' (later.after honest.first) (heldsOf (honest.atLink later n) secrets string) keys (joinZ k.1.1 k.1.2.2 z)) hashes)).2.filter fun e => linkOwn e.1)
  have inputs : ∀ z, (own z).map (·.1) = linkInputs (later.after honest.first) (heldsOf (honest.atLink later n) secrets string) keys hashes k.1.1 k.1.2.2 z := fun z => List.map_map
  refine (event_support _ (F := {z | z ∈ E ∧ ¬ Fits (own z) (layer t (tableOf first))}) fun z nz bad => ?_).trans
    (misfit_le _ (· ∈ E) own sparse (fun y => ?_) ?_)
  · refine ⟨bad.1, fun good => bad.2 ?_⟩
    have perm := own_perm (classOf honest (joinL linkOwn k.1.1 z.2.2) (linkData honest later secrets string keys k.1 n (linkOfZ z)).2.1)
      (labRun (joinL linkOwn k.1.1 z.2.2) (bothHeld (later.after honest.first) (linkData honest later secrets string keys k.1 n (linkOfZ z)).2.1 hashes)).2
    have same : own z = logEntries ((labRun (joinL linkOwn k.1.1 z.2.2) (bothHeld (later.after honest.first) (linkData honest later secrets string keys k.1 n (linkOfZ z)).2.1 hashes)).2.filter
        fun e => linkOwn e.1) := by rw [linkData_join _ n z (facts z bad.1 nz).1]
    rw [← same] at perm
    exact ⟨good.perm perm.symm, fun e me => (link_uses held covers fits bad.1 nz _ (inputs z ▸ List.mem_map_of_mem (perm.subset me))).1⟩
  · simp only [inputs]
    exact link_new held covers copies fits y
  · simp only [inputs]
    exact link_apart held covers copies fits

include formLinks one le starts nodup tagged hidesLinks form covers drawn kept in
/-- **Cut and misfit of the late link**: at most the start's error at the inputs known. -/
theorem link_small {t : Table} (first : Entries) (pre : Asked t ((preOf (protocol honest.first)).withValues v)) {m : ℕ} (sparse : Sparse m (layer t (tableOf first))) :
    ((linkDrawsS later (box (startBound sizes (protocol honest.first).model.copies)) keys).map (linkAtS' honest later v secrets string keys k n)) none +
      eventProbability (fileO t ((linkDrawsS later (box (startBound sizes (protocol honest.first).model.copies)) keys).map (linkAtS' honest later v secrets string keys k n)))
        (Misfit (HasUse [6, 23, 24, 26]) first) ≤
      2 * ((sizes.states : ℝ≥0∞) / 2 ^ 369) + (startApart (protocol honest.first).model.copies (2 * (sizes.states + 2)) (startTrees (protocol honest.first).model.copies sizes.oracles).length
          (startPos sizes.oracles sizes.start).card sizes.start bounds.guess +
        m * startNew (protocol honest.first).model.copies (2 * (sizes.states + 2)) (startTrees (protocol honest.first).model.copies sizes.oracles).length
          (startPos sizes.oracles sizes.start).card sizes.start bounds.guess) :=
  add_le_add (link_cut formLinks one le starts nodup tagged) (link_misfit formLinks one le starts nodup tagged hidesLinks form covers drawn kept first pre sparse)

/-- The two parts of a link's bound: what doesn't grow with the inputs known, and what each known input adds. -/
def linkOnce (guess : ℝ≥0∞) (sizes : ProverSizes) (c : ℕ) : ℝ≥0∞ := 2 * ((sizes.states : ℝ≥0∞) / 2 ^ 369) +
  startApart c (2 * (sizes.states + 2)) (startTrees c sizes.oracles).length (startPos sizes.oracles sizes.start).card sizes.start guess
def linkEach (guess : ℝ≥0∞) (sizes : ProverSizes) (c : ℕ) : ℝ≥0∞ := startNew c (2 * (sizes.states + 2)) (startTrees c sizes.oracles).length (startPos sizes.oracles sizes.start).card sizes.start guess

theorem link_sum (guess : ℝ≥0∞) (sizes : ProverSizes) (c all : ℕ) : linkOnce guess sizes c + all * linkEach guess sizes c ≤ startError guess sizes c all := by
  rw [linkOnce, add_assoc]
  exact start_le (by omega) (by simp [startTrees, treesOf]; omega) ((card_startPos _ _).trans_eq (by ring)) le_rfl

omit tagged kept in
include formLinks one le starts nodup hidesLinks form covers drawn in
/-- **The late link's abort in the marked world**, at any state whose tag was drawn and kept and whose table knows the hashes. -/
theorem link_abort {S' side verdictOf} {drafter : Drafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report verdictOf} {table slotsOf slots rowsOf good most t}
    {s : PubL (Σ mode, (protocol mode).Outcome) Report × KeptS later × Entries}
    (knows : Knows (makerSL honest later links v secrets string (box (startBound sizes (protocol honest.first).model.copies)) S' side keys) rowsOf good most t s)
    (functional : Functional (rowsOf s.2.1)) (tagged : startDraws honest (box (startBound sizes (protocol honest.first).model.copies)) keys s.2.1.1 ≠ 0)
    (kept : honest.KeptOffline honest.first secrets string (coinsAt honest s.2.1.1.1) s.2.1.1.2.1) (pre : Asked s.1.table ((preOf (protocol honest.first)).withValues v))
    (rows : ∀ r, fileO s.1.table ((linkDrawsS later (box (startBound sizes (protocol honest.first).model.copies)) keys).map (linkAtS' honest later v secrets string keys s.2.1 n)) (some r) ≠ 0 →
      ∀ e ∈ r.1.again, e ∈ rowsOf s.2.1) :
    markedLink drafter (HasUse [6, 23, 24, 26]) (makerSL honest later links v secrets string (box (startBound sizes (protocol honest.first).model.copies)) S' side keys) table slotsOf slots
      (fun k m => (linkDrawsS later (box (startBound sizes (protocol honest.first).model.copies)) keys).map (linkAtS' honest later v secrets string keys k m)) s n none ≤
      linkOnce bounds.guess sizes (protocol honest.first).model.copies + t * linkEach bounds.guess sizes (protocol honest.first).model.copies := by
  refine (marked_link_le knows functional n rows).trans ?_
  rw [linkOnce, add_assoc]
  exact link_small formLinks one le starts nodup tagged hidesLinks form covers drawn kept _ pre knows.few

end FlashProve.Compiler.Twin2
