-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartClose.lean: the start's file at the maker with fresh salts fits the prescribed values and is dark, but for startApart + m · startNew.
-/
import Hide.Twin2.StartGroveOk
import Hide.Twin2.LostSide
import Hide.Twin2.StartLaid
import Hide.Twin2.Sum

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}

/-- The draws of the start, as drawn gives them. -/
abbrev drawsOf (z : Twin.Drawn T.Randomness (ℕ × Tr) At) : (At → Digest) × T.Randomness × Salts2 := (z.2.2, z.1, ofSalts z.2.1)

/-- The entries of the start's file. -/
def startEntries (honest : Honest protocol Secrets Tape Report) (secrets : Secrets) (string : List Bytes) (keys : List HeldKey) (hashes : Bytes × Bytes)
    (z : Twin.Drawn T.Randomness (ℕ × Tr) At) : Entries :=
  (fileOfDraws honest secrets string keys (drawsOf z) hashes).now ++ (fileOfDraws honest secrets string keys (drawsOf z) hashes).shut

variable {admits} {sizes : ProverSizes} (form : honest.Form admits sizes) {secrets : Secrets} {string : List Bytes} (starts : honest.Starts secrets string) {keys : List HeldKey}
  (side : Side protocol Report)

include form starts in
/-- **The start misfits rarely**, given the grove and the layout, in any box with room. -/
theorem start_misfit_from {pos : Finset ((ℕ × Tr) × ℕ × ℕ)} {n M : ℕ} {δ : ℝ≥0∞} (big : 2 ^ 40 < M) (room : (protocol honest.first).model.copies < M) (S' : T.Mode → Finset Bd)
    (ok : (startGrove (protocol honest.first) (heldsOf honest secrets string) (protocol honest.first).model.copies sizes.oracles sizes.start).Ok (lawOf honest.sample) (startKeys keys)
      (startTrees (protocol honest.first).model.copies sizes.oracles) pos sizes.start δ)
    (laid : ∀ (h : Hash) (z : Twin.Drawn T.Randomness (ℕ × Tr) At), startOk honest z.2.2 (heldOfDraws honest secrets string keys (drawsOf z)).1 →
      Twin.drawn (lawOf honest.sample) (startKeys keys) (box M) z ≠ 0 →
      (startLayout (protocol honest.first) (heldsOf honest secrets string) (protocol honest.first).model.copies sizes.oracles sizes.start keys ((preOf (protocol honest.first)).evaluate h)).At
        (startTrees (protocol honest.first).model.copies sizes.oracles) (box M) sizes.start n
        ((startEntries honest secrets string keys ((preOf (protocol honest.first)).evaluate h) z).map (·.1)) z)
    (values : List (BitString × Digest)) :
    eventProbability (fileO (fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input)
      (makerS honest (box M) S' unasked (startOk honest) secrets string side keys).start) (Misfit (HasUse [6, 23, 24, 26]) []) ≤
      startApart (protocol honest.first).model.copies n (startTrees (protocol honest.first).model.copies sizes.oracles).length pos.card sizes.start δ +
        (values.length + sizes.start : ℕ) * startNew (protocol honest.first).model.copies n (startTrees (protocol honest.first).model.copies sizes.oracles).length pos.card sizes.start δ := by
  obtain ⟨names, pre⟩ := names_le form starts
  obtain ⟨model, safeguard⟩ := roomy_of_small honest form.toSmall starts big
  refine start_misfit_of honest (box M) S' unasked (startOk honest) secrets string side keys _ (m := values.length + sizes.start)
    (fun z nz => (pre_sparse honest unasked (sparse_values _ string values) pre z nz).mono (by omega)) fun h mid sparse => ?_
  rw [startDraws_eq, event_map, add_comm]
  have laid' := laid h
  generalize (preOf (protocol honest.first)).evaluate h = hashes at laid' ⊢
  have blind : ∀ y (r : T.Randomness) (ω ω' : At → Digest), (∀ b, b ≠ At.seal 1 y → ω' b = ω b) →
      coinsOf (anchorShapes (protocol honest.first)) ω' = coinsOf (anchorShapes (protocol honest.first)) ω := fun y r ω ω' same => coinsAt_seal honest same
  have two : 1 < M := lt_trans (by norm_num) big
  refine (event_support _ (F := {z | z ∈ {z | startOk honest z.2.2 (heldOfDraws honest secrets string keys (drawsOf z)).1} ∧
    ¬ (Fits (startEntries honest secrets string keys hashes z) mid ∧ ∀ e ∈ startEntries honest secrets string keys hashes z, Quiet4 e.1)}) fun z _ m => m).trans ?_
  refine laid_misfit (protocol := protocol honest.first) (M := M)
    (startLayout (protocol honest.first) (heldsOf honest secrets string) (protocol honest.first).model.copies sizes.oracles sizes.start keys hashes)
    (fun z => (startEntries honest secrets string keys hashes z).map (·.1)) hashes
    (fun s z => (((heldsOf honest secrets string z.1 (coinsOf (anchorShapes (protocol honest.first)) z.2.2))[s]?).map fun h => (h.attempts false).1).getD []) ok
    laid' ?_ room two model safeguard ?_ (startEntries honest secrets string keys hashes) (fun _ => rfl) sparse
  · intro z
    rfl
  · intro y r σ ω ω' same
    simp only [blind y r ω ω' same]

/-! ## The layout's premises -/

/-- On a table that answers all, a program gives its value and asks nothing new. -/
theorem runL_total {α : Type} (h : Hash) : ∀ p : DeterministicOracleAlgorithm α,
    (p.evaluate h, (fun x => some (h x) : Table), []) ∈ (runL (p.withValues fun _ => none) fun x => some (h x)).support
  | .done _ => (PMF.mem_support_pure_iff _ _).2 rfl
  | .query x next => by
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(h x, fun x => some (h x)), ?_, (PMF.mem_support_map_iff _ _ _).2 ⟨_, runL_total h (next (h x)), ?_⟩⟩
    · rw [answer_of_some (d := h x) rfl]; exact (PMF.mem_support_pure_iff _ _).2 rfl
    · simp only [reduceCtorEq, if_false, List.nil_append]; rfl

theorem laid_perm {V K A : Type} {g : Grove V K A} {L : Layout g} {trees S N n} {a b : List BitString} {z} (p : a.Perm b) (laid : L.At trees S N n b z) : L.At trees S N n a z :=
  ⟨laid.kept, laid.wood, laid.few, p.trans laid.perm, laid.others, laid.owned, laid.meet⟩

include form starts in
theorem start_fits (nodup : keys.Nodup) (covers : Covers keys (protocol honest.first).model.copies sizes.oracles)
    (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) (h : Hash) (z : Twin.Drawn T.Randomness (ℕ × Tr) At)
    (ok : startOk honest z.2.2 (heldOfDraws honest secrets string keys (drawsOf z)).1)
    (nz : Twin.drawn (lawOf honest.sample) (startKeys keys) (box (startBound sizes (protocol honest.first).model.copies)) z ≠ 0) :
    Fits' (protocol honest.first) (heldsOf honest secrets string) sizes.oracles sizes.start keys ((preOf (protocol honest.first)).evaluate h) sizes.states
      (box (startBound sizes (protocol honest.first).model.copies)) z := by
  obtain ⟨hr, rest⟩ := both_pos nz
  obtain ⟨hu, hω⟩ := both_pos rest
  have hσ : ofSalts z.2.1 ∈ (saltsLaw keys).support := by rw [saltsLaw_eq]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, hu, rfl⟩
  have neat := start_neat form starts (fun _ => none) (fun x => some (h x)) nodup drawn (fun _ _ => rfl) z.2.2 hω z.1 hr _ hσ _ (runL_total h (preOf (protocol honest.first))) ok
  obtain ⟨model, safeguard⟩ := roomy_of_small honest form.toSmall starts (Nat.lt_succ_self (2 ^ 40))
  have each := (form.offline secrets string (coinsOf (anchorShapes (protocol honest.first)) z.2.2) starts z.1 hr).2
  refine ⟨fun s => lowWidth_pos ?_, fun s p hp => ?_, fun s held e => ?_, covers, ok, neat.2.1, neat.1⟩
  · unfold anchorShapes
    split_ifs
    · exact model.anchor.1
    · cases e : (protocol honest.first).safeguard with
      | none => exact model.anchor.1
      | some part => exact (safeguard part e).anchor.1
  · have found : ∃ held, (heldsOf honest secrets string z.1 (coinsOf (anchorShapes (protocol honest.first)) z.2.2))[s]? = some held := by
      rcases (partAt_lt hp).1 with rfl | rfl
      · exact ⟨_, rfl⟩
      · simp only [partAt, one_ne_zero, if_false, if_true, Option.mem_def, Option.map_eq_some_iff] at hp
        obtain ⟨part, mem, -⟩ := hp
        refine ⟨((honest.committers honest.first secrets z.1).safeguard part mem).held string (coinsOf (anchorShapes (protocol honest.first)) z.2.2 1), ?_⟩
        simp only [heldsOf, Honest.held, Protocol.Committers.held]
        rw [pelim_of_eq mem]
        rfl
    obtain ⟨held, e⟩ := found
    obtain ⟨p', hp', like⟩ := like_at _ _ _ e
    obtain rfl : p' = p := Option.mem_unique hp' hp
    obtain ⟨a, b, -, -, d, f⟩ := each held (List.mem_of_getElem? e)
    exact ⟨held, e, like, ⟨a.2.1, fun τ => (a.2.2 τ).2.2, b.2.2.2.1⟩, like.copies.symm.trans d, fun c one le => f c one (like.copies ▸ le), fun τ => (a.2.2 τ).2.1⟩
  · obtain ⟨p, hp, -⟩ := like_at _ _ _ e
    rw [Option.mem_def.1 hp]; rfl

include form starts in
/-- **The start's file fits the prescribed values and is dark, but for the error.** -/
theorem start_misfit {leak bounds} (hides : honest.Hides leak admits bounds) (nodup : keys.Nodup) (covers : Covers keys (protocol honest.first).model.copies sizes.oracles)
    (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) (values : List (BitString × Digest)) :
    eventProbability (fileO (fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input)
      (makerAt honest sizes secrets string side keys).start) (Misfit (HasUse [6, 23, 24, 26]) []) ≤
      startApart (protocol honest.first).model.copies (2 * (sizes.states + 2)) (startTrees (protocol honest.first).model.copies sizes.oracles).length (startPos sizes.oracles sizes.start).card
          sizes.start bounds.guess +
        (values.length + sizes.start : ℕ) * startNew (protocol honest.first).model.copies (2 * (sizes.states + 2)) (startTrees (protocol honest.first).model.copies sizes.oracles).length
          (startPos sizes.oracles sizes.start).card sizes.start bounds.guess := by
  have big : 2 ^ 40 < startBound sizes (protocol honest.first).model.copies := lt_of_lt_of_le (by norm_num) (Nat.le_add_left (2 ^ 97) _)
  have room : (protocol honest.first).model.copies < startBound sizes (protocol honest.first).model.copies :=
    lt_of_lt_of_le (by omega) (Nat.le_add_right (sizes.moves + sizes.start + sizes.oracles + (protocol honest.first).model.copies + 2) _)
  refine start_misfit_from form starts side big room _ (startGrove_ok hides form.toSmall starts covers sizes.start) (fun h z ok nz => ?_) values
  have laid := start_laid (start_fits form starts nodup covers drawn h z ok nz) fun kept listed => startWood_ok form.toSmall starts keys _ (both_pos nz).1 kept listed
  refine laid_perm ?_ laid
  have := (split_perm (classOf honest z.2.2 (heldOfDraws honest secrets string keys (drawsOf z)).1)
    (labRun z.2.2 (bothHeld (protocol honest.first) (heldOfDraws honest secrets string keys (drawsOf z)).1 ((preOf (protocol honest.first)).evaluate h))).2).map (·.1)
  rw [logEntries, logEntries, logEntries, List.map_map] at this
  exact this

include form starts in
/-- **The premise of lost_all on the start**: failed searches and misfits. -/
theorem start_small {leak bounds} (hides : honest.Hides leak admits bounds) (nodup : keys.Nodup) (covers : Covers keys (protocol honest.first).model.copies sizes.oracles)
    (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) (values : List (BitString × Digest)) :
    2 * ((sizes.states : ℝ≥0∞) / 2 ^ 369) + eventProbability (fileO (fun input => (stringValues (protocol honest.first).randomString string input).orElse fun _ => values.lookup input)
      (makerAt honest sizes secrets string side keys).start) (Misfit (HasUse [6, 23, 24, 26]) []) ≤
      startError bounds.guess sizes (protocol honest.first).model.copies (values.length + sizes.start) :=
  (add_le_add le_rfl (start_misfit form starts side hides nodup covers drawn values)).trans
    (start_le (by omega) (by simp [startTrees, treesOf]; omega) ((card_startPos _ _).trans_eq (by ring)) le_rfl)

end FlashProve.Compiler.Twin2
