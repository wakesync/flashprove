-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RowsRoom.lean: the copies' trees have room in the start's questions and stand in its box.
About definitions, not programs.
-/
import Hide.Twin2.StartClean
import Hide.Twin2.DraftView

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

theorem release_copies {Name Secret : Type} [DecidableEq Name] (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) (string : List Bytes) (hashes : Bytes) (prover : part.Prover) :
    part.copies * (addrs part.copy.2).length ≤ (Addr.labRun ω (releaseA secret part string hashes prover)).2.length := by
  rw [releaseA, labRun_bind, List.length_append, labRun_bind, List.length_append]
  refine le_trans (le_of_eq ?_) ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  rw [labRun_mapM, List.length_flatMap]
  simp only [labRun_build, lift, List.length_map]
  rw [List.map_congr_left (g := fun _ => (addrs part.copy.2).length) fun i _ => by rw [← List.length_map (·.1), log_addrs]]
  simp

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {admits : T.Mode → List ClientRequest → Prop} {sizes : ProverSizes}

theorem rows_card {Weights : Type} (P : Protocol Weights Safeguard Verdict) : (Finset.range (copiesOf P).length ×ˢ Finset.Icc 1 P.model.copies).card ≤ 2 * P.model.copies := by
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]
  refine Nat.mul_le_mul_right _ ?_
  unfold copiesOf
  cases P.safeguard <;> simp

/-- **The copies' trees have at most as many entries as the start has questions.** -/
theorem rows_few (small : honest.Small admits sizes) {secrets : Secrets} {string : List Bytes} (starts : honest.Starts secrets string)
    (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) {r : T.Randomness} (hr : r ∈ (lawOf honest.sample).support) :
    ∑ t ∈ Finset.range (copiesOf (protocol honest.first)).length ×ˢ Finset.Icc 1 (protocol honest.first).model.copies, (addrs (copyShape (protocol honest.first) t.1)).length ≤ sizes.start := by
  obtain ⟨h, hstring⟩ := drawn
  obtain ⟨bound, each⟩ := small.offline secrets string (coinsAt honest default) starts r hr
  have len : (startRun honest secrets string r ((preOf (protocol honest.first)).evaluate h) default).2.length ≤ sizes.start := by
    refine log_length_le default _ ?_
    rw [hstring]
    exact both_fewer _ _ h h _ _ bound
  simp only [startRun, bothA, labRun_bind, labRun_pure, List.append_nil, List.length_append] at len
  have first := release_copies default 0 (protocol honest.first).model string ((preOf (protocol honest.first)).evaluate h).1 (honest.committers honest.first secrets r).model
  rw [Finset.sum_product]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  by_cases none : (protocol honest.first).safeguard = none
  · simp only [copiesOf, none, Option.toList_none, List.map_nil, List.length_singleton, Finset.sum_range_one, copyShape, if_true]
    omega
  · obtain ⟨part, mem⟩ := Option.ne_none_iff_exists'.1 none
    have second := release_copies default 1 part string ((preOf (protocol honest.first)).evaluate h).2 ((honest.committers honest.first secrets r).safeguard part mem)
    have copies : part.copies = (protocol honest.first).model.copies :=
      (each (((honest.committers honest.first secrets r).safeguard part mem).held string (coinsAt honest default 1)) (by
        rw [Honest.held, Protocol.Committers.held, pelim_of_eq mem]; simp)).2.2.2.2.1
    rw [pelim_of_eq mem] at len
    simp only [copiesOf, mem, Option.toList_some, List.map_cons, List.map_nil, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, copyShape, if_true,
      one_ne_zero, if_false, Option.map_some, Option.getD_some, Nat.zero_add]
    rw [copies] at second
    omega

/-- **They stand in the start's box.** -/
theorem rows_inside (small : honest.Small admits sizes) {secrets : Secrets} {string : List Bytes} (starts : honest.Starts secrets string)
    (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) {r : T.Randomness} (hr : r ∈ (lawOf honest.sample).support) :
    ∀ t ∈ Finset.range (copiesOf (protocol honest.first)).length ×ˢ Finset.Icc 1 (protocol honest.first).model.copies, ∀ l ∈ addrs (copyShape (protocol honest.first) t.1),
      At.copy t.1 t.2 (l.ad 0) ∈ box (startBound sizes (protocol honest.first).model.copies) := fun t m l a => by
  have le := (Finset.single_le_sum (f := fun t : ℕ × ℕ => (addrs (copyShape (protocol honest.first) t.1)).length) (fun _ _ => Nat.zero_le _) m).trans (rows_few small starts drawn hr)
  obtain ⟨a1, a2⟩ := Finset.mem_product.1 m
  have two : (copiesOf (protocol honest.first)).length ≤ 2 := by unfold copiesOf; cases (protocol honest.first).safeguard <;> simp
  have b1 := Finset.mem_range.1 a1
  have b2 := (Finset.mem_Icc.1 a2).2
  have big : sizes.start + (protocol honest.first).model.copies + 2 ≤ startBound sizes (protocol honest.first).model.copies := by
    unfold startBound; generalize 2 ^ 97 = x; omega
  exact mem_box ⟨by omega, by omega, ((addrs_below _ a).mono (by omega)).ad (by omega)⟩

end FlashProve.Compiler.Twin2
