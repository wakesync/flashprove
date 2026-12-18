-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RowsRoomL.lean: the row trees of all lives have room in the releases' questions and stand in the start's box.
About definitions, not programs.
-/
import Hide.Twin2.RowsGhostL
import Hide.Twin2.RowsRoom
import Hide.Twin2.SaltLengthL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

theorem release_rows {Name Secret : Type} [DecidableEq Name] (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) (string : List Bytes) (hashes : Bytes) (prover : part.Prover) :
    (addrs part.anchor.2).length + ((addrs part.sealShape).length + part.copies * (addrs part.copy.2).length) ≤ (Addr.labRun ω (releaseA secret part string hashes prover)).2.length := by
  simp only [releaseA, labRun_bind, List.length_append, labRun_mapM, List.length_flatMap, build_length, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  omega

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {admits : T.Mode → List ClientRequest → Prop} {sizes : ProverSizes}

/-- The row trees of the setup. -/
def setupRows {Weights : Type} (P : Protocol Weights Safeguard Verdict) : Finset (ℕ × Tr) :=
  Finset.range (copiesOf P).length ×ˢ insert Tr.anchor (insert Tr.seal ((Finset.Icc 1 P.model.copies).image Tr.copy))

theorem two_secrets {Weights : Type} (P : Protocol Weights Safeguard Verdict) : (copiesOf P).length ≤ 2 := by unfold copiesOf; cases P.safeguard <;> simp

variable (small : honest.Small admits sizes) {secrets : Secrets} {string : List Bytes} (starts : honest.Starts secrets string)
  (drawn : ∃ h, string = (drawString (protocol honest.first).randomString).evaluate h) {r : T.Randomness} (hr : r ∈ (lawOf honest.sample).support) (links : ℕ)

include small starts drawn hr in
theorem setup_few : ∑ t ∈ setupRows (protocol honest.first), (addrs (rowShape (protocol honest.first) t)).length ≤ sizes.start := by
  obtain ⟨h, hstring⟩ := drawn
  obtain ⟨bound, each⟩ := small.offline secrets string (coinsAt honest default) starts r hr
  have len : (startRun honest secrets string r ((preOf (protocol honest.first)).evaluate h) default).2.length ≤ sizes.start := by
    refine log_length_le default _ ?_
    rw [hstring]
    exact both_fewer _ _ h h _ _ bound
  simp only [startRun, bothA, labRun_bind, labRun_pure, List.append_nil, List.length_append] at len
  have first := release_rows default 0 (protocol honest.first).model string ((preOf (protocol honest.first)).evaluate h).1 (honest.committers honest.first secrets r).model
  have one : ∀ s, ∑ t ∈ insert Tr.anchor (insert Tr.seal ((Finset.Icc 1 (protocol honest.first).model.copies).image Tr.copy)), (addrs (rowShape (protocol honest.first) (s, t))).length =
      (addrs (rowShape (protocol honest.first) (s, .anchor))).length + ((addrs (rowShape (protocol honest.first) (s, .seal))).length +
        (protocol honest.first).model.copies * (addrs (copyShape (protocol honest.first) s)).length) := fun s => by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_image fun _ _ _ _ e => Tr.copy.inj e]
    simp [rowShape]
  rw [setupRows, Finset.sum_product]
  simp only [one]
  by_cases none : (protocol honest.first).safeguard = none
  · simp only [copiesOf, none, Option.toList_none, List.map_nil, List.length_singleton, Finset.sum_range_one, copyShape, rowShape, anchorShapes, if_true]
    omega
  · obtain ⟨part, mem⟩ := Option.ne_none_iff_exists'.1 none
    have second := release_rows default 1 part string ((preOf (protocol honest.first)).evaluate h).2 ((honest.committers honest.first secrets r).safeguard part mem)
    have copies : part.copies = (protocol honest.first).model.copies :=
      (each (((honest.committers honest.first secrets r).safeguard part mem).held string (coinsAt honest default 1)) (by
        rw [Honest.held, Protocol.Committers.held, pelim_of_eq mem]; simp)).2.2.2.2.1
    rw [pelim_of_eq mem] at len
    simp only [copiesOf, mem, Option.toList_some, List.map_cons, List.map_nil, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, copyShape, rowShape,
      anchorShapes, if_true, one_ne_zero, if_false, Option.map_some, Option.getD_some, Nat.zero_add]
    rw [copies] at second
    omega

theorem sum_union_le {X : Type} {_ : DecidableEq X} (a b : Finset X) (f : X → ℕ) : ∑ x ∈ a ∪ b, f x ≤ ∑ x ∈ a, f x + ∑ x ∈ b, f x := by
  rw [← Finset.sum_union_inter]; omega

theorem sum_image_le' {X Y : Type} {_ : DecidableEq Y} (a : Finset X) (g : X → Y) (f : Y → ℕ) : ∑ y ∈ a.image g, f y ≤ ∑ x ∈ a, f (g x) :=
  Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _

include small starts drawn hr in
/-- **The row trees have at most as many entries as the releases have questions.** -/
theorem rowsL_few : ∑ t ∈ treesL honest links, (addrs (rowShape (protocol honest.first) t.2)).length ≤ (links + 1) * sizes.start := by
  unfold treesL
  refine le_trans (sum_union_le _ _ _) ?_
  rw [Nat.succ_mul, Nat.add_comm (links * _)]
  refine Nat.add_le_add (le_trans (sum_image_le' _ _ _) (setup_few small starts drawn hr)) (le_trans (sum_image_le' _ _ _) ?_)
  rw [Finset.sum_product]
  refine (Finset.sum_le_card_nsmul _ _ sizes.start fun n _ => rows_few small starts drawn hr).trans ?_
  simp

theorem treesL_setup {t : TreeL} (m : t ∈ treesL honest links) : t.2 ∈ setupRows (protocol honest.first) := by
  unfold treesL at m
  rcases Finset.mem_union.1 m with m | m
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 m; exact hx
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 m
    obtain ⟨-, hx⟩ := Finset.mem_product.1 hx
    obtain ⟨a, b⟩ := Finset.mem_product.1 hx
    exact Finset.mem_product.2 ⟨a, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ b))⟩

include small starts drawn hr in
/-- **They stand in the start's box.** -/
theorem rowsL_inside : ∀ t ∈ treesL honest links, ∀ l ∈ addrs (rowShape (protocol honest.first) t.2), trAddr t.2 l ∈ box (startBound sizes (protocol honest.first).model.copies) := fun t m l a => by
  have m := treesL_setup links m
  have le := (Finset.single_le_sum (f := fun t : ℕ × Tr => (addrs (rowShape (protocol honest.first) t)).length) (fun _ _ => Nat.zero_le _) m).trans (setup_few small starts drawn hr)
  obtain ⟨a1, a2⟩ := Finset.mem_product.1 m
  have two := two_secrets (protocol honest.first)
  have b1 := Finset.mem_range.1 a1
  have big : sizes.start + (protocol honest.first).model.copies + 2 ≤ startBound sizes (protocol honest.first).model.copies := by
    unfold startBound; generalize 2 ^ 97 = x; omega
  have below : AdBelow (startBound sizes (protocol honest.first).model.copies) (l.ad 0) := ((addrs_below _ a).mono (by omega)).ad (by omega)
  obtain ⟨life, s, tr⟩ := t
  have small' : s < startBound sizes (protocol honest.first).model.copies := lt_of_lt_of_le b1 (by omega)
  rcases Finset.mem_insert.1 a2 with rfl | a2
  · exact mem_box ⟨small', below⟩
  rcases Finset.mem_insert.1 a2 with rfl | a2
  · exact mem_box ⟨small', below⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 a2
    have := (Finset.mem_Icc.1 hc).2
    exact mem_box ⟨small', by omega, below⟩

/-- **How many they are.** -/
theorem rowsL_card : (treesL honest links).card ≤ 2 * ((protocol honest.first).model.copies + 2) + links * (2 * (protocol honest.first).model.copies) := by
  unfold treesL
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_))
  · rw [Finset.card_product, Finset.card_range]
    refine Nat.mul_le_mul (two_secrets _) ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans ?_)))))
    simp
  · rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left _ (rows_card _)

end FlashProve.Compiler.Twin2
