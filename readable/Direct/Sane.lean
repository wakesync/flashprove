-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Words by name, and what all proofs on a class lean on. -/
import Direct.Alive
import Direct.Quiet
noncomputable section
namespace Readable
open Direct
variable [Setting] {name : String} {n k : ℕ} {m : Mask}
local notation "share" => Setting.parameters.share
/-- The file has n words of this name. -/
def InFile (name : String) (n : ℕ) : Prop := Setting.parameters.words.lookup name = some (firstOf name, n) ∧ firstOf name + n ≤ share * Setting.parameters.cards
/-- **Masks are runs of ones, and the labels of pages are pairs of bits that add up to 1.** -/
structure Sane : Prop where
  masks : ∀ name n, InFile ("mask/" ++ name) n → ∃ k, ∀ i < n, wordOf ("mask/" ++ name) i = ind (i < k)
  pages : classed → ∀ name n, InFile ("pages" ++ name) n → ∀ i < n / 2, ∃ b : Prop,
    wordOf ("pages" ++ name) (2 * i) = ind (¬b) ∧ wordOf ("pages" ++ name) (2 * i + 1) = ind b
instance [h : Unclassed] : Fact Sane := ⟨fun _ _ _ => ⟨0, by simp [wordOf, wordNo, wordsV, h.1]⟩, by simp [h.1]⟩
theorem makes_firstWord : Makes (firstWord.V name n) fun x => x = firstOf name ∧ InFile name n := by
  unfold firstWord.V InFile firstOf; rw [pure_bind]
  rcases Setting.parameters.words.lookup name with _ | ⟨a, b⟩; · exact .fail
  exact .bind .require fun _ h => .pure (by simp_all)
theorem makes_word : Makes (word.V name n) fun w => InFile name n ∧ w.shape = [n] ∧ (0 < n → ∀ j, w [j] = if j < n then wordOf name j else 0) := by
  refine makes_firstWord.bind ?_; rintro _ ⟨rfl, h⟩
  unfold V.classOnly; split; swap; · exact .bind (Q := fun _ => False) .fail nofun
  refine .pure ⟨h, rfl, fun p j => if_ctx_congr (by simp [tops]; omega) (fun lt => ?_) fun _ => rfl⟩
  have le := h.2; simp only [onFirst, onNone, wordsLeaf, wordOf, wordNo, List.getElem!_cons_zero, List.getElem!_cons_succ]
  generalize firstOf name = a at *
  have s : 0 < share := Nat.pos_of_mul_pos_right (by omega : 0 < share * Setting.parameters.cards)
  split <;> rename_i e
  · have q : (a + j) / share = a / share := le_antisymm (e ▸ Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))
    have := Nat.div_add_mod a share; have := Nat.div_add_mod (a + j) share
    rw [q] at *; congr 2; omega
  rw [Finset.sum_eq_single_of_mem ((a + j) / share) (Finset.mem_range.2 (Nat.div_lt_of_lt_mul (by omega))),
    Finset.sum_eq_single_of_mem ((a + j) % share) (Finset.mem_range.2 (Nat.mod_lt _ s)), if_pos (Nat.div_add_mod ..).symm, one_mul]
  · intro i _ ne; rw [if_neg fun e => ne (by have := Nat.div_add_mod (a + j) share; omega), zero_mul]
  · exact fun c _ ne => Finset.sum_eq_zero fun i l => by
      rw [if_neg fun e => ne (by rw [e, Nat.mul_add_div s, Nat.div_eq_of_lt (Finset.mem_range.1 l), add_zero]), zero_mul]
def maskNamed (name : String) (n : ℕ) : Mask := let a := firstOf ("mask/" ++ name); let x := ⟨a / share, a % share, 1⟩
  ⟨name, n, x, if n = 1 then (name, x) else none⟩
/-- Its entries are the words of its name. -/
def Mask.Filed (m : Mask) : Prop := InFile ("mask/" ++ m.name) m.bound ∧ ∀ i < m.bound, maskValue m.words i = wordOf ("mask/" ++ m.name) i
theorem filed_mask (h : InFile ("mask/" ++ name) n) (le : firstOf ("mask/" ++ name) % share + n ≤ share) : (maskNamed name n).Filed := by
  refine ⟨h, fun i (lt : i < n) => ?_⟩
  simp only [maskNamed, maskValue, wordOf, wordNo, one_mul] at *
  generalize firstOf _ = a at *
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (a := _ + i) (by omega), Nat.add_div_eq_of_add_mod_lt (by rw [Nat.mod_eq_of_lt (a := i)] <;> omega),
    Nat.div_eq_of_lt (a := i) (by omega), add_zero]
theorem makes_newMask' : Makes (newMask.V name n) fun m => m = maskNamed name n ∧ m.Filed := by
  refine makes_firstWord.bind ?_; rintro _ ⟨rfl, h⟩
  rw [pure_bind]; exact .bind .require fun _ le => .pure ⟨rfl, filed_mask h (of_decide_eq_true le)⟩
theorem Sane.fits (s : Sane) (h : (maskNamed name n).Filed) : (maskNamed name n).Fits n :=
  ⟨(s.masks name n h.1).imp fun _ e i l => (h.2 i l).trans (e i l), fun x k i l => by
    simp only [maskNamed, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at k
    obtain ⟨rfl, rfl⟩ := k; rw [Nat.lt_one_iff.1 l]; rfl⟩
theorem makes_newMask [s : Fact Sane] : Makes (newMask.V name n) fun m => m = maskNamed name n ∧ m.Filed ∧ m.Fits n :=
  makes_newMask'.mono fun _ ⟨e, h⟩ => ⟨e, h, e ▸ s.out.fits (e ▸ h)⟩
/-- The switch of a mask, on an axis of any size. -/
theorem Mask.Fits.switched (h : m.Fits n) (p : 0 < n) {s} (e : s ∈ m.switch) : let x : Mask := ⟨name, k, { s.2 with step := 0 }, s⟩
    x.Fits k ∧ ∀ i, x.On i ↔ m.On 0 := by
  have v i : maskValue { s.2 with step := 0 } i = maskValue m.words 0 := by rw [h.2 s e 0 p]; simp [maskValue]
  refine ⟨⟨?_, ?_⟩, fun i => by rw [Mask.On, v]; rfl⟩
  · by_cases o : m.On 0; exacts [⟨k, by simp +contextual [v, h.value p, o]⟩, ⟨0, by simp [v, h.value p, o]⟩]
  · rintro _ ⟨⟩ i _; simp [maskValue]
theorem Mask.Fits.coarser (h : m.Fits n) (p : 0 < k) {b l} (le : ∀ i < l, k * i < n) : let x : Mask := ⟨name, b, { m.words with step := k * m.words.step }, none⟩
    x.Fits l ∧ ∀ i, x.On i ↔ m.On (k * i) := by
  have v i : maskValue { m.words with step := k * m.words.step } i = maskValue m.words (k * i) := by simp [maskValue, mul_assoc, mul_left_comm]
  obtain ⟨j, e⟩ := h.1
  exact ⟨⟨⟨(j + k - 1) / k, fun i t => by rw [v, e _ (le i t), Nat.lt_div_iff_mul_lt p, mul_comm]; congr 2; omega⟩, nofun⟩, fun i => by rw [Mask.On, v]; rfl⟩
end Readable
