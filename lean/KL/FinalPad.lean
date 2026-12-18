-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalPad.lean: further samples on one pad. A kept stack hides its rows at all columns and samples that the ledger lets out. -/
import KL.KitsFleet
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Stamp
open Finset Function FlashProve.Compiler
open scoped Classical
variable {p : ℕ} [Big p] (S : Stamp p) {N : ℕ}
/-- A column at a place, or the answers at a sample. -/
abbrev Ask : Type := ℕ ⊕ Bytes
def shows (t : Slot p N) (w : List ℕ → ZMod p) : Ask → Bytes := Sum.elim (S.word t w) (S.answer t w)
/-- **The ledger**: no more places than coins, and two entries of the pad for each sample. -/
def Within (asks : List Ask) : Prop := #(asks.filterMap Sum.getLeft?).toFinset ≤ S.skip ∧ 2 * (asks.filterMap Sum.getRight?).length + S.skip ≤ S.tail
/-- What an asker sees in so many turns. It picks each question from all that it has seen; past the ledger it is told nothing. -/
def asked (next : List (Ask × Bytes) → Ask) (f : Ask → Bytes) : ℕ → List (Ask × Bytes)
  | 0 => []
  | n + 1 => let seen := asked next f n; if S.Within (next seen :: seen.map (·.1)) then (next seen, f (next seen)) :: seen else seen
variable {S} {next : List (Ask × Bytes) → Ask} {f g : Ask → Bytes}
theorem asked_congr : ∀ {n}, (∀ q ∈ (S.asked next f n).map (·.1), f q = g q) → S.asked next g n = S.asked next f n
  | 0, _ => rfl
  | n + 1, k => by
    rw [asked] at k
    have ih := asked_congr (n := n) fun q m => k q (by split; exacts [.tail _ m, m])
    simp only [asked, ih]; split; swap; · rfl
    rw [if_pos ‹_›] at k; rw [k _ (.head _)]
theorem asked_within (le : S.skip ≤ S.tail) : ∀ n, S.Within ((S.asked next f n).map (·.1))
  | 0 => ⟨Nat.zero_le _, by simpa [asked] using le⟩
  | n + 1 => by rw [asked]; split; exacts [‹_›, asked_within le n]
theorem moved {asks} (within : S.Within asks) (a : S.tail < S.len) (c : S.tail * S.rows ≤ N) (b : 0 < S.rows) (w v) : ∃ e : Equiv.Perm (Slot p N), ∀ t, ∀ q ∈ asks, S.shows t w q = S.shows (e t) v q := by
  let X := (asks.filterMap Sum.getLeft?).toFinset.image (S.points [·]); let Z := ((asks.filterMap Sum.getRight?).flatMap fun z => [samplePoints p z [0], samplePoints p z [1]]).toFinset
  have few : S.skip = 0 ∧ #(X ∪ Z) ≤ S.tail ∨ #X ≤ S.skip ∧ #Z + S.skip ≤ S.tail := .inr ⟨card_image_le.trans within.1, (Nat.add_le_add_right ((List.toFinset_card_le _).trans_eq (by simp [mul_comm])) _).trans within.2⟩
  refine ⟨Slot.shift S.tail S.skip S.len S.rows X Z w v, fun t q m => ?_⟩
  obtain place | z := q <;> simp only [shows, Sum.elim_inl, Sum.elim_inr, word, answer, KL.column] <;> refine writeLeaf_congr fun l m' => ite_congr rfl (fun ok => ?_) fun _ => rfl
  · obtain ⟨_, -, r, hr, ⟨⟩⟩ := In.two ok
    exact (CodesKit.pastF_zero ..).symm.trans ((Slot.kept t few a c (by omega) (.inl ⟨rfl, mem_image_of_mem _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, m, rfl⟩))⟩)).trans (CodesKit.pastF_zero ..))
  obtain ⟨i, hi, _, _, rfl⟩ := In.two m'
  refine Slot.kept t few a c (by omega) (.inr ⟨rfl, List.mem_toFinset.2 (List.mem_flatMap.2 ⟨z, List.mem_filterMap.2 ⟨_, m, rfl⟩, ?_⟩)⟩)
  interval_cases i <;> simp
/-- **Further samples hide.** Over a uniform tail, an asker sees the same for any two contents of the rows. This is of columns and answers alone, not of the proofs around them. -/
theorem furtherSamplesHide (fits : S.skip ≤ S.tail ∧ S.tail < S.len ∧ 0 < S.rows ∧ S.tail * S.rows ≤ N) (next turns) (w v : List ℕ → ZMod p) :
    (PMF.uniformOfFintype (Slot p N)).map (fun t => S.asked next (S.shows t w) turns) = (PMF.uniformOfFintype (Slot p N)).map fun t => S.asked next (S.shows t v) turns := by
  refine PMF.ext fun seen => ?_
  obtain ⟨e, k⟩ : ∃ e : Equiv.Perm (Slot p N), ∀ t, seen = S.asked next (S.shows t w) turns ↔ seen = S.asked next (S.shows (e t) v) turns := by
    by_cases within : S.Within (seen.map (·.1))
    · obtain ⟨e, k⟩ := moved within fits.2.1 fits.2.2.2 fits.2.2.1 w v
      exact ⟨e, fun t => ⟨fun y => y.trans (asked_congr (y ▸ k t)).symm, fun y => y.trans (asked_congr (y ▸ fun q m => (k t q m).symm)).symm⟩⟩
    · exact ⟨.refl _, fun t => iff_of_false (fun y => within (y ▸ asked_within fits.1 _)) fun y => within (y ▸ asked_within fits.1 _)⟩
  rw [PMF.map_apply, PMF.map_apply]
  refine .trans (tsum_congr fun t => ?_) (e.tsum_eq _)
  simp only [k t, PMF.uniformOfFintype_apply]
omit [Big p] in
/-- The ledger lets out eight samples beside as many columns as there are coins, if the pad has 16 entries. -/
theorem eightSamples (pad : S.skip + 16 ≤ S.tail) {places : List ℕ} (few : places.length ≤ S.skip) {samples : List Bytes} (eight : samples.length ≤ 8) : S.Within (places.map .inl ++ samples.map .inr) :=
  ⟨(List.toFinset_card_le _).trans (by simpa [List.filterMap_map] using few), by simp [List.filterMap_map]; omega⟩
end KL.Stamp
