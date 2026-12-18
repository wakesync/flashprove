-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBatches.lean: with shared slots, which batches have places. -/
import KL.FinalServe
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
namespace PublicFiles
variable (files : PublicFiles)
/-- Other entries of a batch are fillers, which take no room. -/
def Counts (member : ClientRequest) : Prop := (request member.prompt member.output).Valid files.schedules.terms
/-- The rows of a request, with the safeguard's question. A span has 32. -/
def rowsOf (member : ClientRequest) : ℕ := (request member.prompt member.output).length + files.schedules.terms.question
/-- A number names a span of a slot. Each request ends in its slot, begins late enough for its last span, and has only fillers at its further spans. -/
def Dealt (requests : List ClientRequest) : Prop := let spans := files.schedules.spans
  requests.length ≤ files.schedules.slots ∧ ∀ number, ∀ member ∈ requests[number]?, files.Counts member → let further := (files.rowsOf member - 1) / 32; let last := number % spans + further
    last < spans ∧ (spans ≤ 64 → Spec.least last ≤ number % spans) ∧ ∀ step ≤ further, 0 < step → ∀ other ∈ requests[number + step]?, ¬files.Counts other
end PublicFiles
/-- One request in so many numbers. -/
def spaced (width : ℕ) (filler : ClientRequest) (requests : List ClientRequest) : List ClientRequest := requests.flatMap (· :: List.replicate (width - 1) filler)

namespace Proof
theorem bySpans (setup : Setup) (shared : setup.shared) (many : setup.schedules.spans ≠ 0) : let T := setup.schedules
    T.Fits (longRuns T) ∧ (0 < T.slots ∧ T.slots % (T.spans * 8) = 0) ∧ (T.spans ∈ [32, 48, 64] ∨ 64 < T.spans ∧ T.spans ≤ 256) ∧ setup.layout.lineup.spread = false ∧ ∀ q ∈ T.lists, ∀ j < T.spans, T.spans ≤ 64 → q.2.2[j]! = Spec.least j := by
  have k {T L} (c : packedSizes T L = []) : T.Fits (longRuns T) ∧ (0 < T.slots ∧ T.slots % (T.spans * 8) = 0) ∧ (T.spans ∈ [32, 48, 64] ∨ 64 < T.spans ∧ T.spans ≤ 256) ∧ L.lineup.spread = false ∧ ∀ q ∈ T.lists, ∀ j < T.spans, T.spans ≤ 64 → q.2.2[j]! = Spec.least j := by
    obtain ⟨⟨-, a, -⟩, p, b, ⟨s, -⟩, -, z, -, -, d⟩ := of_decide_eq_true (Even.need_nil.1 c)
    exact ⟨a, ⟨p, b⟩, by simp only [List.mem_cons, List.not_mem_nil]; omega, z.near, fun q m => (d q m).2.2⟩
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, F, _⟩, yes, _⟩ := setup; cases shared
  unfold PublicFiles.Accepted at yes; rw [ahead_eq] at yes; obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes; replace h := (before_ok h).2.2.2.2
  rcases F with _ | ⟨F, a⟩ <;> have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1
  · replace r : sharedFaults T.unfed L once batch = [] := r
    exact k (T := T.unfed) (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).1
  · replace r : F.sharedFaults T.thin.unfed L once batch = [] := r; unfold Says.Further.sharedFaults at r; rw [if_neg (show ¬T.thin.unfed.spans = 0 from many)] at r
    exact k (T := Says.Further.full T.unfed) (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).2
theorem written (n : ℕ) (f : ℕ → ℕ) (small : ∀ j, f j < 2 ^ 32) : ∃ b : ByteArray, b.size = 4 * n ∧ ∀ j < n, (Papers.entries b)[j]! = f j := by
  let b : ByteArray := ⟨((List.range n).flatMap (littleEndian 4 <| f ·)).toArray⟩
  have size : b.size = 4 * n := by simp only [b, ByteArray.size, List.size_toArray, chunks_length fun j => littleEndian_length 4 (f j), List.length_range]
  refine ⟨b, size, fun j lt => ?_⟩
  have := chunk_at (fun j => littleEndian_length 4 (f j)) [] (List.range n) j (List.getElem?_range lt)
  rw [Papers.entries, size, Nat.mul_div_cancel_left _ (by omega), getElem!_pos _ _ (by simpa using lt), Array.getElem_map, Array.getElem_range,
    show Quick.Run.L (b.extract (4 * j) (4 * j + 4)) = littleEndian 4 (f j) by simpa [Quick.Run.L, b, List.extract] using this, CodeToy.number_littleEndian]
  exact Nat.mod_eq_of_lt (small j)
theorem spaced_at {w filler} (some : 0 < w) : ∀ (l : List ClientRequest) i, ∀ x ∈ (spaced w filler l)[i]?, x = filler ∨ w ∣ i ∧ x ∈ l
  | [], _, _, h => nomatch h
  | a :: l, i, x, h => by
    rw [spaced, List.flatMap_cons, Option.mem_def, List.getElem?_append, show (a :: List.replicate (w - 1) filler).length = w by simp; omega] at h
    split at h
    · cases i; exacts [.inr ⟨dvd_zero _, by cases h; exact .head _⟩, .inl (List.eq_of_mem_replicate (List.mem_of_getElem? (List.getElem?_cons_succ ▸ h)))]
    · exact (spaced_at some l _ x h).imp_right fun ⟨a, b⟩ => ⟨by have := dvd_add a dvd_rfl; rwa [Nat.sub_add_cancel (by omega)] at this, .tail _ b⟩
end Proof

variable (setup : Setup) (shared : setup.shared) (bySpans : setup.schedules.spans ≠ 0)
include shared bySpans
/-- **Every batch that is so dealt has places.** -/
theorem dealtBatchesHavePlaces (requests) (dealt : setup.Dealt requests) : ∃ places, setup.Admitted places requests := by
  obtain ⟨long, ⟨-, whole⟩, few, -, low⟩ := Proof.bySpans setup shared bySpans
  obtain ⟨⟨files, F, _⟩, _⟩ := setup; cases shared
  let P : PublicFiles := ⟨files, F, true⟩; let T := files.schedules; let n := T.spans; let m := T.slots / n / 8
  replace few : 32 ≤ n ∧ n ≤ 256 := by replace few : n ∈ _ ∨ 64 < n ∧ n ≤ 256 := few; simp only [List.mem_cons, List.not_mem_nil, or_false] at few; omega
  have all : T.slots = n * (8 * m) := by rw [← mul_assoc, show m = _ from Nat.div_div_eq_div_mul .., Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero whole)]
  let Covers g j k := k ≤ j ∧ ∃ x ∈ requests[n * g + k]?, P.Counts x ∧ j ≤ k + (P.rowsOf x - 1) / 32
  let e g j := if h : ∃ k, Covers g j k then h.choose else j
  have one {g j k} (c : Covers g j k) : e g j = k := by
    have apart {k k'} (a : Covers g j k) (b : Covers g j k') : ¬k < k' := fun lt =>
      let ⟨_, x, u, v, w⟩ := a; let ⟨_, y, u', v', _⟩ := b
      (dealt.2 _ x u v).2.2 (k' - k) (show _ ≤ (P.rowsOf x - 1) / 32 by omega) (by omega) y (by rwa [add_assoc, Nat.add_sub_cancel' lt.le]) v'
    have h : ∃ k, Covers g j k := ⟨k, c⟩
    exact (dif_pos h).trans (by have := apart c h.choose_spec; have := apart h.choose_spec c; omega)
  have either g j : e g j = j ∨ Covers g j (e g j) := (em (∃ k, Covers g j k)).elim (fun ⟨_, c⟩ => .inr (one c ▸ c)) fun h => .inl (dif_neg h)
  obtain ⟨b, size, at'⟩ := Proof.written T.slots (fun x => e (8 * (x / n % m) + x / n / m) (x % n)) fun x => by
    have := Nat.mod_lt x (show 0 < n by omega); rcases either (8 * (x / n % m) + x / n / m) (x % n) with h | h; exacts [by omega, by have := h.1; omega]
  have fits : T.Fits b := ⟨size.trans (if_neg (show ¬n = 0 by omega)).symm, .inr fun x lt => by
    have r := Nat.mod_lt x (show 0 < n by omega)
    have least (q) (k : q ∈ T.lists) : q.2.2[x % n]! = if n ≤ 64 then Spec.least (x % n) else 0 := by
      split; · exact low q k _ r ‹_›
      have := (long.2.resolve_left (show ¬n = 0 by omega) x lt).2 q k
      have z : longRuns T = ⟨Array.replicate (4 * T.slots) 0⟩ := by rw [longRuns, Array.map_congr_left (g := fun _ => 0) fun _ _ => if_neg fun h => ‹¬_› h.2.1]; simp [Array.map_const']
      refine Nat.le_zero.1 (this.trans_eq ?_)
      show (Papers.entries (longRuns T))[x]! = 0
      rw [z, Papers.entries, getElem!_pos _ _ (by simpa [ByteArray.size] using lt)]
      simp [Quick.Run.L, show min (4 * x + 4) (4 * T.slots) - 4 * x = 4 by omega, number]
    rw [at' x lt]; show (_ = x % n ∨ 0 < x % n ∧ _) ∧ ∀ q ∈ T.lists, q.2.2[x % n]! ≤ _
    rcases either (8 * (x / n % m) + x / n / m) (x % n) with h | h
    · refine ⟨.inl h, fun q k => ?_⟩; rw [h]; refine (least q k).trans_le ?_; simp only [Spec.least, Spec.Reach.short_spans]; split_ifs <;> omega
    generalize e _ (x % n) = k at h
    refine ⟨h.1.eq_or_lt.imp_right fun lt' => ⟨Nat.zero_lt_of_lt lt', ?_⟩, fun q u => (least q u).trans_le ?_⟩
    · have d := Nat.div_add_mod x n
      obtain ⟨u, v⟩ := (Nat.div_mod_unique (a := x - 1) (d := x / n) (c := x % n - 1) (show 0 < n by omega)).2 ⟨by omega, by omega⟩
      rw [at' _ (by omega), u, v]
      exact (one ⟨by omega, h.2.imp fun _ => .imp_right (.imp_right (le_trans (Nat.sub_le ..)))⟩).symm
    obtain ⟨le, y, u, v, w⟩ := h
    split; swap; · omega
    have := (dealt.2 _ y u v).2.1 ‹_›
    rw [show (n * _ + k) % files.schedules.spans = k from (Nat.mul_add_mod ..).trans (Nat.mod_eq_of_lt (by omega))] at this
    refine le_trans ?_ this; show _ ≤ Spec.least (k + (P.rowsOf y - 1) / 32); simp only [Spec.least, Spec.Reach.short_spans]; split_ifs <;> omega⟩
  refine ⟨⟨b, fits⟩, dealt.1, (if_neg bySpans).mpr fun i _ h v => ?_⟩
  obtain ⟨x, u, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans h)
  have lt : i < T.slots := (List.getElem?_eq_some_iff.1 u).1.trans_le dealt.1
  have last : i % n + (P.rowsOf x - 1) / 32 < n := (dealt.2 i x u v).1
  have g : i / n < 8 * m := Nat.div_lt_of_lt_mul (all ▸ lt)
  have s : i / n / 8 < m := by omega
  have G : m * (i / n % 8) + i / n / 8 < 8 * m := by have := Nat.mul_le_mul_left m (show i / n % 8 ≤ 7 by omega); omega
  refine ⟨lt.trans_eq (all.trans (mul_comm ..)), last, (first_entry T fits _ last).trans ?_⟩
  have below : n * (m * (i / n % 8) + i / n / 8) + (i % n + (P.rowsOf x - 1) / 32) < T.slots := by have := Nat.mul_le_mul_left n G; rw [Nat.mul_succ] at this; omega
  refine (if_pos below).trans ((at' _ below).trans ?_)
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt last, Nat.mul_add_div (by omega), Nat.div_eq_of_lt last, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt s, Nat.mul_add_div (Nat.zero_lt_of_lt s), Nat.div_eq_of_lt s, add_zero, Nat.div_add_mod]
  exact one ⟨Nat.le_add_right .., x, (congrArg (requests[·]?) (Nat.div_add_mod i n)).trans u, v, le_rfl⟩
/-- **Full batches.** Any well-formed request in each slot, or requests of up to 1, 2, 4, 8 or 16 spans one after the other, if that number divides a slot's. There are at least eight slots, of 32 spans or more. -/
theorem fullBatchesHavePlaces : let spans := setup.schedules.spans
    (32 ≤ spans ∧ spans * 8 ∣ setup.schedules.slots ∧ 0 < setup.schedules.slots) ∧ ∀ width filler requests, ¬setup.Counts filler → width * requests.length ≤ setup.schedules.slots →
      (width = spans ∧ ∀ member ∈ requests, setup.WellFormed member.prompt member.output) ∨ ((width ∣ 16 ∧ width ∣ spans) ∧ ∀ member ∈ requests, setup.rowsOf member ≤ 32 * width) →
      ∃ places, setup.Admitted places (spaced width filler requests) := by
  obtain ⟨-, ⟨some, whole⟩, few, near, -⟩ := Proof.bySpans setup shared bySpans
  simp only [List.mem_cons, List.not_mem_nil, or_false] at few
  refine ⟨⟨by omega, Nat.dvd_of_mod_eq_zero whole, some⟩, fun w filler l no room fit => dealtBatchesHavePlaces setup shared bySpans _ ?_⟩
  have pos : 0 < w := fit.elim (by omega) fun k => Nat.pos_of_dvd_of_pos k.1.1 (by decide)
  have at' i x (m : x ∈ (spaced w filler l)[i]?) (v : setup.Counts x) := (Proof.spaced_at pos l i x m).resolve_left fun e => no (e ▸ v)
  refine ⟨(chunks_length (k := w) (fun _ => by simp; omega) l).trans_le room, fun i x m v => ?_⟩
  obtain ⟨d, y⟩ := at' i x m v
  have key : (setup.rowsOf x - 1) / 32 < w ∧ i % setup.schedules.spans + (setup.rowsOf x - 1) / 32 < setup.schedules.spans ∧
      (setup.schedules.spans ≤ 64 → Spec.least (i % setup.schedules.spans + (setup.rowsOf x - 1) / 32) ≤ i % setup.schedules.spans) := by
    simp only [Spec.least, Spec.Reach.short_spans]
    obtain ⟨rfl, k⟩ | ⟨⟨s, s'⟩, k⟩ := fit
    · have a : setup.rowsOf x ≤ Single.rows setup.schedules setup.layout := (k x y).2.2.2.2.2.2.2.1.trans_eq (congrArg (_ + ·) (if_neg (Proof.question setup)))
      rw [Proof.reaches, Bridge.reach, if_neg (by simp [near]; omega)] at a; rw [Nat.mod_eq_zero_of_dvd d]; split_ifs at a ⊢ <;> omega
    · have := k x y; have := Nat.le_of_dvd (by decide) s
      obtain few | few := few
      · interval_cases w <;> first | omega | (rcases few with e | e | e <;> rw [e] <;> split_ifs <;> omega)
      have r := Nat.mod_lt i (show 0 < setup.schedules.spans by omega)
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_sub_iff_right r.le s').2 ((Nat.dvd_mod_iff s').2 d)); omega
  exact ⟨key.2.1, key.2.2, fun s le some y u c => absurd (Nat.le_of_dvd some ((Nat.dvd_add_right d).1 (at' _ y u c).1)) (by omega)⟩
end KL.Final
