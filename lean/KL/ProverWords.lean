-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ProverWords.lean: leaves of words as the prover writes and draws them. -/
import KL.Prover
import KL.Bytes
import KL.BinTail
import KL.ExactUnder
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler Bin HashCore
variable {p : ℕ} [Big p] {σ σ' : Leaves (ZMod p)}
theorem writeAt_length (w shape) (x : List ℕ → ZMod p) : (writeAt w shape x).length = w * volume shape := by
  rw [writeAt, chunks_length fun _ => littleEndian_length _ _, box_length]
theorem columnAt_length {w rows : ℕ} (h : 0 < rows) (f : List ℕ → ZMod p) (i : ℕ) : (columnAt w rows f i).length = w * rows := by
  rw [columnAt, writeAt_length]; simp [volume, Nat.sub_add_cancel h]
theorem writeAt_congr {w} {shape : List ℕ} {x y : List ℕ → ZMod p} (h : ∀ l, In l shape → x l = y l) : writeAt w shape x = writeAt w shape y :=
  List.flatMap_congr fun l hl => by rw [h l (mem_box.1 hl)]
/-- The entries fit their bytes. -/
def Fit (id : ℕ) (x : List ℕ → ZMod p) : Prop := width id = 16 ∨ ∀ l, (x l).val < 2 ^ 64
theorem readAt_writeAt {id} {x : List ℕ → ZMod p} (h : Fit id x) (shape) : readAt (width id) shape (writeAt (width id) shape x) = clip shape x := by
  refine clip_congr fun l hl => ?_
  have spelled : number (littleEndian (width id) (x l).val) = (x l).val % 256 ^ width id := HashCore.ofLE_le _ _
  have := Big.high (p := p)
  have := ZMod.val_lt (x l)
  rw [writeAt, ← List.append_nil (List.flatMap ..), chunk_at (fun _ => littleEndian_length _ _) [] _ _ (box_flat hl), spelled, Nat.mod_eq_of_lt, ZMod.natCast_zmod_val]
  rcases h with h | h
  · rw [h]; omega
  · have := h l; unfold width; split <;> omega
theorem val_word (a : Bf) : ((a.toNat : ℕ) : ZMod p).val = a.toNat := by
  have := Big.low (p := p); have : a.toNat < 2 ^ 64 := a.v_lt
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
theorem word_back (a : Bf) : word ((a.toNat : ℕ) : ZMod p).val = .ofB a := by rw [val_word]; simp [word, Bf.ofNat, Bf.toNat]
theorem word_inj {a b : Bf} (h : ((a.toNat : ℕ) : ZMod p) = (b.toNat : ℕ)) : a = b := Ef.ofB_injective ((word_back (p := p) a).symm.trans (h ▸ word_back b))
theorem clip_short {shape} (a : List ℕ → Bf) (l) : (clip shape (fun l => (((a l).toNat : ℕ) : ZMod p)) l).val < 2 ^ 64 := by
  unfold clip; split
  exacts [(val_word _).trans_lt (Bf.v_lt _), by simp]
theorem storeG_short (shape a l) : (storeG (p := p) shape a l).val < 2 ^ 64 := by
  unfold storeG clip; split
  exacts [ZMod.val_natCast p _ ▸ (Nat.mod_le _ _).trans_lt (Nat.mod_lt _ (by positivity)), by simp]
theorem How.short_val {how : How} (h : how.short) (ω rand ρ l) : (how.val ω rand σ ρ l).val < 2 ^ 64 := by
  unfold How.short at h; split at h
  all_goals first | (simp only [How.val, Ghost.val, store, lowOf]; exact clip_short _ _) | (simp only [How.val, Ghost.val]; exact storeG_short _ _ _) | cases h
abbrev Low (a : E) : Prop := a ∈ Ef.ofBHom.range
theorem Low.back {a : E} (h : Low a) : word ((a.c0.toNat : ℕ) : ZMod p).val = a := by obtain ⟨b, rfl⟩ := h; exact word_back b
theorem low_point (c i) : Low (basis c (point i)) := by
  obtain ⟨b, e⟩ := point_word i
  obtain ⟨a, e'⟩ := basis_word c b
  exact ⟨a, (e ▸ e').symm⟩
theorem low_view {i} (h : i % 8 ∈ [0, 1, 5, 7]) (l) : Low (view σ i l) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> simp only [view, h]
  exacts [intCast_mem _ _, ⟨_, rfl⟩, ⟨_, rfl⟩, low_point _ _]
theorem low_sumT {ts : List Term} (h : ∀ t ∈ ts, ∀ f ∈ t.fs, f.1.low) (e ρ) : Low (sumT (view σ) e ts ρ) := by
  refine list_sum_mem (List.forall_mem_map.2 fun t ht => mul_mem (intCast_mem _ _) ?_)
  induction t.bound generalizing e with
  | cons v vs ih => exact sum_mem fun _ _ => ih _
  | nil =>
    refine list_prod_mem (List.forall_mem_map.2 fun ⟨f, as⟩ hf => ?_)
    have := h t ht _ hf
    cases f <;> simp only [Head.low, decide_eq_true_eq, Bool.false_eq_true] at this
    exacts [low_view this _, pow_mem (low_view this _) _, by simp only [Head.val]; split; exacts [one_mem _, zero_mem _]]
variable {slots size : ℕ}
theorem words_at (t : Tape p slots size) {slot shape l} (h1 : slot < slots) (h2 : volume shape ≤ size) (h3 : size ≤ 2 ^ 64) (hl : In l shape) :
    wordsOf (tapeLeaf t slot) shape l = ((t ⟨slot, h1⟩ ⟨_, (flat_lt hl).trans_le h2⟩).2.toNat : ℕ) := by
  have := flat_lt hl
  rw [wordsOf, tapeLeaf, clip_in _ (.cons le_rfl hl), dif_neg (by simp only [flat]; intro a; nlinarith [a.2]), dif_pos ⟨h1, this.trans_le h2⟩]; rfl
theorem words_out (t : Tape p slots size) {slot shape l} (hl : ¬In l shape) : wordsOf (tapeLeaf t slot) shape l = 0 := if_neg fun a => hl (List.forall₂_cons.1 a).2
theorem sum_places (B x : ℕ) : ∀ k, ∑ h ∈ range k, x / B ^ h % B * B ^ h = x % B ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by rw [sum_range_succ, sum_places B x k, Nat.mod_pow_succ, mul_comm]
theorem places_lt {B : ℕ} {a : ℕ → ℕ} : ∀ k, (∀ h < k, a h < B) → ∑ h ∈ range k, a h * B ^ h < B ^ k
  | 0, _ => by simp
  | k + 1, g => by
    have := places_lt k fun h x => g h (by omega)
    have := Nat.mul_le_mul_right (B ^ k) (g k (by omega))
    rw [sum_range_succ, pow_succ']; rw [Nat.succ_mul] at this; omega
theorem places_inj {B : ℕ} {a b : ℕ → ℕ} : ∀ k, (∀ h < k, a h < B) → (∀ h < k, b h < B) → ∑ h ∈ range k, a h * B ^ h = ∑ h ∈ range k, b h * B ^ h → ∀ h < k, a h = b h
  | 0, _, _, _ => nofun
  | k + 1, x, y, e => fun h lt => by
    rw [sum_range_succ, sum_range_succ, add_comm, add_comm _ (b k * _), mul_comm, mul_comm (b k),
      digit_eq (places_lt k fun h g => x h (by omega)) (places_lt k fun h g => y h (by omega))] at e
    by_cases g : h = k
    exacts [g ▸ e.1, places_inj k (fun h g => x h (by omega)) (fun h g => y h (by omega)) e.2 h (by omega)]
theorem long_lt (n) (a : List ℕ → ZMod p) : long n a < (2 ^ 64) ^ (n + 1) := places_lt _ fun _ _ => Nat.mod_lt _ (by norm_num)
open Classical in
/-- A number under M, moved in its run of k. -/
noncomputable def turn (k M : ℕ) (u r : ZMod k) (N : ℕ) : ℕ := if N < k * (M / k) ∧ IsUnit u then k * (N / k) + (N * u + r).val else N
theorem turn_in {k M N : ℕ} [NeZero k] (x : ZMod k) (h : N < k * (M / k)) : k * (N / k) + x.val < k * (M / k) := by
  have := Nat.mul_le_mul_left k (Nat.div_lt_of_lt_mul h); have := x.val_lt; rw [Nat.mul_succ] at *; omega
theorem turn_lt {k M N : ℕ} [NeZero k] {u r : ZMod k} (h : N < M) : turn k M u r N < M := by
  unfold turn; split
  exacts [(turn_in _ ‹_ ∧ _›.1).trans_le (Nat.mul_div_le ..), h]
theorem join_lt {n x y : ℕ} (hx : x < (2 ^ 64) ^ (n / 64 + 1)) (hy : y < 2 ^ n) : 2 ^ n * (x / 2 ^ n) + y < (2 ^ 64) ^ (n / 64 + 1) := by
  rw [← pow_mul, show 64 * (n / 64 + 1) = n + (64 * (n / 64 + 1) - n) by omega, pow_add] at *
  have := Nat.mul_le_mul_left (2 ^ n) (Nat.div_lt_of_lt_mul hx); rw [Nat.mul_succ] at this; omega
theorem longOf_lt (n) (s : List ℕ → List ℕ → ZMod p) : longOf n s < 2 ^ n := Nat.mod_lt _ (by positivity)
theorem long_words {n x : ℕ} (h : x < (2 ^ 64) ^ (n + 1)) : long n (clip [n] fun l => (((Bf.ofNat (x / (2 ^ 64) ^ l.headD 0)).toNat : ℕ) : ZMod p)) = x := by
  have (y : ℕ) : (Bf.ofNat y).toNat % 2 ^ 64 = y % 2 ^ 64 := by simp [Bf.ofNat, Bf.toNat]
  refine Eq.trans (sum_congr rfl fun h x => ?_) ((sum_places _ _ _).trans (Nat.mod_eq_of_lt h))
  rw [clip_in _ (In.single (Nat.le_of_lt_succ (mem_range.1 x))), val_word, this, List.headD_cons]
open Classical in
theorem turn_mod {k M N : ℕ} [NeZero k] {u r : ZMod k} : turn k M u r N % k = if N < k * (M / k) ∧ IsUnit u then (N * u + r).val else N % k := by
  unfold turn; split
  exacts [by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt _)], rfl]
theorem turn_inj {k M N N' : ℕ} [NeZero k] {u r : ZMod k} (h : turn k M u r N = turn k M u r N') : N = N' := by
  unfold turn at h; split_ifs at h with a b b
  · rw [digit_eq (ZMod.val_lt _) (ZMod.val_lt _)] at h
    have := (ZMod.natCast_eq_natCast_iff' ..).1 (a.2.mul_right_cancel (add_right_cancel (ZMod.val_injective _ h.2)))
    rw [← Nat.div_add_mod N k, h.1, this, Nat.div_add_mod]
  · exact absurd ⟨h ▸ turn_in _ a.1, a.2⟩ b
  · exact absurd ⟨h ▸ turn_in _ b.1, b.2⟩ a
  · exact h
theorem masked_val {a : ZMod p} {m j N : ℕ} {u rest ρ e} (h : σ m [j] = (N % oddPart a : ℕ)) :
    sumT (residues σ (oddPart a)) e (masked m (j, u, rest)) ρ = N * sumT (residues σ (oddPart a)) e u ρ + sumT (residues σ (oddPart a)) e rest ρ := by
  rw [masked, sumT_append, sumT_scaled rfl, Head.val_leaf, List.map_singleton, val_num, residue_back (b := (N : ZMod _)) (by rw [h, ZMod.val_natCast])]
theorem past_congr {now} {c : Claim} (h : ∀ i ∈ c.reads now, σ i = σ' i) : (∀ i ∈ ids c.terms, view σ i = view σ' i) ∧ ∀ k ∈ names c.terms, past (view σ) now k = past (view σ') now k :=
  ⟨fun i a => under_congr h i (List.mem_append_left _ a), fun k a => by
    unfold past coinsAt; split; swap; · rfl
    rw [under_congr h k.2 (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true ‹_›⟩)))]⟩
theorem readG_sub (m) {es : List (ℕ × List Term × List Term)} {n} (h : n < es.length) : let e := es.getD n (0, [], [])
    one (.leaf (8 * m + 2), [num e.1]) ∈ readG m es ∧ e.2.1 ⊆ readG m es ∧ e.2.2 ⊆ readG m es := by
  rw [List.getD_eq_getElem _ _ h]
  have := fun t (x : t ∈ one (.leaf (8 * m + 2), [num es[n].1]) :: es[n].2.1 ++ es[n].2.2) => show t ∈ readG m es from List.mem_flatMap.2 ⟨_, List.getElem_mem h, x⟩
  exact ⟨this _ (.head _), fun _ x => this _ (.tail _ (List.mem_append_left _ x)), fun _ x => this _ (.tail _ (List.mem_append_right _ x))⟩
/-- A stack in G reads its terms only. -/
theorem thirdStack_congr {ω rand rand' ρ now m es} (h : ∀ us ⊆ readG m es, sumT (viewG σ) (fun _ => 0) us (coinsAt (viewG σ)) = sumT (viewG σ') (fun _ => 0) us (coinsAt (viewG σ'))) :
    (How.thirdStack now m es).val ω rand σ ρ = (How.thirdStack now m es).val ω rand' σ' ρ := by
  simp only [How.val]
  refine congrArg _ (funext fun l => ite_congr rfl (fun lt => ?_) fun _ => rfl)
  obtain ⟨a, b, c⟩ := readG_sub m lt
  have := h [_] (List.cons_subset.2 ⟨a, nofun⟩)
  simp only [sumT_cons, sumT_nil, val_one, Head.val_leaf, List.map_cons, List.map_nil, val_num, Int.cast_one, one_mul, add_zero] at this
  rw [this, h _ b, h _ c]
end KL
