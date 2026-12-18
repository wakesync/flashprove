-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Each entry of a message has a mask of its own with the weight 1, and reads no mask of higher rank. -/
import Modular.Masks
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod.Sumcheck
open KL Finset Function
attribute [local irreducible] prime
variable [Setting] {g : Degrees} (ok : g.ranked) {e i b n j : ℕ}

variable (g) in
/-- The masks σ(i, e), and with e = E those of the last round: how many, their ranks and their places. -/
def many (e : ℕ) : ℕ := if e = g.E then g.more else g.reach e + 1
variable (g) in
def rankOf (e i : ℕ) : ℕ := if e = g.E then i else if e = 0 then g.first 0 + g.rounds - i else g.first e + i
variable (g) in
def steepOf : ℕ := if g.E > g.D then 6 else 0
variable (g) in
def placeAt (e i : ℕ) : ℕ := if e = g.E then g.masks - g.more + i else if i < steepOf g then e + g.E * i else steepOf g * g.E + e + g.D * (i - steepOf g)
include ok
theorem ranked_iff : 0 < g.D ∧ g.D ≤ g.E ∧ g.D ≤ g.last ∧ (g.D < g.E → 5 ≤ g.rounds) := of_decide_eq_true ok
omit ok in
theorem first_step (h : e + 1 < g.E) : g.first e = g.first (e + 1) + g.reach (e + 1) + 1 := by
  unfold Degrees.first
  rw [show g.E - e - 1 = g.E - (e + 1) - 1 + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons]; omega
theorem first_eq (h : e < g.E) : g.first e = g.more + (g.rounds + 1) * (g.D - 1 - e) + 6 * (g.E - 1 - max e (g.D - 1)) := by
  obtain ⟨a, b, -⟩ := ranked_iff ok
  obtain ⟨d, hd⟩ : ∃ d, g.E = e + 1 + d := ⟨g.E - e - 1, by omega⟩
  induction d generalizing e with
  | zero => simp [Degrees.first, hd, show g.D - 1 - e = 0 by omega]
  | succ d ih =>
    rw [first_step (by omega), ih (by omega) (by omega), Degrees.reach, steepRounds]
    split
    · rw [show g.D - 1 - e = g.D - 1 - (e + 1) + 1 by omega, Nat.mul_succ]; omega
    · rw [if_pos (by omega), show g.D - 1 - e = 0 by omega, show g.D - 1 - (e + 1) = 0 by omega]; omega
omit ok in
theorem first_lt {e'} (h : e < e') (h' : e' < g.E) : g.first e' + g.reach e' < g.first e := by
  induction h with
  | refl => rw [first_step h']; exact Nat.lt_succ_self _
  | step _ ih => have := ih (by omega); have := first_step h'; simp only [Nat.succ_eq_add_one] at *; omega
theorem masks_eq : g.masks = g.more + steepOf g * g.E + g.D * (g.rounds + 1 - steepOf g) := by
  obtain ⟨a, b, -, c⟩ := ranked_iff ok
  rw [Degrees.masks, first_eq ok (by omega), steepOf]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_one_of_ne_zero a.ne'
  split
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (c ‹_›); obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le b
    rw [hu, hd, hk, show d + 1 + u - 1 - max 0 (d + 1 - 1) = u by omega, show 5 + k + 1 - 6 = k by omega]; simp; ring
  · rw [show g.E = g.D by omega, hd]; simp; ring
theorem reach_zero : g.reach 0 = g.rounds := if_pos (ranked_iff ok).1
theorem rankOf_inj {e' i'} (h : e ≤ g.E) (h' : e' ≤ g.E) (l : i < many g e) (l' : i' < many g e') (x : rankOf g e i = rankOf g e' i') : e = e' ∧ i = i' := by
  have z := reach_zero ok
  have within {e i} (l : i < many g e) (ne : e ≠ g.E) : g.more ≤ g.first e ∧ g.first e ≤ rankOf g e i ∧ rankOf g e i ≤ g.first e + g.reach e := by
    rw [many, if_neg ne] at l; rw [rankOf, if_neg ne]; refine ⟨Nat.le_add_right .., ?_⟩; split <;> subst_vars <;> omega
  have same : e = e' := by
    by_cases a : e = g.E <;> by_cases a' : e' = g.E
    · omega
    · have := within l' a'; simp only [many, rankOf, if_pos a] at l x; simp only [rankOf] at this; omega
    · have := within l a; simp only [many, rankOf, if_pos a'] at l' x; simp only [rankOf] at this; omega
    · have := within l a; have := within l' a'
      rcases lt_trichotomy e e' with o | o | o; exacts [by have := first_lt (g := g) o (by omega); omega, o, by have := first_lt (g := g) o (by omega); omega]
  subst same; refine ⟨rfl, ?_⟩
  unfold rankOf at x; unfold many at l l'; split_ifs at x l l' <;> subst_vars <;> omega
theorem rankOf_lt (h : e ≤ g.E) (l : i < many g e) : rankOf g e i < g.masks := by
  have : g.more ≤ g.first 0 := Nat.le_add_right ..
  unfold rankOf Degrees.masks; unfold many at l; split_ifs at l ⊢ <;> try omega
  have := first_lt (g := g) (e := 0) (e' := e) (by omega) (by omega); omega
theorem low_of (ne : e < g.E) (l : i < many g e) (h : steepOf g ≤ i) : e < g.D ∧ i ≤ g.rounds := by
  unfold many Degrees.reach steepRounds at l; unfold steepOf at h; split_ifs at l h <;> omega
theorem placeAt_lt (h : e < g.E) (l : i < many g e) : placeAt g e i < g.masks - g.more ∧ (i < steepOf g ↔ placeAt g e i < steepOf g * g.E) := by
  rw [masks_eq ok, placeAt, if_neg h.ne]; split
  · have : g.E * (i + 1) ≤ g.E * steepOf g := Nat.mul_le_mul_left _ ‹_›
    rw [Nat.mul_succ, mul_comm _ (steepOf g)] at this; omega
  · have := low_of ok h l (by omega)
    have : g.D * (i - steepOf g + 1) ≤ g.D * (g.rounds + 1 - steepOf g) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this; omega
theorem placeAt_lt' (h : e ≤ g.E) (l : i < many g e) : placeAt g e i < g.masks := by
  rcases h.lt_or_eq with h | rfl
  · have := (placeAt_lt ok h l).1; omega
  · have := masks_eq ok; simp only [placeAt, many, if_true] at l ⊢; omega
theorem placeAt_inj {e' i'} (h : e ≤ g.E) (h' : e' ≤ g.E) (l : i < many g e) (l' : i' < many g e') (x : placeAt g e i = placeAt g e' i') : e = e' ∧ i = i' := by
  have digit {m a b a' b' : ℕ} (u : a < m) (u' : a' < m) (y : a + m * b = a' + m * b') : a = a' ∧ b = b' := by
    have := congrArg (· % m) y; simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u, Nat.mod_eq_of_lt u'] at this
    exact ⟨this, Nat.eq_of_mul_eq_mul_left (by omega) (show m * b = m * b' by omega)⟩
  rcases h.lt_or_eq with h | rfl <;> rcases h'.lt_or_eq with h' | rfl
  · have a := (placeAt_lt ok h l).2; have a' := (placeAt_lt ok h' l').2
    rw [x, ← a'] at a; simp only [placeAt, h.ne, h'.ne, if_false, ← a] at x; split at x
    · exact digit h h' x
    · have := digit (low_of ok h l (by omega)).1 (low_of ok h' l' (by omega)).1 (b := i - steepOf g) (b' := i' - steepOf g) (by omega); omega
  · have := (placeAt_lt ok h l).1; rw [x, placeAt, if_pos rfl] at this; omega
  · have := (placeAt_lt ok h' l').1; rw [← x, placeAt, if_pos rfl] at this; omega
  · simpa [placeAt] using x
theorem rankF_eq (j t) : rankF g j t = ∑ e ∈ range (g.E + 1), ∑ i ∈ range (many g e), (if j = rankOf g e i then 1 else 0) * if t = placeAt g e i then 1 else 0 := by
  obtain ⟨a, b, -, c⟩ := ranked_iff ok
  let T (e i : ℕ) : F := (if j = rankOf g e i then 1 else 0) * if t = placeAt g e i then 1 else 0
  have block (start step i₀ n : ℕ) (pos : 0 < step) (le : step ≤ g.E) (fit : i₀ + n ≤ g.rounds + 1) (at' : ∀ e < step, ∀ i < n, placeAt g e (i₀ + i) = start + e + step * i) :
      ((List.range' 1 (step - 1)).map fun e => ∑ i ∈ range n, (if j = g.first e + i₀ + i then 1 else 0) * if t = start + e + step * i then (1 : F) else 0).sum +
      ∑ m ∈ range n, ∑ i ∈ range n, ((if j = g.first 0 + g.rounds + 1 - i₀ - n + m then 1 else 0) * if t = start + step * i then 1 else 0) *
        (if m + i = n - 1 then 1 else 0) = ∑ e ∈ range step, ∑ i ∈ range n, T e (i₀ + i) := by
    obtain ⟨step, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
    rw [sum_range_succ', List.range'_eq_map_range, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, sum_comm (s := range n)]
    refine congrArg₂ _ (sum_congr rfl fun e m => sum_congr rfl fun i l => ?_) (sum_congr rfl fun i l => ?_) <;> replace l := mem_range.1 l
    · have := mem_range.1 m
      simp only [T, at' (e + 1) (by omega) i l, rankOf, if_neg (show e + 1 ≠ g.E by omega), if_neg e.succ_ne_zero, add_comm 1 e, add_assoc]
    · rw [sum_eq_single (n - 1 - i) (fun m _ _ => by rw [if_neg (show m + i ≠ n - 1 by omega), mul_zero]) (by simp; omega), if_pos (show n - 1 - i + i = n - 1 by omega)]
      simp only [T, at' 0 pos i l, rankOf, if_neg (show 0 ≠ g.E by omega), if_true, mul_one, add_zero]
      rw [show g.first 0 + g.rounds + 1 - i₀ - n + (n - 1 - i) = g.first 0 + g.rounds - (i₀ + i) by omega]
  have le : steepOf g ≤ g.rounds + 1 := by unfold steepOf; split <;> omega
  have drop (l : List (ℕ × ℕ × ℕ × ℕ)) (f : _ → F) (z : ∀ x, x.2.2.2 = 0 → f x = 0) : ((l.filter (·.2.2.2 > 0)).map f).sum = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons x l ih => 
      rw [List.filter_cons]; split <;> rename_i p
      · rw [List.map_cons, List.sum_cons, ih]; rfl
      · rw [ih, List.map_cons, List.sum_cons, z x (by simpa using p), zero_add]
  rw [rankF, blocks, drop _ _ fun x z => by simp [z], sum_range_succ, add_comm]
  refine congrArg₂ _ ?_ (by simp [many, rankOf, placeAt])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero (_ : F)]
  refine (congrArg₂ _ (block 0 g.E 0 (steepOf g) (by omega) le_rfl (by omega) fun e h i l => by simp [placeAt, h.ne, l])
    (block (steepOf g * g.E) g.D (steepOf g) (g.rounds + 1 - steepOf g) a b (by omega) fun e h i l => by simp [placeAt, show e ≠ g.E by omega])).trans ?_
  rw [show range g.D = (range g.E).filter (· < g.D) by ext; simp; omega, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e m => ?_
  have := mem_range.1 m
  rw [many, if_neg this.ne, Degrees.reach]; simp only [zero_add]; split
  · rw [← sum_range_add (T e), Nat.add_sub_cancel' le]
  · rw [steepOf, if_pos (by omega), add_zero]; rfl
variable (g) in
/-- The mask of rank j. -/
def ranked (σ : ℕ → F) (j : ℕ) : F := ∑ t ∈ range g.masks, rankF g j t * σ t
theorem ranked_eq (σ j) : ranked g σ j = ∑ e ∈ range (g.E + 1), ∑ i ∈ range (many g e), if j = rankOf g e i then σ (placeAt g e i) else 0 := by
  simp only [ranked, rankF_eq ok, sum_mul, sum_comm (s := range g.masks)]
  refine sum_congr rfl fun e m => sum_congr rfl fun i l => ?_
  simp [placeAt_lt' ok (mem_range_succ_iff.1 m) (mem_range.1 l)]
theorem ranked_at (σ) (h : e ≤ g.E) (l : i < many g e) : ranked g σ (rankOf g e i) = σ (placeAt g e i) := by
  rw [ranked_eq ok, sum_eq_single e (fun e' m ne => sum_eq_zero fun i' l' => if_neg fun x => ne (rankOf_inj ok h (mem_range_succ_iff.1 m) l (mem_range.1 l') x).1.symm)
    (by simp; omega), sum_eq_single i (fun i' l' ne => if_neg fun x => ne (rankOf_inj ok h h l (mem_range.1 l') x).2.symm) (by simp; omega), if_pos rfl]

variable (g) in
/-- mu, and the coefficients that the rounds send. -/
def Entry (b n : ℕ) : Prop := b ≤ g.rounds ∧ (n = 0 ∨ 0 < b ∧ 2 ≤ n ∧ n ≤ g.at' (b - 1))
variable (g) in
def leader (b n : ℕ) : ℕ × ℕ := if n > g.D ∧ g.rounds - b = 0 then (g.E, n - 1 - g.D) else if n > 0 then (n - 1, b - 1) else (0, b)
theorem Entry.cases (x : Entry g b n) : b = g.rounds ∧ g.D < n ∧ n ≤ g.last ∧ leader g b n = (g.E, n - 1 - g.D) ∨
    (0 < b ∧ 2 ≤ n ∧ n ≤ g.E ∧ b ≤ g.reach (n - 1) ∧ ¬(n > g.D ∧ g.rounds - b = 0)) ∧ leader g b n = (n - 1, b - 1) ∨ n = 0 ∧ leader g b n = (0, b) := by
  obtain ⟨a, c, d, -⟩ := ranked_iff ok
  unfold Entry Degrees.at' steepRounds at x; unfold leader Degrees.reach steepRounds
  split_ifs at x ⊢ <;> first | omega | (left; refine ⟨?_, ?_, ?_, rfl⟩ <;> omega) | (right; left; refine ⟨?_, rfl⟩; omega) | (right; right; refine ⟨?_, rfl⟩; omega)
theorem Entry.leads (x : Entry g b n) : (leader g b n).1 ≤ g.E ∧ (leader g b n).2 < many g (leader g b n).1 := by
  have := ranked_iff ok; have := reach_zero ok; have := x.1
  rcases x.cases ok with ⟨-, a, c, e⟩ | ⟨a, e⟩ | ⟨a, e⟩ <;> rw [e] <;> simp only [many, Degrees.more, if_true] <;> (try rw [if_neg (by omega)]) <;> omega
theorem Entry.inj {b' n'} (x : Entry g b n) (y : Entry g b' n') (e : leader g b n = leader g b' n') : b = b' ∧ n = n' := by
  have := ranked_iff ok
  rcases x.cases ok with ⟨_, _, _, u⟩ | ⟨_, u⟩ | ⟨_, u⟩ <;> rcases y.cases ok with ⟨_, _, _, v⟩ | ⟨_, v⟩ | ⟨_, v⟩ <;>
    rw [u, v, Prod.mk.injEq] at e <;> omega
theorem Entry.share (x : Entry g b n) (ρ) (le : rankOf g (leader g b n).1 (leader g b n).2 ≤ j) :
    shareF g b n ρ j = if rankOf g (leader g b n).1 (leader g b n).2 = j then 1 else 0 := by
  obtain ⟨pos, DE, -, five⟩ := ranked_iff ok
  have := x.1
  unfold shareF shareFrom; dsimp only
  rcases x.cases ok with ⟨u, a, c, e⟩ | ⟨a, e⟩ | ⟨rfl, e⟩ <;> rw [e] at le ⊢ <;> dsimp only at le ⊢
  · rw [if_pos (by omega), rankOf, if_pos rfl]
  · rw [rankOf, if_neg (by omega), if_neg (by omega)] at le
    rw [if_neg a.2.2.2.2, if_pos (by omega), rankOf, if_neg (show n - 1 ≠ g.E by omega), if_neg (show n - 1 ≠ 0 by omega), sum_eq_zero, sum_eq_zero, add_zero, add_zero] <;>
      intro m l <;> replace l := mem_range.1 l <;> rw [if_neg, zero_mul]
    · by_cases lt : n < g.E
      · have := first_lt (g := g) (e := n - 1) (by omega) lt; omega
      · rw [Degrees.reach, if_neg (by omega), if_neg lt] at l; omega
    · omega
  · rw [rankOf, if_neg (by omega), if_pos rfl] at le
    have more : g.more ≤ g.first 0 := Nat.le_add_right ..
    rw [if_neg (by omega), if_neg (by omega), rankOf, if_neg (show 0 ≠ g.E by omega), if_pos rfl, Nat.add_sub_assoc this, List.sum_eq_zero, sum_eq_zero, sum_eq_zero]
    · simp
    · intro m l; rw [if_neg (by have := mem_range.1 l; omega), mul_zero]
    · intro m l; rw [if_neg (by have := mem_range.1 l; omega), zero_mul]
    simp only [List.map_map, List.forall_mem_map, List.mem_filter, decide_eq_true_eq, comp_apply]
    rintro ⟨⟨top, w⟩, y⟩ ⟨m, reach, -, up⟩
    have room : (g.reach top + 1) * w + g.first top ≤ g.first 0 := by
      have z := first_eq ok (e := 0) (by omega)
      rcases List.mem_append.1 (List.of_mem_zip m).1 with m | m
      · cases List.mem_singleton.1 m
        dsimp only at up
        rw [z, first_eq ok (by omega), Degrees.reach, if_pos (by omega), max_eq_right (by omega : 1 ≤ g.D - 1)]; simp; omega
      · split at m; swap; · cases m
        cases List.mem_singleton.1 m
        rw [z, first_eq ok (by omega), Degrees.reach, if_neg (by omega), if_pos (by omega), steepRounds, show g.D - 1 - (g.E - 1) = 0 by omega]; omega
    have none (e) (he : e ∈ range w) (m) (hm : m ∈ range (g.reach top + 1 - b)) : (g.reach top + 1) * e + (g.first top + b) + m ≠ j := by
      have := Nat.mul_le_mul_left (g.reach top + 1) (mem_range.1 he); have := mem_range.1 hm
      rw [Nat.mul_succ] at *; omega
    unfold bandTerm; dsimp only
    rw [sum_eq_zero, sum_eq_zero, ite_self, ite_self, add_zero] <;> exact fun e he => sum_eq_zero fun m hm => by simp [none e he m hm]
variable (g) in
/-- The number of the mask that covers an entry. -/
def covering (b n : ℕ) : ℕ := placeAt g (leader g b n).1 (leader g b n).2
theorem Entry.lt (x : Entry g b n) : covering g b n < g.masks := placeAt_lt' ok (x.leads ok).1 (x.leads ok).2
theorem Entry.apart {b' n'} (x : Entry g b n) (y : Entry g b' n') (e : covering g b n = covering g b' n') : b = b' ∧ n = n' :=
  x.inj ok y (Prod.ext_iff.2 (placeAt_inj ok (x.leads ok).1 (y.leads ok).1 (x.leads ok).2 (y.leads ok).2 e))
/-- **The shares and the idle masks give all masks.** -/
theorem masks_follow {σ σ' : ℕ → F} (h : ∀ t < g.masks, σ t = σ' t ∨ ∃ b n ρ, Entry g b n ∧ covering g b n = t ∧ shareOf g σ b n ρ = shareOf g σ' b n ρ)
    (x : Entry g b n) : σ (covering g b n) = σ' (covering g b n) := by
  suffices ∀ j, ranked g σ j = ranked g σ' j from (ranked_at ok σ (x.leads ok).1 (x.leads ok).2).symm.trans ((this _).trans (ranked_at ok σ' (x.leads ok).1 (x.leads ok).2))
  intro j
  induction j using Nat.strong_induction_on with | _ j ih =>
  rw [ranked_eq ok, ranked_eq ok]
  refine sum_congr rfl fun e m => sum_congr rfl fun i l => if_ctx_congr .rfl (fun u => ?_) fun _ => rfl
  have m := mem_range_succ_iff.1 m; have l := mem_range.1 l
  refine (h _ (placeAt_lt' ok m l)).elim id fun ⟨b, n, ρ, y, c, s⟩ => ?_
  obtain ⟨rfl, rfl⟩ := placeAt_inj ok (y.leads ok).1 m (y.leads ok).2 l c
  have this (σ) : shareOf g σ b n ρ = ∑ k ∈ range j, shareF g b n ρ k * ranked g σ k + ranked g σ j := by
    have lt := u ▸ rankOf_lt ok m l
    simp only [shareOf, mul_assoc, ← mul_sum]
    rw [← sum_range_add_sum_Ico _ lt.le, sum_eq_single_of_mem j (mem_Ico.2 ⟨le_rfl, lt⟩) fun k a ne => by
      rw [y.share ok ρ (u ▸ (mem_Ico.1 a).1), if_neg (u ▸ ne.symm), zero_mul], y.share ok ρ u.ge, if_pos u.symm, one_mul]; rfl
  rw [this, this, sum_congr rfl fun k a => by rw [ih k (mem_range.1 a)], add_right_inj, u, ranked_at ok _ m l, ranked_at ok _ m l] at s
  exact s
end Readable.Direct.Mod.Sumcheck
