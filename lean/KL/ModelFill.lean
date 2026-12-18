-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelFill.lean: the honest values keep the rules on tokens and on the head. -/
import KL.ModelHonest
namespace KL.Ends.Model
open Finset Function FlashProve Spec Request
variable [Hush] {S : Model} {H : Body.Honest} {most : ℕ} {W : World} {R : ℕ → ℕ → Request} {e : Env} {c s t j : ℕ} {Λ : List ℕ → Row} {z : Request → ℕ → ℤ}
/-- What any function's honest ends share. -/
structure Common (S : Model) (W : World) (R : ℕ → ℕ → Request) (Λ : List ℕ → Row) (z : Request → ℕ → ℤ) : Prop where
  ok : S.ok
  some : 0 < S.vocabulary
  shaped : S.Shaped W.guard
  data : Based S.data W
  laid : (∀ key ∈ commonKeys, ∀ i l, planes W (cell key i) l = S.common Λ W.guard R z key i l) ∧
    ∀ key ∈ ["noise#stored", "safeguard/steps"], ∀ i l, |S.store W.weights Λ W.guard R key i l| ≤ 2 ^ 126 → W (cell key i) l = S.store W.weights Λ W.guard R key i l
  served : ∀ c s, (R c s).Valid S.toTerms ∨ R c s = S.blank
structure Filled (S : Model) (H : Body.Honest) (most : ℕ) (W : World) (R : ℕ → ℕ → Request) : Prop where
  ok : S.ok
  fits : S.fits H most
  forces : S.tokenRules.Hold W → ∀ c < S.cards, ∀ s < S.slots, Base S W c s
  short : ∀ u t, (∀ t c, |u t c| ≤ (S.body.most : ℤ)) ∧ (∀ t, S.Lined W.weights (u t)) → t < S.rows → ∑ c ∈ range S.inputs, S.body.out W.weights u t c ^ 2 ≤ (H.length : ℤ) ^ 2
  reach : S.Reaches H most ∧ (S.gauged → S.bears S.rows)
  valid : S.Valid H W.weights
  shaped : S.Shaped W.guard
  data : Based S.data W
  laid : S.Laid W.weights W.guard R W
  served : ∀ c s, (R c s).Valid S.toTerms ∨ R c s = S.blank
section
omit [Hush]
@[simp] theorem bit_when (P : Prop) [Decidable P] : bit (if P then 1 else 0) 0 = if P then 1 else 0 := by split_ifs <;> rfl
theorem spell_fit {x : ℤ} {n} (h : 0 ≤ x ∧ x < 2 ^ n) : spell (bit x) 0 n = x := (spell_bit x n).trans (Int.emod_eq_of_lt h.1 h.2)
theorem spell_high {b : ℕ → ℤ} {f k n x} (h : ∀ n, Bits b n) (hx : spell b f (k + n) = x) : spell b (f + k) n = x / 2 ^ k := ((h _).floor (hx.symm.trans (spell_add k n)) le_rfl).symm
theorem lay_fit {T : Cell} {n x} {a : Ex} (hT : T.bits W e = bit x) (ha : a.val W e = x) (h : 0 ≤ x ∧ x < 2 ^ n) : (lay T n a).At W e := lay_at.2 ⟨by rw [hT, ha, spell_fit h, sub_self]; exact dvd_zero _, hT ▸ bit_bits _ _⟩
theorem pack_at : ∀ (l : List (ℕ × ℤ)) (k f n x), l[k]? = some (n, x) → f = ((l.take k).map (·.1)).sum → 0 ≤ x ∧ x < 2 ^ n → spell (pack l) f n = x
  | _ :: _, 0, _, _, _, rfl, rfl, h => spell_pack_head.trans (Int.emod_eq_of_lt h.1 h.2)
  | (m, _) :: l, k + 1, f, n, x, a, b, h => by simp at b; rw [spell_pack_tail (by omega)]; exact pack_at l k _ n x a (by simp; omega) h
theorem self_here (h : Ok e) : Here S (e S.card) (e S.slot) (e S.row) e := ⟨h, rfl, rfl, rfl⟩
theorem lit_of {key v d} (hd : d ≤ v.top) (h : ∀ i, planes W (cell key) [c, s, t, i] 0 = when (i = d)) : Lit S W c s t key v d := ⟨hd, fun e k => by
  have := k.ok v
  unfold digitOn; split_ifs <;> first | rfl | omega | simp [k.card, k.slot, k.row, *]⟩
theorem digit_at {key v d} (L : Lit S W c s t key v d) (h : Here S c s t e) (B : ∀ l, Bits (planes W (cell key) l) 1) (hv : v.name ≠ 0 ∧ v.name ≠ 1 ∧ v.name ≠ 40 := by simp) : (S.digitRules key v).At W e := by
  unfold digitRules; split_ifs
  · exact ⟨nofun, nofun, nofun⟩
  · refine at_iff.2 ⟨List.forall_mem_singleton.2 (zero_dvd ?_), List.forall_mem_singleton.2 (B _)⟩
    rw [Ex.val_sub, Ex.val_sum, sum_one (g := fun _ => 1) L.1 fun i hi => by simp [L.2 _ (h.set hi hv)]]; rfl
theorem Rows.congr {x y x' y'} (A : Base S W c s) (h : Rows S W c s x' y') (k : ∀ t < S.rows, x' t = x t ∧ y' t = y t) : Rows S W c s x y := by
  have f {t} (this : t < S.rows) : fed x t = fed x' t ∧ x t = x' t ∧ y t = y' t :=
    ⟨List.map_congr_left fun i m => (k i (by have := List.mem_range.1 m; omega)).1.symm, (k t this).1.symm, (k t this).2.symm⟩
  exact ⟨fun t ht => (k t ht).1 ▸ (k t ht).2 ▸ h.lt t ht, fun g => by simpa only [f (A.lt g)] using h.token g, fun g => by simpa only [f (A.lt g)] using h.raw g,
    fun g p => by simpa only [f (p ▸ A.place g.ok)] using h.probe g p, h.held.1, fun g p => by simpa only [f (p ▸ A.place g.ok)] using h.held.2 g p⟩
end
abbrev Hot (S : Model) (W : World) (e : Env) (K : ℕ × ℕ × ℕ) (k0 k1 k2 k3 : String) (x : ℕ) : Prop :=
  (S.hotRules K k0 k1 k2 k3).At W e ∧ (S.spelled K k0 k1 k2 k3).val W e = x ∧ ∀ a, Reads W a → (S.picking K k0 k1 k2 k3 a).val W e = (a (.num x)).val W e
/-- The honest gaps are those of the claim. -/
def Gaps (S : Model) (W : World) (R : ℕ → ℕ → Request) (Λ : List ℕ → Row) (z : Request → ℕ → ℤ) (D : Sampler) : Prop := ∀ c s t, let G := S.gapAt Λ W.guard (R c s) z t
  0 ≤ G ∧ (Judged (R c s) t → G = (R c s).gaps D t) ∧ (S.question ≠ 0 ∧ t = (R c s).length + S.question - 1 → t < S.rows → G = 0)
namespace Common
variable (A : Common S W R Λ z)
include A
theorem bits {key} (i l n) (h : key ∈ commonKeys := by simp [commonKeys]) : Bits (planes W (cell key i) l) n := A.laid.1 key h i l ▸ common_bits _ _ _ _ _ _ _ _ _
theorem lt (c s t) : S.tokenAt W.guard (R c s) t < S.vocabulary ∧ S.nextAt Λ W.guard (R c s) t < S.vocabulary := by
  have v0 := A.some
  have tk := token_lt v0 ((A.served c s).elim (·.2.2.2.1) fun k => by simp [k, blank, v0])
  refine ⟨?_, by unfold nextAt following; split_ifs with k; exacts [(answer_spec _ (A.ok.2.2.2.2.2.2 k.1).1 _).1, v0, tk _]⟩
  rw [tokenAt, withQuestion_at]; split_ifs
  exacts [tk t, by have := A.shaped.2.2 (t - (R c s).length) (by omega); omega, v0]
theorem sizes (h : Ok e) : e S.card < S.cards ∧ e S.slot < S.slots ∧ e S.row < S.rows ∧ e S.word < S.lines ∧ e S.channel < S.channels := by
  obtain ⟨⟨_, _, _, _, _⟩, _, ⟨_, _, _, -⟩, -⟩ := A.ok
  have := h S.card; have := h S.slot; have := h S.row; have := h S.word; have := (A.lt 0 0 0).1
  exact ⟨by simp only at *; omega, by simp only at *; omega, by simp only at *; omega, by simp only at *; omega, Nat.lt_succ_of_le (h S.channel)⟩
theorem hot {K k0 k1 k2 k3 x} (cut : S.Cuts K) (hx : x < S.vocabulary) (h : Here S c s t e) (m : ∀ k ∈ [k0, k1, k2, k3], k ∈ commonKeys) (T : ∀ i, planes W (cell k0) [c, s, t, i] 0 = when (i = x / (K.2.1 * K.2.2 * 32)) ∧
    planes W (cell k1) [c, s, t, i] 0 = when (i = x / (K.2.2 * 32) % K.2.1) ∧ planes W (cell k2) [c, s, t, i] 0 = when (i = x / 32 % K.2.2) ∧ planes W (cell k3) [c, s, t, i] 0 = when (i = x % 32)) :
    Hot S W e K k0 k1 k2 k3 x := by
  obtain ⟨-, -, ⟨-, -, l0, -⟩, -⟩ := A.ok; obtain ⟨-, -, b0, e0, k0, -⟩ := id cut
  have : x / (K.2.1 * K.2.2 * 32) < K.1 := Nat.div_lt_of_lt_mul ((hx.trans_le l0).trans_eq (by rw [← k0]; ring))
  have l0 := lit_of (S := S) (v := part K) (by simp only; omega) fun i => (T i).1
  have l1 := lit_of (S := S) (v := block K) (Nat.le_sub_one_of_lt (Nat.mod_lt _ b0)) fun i => (T i).2.1
  have l2 := lit_of (S := S) (v := entry K) (Nat.le_sub_one_of_lt (Nat.mod_lt _ e0)) fun i => (T i).2.2.1
  have l3 := lit_of (S := S) (v := lane) (by simp only; omega) fun i => (T i).2.2.2
  simp only [List.forall_mem_cons] at m
  refine ⟨all_at.2 ?_, hot_of cut A.data l0 l1 l2 l3 ?_ e h⟩
  · simp only [List.forall_mem_cons]
    exact ⟨digit_at l0 h (A.bits 0 · 1 m.1), digit_at l1 h (A.bits 0 · 1 m.2.1), digit_at l2 h (A.bits 0 · 1 m.2.2.1), digit_at l3 h (A.bits 0 · 1 m.2.2.2.1), nofun⟩
  · rw [mul_comm K.2.2 32, show K.2.1 * K.2.2 * 32 = 32 * K.2.2 * K.2.1 by ring, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have a := Nat.div_add_mod x 32; have b := Nat.div_add_mod (x / 32) K.2.2; have c := Nat.div_add_mod (x / 32 / K.2.2) K.2.1
    generalize x / 32 / K.2.2 / K.2.1 = p, x / 32 / K.2.2 % K.2.1 = q, x / 32 % K.2.2 = u, x % 32 = z at *
    rw [← c] at b; rw [← b] at a; rw [← a]; ring
theorem tokens (h : Here S c s t e) : Hot S W e S.byCard "token0" "token1" "token2" "token3" (S.tokenAt W.guard (R c s) t) ∧ Hot S W e S.cut "next0" "next1" "next2" "next3" (S.nextAt Λ W.guard (R c s) t) :=
  ⟨A.hot A.ok.cuts.1 (A.lt c s t).1 h (by simp [commonKeys]) (by simp [A.laid.1, commonKeys, common, shared]), A.hot A.ok.cuts.2 (A.lt c s t).2 h (by simp [commonKeys]) (by simp [A.laid.1, commonKeys, common, shared])⟩
theorem noised (c s t v) : 0 ≤ S.noised Λ W.guard (R c s) t v ∧ S.noised Λ W.guard (R c s) t v < 2 ^ 15 := by
  have : (R c s).noise t v < 32767 := noise_lt ((A.served c s).elim (·.2.2.1) fun k => by simp [k, blank])
  unfold Model.noised; split_ifs <;> omega
omit A in
theorem upTo_eq {g r} (J : Judged r t) : S.upTo g r t = r.text.take (t + 1) := fed_eq (show t < r.length by omega) fun i hi => by rw [tokenAt, withQuestion_at, if_pos (by omega)]; rfl
theorem gap (cold : S.heats = 0) : Gaps S W R Λ z (.plain S.vocabulary Λ) := fun c s t => by
  have y := (A.lt c s t).2
  rw [gapAt, if_neg (not_not.2 cold)]
  refine ⟨sub_nonneg.2 (le_largest (fun v => Λ (S.upTo W.guard (R c s) t) v + S.noised Λ W.guard (R c s) t v) y), fun J => show _ = (R c s).gap S.vocabulary Λ t from ?_, fun k _ => ?_⟩
  · rw [nextAt, if_neg (by omega), following_eq J.1] at y
    rw [best, nextAt, if_neg (by omega), following_eq J.1, upTo_eq J, Request.gap]
    generalize Λ _ = L
    have n (v) (hv : v < S.vocabulary) : S.noised Λ W.guard (R c s) t v - S.noised Λ W.guard (R c s) t ((R c s).token (t + 1)) = (R c s).lead t v := by
      rw [Model.noised, Model.noised, if_pos ⟨J, hv⟩, if_pos (And.intro J y), if_neg (lt_irrefl _), lead]; ring
    refine le_antisymm (sub_le_iff_le_add.2 (largest_le (by omega) fun v hv => ?_)) (largest_le (by omega) fun v hv => ?_)
    · linarith [n v hv, le_largest (fun v => L v - L ((R c s).token (t + 1)) + (R c s).lead t v) hv]
    · linarith [n v hv, le_largest (fun v => L v + S.noised Λ W.guard (R c s) t v) hv]
  · have c0 := (A.ok.2.2.2.2.2.2 k.1).1
    refine le_antisymm (sub_nonpos.2 (largest_le (by omega) fun v hv => le_trans ?_ (le_add_of_nonneg_right (A.noised ..).1))) (sub_nonneg.2 (le_largest (fun v => Λ (S.upTo W.guard (R c s) t) v + S.noised Λ W.guard (R c s) t v) y))
    rw [Model.noised, if_neg (by omega), nextAt, if_pos k]; split_ifs with z
    exacts [by simpa only [rank_eq, if_pos z.1, z.2.2] using (S.answer_rank c0 _).2 z.2.2 v hv, (add_zero _).trans_le ((le_largest _ hv).trans_eq (S.answer_spec c0 _).2.symm)]
end Common
namespace Filled
variable (A : Filled S H most W R)
include A
theorem common : Common S W R (S.logits W.weights) (S.ending W.weights W.guard) := ⟨A.ok, A.fits.2.1.2.1, A.shaped, A.data, ⟨fun key m i l => by
  have := (show ∀ k ∈ commonKeys, k ∈ tableKeys ∧ k ≠ "safeguard/verdict" by decide) key m; rw [A.laid.1 key this.1, table, if_neg this.2, early, if_pos m], fun key m => A.laid.2 key (List.mem_of_mem_drop (i := 9) m)⟩, A.served⟩
theorem bits {key} (i l n) (h : key ∈ tableKeys := by simp [tableKeys]) : Bits (planes W (cell key i) l) n := A.laid.1 key h i l ▸ table_bits _ _ _ _ _ _ _ _
theorem tokenRules : S.tokenRules.Hold W := fun e he => by
  obtain ⟨⟨x0, -, x1⟩, y0, -, y1⟩ := A.common.tokens (self_here he)
  obtain ⟨-, -, ⟨-, -, l0, -⟩, -, ⟨-, -, m0, m1, m2, -⟩, -⟩ := A.ok
  simp only [Model.tokenRules, all_at, at_iff, List.forall_mem_cons, Ex.val_sub]
  rw [x1 _ (by intro K e i j k l; simp), y1 _ (by intro K e i j k l; simp)]
  refine ⟨x0, y0, ⟨⟨zero_dvd ?_, zero_dvd ?_, nofun⟩, nofun⟩, nofun⟩
  · rw [Ex.val_leaf, show embedded = cell "embedded" from rfl, A.laid.2 _ (by simp [storeKeys]) _ _ (by simp only [store, if_true]; exact (A.valid.2.looked A.ok ..).trans (by omega))]
    simp [store, World.weights, looked, (A.common.lt ..).1.trans_le l0, (A.common.sizes he).2.2.2.2]
  · have := ((A.valid.2.2 _ ((A.common.lt (e S.card) (e S.slot) (e S.row)).2.trans_le l0)).2.2 _ (Nat.lt_succ_of_le (he S.input)))
    rw [Ex.val_leaf, A.laid.2 _ (by simp [storeKeys]) _ _ (by simp [store, abs_le]; omega)]; simp [store, World.weights]
theorem base (h : Here S c s t e) : Base S W c s := A.forces A.tokenRules _ (h.card ▸ (A.common.sizes h.ok).1) _ (h.slot ▸ (A.common.sizes h.ok).2.1)
theorem rows (h : Here S c s t e) : Rows S W c s (S.tokenAt W.guard (R c s)) (S.nextAt (S.logits W.weights) W.guard (R c s)) := by
  obtain ⟨x, y, k⟩ := (A.base h).tokens
  refine k.congr (A.base h) fun t ht => ?_
  obtain ⟨e, g, -⟩ := (A.base h).here ht
  exact ⟨Nat.cast_injective ((k.token g).1.symm.trans (A.common.tokens g).1.2.1), Nat.cast_injective ((k.token g).2.1.symm.trans (A.common.tokens g).2.2.1)⟩
theorem reached {x} (ht : t < S.rows) {v} (hv : v < S.lines) (G : S.gauged) : let a := S.rawSum W.weights (fed x t) v
    (|S.gain W.weights * S.bend W.weights a| ≤ if S.framed ∧ W.weights 0 "head/unused" [v] = 1 then 0 else (most : ℤ)) ∧ |S.cap W.weights * a| ≤ 2 ^ 36 := by
  have far := A.reach.1 G _ (S.embed W.weights (fed x t)) t v A.valid.1 ⟨fun _ _ => A.valid.2.looked A.ok .., fun _ => ⟨_, rfl⟩⟩ ((A.reach.2 G).imp ht.trans_le (.imp (.imp_right (ht.trans_le ∘ ·)) fun k => k.1.imp_right (⟨·, ht.trans_le k.2.1⟩))) hv
  have f := ((A.valid.2.2 v hv).2.2 0 (Nat.succ_pos _)).2.2
  simp only [rawSum, show (fed x t).length - 1 = t by simp [fed]] at far ⊢
  generalize (∑ c ∈ range S.inputs, _ : ℤ) = a at *
  by_cases g : S.bent; swap; · rw [if_neg g] at far; rw [bend, cap, if_neg g, if_neg g, gain, ite_mul, one_mul]; exact ⟨far, by simp⟩
  rw [if_pos g] at far; rw [bend_eq]
  refine ⟨?_, far.2.1.trans (by split_ifs <;> simp)⟩
  rcases (show S.cap W.weights = 0 ∨ S.cap W.weights = 1 by omega) with u | u <;> simp only [u, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add] at far ⊢; · exact far.1
  split_ifs at *; · simp [abs_nonpos_iff.1 far.2.1, Bent.value_zero]
  exact (abs_mul_le (A := 127) (by rw [abs_le]; omega) (Bent.value_le _)).trans (by omega)
theorem bends {b : Bend} {a : Ex} {x y} (g : S.bent) (v : a.val W e = capWord.val W e * S.rawSum W.weights (fed x t) y) (ht : t < S.rows) (hy : y < S.lines) (keys : b.t.table.kind = .cell ∧ b.t.table.key ∈ tableKeys ∧ b.slope ∈ storeKeys ∧ b.lever ∈ storeKeys)
    (k : let p := Bent.planes (S.cap W.weights * S.rawSum W.weights (fed x t) y); let l := vals e b.t.ixs; let i := b.t.table.layer
      S.table W.weights W.guard R b.t.table.key i l = p ∧ S.store W.weights (S.logits W.weights) W.guard R b.slope i l = Bent.pick Bent.slopes p 36 ∧ S.store W.weights (S.logits W.weights) W.guard R b.lever i l = Bent.lever p) :
    (b.rules a).At W e ∧ Rules.At { zero := [b.t.plane 51], bits := [(b.t, 52)] } W e := by
  obtain ⟨⟨⟨_, i, key⟩, ixs⟩, u, u'⟩ := b
  obtain ⟨rfl, k1, k2, k3⟩ := keys
  have p := (A.laid.1 _ k1 ..).trans k.1
  have q := Bent.Point.fill (A.bits i (vals e ixs) 51 k1) (A.reached ht hy (A.ok.2.2.2.2.2.1.1.1.2 g).2.1).2 (congrFun p)
  obtain ⟨_, -, -, -, -, s1, s2⟩ := q.forced
  rw [← p] at k; rw [← k.2.1] at s1; rw [← k.2.2] at s2
  refine ⟨all_at.2 (List.forall_mem_cons.2 ⟨Bend.own_at.2 (by rw [v]; rwa [cap, if_pos g] at q), List.forall_mem_singleton.2 (at_iff.2 ⟨?_, nofun⟩)⟩), at_iff.2 ⟨List.forall_mem_singleton.2 (zero_dvd ((congrFun p 51).trans rfl)), List.forall_mem_singleton.2 (A.bits _ _ _ k1)⟩⟩
  simp [A.laid.2 _ k2 _ _ (s1.trans (by norm_num)), A.laid.2 _ k3 _ _ (s2.trans (by norm_num)), k.2, Bent.pick]
theorem rowBends (g : S.bent) (h : Here S c s t e) : (S.rowBend S.ownBend S.ownLine).At W e ∧ (S.clear < S.lines → (S.rowBend S.clearBend (S.headLine (.num S.clear))).At W e) := by
  have L := (A.rows h).raw h; have ht := (A.base h).lt h
  simp only [rowBend, all_at, List.forall_mem_cons (l := [_]), List.forall_mem_singleton]
  exact ⟨A.bends g (congrArg _ L.1.1) ht ((A.rows h).lt t ht).2 ⟨rfl, by simp [tableKeys, storeKeys]⟩ (by simp [table, early, commonKeys, store, bentAt, h.card, h.slot, h.row]),
    fun k => A.bends g (congrArg _ (L.2.1 (.num _) fun _ => rfl)) ht k ⟨rfl, by simp [tableKeys, storeKeys]⟩ (by simp [table, early, commonKeys, store, bentAt, h.card, h.slot, h.row])⟩
theorem sums {x} (ht : t < S.rows) {v} (hv : v < S.lines) : let a := S.headSum W.weights (fed x t) v
    (S.vocabulary ≤ v → a = 0) ∧ a ≤ most ∧ most - a + 2 ^ S.low * 2 ^ 15 ≤ 2 ^ S.width ∧ -2 ^ (S.width - 1) ≤ a ∧ (S.loss W.weights v = 0 → -most ≤ a) ∧ (S.loss W.weights v ≠ 0 → a + 2 ^ S.low * 2 ^ 15 ≤ -most) := by
  obtain ⟨⟨f0, f1, f2⟩, ⟨f3, -⟩, -⟩ := A.fits
  have u : _ ∧ _ := (A.valid.2.2 v hv).1.2; have b := (A.valid.2.2 v hv).1.1
  have w0 : S.width ≠ 0 := fun z => by rw [z, pow_add] at f1; have := Nat.two_pow_pos S.low; omega
  have pw : (2 : ℤ) ^ S.width = 2 * 2 ^ (S.width - 1) := by rw [← pow_succ']; congr 1; omega
  have := two_pow_pos S.low
  zify at f0 f1 f2; rw [pow_add] at f1 f2
  have far (G) := (A.reached (x := x) ht hv G).1
  simp only [headSum, rawSum, show (fed x t).length - 1 = t by simp [fed], loss, lacking] at far ⊢
  have fed' : (∀ i c, |S.embed W.weights (fed x t) i c| ≤ (S.body.most : ℤ)) ∧ ∀ i, S.Lined W.weights (S.embed W.weights (fed x t) i) := ⟨fun _ _ => A.valid.2.looked A.ok .., fun _ => ⟨_, rfl⟩⟩
  by_cases k : v < S.used ∧ (S.framed → W.weights 0 "head/unused" [v] = 0)
  · rw [if_pos k] at u
    have := abs_le.1 (if G : S.gauged then (far G).trans_eq (if_neg fun z => by have := k.2 z.1; omega) else
      by rw [gain, if_neg (by simp [(f0.resolve_left G).1]), one_mul, bend, if_neg fun g => G (A.ok.2.2.2.2.2.1.1.1.2 g).2.1]; exact cauchy (by positivity) ((mul_le_mul (A.short _ t fed' ht) (u.2 (absurd · G)) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans (f0.resolve_left G).2))
    split_ifs with _ _ q <;> try rw [k.2 q]
    all_goals omega
  · have none : S.gain W.weights * S.bend W.weights (∑ d ∈ range S.inputs, S.body.out W.weights (S.embed W.weights (fed x t)) t d * W.weights 0 "head/lines" [v, d]) = 0 :=
      if g : S.gauged → S.used ≤ v then by rw [sum_eq_zero fun d hd => by rw [A.valid.zero hv (mem_range.1 hd) k g, mul_zero]]; simp [bend_eq, Bent.value_zero] else by
        simp only [Classical.not_imp, not_le, not_and] at g k; obtain ⟨q, z⟩ := k g.2
        exact abs_nonpos_iff.1 ((far g.1).trans_eq (if_pos ⟨q, by have := b q; omega⟩))
    rw [none]
    have := two_pow_pos (S.width - 1)
    split_ifs with _ _ q <;> try omega
    have := f2 (.inr q); have := u.1 q
    rcases (show W.weights 0 "head/unused" [v] = 0 ∨ W.weights 0 "head/unused" [v] = 1 by have := b q; omega) with z | z <;> rw [z] <;> omega
theorem margin (c s) (ht : t < S.rows) {v} (hv : v < S.lines) : 0 ≤ S.marginAt W.weights W.guard (R c s) t v ∧ S.marginAt W.weights W.guard (R c s) t v < 2 ^ S.width := by
  have a := A.sums (x := S.tokenAt W.guard (R c s)) ht hv; have pos := two_pow_pos S.low
  unfold marginAt; split_ifs with k
  · have top := (first_spec S.vocabulary fun v => S.logits W.weights (S.upTo W.guard (R c s) t) v + S.noised (S.logits W.weights) W.guard (R c s) t v).1 (by omega)
    have b := (A.sums (x := S.tokenAt W.guard (R c s)) ht (top.trans_le A.ok.2.2.1.2.2.1)).2.1
    have l := mul_le_mul_of_nonneg_left (le_largest (fun v => S.logits W.weights (S.upTo W.guard (R c s) t) v + S.noised (S.logits W.weights) W.guard (R c s) t v) k) pos.le
    simp only [best, largest] at *
    generalize firstMaximum _ _ = z at *
    have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt (A.common.noised c s t z).2) pos.le; have := mul_nonneg pos.le (A.common.noised c s t v).1
    have := Int.mul_ediv_self_le (x := S.headSum W.weights (S.upTo W.guard (R c s) t) z) pos.ne'; have := Int.lt_mul_ediv_self_add (x := S.headSum W.weights (S.upTo W.guard (R c s) t) v) pos
    simp only [logits, mul_add, upTo] at *; omega
  · rw [a.1 (by omega), Model.noised, if_neg (by omega), if_neg fun z => by have := ranked_is z.1.1; omega]; simp
theorem gap_lt (cold : S.heats = 0) (c s) (ht : t < S.rows) : S.gapAt (S.logits W.weights) W.guard (R c s) z t < 2 ^ S.high := by
  have y := (A.common.lt c s t).2; have pos := two_pow_pos S.low
  have m := (A.margin c s ht (y.trans_le A.ok.2.2.1.2.2.1)).2
  have := Int.lt_mul_ediv_self_add (x := S.headSum W.weights (S.upTo W.guard (R c s) t) (S.nextAt (S.logits W.weights) W.guard (R c s) t)) pos
  rw [marginAt, if_pos y, ← Nat.add_sub_cancel' A.ok.2.2.2.1.1, pow_add] at m
  refine lt_of_mul_lt_mul_left ?_ pos.le
  simp only [gapAt, logits, mul_add, mul_sub, high, cold, ne_eq, not_true, if_false, mul_zero, Nat.sub_zero] at *; omega
end Filled
end KL.Ends.Model
