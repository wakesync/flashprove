-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of the last copy. -/
import Direct.StageLast
import Direct.HonestStageKit
import Direct.HonestMove
import Direct.HonestWords
import Direct.HonestBits
import Direct.FingerprintServes
import Direct.BinaryClaimHonest
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {w : Words}
local notation "c" => cardCount
theorem operand_think (v n i) : (L.think (·.operands v)).mind.operand n i = v n i := by simp [Ledger.think, Mind.operand, Mind.operands]
theorem serves_onWords {onPlace onCard onWord : ArrV} {n} (places : onPlace.shape = [n]) (cards : onCard.shape = [c]) (words : onWord.shape.length = 1) :
    Serves A (Words.claim.V w onPlace onCard onWord) o s L (fun _ μ => ∑ card ∈ range c, ∑ p ∈ range n, ∑ j ∈ range w.width,
      onPlace [p] * onCard [card] * onWord [j] * μ w.key [card, p, j]) 0 fun _ _ s' L' => L' = L ∧ s' = s := fun sure => letI := A.judge
  hp_mono (Exact.serves (exact_claimWords (by simp [places]) (by rintro _ ⟨⟩; exact cards) words) (fun _ _ _ q => ⟨by rw [q.2.2], by rw [q.1]⟩) sure)
    (by rintro _ _ _ ⟨a, b, d, e, f⟩; exact ⟨a, b, d, ⟨e.1, e.2.2.1⟩, by simpa only [places] using! f⟩)
theorem serves_closeAsBits (written : ∀ l, L.mind.written w.key l) (bits : ∀ h, L.good h → w.Bits (L.mind.secret w.key h))
    (settled : ∀ card < c, ∀ p < w.rows * w.run, ∀ j < w.width, L.Settled (L.mind.secret w.key · [card, p, j])) :
    Serves A (Words.closeAsBits.V w) o s L 0 0 fun _ _ _ _ => True := serves_of fun sure => by
  let _ := A.judge
  obtain ⟨_, _, fine⟩ := sure.shape
  unfold Words.closeAsBits.V coinsByCard.V
  hp_step; refine hp_wp (wp_coinArray_if (J := Unit) 0 0 fun a _ _ ha _ => ?_)
  hp_step; refine hp_wp (wp_coinArray_if (J := Unit) 0 0 fun b _ _ _ _ => ?_)
  hp_step; refine hp_wp (wp_eqCoins_if (J := Unit) 0 0 fun d _ _ _ _ _ => ?_)
  hp_step; refine hp_wp (wp_eqCoins_if (J := Unit) 0 0 fun e _ u v he _ => ?_)
  have w₀ : Went o s L o (s.at u v) L 0 0 := went_gains sure ((Gains.refl fine.state.1).to_at u v)
  obtain ⟨k₁, k₂, k₃, -⟩ := sure_keeps (f := Mind.wordBits w) w₀.sure fun _ _ ne => Function.update_of_ne ne ..
  have op n i : (L.think (Mind.wordBits w)).mind.operand n i = fun h => byRow w (L.mind.secret w.key h) := operand_think ..
  refine hp_bind (hp_lift (hp_ghost (hp_bind ((serves_move (ss := [squares w [a, b, d, e]]) fun h h' same n hn i hi l hl => ?_).use k₁ ?_))))
  · obtain rfl : n = 0 := by simpa using hn
    obtain rfl : i = 0 := by simpa [squares] using hi
    obtain _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩⟩ : InBox l [c, w.rows, w.run, w.width] := hl
    rw [op]; exact settled _ h0 _ (digits_lt h1 h2) _ h3 h h' (k₂.le.same h h' same)
  rintro out o₁ s₁ L₁ w₁ ⟨-, -, -, moved⟩
  refine hp_listCases (fun _ => by hp_step) fun y _ e₁ => hp_listCases (fun e₂ => ?_) fun _ _ _ => by hp_step
  subst e₂
  have left := moved.left; rw [e₁, List.forall₂_cons] at left
  have shape (i : ℕ) (lt : i < 4) : y.weights[i]!.shape = [(squares w [a, b, d, e]).dims[i]!.size] := by
    rw [← placed_size lt]; exact (left.1.1.weights i lt).1
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  refine hp_bind ((serves_onWords rfl (by exact ha) (by exact congrArg _ he)).use w₁.sure ?_)
  rintro _ o₂ _ _ w₂ ⟨rfl, rfl⟩
  refine hp_bind ((serves_onWords rfl (shape 0 (by omega)) (congrArg _ (shape 3 (by omega)))).use w₂.sure ?_)
  rintro _ o₃ _ _ w₃ ⟨rfl, rfl⟩
  refine (Exact.serves exact_closeWords fun _ _ _ q => ⟨by rw [q.2], by rw [q.1]⟩).use w₃.sure ?_
  rintro _ o₄ _ _ w₄ ⟨rfl, -⟩
  have late := after_trans k₂ w₁.after; have mid := after_trans w₂.after w₃.after
  refine ⟨(w₀.trans (went_ledger ⟨k₁, k₂, k₃⟩)).trans (.trans ⟨w₃.sure, after_trans w₁.after mid,
    frame_trans w₁.after mid w₁.frame (frame_trans w₂.after w₃.after w₂.frame w₃.frame), fun h D μ p v r z => ?_⟩ w₄), trivial⟩
  have x : L.mind.secret w.key h = μ w.key := funext fun l => ((late.allows h D μ p).1.secret _ l (written l)).symm
  have zero := (bits h (late.le.good h ⟨p.path, v⟩)).weigh [a, b, d, e]
  have h₁ := w₁.holds h D μ p v (r - weighWords w [a, b, d, e] (μ w.key))
  have h₂ := w₂.holds h D μ p v (r + Reduced.coef.V y 0 * weighWords w y.weights (μ w.key))
  have h₃ := w₃.holds h D μ p v r
  simp only [onFirst, onNone, weighWords_claim, Pi.zero_apply, add_zero] at h₂ h₃ z ⊢
  simp only [valueAll, owedAll, List.length_singleton, range_one, sum_singleton, e₁, List.getElem!_cons_zero, op, squares_value, squares_owed, x,
    weighWords_sub] at h₁ zero
  exact h₃ (h₂ (by convert h₁ (by rw [sub_eq_zero.1 zero, sub_add_cancel]; exact z) using 1; ring))
variable {a : Spot'} {g : Aside} {r : Hid → F} {y : Copy.V}
theorem fold_inWords {f : Folded.V} {μ θ p} (one : f.sides = 1) (is : InWords y.whole w μ θ) (lt : p < y.whole.J1 * y.whole.A) :
    y.fold f (tableOf y.whole (μ w.key)) 0 p = y.fold f θ 0 p := by
  simp only [Copy.V.fold, one, Nat.div_one, mul_zero, zero_add]
  refine sum_congr rfl fun _ hc => sum_congr rfl fun _ hr => sum_congr rfl fun _ hl => congrArg _ (.symm (.trans (is _ (mem_range.1 hc) _
    (Nat.div_lt_of_lt_mul (mul_comm y.whole.J1 _ ▸ lt)) _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt))) _ (mem_range.1 hr) _ (mem_range.1 hl)) ?_))
  simp [Slab.entry, tableOf]
/-- The words under a root are those of the table. -/
theorem Spot'.Steady.words (st : a.Steady g) {t : Table.V} (right : a.Right t) (plain : t.coded = []) (m : Table.asHashed.V t ∈ a.w.2.b.hashed)
    (even : 2 ∣ (Table.asHashed.V t).rows) {h} (p : a.L.path h) : (g.Ω h).Low (Table.asHashed.V t) ∧ ∀ card < c, ∀ j1 < t.J1, ∀ x < t.A, ∀ j2 < t.J2,
      ∀ row < Table.rows.V t, ∀ lane < 32, t.slab.entry (fun _ => (g.Ω h).bits (Table.asHashed.V t)) card j1 x j2 row lane = t.slab.entry (a.θ h) card j1 x j2 row lane := by
  have rows := hashed_rows plain; have same v : (Table.asHashed.V t).of v = v := if_pos plain
  have bits l (m : InBox l [c, t.J1, t.A, t.J2 * (Table.asHashed.V t).rows, 32]) : IsBit ((Table.asHashed.V t).of (a.L.mind.get "table" t.id h) l) := by
    rw [same]
    obtain _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | @⟨k, _, _, _, h3, _ | ⟨h4, ⟨⟩⟩⟩⟩⟩⟩ := m
    rw [rows] at h3; rw [← Nat.div_add_mod k (Table.rows.V t)]
    exact ((right.2.2 h p).2 _ h1 _ (Nat.div_lt_of_lt_mul (mul_comm t.J2 _ ▸ h3)) _ h2 _ h0 _ h4).1 _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h3)))
  refine ⟨fun card h0 j1 h1 x h2 k h3 => ?_, fun card h0 j1 h1 x h2 j2 h3 row h4 lane h5 => (Hashes.bits_eq (even.mul_left _) ((st.hashed _ m).2 h) bits _
    (.cons h0 (.cons h1 (.cons h2 (.cons (rows ▸ digits_lt h3 h4) (.cons h5 .nil)))))).trans (congrFun (same _) _)⟩
  rw [← Nat.mul_div_assoc _ even] at h3
  have e := (st.hashed _ m).2 h card h0 j1 h1 x h2 k h3
  refine e.trans (spell_congr fun j hj => ((bits_of_spell (fun j hj => bits _ (.cons h0 (.cons h1 (.cons h2 (.cons ?_ (.cons (by omega) .nil)))))) e.symm j
    (by omega)).trans (if_pos hj)).symm)
  change k < t.J2 * _ / 2 at h3; omega
theorem hp_lastCopy {L : Layout} (st : a.Stands g r) (h : a.Copied g y) (none : y.source = none) (lies : a.w.1.before.Lies L) (one : L.sides = 1)
    (onCard : a.w.1.before.onCard.shape = [L.half]) (bare : y.forms = []) :
    Treads A (lastCopy.V y a.w.1.before) a g (fun _ => r) fun _ a' _ => a'.w.1 = a.w.1 ∧ a.Same a' := by
  let _ := A.judge
  have of := h.of; have folds := h.folds
  rw [← h.last] at of lies onCard folds ⊢
  have sides : a.w.last.sides = 1 := lies.sides.symm.trans one
  have places : Table.places.V y.whole = y.whole.J1 * y.whole.A := by rw [Table.places.V, of.whole.1, mul_one]
  have lt : a.w.2.d.queries.size - 1 < a.w.2.d.queries.size := by have := h.some; omega
  have id : y.whole.id < a.s.count := by obtain ⟨k, -, e, -⟩ := of.pieces; simpa only [e] using h.right.2.1
  have t₀ := st.think (f := Mind.plainCopy y.whole) (fun n m => Function.update_of_ne (by rintro rfl; simp at m) ..)
    (.inl (by simp [Mind.plainCopy, Mind.operands]))
  have op n i : (a.L.think (Mind.plainCopy y.whole)).mind.operand n i = fun h l =>
    y.whole.slab.entry (a.θ h) l[0]! (l[1]! / y.whole.A) (l[1]! % y.whole.A) 0 (l[2]! / 32) (l[2]! % 32) := operand_think ..
  unfold lastCopy.V Treads; hp_step
  refine (serves_commitWords fun j _ l _ => op j 0 ▸ (st.1.tables.map (y.whole.slab.entry · _ _ _ _ _ _)).mono (Ledger.le_think _)).use t₀.2.1.sure ?_
  rintro all o s K w₁ ⟨-, -, sizes, each⟩
  refine hp_listCases (fun _ => by hp_step) fun x _ e => hp_listCases (fun e' => ?_) fun _ _ _ => by hp_step
  subst e' e
  obtain ⟨many, wide⟩ : x.places = _ ∧ x.width = _ := by simpa using sizes
  obtain ⟨-, -, room, written, secret⟩ := each 0 x rfl
  simp only [op, many, places, List.getElem!_cons_zero, List.getElem!_cons_succ] at secret room
  have t₁ := t₀.trans (t₀.2.went (r' := r) w₁ (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl)
  have le := t₁.1.grown
  have words z D μ (m : K.Allows z D μ) : InWords y.whole x μ (a.θ z) := fun card h0 j1 h1 i h2 row h3 lane h4 => by
    rw [m.secret _ _ (written _), secret z card h0 _ ((digits_lt h1 h2).trans_le room) _ (wide ▸ digits_lt h3 h4), if_pos (digits_lt h1 h2)]
    simp only [two_digits h2, two_digits h4]
  rw [places]
  hp_step; refine hp_wp (wp_eqCoins_if (J := Unit) 0 0 fun b _ b₀ b₁ _ _ => ?_)
  hp_sure wp_minusU_of (x := a.w.2.d) (q := a.w.last) (s := s.at b₀ b₁) (R := (·.size = 1)) t₁.2.1.d lt rfl of
    (wp_coins_all fun _ _ _ e _ => ⟨e.trans sides, _, _, rfl⟩)
  rintro k _ ⟨d, u, v, rfl, size, fine, alike, owed⟩
  hp_sure wp_rowsShape (wp_onCopyRows _)
  rintro z _ ⟨shape, rfl, rows⟩
  obtain ⟨_, _, f⟩ := w₁.sure.shape
  have w₂ : Went o s K o (s.at u v) K 0 0 := went_gains w₁.sure ((Gains.refl f.state.1).to_at u v)
  hp_step
  refine (serves_onWords rfl (by rw [onCard, ← lies.half, ← lies.sides, one, Nat.div_one]) rfl).use w₂.sure ?_
  rintro _ o₃ _ _ w₃ ⟨rfl, rfl⟩
  have W := w₂.same.trans w₃
  have t₂ := t₁.trans (t₁.2.below (r' := r) W.sure W.after W.frame (fun _ _ _ => rfl) fine alike.1 alike.2.1 (alike.2.2 ▸ List.Subset.refl _)
    fun e D μ m _ valid _ holds => by
      refine (add_zero _).subst (motive := o₃.Holds μ _) (W.holds e D μ m.1 valid _ ?_)
      convert holds using 1
      rw [owed μ _ (folds e D μ (le.allows m.1)), sides, wide]
      erw [words_fold sides (by simp [Arr.size.V, shape]) rows (k.val 0 * b [·])]
      rw [sum_range_one, sum_congr (f := fun p => k.val 0 * b [p] * _) rfl fun p m' => by rw [fold_inWords sides (words e D μ m.1) (mem_range.1 m')]]
      simp only [CoinV.entry, size, if_true, mul_sum, mul_assoc]; ring)
  have h₂ := h.on t₂.1 rfl alike.1
  have ok := t₂.2.1.d.1.1 _ (get_mem (alike.1 ▸ lt : d.queries.size - 1 < d.queries.size))
  have of₂ := h₂.of; rw [← h₂.last] at of₂
  hp_use serves_lastPrint (List.forall_mem_singleton.2 ⟨of.whole.2.2.2.1, fun d m => (of.coded d m).1.trans bare⟩) ⟨of.whole.1, wide⟩
    (t₂.2.1.tables.map (· y.whole.id)) (fun e D μ m _ => ⟨?_, bits_whole of ((h₂.right.2.2 e m.path).2), fun f formed t n is => ?_⟩) _ t₂.2.1.sure t₂.2.1.b.1
  · intro card h0 j1 h1 i h2 row h3 lane h4
    exact (congrFun (t₂.1.tables _ id e) _).trans (words e D μ m card h0 j1 h1 i h2 row h3 lane h4)
  · have held d (k : d ∈ y.queried) := let ⟨u, v, _⟩ := ((if_neg (by simp [is.2, List.ne_nil_of_mem k])).mp (formed.held t n).2).2 _ (is.2 ▸ List.mem_map_of_mem k)
      t₂.2.1.words (h₂.sources d k) ((of.coded d k).1.trans bare) u v m.path
    refine agrees_of_copy formed n is ok of₂ rfl (held · · |>.1) fun d k j1 h1 j2 h2 i hi card hc lane hl row hr => ?_
    refine (h₂.is e d k j1 h1 j2 h2 i hi card hc row hr lane hl).trans ?_
    simp only [Copy.V.source', Copy.V.row, none, Option.filter_none, Option.elim, ok.lies.half]
    exact ite_congr rfl (fun u => ((held d k).2 card hc j1 h1 _ (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) hi _).1 j2 h2 row u lane hl).symm) fun _ => rfl
  rintro _ _ K' ⟨b', _, o₄, s₄, rfl, goes, ⟨rfl, hashed, -⟩, holds⟩
  have t₃ := t₂.trans (t₂.2.goes goes (fun _ _ _ => rfl) (fun t m => .inl (hashed ▸ m)) fun e D μ m v => holds e D μ m.1 v trivial)
  have kept l := goes.after.wrote _ l (written l)
  hp_step
  refine (serves_closeAsBits (kept · |>.1) (fun e m card h0 p h1 j h2 => ?_) fun card h0 p h1 j h2 => ?_).use t₃.2.1.sure fun _ o s K w _ => ?_
  · rw [(kept _).2, secret e card h0 p h1 j h2]; split; swap; · exact .inl rfl
    rename_i u
    exact bits_whole of ((h.right.2.2 e (t₃.1.grown.le.path m.1)).2) card h0 _ (Nat.div_lt_of_lt_mul (mul_comm y.whole.J1 _ ▸ u)) _ (Nat.mod_lt _ of.pos.2.1)
      0 of.whole.1.ge _ (Nat.div_lt_of_lt_mul (mul_comm 32 _ ▸ wide ▸ h2)) _ (Nat.mod_lt _ (by decide))
  · simp only [(kept _).2, secret _ card h0 p h1 j h2]
    exact fun e e' u => by simp only [Spot'.θ, st.1.tables.mono t₃.1.grown.le e e' u]
  · have t := t₃.trans (t₃.2.went (r' := r) w (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl)
    exact ⟨_, _, t.1, t.2, rfl, rfl, rfl, rfl, rfl, alike.1, rfl⟩
end Readable.Direct
