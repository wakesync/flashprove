-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of the page Oracle: columns, folds and the test. -/
import Direct.HonestKit
import Direct.Oracle
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
attribute [-instance] Readable.Direct.decoded
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L L' L'' : Ledger} {x : Oracle.V} {blocks : List Block.V} {folds : ℕ}
local notation "c" => cardCount
local notation "pt" => Setting.ground.pt
theorem sum_foldOf {f n} (g : ℕ → F) (v : ℕ → ℕ → F) : ∑ e ∈ range n, foldOf blocks f (v e) * g e = foldOf blocks f fun row => ∑ e ∈ range n, v e row * g e := by
  induction blocks with
  | nil => simp [foldOf]
  | cons b l ih =>
    simp only [foldOf, List.map_cons, List.sum_cons, add_mul, sum_add_distrib] at ih ⊢
    rw [ih]; simp only [sum_mul, mul_sum, mul_assoc]; rw [sum_comm]
section
variable [Decoding] {w : Values} (inside : ∀ b ∈ blocks, b.first + b.count ≤ x.rows) (fold : x.Folds blocks folds w) {f : ℕ} (hf : f < folds)
include inside fold hf
theorem folds_eval {n z} {a : ℕ → F} (le : n ≤ x.code.decoded.len) (h : ∀ row < x.rows, a row = evalF (x.value [·, row]) n z) :
    evalF (w [·, f]) n z = foldOf blocks f a := by
  rw [evalF, sum_congr rfl fun e m => by rw [fold f hf e ((mem_range.1 m).trans_le le)], sum_foldOf]
  exact foldOf_congr fun b m j u => (h _ (by have := inside b m; omega)).symm
theorem folds_past (answered : x.Answered) {z} (hz : z < x.code.points) :
    pastF (w [·, f]) x.code.padStart x.code.decoded.len (x.points [z]) = foldOf blocks f (x.answers [z, ·]) := by
  rw [pastF, sum_congr rfl fun e m => by rw [fold f hf _ (by have := mem_range.1 m; omega)], sum_foldOf]
  exact foldOf_congr fun b m j u => (answered z hz _ (by have := inside b m; omega)).symm
end
/-- The test adds nothing if folds, columns and answers are right. -/
theorem test_zero (fine : s.Fine) {y : Columns.V} {w : SecretV} {k k' rho : CoinV} (pad : x.code.padStart ≤ x.code.randomness)
    (power : ∃ _ : Decoding, x.Shown y) (linear : w.Linear) (inside : ∀ b ∈ blocks, b.first + b.count ≤ x.rows) : ∃ δ : Meanings → F,
    (∀ [Judge], wp (Oracle.test.V x y blocks w k k' rho) s fun _ s' => Gains s s' δ) ∧
      ∀ [Decoding] μ, x.Answered → x.Shown y → x.Folds blocks rho.size (w.at μ) → δ μ = 0 := by
  obtain ⟨D, power⟩ := power
  refine ⟨_, wp_test_at (at' := y.power 1) fine pad (fun q m e => by obtain ⟨z, h, -⟩ := power q m; rw [h, h, pow_one]) linear,
    @fun D μ answered shown fold => sum_eq_zero fun f m => ?_⟩
  have m := mem_range.1 m
  dsimp only
  rw [sum_eq_zero fun q u => ?_, sum_eq_zero fun z u => by rw [folds_past inside fold m answered (mem_range.1 u), sub_self, mul_zero], add_zero, mul_zero]
  obtain ⟨z, h, g⟩ := shown q (mem_range.1 u)
  rw [h, pow_one, folds_eval inside fold m le_rfl g, sub_self, mul_zero]
theorem wp_test_zero [Judge] (fine : s.Fine) {y : Columns.V} {w : SecretV} {k k' rho : CoinV} (pad : x.code.padStart ≤ x.code.randomness)
    (power : ∃ _ : Decoding, x.Shown y) (linear : w.Linear) (inside : ∀ b ∈ blocks, b.first + b.count ≤ x.rows) :
    wp (Oracle.test.V x y blocks w k k' rho) s fun _ s' => ∃ δ, Gains s s' δ ∧
      ∀ [Decoding] μ, x.Answered → x.Shown y → x.Folds blocks rho.size (w.at μ) → δ μ = 0 :=
  let ⟨δ, a, b⟩ := test_zero fine pad power linear inside; wp_mono a fun _ _ g => ⟨δ, g, b⟩
theorem sum_shares {e first n} (pos : 0 < c) (g : ℕ → ℕ → F) : ∑ card ∈ range c, ∑ i ∈ range n, (if e = first + (c * i + card) then 1 else 0) * g card i =
    if first ≤ e ∧ e < first + c * n then g ((e - first) % c) ((e - first) / c) else 0 := by
  split <;> rename_i h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.1
    have a := Nat.mod_lt d pos; have b := Nat.div_add_mod d c
    rw [Nat.add_sub_cancel_left, sum_eq_single_of_mem _ (mem_range.2 a) fun k u v => sum_eq_zero fun j _ => ?_,
      sum_eq_single_of_mem _ (mem_range.2 (Nat.div_lt_of_lt_mul (show d < c * n by omega))) fun j u v => ?_, if_pos (by omega), one_mul]
    all_goals rw [if_neg, zero_mul]; intro g
    · exact v ((digit_eq a a).1 (show c * j + d % c = c * (d / c) + d % c by omega)).1
    · exact v ((digit_eq (mem_range.1 u) a).1 (show c * j + k = c * (d / c) + d % c by omega)).2
  · refine sum_eq_zero fun k u => sum_eq_zero fun j v => ?_
    rw [if_neg, zero_mul]; rintro rfl
    exact h ⟨by omega, by have := mem_range.1 u; have := mem_range.1 v; nlinarith⟩
/-- Folded rows of two areas, one behind the other. -/
theorem foldedRows_area {code : Readable.Code} {a b : SecretV} {lo mid mid' hi} (pos : 0 < c) (h : c ∣ code.length) (g : c ∣ code.randomness)
    (ha : a.shape = [c, folds, code.length / c]) (hb : b.shape = [c, folds, code.randomness / c]) (u : a.Area lo mid) (v : b.Area mid' hi)
    (le : lo ≤ mid ∧ mid ≤ mid' ∧ mid' ≤ hi) : (foldedRows.V code a b true).Area lo hi := by
  obtain ⟨ι, inj, u⟩ := u; obtain ⟨κ, inj', v⟩ := v
  have h := Nat.mul_div_cancel' h; have g := Nat.mul_div_cancel' g
  have box {d n f} (m : d < c * n) (k : f < folds) : InBox [d % c, f, d / c] [c, folds, n] := by
    simpa using ⟨Nat.mod_lt d pos, k, Nat.div_lt_of_lt_mul m⟩
  have back {d d' f f' : ℕ} (e : [d % c, f, d / c] = [d' % c, f', d' / c]) : d = d' ∧ f = f' := by
    simp only [List.cons.injEq, and_true] at e; exact ⟨by rw [← Nat.div_add_mod d c, e.1, e.2.2, Nat.div_add_mod], e.2.1⟩
  have two {l} (m : InBox l (foldedRows.V code a b true).shape) : ∃ e < code.randomness + code.length, ∃ f < folds, l = [e, f] := by
    simp only [foldedRows.V, ha] at m
    obtain _ | ⟨p, _ | ⟨q, _ | _⟩⟩ := m; exact ⟨_, p, _, q, rfl⟩
  rw [ha] at inj u; rw [hb] at inj' v
  refine ⟨fun l => let e := l[0]!; let d := e - code.randomness
    if e < code.randomness then κ [e % c, l[1]!, e / c] else ι [d % c, l[1]!, d / c], fun l m l' m' => ?_, fun l m => ?_⟩
  · obtain ⟨e, he, f, hf, rfl⟩ := two m; obtain ⟨e', he', f', hf', rfl⟩ := two m'
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
    split <;> split <;> intro k
    · obtain ⟨rfl, rfl⟩ := back (inj' (box (by omega) hf) (box (by omega) hf') k); rfl
    · have := v _ (box (d := e) (by omega) hf); have := u _ (box (d := e' - code.randomness) (by omega) hf'); rw [k] at *; omega
    · have := u _ (box (d := e - code.randomness) (by omega) hf); have := v _ (box (d := e') (by omega) hf'); rw [k] at *; omega
    · obtain ⟨_, rfl⟩ := back (inj (box (by omega) hf) (box (by omega) hf') k); rw [show e = e' by omega]
  · obtain ⟨e, he, f, hf, rfl⟩ := two m
    simp only [foldedRows.V, ha, hb, List.getElem!_cons_zero, List.getElem!_cons_succ, if_true, sum_shares pos, h, g]
    simp only [zero_add, Nat.zero_le, true_and, Nat.sub_zero]
    split
    · have := v _ (box (d := e) (by omega) hf)
      exact ⟨this.1, by omega, by omega, fun y => by rw [if_neg (by omega), add_zero, this.2.2.2]⟩
    · have := u _ (box (d := e - code.randomness) (by omega) hf)
      exact ⟨this.1, by omega, by omega, fun y => by rw [if_pos (by omega), zero_add, this.2.2.2]⟩

theorem Ledger.Knows.rows {u h D μ} (k : L.Knows x u) (a : L.Allows h D μ) : D.value x = L.mind.rows x.word.id h := a.rows x <| by
  unfold Ledger.Knows at k; split at k; exacts [.inr ‹_›, let ⟨_, m, _⟩ := k; .inl (Option.isSome_of_mem m)]
/-- Only the ledger has changed. -/
def Heard (o : Oracles.V) (s : State) (L L' : Ledger) : Prop := o.Sure s L' ∧ o.After s L o s L' ∧ o.Frame L o s L' ∧ o.Light s L o s L'
theorem Heard.trans (a : Heard o s L L') (b : Heard o s L' L'') : Heard o s L L'' :=
  ⟨b.1, after_trans a.2.1 b.2.1, frame_trans a.2.1 b.2.1 a.2.2.1 b.2.2.1, light_trans a.2.2.2 b.2.2.2⟩
theorem hp_openAt {D M place s₁} (sure : o.Sure s L) (known : L.Known x) (fine : @Oracle.V.Fine _ D x) (marks : Marks x M place) :
    hp A (V.query x.word M >>= Oracle.columns.V x M) s₁ L fun y s' L' => (∃ u v, s' = s₁.at u v) ∧ Heard o s L L' ∧
      ∀ h (D : Decoding) μ, L'.Allows h D μ → x.Shown y := by
  let := A.judge
  have size := positions_small fine.code.1; have knows := known.2.1
  have fin {y : LeafV} {L' s₂} (same : ∃ u v, s₂ = s₁.at u v) (heard : Heard o s L L') (e : ∀ h, L'.path h → ∀ q < x.code.t, ∀ row < x.rows,
      y [q, row] = evalF (L.mind.rows x.word.id h [·, row]) x.code.decoded.len (pt (place q))) :
      hp A (Oracle.columns.V x M y) s₂ L' fun y s' L' => (∃ u v, s' = s₁.at u v) ∧ Heard o s L L' ∧ ∀ h (D : Decoding) μ, L'.Allows h D μ → x.Shown y :=
    hp_of (wp_columns fine.code.1 marks) fun z _ ⟨a, _, b, d⟩ => ⟨a ▸ same, heard, fun h D μ u q m => ⟨_, d q m, fun row r => by
      rw [b, e h u.path q m row r, Oracle.V.value, knows.rows (heard.2.1.allows h D μ u).1]⟩⟩
  have count {t} (e : M.shape = [t, x.word.n]) : t = x.code.t := (List.cons.inj (e.symm.trans marks.1)).1
  unfold Ledger.Knows at knows; split at knows <;> rename_i index
  · refine hp_bind (hp_queryIndex sure.calm.going index fun t y a _ is => fin ⟨_, _, rfl⟩ ⟨sure, after_refl⟩ fun h p q m row r => ?_)
    rw [is, count a, fine.word.1, fine.word.2.1, marks.columns m r, index]; exact (knows h p).2 _ (marks.2 q m).1 row r
  obtain ⟨w, hw, n, rows, len, -, -, narrow, uniform, -⟩ := knows
  refine hp_bind (hp_query sure.calm.going index hw ⟨fine.word.1.trans n.symm, fine.word.2.1.trans rows.symm⟩ (fun r => .inr (by simp [uniform]))
    fun t y a _ => hp_some fun h₀ p₀ => fin ⟨_, _, rfl⟩ (sure_said sure ⟨h₀, p₀⟩) fun h p q m row r => ?_)
  have := (marks.2 q m).1
  rw [← p.2, count a, fine.word.1, fine.word.2.1]; dsimp only
  rw [marks.columns m r, (sure.rows _ w hw).1, Rows.word, narrow, if_neg nofun, encoded_at (by omega) (by omega), len, domLeaf, clip_cons (by omega)]; rfl
theorem hp_openEach {all : List Oracle.V} (sure : o.Sure s L) (known : ∀ x ∈ all, L.Known x ∧ ∃ _ : Decoding, x.Fine) :
    hp A (openEach.V all) s L fun ys s' L' => Gains s s' 0 ∧ Heard o s L L' ∧
      List.Forall₂ (fun x y => ∀ h (D : Decoding) μ, L'.Allows h D μ → x.Shown y) all ys := by
  let := A.judge
  obtain ⟨_, _, f⟩ := sure.shape
  refine hp_bind (hp_of (wp_positionsOf_all fun x m => let ⟨_, a⟩ := (known x m).2; a.code.1) fun Ms s₁ ⟨same, len, place, marks, _⟩ => ?_)
  refine hp_mono (hp_mapM (fun done ys s' L' => (∃ u v, s' = s.at u v) ∧ Heard o s L L' ∧
    List.Forall₂ (fun q y => ∀ h (D : Decoding) μ, L'.Allows h D μ → q.1.Shown y) done ys) ⟨same, ⟨sure, after_refl⟩, .nil⟩ ?_) ?_
  · rintro done ⟨x, M⟩ rest ys _ L₁ e ⟨⟨_, _, rfl⟩, heard, old⟩
    obtain ⟨i, lt, is⟩ := List.getElem_of_mem (show (x, M) ∈ all.zip Ms by simp [e])
    rw [List.length_zip, len, min_self] at lt
    obtain ⟨rfl, rfl⟩ := List.getElem_zip.symm.trans is
    obtain ⟨k, _, fine⟩ := known _ (List.getElem_mem lt)
    refine hp_mono (hp_openAt heard.1 ((heard.2.1.grown heard.1).keeps k) fine (place := place i) (by simpa [lt, len] using marks i lt)) ?_
    rintro y _ L₂ ⟨⟨_, _, rfl⟩, g, shown⟩
    exact ⟨⟨_, _, rfl⟩, heard.trans g, List.rel_append (old.imp fun _ _ a h D μ u => a h D μ (g.2.1.allows h D μ u).1) (.cons shown .nil)⟩
  · rintro ys _ L' ⟨⟨_, _, rfl⟩, heard, shown⟩
    exact ⟨(Gains.refl f.state.1).to_at .., heard, List.map_fst_zip len.ge ▸ List.forall₂_map_left_iff.2 shown⟩
theorem hp_open {D} (sure : o.Sure s L) (known : L.Known x) (fine : @Oracle.V.Fine _ D x) : hp A (Oracle.open.V x) s L fun y s' L' => Gains s s' 0 ∧
    (o.Sure s L' ∧ o.After s L o s L' ∧ o.Frame L o s L' ∧ o.Light s L o s L') ∧ ∀ h (D : Decoding) μ, L'.Allows h D μ → x.Shown y :=
  letI := A.judge; hp_then (hp_openEach sure (List.forall_mem_singleton.2 ⟨known, D, fine⟩)) fun _ _ _ ⟨a, b, d⟩ => hp_pure ⟨a, b, by cases d; assumption⟩
end Readable.Direct
