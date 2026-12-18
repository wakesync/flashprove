-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The test of a table of advice. -/
import Floats.TestParts
import Direct.FingerprintDraw
import Direct.Stages
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset Polynomial
local notation "c" => cardCount
variable {x : Page.V}
theorem mem_entries [Setting] {e} : e ∈ x.entries ↔ e.1 < c ∧ e.2.1 < x.table.J1 ∧ e.2.2.1 < 1024 ∧ e.2.2.2 < 32 :=
    by simp [Page.V.entries]
/-- The weight of an entry. -/
def onEntry [Setting] {R : Type} [Mul R] (f : ℕ → R) (w : List LeafV) (e : Entry4) : R :=
  f (w[0]! [e.1, e.2.1]).val * f (w[1]! [e.2.2.1]).val * f (w[2]! [e.2.2.2]).val
/-- Weights, S and what is checked. -/
structure TestAsked [Setting] (q : ℕ) (x : Page.V) (y : List LeafV × LeafV × LeafV) : Prop where
  (shapes : y.1.map (·.shape) = [[c, x.table.J1], [1024], [32]]) (under : ∀ u ∈ y.1, u.Under (2 ^ 126)) (one : y.2.2.shape = [])
  rest : y.2.2 [] = 0 ↔ ∑ e ∈ x.entries, onEntry (↑) y.1 e * (x.first e : ZMod q) = ∑ k ∈ range 29, (2 ^ 16 : ZMod q) ^ k *
      (y.2.1 [k]).valMinAbs
namespace Mod
variable [Setting] {s : State}
theorem strings_still (l : List ℕ) (k s') : l.mapM (fun _ => V.strings 1 (degreeRisk 1)) k s = l.mapM (fun _ => V.strings 1
    (degreeRisk 1)) (fun r _ => k r s) s' := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons]; exact congrArg (Tree.strings _ _) (funext fun _ => ih _)
theorem wp_draw [J : Judge] {n ι Q} (E : Finset ι) (i : ι → ℕ) (apart : Set.InjOn i E) (fit : ∀ e ∈ E, i e < 2 ^ n) (a : ι → F)
    (h : ∀ r : List CoinV, r.length = n → (Strictly ∧ Large → ∑ e ∈ E, eqAtV r (i e) * a e = 0 → ∀ e ∈ E, a e = 0) → Q r s) :
    wp ((List.range n).mapM fun _ => V.strings 1 (degreeRisk 1)) s Q := by
  suffices wp (V.point n true) (s.at lateParameters.work false) fun r _ => Q r s from fun g k b => by
    have := this g (fun r _ => k r s) fun r _ => b r s
    exact Eq.mp (congrArg _ ((if_pos (by simp [State.at])).trans (strings_still ..).symm)) this
  by_cases l : Strictly ∧ Large; swap; · exact wp_point_all fun r _ _ e _ => h r e (absurd · l)
  obtain ⟨⟨⟩, _⟩ := l
  refine wp_point_eq le_rfl (fun (_ : Unit) j => ∑ e ∈ E, if j = i e then a e else 0) fun r _ _ e _ luck => h r e fun _ z e m =>
      ?_
  have := luck (fun _ => by simp only [mul_sum]; exact sum_comm.trans (.trans (sum_congr rfl fun e m =>
      by simp [fit e m]) z)) () _ (fit e m)
  rwa [sum_eq_single_of_mem e m fun u v ne => if_neg fun k => ne (apart m v k).symm, if_pos rfl] at this
theorem held_val {a : ArrV} (l) : (a.residue.held l).val < 2 ^ 126 ∧ ((a.residue.held l).val : F) = a.residue l := by
  have lt := (a.residue l).val_lt.trans q_odd.2
  rw [show (a.residue.held l).val = (a.residue l).val from ZMod.val_cast_of_lt (lt.trans
      (by decide))]; exact ⟨lt, ZMod.natCast_zmod_val _⟩
theorem onEntry_held {u v w : ArrV} (e) : onEntry (↑) ([u.residue, v.residue, w.residue].map (·.held)) e =
    u.residue [e.1, e.2.1] * v.residue [e.2.2.1] * w.residue [e.2.2.2] := by simp only [← (held_val _).2]; rfl
theorem eqAtV_cut {r : List CoinV} {k low} (high) (le : k ≤ r.length) (h : low < 2 ^ k) :
    eqAtV r (2 ^ k * high + low) = eqAtV (r.take k) low * eqAtV (r.drop k) high := by
  have := eqAtV_append (r := r.take k) (r' := r.drop k) (low := low) high; rw [List.length_take_of_le le, List.take_append_drop]
      at this; exact this h
/-- Up to the message. -/
theorem wp_lateTest [Judge] {L Q} (laid : ∀ s ∈ x.sections, s.Laid Setting.q) (a : Entry4 → F) (h : ∀ w u o,
      (Strictly ∧ Large → ∑ e ∈ x.entries, onEntry (↑) w e * a e = 0 → ∀ e ∈ x.entries, a e = 0) →
      wpg (V.think (·.say fun _ l => (x.poly w x.first).coeff l[0]!) >>= fun _ => V.send [29] false .bare) (s.at u o) L fun y s'
          L' =>
        y = .of y.held ∧ ∀ z, TestAsked Setting.q x (w, y.held, z) → Q (w, y.held, z) s' L') : wpg (heldTest <$> Page.lateTest.V
            x) s L Q := by
  unfold Page.lateTest.V Page.point.V
  simp only [V.define, pure_bind, bind_assoc, List.splitAt_eq]
  let i (e : Entry4) := 2 ^ log2 c * (2 ^ 5 * (2 ^ 10 * e.2.1 + e.2.2.1) + e.2.2.2) + e.1
  have lt {e} (m : e ∈ x.entries) := (mem_entries.1 m).1.trans_le (Nat.le_pow_clog one_lt_two c)
  refine hp_map (hp_bind (hp_wp (wp_work fun u o => hp_bind (hp_wp (wp_draw x.entries i (fun e m f n k => ?_) (fun e m => ?_) a
      fun r len luck =>
    hp_bind (hp_wp (wp_eqArray_if fun A _ hA => hp_bind (hp_wp (wp_eqArray_if fun B _ hB => ?_)))))))))
  · have := congrArg (· / 2 ^ log2 c) k; have := congrArg (· % 2 ^ log2 c) k
    simp only [i, log2, Run.split_at (lt m), Run.split_at (lt n)] at *
    have := mem_entries.1 m; have := mem_entries.1 n; ext <;> omega
  · have := mem_entries.1 m; have := Nat.le_pow_clog one_lt_two x.table.J1
    exact (Run.below (show _ < 2 ^ 15 * 2 ^ log2 x.table.J1 by unfold log2; omega) (lt m)).trans_eq (by unfold log2; ring)
  rw [← bind_assoc]
  refine hp_bind (hp_mono (h _ u o fun l z => luck l (.trans (sum_congr rfl fun e m => ?_) z)) fun y s' L' ⟨e, k⟩ => hp_pure (k
      _ ⟨rfl, ?_, rfl, ?_⟩))
  · obtain ⟨h1, h2, h3, h4⟩ := mem_entries.1 m
    have one {n j} {l : List CoinV} (u : l.length = log2 n) : (if n = 1 then 1 else eqAtV l j) = eqAtV l j :=
      ite_eq_right_iff.2 fun e => by subst e; rw [List.length_eq_zero_iff.1 u]; rfl
    change _ = log2 c + _ + _ at len; unfold i
    rw [onEntry_held, eqAtV_cut (k := log2 c) _ (by omega) (lt m), eqAtV_cut _ (by simp; omega) h4, eqAtV_cut _
        (by simp; omega) h3, ← one (n := c) (by simp; omega),
      List.drop_drop (i := 10), ← one (n := x.table.J1) (l := .drop _ _) (by simp; omega)]
    simp only [ArrV.residue, tops_cons, tops_nil, clip_cons h1, clip_cons h2, clip_cons h3, clip_cons h4, clip_nil,
        onFirst_cons, onNone_nil, hA _ h1, hB _ h2]
    ring
  · simp only [List.forall_mem_map, List.forall_mem_cons]; exact ⟨(held_val · |>.1), (held_val · |>.1), (held_val · |>.1), nofun⟩
  have zero (a : ArrV) : a.residue.held [] = 0 ↔ a.residue [] = 0 :=
    ⟨fun z => by rw [← (held_val _).2, z]; simp, fun z => show (((a.residue []).val : ℕ) : Direct.F) = 0 by simp [z]⟩
  refine (zero _).trans ((Eq.congr_left (clip_nil _)).trans (sub_eq_zero.trans (Eq.congr ?_ (sum_congr rfl fun _ _ =>
      by rw [e, pow_mul]; exact mul_comm ..))))
  simp only [onEntry_held, Page.V.entries, sum_product]
  refine sum_congr rfl fun card h1 => sum_congr rfl fun j h2 => sum_congr rfl fun p h3 => sum_congr rfl fun lane h4 => congrArg
      _ ?_
  rw [mem_range] at *
  rw [Page.V.first, Nat.cast_add, ← residues_of laid h3 h4, ← offset_cast]
  exact congrArg (· + _) (clip_inside (.cons h1 (.cons (by unfold chunk; omega) .nil)))
end Mod
variable [Setting] {s : State} {w : List LeafV} {y z : LeafV} {T : Values}
def _root_.Readable.Page.V.Like (x y : Page.V) : Prop := y = { x with sent := y.sent, powers := y.powers, weights := y.weights }
theorem _root_.Readable.Page.V.Made.like {y} (h : x.Made) (e : x.Like y) : y.Made ∧ y.bits = x.bits :=
    by rw [e]; exact ⟨{ h with }, rfl⟩
/-- The first form of T has the bits of a. -/
def TestForms (x : Page.V) (T : Values) (a : Entry4 → ℕ) : Prop :=
  ∀ e ∈ x.entries, a e < 2 ^ 126 ∧ ∀ k < 126, T [e.1, e.2.1, e.2.2.1, k, e.2.2.2] = if (a e).testBit k then 1 else 0
theorem spells_bits (h : x.Made) : TestForms x x.bits x.first := fun e m => by
  obtain ⟨h1, h2, h3, h4⟩ := mem_entries.1 m; obtain ⟨id, t⟩ := h.table
  have := h.small (card := e.1) (j := e.2.1) (p := e.2.2.1) (lane := e.2.2.2); have := h.q.2.2
  refine ⟨by simp only [Page.V.first, Page.V.modulus] at *; omega, fun k lt => (if_pos (.cons (Nat.le_sub_one_of_lt h1) (.cons
      (Nat.le_sub_one_of_lt h2) ?_))).trans (by simp [show k < 128 by omega, Page.V.first]; congr)⟩
  rw [t]; exact .cons (Nat.le_sub_one_of_lt h3) (.cons
      (by simp [Table.V.slab, Table.rows.V, roundUp, ceilDiv]; omega) (.cons (by omega) .nil))
theorem wp_pagePoint [Judge] {q a} (h : TestAsked q x (w, y, z)) (spells : TestForms x T a) : wp (Page.atPoint.V x w y) s fun x' s' =>
    (∃ u o, s' = s.at u o) ∧ x.Like x' ∧ let true' := ∀ k < 29, y [k] = (x.poly w a).coeff k; (true' → x'.gap T = 0) ∧ (Strictly
        → x'.gap T = 0 → true') := by
  unfold Page.atPoint.V; simp only [V.define, pure_bind, List.mapM_pure]
  refine wp_bind (wp_work fun u o => wp_bind (wp_luckyStrings (fun raw =>
    let Y := Made.points.val Setting.ground.gen raw; let D k := (x.poly w a).coeff k - y [k]
    ∑ k ∈ range 29, ∑ i ∈ range 1, D k * (Y [0] ^ k * Y [1] ^ i) = 0 → ∀ k ≤ 28, ∀ i ≤ 0, D k = 0)
    (RulesKit.point_catch (counts := [2]) Setting.ground.gen 0 28 0 (by decide) (by decide)
    (by decide) fun l => (x.poly w a).coeff l[0]! - y [l[0]!]) fun raw luck =>
    wp_bind (wp_made fun Y _ e _ _ => wp_pure ⟨⟨u, o, rfl⟩, rfl, ?_⟩)))
  generalize e' : Page.V.gap _ T = g
  suffices g = ∑ k ∈ range 29, Y [0] ^ k * ((x.poly w a).coeff k - y [k]) from ⟨fun t => this ▸ sum_eq_zero fun k m =>
      by simp [t k (mem_range.1 m)],
    fun l t k m => (sub_eq_zero.1 (luck l (by simpa [e, this, mul_comm] using t) k (by omega) 0 le_rfl)).symm⟩
  obtain ⟨A, _, rfl, hA, sh⟩ := List.map_eq_cons_iff.1 h.shapes; obtain ⟨B, _, rfl, hB, sh⟩ := List.map_eq_cons_iff.1 sh
  obtain ⟨C, rfl, hC⟩ := List.map_eq_singleton_iff.1 sh
  have spelt (u : LeafV) (m : u ∈ [A, B, C]) {l} (i : InBox l u.shape) : clip (tops u.shape) (fun l => ∑ d ∈ range 8, Y [0] ^ d *
      digitsBy u.shape (u · |>.valMinAbs) 16 8 false (l ++ [d])) l = aeval (Y [0]) (dig (u l).val) := by
    rw [clip_inside i, dig_at]; refine sum_congr rfl fun d k => congrArg _ ?_
    rw [digitsBy]; dsimp only; rw [clip_inside (List.rel_append i (.cons (mem_range.1 k) .nil))]
    simp only [List.dropLast_concat, least_val (h.under u m l), List.getLastD_concat, digitOf, digitBase, digitOff]; simp
        [-Nat.reducePow, -ZMod.natCast_val]; norm_cast
  simp only [← e', mul_sub, sum_sub_distrib, Page.V.poly, testSum_at, Page.V.entries, sum_product, Page.V.gap, Page.V.weigh]
  refine congrArg₂ _ (sum_congr rfl fun card h1 => sum_congr rfl fun j h2 => sum_congr rfl fun p h3 => sum_congr rfl fun lane h4
      => ?_)
    (sum_congr rfl fun k m => by simp [clip_cons_le (mem_range_succ_iff.1 m)])
  rw [mem_range] at *
  obtain ⟨lt, bit⟩ := spells (card, j, p, lane) (mem_entries.2 ⟨h1, h2, h3, h4⟩)
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (spelt A (by simp) (by simp [*])) (spelt B (by simp) (by simp [*]))) (spelt C
      (by simp) (by simp [*])))
    (.trans (sum_congr rfl fun k m => ?_) (dig_bits _ lt))
  have := mem_range.1 m; simp [bit k this, clip_cons_le (show k / 16 ≤ 28 by omega)]
theorem TestAsked.passes {q a} (h : TestAsked q x (w, y, z)) (few : c * x.table.J1 ≤ 2 ^ 33) (small : ∀ e ∈ x.entries, a e < 2 ^
    126)
    (true' : ∀ k < 29, y [k] = (x.poly w a).coeff k) : z [] = 0 ↔ ∑ e ∈ x.entries, onEntry (↑) w e * (x.first e - a e : ZMod q)
        = 0 := by
  have len : w.length = 3 := by simpa using congrArg List.length h.shapes
  have under i (lt : i < 3) l := dig_base (R := ZMod q) (h.under w[i]! (by simp [len, lt]) l)
  rw [h.rest, sum_congr (s₁ := range 29) rfl fun k m => by rw [true' k (mem_range.1 m), Page.V.poly, testSum_small (few :=
      by simp [Page.V.entries, ← mul_assoc]; omega),
    Int.cast_natCast], testSum_at]
  simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
  exact Eq.congr_right (sum_congr rfl fun e m => by
    rw [under 0 (by omega), under 1 (by omega), under 2 (by omega), dig_base (small e m)]; rfl)
theorem wp_pageTest (made : x.Made) (large : largePrime x.modulus) (fine : s.Fine)
    (bits : x.Entries fun card j1 p lane => ∀ k < 256, Bit (T [card, j1, p, k, lane])) :
    wp (Page.test.V x) s fun y s' => Gains s s' 0 ∧ x.Like y ∧ y.Tested T := by
  replace bits e (m : e ∈ x.entries) := let ⟨a, b, d, f⟩ := mem_entries.1 m; bits _ a _ b _ d _ f
  choose! a lt bit using fun e m => exists_bits (w := 126) fun k u => bits e m k (by omega)
  refine wp_bind (wp_pure (wp_bind (wp_require fun few => wp_bind (wp_modulo fun n => ?_))))
  let _ := lateAt x.q n
  refine wp_wpg fun L => Mod.wp_lateTest (fun s m => (made.sections s m).1) (fun e => x.first e - a e) fun w u o luck =>
    hp_wp (wp_bind (Mod.wp_think (Mod.wp_send fun y _ e => ⟨e, fun z ask => ⟨rfl, fun _ => wp_bind (wp_check fun pass =>
      wp_mono (wp_pagePoint ask fun e m => ⟨lt e m, bit e m⟩) ?_)⟩⟩)))
  rintro x' _ ⟨⟨u, o, rfl⟩, like, -, right⟩
  refine ⟨(Gains.refl fine).to_at u o, like, fun gap both => ?_⟩
  replace luck := luck ⟨rfl, ⟨large⟩⟩ ((ask.passes (of_decide_eq_true few) lt (right rfl gap)).1 (pass []
      (by rw [show z.shape = [] from ask.one]; exact .nil)))
  rw [like] at both ⊢
  intro card h1 j h2 p h3 lane h4 k u
  have m : (card, j, p, lane) ∈ x.entries := mem_entries.2 ⟨h1, h2, h3, h4⟩
  obtain ⟨b, lt', bit'⟩ := exists_bits (w := 125) fun k u => bits _ m (128 + k) (by omega)
  obtain ⟨t, le, top⟩ : ∃ t : ℕ, t ≤ 1 ∧ T [card, j, p, 253, lane] = t := (bits _ m 253 (by omega)).elim (⟨0, by simp,
      by simpa using ·⟩) (⟨1, by simp, by simpa using ·⟩)
  refine (bit _ m k u).trans (.trans ?_ ((spells_bits made _ m).2 k u).symm)
  rw [first_form ⟨made.q.2.1, made.q.2.2.trans_lt (by decide)⟩ ⟨lt _ m, lt', le, made.small.1, made.small.2.trans
      (by decide)⟩ ?_ (sub_eq_zero.1 (luck _ m))]; rfl
  rw [← offset_cast, ← top, ← made.q.1, ← Nat.mod_eq_of_lt (lt _ m), ← Nat.mod_eq_of_lt lt', ← sum_lowBits, ← sum_lowBits,
    ← sum_congr rfl fun k u => congrArg _ (bit _ m k (mem_range.1 u)), ← sum_congr rfl fun k u => congrArg _ (bit' k
        (mem_range.1 u))]
  exact both _ h1 _ h2 _ h3 _ h4
theorem hp_pageTest {A L} (made : x.Made) (fine : s.Fine) (going : ¬Ledger.ended L) : hp A (Page.test.V x) s L fun y s' L' =>
    Gains s s' 0 ∧ x.Like y ∧ y.gap y.bits = 0 ∧ ∃ f, L' = L.think f ∧ L.mind.Keeps (f L.mind) := by
  let _ := A.judge; have spells := spells_bits made
  refine hp_bind (hp_pure (hp_bind (hp_wp (wp_require fun few => hp_bind (hp_modulo fun n => ?_)))))
  let _ := lateAt x.q n
  refine Mod.wp_lateTest (fun s m => (made.sections s m).1) 0 fun w u o _ => hp_bind (Mod.hp_think (Mod.hp_bare going
    (x := fun l => (x.poly w x.first).coeff l[0]!) (fun _ _ _ _ =>
        by simp [Ledger.think, Mind.next, Mind.say, Mind.set]) ⟨rfl, fun z ask _ => ?_⟩))
  have true' k (lt : k < 29) := clip_inside (x := fun l => ((x.poly w x.first).coeff l[0]! : F)) (.cons lt .nil)
  refine hp_bind (hp_check (fun _ _ l m => ?_) (hp_of (wp_pagePoint ask spells) ?_))
  · cases show In l (tops []) from ask.one ▸ m
    exact (ask.passes (of_decide_eq_true few) (spells · · |>.1) true').2 (by simp)
  rintro x' _ ⟨⟨u, o, rfl⟩, like, right, -⟩
  exact ⟨(Gains.refl fine).to_at u o, like, (made.like like).2 ▸ right true', _, rfl, fun _ ne _ => Function.update_of_ne ne ..⟩
/-- The true table is clean. -/
theorem clean_bits (made : x.Made) {θ} (e : θ x.table.id = x.bits) : x.table.Clean θ ∧ clip (x.table.slab.shape c) x.bits =
    x.bits := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => ?_, ?_⟩, funext fun l => by unfold Page.V.bits clip; split <;> rfl⟩
  · show Bit (θ x.table.id _); rw [e, Page.V.bits, clip, Bit]; dsimp only; split_ifs <;> simp
  · obtain ⟨id, t⟩ := made.table; rw [t]; exact ⟨fun i a b =>
        by simp [Table.rows.V, roundUp, ceilDiv] at a b; omega, nofun, nofun⟩
/-- The prover writes the pages' tables and nothing else. -/
theorem Mind.advice_get {pages : List Page.V} (apart : (pages.map (·.table.id)).Nodup) (m : Mind) :
    (∀ x ∈ pages, (m.advice pages).get "table" x.table.id = fun _ => x.bits) ∧
    (∀ id ∉ pages.map (·.table.id), (m.advice pages).get "table" id = m.get "table" id) ∧ ∀ name ≠ "table", (m.advice pages).get
        name = m.get name := by
  induction pages generalizing m with
  | nil => simp [advice]
  | cons y l ih =>
    obtain ⟨new, apart⟩ := List.nodup_cons.1 apart; obtain ⟨a, b, d⟩ := ih apart (m.set "table" y.table.id fun _ => y.bits)
    exact ⟨List.forall_mem_cons.2 ⟨(b _ new).trans (by simp [Mind.set]), a⟩, fun id u => (b id (u <| .tail _ ·)).trans
      (by simp [Mind.set, Function.update_of_ne (List.ne_of_not_mem_cons u)]), fun n ne => (d n ne).trans (Function.update_of_ne
          ne ..)⟩
end Readable.Direct
