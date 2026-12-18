-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The one constraint on sums. -/
import Dyadic.Reference
import Dyadic.Outside
import Dyadic.Blocks
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL Finset Bfloat Function
variable [Setting] [Bfloat] {θ θ' : Tabs F} {η ξ : Place} {y : Site.V} {n count : ℕ}
theorem psi_congr (G : y.Good) (t : Tame θ) (t' : Tame θ') (e : ∀ i ∈ y.id :: y.reads, θ' i = θ i) (r : InRange η) : y.psi.rat θ' η = y.psi.rat θ η := by
  rw [G.psi.2.2 _ _ r (t.whole _ _), G.psi.2.2 _ _ r (t'.whole _ _), Tensor.V.rat, G.S.1.val_reads fun i m => e i (by simp [Site.V.reads, Site.V.sums, m])]
  unfold Site.V.bits; rw [at_congr (fun _ _ => rfl) (e _ List.mem_cons_self)]; rfl
theorem psi_grid (G : y.Good) (t : Tame θ) (r : InRange η) (g : y.Gridded θ η) {p : ℕ} (le : y.entry.point - y.entry.first ≤ p + 1) :
    Bf16.Grid (p + 1) (y.psi.rat θ η) := by
  obtain ⟨z, e⟩ := g.sub (Bf16.Entry.boundary_grid (b := y.bits θ η) G.entry)
  rw [G.psi.2.2 _ _ r (t.whole _ _), Bf16.Entry.phi, e]
  refine .sub (.sub ?_ (Bf16.Grid.int _).mono) (.mono (p := 1) ⟨1, by norm_num⟩)
  convert ((Bf16.Grid.two (y.entry.first - y.entry.point)).mul (.int (z * y.entry.B1.val (y.bits θ η) * y.entry.B2.val (y.bits θ η)))).mono (q := p + 1) using 1
  rw [zpow_sub₀ two_ne_zero, zpow_natCast]; push_cast; ring
def source (y : Site.V) : Axes × ℕ := let t := y.table
  if y.block = [] then (Grid.place.V t, 128 / Readable.volume t.slots) else ((Grid.place.V t ++ t.slots).diff y.block, 1)
abbrev Runs := List (Site.V × ℕ × ℕ)
def share (B : Axes) (θ : Tabs F) (η : Place) (q : Site.V × ℕ × ℕ) : ℚ :=
  blockSum B (Grid.axes.V q.1.table).tail (source q.1).1 (source q.1).2 q.2.1 (q.1.psi.rat θ) η
def spelt (t : Grid.V) (count : ℕ) (θ : Tabs F) : Place → ℚ := sumOn (t.slots ++ t.lanes) fun ξ =>
  (t.at θ ξ 0).rat * if index t.slots ξ < count then 2 ^ (32 * index t.slots ξ + index t.lanes ξ) else 0
/-- The rule a adds the number in t to the sums of its block. -/
structure Tally (B : Axes) (t : Grid.V) (a : Tensor.V) (count : ℕ) (z : Runs) : Prop where
  (good : t.Good) (width : t.table.width = 1) (axes : Grid.axes.V t = Model.card :: B ++ (t.slots ++ t.lanes)) (words : Readable.volume t.slots = count + 2)
  each : ∀ q ∈ z, q.1.Good ∧ InBlocks B (Grid.axes.V q.1.table).tail (source q.1).1 (source q.1).2 q.2.2 ∧ q.1.table.card = Model.card ∧
    q.2.1 + q.2.2 ≤ Readable.volume B ∧ q.1.entry.point - q.1.entry.first ≤ (16 * count + 15 : ℕ) + 1
  apart : z.Pairwise fun q u => q.2.1 + q.2.2 ≤ u.2.1
  value : ∀ θ η, InRange η → a.rat θ η = spelt t (count + 2) θ η / 2 ^ (32 * count + 32) + (z.map (share B θ η)).sum
namespace Tally
variable {B : Axes} {t : Grid.V} {a : Tensor.V} {z : Runs} (h : Tally B t a count z)
include h
theorem one (r : InRange η) {q} (m : q ∈ z) (p : q.2.1 ≤ index B η ∧ index B η < q.2.1 + q.2.2) : (z.map (share B θ η)).sum = share B θ η q :=
  sum_one (P := fun q => q.2.1 ≤ index B η ∧ index B η < q.2.1 + q.2.2) (h.apart.imp (by omega)) (fun q m => (h.each q m).2.1.off r) m p
theorem nodup : (Model.card :: B ++ (t.slots ++ t.lanes)).Nodup := h.axes ▸ h.good.axes.1
theorem sound (b : Tame θ) (zero : ∀ η, InRange η → a.val θ η = 0) {q} (m : q ∈ z) (r : InRange η) : |q.1.psi.rat θ η| ≤ 32 := by
  obtain ⟨G, k, c, le, -⟩ := h.each q m; have lt := k.lt r; have n := List.nodup_cons.1 (List.nodup_append.1 h.nodup).1
  obtain ⟨ξ, s, u, e⟩ := exists_index n.2 r (i := index (source q.1).1 η / (source q.1).2 + q.2.1) (by omega)
  have v := h.value θ ξ s
  rw [h.one s m (by simp [e, add_comm q.2.1, lt]), Tensor.V.rat, zero ξ s, map_zero] at v
  have : 0 ≤ spelt t (count + 2) θ ξ := sumOn_zero.ge.trans (sumOn_mono s fun ζ _ => mul_nonneg (by
    rcases show Bit (t.at θ ζ 0) from b t.table.id _ rfl with e | e <;> simp [e]) (by positivity))
  rw [Tensor.V.rat, val_congr (ξ := ξ) fun w x => (u w fun d => ?_).symm]
  · replace := div_nonneg this (pow_pos two_pos (32 * count + 32)).le
    exact k.sized (ψ := q.1.psi.rat θ) s (by rwa [index_congr fun w x => u w (k.apart w · (k.sub x))]) (show share B θ ξ q ≤ 0 by linarith)
  · rw [G.psi.2.1] at x; exact (List.mem_cons.1 x).elim (fun x => n.1 (c ▸ x ▸ d)) (k.apart w d)
theorem reads (e : ∀ v ∈ Model.card :: B, η v = ξ v) : z.map (share B θ η) = z.map (share B θ ξ) := List.map_congr_left fun q m => by
  obtain ⟨G, k, c, -⟩ := h.each q m
  refine ReadsOnly.sumOn (p := (· ∈ Grid.axes.V q.1.table ++ B)) (fun a b u => ?_) _ _ _ fun v ⟨x, o⟩ => e v ?_
  · simp only [List.forall_mem_append] at u
    simp only [inBlock, Tensor.V.rat, index_congr u.2, index_congr fun v x => u.1 v (List.mem_of_mem_tail (k.sub x)), val_congr (G.psi.2.1 ▸ u.1)]
  · exact (List.mem_append.1 x).elim (fun x => (List.mem_cons.1 x).elim (by simp [·, c]) (absurd · o)) (.tail _)
theorem same (b : Tame θ) (b' : Tame θ') (e : ∀ q ∈ z, ∀ i ∈ q.1.id :: q.1.reads, θ' i = θ i) (r : InRange η) : z.map (share B θ' η) = z.map (share B θ η) :=
  List.map_congr_left fun q m => sumOn_congr r fun ξ s _ => by rw [psi_congr (h.each q m).1 b b' (e q m) s]
theorem honest (b : Tame θ) (old : ∀ q ∈ z, ∀ i ∈ q.1.id :: q.1.reads, i < n) (k : ∀ q ∈ z, ∀ η, InRange η → q.1.Gridded θ η ∧ |2 * q.1.psi.rat θ η| ≤ 1) :
    ∃ P, (∀ η k c, P η k c → Bit c) ∧ ∀ θ', Tame θ' → (∀ i < n, θ' i = θ i) → θ' t.table.id = t.fill P → ∀ η, InRange η → a.val θ' η = 0 := by
  let N η := ⌊-(z.map (share B θ η)).sum * 2 ^ (32 * count + 32)⌋.toNat
  refine ⟨fun η _ c => c = (N η / 2 ^ index (t.slots ++ t.lanes) η % 2 : ℕ), fun η _ _ e => ?_, fun θ' b' e f η r => Dya.rat_inj ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one (N η / 2 ^ index (t.slots ++ t.lanes) η) with c | c <;> simp [e, c, Bit]
  obtain ⟨⟨lo, hi⟩, g⟩ : let x := (z.map (share B θ η)).sum; (-1024 ≤ x ∧ x ≤ 0) ∧ Bf16.Grid (2 * (16 * count + 15) + 2) x := by
    by_cases c : ∃ q ∈ z, q.2.1 ≤ index B η ∧ index B η < q.2.1 + q.2.2
    · obtain ⟨q, m, p⟩ := c; obtain ⟨G, u, -, -, v⟩ := h.each q m
      exact h.one r m p ▸ u.tight r fun ξ s => ⟨(k q m ξ s).2, psi_grid G b s (k q m ξ s).1 v⟩
    · rw [List.sum_eq_zero (l := z.map (share B θ η)) (List.forall_mem_map.2 fun q m => (h.each q m).2.1.off r fun p => c ⟨q, m, p⟩)]; exact ⟨by norm_num, 0, by simp⟩
  have nd := List.nodup_append.1 h.nodup; have p := h.good.axes.of_sub nd.2.1 (by simp [h.axes])
  have val : (N η : ℚ) = -(z.map (share B θ η)).sum * 2 ^ (32 * count + 32) := by
    obtain ⟨w, g⟩ := g; have : (0 : ℤ) ≤ -w := by rw [g, div_nonpos_iff] at hi; norm_num at hi ⊢; exact hi.resolve_left fun c => c.2.not_gt (by positivity)
    simp only [N, g, show 2 * (16 * count + 15) + 2 = 32 * count + 32 by ring]
    rw [← neg_div, div_mul_cancel₀ _ (by positivity), ← Int.cast_neg, Int.floor_intCast]; exact_mod_cast Int.toNat_of_nonneg this
  have lt : N η < 2 ^ ((count + 2) * 32) := by
    rw [← Nat.cast_lt (α := ℚ), val]; push_cast; rw [show (count + 2) * 32 = 32 + (32 * count + 32) by ring, pow_add 2 32]; gcongr; linarith
  rw [← Tensor.V.rat, h.value θ' η r, h.same b b' (fun q m i x => e i (old q m i x)) r, spelt, sumOn_index (R := ℚ) (g := fun i => (N η / 2 ^ i % 2 * 2 ^ i : ℕ)) nd.2.1 r fun ξ s u => ?_, ← Nat.cast_sum,
    spelt_bits, volume_append, h.words, h.good.lanes, Nat.mod_eq_of_lt lt, val]; · simp [neg_div]
  obtain ⟨ζ, -, v, w⟩ := fill_at h.good f s (k := 0) (by rw [h.width]; omega) rfl
  rw [h.axes, List.forall_mem_append] at v
  rw [w, if_pos (h.words ▸ index_lt s (by rw [h.words]; omega)), ← index_congr v.2, ← h.good.lanes, ← index_append]
  simp only [N, ← h.reads v.1, h.reads fun x m => u x fun c => nd.2.2 x m x c rfl]; simp
theorem fixed (b : Tame θ) (b' : Tame θ') (e : θ' t.table.id = θ t.table.id) (u : ∀ q ∈ z, ∀ i ∈ q.1.id :: q.1.reads, θ' i = θ i) (r : InRange η) :
    a.val θ' η = a.val θ η := Dya.rat_inj <| by
  rw [← Tensor.V.rat, ← Tensor.V.rat, h.value _ _ r, h.value _ _ r, h.same b b' u r]; simp only [spelt, at_congr (fun _ _ => rfl) e]
end Tally
theorem rat_added {α} {l : List α} {parts} {f : Tabs F → Place → α → ℚ} {u : Tensor.V}
    (h : List.Forall₂ (fun q (a : Tensor.V) => a.Good ∧ ∀ θ η, InRange η → a.rat θ η = f θ η q) l parts) (g : u.Good) :
    (parts.foldl (· + ·) u).Good ∧ ∀ θ η, InRange η → (parts.foldl (· + ·) u).rat θ η = u.rat θ η + (l.map (f θ η)).sum := by
  induction h generalizing u with
  | nil => simpa
  | cons p _ ih =>
    have H θ := (Has.self (θ := θ) g).add (.self p.1)
    refine (ih (H 0).1).imp_right fun k θ η r => (k θ η r).trans ?_
    rw [List.map_cons, List.sum_cons, ← p.2 θ η r, Tensor.V.rat, (H θ).2 η r, map_add, add_assoc]; rfl
theorem gives_squares {name s r} {sites : List Site.V} (c : Cached s) (k : NumberedTables r n) (four : 4 ∣ count + 2)
    (G : ∀ y ∈ sites, y.Good ∧ y.entry.point - y.entry.first ≤ (16 * count + 15 : ℕ) + 1) :
    Gives (squares.V name (count + 2) sites s r) n fun y n' => let t := y.1.1; ∃ B a z known, (Tally B t a count z ∧ z.map (·.1) = sites ∧ a.Good) ∧
      (n ≤ t.table.id ∧ t.table.id < n') ∧ (t.table.rules = [] ∧ t.table.coded = [] ∧ t.table.hashed) ∧
      y.1.2 = { s with exact := s.exact.push a, numbers := known } ∧ Cached y.1.2 ∧
      y.2 = { r with tables := r.tables ++ [⟨{ t with table.aside := true }, [], [], []⟩], unhashed := r.unhashed ++ [t] } := by
  let counts := sites.map fun x => ceilDiv (Readable.volume (Grid.axes.V x.table).tail) 4096
  let rows := roundUp (ceilDiv counts.sum 64) Bfloat.cards; let B := [Model.axis s!"blocks{rows}" rows, Model.axis "block" 64]
  have b : Bare B := by simp [Bare, B, Model.axis]
  refine gives_lift (gives_table (by simp [Bare, B, Model.axis, Bfloat.bitLane])) ?_
  rintro ⟨t, _⟩ _ _; dsimp only; rintro ⟨i, ⟨t1, t2, -⟩, T, rfl, a1, a2, a3, a4, a5, a6⟩
  refine gives_lift (gives_change rfl (fun u m => ((k.2 u m).trans_le i.1).ne) rfl) ?_
  rintro ⟨_, _⟩ _ le rfl
  obtain ⟨z1, z2, z3⟩ := runs (fun x : Site.V => ceilDiv (Readable.volume (Grid.axes.V x.table).tail) 4096) sites 0
  have g q (m : q ∈ sites.zip ((starts counts).zip counts)) := G _ (List.of_mem_zip m).1
  refine gives_next (Places.mapM (S := fun q a => (InBlocks B (Grid.axes.V q.1.table).tail (source q.1).1 (source q.1).2 q.2.2 ∧ q.1.table.card = Model.card) ∧
    a.Good ∧ ∀ θ η, InRange η → a.rat θ η = share B θ η q) (fun q m => ?_) _ _ _ c) ?_
  · have p := (g q m).1.table.1; have p' := p.of_sub p.1.tail (List.tail_subset _)
    have sub : (source q.1).1.Sublist (Grid.axes.V q.1.table).tail := by
      unfold source; dsimp only; split; · simp [Grid.axes.V]
      exact (List.diff_sublist ..).trans (List.sublist_append_left ..)
    refine (Places.lift .require).bind fun _ h => ?_
    obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true h
    have K : InBlocks B _ _ (source q.1).2 _ := ⟨p', p'.1.sublist sub, sub.subset, fun v x o => by
      simp only [meets, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at h2; exact h2 v x (List.mem_of_mem_tail o), h3, h4⟩
    refine (Places.lift (makes_map (A := (source q.1).1) (v := (· / (source q.1).2 + q.2.1)) (List.forall_mem_append.2 ⟨fun v x => p'.2.1 v (sub.subset x), b⟩)
      ⟨rfl, rfl, List.forall_mem_nil _, rfl, rfl, rfl, rfl⟩ rfl fun _ η _ => ?_)).bind fun y h => .pure ?_
    · show ∑ i ∈ range (source q.1).2, (if flat.V (source q.1).1 _ + (source q.1).2 * _ = (source q.1).2 * flat.V B (List.drop (source q.1).1.length _) + i then _ else _) = _
      rw [List.map_append, flat_map, List.drop_left' (List.length_map _), flat_map', ← Nat.add_mul_div_left _ _ K.pos]
      generalize _ + (source q.1).2 * q.2.1 = u
      rw [sum_eq_single_of_mem (u % _) (mem_range.2 (Nat.mod_lt u K.pos)) fun i x o => if_neg fun e => o (by simp [e, Nat.mod_eq_of_lt (mem_range.1 x)])]
      exact if_congr ⟨fun e => (Nat.eq_of_mul_eq_mul_left K.pos (Nat.add_right_cancel ((Nat.div_add_mod ..).trans e))).symm, fun e => e ▸ (Nat.div_add_mod ..).symm⟩ rfl rfl
    · have H θ := ((h.2 θ).mul (((Has.self (g q m).1.psi.1).mul (.self (g q m).1.psi.1)).sub (.number (Dyad.two_zpow (-2))))).summed p'.1 p'.2.1
      refine ⟨⟨K, h1⟩, (H 0).1, fun θ η r => (congrArg _ ((H θ).2 η r)).trans ((map_sumOn _).trans (sumOn_congr r fun ξ _ _ => ?_))⟩
      rw [map_mul, map_sub, map_mul, Dya.rat_cast (.two_zpow _), apply_ite Dya.rat, map_one, map_zero]; norm_num [inBlock, Tensor.V.rat]
  rintro ⟨⟨parts, _⟩, _⟩ _ le'; dsimp only; rintro ⟨⟨⟨_, rfl⟩, c', rfl⟩, P⟩
  refine gives_next (Places.numberIn T _ _ _ c') ?_
  rintro ⟨⟨a, _⟩, _⟩ _ le''; dsimp only; rintro ⟨⟨⟨_, rfl⟩, c'', rfl⟩, N⟩
  have total := rat_added (P.imp fun _ _ => And.right) (u := 0) (Has.ofNat (θ := 0)).1
  have H θ := ((N θ).mul (.number (Dyad.two_zpow (32 - 32 * (count + 2 : ℕ))))).add (.self total.1)
  refine .pure ⟨B, _, _, _, ⟨⟨T.good, T.width, by rw [Grid.axes.V, Grid.place.V, a1, a2, a3, a4]; rfl, ?_, fun q m => ?_, z2, fun θ η r => ?_⟩, z3, (H 0).1⟩,
    ⟨i.1, i.2.trans_le (le.trans (le'.trans le''))⟩, ⟨t1, t2, T.hashed⟩, rfl, c'', rfl⟩
  · simp only [a5, volume_cons, volume_nil, Model.axis, roundUp, ceilDiv]; omega
  · obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m; have := ((List.forall₂_iff_get.1 P).2 j lt (P.length_eq ▸ lt)).1
    refine ⟨(g _ m).1, this.1, this.2, (z1 _ m).2.trans ?_, (g _ m).2⟩
    have pos : 0 < Bfloat.cards := T.good.axes.2.2 Model.card (a1 ▸ .head _)
    have : ceilDiv counts.sum 64 ≤ rows := Nat.le_of_lt_succ (by
      have := Nat.lt_div_mul_add (a := ceilDiv counts.sum 64 + Bfloat.cards - 1) pos; simp only [rows, roundUp, ceilDiv] at *; omega)
    simp only [B, volume_cons, volume_nil, Model.axis, ceilDiv, counts] at this ⊢; omega
  · refine (congrArg _ ((H θ).2 η r)).trans ((map_add ..).trans (congrArg₂ _ ?_ ((total.2 θ η r).trans ?_)))
    · rw [map_mul, Dya.rat_cast (.two_zpow _), map_sumOn, show (32 - 32 * (count + 2 : ℕ) : ℤ) = -(32 * count + 32 : ℕ) by push_cast; ring, zpow_neg, zpow_natCast]
      simp [spelt, apply_ite Dya.rat, div_eq_mul_inv, map_ofNat]
    · rw [Tensor.V.rat, (Has.ofNat (n := 0)).2 η r]; simp
end Readable.Direct.Dy
