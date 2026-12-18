-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The column queries, and the copies' weights on u at a point. -/
import Direct.QuerySteps
import Direct.StageMatrix
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset KL QueryState.V
variable [Setting] {x : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {stage : ℕ} {q : Queries.V}
section
variable [j : Judge]
theorem offset_lt (ok : q.Ok) {t side j1 j2 a} (m : t ∈ q.toFolded.tables) (hs : side < q.sides) (h1 : j1 < t.toTable.J1) (h2 : j2 < t.toTable.J2)
    (h : a < ceilDiv t.toTable.A q.g) : Queries.offset.V q t side (t.toTable.J2 * j1 + j2) a < q.n :=
  (mul_comm q.layout.sides _ ▸ Lot.pair_lt (Layout.group_lt ok.lies.ok ok.g (List.mem_map_of_mem m) h1 h2 h) hs).trans_le ok.room
theorem last_group {g A d : ℕ} (hg : g ∣ 64) (short : A % g ≠ 0) (h : d < g) :
    g * (A / g) + d = 512 * (ceilDiv A 512 - 1) + (A % 512 - A % g + d) ∧ A % 512 - A % g + d < 512 := by
  have : g ∈ [1, 2, 4, 8, 16, 32, 64] := (by decide : ∀ g ∈ Nat.divisors 64, g ∈ [1, 2, 4, 8, 16, 32, 64]) g (by simpa using hg)
  simp only [List.mem_cons, List.not_mem_nil, or_false, ceilDiv] at this ⊢
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
/-- **The copies' weights on u are now owed at the point.** -/
theorem wp_deferOnU (fine : x.Fine s) (lt : stage < x.queries.size) (e : x.queries[stage]! = q) (p : PointOfU.V) :
    wp (deferOnU.V stage p) (x, i, o, s) fun _ r => ∃ x', r = (x', i, o, s) ∧ x'.Fine s ∧ SameQueries x x' ∧ x'.queries = (reweighed x stage fun _ => []).queries ∧
      ∀ μ, x'.owed μ + q.onU (q.u μ) = x.owed μ + q.onU fun side n => p.high [side, n / 512] * p.low [n % 512] := by
  have ok := e ▸ fine.1.1 _ (get_mem lt)
  have g0 := Nat.pos_of_dvd_of_pos ok.g (by decide)
  have d : q.g ∣ 512 := ok.g.trans (by decide)
  have groups : q.toFolded.numbers / q.g = q.toFolded.numbers / 512 * (512 / q.g) := by
    rw [← Nat.mul_div_assoc _ d, Nat.div_mul_cancel (show 512 ∣ q.toFolded.numbers from (Dvd.dvd.mul_left (by decide) _).trans ok.lies.ok.numbers)]
  obtain ⟨fine', owes⟩ := fine_weighed fine lt fun _ => []
  obtain ⟨size, all, -⟩ := alike_weighed (x := x) (stage := stage) fun _ => []
  obtain ⟨l, same⟩ := all stage
  rw [e] at same owes
  have more {y : QueryState.V} {z : QueryTerm.V} (h : y.Ok) (k : y.queries = (reweighed x stage fun _ => []).queries) (u : z.stage = stage) (fits : z.Fits q) :
      wp (defer.V z) (y, i, o, s) fun _ r => ∃ y', r = (y', i, o, s) ∧ y'.Ok ∧ (y'.queries = y.queries ∧ y'.links = y.links) ∧ y'.waiting = y.waiting + z.val q := by
    have := h.push (y := z) (by rwa [k, size, u]) (by rw [k, u, same]; exact { fits with })
    rw [k, u, same] at this
    exact wp_state.2 (wp_pure ⟨_, rfl, this.1, ⟨rfl, rfl⟩, this.2⟩)
  unfold deferOnU.V queriesOf.V
  wp_step; rw [e]; dsimp only; wp_step
  refine wp_define fun C _ is => ?_
  replace is b (h : b < q.n) : C [b] = q.weights b := is [b] (.cons h .nil)
  have whole {a b side} (ha : a < q.toFolded.numbers / 512) (hb : b < 512 / q.g) (hs : side < q.sides) : q.sides * (512 / q.g * a + b) + side < q.n :=
    (three_lt ha hb hs).trans_le (groups ▸ ok.room)
  wp_use more fine'.1 rfl rfl ⟨fun _ m => (nomatch m), by rintro _ (_ | ⟨ha, _ | ⟨hb, _ | ⟨hs, ⟨⟩⟩⟩⟩); exact ⟨by simpa [digits.V, block] using whole ha hb hs, hb⟩⟩
  rintro _ _ ⟨y, rfl, h, ⟨k, links⟩, w⟩
  wp_use wp_for (fun done r => ∃ y', r = (y', i, o, s) ∧ y'.Ok ∧ (y'.queries = y.queries ∧ y'.links = x.links) ∧ y'.waiting = y.waiting + (done.map fun t : Placed.V =>
    ∑ side ∈ range q.sides, ∑ j1 ∈ range t.toTable.J1, ∑ j2 ∈ range t.toTable.J2, let γ := t.slab.group q.g (t.toTable.J2 * j1 + j2) (t.toTable.A / q.g)
      let b := q.sides * γ + side; let u n := p.high [side, n / 512] * p.low [n % 512]
      q.weights b * (u (q.g * γ + q.digit b % q.g % (t.toTable.A % q.g)) - u (q.g * γ + q.digit b % q.g))).sum) ⟨y, rfl, h, ⟨rfl, links⟩, by simp⟩ ?_
  · rintro done t rest _ a ⟨z, rfl, h', ⟨k', l'⟩, w'⟩
    obtain ⟨m, short⟩ := List.mem_filter.1 (a ▸ (by simp : t ∈ done ++ t :: rest))
    replace short := of_decide_eq_true short
    have last : t.toTable.A / q.g < ceilDiv t.toTable.A q.g := Layout.last_lt (t := t.slab) ok.g short
    wp_step; refine wp_define fun mend _ mends => ?_
    wp_use more h' (k'.trans k) rfl ⟨fun _ m => (nomatch m), by rintro _ (_ | ⟨hs, _ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩⟩); exact ⟨offset_lt ok m hs h1 h2 last, one_pos⟩⟩
    rintro _ _ ⟨z', rfl, a, b, c⟩
    refine wp_pure ⟨rfl, z', rfl, a, ⟨b.1.trans k', b.2.trans l'⟩, ?_⟩
    rw [c, w', List.map_append, List.sum_append, add_assoc, List.map_singleton, List.sum_singleton, QueryTerm.V.val_plain (by rfl)]
    simp only [overAll_cons]
    refine congrArg _ (congrArg _ (sum_congr rfl fun side hs => sum_congr rfl fun j1 h1 => sum_congr rfl fun j2 h2 => ?_))
    rw [mem_range] at *
    have at' {d} (h : d < q.g) := Lot.pair_div (a := Placed.blockAt.V t j1 j2 (Table.blocks.V t.toTable - 1)) (last_group ok.g short h).2
    have number {d} (h : d < q.g) : q.g * t.slab.group q.g (t.toTable.J2 * j1 + j2) (t.toTable.A / q.g) + d =
        Placed.blockAt.V t j1 j2 (Table.blocks.V t.toTable - 1) * 512 + (t.toTable.A % 512 - t.toTable.A % q.g + d) := by
      refine (Layout.group_eq ok.lies.ok ok.g (List.mem_map_of_mem m) ..).trans ?_
      have : t.first / 512 * 512 = t.first := Nat.div_mul_cancel (ok.lies.ok.each _ (List.mem_map_of_mem m)).1
      rw [(last_group ok.g short h).1]
      simp only [Placed.blockAt.V, digits.V, List.foldl, Slab.number, Slab.blocks, Placed.V.slab, Table.V.slab, Table.blocks.V, block, add_mul, this]; ring
    have low b := Nat.mod_lt (q.digit b) g0
    simp only [number (low _), number ((Nat.mod_le ..).trans_lt (low _)), at' (low _), at' ((Nat.mod_le ..).trans_lt (low _)), overAll_nil,
      List.getElem!_cons_zero, List.getElem!_cons_succ, onFirst_cons, onNone_nil, Option.elim, mends _ (.cons (low _) .nil), is _ (offset_lt ok m hs h1 h2 last),
      sum_split ((low _).trans_le (le_roundUp (Nat.pos_of_ne_zero short))) fun _ r => p.low [t.toTable.A % block - t.toTable.A % q.g + r]]
    simp only [offset_eq, block, Folded.V.layout]; ring
  rintro _ _ ⟨z, rfl, h', ⟨k', l'⟩, w'⟩
  refine wp_pure ⟨z, rfl, ⟨h', (k'.trans k) ▸ fine'.2⟩, ⟨(k'.trans k) ▸ size, (k'.trans k) ▸ all, l'⟩, k'.trans k, fun μ => ?_⟩
  have := owes μ
  rw [QueryState.V.owed, show Queries.V.onU { q with onCopies := [] } _ = 0 by simp [Queries.V.onU, Layout.atSpots, Queries.V.weights], add_zero] at this
  rw [← this, QueryState.V.owed, k', k, w', w, Queries.V.onU.eq_1 q fun _ _ => _ * _, Layout.atSpots_eq _ ok.lies.ok ok.g, ok.lies.tables, ok.lies.numbers, List.filter_map, List.map_map, groups, sum_range_mul, QueryTerm.V.val_plain (by rfl)]
  simp only [overAll_cons]
  have turn (a b c d e : F) : a + b + c + d + e = a + d + e + (b + c) := by ring
  refine (turn ..).trans (congrArg (_ + ·) (congrArg₂ _ (sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun side hs => ?_) rfl))
  rw [mem_range] at *
  have low n : q.g * b + q.digit n % q.g < 512 := (digits_lt hb (Nat.mod_lt _ g0)).trans_eq (Nat.div_mul_cancel d)
  have n r : q.g * (512 / q.g * a + b) + r = a * 512 + (q.g * b + r) := by rw [mul_add, ← mul_assoc, Nat.mul_div_cancel' d]; ring
  simp [digits.V, block, n, ok.lies.sides, Lot.pair_div (low _), is _ (whole ha hb hs)]; ring

theorem wp_picks (ok : x.Ok) {d : Queried.V} (lt : d.stage < x.queries.size) (m : d.table ∈ x.queries[d.stage]!.toFolded.tables) :
    wp (picks.V d) (x, i, o, s) fun M r => r = (x, i, o, s) ∧ M ∈ x.queries[d.stage]!.picks.lookup d.table.toTable.id := by
  obtain ⟨M, h, -⟩ := (ok.1 _ (get_mem lt)).picks _ m
  unfold picks.V queriesOf.V; wp_steps; exact ⟨rfl, by rw [h]; rfl⟩
abbrev _root_.Readable.QueryState.V.with (x : QueryState.V) (q : Queries.V) : QueryState.V := { x with queries := x.queries.push q }
def Offsets (x : QueryState.V) (s : State) (f : Folded.V) (g : ℕ) (q : Queries.V) : Prop :=
  (q.toFolded = f ∧ q.g = g ∧ q.onCopies = [] ∧ ∀ b < q.n, q.digit b = digitAt true (byteOf q.drawn.raw) b % 64) ∧ (x.with q).Fine s ∧ ∀ μ, (x.with q).owed μ = x.owed μ
/-- What holds at all picked numbers, and at those without a place, holds at all but few. -/
def Sampled (L : Layout) (q : Queries.V) (P : ℕ → ℕ → Prop) : Prop := (∀ side < L.sides, ∀ y < L.numbers, ¬ L.Placed y → P side y) →
  (∀ t ∈ q.toFolded.tables, ∀ side < L.sides, ∀ j1 < t.toTable.J1, ∀ j2 < t.toTable.J2, ∀ a < ceilDiv t.toTable.A q.g,
    P side (t.slab.number j1 j2 (q.picked t side j1 j2 a))) → L.But (Matrix.errorsOf q.g) P
theorem wp_drawOffsets {f : Folded.V} {L g} (fine : x.Fine s) (lies : f.Lies L) (fixed : f.u.key % 2 = 0 ∧ s.Fixed f.u.key) (P : ℕ → ℕ → Prop) :
    wp (drawOffsets.V f g) (x, i, o, s) fun q r => ∃ u b, r = (x.with q, i, o, s.at u b) ∧ Offsets x s f g q ∧ (Sure → Sampled L q P) := by
  rw [lies.eq]; replace lies := lies.layout
  unfold drawOffsets.V
  wp_step; refine wp_require fun listed => ?_
  replace listed := of_decide_eq_true listed
  have hg : g ∣ 64 := by revert g; decide
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  wp_step; refine wp_work fun u b => ?_
  wp_step; dsimp only; wp_step
  set n := roundUp (f.numbers / g * f.sides) (block * Setting.parameters.cards)
  have whole : 512 * Setting.parameters.cards ∣ n := Dvd.intro_left _ rfl
  have room : f.numbers / g * f.sides ≤ n := le_roundUp (Nat.mul_pos (by decide) (lies.cards ▸ lies.ok.cards_pos))
  let E (y : ℕ → ℕ) := (∀ side < f.sides, ∀ y < f.numbers, ¬ f.layout.Placed y → P side y) → (∀ t j1 j2 i, t ∈ f.layout.tables → j1 < t.J1 → j2 < t.J2 →
    i < ceilDiv t.A g → ∀ side < f.sides, P side (t.number j1 j2 (f.layout.picked g (digitAt true (byteOf y)) t side j1 j2 i))) → f.layout.But (Matrix.errorsOf g) P
  refine wp_mono (Q := fun k s' => s' = s.at u b ∧ (Sure → E k.raw)) ?_ ?_
  · by_cases e : j = strict; swap; · exact wp_strings_all fun _ _ => ⟨rfl, (absurd · e)⟩
    subst e
    refine wp_strings E (fun _ => ?_) fun _ h => ⟨rfl, fun _ => h⟩
    by_cases gaps : ∀ side < f.sides, ∀ y < f.numbers, ¬ f.layout.Placed y → P side y; swap
    · exact (Pr_mono fun _ h _ => h (absurd · gaps)).trans luck_sure
    exact (Pr_mono fun _ h k => h fun _ => k).trans (Pr_imp fun far => (Layout.catches lies.ok hg room
      ((Dvd.dvd.mul_right (by decide) _).trans whole) P far gaps).trans (up_mono (Matrix.misses listed)))
  rintro k _ ⟨rfl, luck⟩
  wp_step; refine wp_made fun D _ hot _ _ => ?_
  wp_use wp_mapM_each (· = (x, i, o, s.at u b)) (fun (t : Placed.V) (M : ℕ × LeafV) => let d : Lot := ⟨f.sides, t.toTable.J1, t.toTable.J2, t.toTable.A, g, 1,
      f.numbers / g, t.first / g, Table.blocks.V t.toTable * block / g, true⟩
    M.1 = t.toTable.id ∧ M.2.shape = [d.rows - 1 + 1, d.places - 1 + 1] ∧ M.2.entry = (Made.lot d).val Setting.ground.gen k.raw ∧ d.ok) rfl ?_
  · rintro t - _ rfl; wp_step; exact wp_made fun M a b _ c => wp_pure ⟨⟨rfl, a, b, c⟩, rfl⟩
  rintro picks _ ⟨made, rfl⟩
  wp_steps
  let q : Queries.V := ⟨f, g, n, D, picks, [], k⟩
  have digit b (h : b < n) : q.digit b = digitAt true (byteOf k.raw) b % 64 := by
    simp [Queries.V.digit, q, hot, bytes_val _ _ h, offsets, Nat.mod_lt]
  have picked t (m : t ∈ f.tables) side (hs : side < f.sides) j1 (h1 : j1 < t.toTable.J1) j2 (h2 : j2 < t.toTable.J2) a (h : a < ceilDiv t.toTable.A g) :
      q.picked t side j1 j2 a = f.layout.picked g (digitAt true (byteOf k.raw)) t.slab side j1 j2 a := by
    rw [Queries.V.picked, Layout.picked, digit _ ((mul_comm q.layout.sides _ ▸ Lot.pair_lt (Layout.group_lt lies.ok hg (List.mem_map_of_mem m) h1 h2 h) hs).trans_le room),
      pickIn, Nat.mod_mod_of_dvd _ hg]; rfl
  have ok : q.Ok := ⟨lies, hg, room, whole, fun b h => ⟨digit b h ▸ Nat.mod_lt _ (by decide), fun d => by
    rw [digit b h]; exact hot ▸ bytes_val _ (by decide) h ..⟩, fun t m => ?_⟩
  · have old {n} (h : n < x.queries.size) : (x.queries.push q)[n]! = x.queries[n]! := by simp [getElem!_def, Array.getElem?_push, h.ne]
    refine ⟨u, b, rfl, ⟨⟨rfl, rfl, rfl, digit⟩, ⟨⟨fun p m => (Array.mem_push.1 m).elim (fine.1.1 p) (· ▸ ok), fun y m => ?_, fun a m => ?_⟩,
      fun p m => (Array.mem_push.1 m).elim (fine.2 p) (· ▸ fixed)⟩, fun μ => ?_⟩, fun S gaps h => luck S gaps ?_⟩
    · have := fine.1.2 y m; exact ⟨by simp; omega, old this.1 ▸ this.2⟩
    · obtain ⟨d, t, v, lt, h⟩ := fine.1.3 a m; exact ⟨d, t, v, by simp; omega, old lt ▸ h⟩
    · refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun y m => by rw [old (fine.1.2 y (Array.mem_toList_iff.1 m)).1])) ?_
      simp [Queries.V.onU.eq_1 q, Layout.atSpots, Queries.V.weights, q]
    · rintro _ j1 j2 a m h1 h2 ha side hs; obtain ⟨t, m', rfl⟩ := List.mem_map.1 m
      exact picked t m' side hs j1 h1 j2 h2 a ha ▸ h t m' side hs j1 h1 j2 h2 a ha
  have found : ∀ {l : List Placed.V} {ps} {R : Placed.V → ℕ × LeafV → Prop}, List.Forall₂ (fun t M => M.1 = t.toTable.id ∧ R t M) l ps → t ∈ l →
      ∃ t' ∈ l, t'.toTable.id = t.toTable.id ∧ ∃ M ∈ ps.lookup t.toTable.id, ∃ n, R t' (n, M) := by
    intro l ps R h m
    induction h with
    | nil => cases m
    | @cons a M _ _ p _ ih =>
      by_cases c : a.toTable.id = t.toTable.id; · exact ⟨a, .head _, c, M.2, by simp [List.lookup, p.1, c], _, p.2⟩
      obtain ⟨t', m', c', z⟩ := ih ((List.mem_cons.1 m).resolve_left (by rintro rfl; exact c rfl))
      exact ⟨t', .tail _ m', c', by rwa [List.lookup, p.1, beq_false_of_ne (Ne.symm c)]⟩
  obtain ⟨t', m', id, M, look, _, shape, val, fits⟩ := found made (List.mem_sortBy.2 m)
  have same : t'.slab = t.slab := by_contra fun n => (lies.ok.either (List.mem_map_of_mem (List.mem_sortBy.1 m')) (List.mem_map_of_mem m) n).1 id
  simp only [Placed.V.slab, Table.V.slab, Slab.mk.injEq] at same
  simp only [Table.blocks.V, same] at shape val fits
  obtain ⟨-, -, -, p1, p2, p3, -⟩ := lies.ok.each _ (List.mem_map_of_mem m)
  have p4 : 0 < f.sides := by have := lies.ok.sides; simp only [Folded.V.layout] at this; omega
  have p5 : 0 < ceilDiv t.toTable.A g := (lt_ceilDiv g0).2 p2
  refine ⟨M, look, shape.trans ?_, fun side hs j1 h1 j2 h2 a ha p => ?_⟩
  · rw [Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p4 p1) p3) one_pos) p5),
      Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p4 p1) p2) p3)]
    simp only [Lot.rows, Lot.places, mul_assoc, one_mul]; rfl
  · have := lot_val Setting.ground.gen fits (Lot.pair_lt (Lot.pair_lt (Lot.pair_lt (Lot.pair_lt hs h1) h2) one_pos) ha) k.raw p
    rw [Lot.place_at _ h1 h2 one_pos ha, ← val] at this
    rw [picked t m side hs j1 h1 j2 h2 a ha]
    convert this using 3
    · simp only [Lot.groups, ceilDiv, q]; ring
    · simp only [Lot.drawn, Lot.byte, Layout.picked, pickIn, Slab.group, Slab.blocks, Placed.V.slab, Table.V.slab, Folded.V.layout, block]; ring_nf
end
variable {f : Folded.V} {L g widest last} (fine : x.Fine s) (lies : f.Lies L) (fixed : f.u.key % 2 = 0 ∧ s.Fixed f.u.key)
include fine lies fixed
/-- What step 7 leaves. -/
def AfterQueries (x : QueryState.V) (s : State) (f : Folded.V) (g : ℕ) (last : Bool) (q : Queries.V) (all : List Copy.V) (s' : State) : Prop :=
  ∃ n u b, s' = { s.at u b with count := n } ∧ s.count ≤ n ∧ Offsets x s f g q ∧ NewCopies f.tables g x.queries.size s.count n last all ∧
    (all.flatMap (·.queried.map (·.table))).Perm f.tables
/-- **Step 7.** -/
theorem wp_queryColumns (P : ℕ → ℕ → Prop) : wp (queryColumns.V f g widest last) (x, i, o, s) fun all r =>
    ∃ q s', r = (x.with q, i, o, s') ∧ AfterQueries x s f g last q all s' ∧ Sampled L q P := by
  unfold queryColumns.V
  wp_use wp_drawOffsets fine lies fixed P; rintro q _ ⟨u, b, rfl, h, luck⟩
  wp_use wp_copiesOf fun t m => (lies.plain t m).2; rintro all _ ⟨n, le, rfl, k⟩
  wp_steps; exact ⟨q, _, rfl, ⟨n, u, b, rfl, le, h, k⟩, luck sure⟩
end Readable.Direct
