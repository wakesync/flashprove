-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms on the queries of pages become terms on addresses. -/
import Direct.QueriesCloseSteps
import Direct.QueryCopies
import Direct.Batching
import Direct.TensorBasics
import Direct.Twins.Pages
import Direct.Region
noncomputable section
open scoped Classical
namespace Readable.Direct.Deferred
open Finset
variable [Setting]
theorem by_address {x y : Paged} {i} (h : x.Seats i) (form : (x.name, x.pages, x.bits) = (y.name, y.pages, y.bits)) (φ g : ℕ → F) :
    ∑ a ∈ range (2 ^ y.bits), Chunks.over.V x.members[i]!.2 x.members[i]!.1 (fun b n => (if a = b then 1 else 0) * φ n) *
      ∑ p ∈ range y.pages, g p * y.labelIs p a = ∑ p ∈ range x.pages, ∑ n ∈ range x.members[i]!.2.bounds.prod, x.holds i p n * φ n * g p := by
  obtain ⟨name, pages, bits⟩ := by simpa using form
  rw [show y.labelIs = x.labelIs by funext; simp only [Paged.labelIs, name, bits], ← pages, ← bits]
  simp only [h.1.sums i h.2, sum_mul]
  refine sum_comm.trans (sum_congr rfl fun p m => ?_); rw [mem_range] at m
  have lt := (h.1.is p m).1; have := h.1.inside p m; have once := h.1.once p m
  unfold Paged.holds; generalize x.deal p = z at *; obtain _ | ⟨j, n⟩ := z; · simp
  by_cases e : j = i; swap; · simp [e]
  subst e
  rw [sum_eq_single_of_mem _ (mem_range.2 lt) (by simp +contextual), sum_eq_single_of_mem p (mem_range.2 m) fun q k ne => by
    rw [(h.1.is q (mem_range.1 k)).2 _ lt, if_neg fun z => ne (once q (mem_range.1 k) nofun (.inr z)).symm, mul_zero]]
  simp [(h.1.is p m).2 _ lt, show n < _ from (this _ rfl).2, -List.getElem!_eq_getElem?_getD]
omit [Setting] in
theorem in_run {run groups sides j k : ℕ} (p : 0 < run) (lt : k < groups * sides) (f : ℕ → F) :
    ∑ a ∈ range run, ∑ g ∈ range groups, ∑ s ∈ range sides, (if run * j + a = g then 1 else 0) * f (sides * a + s) * (if sides * g + s = k then 1 else 0) =
      (if j = k / (sides * run) then 1 else 0) * f (k % (sides * run)) := by
  have one a := sum_split lt fun g s => (if run * j + a = g then 1 else 0) * f (sides * a + s)
  simp only [eq_comm (a := k), mul_comm (ite (_ * _ + _ = k) ..)] at one
  rw [sum_congr rfl fun a _ => one a, ← Nat.div_div_eq_div_mul, Nat.mod_mul, add_comm (k % sides),
    sum_eq_single_of_mem _ (mem_range.2 (Nat.mod_lt (k / sides) p)) fun a m ne => by
      rw [if_neg fun e => ne (by rw [← e, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 m)]), zero_mul]]
  conv_lhs => enter [1, 1, 2]; rw [← Nat.div_add_mod (k / sides) run]
  simp [p.ne']
omit [Setting] in
theorem gcd_dvd (b x y z w : ℕ) : let r := [x, y, z, w].foldl Nat.gcd b; (((r ∣ b ∧ r ∣ x) ∧ r ∣ y) ∧ r ∣ z) ∧ r ∣ w := by
  simp only [← Nat.dvd_gcd_iff]; rfl
variable [Judge] {s : State}
theorem wp_byAddress {R : Region.V} {q : Queries.V} {r l} (ok : q.Ok) (pages : R.toTable.J1 = R.labels.pages) (some : l ≠ [])
    (h : ∀ x ∈ l, x.Fits q ∧ x.paged.isSome ∧ x.paged.get!.1.queried.head!.table.toTable.id = R.toTable.id) :
    wp (Region.offsetsByAddress.V R q r l) s fun y s' => s' = s ∧ y.region = R ∧ y.Fits ∧ y.worth = (l.map fun x => read (x.unpaged q) fun _ => eqAtV r).sum := by
  unfold Region.offsetsByAddress.V
  refine wp_ite (fun _ => ?_) fun _ => wp_fail
  cases e : List.find? _ _ with | none => exact wp_fail | some t => ?_
  have same {u : Placed.V} (m : u ∈ q.toFolded.tables) (k : u.toTable.id = R.toTable.id) : u.slab = t.slab := by_contra fun n => (ok.lies.ok.either
    (List.mem_map_of_mem m) (List.mem_map_of_mem (List.mem_of_find?_eq_some e)) n).1 (k.trans (of_decide_eq_true (List.find?_some e :)).symm)
  rw [Option.elim]; extract_lets pitch groups sides run runs form
  have room : groups ≤ pitch := Nat.div_le_div_right (le_roundUp (by decide))
  obtain ⟨⟨⟨⟨power, d₁⟩, -⟩, f, d₂⟩, N, d₃⟩ : (((run ∣ 2 ^ 40 ∧ run ∣ pitch) ∧ run ∣ groups) ∧ run ∣ t.first / q.g) ∧ run ∣ q.toFolded.numbers / q.g :=
    gcd_dvd ..
  have r0 := Nat.pos_of_dvd_of_pos power (by decide); replace d₁ : run * runs = pitch := Nat.mul_div_cancel' d₁
  obtain ⟨n, -, two⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 40 + 1)).1 (Nat.mul_dvd_mul power (c := sides) (by
    rcases ok.lies.sides ▸ ok.lies.ok.sides with e | e <;> simp [sides, e]))
  clear_value run runs; rw [two, log2_pow, d₂, Nat.mul_div_cancel_left _ r0, List.splitAt_eq]; rw [mul_comm] at two
  refine wp_bind (wp_require fun k => wp_bind (wp_eqArray (fun e => by rw [Nat.pow_eq_one.1 e |>.resolve_left (by decide)]; rfl) fun low _ lows =>
    wp_bind (wp_eqArray (fun e => absurd e (of_decide_eq_true k).1.ne') fun high _ highs => wp_bind (wp_define fun P shape onPage => ?_))))
  refine wp_then (wp_mapM_each (· = s) (fun x w => t.toTable.J1 = R.labels.pages ∧ ∑ j ∈ range runs, ∑ a ∈ range (2 ^ R.labels.bits), w 0 j a *
    ∑ p ∈ range R.labels.pages, P [0, j, p] * R.labels.labelIs p a = read (x.unpaged q) fun _ => eqAtV r) rfl ?_) ?_; swap
  · rintro ws _ ⟨all, rfl⟩
    refine wp_bind (wp_define fun W shape' is => wp_pure ⟨rfl, rfl, ⟨1, runs, by cases all; contradiction; exact And.left ‹_› ▸ shape, shape', pages⟩, ?_⟩)
    simp only [Addressed.V.worth, Addressed.V.operand, shape', overAll, sum_range_one, pages]
    refine (sum_congr rfl fun j a => ((sum_congr rfl fun _ b => congrArg (· * _) (is _ (.cons one_pos (.cons (mem_range.1 a) (.cons (mem_range.1 b) .nil))))).trans
      (sum_list ..)).trans (mul_one _).symm).trans ((sum_list ..).trans (congrArg _ ?_))
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact all.flip.imp fun _ _ q => by simpa using q.2
  rintro x m _ rfl
  obtain ⟨fits, paged, id⟩ := h x m; obtain ⟨⟨y, chunk⟩, e⟩ := Option.isSome_iff_exists.1 paged
  obtain ⟨apart, paged, u, d, own, inside⟩ := fits.paged _ e; obtain ⟨⟨z, i⟩, e'⟩ := Option.isSome_iff_exists.1 paged
  have like := of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true k).2 x m); have o := own.pages
  simp only [e, show y.page = _ from e', Option.get!_some, Option.elim, show y.queried = _ from own.queried, List.head!_cons, read, QueryTerm.V.unpaged, apart,
    overAll_cons, List.tail_cons] at like o id ⊢
  replace same := same own.table id; obtain ⟨-, -, count, J1, -, seats⟩ := o
  rw [show d.table.toTable.J1 = t.toTable.J1 from congrArg (·.J1) same] at J1
  have A : u.A / q.g = groups := congrArg (· / _) (own.count.2.symm.trans (congrArg (·.A) same))
  refine wp_bind (wp_define fun G _ onGroups => wp_bind (wp_define fun C _ onChunks => wp_pure ⟨⟨J1.trans (congrArg (·.2.1) like), ?_⟩, rfl⟩))
  simp only [by_address seats like fun n => C [0, _, n], count]
  refine sum_comm.trans (sum_congr rfl fun p a => ?_); rw [mem_range] at a
  rw [sum_congr rfl fun j a => sum_congr rfl (g := fun c => overAll x.shape fun is => (if c = chunk is then 1 else 0) * x.weight is *
    ((if j = x.offset is / 2 ^ n then 1 else 0) * low [x.offset is % 2 ^ n]) * (z.holds i p c * P [0, j, p])) fun c b => ?_]; swap
  · rw [mul_right_comm, mul_comm, ← over_mul, onChunks _ (.cons one_pos (.cons (mem_range.1 a) (.cons (mem_range.1 b) .nil)))]
    refine congrArg (· * _) ?_; simp only [onFirst_cons, onNone_nil]
    rw [sum_congr rfl fun _ _ => sum_congr rfl fun _ u => sum_congr rfl fun _ v => by
      rw [mul_comm, onGroups _ (.cons one_pos (.cons (mem_range.1 u) (.cons (mem_range.1 b) (.cons (mem_range.1 v) .nil))))]]
    simp only [onFirst_cons, onNone_nil, over_mul, over_sum]
    refine over_congr fun is v => ?_
    rw [← two, ← in_run r0 (mul_comm groups _ ▸ A ▸ (inside is v).1) (low [·])]
    simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [over_sum]
  refine over_congr fun is v => ?_
  obtain ⟨lt, lt'⟩ := inside is v; have top := page_lt ok own e' a lt; have rest := Nat.mod_lt (x.offset is) (Nat.two_pow_pos n)
  have low' : x.offset is / 2 ^ n < runs := Nat.div_lt_of_lt_mul (lt.trans_le (by rw [← two, mul_assoc, d₁, A]; exact Nat.mul_le_mul_left _ room))
  rw [show Queries.offset.V q d.table 0 p 0 + x.offset is = 2 ^ n * (f + runs * p + x.offset is / 2 ^ n) + x.offset is % 2 ^ n by
    rw [offset_eq, same, add_zero, mul_add, add_assoc, Nat.div_add_mod, ← two]
    exact congrArg (· + _) (show sides * (t.first / q.g + pitch * p) = _ by rw [d₂, ← d₁]; ring)] at top ⊢
  have whole : q.toFolded.numbers / q.g * q.sides = 2 ^ n * N := by rw [d₃, ← two]; ring
  have := highs _ ((Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_right_lt (whole ▸ top))).trans_le
    ((Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).2 (mul_comm N _ ▸ whole ▸ ok.room)))
  rw [show eqAtV r _ = eqAtV _ _ * eqAtV _ _ from eqBy_split _ _ _ rest, ← this, ← lows _ rest]
  simp [show chunk is < _ from lt', low', onPage _ (.cons one_pos (.cons low' (.cons (J1 ▸ a) .nil)))]; ring
/-- **The terms on pages are worth those on addresses.** -/
theorem wp_offsetsByAddress {x : QueryState.V} {i o l} {regions : List Region.V} (ok : ∀ q ∈ x.queries, q.Ok) (h : Due x.queries l)
    (pages : ∀ R ∈ regions, R.toTable.J1 = R.labels.pages) : wp (offsetsByAddress.V regions l) (x, i, o, s) fun ys p =>
      p = (x, i, o, s) ∧ (ys.map (·.worth)).sum = due x.queries l ∧ ∀ y ∈ ys, y.region ∈ regions ∧ y.Fits := by
  obtain ⟨π, h⟩ := h
  let key (z : QueryTerm.V × List CoinV) := (z.1.stage, z.1.paged.get!.1.queried.head!.table.toTable.id)
  refine wp_mono (wp_mapM_each (· = (x, i, o, s)) (fun k y => y.worth = due x.queries (l.filter (key · = k)) ∧ y.region ∈ regions ∧ y.Fits) rfl ?_) ?_
  · rintro k m _ rfl
    have own z (u : z ∈ l.filter (key · = k)) := And.intro (h z (List.mem_filter.1 u).1) (Prod.ext_iff.1 (of_decide_eq_true (List.mem_filter.1 u).2))
    obtain ⟨z, m, e⟩ := List.mem_map.1 (List.mem_eraseDups.1 m)
    have some := List.ne_nil_of_mem (List.mem_filter (p := (key · = k)) |>.2 ⟨m, decide_eq_true e⟩)
    cases e : regions.find? (·.toTable.id = k.2) with | none => exact wp_lift (wp_lift (wp_lift wp_fail)) | some R => ?_
    have u := List.mem_of_find?_eq_some e
    refine wp_bind (wp_bind (wp_get (wp_pure (wp_lift (wp_lift (wp_lift (wp_mono (wp_byAddress (ok _ (by simp [← ‹_ = k›, (h z m).1])) (pages R u)
      (mt List.map_eq_nil_iff.1 some) (List.forall_mem_map.2 fun z m => ⟨(own z m).2.1 ▸ (own z m).1.2.1, (own z m).1.2.2.1,
        (own z m).2.2.trans (of_decide_eq_true (List.find?_some e :)).symm⟩)) ?_)))))))
    rintro y _ ⟨rfl, rfl, fits, w⟩
    obtain ⟨a, b, c⟩ := List.mem_map.1 (List.head!_mem_self (mt (List.map_eq_nil_iff (f := (·.2))).1 some))
    refine ⟨⟨w.trans (congrArg _ (List.map_map.trans (List.map_congr_left fun z m => ?_))), u, fits⟩, rfl⟩
    rw [← c, (own a b).1.2.2.2, (own z m).1.2.2.2, show a.1.stage = _ from (own a b).2.1, ← (own z m).2.1]; rfl
  rintro ys _ ⟨all, rfl⟩
  refine ⟨rfl, .trans ?_ (by_key key _ (nodup_dedup _) fun z m => List.mem_eraseDups.2 (List.mem_map_of_mem m)), fun y m => ?_⟩
  · exact congrArg _ (by rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact all.flip.imp fun _ _ q => q.1)
  · obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem m; exact (all.get (all.length_eq ▸ lt) lt).2
end Readable.Direct.Deferred
