-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The copies' sizes and places, and their weights on u. -/
import Direct.QueryTerm
import Direct.IndexBits
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset
variable [Setting] {g stage : ℕ} {ts : List Placed.V} {c : Copy.V} {q : Queries.V} {d : Queried.V}

def queriedFrom (g stage : ℕ) : List Placed.V → ℕ → List Queried.V
  | [], _ => []
  | t :: ts, a => let n := t.toTable.J1 * t.toTable.J2 * ceilDiv t.toTable.A g; ⟨t, a, n, stage⟩ :: queriedFrom g stage ts (a + n)
theorem queriedOf_eq : queriedOf.V g stage ts = queriedFrom g stage ts 0 := by
  unfold queriedOf.V; generalize 0 = a
  induction ts generalizing a <;> simp_all [queriedFrom, Table.chunks.V]
theorem tables_from (a) : (queriedFrom g stage ts a).map (·.table) = ts := by induction ts generalizing a <;> simp [queriedFrom, *]
theorem tables_queriedOf : (queriedOf.V g stage ts).map (·.table) = ts := queriedOf_eq ▸ tables_from 0
theorem mem_from {a} (m : d ∈ queriedFrom g stage ts a) : d.stage = stage ∧ d.count = d.table.toTable.J1 * d.table.toTable.J2 * ceilDiv d.table.toTable.A g ∧
    a ≤ d.first ∧ d.first + d.count ≤ a + ((queriedFrom g stage ts a).map (·.count)).sum := by
  induction ts generalizing a with
  | nil => cases m
  | cons t ts ih => obtain rfl | m := List.mem_cons.1 m <;> simp [queriedFrom]; have := ih m; omega
theorem three_lt {a b c i j k : ℕ} (x : i < a) (y : j < b) (z : k < c) : c * (b * i + j) + k < a * b * c := by
  simpa only [mul_comm] using KL.Lot.pair_lt (KL.Lot.pair_lt x y) z
theorem sum_from (f : ℕ → F) (a) : ∑ x ∈ range ((queriedFrom g stage ts a).map (·.count)).sum, f (a + x) = ((queriedFrom g stage ts a).map fun d =>
    ∑ j1 ∈ range d.table.toTable.J1, ∑ j2 ∈ range d.table.toTable.J2, ∑ i ∈ range (ceilDiv d.table.toTable.A g), f (d.place g j1 j2 i)).sum := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => simp only [queriedFrom, List.map_cons, List.sum_cons, sum_range_add, ← ih, add_assoc, KL.sum_range_mul]; rfl
theorem exists_from {α} [Inhabited α] (v : Queried.V → ℕ → ℕ → ℕ → α) (a) : ∃ y : ℕ → α, ∀ d ∈ queriedFrom g stage ts a, d.All g fun j1 j2 i => y (d.place g j1 j2 i) = v d j1 j2 i := by
  induction ts generalizing a with
  | nil => exact ⟨default, List.forall_mem_nil _⟩
  | cons t ts ih =>
    let G := ceilDiv t.toTable.A g; let n := t.toTable.J1 * t.toTable.J2 * G
    obtain ⟨y, h⟩ := ih (a + n)
    refine ⟨fun x => if x < a + n then v ⟨t, a, n, stage⟩ ((x - a) / G / t.toTable.J2) ((x - a) / G % t.toTable.J2) ((x - a) % G) else y x,
      List.forall_mem_cons.2 ⟨fun j1 h1 j2 h2 i hi => ?_, fun d m j1 h1 j2 h2 i hi => ?_⟩⟩
    · simp only [Queried.V.place, Nat.add_lt_add_iff_left, Nat.add_sub_cancel_left, n, G, three_lt h1 h2 hi, if_true]
      simp only [mul_comm (ceilDiv ..), mul_comm t.toTable.J2 j1,
        KL.Lot.pair_div hi, KL.Lot.pair_div h2]
    · exact (if_neg ((mem_from m).2.2.1.trans (Nat.le_add_right ..)).not_gt).trans (h d m j1 h1 j2 h2 i hi)
namespace Of
variable {tables} (h : c.Of tables g stage)
include h
theorem mem (m : d ∈ c.queried) : d.table ∈ tables ∧ d.stage = stage ∧ d.count = d.table.toTable.J1 * d.table.toTable.J2 * ceilDiv d.table.toTable.A g ∧
    d.All g fun j1 j2 i => d.place g j1 j2 i < c.whole.J1 * c.whole.A := by
  obtain ⟨ts, sub, -, e⟩ := h.queried
  rw [h.places]; rw [e, queriedOf_eq] at m ⊢; have := mem_from m
  exact ⟨sub (tables_from (ts := ts) 0 ▸ List.mem_map_of_mem m), this.1, this.2.1, fun j1 h1 j2 h2 i hi => by have := three_lt h1 h2 hi; unfold Queried.V.place; omega⟩
theorem head : c.queried.head! ∈ c.queried := by
  obtain ⟨ts, -, n, e⟩ := h.queried; exact List.head!_mem_self fun z => n (by rw [← tables_queriedOf (ts := ts), ← e, z]; rfl)
/-- The copy's places are those of the picks, each once. -/
theorem adds (f : ℕ → F) : ∑ x ∈ range (c.whole.J1 * c.whole.A), f x = (c.queried.map fun d =>
    ∑ j1 ∈ range d.table.toTable.J1, ∑ j2 ∈ range d.table.toTable.J2, ∑ i ∈ range (ceilDiv d.table.toTable.A g), f (d.place g j1 j2 i)).sum := by
  obtain ⟨ts, -, -, e⟩ := h.queried; rw [h.places, e, queriedOf_eq, ← sum_from]; simp
theorem fill {α} [Inhabited α] (v : Queried.V → ℕ → ℕ → ℕ → α) : ∃ y : ℕ → α, ∀ d ∈ c.queried, d.All g fun j1 j2 i => y (d.place g j1 j2 i) = v d j1 j2 i := by
  obtain ⟨ts, -, -, e⟩ := h.queried; rw [e, queriedOf_eq]; exact exists_from ..
theorem onto {x} (lt : x < c.whole.J1 * c.whole.A) : ∃ d ∈ c.queried, ¬ d.All g fun j1 j2 i => d.place g j1 j2 i ≠ x := by
  by_contra! n
  have := Of.adds h fun y => if y = x then 1 else 0
  rw [List.sum_eq_zero (List.forall_mem_map.2 fun d m => sum_eq_zero fun j1 h1 => sum_eq_zero fun j2 h2 => sum_eq_zero fun i hi =>
    if_neg (n d m _ (mem_range.1 h1) _ (mem_range.1 h2) _ (mem_range.1 hi)))] at this
  simp [lt] at this
end Of
theorem exists_picks {tables} (h : c.Of tables q.g stage) (u) : ∃ y, c.Picks q u y :=
  let ⟨y, e⟩ := Of.fill h fun d j1 j2 i side => u side (d.table.slab.number j1 j2 (q.picked d.table side j1 j2 i))
  ⟨fun side x => y x side, fun d m side _ j1 h1 j2 h2 i hi => congrFun (e d m j1 h1 j2 h2 i hi) side⟩

theorem linear_atSpots (L : Layout) (β) (u : Row F) : Lin fun c : ℕ → F => L.atSpots g β c u := by unfold Layout.atSpots; linear
theorem offset_eq (t : Placed.V) (side chunk i) : Queries.offset.V q t side chunk i = q.layout.sides * t.slab.group q.g chunk i + side := rfl
/-- The weights that minusU adds. -/
def minus (q : Queries.V) (coin onPlace : ℕ → F) (d : Queried.V) (b : ℕ) : F := let t := d.table.toTable
  ∑ side ∈ range q.sides, ∑ j1 ∈ range t.J1, ∑ j2 ∈ range t.J2, ∑ i ∈ range (ceilDiv t.A q.g),
    -(if b = Queries.offset.V q d.table side (t.J2 * j1 + j2) i then 1 else 0) * coin side *
      onPlace (d.first + digits.V [(j1, t.J1), (j2, t.J2), (i, ceilDiv t.A q.g)])
theorem onU_minus (ok : q.Ok) (h : c.Of q.toFolded.tables q.g stage) {u y} (picks : c.Picks q u y) (coin onPlace : ℕ → F) :
    Queries.V.onU { q with onCopies := q.onCopies ++ c.queried.map (minus q coin onPlace) } u =
      q.onU u - ∑ side ∈ range q.sides, coin side * ∑ x ∈ range (c.whole.J1 * c.whole.A), onPlace x * y side x := by
  let φ := (linear_atSpots (g := q.g) q.layout q.digit u).mk'
  show φ _ = φ _ - _
  rw [show Queries.V.weights _ = q.weights + (c.queried.map (minus q coin onPlace)).sum from funext fun b => by
    simp [Queries.V.weights, Pi.list_sum_apply], map_add, sub_eq_add_neg, map_list_sum, List.map_map]
  simp only [mul_sum]
  rw [sum_comm, ← sum_neg_distrib, Of.adds h]
  refine congrArg _ (congrArg _ (List.map_congr_left fun d m => ?_))
  rw [Function.comp, show minus q coin onPlace d = ∑ side ∈ range q.sides, ∑ j1 ∈ range _, ∑ j2 ∈ range _, ∑ i ∈ range _, -(coin side * onPlace (d.place q.g j1 j2 i)) •
    fun b => if b = Queries.offset.V q d.table side (d.table.toTable.J2 * j1 + j2) i then (1 : F) else 0 from funext fun b => by
      simp only [minus, Finset.sum_apply, digits.V, List.foldl, mul_zero, zero_add, Queried.V.place, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
  simp only [map_sum, map_smul, ← sum_neg_distrib]
  rw [sum_comm]; refine sum_congr rfl fun j1 h1 => ?_
  rw [sum_comm]; refine sum_congr rfl fun j2 h2 => ?_
  rw [sum_comm]; refine sum_congr rfl fun i hi => sum_congr rfl fun side hs => ?_
  rw [mem_range] at *
  rw [picks d m side hs j1 h1 j2 h2 i hi, smul_eq_mul, neg_mul, mul_assoc]
  congr 3; exact (Layout.atSpots_one _ ok.lies.ok ok.g (List.mem_map_of_mem (Of.mem h m).1) h1 h2 hi hs u)

variable [Judge] {s : State}
theorem wp_onCopyRows (lambda : ArrV) : wp (onCopyRows.V c lambda) s fun y s' => s' = s ∧ ∀ row < Table.rows.V c.whole, y [row] = c.onRow lambda row := by
  refine wp_define fun y _ e => ⟨rfl, fun row lt => (e [row] (.cons lt .nil)).trans ?_⟩
  clear * - lt
  simp only [onFirst_cons, onNone_nil, Copy.V.onRow]
  cases k : c.source.filter _ with
  | none => simp [lt]
  | some t =>
    have w : t.width < c.whole.width := by simpa using (Option.filter_eq_some_iff.1 k).2
    simp only [Option.elim]
    rw [sum_congr rfl fun a _ => sum_congr rfl (g := fun b => if row / c.whole.width = a then if row % c.whole.width = b then lambda [t.width * a + b] else 0 else 0) fun b m => by
      simp only [← ite_and, ← KL.digit_eq (Nat.mod_lt row (by omega)) ((mem_range.1 m).trans w), Nat.div_add_mod, ite_mul, one_mul, zero_mul]]
    simp [ite_and]
theorem le_roundUp {a b : ℕ} (h : 0 < b) : a ≤ roundUp a b := by
  have := Nat.div_add_mod (a + b - 1) b; have := Nat.mod_lt (a + b - 1) h; rw [roundUp, ceilDiv, mul_comm]; omega
theorem le_foldl_max {a : ℕ} {l : List ℕ} (m : a ∈ l) (b) : a ≤ l.foldl max b := by
  rw [← List.foldr_reverse]; simpa only [max_comm] using List.le_max_of_le' b (List.mem_reverse.2 m) le_rfl
theorem wp_newCopy {name ts tables J1 pieces slots width source like} (forms) (sub : ts ⊆ tables)
    (own : ∀ t ∈ source, ts.map (·.toTable) = [t] ∧ t.hashed = false ∧ slots = t.slots ∧ t.width ≤ width ∧ (t.keepsChunks → J1 = t.J1))
    (runs : ∀ t ∈ source, 0 < J1 → J1 ∣ Table.chunks.V t)
    (hashed : source = none → forms = [] → J1 = 1 ∧ slots = pieces ∧ 4 ∣ width ∧ ∀ t ∈ ts, t.toTable.hashed ∧ (0 < pieces → Table.rows.V t.toTable ≤ pieces * width))
    (kind : (∀ t ∈ ts, t.toTable.coded = forms) ∧ if forms = [] then like = source else source = none ∧ J1 = 1 ∧ ∃ u ∈ like, u.align = 4 ∧ ∀ t ∈ ts,
      let t := t.toTable; t.hashed ∧ t.align = 4 ∧ t.slots = slots ∧ t.width = width ∧ t.rules = u.rules) :
    wp (newCopy.V name (queriedOf.V g stage ts) J1 pieces slots width source like) s fun c s' => (c.Of tables g stage ∧ c.queried.map (·.table) = ts ∧ c.source = source ∧ c.whole.slots = slots ∧ c.forms = forms) ∧
      s.count ≤ c.whole.id ∧ s' = { s with count := c.whole.id + 1 } := by
  unfold newCopy.V
  refine wp_bind (wp_require fun h => wp_bind (wp_fresh fun n le => wp_pure ?_))
  obtain ⟨a, b, ⟨k, rfl⟩, e, f, i⟩ := of_decide_eq_true h
  have p : 0 < pieces := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right e)
  have four {n} (h : 4 ∣ n) : roundUp n 4 = n := by unfold roundUp ceilDiv; omega
  rw [Nat.mul_div_cancel_left _ p] at i
  have J : 0 < J1 := Nat.pos_of_ne_zero (by rintro rfl; simp at b)
  have ne : ts ≠ [] := by rintro rfl; simp [queriedOf.V] at b
  have its d (m : d ∈ queriedOf.V g stage ts) : d.table ∈ ts := tables_queriedOf (ts := ts) ▸ List.mem_map_of_mem m
  have same : (queriedOf.V g stage ts).head?.elim [] (·.table.toTable.coded) = forms := by
    cases ts; exacts [absurd rfl ne, by rw [queriedOf_eq]; exact kind.1 _ (.head _)]
  refine ⟨⟨?_, tables_queriedOf, rfl, rfl, same⟩, le, rfl⟩
  have wide (z : forms ≠ []) : source = none ∧ J1 = 1 ∧ (if pieces > 1 then 4 else like.elim 4 (·.align)) = 4 ∧ ∀ t ∈ ts, let t := t.toTable
      t.hashed ∧ t.slots = pieces * k ∧ t.width = width ∧ t.rules = like.elim [] (·.rules) ∧ Table.rows.V t = roundUp (pieces * k * width) 4 := by
    obtain ⟨x, y, u, rfl, v, w⟩ := (if_neg z).mp kind.2
    exact ⟨x, y, by simp [v], fun t m => by simp [Table.rows.V, w t m]⟩
  refine ⟨⟨ts, sub, ne, rfl⟩, Nat.mul_div_cancel' a, ⟨J, b,
    Nat.pos_of_mul_pos_right e, Nat.pos_of_mul_pos_left e, f⟩, by simp, ⟨pieces, ⟨k, rfl⟩, rfl, ?_⟩, fun t m => ?_, ⟨rfl, (runs · · J)⟩, fun z => ?_,
    fun d m => ⟨(kind.1 _ (its d m)).trans same.symm, fun z => let ⟨x, _, y, w⟩ := wide (same ▸ z); ⟨x, by simpa only [Table.rows.V, y] using (w _ (its d m)).2⟩⟩⟩
  · by_cases one : pieces = 1; · simp [one, Table.rows.V]
    have i := i.resolve_left one
    simp [Table.rows.V, show 1 < pieces by omega, Nat.mul_div_cancel_left _ p, four i, mul_assoc, four (i.mul_left _)]
  · obtain rfl : source = some t := m
    obtain ⟨x, y⟩ := own t rfl
    obtain rfl := (if_pos (by_contra fun z => nomatch (wide z).1)).mp kind.2
    exact ⟨(List.map_map.symm.trans (congrArg _ tables_queriedOf)).trans x, by simpa using y⟩
  · obtain rfl : source = none := z
    by_cases bare : forms = []; swap
    · obtain ⟨-, x, y, w⟩ := wide bare; have n {P : Prop} e : P := (bare (same.symm.trans e)).elim
      exact ⟨x, n, rfl, y, n, n, fun d m => ⟨(w _ (its d m)).1, (w _ (its d m)).2.2.2.2.trans_le (by simp only [Table.rows.V, y, le_rfl])⟩⟩
    obtain ⟨w, x, y, z⟩ := hashed rfl bare
    obtain rfl := (if_pos bare).mp kind.2
    refine ⟨w, fun _ => rfl, rfl, by simp, by simp [x, p], fun _ => y, fun d m => ?_⟩
    simpa [Table.rows.V, x, four (y.mul_left _), p] using z d.table (tables_queriedOf (ts := ts) ▸ List.mem_map_of_mem m)
/-- The copies are new tables, and each table has its places in one. -/
structure NewCopies (tables : List Placed.V) (g stage low high : ℕ) (last : Bool) (all : List Copy.V) : Prop where
  each : ∀ c ∈ all, c.Of tables g stage ∧ low ≤ c.whole.id ∧ c.whole.id < high ∧ (last → c.source = none → c.whole.slots = 1 ∧ c.forms = [])
  apart : all.Pairwise (·.whole.id < ·.whole.id)
omit [Setting] [Judge] in
theorem kinds_perm {α κ} [BEq κ] [LawfulBEq κ] (k : α → κ) : (l : List α) → (∀ a ∈ l.eraseDupsBy (k · == k ·), a ∈ l) ∧
    ((l.eraseDupsBy (k · == k ·)).flatMap fun a => l.filter (k a == k ·)).Perm l
  | [] => ⟨nofun, .nil⟩
  | a :: l => by
    obtain ⟨sub, ih⟩ := kinds_perm k (l.filter fun b => (k b == k a) = false)
    rw [List.eraseDupsBy_cons, List.flatMap_cons]
    refine ⟨List.forall_mem_cons.2 ⟨.head _, fun b m => .tail _ (List.mem_of_mem_filter (sub b m))⟩, .trans (.append_left _ ?_) (List.filter_append_perm (k a == k ·) _)⟩
    rw [List.flatMap_congr (g := fun b => (l.filter fun b => (k b == k a) = false).filter (k b == k ·)) fun b m => ?_]
    · refine ih.trans (.of_eq ?_); simp only [List.filter_cons, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false]
      exact List.filter_congr fun b _ => by rw [BEq.comm (a := k a)]; cases k b == k a <;> rfl
    · have : k b ≠ k a := by simpa using (List.mem_filter.1 (sub b m)).2
      rw [List.filter_cons_of_neg (by simpa), List.filter_filter]
      exact List.filter_congr fun x _ => by by_cases e : k b = k x <;> simp_all
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)
theorem wp_copiesOf {tables widest last} (plain : ∀ t ∈ tables, t.toTable.coded ≠ [] → t.toTable.hashed ∧ t.toTable.align = 4) : wp (copiesOf.V tables g stage widest last) s fun all s' =>
    ∃ n, s.count ≤ n ∧ s' = { s with count := n } ∧ NewCopies tables g stage s.count n last all ∧
      (all.flatMap (·.queried.map (·.table))).Perm tables := by
  have more {n last all c} (h : NewCopies tables g stage s.count n last all) (le : s.count ≤ n) (o : c.Of tables g stage) (new : n ≤ c.whole.id)
      (l : last → c.source = none → c.whole.slots = 1 ∧ c.forms = []) : NewCopies tables g stage s.count (c.whole.id + 1) last (all ++ [c]) :=
    ⟨List.forall_mem_append.2 ⟨fun x m => (h.1 x m).imp_right (·.imp_right (·.imp_left (by omega))), by simpa using ⟨o, by omega, l⟩⟩,
      List.pairwise_append.2 ⟨h.2, by simp, by simpa using fun x m => (h.1 x m).2.2.1.trans_le new⟩⟩
  unfold copiesOf.V
  simp only [List.partition_eq_filter_filter]
  refine wp_bind (wp_require fun early => ?_)
  wp_steps
  refine wp_mono (wp_mapM (fun done all s' => ∃ n, s.count ≤ n ∧ s' = { s with count := n } ∧ NewCopies tables g stage s.count n last all ∧
    all.flatMap (·.queried.map (·.table)) = done) ⟨_, le_rfl, rfl, ⟨List.forall_mem_nil _, .nil⟩, rfl⟩ ?_) ?_
  · rintro _ t rest all _ e ⟨n, le, rfl, h, rfl⟩
    have m := List.mem_filter.1 (e ▸ (by simp : t ∈ _ ++ t :: rest))
    refine wp_mono (wp_newCopy (tables := tables) [] (by simp [m]) ?_ ?_ nofun ⟨by simpa using by_contra fun z => by simp [(plain t m.1 z).1] at m, rfl⟩) fun c _ ⟨⟨o, x, y, _⟩, new, z⟩ =>
      ⟨_, by dsimp only at new; omega, z, more h le o new (by simp [y]), by simp [x]⟩
    swap
    · rintro _ ⟨⟩; split; · exact fun _ => Dvd.intro _ rfl
      cases z : List.argmin (β := ℚ) _ _ with
      | none => exact (absurd · (lt_irrefl 0))
      | some k => exact fun _ => Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.mem_filter.1 (List.argmin_mem z)).2)
    rintro _ ⟨⟩
    refine ⟨rfl, by simpa using m.2, rfl, ?_, fun k => if_pos k⟩
    split; exacts [le_rfl, le_roundUp (Nat.div_pos (Nat.gcd_le_right _ four_pos) (Nat.gcd_pos_of_pos_right _ four_pos))]
  rintro all _ ⟨n, le, rfl, h, e⟩
  generalize hc : List.filter (not ∘ _) (tables.filter _) = coded at early ⊢
  have its t (m : t ∈ coded) : t ∈ tables ∧ t.toTable.coded ≠ [] := by subst hc; simp at m; tauto
  let kind (t : Placed.V) := (t.toTable.slots, t.toTable.width, t.toTable.rules, t.toTable.coded)
  obtain ⟨sub, kinds⟩ := kinds_perm kind coded
  refine wp_then (wp_mapM (fun done l s' => ∃ n, s.count ≤ n ∧ s' = { s with count := n } ∧ NewCopies tables g stage s.count n last (all ++ l) ∧
    l.flatMap (·.queried.map (·.table)) = done.flatMap fun a => coded.filter (kind a == kind ·)) ⟨_, le, rfl, by simpa using h, rfl⟩ ?_) ?_
  · rintro _ t rest l _ e ⟨n, le, rfl, h, d⟩
    have m := sub t (by erw [e]; simp)
    have like u (a : u ∈ coded.filter (kind t == kind ·)) := And.intro (its u (List.mem_filter.1 a).1) (by simpa [kind] using (List.mem_filter.1 a).2)
    refine wp_mono (wp_newCopy (tables := tables) t.toTable.coded (fun u a => (like u a).1.1) nofun nofun (fun _ z => absurd z (its t m).2)
      ⟨fun u a => (like u a).2.2.2.2.symm, (if_neg (its t m).2).mpr ⟨rfl, rfl, _, rfl, (plain t (its t m).1 (its t m).2).2, fun u a => by
        have := like u a; simp [this.2, plain u this.1.1 this.1.2]⟩⟩) fun c _ ⟨⟨o, x, _⟩, new, z⟩ => ⟨_, by dsimp only at new; omega, z,
      List.append_assoc .. ▸ more h le o new fun l => by simp [l, List.ne_nil_of_mem m] at early, by simp [x, d]; rfl⟩
  clear le h; rintro l _ ⟨n, le, rfl, h, d⟩
  have P : ((all ++ l).flatMap (·.queried.map (·.table)) ++ (tables.filter (·.toTable.hashed)).filter (·.toTable.coded.isEmpty)).Perm tables := by
    rw [List.flatMap_append, e, d, List.append_assoc]
    exact (((kinds.append_right _).trans (hc ▸ List.perm_append_comm.trans (List.filter_append_perm ..))).append_left _).trans
      (List.perm_append_comm.trans (List.filter_append_perm ..))
  refine wp_ite (fun z => wp_pure ⟨n, le, rfl, h, by simpa only [List.isEmpty_iff.1 z, List.append_nil] using P⟩) fun _ => wp_then
    (wp_newCopy (tables := tables) [] (fun _ m => List.mem_of_mem_filter (List.mem_of_mem_filter m)) (by simp) (by simp) (fun _ _ => ⟨rfl, rfl, Dvd.intro_left _ rfl,
      fun t m => ⟨(List.mem_filter.1 (List.mem_of_mem_filter m)).2, fun p => ?_⟩⟩) ⟨fun _ m => by simpa using (List.mem_filter.1 m).2, rfl⟩)
    fun c _ ⟨⟨o, x, _, y⟩, new, z⟩ => wp_pure ⟨_, by dsimp only at new; omega, z, more h le o new fun l _ => ⟨y.1.trans (if_pos l), y.2⟩,
      by rwa [List.flatMap_append, List.flatMap_singleton, x]⟩
  refine le_trans ((le_foldl_max (List.mem_map_of_mem (f := (Table.rows.V ·.toTable)) m) 0).trans (le_roundUp p)) ?_
  rw [roundUp, mul_comm]; exact Nat.mul_le_mul_left _ (le_roundUp four_pos)
end Readable.Direct
