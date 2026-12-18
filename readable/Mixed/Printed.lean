-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The fingerprint of a stage, for copies whose sources needn't be tables of the last stage. -/
import Direct.StageBegin
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable
open KL Finset Direct Stand
variable [Setting] [Unclassed] {γ : Direct.Ghost} {w : Direct.All} {r : Direct.F} {θ η ref : Tabs Direct.F} {Ω : Hashes} {f : Fingerprint.V} {y : Copy.V} {z : Queries.V} {stage : ℕ}
  {q : QueryState.V} {d : Queried.V} {t : Printed.V} {hashed : List Hashed} {plainly strict : Prop}
local notation "c" => Setting.parameters.cards
def Queries.V.Picks (q : Queries.V) (t : Placed.V) : Prop := ∃ M ∈ q.picks.lookup t.toTable.id, let x := t.toTable; let G := ceilDiv x.A q.g
  M.shape = [q.sides * (x.J1 * x.J2 * G), q.sides * (x.J1 * x.A * x.J2)] ∧ ∀ side < q.sides, ∀ j1 < x.J1, ∀ j2 < x.J2, ∀ i < G, ∀ p,
    M [x.J1 * x.J2 * G * side + (G * (x.J2 * j1 + j2) + i), p] = if p = x.J2 * (x.A * (x.J1 * side + j1) + q.picked t side j1 j2 i) + j2 then 1 else 0
/-- What the fingerprint needs of a copy of hashed tables. -/
structure Copy.V.Prints (y : Copy.V) (z : Queries.V) (stage : ℕ) (strict : Prop := True) : Prop where
  queried : ∃ ts ≠ [], y.queried = queriedOf.V z.g stage ts
  (places : y.whole.J1 * y.whole.A = (y.queried.map (·.count)).sum) (pos : 0 < y.whole.A ∧ 0 < y.whole.align) (one : y.whole.J2 = 1)
  (bits : ∀ θ n, y.pieces.Clean θ → (y.whole.slab n).Bits c θ) (clean : y.forms ≠ [] → ∀ θ, y.pieces.Clean θ → y.whole.Clean θ) (zeros : y.whole.zeros = 0)
  each : ∀ d ∈ y.queried, let t := d.table.toTable; (strict → t.hashed) ∧ t.Plain ∧ z.Picks d.table ∧ t.coded = y.forms ∧ (y.forms ≠ [] → t.slots = y.whole.slots ∧
    t.width = y.whole.width ∧ t.rules = y.whole.rules ∧ Table.rows.V t = Table.rows.V y.whole)
theorem Copy.V.Of.prints (ok : z.Ok) (of : y.Of z.toFolded.tables z.g stage) (none : y.source = none) (plain : ∀ d ∈ y.queried, d.table.toTable.Plain) :
    y.Prints z stage strict := ⟨let ⟨ts, _, a, b⟩ := of.queried; ⟨ts, a, b⟩, of.places, ⟨of.pos.2.1, of.pos.2.2.2.2⟩, of.whole.1, fun _ _ h => bits_whole of h,
  fun e _ => (of.clean_whole e).1, (of.hashed none).2.2.1, fun d m => ⟨fun _ => ((of.hashed none).2.2.2.2.2.2 d m).1, plain d m, ok.picks _ (Of.mem of m).1,
    (of.coded d m).imp_right fun a e => (a e).2⟩⟩
namespace Copy.V.Prints
variable (h : y.Prints z stage strict)
include h
theorem mem (m : d ∈ y.queried) : d.stage = stage ∧ d.count = d.table.toTable.J1 * d.table.toTable.J2 * ceilDiv d.table.toTable.A z.g ∧
    d.All z.g fun j1 j2 i => d.place z.g j1 j2 i < y.whole.J1 * y.whole.A := by
  obtain ⟨ts, -, e⟩ := h.queried
  rw [h.places]; rw [e, queriedOf_eq] at m ⊢; have := mem_from m
  exact ⟨this.1, this.2.1, fun j1 h1 j2 h2 i hi => by have := three_lt h1 h2 hi; unfold Queried.V.place; omega⟩
theorem head : y.queried.head! ∈ y.queried := by
  obtain ⟨ts, n, e⟩ := h.queried; exact List.head!_mem_self fun u => n (by rw [← tables_queriedOf (ts := ts), ← e, u]; rfl)
theorem onto {x} (lt : x < y.whole.J1 * y.whole.A) : ∃ d ∈ y.queried, ¬ d.All z.g fun j1 j2 i => d.place z.g j1 j2 i ≠ x := by
  by_contra! n
  obtain ⟨ts, -, e⟩ := h.queried
  have := sum_from (g := z.g) (stage := stage) (ts := ts) (fun y => if y = x then 1 else 0) 0
  rw [← queriedOf_eq, ← e, ← h.places, List.sum_eq_zero (List.forall_mem_map.2 fun d m => sum_eq_zero fun j1 h1 => sum_eq_zero fun j2 h2 =>
    sum_eq_zero fun i hi => if_neg (n d m _ (mem_range.1 h1) _ (mem_range.1 h2) _ (mem_range.1 hi)))] at this
  simp [lt] at this
theorem forms (e : t.queried = y.queried.map fun d => (d, q.picksOf d)) : t.forms = y.forms := by
  have := List.ne_nil_of_mem h.head; unfold Printed.V.forms Copy.V.forms; rw [e]; cases u : y.queried <;> simp_all
/-- η has the copy's forms. -/
theorem is (none : y.source = none) (refs : ∀ d ∈ y.queried, let t := d.table.toTable; t.Refers Ω ref ∧ (Table.asHashed.V t).rows ≤ Table.rows.V y.whole)
    (ok : z.Ok) (clean : y.pieces.Clean θ) (sees : ∀ card < c, ∀ j1 < y.whole.J1, ∀ a < y.whole.A, ∀ row < Table.rows.V y.whole, ∀ lane < 32,
      y.whole.slab.entry η card j1 a 0 row lane = formsAt y.forms y.whole.slots y.whole.width (y.whole.slab.entry θ card j1 a 0 · lane) row)
    (g : PrintingCoded y z η Ω) (sure : strict := by trivial) : y.Is z θ ref := fun d m j1 h1 j2 h2 i hi card hc row hr lane hl => by
  obtain ⟨hashed, plain, -, same, like⟩ := h.each d m
  have : ref d.table.toTable.id = _ := (if_pos (hashed sure)).mp (refs d m).1
  have lt := (h.mem m).2.2 j1 h1 j2 h2 i hi
  replace g r hr := (sees _ hc _ (Nat.div_lt_of_lt_mul (mul_comm y.whole.J1 _ ▸ lt)) _ (Nat.mod_lt _ h.pos.1) r hr _ hl).symm.trans
    (g d m j1 h1 j2 h2 i hi card hc lane hl r hr)
  simp only [Copy.V.source', Copy.V.row, none, Option.filter_none, Option.elim, ← ok.lies.half]
  rw [Slab.entry.eq_1 d.table.slab, show ref d.table.slab.id = _ from this]
  by_cases e : y.forms = []
  · rw [under_plain (same.trans e)]; simpa only [formsAt, e, if_true, Hashes.column, hashed_rows (same.trans e)] using! g row hr
  obtain ⟨a, b, r, rows⟩ := like e
  have k := h.clean e _ clean _ (Nat.div_lt_of_lt_mul (mul_comm y.whole.J1 _ ▸ lt)) 0 (h.one ▸ one_pos) _ (Nat.mod_lt (d.place z.g j1 j2 i) h.pos.1) _ hc _ hl
  rw [← same, ← a, ← b, ← rows] at g; rw [h.zeros, ← a, ← b, ← r, ← rows] at k
  exact (under_at plain (rows ▸ (refs d m).2) hc h1 (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) hi _).1 h2 hl (fun _ => k) g row
    (rows ▸ hr)).trans (if_pos (rows ▸ hr)).symm
variable (formed : f.Formed hashed plainly) (m : t ∈ f.tables) (is : t.toTable = y.whole ∧ t.queried = y.queried.map fun d => (d, q.picksOf d))
  (ok : z.Ok) (at' : q.queries[stage]! = z)
include formed m is ok at'
theorem target {d} (hd : d ∈ y.queried) : d.All z.g fun j1 j2 n => ∀ card < c, let u := d.table.toTable
    let a := z.picked d.table (card / (c / z.sides)) j1 j2 n; let x := d.place z.g j1 j2 n
    (2 ∣ (Table.asHashed.V u).rows ∧ a < u.A) ∧ ∀ k, t.target Ω card (x / y.whole.A) (x % y.whole.A) 0 k = Ω.pair (Table.asHashed.V u) card j1 a j2 k := by
  intro j1 h1 j2 h2 n hn card h0 u a x
  have mem : (d, q.picksOf d) ∈ t.queried := is.2 ▸ List.mem_map_of_mem (f := fun d => (d, q.picksOf d)) hd
  have some : ¬t.queried.isEmpty := by rw [List.isEmpty_iff]; exact List.ne_nil_of_mem mem
  have lt : a < u.A := (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) hn _).1
  refine ⟨⟨(((if_neg some).mp (formed.held t m).2).2 _ mem).2.1, lt⟩, fun k => ?_⟩
  obtain ⟨st, count, -⟩ := h.mem hd
  obtain ⟨M, found, shape, hot⟩ := (h.each d hd).2.2.1
  obtain ⟨ts, -, e⟩ := h.queried
  have three := three_lt h1 h2 hn
  rw [e, queriedOf_eq] at hd
  rw [Printed.V.target, if_neg some, is.2, is.1, Nat.div_add_mod, List.map_map, e, queriedOf_eq]
  refine (one_from _ (count ▸ three) hd).trans ?_
  have side : card / (c / z.sides) < z.sides := Nat.div_lt_of_lt_mul (by
    rw [ok.lies.half, mul_comm, show z.sides * z.layout.half = c from ok.lies.cards]; exact h0)
  have pick : q.picksOf d = M := by rw [QueryState.V.picksOf, st, at', found]; rfl
  delta digits.V
  simp only [pick, shape, count, List.getElem!_cons_zero, Nat.mul_div_cancel _ (Nat.zero_lt_of_lt three), parities, hot _ side _ h1 _ h2 _ hn,
    List.foldl_cons, List.foldl_nil, mul_zero, zero_add]
  have apart {N v w v' w' : ℕ} (p : w < N) (p' : w' < N) (e : N * v + w = N * v' + w') : v = v' ∧ w = w' := by
    obtain rfl : w = w' := by simpa [Nat.mod_eq_of_lt p, Nat.mod_eq_of_lt p'] using congrArg (· % N) e
    exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt p) (Nat.add_right_cancel e), rfl⟩
  rw [sum_eq_single_of_mem j1 (mem_range.2 h1) fun _ _ ne => sum_eq_zero fun _ p => sum_eq_zero fun _ p' => by
      rw [if_neg fun e => ne (Nat.add_left_cancel (apart (mem_range.1 p) lt (apart (mem_range.1 p') h2 e).1).1)]; simp,
    sum_eq_single_of_mem a (mem_range.2 lt) fun _ p ne => sum_eq_zero fun _ p' => by
      rw [if_neg fun e => ne (apart (mem_range.1 p) lt (apart (mem_range.1 p') h2 e).1).2]; simp,
    sum_eq_single_of_mem j2 (mem_range.2 h2) fun _ p ne => by rw [if_neg fun e => ne (apart (mem_range.1 p) h2 e).2]; simp,
    if_pos rfl, least_one, Int.cast_one, one_mul]
theorem printing (bits : t.slab.Bits c θ) (k : t.Agrees Ω θ) : PrintingCoded y z θ Ω := by
  intro d hd j1 h1 j2 h2 n hn card h0 lane h5 x row h4
  obtain ⟨⟨even, lt⟩, target⟩ := h.target (Ω := Ω) formed m is ok at' hd j1 h1 j2 h2 n hn card h0
  have inside := (h.mem hd).2.2 j1 h1 j2 h2 n hn
  have a := Nat.div_lt_of_lt_mul (mul_comm y.whole.J1 _ ▸ inside); have b := Nat.mod_lt x h.pos.1
  have one : 0 < y.whole.J2 := h.one ▸ one_pos
  have two := (formed.held t m).1
  unfold Printed.V.Agrees Printed.V.slab at *; rw [is.1] at k bits two
  exact (column_bits two (bits _ h0 _ a _ b _ one) (fun n p => (k _ h0 _ a _ b _ one n p).trans (target n)) _ h4 _ h5).trans
    (column_pair even h0 h1 lt h2 h5 row).symm
theorem agrees (low : ∀ d ∈ y.queried, Ω.Low (Table.asHashed.V d.table.toTable)) (g : PrintingCoded y z θ Ω) : t.Agrees Ω θ := by
  unfold Printed.V.Agrees Printed.V.slab; rw [is.1]
  intro card h0 v (hv : v < y.whole.J1) a (ha : a < y.whole.A) w (hw : w < y.whole.J2) k hk
  obtain rfl : w = 0 := by have := h.one; omega
  obtain ⟨d, hd, no⟩ := h.onto (x := y.whole.A * v + a) (by nlinarith)
  simp only [Queried.V.All, not_forall, not_not] at no
  obtain ⟨j1, h1, j2, h2, n, hn, e⟩ := no
  obtain ⟨⟨even, lt⟩, target⟩ := h.target (Ω := Ω) formed m is ok at' hd j1 h1 j2 h2 n hn card h0
  replace g := g d hd j1 h1 j2 h2 n hn card h0
  simp only [e, Nat.mul_add_div h.pos.1, Nat.div_eq_of_lt ha, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, add_zero] at target g
  exact (column_spell ((low d hd).pair h0 h1 lt h2) (fun row h4 _ h5 => (g _ h5 _ h4).trans (column_pair even h0 h1 lt h2 h5 row)) k hk).trans (target k).symm
end Copy.V.Prints
namespace Direct
/-- Forms have room, and are what is shown. -/
theorem codes_of {tables : List Placed.V} {copies : List Copy.V} {q l} (of : f.Of q (printedOf tables copies)) (formed : f.Formed l False)
    (apart : (tables.map (·.toTable.id)).Nodup) (plain : ∀ t ∈ tables, t.toTable.Plain) (same : ∀ y ∈ copies, y.pieces.id = y.whole.id)
    (O : ∀ y ∈ copies, y.source = none → y.Prints z stage strict) :
    f.Roomy ∧ ∀ θ, f.Codes θ (f.shown θ) := by
  refine ⟨fun u v n => ⟨(formed.held u v).1, ?_⟩, Fingerprint.V.codes_shown ?_⟩; swap
  · have := congrArg (List.map (·.1.id)) of; simp only [List.map_map, Function.comp_def] at this
    exact this ▸ printed_once apart same
  obtain ⟨x, k, e, e'⟩ := (of.mem fun a b => ∃ z ∈ printedOf tables copies, a = z.1 ∧ b = z.2.map fun d => (d, q.picksOf d)).2 (fun z k => ⟨z, k, rfl, rfl⟩) u v
  have held := (formed.held u v).2
  obtain ⟨t, a, ⟨-, -, rfl⟩ | ⟨y, b, -, none, rfl⟩⟩ := of_printed k
  · obtain ⟨_, _, _⟩ := u; cases e; cases e'
    exact ⟨le_roundUp (plain t a).align, ((le_roundUp four_pos).trans_eq (coded_rows n).symm).trans held.2.2⟩
  replace O := O y b none; obtain ⟨-, -, -, p, s⟩ := O.each _ O.head
  have mem : (_, q.picksOf _) ∈ u.queried := e' ▸ List.mem_map_of_mem (f := fun d => (d, q.picksOf d)) O.head
  replace held := (((if_neg (by simp [List.ne_nil_of_mem mem])).mp held).2 _ mem).2.2.1
  rw [O.forms e'] at n ⊢; rw [coded_rows (p ▸ n), p, (s n).1] at held
  obtain ⟨_, _, _⟩ := u; cases e; exact ⟨le_roundUp O.pos.2, (le_roundUp four_pos).trans held⟩
theorem bits_of {tables : List Placed.V} {copies : List Copy.V} {q η} (of : f.Of q (printedOf tables copies)) (codes : f.Codes θ η)
    (clean : ∀ t ∈ tables, t.toTable.Plain ∧ t.toTable.Clean θ) 
    (O : ∀ y ∈ copies, y.source = none → y.Prints z stage strict ∧ y.pieces.Clean θ) (u) (v : u ∈ f.tables) : u.slab.Bits c η := fun _ h0 _ h1 _ h2 _ h3 _ h4 _ h5 => by
  rw [codes u v _ h0 _ h1 _ h2 _ h3 _ h4 _ h5, code_eq]
  obtain ⟨x, k, e, e'⟩ := (of.mem fun a b => ∃ z ∈ printedOf tables copies, a = z.1 ∧ b = z.2.map fun d => (d, q.picksOf d)).2
    (fun z k => ⟨z, k, rfl, rfl⟩) u v
  obtain ⟨t, a, ⟨-, -, rfl⟩ | ⟨y, b, -, none, rfl⟩⟩ := of_printed k
  · obtain ⟨_, _, _⟩ := u; cases e; cases e'; exact forms_bit (clean t a).1 ((clean t a).2 _ h1 _ h3 _ h2 _ h0 _ h5) _ h4
  obtain ⟨O, pieces⟩ := O y b none; rw [O.forms e']; obtain ⟨_, _, _⟩ := u; cases e
  by_cases n : y.forms = []; · rw [formsAt, if_pos n]; exact O.bits _ _ pieces _ h0 _ h1 _ h2 _ h3 _ h4 _ h5
  obtain ⟨-, P, -, p, q⟩ := O.each _ O.head; obtain ⟨q₁, q₂, q₃, q₄⟩ := q n
  have k := O.clean n _ pieces _ h1 _ h3 _ h2 _ h0 _ h5
  rw [O.zeros, ← (P.coded (p ▸ n)).2.2.1, ← q₁, ← q₂, ← q₃, ← q₄] at k
  have := forms_bit P k _ (h4.trans_eq q₄.symm); rwa [p, q₁, q₂] at this
theorem wp_print (h : γ.Fine w) {tables : List Placed.V} {copies : List Copy.V} (θ ref) (apart : (tables.map (·.toTable.id)).Nodup)
    (plain : ∀ t ∈ tables, t.toTable.Plain ∧ 0 < t.slab.J1 * t.slab.A * t.slab.J2 * t.slab.rows ∧ clip (t.slab.shape c) (θ t.slab.id) = θ t.slab.id)
    (same : ∀ y ∈ copies, y.pieces.id = y.whole.id) (once : (copies.map (·.whole.id)).Nodup)
    (of : ∀ y ∈ copies, y.source = none → 0 < w.2.d.queries.size ∧ y.Prints w.last (w.2.d.queries.size - 1) ∧ y.pieces ∈ tables.map (·.toTable) ∧
      ∀ d ∈ y.queried, d.table.toTable.Refers γ.Ω ref) :
    wp (StateT.lift (drawFingerprint.V tables copies)) w fun x w' => ∃ s, w' = w.withO w.2.o s ∧ γ.Step w r γ w' r ∧
      (∀ f ∈ x, ∀ y ∈ f.tables, ∃ t ∈ tables, t.toTable.id = y.toTable.id) ∧
      WillShow x θ γ.Ω w.2.b ((∀ t ∈ tables, t.toTable.Clean θ) → Shown tables copies w.last γ.Ω θ ref) ∧
      ∀ t ∈ tables, t.toTable.hashed → (∀ y ∈ copies, y.whole.id ≠ t.toTable.id) → Table.asHashed.V t.toTable ∈ w.2.b.hashed := by
  refine wp_lift (wp_mono (wp_drawFingerprintCoded False.elim γ.Ω (toShow w.2.d (printedOf tables copies) θ)) fun x _ ⟨⟨u, v, e⟩, empty, all⟩ => ?_)
  have codes f m := codes_of (all f m).1 (all f m).2.1 apart (fun t m => (plain t m).1) same fun y m n => (of y m n).2.1
  have find z (m : z ∈ printedOf tables copies) : ∃ f ∈ x, ∃ t ∈ f.tables, t.toTable = z.1 ∧ t.queried = z.2.map fun d => (d, w.2.d.picksOf d) := by
    rcases x with _ | f; · cases empty rfl ▸ m
    exact ⟨f, rfl, ((all f rfl).1.mem fun a b => ∃ t ∈ f.tables, t.toTable = a ∧ t.queried = b).1 (fun t m => ⟨t, m, rfl, rfl⟩) z m⟩
  refine e ▸ ⟨_, rfl, (add_zero r ▸ h.gains ((Gains.refl h.low.o.state.1).to_at u v) r :), fun f m => ((all f m).1.mem fun a _ => ∃ t ∈ tables, t.toTable.id = a.id).2 fun z m => ?_,
    ⟨fun f m => ⟨⟨(all f m).2.1, toShow_eq (all f m).1 ▸ (all f m).2.2 strictly⟩, (codes f m).1, (codes f m).2 θ⟩, fun agree clean => ?_⟩, fun t m hashed own => ?_⟩
  · obtain ⟨t, a, ⟨-, -, rfl⟩ | ⟨y, b, e, -, rfl⟩⟩ := of_printed m
    exacts [⟨t, a, rfl⟩, ⟨t, a, e.symm.trans (same y b)⟩]
  · have pieces y (m : y ∈ copies) n : y.pieces.Clean θ := let ⟨t, a, e⟩ := List.mem_map.1 (of y m n).2.2.1; e ▸ clean t a
    have bits f m := bits_of (all f m).1 ((codes f m).2 θ) (fun t m => ⟨(plain t m).1, clean t m⟩)
      fun y m n => ⟨(of y m n).2.1, pieces y m n⟩
    replace agree f m := agree f m (List.forall_mem_map.2 (bits f m))
    refine ⟨fun t m hashed own => ?_, fun y m none => ?_⟩
    · obtain ⟨f, a, ⟨_, _, _⟩, b, rfl, rfl⟩ := find _ (printed_own m hashed fun y m => same y m ▸ own y m)
      refine refers_of hashed h.low.o.state.2.1 (plain t m).2.1 (plain t m).2.2 fun _ h0 _ h1 _ h2 _ h3 _ h4 _ h5 => under_at (plain t m).1
        ((all f a).2.1.held _ b).2.2.2 h0 h1 h2 h3 h5 (fun n => ((plain t m).1.coded n).2.2.1 ▸ clean t m _ h1 _ h3 _ h2 _ h0 _ h5) (fun r k => ?_) _ h4
      exact (((codes f a).2 θ _ b _ h0 _ h1 _ h2 _ h3 _ k _ h5).trans (code_eq _)).symm.trans (agrees_ownCoded (all f a).2.1 b rfl (bits f a _ b) (agree f a _ b) _ h0 _ h1 _ h2 _ h3 _ k _ h5)
    · obtain ⟨f, a, t, b, e⟩ := find _ (printed_copy m (List.map_congr_left same ▸ once) (of y m none).2.2.1 none)
      obtain ⟨pos, P, -, refs⟩ := of y m none
      refine P.is none (fun d k => ⟨refs d k, ?_⟩) (h.last pos) (pieces y m none)
        (fun _ h0 _ h1 _ h2 _ h4 _ h5 => ?_) (P.printing (all f a).2.1 b e (h.last pos) rfl (bits f a _ b) (agree f a _ b))
      · have mem : (d, w.2.d.picksOf d) ∈ t.queried := e.2 ▸ List.mem_map_of_mem (f := fun d => (d, w.2.d.picksOf d)) k
        exact (((if_neg (by simp [List.ne_nil_of_mem mem])).mp ((all f a).2.1.held t b).2).2 _ mem).2.2.1.trans_eq (congrArg Table.rows.V e.1)
      · rw [← P.forms e.2]; obtain ⟨_, _, _⟩ := t; cases e.1
        exact ((codes f a).2 θ _ b _ h0 _ h1 _ h2 _ (P.one ▸ one_pos :) _ h4 _ h5).trans (code_eq _)
  · obtain ⟨f, a, ⟨_, _, _⟩, b, rfl, rfl⟩ := find _ (printed_own m hashed fun y m => same y m ▸ own y m)
    exact ((all f a).2.1.held _ b).2.1
end Direct
end Readable
