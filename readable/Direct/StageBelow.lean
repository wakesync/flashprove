-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps of the layers I and B as steps of S. -/
import Direct.StagesLift
import Direct.BinaryClaim
import Direct.Decode
import Direct.IndexSigns
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset Stand
variable [Setting] {β : Type} {γ : Ghost} {w : All} {r : F} {P : Prop} {θ ref : Tabs F} {Ω : Hashes} {b : Binary.V} {f g : Fingerprint.V}
local notation "c" => cardCount
def All.withB (w : All) (b : Binary.V) (o : Oracles.V) (s : State) : All := (w.1, b, w.2.d, w.2.i, o, s)
def All.withI (w : All) (i : IndexState.V) : All := (w.1, w.2.b, w.2.d, i, w.2.o, w.2.s)
theorem Ghost.Holds.squares (h : γ.Holds w r) (some : w.2.i.signs.isSome) : SquareToOne c (w.2.signs γ.μ) := h.1.2.1 some
theorem Low.Fine.even {u : Low} {μ μ'} (h : u.Fine μ Ω) (same : ∀ k, Even k → μ' k = μ k) : u.Fine μ' Ω ∧ u.signs μ' = u.signs μ :=
  ⟨⟨(stable h.o h.o.state.1 rfl le_rfl fun k e _ => same k e).1, h.i, h.d, h.b⟩, (IndexState.V.stable h.i.1 fun k e m => ⟨m, same k e⟩).2.1⟩
/-- Only what was laid and drawn since differs. -/
def _root_.Readable.Fingerprint.V.Like (f g : Fingerprint.V) : Prop := g.tables = f.tables ∧ g.polynomials = f.polynomials
theorem Stand.WillShow.like {x y} (h : WillShow x θ Ω b P) (e : Option.Rel (·.Like ·) x y) : WillShow y θ Ω b P := by
  obtain @⟨⟨⟩, ⟨⟩, rfl, rfl⟩ | _ := e; swap; · exact h
  simp only [WillShow, Option.mem_def, Option.some.injEq, forall_eq'] at h ⊢
  exact ⟨⟨⟨{ h.1.1.1 with sized := { h.1.1.1.sized with } }, h.1.1.2⟩, h.1.2⟩, h.2⟩
/-- η has the copy's forms. -/
theorem is_of_printing {y : Copy.V} {z : Queries.V} {stage η} (ok : z.Ok) (of : y.Of z.toFolded.tables z.g stage) (none : y.source = none)
    (refs : ∀ d ∈ y.queried, let t := d.table.toTable; t.Refers Ω ref ∧ (y.forms ≠ [] → t.Plain ∧ (Table.asHashed.V t).rows ≤ Table.rows.V y.whole))
    (clean : y.forms ≠ [] → y.pieces.Clean θ) (sees : ∀ card < c, ∀ j1 < y.whole.J1, ∀ a < y.whole.A, ∀ row < Table.rows.V y.whole, ∀ lane < 32, y.whole.slab.entry η card j1 a 0 row lane =
      formsAt y.forms y.whole.slots y.whole.width (y.whole.slab.entry θ card j1 a 0 · lane) row)
    (h : PrintingCoded y z η Ω) : y.Is z θ ref := fun d m j1 h1 j2 h2 i hi card hc row hr lane hl => by
  have : ref d.table.toTable.id = _ := (if_pos ((of.hashed none).2.2.2.2.2.2 d m).1).mp (refs d m).1
  have lt := (Of.mem of m).2.2.2 j1 h1 j2 h2 i hi
  replace h r hr := (sees _ hc _ (Nat.div_lt_of_lt_mul (mul_comm y.whole.J1 _ ▸ lt)) _ (Nat.mod_lt _ of.pos.2.1) r hr _ hl).symm.trans (h d m j1 h1 j2 h2 i hi card hc lane hl r hr)
  obtain ⟨same, like⟩ := of.coded d m
  simp only [Copy.V.source', Copy.V.row, none, Option.filter_none, Option.elim, ← ok.lies.half]
  rw [Slab.entry.eq_1 d.table.slab, show ref d.table.slab.id = _ from this]
  by_cases e : y.forms = []
  · rw [under_plain (same.trans e)]; simpa only [formsAt, e, if_true, Hashes.column, hashed_rows (same.trans e)] using! h row hr
  obtain ⟨-, a, b, r, rows⟩ := like e
  have k := (of.clean_whole e).1 (clean e) _ (Nat.div_lt_of_lt_mul (mul_comm y.whole.J1 _ ▸ lt)) 0 (of.whole.1 ▸ one_pos) _ (Nat.mod_lt (d.place z.g j1 j2 i) of.pos.2.1) _ hc _ hl
  rw [← same, ← a, ← b, ← rows] at h; rw [(of.hashed none).2.2.1, ← a, ← b, ← r, ← rows] at k
  exact (under_at ((refs d m).2 e).1 (rows ▸ ((refs d m).2 e).2) hc h1 (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) hi _).1 h2 hl (fun _ => k) h row (rows ▸ hr)).trans
    (if_pos (rows ▸ hr)).symm
theorem bits_whole {y : Copy.V} {tables g stage} (of : y.Of tables g stage) (h : y.pieces.Clean θ) {n} : (y.whole.slab n).Bits c θ := by
  obtain ⟨k, -, e, rows, -⟩ := of.pieces
  intro card hc j1 h1 a ha j2 h2 row hr lane hl
  obtain rfl : j2 = 0 := Nat.lt_one_iff.1 (of.whole.1 ▸ h2)
  replace hr : row < Table.rows.V y.pieces * k := mul_comm k _ ▸ rows ▸ hr
  have := (h j1 (e ▸ h1) _ ((Nat.div_lt_of_lt_mul hr).trans_eq (by rw [e])) a (e ▸ ha) card hc lane hl).1 _ (Nat.mod_lt row (Nat.pos_of_mul_pos_right (row.zero_le.trans_lt hr)))
  simp only [Slab.entry, Table.V.slab, Nat.div_add_mod, mul_zero, zero_add] at this ⊢
  rwa [e] at this
section
variable {tables : List Placed.V} {copies : List Copy.V} {x : Table.V × List Queried.V}
theorem of_printed (m : x ∈ printedOf tables copies) : ∃ t ∈ tables, (t.toTable.hashed ∧ (∀ y ∈ copies, y.pieces.id ≠ t.toTable.id) ∧ x = (t.toTable, [])) ∨
    ∃ y ∈ copies, y.pieces.id = t.toTable.id ∧ y.source = none ∧ x = (y.whole, y.queried) := by
  obtain ⟨t, a, e⟩ := List.mem_filterMap.1 m
  refine ⟨t, a, ?_⟩
  cases u : copies.find? (·.pieces.id = t.toTable.id) <;> simp only [u, Option.elim, Option.ite_none_right_eq_some, Option.some.injEq] at e
  · exact .inl ⟨e.1, by simpa using u, e.2.symm⟩
  · exact .inr ⟨_, List.mem_of_find?_eq_some u, by simpa using List.find?_some u, by simpa using e.1, e.2.symm⟩
theorem printed_own {t} (m : t ∈ tables) (hashed : t.toTable.hashed) (own : ∀ y ∈ copies, y.pieces.id ≠ t.toTable.id) :
    (t.toTable, []) ∈ printedOf tables copies := List.mem_filterMap.2 ⟨t, m, by rw [List.find?_eq_none.2 (by simpa using own)]; exact if_pos hashed⟩
theorem printed_copy {y} (m : y ∈ copies) (once : (copies.map (·.pieces.id)).Nodup) (laid : y.pieces ∈ tables.map (·.toTable)) (none : y.source = none) :
    (y.whole, y.queried) ∈ printedOf tables copies := by
  obtain ⟨t, a, e⟩ := List.mem_map.1 laid
  obtain ⟨z, u⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, m, decide_eq_true (congrArg (·.id) e).symm⟩ : (copies.find? (·.pieces.id = t.toTable.id)).isSome)
  obtain rfl := List.inj_on_of_nodup_map once (List.mem_of_find?_eq_some u) m ((by simpa using List.find?_some u : _ = t.toTable.id).trans (congrArg (·.id) e))
  exact List.mem_filterMap.2 ⟨t, a, by rw [u]; exact if_pos (by simp [none])⟩
theorem _root_.Readable.Fingerprint.V.Of.mem {q l} (h : f.Of q l) (R : Table.V → List (Queried.V × LeafV) → Prop) :
    (∀ t ∈ f.tables, R t.toTable t.queried) ↔ ∀ x ∈ l, R x.1 (x.2.map fun d => (d, q.picksOf d)) := by
  simpa only [List.forall_mem_map, eq_iff_iff] using congrArg (∀ x ∈ ·, R x.1 x.2) h
theorem printed_once (apart : (tables.map (·.toTable.id)).Nodup) (same : ∀ y ∈ copies, y.pieces.id = y.whole.id) :
    ((printedOf tables copies).map (·.1.id)).Nodup := by
  refine List.pairwise_map.2 ((List.pairwise_map.1 apart).filterMap _ fun t u n a p b q => ?_)
  have is {t : Placed.V} {a} (p : a ∈ printedOf [t] copies) : a.1.id = t.toTable.id := by
    obtain ⟨_, m, ⟨-, -, rfl⟩ | ⟨y, k, e, -, rfl⟩⟩ := of_printed p <;> cases List.mem_singleton.1 m
    exacts [rfl, (same y k).symm.trans e]
  rwa [is (List.mem_filterMap.2 ⟨t, .head _, p⟩), is (List.mem_filterMap.2 ⟨u, .head _, q⟩)]
theorem refers_of {t : Table.V} (hashed : t.hashed) (cards : 0 < c) (pos : 0 < t.J1 * t.A * t.J2 * Table.rows.V t)
    (clipped : clip (t.slab.shape c) (θ t.id) = θ t.id) (h : ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ j2 < t.J2, ∀ row < Table.rows.V t, ∀ lane < 32,
      t.slab.entry θ card j1 a j2 row lane = t.slab.entry (fun _ => t.under Ω) card j1 a j2 row lane) : t.Refers Ω θ := by
  rw [Table.V.Refers, if_pos hashed, ← clipped, ← under_clip]
  refine clip_congr fun l m => ?_
  simp only [CanonicallyOrderedAdd.mul_pos] at pos; have := Nat.mul_pos pos.1.2 pos.2
  rcases m with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | @⟨n, _, _, _, u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩
  dsimp only [Table.V.slab] at u1 u2 u3
  simpa only [Slab.entry, Table.V.slab, Nat.div_add_mod] using h _ (by omega) _ (by omega) _ (by omega) (n / Table.rows.V t)
    (Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)) _ (Nat.mod_lt n pos.2) _ (by omega)
end
/-- Forms have room, and are what is shown. -/
theorem printed_codes {tables : List Placed.V} {copies : List Copy.V} {q l} (of : f.Of q (printedOf tables copies)) (formed : f.Formed l False)
    (apart : (tables.map (·.toTable.id)).Nodup) (plain : ∀ t ∈ tables, t.toTable.Plain) (O : ∀ y ∈ copies, ∃ ts g n, y.Of ts g n) :
    f.Roomy ∧ ∀ θ, f.Codes θ (f.shown θ) := by
  refine ⟨fun u v n => ⟨(formed.held u v).1, ?_⟩, Fingerprint.V.codes_shown ?_⟩; swap
  · have := congrArg (List.map (·.1.id)) of; simp only [List.map_map, Function.comp_def] at this
    exact this ▸ printed_once apart fun y m => let ⟨_, _, _, O⟩ := O y m; let ⟨_, _, e, _⟩ := O.pieces; e ▸ rfl
  obtain ⟨z, k, e, e'⟩ := (of.mem fun a b => ∃ z ∈ printedOf tables copies, a = z.1 ∧ b = z.2.map fun d => (d, q.picksOf d)).2 (fun z k => ⟨z, k, rfl, rfl⟩) u v
  have held := (formed.held u v).2
  obtain ⟨t, a, ⟨-, -, rfl⟩ | ⟨y, b, -, none, rfl⟩⟩ := of_printed k
  · obtain ⟨_, _, _⟩ := u; cases e; cases e'
    exact ⟨le_roundUp (plain t a).align, ((le_roundUp four_pos).trans_eq (coded_rows n).symm).trans held.2.2⟩
  obtain ⟨_, _, _, O⟩ := O y b; obtain ⟨p, s⟩ := O.coded _ (Of.head O)
  have mem : (_, q.picksOf _) ∈ u.queried := e' ▸ List.mem_map_of_mem (f := fun d => (d, q.picksOf d)) (Of.head O)
  replace held := (((if_neg (by simp [List.ne_nil_of_mem mem])).mp held).2 _ mem).2.2.1
  rw [forms_copy O e'] at n ⊢; rw [coded_rows (p ▸ n), p, (s n).2.1] at held
  obtain ⟨_, _, _⟩ := u; cases e; exact ⟨le_roundUp O.pos.2.2.2.2, (le_roundUp four_pos).trans held⟩
theorem shown_bits {tables : List Placed.V} {copies : List Copy.V} {q η} (of : f.Of q (printedOf tables copies)) (codes : f.Codes θ η)
    (clean : ∀ t ∈ tables, t.toTable.Plain ∧ t.toTable.Clean θ) (O : ∀ y ∈ copies, (∃ ts g n, y.Of ts g n) ∧ y.pieces.Clean θ ∧
      ∀ d ∈ y.queried, d.table.toTable.Plain) (u) (v : u ∈ f.tables) : u.slab.Bits c η := fun _ h0 _ h1 _ h2 _ h3 _ h4 _ h5 => by
  rw [codes u v _ h0 _ h1 _ h2 _ h3 _ h4 _ h5, code_eq]
  obtain ⟨z, k, e, e'⟩ := (of.mem fun a b => ∃ z ∈ printedOf tables copies, a = z.1 ∧ b = z.2.map fun d => (d, q.picksOf d)).2
    (fun z k => ⟨z, k, rfl, rfl⟩) u v
  obtain ⟨t, a, ⟨-, -, rfl⟩ | ⟨y, b, -, none, rfl⟩⟩ := of_printed k
  · obtain ⟨_, _, _⟩ := u; cases e; cases e'; exact forms_bit (clean t a).1 ((clean t a).2 _ h1 _ h3 _ h2 _ h0 _ h5) _ h4
  obtain ⟨⟨_, _, _, O⟩, pieces, P⟩ := O y b; rw [forms_copy O e']; obtain ⟨_, _, _⟩ := u; cases e
  by_cases n : y.forms = []; · rw [formsAt, if_pos n]; exact bits_whole O pieces _ h0 _ h1 _ h2 _ h3 _ h4 _ h5
  obtain ⟨p, q⟩ := O.coded _ (Of.head O); obtain ⟨-, q₁, q₂, q₃, q₄⟩ := q n; replace P := P _ (Of.head O)
  have k := (O.clean_whole n).1 pieces _ h1 _ h3 _ h2 _ h0 _ h5
  rw [(O.hashed none).2.2.1, ← (P.coded (p ▸ n)).2.2.1, ← q₁, ← q₂, ← q₃, ← q₄] at k
  have := forms_bit P k _ (h4.trans_eq q₄.symm); rwa [p, q₁, q₂] at this
/-- What a stage's fingerprint shows. -/
def Shown (tables : List Placed.V) (copies : List Copy.V) (z : Queries.V) (Ω : Hashes) (θ ref : Tabs F) : Prop :=
  (∀ t ∈ tables, t.toTable.hashed → (∀ y ∈ copies, y.whole.id ≠ t.toTable.id) → t.toTable.Refers Ω θ) ∧ ∀ y ∈ copies, y.source = none → y.Is z θ ref
namespace Ghost.Fine
variable (h : γ.Fine w)
include h
theorem last (pos : 0 < w.2.d.queries.size) : w.last.Ok := h.low.d.1.queries _ (by rw [All.last, getElem!_pos _ _ (by omega)]; exact Array.getElem_mem _)
theorem stepB {μ μ' Ω' b o s} (later : w.2.o.Later γ.μ w.2.s μ o s) (k : Keeps γ.μ w.2.s μ' s) (fine : o.Fine μ' s) (words : w.2.b.Later γ.Ω b Ω')
    (ok : b.Fine Ω' s) (holds : o.Holds μ' s (γ.rider w r) ∧ b.Debts μ' Ω' → w.2.o.Holds γ.μ w.2.s (γ.rider w r) ∧ w.2.b.Debts γ.μ γ.Ω ∧ P) :
    γ.Step w r { γ with μ := μ', Ω := Ω' } (w.withB b o s) r P :=
  let ⟨x, y, z⟩ := h.low.below later k fine h.low.d.1 rfl rfl
  let ⟨_, i₂, i₃, _⟩ := index_stable h.low.i k later.stack
  h.stepLow { x with hashed := words } rfl { y with b := ok } fun ⟨a, u, v⟩ =>
    let ⟨a, d, e⟩ := holds ⟨by rw [rider, ← i₂, ← (QueryState.V.stable h.low.d fun key _ => k key).2]; exact a, v⟩; ⟨⟨a, i₃.1 u, d⟩, e⟩
/-- A lemma on B, in S. -/
theorem specB {m : BV β} {facts} (a : SpecB m γ.μ γ.Ω w.2.b w.2.d w.2.o w.2.s facts P) (r) : wp (StateT.lift m) w fun x w' =>
    ∃ μ Ω b o s, w' = w.withB b o s ∧ facts x μ Ω b o s ∧ γ.Step w r { γ with μ, Ω } w' r P :=
  wp_lift (wp_mono (a _ _ h.low.o h.low.b) fun _ _ ⟨_, _, _, _, _, e, l, u, f, v, d, k⟩ => e ▸ ⟨_, _, _, _, _, rfl, d, h.stepB l l.keeps f u v k⟩)
theorem stepI {i a} (signs : w.2.i.signs.isSome → i.signs = w.2.i.signs) (kept : i.kept = w.2.i.kept) (fine : i.Fine w.2.s)
    (owed : i.owed γ.μ = w.2.i.owed γ.μ + a) : γ.Step w (r + a) γ (w.withI i) r :=
  h.stepLow { Low.Later.refl (u := w.2) with signs } rfl { h.low with i := ⟨fine, by have := h.low.i.2; unfold IndexState.V.Laid at *; rwa [kept]⟩ }
    fun ⟨x, y, z⟩ => ⟨⟨by convert x using 1; simp only [Iowed]; linear_combination -owed,
      fun m => by have := y (signs m ▸ m); unfold IndexState.V.σ at *; rwa [signs m] at this, z⟩, trivial⟩
end Ghost.Fine
variable (h : γ.Fine w)
include h
theorem wp_hashRoot {tables rootA} : wp (StateT.lift (hashTables.V tables rootA)) w fun _ w' => ∃ Ω b s, w' = w.withB b w.2.o s ∧
    γ.Step w r { γ with Ω } w' r ∧ ∀ t ∈ tables, Table.asHashed.V t ∈ b.hashed :=
  wp_mono (h.specB spec_hashTables r) fun _ _ ⟨_, _, _, _, _, e, ⟨a, b, _, d⟩, k⟩ => ⟨_, _, _, b ▸ e, a ▸ k, d⟩
theorem wp_hashTables {tables rootA} : wp (StateT.lift (hashTables.V tables rootA)) w fun _ w' =>
    ∃ γ', γ.Step w r γ' w' r ∧ w'.1 = w.1 ∧ γ'.onU = γ.onU ∧ ∀ t ∈ tables, Table.asHashed.V t ∈ w'.2.b.hashed :=
  wp_mono (wp_hashRoot h) fun _ _ ⟨_, _, _, e, a, b⟩ => ⟨_, a, e ▸ rfl, rfl, e ▸ b⟩
theorem wp_commitSigns : wp (StateT.lift (StateT.lift (StateT.lift commitSigns.V))) w fun _ w' => ∃ μ, γ.Step w r { γ with μ } w' r ∧
    w'.1 = w.1 ∧ w'.2.b = w.2.b ∧ w'.2.d = w.2.d ∧ w'.2.i.signs.isSome := by
  refine wp_fromD (wp_lift (wp_bind (wp_get (wp_ite (fun none => wp_bind (wp_lift (spec_newSigns.use (γ.rider w r) h.low.o
    fun x μ o s l f ⟨_, a, b, d, e, stops⟩ k => wp_modifyGet ?_))) fun some => wp_pure ⟨_, .refl h, rfl, rfl, rfl, Option.isSome_iff_ne_none.2 (by simpa using some)⟩))))
  have u := h.stepO l l.keeps f k
  have new := signed h.low.i.1 none ⟨b, d, e, a⟩ stops
  have v := u.fine.stepI (r := r) (a := 0) (i := { w.2.i with signs := some x }) (fun m => by cases (Option.isNone_iff_eq_none.1 none ▸ m :)) rfl
    new.1 ((new.2 μ μ).1.trans (add_zero _).symm)
  replace v := u.trans v; rw [add_zero, and_self] at v
  exact ⟨μ, v, rfl, rfl, rfl, rfl⟩
theorem wp_stagePrint {tables : List Placed.V} {copies : List Copy.V} (θ ref) (apart : (tables.map (·.toTable.id)).Nodup)
    (plain : ∀ t ∈ tables, t.toTable.Plain ∧ 0 < t.slab.J1 * t.slab.A * t.slab.J2 * t.slab.rows ∧ clip (t.slab.shape c) (θ t.slab.id) = θ t.slab.id)
    (of : ∀ y ∈ copies, 0 < w.2.d.queries.size ∧ y.Of w.last.toFolded.tables w.last.g (w.2.d.queries.size - 1) ∧ y.pieces ∈ tables.map (·.toTable) ∧
      ∀ d ∈ y.queried, d.table.toTable.Plain ∧ d.table.toTable.Refers γ.Ω ref) (once : (copies.map (·.whole.id)).Nodup) :
    wp (StateT.lift (drawFingerprint.V tables copies)) w fun x w' => ∃ s, w' = w.withO w.2.o s ∧ γ.Step w r γ w' r ∧
      (∀ f ∈ x, ∀ y ∈ f.tables, ∃ t ∈ tables, t.toTable.id = y.toTable.id) ∧
      WillShow x θ γ.Ω w.2.b ((∀ t ∈ tables, t.toTable.Clean θ) → Shown tables copies w.last γ.Ω θ ref) ∧
      ∀ t ∈ tables, t.toTable.hashed → (∀ y ∈ copies, y.whole.id ≠ t.toTable.id) → Table.asHashed.V t.toTable ∈ w.2.b.hashed := by
  have same y (m : y ∈ copies) : y.pieces.id = y.whole.id := let ⟨_, _, e, _⟩ := (of y m).2.1.pieces; e ▸ rfl
  have ok y (m : y ∈ copies) := h.last (of y m).1
  refine wp_lift (wp_mono (wp_drawFingerprintCoded False.elim γ.Ω (toShow w.2.d (printedOf tables copies) θ)) fun x _ ⟨⟨u, v, e⟩, empty, all⟩ => ?_)
  have codes f m := printed_codes (all f m).1 (all f m).2.1 apart (fun t m => (plain t m).1) fun y m => ⟨_, _, _, (of y m).2.1⟩
  have find z (m : z ∈ printedOf tables copies) : ∃ f ∈ x, ∃ t ∈ f.tables, t.toTable = z.1 ∧ t.queried = z.2.map fun d => (d, w.2.d.picksOf d) := by
    rcases x with _ | f; · cases empty rfl ▸ m
    exact ⟨f, rfl, ((all f rfl).1.mem fun a b => ∃ t ∈ f.tables, t.toTable = a ∧ t.queried = b).1 (fun t m => ⟨t, m, rfl, rfl⟩) z m⟩
  refine e ▸ ⟨_, rfl, (add_zero r ▸ h.gains ((Gains.refl h.low.o.state.1).to_at u v) r :), fun f m => ((all f m).1.mem fun a _ => ∃ t ∈ tables, t.toTable.id = a.id).2 fun z m => ?_,
    ⟨fun f m => ⟨⟨(all f m).2.1, toShow_eq (all f m).1 ▸ (all f m).2.2 strictly⟩, (codes f m).1, (codes f m).2 θ⟩, fun agree clean => ?_⟩, fun t m hashed own => ?_⟩
  · obtain ⟨t, a, ⟨-, -, rfl⟩ | ⟨y, b, e, -, rfl⟩⟩ := of_printed m
    exacts [⟨t, a, rfl⟩, ⟨t, a, e.symm.trans (same y b)⟩]
  · have pieces y (m : y ∈ copies) : y.pieces.Clean θ := let ⟨t, a, e⟩ := List.mem_map.1 (of y m).2.2.1; e ▸ clean t a
    have bits f m := shown_bits (all f m).1 ((codes f m).2 θ) (fun t m => ⟨(plain t m).1, clean t m⟩)
      fun y m => ⟨⟨_, _, _, (of y m).2.1⟩, pieces y m, fun d k => ((of y m).2.2.2 d k).1⟩
    replace agree f m := agree f m (List.forall_mem_map.2 (bits f m))
    refine ⟨fun t m hashed own => ?_, fun y m none => ?_⟩
    · obtain ⟨f, a, ⟨_, _, _⟩, b, rfl, rfl⟩ := find _ (printed_own m hashed fun y m => same y m ▸ own y m)
      refine refers_of hashed h.low.o.state.2.1 (plain t m).2.1 (plain t m).2.2 fun _ h0 _ h1 _ h2 _ h3 _ h4 _ h5 => under_at (plain t m).1
        ((all f a).2.1.held _ b).2.2.2 h0 h1 h2 h3 h5 (fun n => ((plain t m).1.coded n).2.2.1 ▸ clean t m _ h1 _ h3 _ h2 _ h0 _ h5) (fun r k => ?_) _ h4
      exact (((codes f a).2 θ _ b _ h0 _ h1 _ h2 _ h3 _ k _ h5).trans (code_eq _)).symm.trans (agrees_ownCoded (all f a).2.1 b rfl (bits f a _ b) (agree f a _ b) _ h0 _ h1 _ h2 _ h3 _ k _ h5)
    · obtain ⟨f, a, t, b, e⟩ := find _ (printed_copy m (List.map_congr_left same ▸ once) (of y m).2.2.1 none)
      refine is_of_printing (ok y m) (of y m).2.1 none (fun d k => ⟨((of y m).2.2.2 d k).2, fun _ => ⟨((of y m).2.2.2 d k).1, ?_⟩⟩) (fun _ => pieces y m)
        (fun _ h0 _ h1 _ h2 _ h4 _ h5 => ?_) (agrees_copyCoded (all f a).2.1 b e (ok y m) (of y m).2.1 rfl (bits f a _ b) (agree f a _ b))
      · have mem : (d, w.2.d.picksOf d) ∈ t.queried := e.2 ▸ List.mem_map_of_mem (f := fun d => (d, w.2.d.picksOf d)) k
        exact (((if_neg (by simp [List.ne_nil_of_mem mem])).mp ((all f a).2.1.held t b).2).2 _ mem).2.2.1.trans_eq (congrArg Table.rows.V e.1)
      · rw [← forms_copy (of y m).2.1 e.2]; obtain ⟨_, _, _⟩ := t; cases e.1
        exact ((codes f a).2 θ _ b _ h0 _ h1 _ h2 _ ((of y m).2.1.whole.1 ▸ one_pos :) _ h4 _ h5).trans (code_eq _)
  · obtain ⟨f, a, ⟨_, _, _⟩, b, rfl, rfl⟩ := find _ (printed_own m hashed fun y m => same y m ▸ own y m)
    exact ((all f a).2.1.held _ b).2.1
theorem wp_layRootC {x sheet last} (shows : WillShow x θ γ.Ω w.2.b P) : wp (StateT.lift (layRootC.V x sheet last)) w fun y w' =>
    ∃ μ b o s, w' = w.withB b o s ∧ γ.Step w r { γ with μ } w' r ∧ WillShow y θ γ.Ω b P ∧ Option.Rel (fun f g => f.Like g ∧ g.Placed o) x y :=
  wp_mono (h.specB spec_layRootC r) fun _ _ ⟨_, _, _, _, _, e, ⟨a, _, d⟩, k⟩ => by
    subst a e
    refine ⟨_, _, _, _, rfl, k, (shows.later k.later.low.hashed).like ?_, ?_⟩ <;> obtain d | _ := d <;> constructor
    exacts [d.1 ▸ ⟨rfl, rfl⟩, ⟨d.1 ▸ ⟨rfl, rfl⟩, d.2⟩]
theorem wp_stagePoint (θ) (placed : f.Placed w.2.o) : wp (liftO (.lift (Fingerprint.drawPoint.V f))) w fun g w' => ∃ s, w' = w.withO w.2.o s ∧
    γ.Step w r γ w' r ∧ f.Like g ∧ g.Placed w.2.o ∧ g.Pointed γ.μ γ.Ω (g.shown θ) w.2.b s :=
  wp_fromP (wp_mono (wp_printPoint h.low.o.state.1 γ.μ γ.Ω (f.shown θ) w.2.b) fun g _ ⟨a, e, d, k⟩ =>
    ⟨_, rfl, by simpa using h.gains a r, e ▸ ⟨rfl, rfl⟩, e ▸ ⟨{ placed.1 with }, placed.2⟩, d, (show g.shown θ = f.shown θ by rw [e]; rfl) ▸ k strictly⟩)
theorem wp_stageClaims (shows : WillShow f γ.θ γ.Ω w.2.b P) (placed : f.Placed w.2.o) (pointed : f.Pointed γ.μ γ.Ω (f.shown γ.θ) w.2.b w.2.s) :
    wp (StateT.lift (Fingerprint.claimOnRows.V f)) w fun out w' => ∃ μ b s, w' = w.withB b w.2.o s ∧ γ.Step w r { γ with μ } w' r P ∧
      out.map (·.1) = f.tables.map (·.toTable) ∧ (out.map (·.2.z.key)).Nodup ∧
      ∀ x ∈ out, x.2.table = x.1 ∧ x.2.Fine μ γ.θ s ∧ ¬w.2.s.Fixed x.2.z.key :=
  wp_lift (wp_mono (wp_claimOnRowsCoded _ h.low.o h.low.b (shows.1 f rfl).1 placed pointed (shows.1 f rfl).2.1 (shows.1 f rfl).2.2) fun _ _ ⟨_, _, _, e, ⟨_, g⟩, k, _, u, v, l, a, new, d, z⟩ =>
    e ▸ ⟨_, _, _, rfl, h.stepB (fine_gains h.low.o g).2 k u l v fun x => (z x).imp_right (.imp_right fun y => shows.2 fun _ m => by cases m; exact y), a, d,
      fun x m => let ⟨⟨a, b, d, e, f, g, _, i⟩, j⟩ := new x m; ⟨a, ⟨⟨d, f, i, a ▸ e⟩, j⟩, g⟩⟩)
theorem wp_lastPrint {y : Copy.V} {words : Words} (pos : 0 < w.2.d.queries.size) (of : y.Of w.last.toFolded.tables w.last.g (w.2.d.queries.size - 1))
    (none : y.source = none) (refs : ∀ d ∈ y.queried, d.table.toTable.Refers γ.Ω ref) (fixed : w.2.s.Fixed words.key)
    (wide : words.width = Table.rows.V y.whole * 32) (is : InWords y.whole words γ.μ θ) (bare : y.forms = []) : wp (StateT.lift (lastFingerprint.V y words)) w fun _ w' =>
    ∃ μ b o s, w' = w.withB b o s ∧ γ.Step w r { γ with μ } w' r (y.whole.slab.Bits c θ → y.Is w.last θ ref) :=
  have ok := h.last pos
  wp_mono (h.specB (spec_lastFingerprint ok of rfl fixed wide is bare) r) fun _ _ ⟨_, _, _, _, _, e, ⟨a, _⟩, k⟩ => by
    subst a; exact ⟨_, _, _, _, e, k.later, k.fine, fun x => (k.holds x).imp_right (is_of_printing ok of none
      (fun d m => ⟨refs d m, (absurd bare ·)⟩) (absurd bare ·) (fun _ _ _ _ _ _ _ _ _ _ => (if_pos bare).symm) ∘
      (printing_plain fun d m => (of.coded d m).1.trans bare).2 ∘ ·)⟩
end Readable.Direct
