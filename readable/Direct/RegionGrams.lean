-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Gram matrices by kinds of pages, and what they show. -/
import Direct.RegionLaws
import Direct.StageRows
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {x : Stage.V} {R : Region.V} {t : Placed.V} {θ : Tabs F} {X : Wide F} {n : ℕ}
local notation "c" => cardCount
theorem slots_fit {t : Table.V} (h : t.Plain) : t.slots * t.width ≤ Table.rows.V t := le_ceilDiv_mul h.align
theorem OnGram.congr {rules slots width zeros rows n} {G G' : ℕ → ℕ → F} (fit : slots * width ≤ rows) (z : zeros ≤ width)
    (e : ∀ i < rows, ∀ j < rows, G' i j = G i j) (h : OnGram rules slots width zeros rows n G) : OnGram rules slots width zeros rows n G' := by
  have at' {slot i j} (a : slot ∈ range slots) (b : i < width) (d : j < width) := e _ (row_lt fit (mem_range.1 a) b) _ (row_lt fit (mem_range.1 a) d)
  refine ⟨fun i a b => (e i a i a).trans (h.unused i a b), fun i a => (sum_congr rfl fun _ m => at' m (by omega) (by omega)).trans (h.planes i a),
    fun rule m => Eq.trans (congrArg List.sum (List.map_congr_left fun q _ => congrArg₂ (· + ·) ?_ rfl)) (h.rules rule m)⟩
  exact sum_congr rfl fun _ m => sum_congr rfl fun _ a => sum_congr rfl fun _ b => by
    rw [at' m (by have := mem_range.1 a; omega) (by have := mem_range.1 b; omega)]
theorem Obeys.congr {rules slots width zeros rows} {u v : ℕ → F} (fit : slots * width ≤ rows) (z : zeros ≤ width)
    (e : ∀ i < rows, v i = u i) (h : Obeys rules slots width zeros rows u) : Obeys rules slots width zeros rows v :=
  ⟨fun i a b => (e i a).trans (h.unused i a b), fun _ a i b => (e _ (row_lt fit a (by omega))).trans (h.planes _ a i b),
    fun _ a rule m => (ruleAt_congr rule fun i b => e _ (row_lt fit a (by omega))).trans (h.rules _ a rule m)⟩
theorem laid_sizes (h : wellLaid.V x.tables x.A x.Y c x.sides x.rows) : c ≤ 8 ∧ c * (x.tables.map fun t => Table.places.V t.toTable * Table.rows.V t.toTable).sum < 2 ^ 37 :=
  (of_decide_eq_true h).2.2.2.1
theorem few_entries (h : wellLaid.V x.tables x.A x.Y c x.sides x.rows) (ok : x.layout.Ok) {t} (m : t ∈ x.tables) (plain : t.toTable.Plain) :
    32 * c * t.slab.A * (t.slab.J1 * t.slab.J2) * (t.toTable.slots + 1) < 2 ^ 47 := by
  have sizes := (laid_sizes h).2
  have pos : 0 < Table.rows.V t.toTable := (ok.each _ (List.mem_map_of_mem m)).2.2.2.2.2.2
  have wide : 0 < t.toTable.width := Nat.pos_of_ne_zero fun z => by
    have := plain.align; simp [Table.rows.V, z, roundUp, ceilDiv] at pos; omega
  have slots : t.toTable.slots + 1 ≤ 2 * Table.rows.V t.toTable := by have := (Nat.le_mul_of_pos_right _ wide).trans (slots_fit plain); omega
  have := Nat.mul_le_mul_left c (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun t : Placed.V => Table.places.V t.toTable * Table.rows.V t.toTable) m))
  refine (Nat.mul_le_mul_left _ slots).trans_lt (lt_of_eq_of_lt (b := 64 * (c * (Table.places.V t.toTable * Table.rows.V t.toTable))) ?_ (by omega))
  simp only [Table.places.V, Placed.V.slab, Table.V.slab]; ring
/-- What is asked of a column of rows that holds entries of u. -/
abbrev _root_.Readable.Table.V.Keeps (u : Table.V) (rows : ℕ) : (ℕ → F) → Prop := Obeys u.rules u.slots u.width u.zeros rows
abbrev _root_.Readable.Table.V.OnGram (u : Table.V) (rows : ℕ) (n : F) (y : Values) : Prop := Direct.OnGram u.rules u.slots u.width u.zeros rows n (y [·, ·])
abbrev _root_.Readable.Table.V.Definite (u : Table.V) (n : ℕ) : Prop := Direct.Definite u.rules (u.width - u.zeros) (n * u.slots)
def GramsAre (xs : List SecretV) (μ : Meanings) (y : ℕ → Values) : Prop := ∀ z ∈ xs.zipIdx, μ z.1.key = y z.2
/-- m makes n Gram matrices and batches in On. -/
def MakesGrams [Judge] (m : V (List SecretV)) (n rows : ℕ) (D : Prop) (On : (ℕ → Values) → Prop) : Prop :=
  ∀ s : State, s.Fine → (∀ k ∈ s.pending, k % 2 = 0) → ∀ e G, wp m s fun xs s' => D ∧ xs.length = n ∧ (xs.map (·.key)).Nodup ∧
    (∀ z ∈ xs, Squared s s' rows z) ∧ ∃ gain δ, Gains s s' gain ∧ (∀ μ y, GramsAre xs μ y → gain μ = δ y) ∧ Gauges On e G δ
theorem exists_matches {xs : List SecretV} (h : (xs.map (·.key)).Nodup) (μ : Meanings) (y) : ∃ ν, GramsAre xs ν y ∧ ∀ k ∉ xs.map (·.key), ν k = μ k :=
  ⟨fun k => if k ∈ xs.map (·.key) then y ((xs.map (·.key)).idxOf k) else μ k, fun z m => by
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)
    have := h.idxOf_getElem z.2 (by simpa)
    rw [List.getElem_map, e] at this
    exact (if_pos (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx m))).trans (congrArg _ this), fun _ => (if_neg ·)⟩
theorem onGram_past {u : Table.V} {rows n y} (fit : u.slots * u.width ≤ Table.rows.V u) (le : Table.rows.V u ≤ rows) :
    u.OnGram rows n y ↔ u.OnGram (Table.rows.V u) n y ∧ ∀ i < rows, Table.rows.V u ≤ i → y [i, i] = 0 :=
  ⟨fun h => ⟨{ h with unused i a := h.unused i (by omega) }, fun i a b => h.unused i a (by omega)⟩,
    fun h => { h.1 with unused i a b := if e : i < _ then h.1.unused i e b else h.2 i a (by omega) }⟩
theorem keeps_past {u : Table.V} {rows y} (fit : u.slots * u.width ≤ Table.rows.V u) (le : Table.rows.V u ≤ rows) :
    u.Keeps rows y ↔ u.Keeps (Table.rows.V u) y ∧ ∀ i < rows, Table.rows.V u ≤ i → y i = 0 :=
  ⟨fun h => ⟨{ h with unused i a := h.unused i (by omega) }, fun i a b => h.unused i a (by omega)⟩,
    fun h => { h.1 with unused i a b := if e : i < _ then h.1.unused i e b else h.2 i a (by omega) }⟩
theorem no_member : R.members[R.members.length]! = default := by simp
namespace Fine
variable (h : R.Fine)
include h
theorem dealtAt {p y} (lt : p < R.labels.pages) (e : R.labels.deal p = some y) : y.1 < R.members.length ∧ y.2 < R.members[y.1]!.J1 * R.members[y.1]!.J2 :=
  have := h.dealt.inside p lt y e; have lt := h.members.length_eq ▸ this.1; ⟨lt, (member h lt).2.2.2.2.2 ▸ this.2⟩
/-- A memberAt has a page for each live chunk. -/
theorem pagesOf {i} (lt : i < R.members.length) : let n := R.members[i]!.J1 * R.members[i]!.J2; let k := #{p ∈ range R.labels.pages | R.kind p = i}
    ∑ j ∈ range n, Region.overChunks.V R i (fun _ m => if j = m then 1 else 0) = k ∧ k ≤ n := by
  have of p (m : p ∈ ({p ∈ range R.labels.pages | R.kind p = i} : Finset ℕ)) : p < R.labels.pages ∧ ∃ j, R.labels.deal p = some (i, j) := by
    obtain ⟨a, b⟩ := mem_filter.1 m; refine ⟨mem_range.1 a, ?_⟩
    unfold Region.V.kind at b; rcases e : R.labels.deal p with _ | ⟨_, j⟩ <;> rw [e] at b; exacts [absurd b lt.ne', ⟨j, b ▸ rfl⟩]
  refine ⟨?_, (card_le_card_of_injOn (fun p => (R.labels.deal p).elim 0 (·.2)) (fun p m => ?_) fun p m q u e => ?_).trans_eq (card_range _)⟩
  · simp only [Region.overChunks.V, h.dealt.sums i (seats h lt).2, card_filter, Nat.cast_sum]
    refine sum_comm.trans (sum_congr rfl fun p m => ?_)
    unfold Region.V.kind; rcases e : R.labels.deal p with _ | ⟨k, j⟩; · simp [lt.ne']
    by_cases a : k = i; swap; · simp [a]
    subst a; simpa using (dealtAt h (mem_range.1 m) e).2
  · obtain ⟨a, j, e⟩ := of p m; simpa [e] using (dealtAt h a e).2
  · obtain ⟨a, j, b⟩ := of p m; obtain ⟨d, k, f⟩ := of q u
    exact h.dealt.once p a q d (by simp [b]) (.inl (by simp_all))
theorem weighs [Judge] : MakesGrams (Region.entryConstraints.V R) (R.members.length + 1) 256 (∀ u ∈ R.members, u.Definite (32 * c * u.A * (u.J1 * u.J2)))
    fun y => ∀ k < R.members.length + 1, R.members[k]!.OnGram 256 (32 * c * R.toTable.A * #{p ∈ range R.labels.pages | R.kind p = k} : ℕ) (y k) := by
  intro s fine even e G
  unfold Region.entryConstraints.V V.classOnly; split; swap; · exact wp_fail
  set n := R.members.length
  let past (y : ℕ → Values) (row k : ℕ) : F := if Table.rows.V R.members[k]! ≤ row then y k [row, row] else 0
  refine wp_then (wp_newSecret fine) fun z s₁ ⟨g₁, shape, whole, odd, new, _⟩ => wp_bind ((grants_batch e fun i => G n [i, i]).2 _ _ fun b _ _ _ blank =>
    wp_then (wp_claim (g₁.fine.at _ _) (by rw [whole]; dsimp only [id]; linear)) fun _ s₂ ⟨g₂, fixed⟩ => wp_bind (wp_batch_if 0 (fun j : Fin 256 => past G j)
    fun m _ _ _ each => ?_))
  let d (y : ℕ → Values) := ∑ i ∈ range 256, b i * y n [i, i]
  refine wp_bind ((grants_batch (e + d G) fun row => ∑ k ∈ range n, m k * past G row k).2 _ _ fun r _ _ _ rows => ?_)
  let P y j := ∑ k ∈ range j, ∑ row ∈ range 256, r row * (m k * past y row k)
  let On (j : ℕ) (y : ℕ → Values) := ∀ k < j, let u := R.members[k]!
    u.OnGram (Table.rows.V u) (32 * c * R.toTable.A * #{p ∈ range R.labels.pages | R.kind p = k} : ℕ) (y k)
  refine wp_then (wp_mapM (fun l xs s' => (∀ q ∈ l, q.1.Definite (32 * c * q.1.A * (q.1.J1 * q.1.J2))) ∧ xs.length = l.length ∧
    ((z :: xs).map (·.key)).Nodup ∧ (∀ u ∈ z :: xs, Squared s s' 256 u) ∧ ∃ gain δ, Gains s s' gain ∧
    (∀ μ y, GramsAre xs μ y → μ z.key = y n → gain μ = d y + P y l.length + δ y) ∧ Gauges (On l.length) (e + d G + P G n) G δ)
    ⟨nofun, rfl, by simp, List.forall_mem_singleton.2 ⟨shape, whole, odd, (·.1.not_ge new), fixed⟩, _, 0, ((g₁.trans g₂.at).to_at ..).to_at ..,
      fun μ y _ k => by simp [P, d, SecretV.at, whole, k, pageRows], fun _ _ => rfl, fun _ k => ⟨by simpa using k, nofun⟩⟩ ?_) ?_
  · rintro l ⟨u, j⟩ _ xs s₃ at' ⟨definite, len, apart, squared, gain, δ, g, is, zero, luck⟩
    obtain ⟨lt, rfl, rfl⟩ : l.length < n ∧ u = R.members[l.length]! ∧ j = l.length := by
      obtain ⟨lt, a⟩ := List.getElem?_eq_some_iff.1 (show R.members.zipIdx[l.length]? = some (u, j) by simp [at'])
      simp only [List.getElem_zipIdx, List.length_zipIdx, Prod.mk.injEq] at lt a; simp [lt, n, ← a.1, ← a.2]
    obtain ⟨housable, -, A, le, -⟩ := member h lt
    refine wp_bind (wp_define fun live _ lives => wp_then (wp_entryConstraints _ _ _ g.fine (g.pending ▸ even) housable.zeros.1 (e + d G + P G n + δ G) (G l.length))
      fun u s₄ ⟨sq, df, δ', g', zero', luck'⟩ => wp_then (wp_claim g'.fine (by rw [sq.2.1]; dsimp only [id]; linear)) fun _ s₅ ⟨g'', fix⟩ => wp_pure ?_)
    rw [(sum_congr rfl fun j a => lives [j] (.cons (mem_range.1 a) .nil)).trans (pagesOf h lt).1, A] at zero' luck'
    have old v (a : v ∈ z :: xs) := (squared v a).2.2.2.2
    refine ⟨List.forall_mem_append.2 ⟨definite, List.forall_mem_singleton.2 df⟩, by simp [len], ?_, (List.forall_mem_append (l₁ := z :: xs)).2 ⟨fun v a =>
      (squared v a).imp_right (.imp_right (.imp_right (.imp_right ((g'.trans g'').keeps _)))), List.forall_mem_singleton.2
      ⟨sq.1, sq.2.1, sq.2.2.1, mt (g.keeps _) sq.2.2.2.1, fix⟩⟩, _, fun y => δ y + δ' (y l.length), g.trans (g'.trans g''), fun μ y k k' => ?_,
      fun y on => ?_, fun a k => ?_⟩
    · rw [← List.cons_append, List.map_append]
      exact List.nodup_append.2 ⟨apart, by simp, List.forall_mem_map.2 fun v a => List.forall_mem_singleton.2 fun k : _ = u.key => sq.2.2.2.1 (k ▸ old v a)⟩
    · rw [GramsAre, List.zipIdx_append, List.forall_mem_append, len] at k
      have := k.2 _ (.head _)
      simp only [Pi.add_apply, is μ y k.1 k', P, List.length_append, List.length_singleton, sum_range_succ _ l.length, SecretV.at, sq.2.1, id, pow_one, this, add_zero, zero_add]
      rw [← Nat.add_sub_cancel' le, sum_range_add (fun row => r row * (m l.length * past y row l.length)), Nat.add_sub_cancel' le,
        sum_eq_zero (s := range (Table.rows.V _)) fun i a => by simp only [past, if_neg (mem_range.1 a).not_ge, mul_zero]]
      simp only [past, Nat.le_add_right, if_true, mul_assoc, mul_left_comm (r _), pageRows]; ring
    · rw [List.length_append] at on
      exact (congrArg₂ _ (zero y fun k a => on k (a.trans_le le_self_add)) (zero' _ (by exact_mod_cast on _ (Nat.lt_succ_self _)))).trans (add_zero 0)
    · obtain ⟨k, on⟩ := luck' a (by linear_combination k)
      exact (luck a k).imp_right fun b => by rw [List.length_append]; exact Nat.forall_lt_succ_right.2 ⟨b, by exact_mod_cast on⟩
  rintro xs s₃ ⟨definite, len, apart, squared, gain, δ, g, is, zero, luck⟩
  rw [List.length_zipIdx] at len is zero luck
  have turn := (List.perm_append_singleton z xs)
  have split {k} (lt : k < n) {N y} := onGram_past (u := R.members[k]!) (n := N) (y := y) (le_ceilDiv_mul (member h lt).1.align) (member h lt).2.2.2.1
  refine wp_pure ⟨fun u a => ?_, by simp [len, n], (turn.map _).nodup_iff.2 apart, fun u a => squared u (turn.subset a), gain,
    fun y => d y + P y n + δ y, g, fun μ y k => ?_, fun y on => ?_, fun a k => ?_⟩
  · obtain ⟨q, v, rfl⟩ := List.mem_map.1 (List.zipIdx_map_fst 0 R.members ▸ a); exact definite q v
  · rw [GramsAre, List.zipIdx_append, List.forall_mem_append, len] at k; exact is μ y k.1 (by simpa using k.2 _ (.head _))
  · obtain ⟨on, last⟩ := Nat.forall_lt_succ_right.1 on
    rw [no_member] at last
    dsimp only; rw [zero y fun k a => ((split a).1 (on k a)).1, show d y = 0 from sum_eq_zero fun i a => mul_eq_zero_of_right _ (last.unused i (mem_range.1 a) zero_le),
      show P y n = 0 from sum_eq_zero fun k a => sum_eq_zero fun i u => mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (ite_eq_right_iff.2
        (((split (mem_range.1 a)).1 (on k (mem_range.1 a))).2 i (mem_range.1 u)))), add_zero, add_zero]
  · obtain ⟨k, on⟩ := luck a (by linear_combination k)
    obtain ⟨k, all⟩ := rows a (by simpa only [P, mul_sum, sum_comm (s := range n)] using! k)
    refine (blank a k).imp_right fun b => Nat.forall_lt_succ_right.2 ⟨fun j lt => (split lt).2 ⟨on j lt, fun i u =>
      ite_eq_right_iff.1 ((each a (fun i => (zero_add _).trans (all i i.2)) ⟨i, u⟩).2 j lt)⟩, ?_⟩
    rw [no_member]; exact ⟨fun i u _ => b i u, nofun, nofun⟩
/-- **Clean regions**, page by page. -/
theorem clean_iff (v : R.Viewed θ) (clipped : clip (R.toTable.slab.shape c) (θ R.id) = θ R.id) (bits : R.toTable.Columns θ fun y => ∀ row < 256, Bit (y row))
    (pos : 0 < R.toTable.A) : R.Clean θ ↔ ∀ p < R.labels.pages, ∀ a < R.toTable.A, ∀ card < c, ∀ lane < 32,
      R.members[R.kind p]!.Keeps 256 (R.toTable.slab.entry θ card p a 0 · lane) := by
  obtain ⟨J1, J2, -⟩ := sizes h; have := h.pos
  have shape : R.toTable.slab.shape c = [c - 1, R.labels.pages - 1, R.toTable.A - 1, 255, 31] := by simp [Slab.shape, Table.V.slab, J1, J2, (plain h).2]
  have past {i} (lt : i < R.members.length) {y} := keeps_past (u := R.members[i]!) (y := y) (le_ceilDiv_mul (member h lt).1.align) (member h lt).2.2.2.1
  have congr {i} (lt : i < R.members.length) {y z} := Obeys.congr (rules := R.members[i]!.rules) (rows := Table.rows.V R.members[i]!) (u := y) (v := z)
    (le_ceilDiv_mul (member h lt).1.align) (member h lt).1.zeros.1
  simp only [Region.V.kind]
  refine ⟨fun k p lt a ha card hc lane hl => ?_, fun k => ⟨?_, fun u m => ⟨(dark h v u m).1, fun j1 h1 j2 h2 a ha card hc lane hl => ?_⟩⟩⟩
  · have at' row (hr : row < 256) : R.toTable.slab.entry θ card p a 0 row lane = _ :=
      (congrArg (θ R.id [_, _, _, ·, _]) (zero_add _)).trans ((congrFun k.1 _).trans (gather_at h ⟨hc, lt, ha, hr, hl⟩))
    rcases e : R.labels.deal p with _ | ⟨i, n⟩ <;> simp only [e, Option.elim] at at' ⊢
    · rw [no_member]; exact ⟨fun i u _ => at' i u, nofun, nofun⟩
    obtain ⟨li, ln⟩ := dealtAt h lt e; obtain ⟨-, paged, A, le, -⟩ := member h li
    refine (past li).2 ⟨congr li (fun row u => (at' row (u.trans_le le)).trans (if_pos u)) (((k.2 _ (by simp [li])).2 _ (Nat.div_lt_of_lt_mul (ln.trans_eq (mul_comm ..))) _
      (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ln))) a (A ▸ ha) card hc lane hl).2 ?_), fun row u w => (at' row u).trans (if_neg w.not_gt)⟩
    rw [Nat.div_add_mod, Table.V.liveAt, paged]; exact (((seats h li).deal lt).1 e).1
  · rw [← clipped, Region.V.gather, shape]; refine clip_congr ?_
    rintro _ (_ | @⟨card, _, _, _, a, _ | @⟨p, _, _, _, b, _ | @⟨j, _, _, _, d, _ | @⟨row, _, _, _, f, _ | @⟨lane, _, _, _, g, ⟨⟩⟩⟩⟩⟩⟩)
    replace k := k p (by omega) j (by omega) card (by omega) lane (by omega)
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
    refine Eq.trans (b := R.toTable.slab.entry θ card p j 0 row lane) (by simp [Slab.entry, Table.V.slab]) ?_
    rcases e : R.labels.deal p with _ | ⟨i, n⟩ <;> simp only [e, Option.elim] at k ⊢
    · rw [no_member] at k; exact k.unused row (by omega) zero_le
    have li := (dealtAt h (by omega) e).1
    split; · exact (entry h v (by omega) e _ (by omega) _ (by rw [(member h li).2.2.1]; omega) _ ‹_› _ (by omega)).symm
    exact ((past li).1 k).2 row (by omega) (not_lt.1 ‹_›)
  · obtain ⟨i, li, rfl⟩ := List.getElem_of_mem m
    rw [← getElem!_pos] at *
    obtain ⟨-, paged, A, le, -⟩ := member h li
    by_cases live : R.members[i]!.liveAt (R.members[i]!.J2 * j1 + j2) = 1; swap
    · exact ⟨fun row u => .inl ((dark h v _ m).1 j1 h1 j2 h2 a ha card hc lane hl live row u), (absurd · live)⟩
    rw [Table.V.liveAt, paged] at live
    obtain ⟨lt, e⟩ := (seats h li).page live
    have same row u := entry h v lt e card hc a ha row u lane hl
    rw [(two_digits h2).1, (two_digits h2).2] at same
    replace k := k _ lt a (A ▸ ha) card hc lane hl; rw [e] at k
    exact ⟨fun row u => (congrArg Bit (same row u)).mpr (bits _ (J1 ▸ lt) 0 (by omega) a (A ▸ ha) card hc lane hl row (u.trans_le le)),
      fun _ => congr li same ((past li).1 k).1⟩
end Fine
theorem spots_iff {L : Layout} {s : Slab} {P : ℕ → (ℕ → F) → Prop} : (∀ q ∈ L.spots s, P q.2.2.1 (spot X s q)) ↔
    ∀ j1 < s.J1, ∀ j2 < s.J2, ∀ a < s.A, ∀ card < L.cards, ∀ lane < 32, P j1 (L.part X s card j1 a j2 · lane) := by
  simp only [Layout.spots, mem_product, mem_range, Prod.forall]
  exact ⟨fun h j1 a j2 b i d card e lane f => h _ _ _ _ _ _ ⟨⟨(Layout.side_lt e).2, f⟩, (Layout.side_lt e).1, a, b, d⟩,
    fun h _ _ _ _ _ _ ⟨⟨a, b⟩, d, e, f, g⟩ => by simpa only [Layout.part_at a] using! h _ e _ f _ g _ (Layout.card_lt d a) _ b⟩
theorem sum_pages {M} [AddCommMonoid M] {L : Layout} {s : Slab} (one : s.J2 = 1) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ q ∈ L.spots s with P q.2.2.1, f q.1.1 q.1.2 q.2.1 (s.number q.2.2.1 q.2.2.2.1 q.2.2.2.2) =
      ∑ p ∈ range s.J1 with P p, ∑ q ∈ L.spots (s.page p), f q.1.1 q.1.2 q.2.1 ((s.page p).number q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  simp only [sum_filter, Layout.spots, sum_product, one, Slab.page, sum_range_one, sum_comm (t := range s.J1)]
  exact sum_congr rfl fun p _ => by split <;> simp [Slab.number, one]
theorem _root_.Readable.Stage.V.Lodged.found (h : x.Lodged n) (m : t ∈ x.tables) (e : Stage.region.V x t.toTable = some R) :
    R ∈ x.regions ∧ R.Fine ∧ R.toTable = t.toTable := by
  have a := List.mem_of_find?_eq_some e; obtain ⟨f, b, -⟩ := h.each R a; obtain ⟨u, d, k⟩ := List.mem_map.1 b
  refine ⟨a, f, ?_⟩
  rw [← k, List.inj_on_of_nodup_map h.apart.of_append_left.of_cons d m (by simpa [k] using List.find?_some e)]
theorem _root_.Readable.Stage.V.Lodged.nodup (h : x.Lodged n) : (x.regions.flatMap fun R => R.id :: R.ids).Nodup := by
  refine (List.map_append_flatMap_perm ..).nodup_iff.1 (h.apart.of_cons.sublist (.append_right ?_ _))
  rw [h.listed]; induction x.tables with
  | nil => exact .slnil
  | cons t l ih =>
    rw [List.filterMap_cons]; split; · exact ih.cons _
    rw [List.map_cons, show Region.V.id _ = t.toTable.id from of_decide_eq_true (List.find?_some ‹_› :)]; exact ih.cons₂ _
theorem Within.own {γ w} (h : Within x γ w) (m : t ∈ x.tables) : γ.θ t.toTable.id = x.layout.switch (x.decoded γ w) γ.ref t.toTable.id :=
  (congrFun h.switched _).trans (housed_off fun R a b => (List.nodup_append.1 h.lodged.1.apart).2.2 _ (.tail _ (List.mem_map_of_mem m)) _
    (List.mem_flatMap.2 ⟨R, a, b⟩) rfl)
theorem Within.viewed {γ w} (h : Within x γ w) (m : R ∈ x.regions) : R.Viewed γ.θ := h.switched ▸ housed_viewed h.lodged.1.nodup m
variable (x X θ t)
def stageGrams : V (List SecretV) := (Stage.region.V x t.toTable).elim
  (entryConstraints.V t.toTable (Table.rows.V t.toTable) (Table.chunks.V t.toTable : ℤ) >>= fun G => pure [G]) Region.entryConstraints.V
def gramsAt (k : ℕ) : Values := fun l => if InBox l [t.slab.rows, t.slab.rows] then x.layout.gramOf X (x.groups t)[k]! (l.getD 0 0) (l.getD 1 0) else 0
/-- Each column keeps the constraints of the table whose entries it holds. -/
def Ruling : Prop := let u := t.toTable; ∀ j1 < u.J1, ∀ j2 < u.J2, ∀ a < u.A, ∀ card < c, ∀ lane < 32,
  ((Stage.region.V x u).elim u fun R => R.members[R.kind j1]!).Keeps (Table.rows.V u) (u.slab.entry θ card j1 a j2 · lane)
/-- The table's entries are bits, and those of X. -/
def BitsOf : Prop := let u := t.toTable; ∀ j1 < u.J1, ∀ j2 < u.J2, ∀ a < u.A, ∀ card < c, ∀ lane < 32, ∀ row < Table.rows.V u,
  u.slab.entry θ card j1 a j2 row lane = x.layout.part X t.slab card j1 a j2 row lane ∧ Bit (u.slab.entry θ card j1 a j2 row lane)
variable {x X θ t}
theorem boxed_grams {xs : List SecretV} {s s'} (len : xs.length = (x.groups t).length) (sq : ∀ z ∈ xs, Squared s s' t.slab.rows z) {H} {X : H → _} {μ : H → _}
    (is : ∀ h, GramsAre xs (μ h) (gramsAt x t (X h))) : List.Forall₂ (fun g G => Squared s s' t.slab.rows G ∧
      ∀ h, Boxed (μ h) G fun l => x.layout.gramOf (X h) g (l.getD 0 0) (l.getD 1 0)) (x.groups t) xs :=
  List.forall₂_iff_get.2 ⟨len.symm, fun i a b => have q := sq _ (List.get_mem ..); ⟨q, fun h l => by
    rw [is h (xs.get ⟨i, b⟩, i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem b)), q.1, gramsAt, getElem!_pos (x.groups t) i a]; rfl⟩⟩
variable (laid : wellLaid.V x.tables x.A x.Y c x.sides x.rows ∧ x.layout.Ok ∧ x.layout.cards = c ∧ (x.sides = 1 ↔ x.plain.isSome)) (lodged : x.Lodged n)
include laid lodged
/-- **The entry constraints of a table of the stage.** -/
theorem makes_grams [Judge] (m : t ∈ x.tables) (plain : t.toTable.Plain) : ∃ D On, MakesGrams (stageGrams x t) (x.groups t).length t.slab.rows D On ∧
    (D → ∀ X θ, BitsOf x t θ X → (On (gramsAt x t X) ↔ Ruling x t θ)) := by
  obtain ⟨laid, ok, cards, -⟩ := laid
  have few := few_entries laid ok m plain; rw [← cards, ← card_spots] at few
  have key N (u : ℕ → Table.V) (kind : ℕ → ℕ) (kinds : ∀ j < t.slab.J1, kind j < N) X θ (bits : BitsOf x t θ X) (each : ∀ k < N, let S := {q ∈ x.layout.spots t.slab | kind q.2.2.1 = k}
      ((u k).slots * (u k).width ≤ t.slab.rows ∧ (u k).zeros ≤ (u k).width ∧ (u k).slots ≤ t.toTable.slots) ∧ (∃ n, #S ≤ n ∧ (u k).Definite n) ∧
      ∀ i j, x.layout.gramOf X (x.groups t)[k]! i j = ∑ q ∈ S, spot X t.slab q i * spot X t.slab q j) :
      (∀ k < N, (u k).OnGram t.slab.rows #{q ∈ x.layout.spots t.slab | kind q.2.2.1 = k} (gramsAt x t X k)) ↔ ∀ j1 < t.slab.J1, ∀ j2 < t.slab.J2, ∀ a < t.slab.A,
        ∀ card < c, ∀ lane < 32, (u (kind j1)).Keeps t.slab.rows (t.toTable.slab.entry θ card j1 a j2 · lane) := by
    have bit := (spots_iff (P := fun _ y => ∀ row < t.slab.rows, Bit (y row))).2 fun _ a _ b _ d _ e _ f _ g =>
      have k := bits _ a _ b _ d _ (cards ▸ e) _ f _ g; k.1 ▸ k.2
    refine .trans (b := ∀ q ∈ x.layout.spots t.slab, (u (kind q.2.2.1)).Keeps t.slab.rows (spot X t.slab q)) ?_
      ((spots_iff (P := fun j => (u (kind j)).Keeps t.slab.rows)).trans (cards ▸ forall₄_congr fun j a _ b => forall₄_congr fun _ d _ e => forall₂_congr fun _ f =>
        have k := (each _ (kinds j a)).1; have v := bits _ a _ b _ d _ (cards ▸ e) _ f
        ⟨.congr k.1 k.2.1 fun i g => (v i g).1, .congr k.1 k.2.1 fun i g => (v i g).1.symm⟩))
    rw [forall₂_congr fun k lt => let ⟨⟨a, b, d⟩, ⟨_, e, f⟩, g⟩ := each k lt
      have v i (p : i < t.slab.rows) j (q : j < t.slab.rows) : gramsAt x t X k [i, j] = _ := (if_pos (.cons p (.cons q .nil))).trans (g i j)
      Iff.trans ⟨.congr a b fun i p j q => (v i p j q).symm, .congr a b v⟩ (keeps_iff' (fun q a => bit q (mem_filter.1 a).1) a b f e
        ((Nat.mul_le_mul (card_filter_le ..) (by omega)).trans_lt few))]
    exact ⟨fun h q a => h _ (kinds _ (by simp [Layout.spots] at a; omega)) q (mem_filter.2 ⟨a, rfl⟩), fun h k _ q a => (mem_filter.1 a).2 ▸ h q (mem_filter.1 a).1⟩
  unfold stageGrams Ruling; unfold Stage.V.groups at key ⊢
  rcases e : Stage.region.V x t.toTable with _ | R <;> simp only [e, Option.elim] at key ⊢
  · refine ⟨_, _, fun s f even a G => wp_then (wp_entryConstraints _ _ _ f even plain.zeros.1 a (G 0)) fun z s' ⟨b, d, δ, g, u⟩ => wp_pure
      ⟨d, rfl, by simp, List.forall_mem_singleton.2 b, _, (δ <| · 0), g, fun μ y k => congrArg δ (k _ (.head _)), (u.1 <| · 0), u.2⟩, fun d X θ bits => ?_⟩
    refine .trans ?_ (key 1 (fun _ => t.toTable) 0 (fun _ _ => one_pos) X θ bits (fun _ k => Nat.lt_one_iff.1 k ▸ ⟨⟨slots_fit plain, plain.zeros.1, le_rfl⟩,
      ⟨_, (card_filter_le ..).trans_eq (card_spots.trans (by rw [cards]; rfl)), d⟩, by simp [Layout.gramOf, gram_eq]⟩))
    simp [card_spots, cards, Table.chunks.V]; rfl
  obtain ⟨-, f, is⟩ := lodged.found m e
  obtain ⟨J1, J2, slots, -⟩ : t.slab.J1 = R.labels.pages ∧ t.slab.J2 = 1 ∧ t.toTable.slots = 256 ∧ _ := by simpa [is] using! f.table.1
  have rows : t.slab.rows = 256 := (is ▸ (Fine.plain f).2 :)
  have count k : #{q ∈ x.layout.spots t.slab | R.kind q.2.2.1 = k} = 32 * c * R.toTable.A * #{p ∈ range R.labels.pages | R.kind p = k} := by
    have := sum_pages (L := x.layout) J2 (R.kind · = k) fun _ _ _ _ => 1
    simp only [sum_const, card_spots, smul_eq_mul, mul_one, Slab.page, J1, cards] at this
    rw [mul_comm, is]; exact this
  refine ⟨_, _, by simpa only [rows, Region.V.groups, List.length_map, List.length_range] using Fine.weighs f, fun d X θ bits => ?_⟩
  refine .trans (by simp only [count, rows]) (key (R.members.length + 1) (R.members[·]!) R.kind (fun j a => ?_) X θ bits fun k lt => and_assoc.1 ⟨?_, fun i j => ?_⟩)
  · unfold Region.V.kind; rcases u : R.labels.deal j; exacts [Nat.lt_succ_self _, (Fine.dealtAt f (J1 ▸ a) u).1.trans (Nat.lt_succ_self _)]
  · obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt; swap
    · rw [no_member]; exact ⟨⟨zero_le, le_rfl, zero_le⟩, _, le_rfl, nofun, rfl⟩
    obtain ⟨a, -, A, le, -⟩ := Fine.member f lt
    have fit := (le_ceilDiv_mul a.align).trans le
    refine ⟨⟨rows ▸ fit, a.zeros.1, slots ▸ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => ?_)).trans fit⟩, _,
      by rw [count, ← A]; exact Nat.mul_le_mul_left _ (Fine.pagesOf f lt).2, d _ (by simp [lt])⟩
    have := f.wide _ (member_mem lt); have al := a.align
    generalize R.members[k]! = u at z this al; simp [Table.rows.V, z, roundUp, ceilDiv] at this; omega
  · have := sum_pages (L := x.layout) J2 (R.kind · = k) fun a b d e => X a i b d e * X a j b d e
    simp only [Region.V.groups, Layout.gramOf, gram_eq, spot] at this ⊢
    rw [getElem!_pos (List.map ..) k (by simpa using lt), List.getElem_map, List.getElem_range, List.map_map, ← List.sum_toFinset _ (List.nodup_range.filter _)]
    convert this.symm using 2 <;> simp [List.toFinset_range]
/-- **A stage is clean** if its bits keep these constraints. -/
theorem clean_iff (viewed : ∀ R ∈ x.regions, R.Viewed θ ∧ clip (R.toTable.slab.shape c) (θ R.id) = θ R.id) (bits : ∀ t ∈ x.tables, BitsOf x t θ X) :
    x.Clean θ ↔ ∀ t ∈ x.tables, Ruling x t θ := by
  have bit (t : Placed.V) m : t.toTable.Columns θ fun y => ∀ row < Table.rows.V t.toTable, Bit (y row) := fun _ a _ b _ d _ e _ f _ g => (bits t m _ a _ b _ d _ e _ f _ g).2
  have paged t (m : t ∈ x.tables) R (e : Stage.region.V x t.toTable = some R) : R.Clean θ ↔ Ruling x t θ := by
    obtain ⟨a, f, is⟩ := lodged.found m e
    obtain ⟨J1, J2, -⟩ := Fine.sizes f
    obtain ⟨-, -, -, -, q, -⟩ := laid.2.1.each _ (List.mem_map_of_mem m)
    rw [Fine.clean_iff f (viewed R a).1 (viewed R a).2 ((Fine.plain f).2 ▸ is ▸ bit t m) (is ▸ q), Ruling]
    simp only [e, Option.elim]; simp only [← is, J1, J2, (Fine.plain f).2, Nat.lt_one_iff, forall_eq]
  refine ⟨fun h t m => ?_, fun h => ⟨fun t m => ?_, fun R m => ?_⟩⟩
  · rcases e : Stage.region.V x t.toTable with _ | R; swap; · exact (paged t m R e).1 (h.2 R (lodged.found m e).1)
    exact fun _ a _ b _ d _ f _ g => e ▸ (h.1 t m _ a _ b _ d _ f _ g).2
  · rcases e : Stage.region.V x t.toTable with _ | R; swap
    · obtain ⟨-, f, is⟩ := lodged.found m e; exact is ▸ (Fine.clean f ((paged t m R e).2 (h t m))).1
    exact fun _ a _ b _ d _ f _ g => ⟨bit t m _ a _ b _ d _ f _ g, by simpa only [e] using! h t m _ a _ b _ d _ f _ g⟩
  · obtain ⟨t, a, e⟩ := List.mem_filterMap.1 (lodged.listed ▸ m); exact (paged t a R e).2 (h t a)
end Readable.Direct
