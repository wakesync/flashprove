-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Root A: from here on terms speak of the decoded matrix. -/
import Direct.StageSeats
import Direct.QuerySteps
import Direct.QueryFold
import Direct.StageLaid
import Direct.Sheet
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand
variable [Setting] {γ γ' : Ghost} {w w' : All} {r : F} {x : Stage.V}
local notation "c" => cardCount
theorem has_keep {S : Stages.V} {t id : ℕ} {y z} : Stages.V.Has { S with rowValues := S.rowValues.alter t fun l => some (l.getD [] ++ [z]) } id y ↔
    S.Has id y ∨ id = t ∧ y = z := by
  simp only [Stages.V.Has, Assoc.get?_alter]; split
  · subst id; cases S.rowValues[t]? <;> simp
  · simp [*]
/-- Row values get the meaning that they have in θ. -/
def Ghost.reread (γ : Ghost) (S : Stages.V) (θ : Tabs F) : Meanings := fun k =>
  if h : ∃ y, (∃ id, S.Has id y) ∧ y.z.key = k then h.choose.read θ else γ.μ k
section
variable (h : γ.Fine w) (θ : Tabs F)
include h
theorem reread_even (k) (e : Even k) : γ.reread w.1 θ k = γ.μ k := dif_neg fun ⟨y, ⟨id, m⟩, u⟩ => by
  have := (h.rows id y m).2.1.z.2.1; rw [Nat.even_iff] at e; omega
theorem reread_same (same : ∀ id y, w.1.Has id y → θ id = γ.θ id) : γ.reread w.1 θ = γ.μ := funext fun k => by
  unfold Ghost.reread; split; swap; · rfl
  obtain ⟨⟨id, m⟩, e⟩ := ‹∃ _, _›.choose_spec; have := h.rows _ _ m
  rw [← congrArg γ.μ e, this.2.1.means]
  simp only [RowValues.V.read, Slab.read, Slab.entry, Table.V.slab, this.1, same _ _ m]
theorem Ghost.Fine.reread (ref debt) : Ghost.Fine { γ with μ := γ.reread w.1 θ, θ, ref, debt } w := by
  obtain ⟨low, signs⟩ := h.low.even (reread_even h θ)
  refine ⟨low, h.base, h.plain, fun id y m => ?_, ?_⟩
  · obtain ⟨a, b, d⟩ := h.rows id y m
    have e : ∃ z, (∃ id, w.1.Has id z) ∧ z.z.key = y.z.key := ⟨y, ⟨id, m⟩, rfl⟩
    exact ⟨a, { b with means := (dif_pos e).trans (let ⟨⟨_, u⟩, v⟩ := e.choose_spec; congrArg (·.read θ) (d _ _ u v.symm).symm) }, d⟩
  have := h.onU; revert this; show _ → w.1.onU.elim _ _; cases w.1.onU; · exact id
  exact Exists.imp fun L => Exists.imp fun H u => { u with worth := by simpa only [signs, SecretV.at, reread_even h θ _ u.u.1] using u.worth }
/-- Step 2, for the copies. -/
theorem wp_foldCopies {copies : List Copy.V} {f : Folded.V}
    (of : ∀ y ∈ copies, 0 < w.2.d.queries.size ∧ y.Of f.tables w.last.g (w.2.d.queries.size - 1) ∧ w.last.toFolded = f) :
    wp (forIn copies PUnit.unit fun y _ => StateT.lift (StateT.lift (foldsToU.V y f)) >>= fun z => keep.V y.whole z >>= fun _ => pure (.yield ⟨⟩)) w
      fun _ w' => ∃ μ, γ.Step w r { γ with μ } w' r (∀ y ∈ copies, y.Picks w.last (w.last.u γ.μ) (y.fold w.last.toFolded γ.θ)) ∧
        (∀ k, Even k → μ k = γ.μ k) ∧ ∀ id z, w'.1.Has id z → w.1.Has id z ∨ ∃ y ∈ copies, y.whole.id = id := by
  refine wp_for (fun (l : List Copy.V) w' => ∃ μ, γ.Step w r { γ with μ } w' r (∀ y ∈ l, y.Picks w.last (w.last.u γ.μ) (y.fold w.last.toFolded γ.θ)) ∧
    (∀ k, Even k → μ k = γ.μ k) ∧ ∀ id z, w'.1.Has id z → w.1.Has id z ∨ ∃ y ∈ l, y.whole.id = id) ⟨γ.μ, by simpa using Ghost.Step.refl h, fun _ _ => rfl, fun _ _ => .inl⟩ ?_
  rintro l y _ v rfl ⟨ν, st, even, has⟩
  set γ' := { γ with μ := ν }
  obtain ⟨pos, of, rfl⟩ := of y (by simp); obtain ⟨k, last⟩ := st.later.last; have size := st.later.riders.2.2.2; have f := st.fine
  refine wp_bind (wp_fromD (wp_mono (wp_foldsToU (q := { w.last with onCopies := k }) f.low.d (by omega) (size ▸ last) of f.low.o.state.1 γ.θ γ'.μ
    (v.2.o.worth γ'.μ + r + γ'.onU + Iowed v.2.i γ'.μ)) ?_))
  rintro z _ ⟨d, s, gain, rfl, ⟨fine, alike, table, secret, δ, g, -⟩, -, keeps, luck⟩
  set μ := Function.update γ'.μ z.z.key (y.whole.slab.read c z.weight γ.θ)
  have ev k (e : Even k) : μ k = γ'.μ k := Function.update_of_ne (by rw [Nat.even_iff] at e; omega) ..
  have n := count_le f.low.o g.keeps
  obtain ⟨o₁, o₂, o₃⟩ := stable f.low.o g.fine g.pending n fun k e _ => ev k e
  obtain ⟨i₁, i₂, i₃, -⟩ := index_stable (o' := v.2.o) f.low.i keeps rfl
  obtain ⟨b₁, b₂⟩ := binary_stable f.low.b keeps n
  have u : Queries.V.u { w.last with onCopies := k } γ'.μ = w.last.u γ.μ := by
    simp only [Queries.V.u, SecretV.at, γ', even _ (Nat.even_iff.2 (h.low.d.2 w.last (get_mem (by omega))).1)]
  have step := st.trans (f.stepLow (v := (v.2.b, d, v.2.i, v.2.o, s)) (r := r) (r' := r) ⟨keeps, n, rfl, fun _ => rfl, fun _ => rfl, fun j q m => ?_,
    alike.2.2 ▸ fun _ => id, fun _ m => ⟨m, rfl⟩⟩ alike.1 ⟨o₁, i₁, fine, b₁⟩ fun ⟨a, b, e⟩ =>
      (luck sure (by linear_combination a.1 - o₂ - i₂)).imp_left fun a' => ⟨⟨by linear_combination a', o₃.1 a.2⟩, i₃.1 b, b₂.1 e⟩)
  swap
  · obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.1 m; obtain ⟨l, e⟩ := alike.2.1 j
    exact ⟨l, by rwa [Array.getElem?_eq_getElem (alike.1 ▸ lt), ← getElem!_pos, ← getElem!_pos, Option.some.injEq]⟩
  unfold keep.V; wp_steps
  refine ⟨rfl, _, ⟨{ step.later with }, { step.fine with rows := fun id a m => ?_ }, fun a => (step.holds a).imp_right fun a =>
    List.forall_mem_append.2 ⟨a.1, List.forall_mem_singleton.2 (u ▸ a.2)⟩⟩, fun k e => (ev k e).trans (even k e), fun id a m => ?_⟩
  · have old id a (m : v.1.Has id a) : a.z.key ≠ z.z.key := fun e => secret.2.2.2.1 (e ▸ (f.rows id a m).2.1.z.2.2.1)
    rcases has_keep.1 m with m | ⟨rfl, rfl⟩
    · exact (step.fine.rows id a m).imp_right (.imp_right fun b id' a' m' e => (has_keep.1 m').elim (b id' a' · e) fun p => (old id a m (p.2 ▸ e)).elim)
    · exact ⟨congrArg _ table.1, ⟨⟨secret.2.1, secret.2.2.1, secret.2.2.2.2, table.1 ▸ secret.1⟩,
        by rw [RowValues.V.read, table.1, st.later.same.1]; exact Function.update_self ..⟩,
        fun id' a' m' e => (has_keep.1 m').elim (fun p => (old _ _ p e.symm).elim) (·.2.symm)⟩
  · rcases has_keep.1 m with m | ⟨rfl, -⟩
    · exact (has id a m).imp_right (.imp fun _ p => ⟨List.mem_append_left _ p.1, p.2⟩)
    · exact .inr ⟨y, by simp, rfl⟩
end
theorem wp_iteThen {M S α β} [Monad M] [Layer M S] {p} [Decidable p] {a b : M α} {f : α → M β} {s} (P) {Q} (h : p → wp a s P) (h' : ¬p → wp b s P)
    (g : ∀ a s', P a s' → wp (f a) s' Q) : wp (if p then a >>= f else b >>= f) s Q := 
  wp_ite (fun e => wp_then (h e) g) fun e => wp_then (h' e) g
theorem fits_of : ∀ A ∈ matrices, ∀ n ≤ 8, n ∣ 64 → A.Fits n := by decide +kernel
theorem wp_pickMatrix [Judge] {n} {s : State} : wp (pickMatrix.V n) s fun A s' => s' = s ∧ A ∈ matrices ∧ n ≤ A.places := by
  unfold pickMatrix.V; wp_steps; rename_i l
  obtain _ | ⟨i, _ | _⟩ := l <;> try exact wp_fail
  exact wp_elim (fun _ => wp_fail) fun A e => wp_bind (wp_require fun a => wp_pure ⟨rfl, List.mem_of_getElem? e, of_decide_eq_true a⟩)
theorem wp_syndromeTable [Judge] {A sides rows most last} {s : State} (fine : s.Fine) : wp (syndromeTable.V A sides rows most last) s fun Y s' =>
    Gains s s' 0 ∧ Y.Plain ∧ Y.hashed ∧ Y.J1 = 1 ∧ s.count ≤ Y.id ∧ Y.id < s'.count ∧ Y.rules = [] ∧ Y.zeros = 0 := by
  unfold syndromeTable.V; wp_steps
  exact wp_fresh fun n le => wp_pure ⟨fine.more (by omega), ⟨rfl, (absurd rfl ·), four_pos, Nat.zero_le _, nofun⟩, rfl, rfl, le, n.lt_succ_self, rfl, rfl⟩
/-- The references: the caller's, gathered in prescribed regions, and for other riders the bits under the roots. -/
def Ghost.refs (γ : Ghost) (x : Stage.V) (ref : Tabs F) : Tabs F := fun id => if id ≺ γ.base then ref id else
  (x.regions.find? fun R => R.id = id ∧ R.toTable.hashed = false).elim
    (((x.Y :: x.tables.map (·.toTable)).find? (·.id = id)).elim 0 (·.under γ.Ω)) (·.gather ref)
def Ghost.switch (γ : Ghost) (w : All) (x : Stage.V) (ref : Tabs F) : Ghost :=
  let R := γ.refs x ref; let θ := housed x.regions (x.layout.switch (x.decoded { γ with θ := R, ref := R } w) R)
  { γ with μ := γ.reread w.1 θ, θ, ref := R, debt := x.Clean θ ∧ Shown x.tables w.1.copies w.last γ.Ω θ γ.ref }
/-- The sizes of a stage, and its new tables. -/
structure StageSized (x : Stage.V) (tables out : List Table.V) (γ : Ghost) (w : All) : Prop
    extends Berthed x tables out w.1 w.1.regions γ.base w.2.s.count where
  laid : wellLaid.V x.tables x.A x.Y c x.sides x.rows ∧ x.layout.Ok ∧ x.layout.cards = c ∧ (x.sides = 1 ↔ x.plain.isSome)
  matrix : w.2.i.signs.isSome ∧ x.A ∈ matrices ∧ x.A.Fits c ∧ x.numbers ≤ x.A.places
  (ok : ∀ t ∈ tables, t.Housable ∧ t.id ≺ γ.base) (alone : x.plain.isSome → tables = [])
  Y : x.Y.Plain ∧ x.Y.hashed ∧ x.Y.J1 = 1 ∧ γ.base ∌ x.Y.id ∧ x.Y.id < w.2.s.count ∧ x.plain.elim (Table.asHashed.V x.Y ∈ w.2.b.hashed)
    fun words => words.places = x.Y.A ∧ words.width = x.rows * 32 ∧ Even words.key ∧ w.2.s.Fixed words.key
theorem Between.same (h : Between γ w) {y} (m : y ∈ w.1.copies) : y.pieces.id = y.whole.id ∧ y.pieces.hashed := by
  obtain ⟨-, of, -⟩ := h.copies y m; obtain ⟨k, -, e, -⟩ := of.pieces; rw [e]; exact ⟨rfl, of.whole.2.1⟩
theorem Between.riders (h : Between γ w) : ∀ t ∈ w.1.copies.map (·.pieces) ++ w.1.syndromes, t.Plain ∧ t.hashed ∧ γ.base ∌ t.id ∧ t.id < w.2.s.count :=
  List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun y m => let ⟨_, _, a, b, d, _⟩ := h.copies y m; ⟨a, (h.same m).2, (h.same m).1 ▸ ⟨b, d⟩⟩,
    fun t m => let ⟨a, b, d, e, _⟩ := h.syndromes t m; ⟨a, b, d, e⟩⟩
namespace StageSized
variable {tables out ref} (z : StageSized x tables out γ w) (h : Between γ w) (fine : γ.Fine w)
include z
theorem distinct : ((x.Y :: x.tables.map (·.toTable)).map (·.id)).Nodup ∧ ∀ t ∈ x.Y :: x.tables.map (·.toTable), ∀ R ∈ x.regions, t.id ∉ R.ids := by
  have := List.nodup_append.1 (show ((x.Y :: x.tables.map (·.toTable)).map (·.id) ++ _).Nodup by rw [List.map_cons, List.map_map]; exact z.lodged.apart)
  exact ⟨this.1, fun t m R a b => this.2.2 _ (List.mem_map_of_mem m) _ (List.mem_flatMap.2 ⟨R, a, b⟩) rfl⟩
theorem pieces {y} (m : y ∈ w.1.copies) : y.pieces ∈ x.tables.map (·.toTable) := by simp [z.all, List.mem_map_of_mem m]
omit z in
theorem other {id} (n : ¬x.Closes id) : (γ.switch w x ref).θ id = γ.refs x ref id :=
  (housed_off fun R m a => n (.inr ⟨R, m, a⟩)).trans (Layout.switch_other (List.forall_mem_map.2 fun t m e => n (.inl ⟨t, m, e⟩)))
theorem low {id} (lt : id ≺ γ.base) (n : ∀ t ∈ tables, t.id ≠ id) : (γ.switch w x ref).θ id = γ.refs x ref id :=
  other fun a => let ⟨t, m, e⟩ := z.seats.only id lt a; n t m e
theorem rooted {t} (m : t ∈ x.Y :: x.tables.map (·.toTable)) (u : t.hashed) (le : γ.base ∌ t.id) : t.Refers γ.Ω (γ.refs x ref) := by
  have one := List.inj_on_of_nodup_map z.distinct.1
  rw [Table.V.Refers, if_pos u, Ghost.refs, if_neg le.not_gt, List.find?_eq_none.2 fun R a b => by
      have b := of_decide_eq_true b; simp [one (.tail _ (z.lodged.each R a).2.1) m b.1, u] at b,
    (find_by (·.id = t.id) fun _ a _ b p q => one a b (p.trans q.symm)).2 ⟨m, rfl⟩]; rfl
include fine in
theorem gathered {R} (m : R ∈ x.regions) (free : R.toTable.hashed = false) : γ.refs x ref R.id = R.gather (γ.refs x ref) := by
  obtain ⟨a, -, b⟩ := (z.mem R m).resolve_left (by simp [free])
  rw [Fine.gather_congr (θ := ref) (z.lodged.each R m).1 (List.forall_mem_map.2 fun u k => if_pos (z.ok u (b free u k).1).2), Ghost.refs,
    if_neg (fine.plain.each R (List.mem_append_right _ a)).2.1.not_gt, (find_by (fun u : Region.V => u.id = R.id ∧ u.toTable.hashed = false)
      fun _ a _ b p q => same_region z.apart a b (p.1.trans q.1.symm)).2 ⟨m, rfl, free⟩]; rfl
include h
theorem kinds {t} (m : t ∈ x.tables) : let t := t.toTable; t.Plain ∧ (tables = [] → t.hashed) ∧
    (t ∈ tables ∧ t.paged = none ∨ γ.base ∌ t.id ∧ (t.hashed = false → ∃ R ∈ x.regions, t = R.toTable)) := by
  obtain a | a := List.mem_append.1 (z.all ▸ List.mem_map_of_mem (f := Placed.V.toTable) m)
  · obtain a | ⟨R, a, e, b⟩ := z.cases _ a
    · exact ⟨(housable_iff a.2).1 (z.ok _ a.1).1, fun e => by simp [e] at a, .inl a⟩
    · exact ⟨e ▸ (Fine.plain (z.lodged.each R a).1).1, b.2, .inr ⟨b.1, fun _ => ⟨R, a, e⟩⟩⟩
  · simp [h.riders _ a]
theorem once : (w.1.copies.map (·.whole.id)).Nodup ∧ ∀ t ∈ out ++ w.1.syndromes, ∀ y ∈ w.1.copies, y.whole.id ≠ t.id := by
  have := z.distinct.1.of_cons
  rw [z.all, List.map_append, List.map_append, List.map_map, List.map_congr_left (f := _ ∘ _) fun y m => (h.same m).1] at this
  simp only [List.nodup_append, List.mem_append, List.mem_map] at this ⊢
  exact ⟨this.2.1.1, fun t m y u => m.elim (fun m => (this.2.2 _ ⟨t, m, rfl⟩ _ (.inl ⟨y, u, rfl⟩)).symm) fun m => this.2.1.2.2 _ ⟨y, u, rfl⟩ _ ⟨t, m, rfl⟩⟩
variable (refs : ∀ t ∈ tables, t.Refers (γ.roots w) ref)
include fine refs
theorem given {t} (m : t ∈ tables) (k : t.hashed → t.paged = none) : t.Refers γ.Ω (γ.refs x ref) := by
  have : γ.refs x ref t.id = ref _ := if_pos (z.ok _ m).2
  have r := refs t m
  simp only [Table.V.Refers, Table.V.Columns, Slab.entry, Table.V.slab, this] at r ⊢
  split_ifs at r ⊢ with u; swap; · exact r
  obtain ⟨-, -, a⟩ | ⟨R, a, -, -, v, b, e, -⟩ := z.own t m
  · exact r.trans (under_congr (Hashes.bits_congr (congrArg (Option.elim · _ _) (home_none a))))
  · simpa [(of_cut e).2.2.2.1, k u] using ((z.lodged.each R a).1.each b).2
theorem within (held : ∀ t ∈ x.tables, t.toTable.hashed → Table.asHashed.V t.toTable ∈ w.2.b.hashed) : Within x (γ.switch w x ref) w := by
  obtain ⟨a, b, d, e, f, k⟩ := z.Y
  have y : (γ.switch w x ref).θ x.Y.id = γ.refs x ref x.Y.id :=
    other (·.elim (fun ⟨t, m, e⟩ => (z.new t m).ne e) fun ⟨R, m, e⟩ => z.distinct.2 _ (.head _) R m e)
  refine ⟨z.laid, z.matrix, fun t m => ⟨(z.kinds h m).1, ?_, (z.new t m).ne, held t m⟩, ⟨a, b, d, e, f, ?_⟩, ?_,
    ⟨z.lodged, fun _ => z.gathered fine⟩, fun l t m => (z.kinds h m).2.1 (z.alone l)⟩
  · obtain u | ⟨u, v⟩ := (z.kinds h m).2.2; · exact z.given h fine refs u.1 fun _ => u.2
    cases n : t.toTable.hashed; swap; · exact z.rooted (.tail _ (List.mem_map_of_mem m)) n u
    obtain ⟨R, p, q⟩ := v n; rw [q] at n ⊢
    exact Fine.refers (z.lodged.each R p).1 n (z.gathered fine p n) fun s i => have := ((z.mem R p).resolve_left (by simp [n])).2.2 n s i
      ⟨this.2, z.given h fine refs this.1 (by simp [this.2])⟩
  · revert k; cases x.plain; swap; · exact id
    exact fun k => ⟨k, (if_pos b).mpr (y.trans ((if_pos b).mp (z.rooted (.head _) b e)))⟩
  · refine congrArg (housed _ <| x.layout.switch · _) (congrArg₂ (fun σ Y => (x.A.checks Setting.string c σ x.sides).decoded x.layout _ _ Y)
      (fine.low.even (reread_even fine _)).2.symm ?_)
    funext card row lane; unfold Stage.V.sums; revert k; cases x.plain
    · exact fun _ => by simp only [Option.elim]; unfold Layout.spelled; exact y ▸ rfl
    · exact fun k => by simp only [Option.elim, Ghost.switch, reread_even fine _ _ k.2.2.1]
/-- If the decoded matrix is the reference and the copies are right, the claim held before. -/
theorem back {owed : Tabs F → F} (same : ∀ id, id ≺ γ.base → ∀ y, w.1.Has id y → ref id = γ.θ id) : let γ' := γ.switch w x ref
    γ'.Holds w (r + owed γ'.θ) → (∀ y ∈ w.1.copies, y.Picks w.last (w.last.u γ'.μ) (y.fold w.last.toFolded γ'.θ)) →
    (∀ t ∈ tables, t.hashed → γ'.θ t.id = γ'.ref t.id) ∧ ((∀ t ∈ tables, ∀ y, w.1.Has t.id y → γ'.θ t.id = γ'.ref t.id) → owed γ'.θ = owed γ.θ →
      (∀ y ∈ w.1.copies, y.source.isSome → y.Is w.last γ'.θ γ.ref) → γ.Holds w (r + owed γ.θ)) := by
  intro γ' ⟨holds, _, shown, prints⟩ picks
  have bits t (m : t ∈ out ++ w.1.syndromes) (u : t.hashed) : γ'.θ t.id = t.under γ.Ω := by
    obtain ⟨s, k, rfl⟩ := List.mem_map.1 (show t ∈ x.tables.map (·.toTable) by rw [z.all]; simp only [List.mem_append] at *; tauto)
    exact (if_pos u).mp (shown s k u ((z.once h).2 _ m))
  refine ⟨fun t m u => ?_, fun agree owes is => ?_⟩
  · obtain ⟨a, p, -⟩ | ⟨R, a, b, d, s, f, g, k⟩ := z.own t m
    · exact (bits t (by simp [a]) u).trans ((if_pos u).mp (z.given h fine refs m fun _ => p)).symm
    have G := (z.lodged.each R a).1; obtain ⟨lt, e⟩ := G.idx f; obtain ⟨id, -, -, -, g'⟩ := of_cut g
    have v : γ'.θ _ = R.view (γ'.θ _) _ := housed_viewed z.apart a _ lt
    have n := (z.ok t m).1.bare ((of_cut g).2.2.2.1 ▸ (G.each f).2)
    rw [bits R.toTable (by simp [d]) (k ▸ u), under_plain G.table.2.2.1, ← Fine.bits G (by rw [e, home_some fine.plain.regions b (List.mem_map_of_mem f)]) lt, e, id,
      g' ((G.each f).1.bare (G.each f).2) n, ← under_plain n] at v
    exact v.trans ((if_pos (z.ok t m).2).trans ((if_pos u).mp (refs t m))).symm
  have below id (lt : id ≺ γ.base) y (u : w.1.Has id y) : γ'.θ id = ref id := Eq.trans (if e : ∃ t ∈ tables, t.id = id then let ⟨t, m, e⟩ := e; e ▸ agree t m y (e ▸ u)
    else z.low lt fun t m n => e ⟨t, m, n⟩) (if_pos lt)
  have μ : γ'.μ = γ.μ := reread_same fine _ fun id y m => (h.rows id y m).elim (fun lt => (below id lt y m).trans (same id lt y m))
    fun ⟨Y, u, e⟩ => let ⟨_, a, _, _, _, b⟩ := h.syndromes Y u; e ▸ (bits Y (by simp [u]) a).trans ((if_pos a).mp b).symm
  rw [owes, μ] at holds
  obtain ⟨L, lies, pays⟩ := h.pays
  refine ⟨holds, pays fun y m => ⟨_, μ ▸ picks y m, ?_⟩⟩
  obtain ⟨pos, of, -, -, -, e, each⟩ := h.copies y m
  rw [← e] at of lies ⊢
  refine fold_is of (lies (List.ne_nil_of_mem m)) (fine.low.d.1.1 w.last (get_mem (by omega))).g
    (if n : y.source = none then prints y m n else is y m (Option.isSome_iff_ne_none.2 n)) fun t u card a j1 b i d j2 f row g lane k => ?_
  obtain ⟨one, n, -⟩ := of.own t u; obtain ⟨q, v, rfl⟩ := List.map_eq_singleton_iff.1 one
  exact (((if_neg (by simp [n])).mp (each q (by simp [v])).2.1).2 j1 b j2 f i d card a lane k row g).2
end StageSized
theorem laid_apart {ts a b d e} (ok : Layout.Ok ⟨a, b, d, e, (numbered.V ts).map (·.slab)⟩) : (ts.map (·.id)).Nodup := by
  rw [← numbered_tables ts, List.map_map]; exact List.pairwise_map.2 ((List.pairwise_map.1 ok.apart).imp And.left)
theorem laid_early {tables laid : List Table.V} {new : List Region.V} (h : laid.all fun t => t.paged.isNone ∨ t.id ∉ tables.map (·.id))
    (sub : ∀ R ∈ new, R.members ⊆ laid) (fine : ∀ R ∈ new, R.Fine) : ∀ t ∈ tables, ∀ R ∈ new, t.id ∉ R.ids := fun t m R a b => by
  obtain ⟨u, d, e⟩ := List.mem_map.1 b
  exact (of_decide_eq_true (List.all_eq_true.1 h u (sub R a d))).elim (by simpa using Option.isSome_iff_ne_none.1 ((fine R a).each d).2) (· (e ▸ List.mem_map_of_mem m))
/-- **Root A.** The caller names the references, given the bits under the roots, and what it owes on the tables. -/
theorem wp_beginWith {tables laid} {last : Bool} (fine : γ.Fine w) (h : Between γ w) (ref : Hashes → Tabs F) (owed : Tabs F → F)
    (plain : (∀ t ∈ tables, t.Housable ∧ t.id ≺ γ.base) ∧ Enter laid γ.base)
    (refs : ∀ Ω : Hashes, (∀ h, w.Held h → Ω.bits h = (γ.roots w).bits h) → (∀ t ∈ tables, t.Refers Ω (ref Ω)) ∧
      ∀ id, id ≺ γ.base → ∀ y, w.1.Has id y → ref Ω id = γ.θ id)
    (alone : last → tables = [] := by simp) :
    wp (beginStage.V tables laid last) w fun x w' => ∃ γ', w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧ γ'.Fine w' ∧ Begun x γ' w' ∧ w'.1.Open (x.Opens γ') ∧
      γ'.base = γ.base ∧ x.plain.isSome = last ∧ w'.1.copies = w.1.copies ∧ w'.2.d.queries.size = w.2.d.queries.size ∧
      x.Seats tables w.1 γ.base ∧ (γ.Rooting w γ' w' ∧ ∀ t ∈ laid, w'.Held (Table.asHashed.V t)) ∧
      (∀ id, id ≺ γ.base → γ'.ref id = ref (γ'.roots w') id ∧ ((∀ t ∈ tables, t.id ≠ id) → γ'.θ id = γ'.ref id) ∧ ∀ y, w'.1.Has id y → w.1.Has id y) ∧
      (γ'.Holds w' (r + owed γ'.θ) → x.Clean γ'.θ ∧ (∀ t ∈ tables, t.hashed → γ'.θ t.id = γ'.ref t.id) ∧
        ((∀ t ∈ tables, ∀ y, w.1.Has t.id y → γ'.θ t.id = γ'.ref t.id) → owed γ'.θ = owed γ.θ →
          (∀ y ∈ w.1.copies, y.source.isSome → y.Is w.last γ'.θ γ.ref) →
          γ.Holds w (r + owed γ.θ))) := by
  unfold beginStage.V
  refine wp_then (wp_commitSigns (r := r + owed γ.θ) fine) ?_
  rintro _ ⟨_, w₁⟩ ⟨μ₁, s₁, rfl, -, -, signs⟩
  obtain ⟨plain, plain'⟩ := plain
  wp_steps; rename_i late
  replace s₁ : γ.Step w _ _ ({ w.1 with begun := w.1.begun + 1 }, w₁) _ := ⟨{ s₁.later with }, { s₁.fine with onU := ?_ }, s₁.holds⟩
  swap; · have := s₁.fine.onU; exact this
  refine wp_mono (wp_lodge (r := r + owed γ.θ) s₁.fine (.inl plain)) ?_; rintro out _ ⟨new, s₀, rfl, k₁, root, L⟩
  replace root := s₁.later.rooting.trans root
  replace s₁ := Ghost.Step.lodge (w := w) s₁ k₁
  set w₀ := w.lodge (new ++ w.1.regions)
  wp_use wp_pickMatrix; rintro A _ ⟨rfl, listed, room⟩
  wp_use wp_syndromeTable s₁.fine.low.o.state.1; rintro Y s ⟨g, Y₁, Y₂, Y₃, Y₄, Y₅, -⟩
  wp_steps; rename_i laid' _
  replace root := root.trans (s₁.fine.gains g 0).later.rooting
  have s₂ := s₁.trans (by simpa using s₁.fine.gains g (r + owed γ.θ))
  refine wp_iteThen (fun l v => ∃ μ, γ.Rooting w { γ with μ } v ∧ γ.Step w₀ (r + owed γ.θ) { γ with μ } v (r + owed γ.θ) ∧ v.1.rowValues = w.1.rowValues ∧ v.2.i.signs.isSome ∧
    Y.id < v.2.s.count ∧ l.head?.isSome = last ∧ ∀ y ∈ l.head?, y.places = Y.A ∧ y.width = Y.J2 * Table.rows.V Y / A.width * 32 ∧ Even y.key ∧ v.2.s.Fixed y.key)
    (fun e => wp_mono (s₂.fine.spec spec_commitWords (r + owed γ.θ)) ?_) (fun e => wp_pure ⟨_, root, { s₂ with holds a := ⟨(s₂.holds a).1, trivial⟩ }, rfl, signs, Y₅, by simpa using e, nofun⟩) ?_
  · rintro l _ ⟨μ, o, s, rfl, ⟨-, -, a, b⟩, st⟩
    obtain ⟨y, rfl, a'⟩ := List.map_eq_singleton_iff.1 a; have := b y (.head _)
    exact ⟨μ, root.trans st.later.rooting, by simpa using s₂.trans (by simpa using st), rfl, signs, Y₅.trans_le st.later.low.count, e.symm,
      fun _ m => Option.some.inj m ▸ ⟨(Prod.mk.inj a').1, (Prod.mk.inj a').2, this.1, this.2.1⟩⟩
  rintro l v ⟨μ, root, s₃, rows, signs, Y₅, some, words⟩
  refine wp_then (wp_hashRegions (r := r + owed γ.θ) s₃.fine plain') fun _ _ k => wp_then k ?_
  rintro _ _ ⟨Ω, new', b, s, rfl, s₄, root', held, held₂, sub⟩
  replace root := root.trans root'
  replace Y₅ := Y₅.trans_le s₄.later.low.count
  replace words y m := (words y m).imp_right (And.imp_right (And.imp_right fun a => (s₄.later.low.keeps _ a).1))
  replace s₄ := Ghost.Step.lodge (w := w) s₃ s₄
  set u := (v.lodge (new' ++ v.1.regions)).withB b v.2.o s; set δ : Ghost := { γ with μ, Ω }
  have has id y : u.1.Has id y ↔ w.1.Has id y := by unfold Stages.V.Has; rw [← rows]; rfl
  have k : Between δ u := h.lodge fine s₄.later rows
  obtain ⟨before : _ = w.1.before, copies : _ = w.1.copies, syndromes : _ = w.1.syndromes, size⟩ := s₄.later.riders
  obtain ⟨r₁, r₂⟩ := refs (δ.roots u) fun t m => (root t m).2
  obtain ⟨ok, cards, -⟩ := (wellLaid_ok laid' (by split <;> simp)).1 _ rfl
  set ts := numbered.V (out ++ (w.1.copies.map (·.pieces) ++ w.1.syndromes))
  generalize rs : List.filterMap _ out ++ _ = Rs
  let x (p q) : Stage.V := ⟨ts, if last then 1 else 2, roundUp (ts.map fun t => Table.chunks.V t.toTable * Table.blocks.V t.toTable * block).sum
    (c * 2 * block), Y.J2 * Table.rows.V Y / A.width, A, Y, l.head?, p, q, Rs⟩
  have base := s₁.fine.base
  have z p q : StageSized (x p q) tables out δ u := by
    have := of_decide_eq_true laid'
    refine ⟨(show u.1.regions = _ from congrArg (new' ++ ·) s₃.later.regions.1).symm ▸ (L.seated (S := w₀.1) (x := x p q) rfl s₁.fine.plain h.lodged 
        (fun t m => ⟨(plain t m).2.trans_le base, fun _ => (plain t m).2⟩) Y₄
        (fun t m => (h.riders t m).2.imp_right (.imp_right (·.trans_le s₁.later.low.count))) (numbered_tables _) (laid_apart ok) rs.symm).more
        (Y₄.trans Y₅.le) (laid_early late sub fun R m => (s₄.fine.plain.each R (by simp [u, All.withB, m])).1) ⟨copies, syndromes, s₄.later.regions.2⟩,
      ⟨laid', ok, cards, by cases last <;> simp [x, some]⟩, ⟨signs, listed, fits_of A listed _ this.2.2.2.1.1 this.1, room⟩,
      plain, fun e => alone (some ▸ e), Y₁, Y₂, Y₃, base.lacks Y₄, Y₅, ?_⟩
    show l.head?.elim _ _; revert some words; cases l.head?
    · rintro rfl -; exact held Y (by simp)
    · exact fun _ a => a _ rfl
  let ε := δ.switch u (x default none) (ref (δ.roots u)); have f : ε.Fine u := s₄.fine.reread ..
  refine wp_bind (wp_fromP (wp_mono (wp_drawChain (L := (x default none).layout) rfl cards (cards ▸ ok.cards) ((x default none).decoded ε u) (2 ^ 49)) ?_))
  rintro p _ ⟨⟨a, d, rfl⟩, drawn⟩
  have s₅ : ε.Step u (r + owed ε.θ) ε (u.withO u.2.o (u.2.s.at a d)) (r + owed ε.θ) := by
    simpa using f.gains ((Gains.refl f.low.o.state.1).to_at a d) (r + owed ε.θ)
  have z₀ := z default none
  have apart := z₀.distinct.1.of_cons; rw [List.map_map] at apart
  rw [← copies, ← before]
  refine wp_then (wp_stagePrint (r := r + owed ε.θ) s₅.fine ε.θ γ.ref apart (fun t m => ?_) (fun y m => ?_) (z₀.once k).1) ?_
  · have e := List.mem_map_of_mem (f := Placed.V.slab) m; obtain ⟨-, -, -, _, _, _, _⟩ := ok.each _ e
    refine ⟨(z₀.kinds k m).1, by positivity, ?_⟩
    rw [show ε.θ t.slab.id = _ from (housed_off (z₀.distinct.2 _ (.tail _ (List.mem_map_of_mem m)))).trans (ok.switch_mem e), cards]; funext i; unfold clip; split <;> rfl
  · obtain ⟨a, b, -, -, -, e, d⟩ := k.copies y m; exact ⟨a, e ▸ b, z₀.pieces m, fun q m => (d q m).imp_right (·.1)⟩
  rintro q _ ⟨s, rfl, s₆, printed, shows, held'⟩
  replace s₆ := s₅.trans s₆
  have begun : Begun (x p q) ε u := ⟨(z p q).within k s₄.fine r₁ fun t m a => if e : ∃ y ∈ u.1.copies, y.whole.id = t.toTable.id then ?_
    else held' t m a fun y m n => e ⟨y, m, n⟩, drawn, ⟨_, .rfl, shows.mono (· ·.1)⟩, printed⟩
  swap
  · obtain ⟨y, m', e⟩ := e; obtain ⟨t', m'', e'⟩ := List.mem_map.1 (z₀.pieces m')
    obtain rfl := List.inj_on_of_nodup_map apart m m'' (by rw [Function.comp, Function.comp, e', (k.same m').1, e])
    exact e' ▸ held _ (by simp [List.mem_map_of_mem (copies ▸ m')])
  refine wp_then (wp_foldCopies (r := r + owed ε.θ) s₆.fine fun y m => let ⟨a, b, _, _, _, e, _⟩ := k.copies y m; ⟨a, b, e⟩) ?_
  rintro _ w' ⟨μ', s₇, even, new⟩
  replace s₇ := s₆.trans s₇
  obtain ⟨j, last⟩ := s₄.later.last
  refine wp_pure ⟨_, ⟨μ, s₄.later.low.trans { s₇.later.low with keeps k m := ⟨(s₇.later.low.keeps k m).1, rfl⟩ },
    fun k e => (even k e).trans (reread_even s₄.fine _ k e)⟩, s₇.fine, begun.later f s₇.later, fun id y m => ?_, rfl, some, s₇.later.riders.2.1,
    s₇.later.riders.2.2.2.trans size, { (z p q).seats with
      riders := copies ▸ syndromes ▸ z₀.seats.riders, copies := s₄.later.regions.2 ▸ z₀.seats.copies, plain := copies ▸ syndromes ▸ z₀.seats.plain },
    ⟨root.trans s₇.later.rooting, fun t m => (s₇.later.rooting _ (held₂ t m)).1⟩,
    fun id lt => ⟨(if_pos lt).trans (by rw [Ghost.roots, Ghost.roots, s₇.later.regions.1]; rfl), z₀.low lt, fun y m => (new id y m).elim (has ..).1 fun ⟨y, m, e⟩ => absurd (e ▸ (k.copies y m).2.2.2.1) lt.not_ge⟩, fun a => ?_⟩
  · have mem (t : Table.V) (m : t ∈ (x p q).tables.map (·.toTable)) : (x p q).Closes t.id := let ⟨s, a, e⟩ := List.mem_map.1 m; .inl ⟨s, a, e ▸ rfl⟩
    exact (new id y m).elim (fun m => (k.rows id y m).imp_right fun ⟨t, m, e⟩ => e ▸ mem t (by simp [(z p q).all, m]))
      fun ⟨y, m, e⟩ => .inr (e ▸ (k.same m).1 ▸ mem _ (z₀.pieces m))
  · obtain ⟨a, -, picks⟩ := s₇.holds a
    obtain ⟨b, d⟩ := z₀.back k s₄.fine r₁ (fun id lt y m => r₂ id lt y ((has ..).1 m)) a picks
    exact ⟨a.2.1, b, fun e o is => (s₄.holds (d (fun t m y u => e t m y ((has ..).1 u)) o fun y m n => last ▸ is y m n)).1⟩
/-- The same, where all tables are to be their references. -/
theorem wp_beginStage {tables laid} {last : Bool} (fine : γ.Fine w) (h : Between γ w) (ref : Hashes → Tabs F) (owed : Tabs F → F)
    (plain : ∀ t ∈ tables ++ laid, t.Housable ∧ t.id ≺ γ.base)
    (refs : ∀ Ω : Hashes, (∀ h, w.Held h → Ω.bits h = (γ.roots w).bits h) → (∀ t ∈ tables, t.Refers Ω (ref Ω)) ∧
      (∀ id, id ≺ γ.base → ∀ y, w.1.Has id y → ref Ω id = γ.θ id) ∧ ∀ θ, (∀ id, id ≺ γ.base → θ id = ref Ω id) → owed θ = owed γ.θ)
    (alone : last → tables = [] := by simp) :
    wp (beginStage.V tables laid last) w fun x w' => ∃ γ', w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧ γ'.Fine w' ∧ Begun x γ' w' ∧ w'.1.Open (x.Opens γ') ∧
      γ'.base = γ.base ∧ x.plain.isSome = last ∧ w'.1.copies = w.1.copies ∧ w'.2.d.queries.size = w.2.d.queries.size ∧
      x.Seats tables w.1 γ.base ∧ (γ.Rooting w γ' w' ∧ ∀ t ∈ laid, w'.Held (Table.asHashed.V t)) ∧
      (∀ id, id ≺ γ.base → γ'.ref id = ref (γ'.roots w') id ∧ ((∀ t ∈ tables, t.id ≠ id) → γ'.θ id = γ'.ref id) ∧ ∀ y, w'.1.Has id y → w.1.Has id y) ∧
      (γ'.Holds w' (r + owed γ'.θ) → x.Clean γ'.θ ∧ (∀ t ∈ tables, t.hashed → γ'.θ t.id = γ'.ref t.id) ∧
        ((∀ t ∈ tables, γ'.θ t.id = γ'.ref t.id) → (∀ y ∈ w.1.copies, y.source.isSome → y.Is w.last γ'.θ γ.ref) →
          γ.Holds w (r + owed γ.θ))) :=
  wp_mono (wp_beginWith fine h ref owed ((List.forall_mem_append.1 plain).imp_right .inl) (fun Ω e => (refs Ω e).imp_right And.left) alone) fun _ _ ⟨γ', l, a, b, d, e, f, g, i, j, k, same, back⟩ =>
    ⟨γ', l, a, b, d, e, f, g, i, j, k, same, fun H => (back H).imp_right <| .imp_right fun u agree => u (fun t m _ _ => agree t m) <|
      (refs _ fun t m => (k.1 t m).2).2.2 _ fun id lt => Eq.trans (if e : ∃ t ∈ tables, t.id = id then
        let ⟨t, m, e⟩ := e; e ▸ agree t m else (same id lt).2.1 fun t m n => e ⟨t, m, n⟩) (same id lt).1⟩
/-- Without regions. -/
theorem wp_beginLoose [Unclassed] {tables laid} {last : Bool} (fine : γ.Fine w) (h : Between γ w) (ref : Hashes → Tabs F) (owed : Tabs F → F)
    (plain : (∀ t ∈ tables, t.Plain ∧ t.id ≺ γ.base) ∧ ∀ t ∈ laid, t.paged = none)
    (refs : ∀ Ω : Hashes, (∀ h ∈ w.2.b.hashed, Ω.bits h = γ.Ω.bits h) → (∀ t ∈ tables, t.Refers Ω (ref Ω)) ∧
      ∀ id, id ≺ γ.base → ∀ y, w.1.Has id y → ref Ω id = γ.θ id)
    (alone : last → tables = [] := by simp) :
    wp (beginStage.V tables laid last) w fun x w' => ∃ γ', w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧ γ'.Fine w' ∧ Begun x γ' w' ∧ w'.1.Open (x.Opens γ') ∧
      γ'.base = γ.base ∧ x.plain.isSome = last ∧ w'.1.copies = w.1.copies ∧ w'.2.d.queries.size = w.2.d.queries.size ∧
      x.tables.map (·.toTable) = tables ++ (w.1.copies.map (·.pieces) ++ w.1.syndromes) ∧ (∀ t ∈ laid, Table.asHashed.V t ∈ w'.2.b.hashed) ∧
      (∀ id, id ≺ γ.base → γ'.ref id = ref γ'.Ω id ∧ ((∀ t ∈ tables, t.id ≠ id) → γ'.θ id = γ'.ref id) ∧ ∀ y, w'.1.Has id y → w.1.Has id y) ∧
      (γ'.Holds w' (r + owed γ'.θ) → x.Clean γ'.θ ∧ (∀ t ∈ tables, t.hashed → γ'.θ t.id = γ'.ref t.id) ∧
        ((∀ t ∈ tables, ∀ y, w.1.Has t.id y → γ'.θ t.id = γ'.ref t.id) → owed γ'.θ = owed γ.θ →
          (∀ y ∈ w.1.copies, y.source.isSome → y.Is w.last γ'.θ γ.ref) →
          γ.Holds w (r + owed γ.θ))) := by
  have n t m := (plain.1 t m).1.paged
  refine wp_mono (wp_beginWith fine h ref owed ⟨fun t m => (plain.1 t m).imp_left (housable_iff (n t m)).2, .inr ⟨Unclassed.out, plain.2⟩⟩
    (fun Ω e => refs Ω (by simpa only [fine.held, fine.roots] using e)) alone) fun _ _ ⟨γ', l, a, b, d, e, f, g, i, j, k, same, back⟩ =>
    ⟨γ', l, a, b, d, e, f, g, i, j.plain Unclassed.out n, (a.held.1 <| k.2 · ·), a.roots ▸ same, back⟩
end Readable.Direct
