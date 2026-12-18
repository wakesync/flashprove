-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch in bf16, for the honest prover. -/
import Floats.Run
import Floats.Seconds
import Floats.HonestExact
import Direct.HonestBatch
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct.Dy
open List Bfloat
variable [Setting] [Bfloat] {θ θ' : Tabs Direct.F} {a b : Spot'} {g : Aside}
theorem neat_congr {t : Table.V} (h : t.Neat θ) (e : θ' t.id = θ t.id) : t.Neat θ' := ⟨e ▸ h.1, clean_congr h.2.1 e, e ▸ h.2.2⟩
theorem up_named {l l'} (e : weightsOf l = weightsOf l') : up l = up l' := by unfold up exactly; rw [e]
theorem extends_congr {more exact named} (e : ∀ a ∈ exact, ∀ i ∈ Tensor.reads.V a, i ∉ more.map (·.id) → θ i = θ' i) :
    Extends more exact named θ = Extends more exact named θ' := funext fun _ => propext <| and_congr_left' <|
  forall₂_congr fun a m => forall₃_congr fun i u v => by rw [e a m i u v]
theorem right_bits {t} (h : a.Right t) (s : a.Sheer t.id) {x} (p : a.L.path x) (l : List ℕ) : Direct.Bit (a.θ x t.id l) := by
  by_cases e : l.length = 5; · exact s.2.2 x p l e
  exact .inl ((h.2.2 x p).1 ▸ if_neg fun u => e u.length_eq)
namespace Bill
variable (A : Aim) (X : Bill) (Q : Readable.Seating.V) (own : String → Own) (τ : Hid → Tabs Direct.F) (L₀ : Ledger)
/-- The prover has the function's tables τ. -/
structure Furnished (plans : List Plan.V) : Prop where
  (all : ∀ y ∈ X.all, ∃ x ∈ plans, y ∈ x.sites) (ys : X.ys = closings plans)
  kinds : ∀ y ∈ X.named, if y.carried then ¬y.kind matches .weight .. else ∀ i ∈ y.reads, i < X.lo
  filled : ∀ h, L₀.path h → Filled X.first X.all X.named X.integers plans (τ h)
structure Prepared (plans : List Plan.V) : Prop extends X.Furnished τ L₀ plans where
  aim : Caters A Q own L₀
  told : ∀ h, L₀.path h → ∀ o ∈ outputs plans, ∀ b, Readable.Model.Output.fits.V Q o.toP own → Rolled Q (h.leaves 14) b → o.toP.Told Q (τ h) b
/-- The copies' second entries have numbers, and can be found. -/
structure Pending (a : Spot') (S : Sites.V) (r : Relation.V) : Prop where
  (new : ∀ z ∈ r.tables, a.s.count ≤ z.id) (last : ∀ i ∈ ids S.copies, i ∈ a.w.1.copies.map (·.pieces.id) ∧ a.Sheer i)
  found : ∀ h, a.L.path h → ∃ Θ, Seconded a.s.count S r (up X.named (a.θ h)) Θ
structure Since (a : Spot') : Prop where
  (le : L₀ ≤ a.L) (tables : ∀ i < X.lo, ∀ h, a.θ h i = τ h i) (count : X.lo ≤ a.s.count)
  kept : ∀ h (D : Decoding) μ, a.L.Allows h D μ → L₀.Allows h D μ ∧ a.o.stack.map (fun z => (z.oracle, z.width, z.limbs)) = X.stack
/-- **Between stages.** Numbers have been given since a. -/
def Stride (p : (Sites.V × Relation.V) × Floats.V × Descent.V × All) (L : Ledger) : Prop := ∃ a g n,
    p.2.2.2 = a.w.more a.w.2.d.links n ∧ L = a.L ∧
  a.s.count ≤ n ∧ Poised A (· < X.lo) X.named p.2.1 p.2.2.1 a g ∧ (∀ i, (p.2.2.1.commitments i).isSome → i ∈ X.weights) ∧
      X.Since τ L₀ a ∧
  X.Book p.1.1 p.1.2 p.2.2.2 ∧ X.Pending a p.1.1 p.1.2
variable {A X Q own τ L₀} {plans : List Plan.V} {s : Floats.V} {d : Descent.V} {S : Sites.V} {r : Relation.V} {rooted loose : List ℕ} {x : Plan.V}
theorem Pending.start (e : r.tables = [] ∧ S.copies = []) : X.Pending a S r :=
  ⟨by simp [e], by simp [e, ids], fun _ _ => ⟨_, tame_up, fun _ _ => rfl, by simp [e], by simp [e, ids], by simp [e]⟩⟩
theorem Stride.start (h : Poised A (· < X.lo) X.named s d a g) (weights : ∀ i, (d.commitments i).isSome → i ∈ X.weights)
    (u : X.Since τ L₀ a)
    (B : X.Book S r a.w) (e : r.tables = [] ∧ S.copies = []) : X.Stride A τ L₀ ((S, r), s, d, a.w) a.L := ⟨a, g, _, rfl, rfl,
        le_rfl, h, weights, u, B, .start e⟩
theorem Stride.poised {p L} (h : X.Stride A τ L₀ p L) : ∃ ν g, Poised A (· < X.lo) X.named p.2.1 p.2.2.1 ⟨p.2.2.2, L, ν⟩ g ∧
    X.Since τ L₀ ⟨p.2.2.2, L, ν⟩ := by
  obtain ⟨a, g, n, e, rfl, le, h, -, u, -⟩ := h
  rw [e]; exact ⟨_, g, (h.tables (f := id) le (fun _ _ => rfl) (fun _ _ => rfl) h.stands.1.tables).2, { u with count := u.count.trans le }⟩
theorem Since.far (h : X.Since τ L₀ a) (k : a.Far b) : X.Since τ L₀ b :=
  ⟨h.le.trans k.grown.le, fun i lt z => (k.tables i (lt.trans_le h.count) z).trans (h.tables i lt z), h.count.trans k.count,
    fun z D μ p => let ⟨u, v⟩ := k.since z D μ p; (h.kept z D μ u).imp_right v.stack.trans⟩
variable (R : X.Ready) (P : X.Furnished τ L₀ plans) {lo : ℕ → Prop} {ρ}
include R
theorem Ready.sites : ∀ u ∈ X.all, ∀ i ∈ u.id :: u.reads, i < X.lo := fun u m => forall_mem_cons.2
  ⟨let ⟨y, k, e⟩ := mem_map.1 (R.plated.sites u m).2.2.2; e ▸ R.low.2.1 y k, R.low.2.2 u m⟩
include P
section
variable (u : X.Since τ L₀ a) {h : Hid} (p : a.L.path h)
include u p
theorem Since.neat {y} (m : y ∈ X.ys) : y.toGrid.table.Neat (a.θ h) :=
  neat_congr ((P.filled h (u.le.path p)).neat y (P.ys ▸ m)) (u.tables _ (R.low.2.1 y m) h)
theorem Since.grids : Grids X.first X.all (up X.named (a.θ h)) := fun Θ t e =>
  (P.filled h (u.le.path p)).grids Θ t fun i lt => (e i lt).trans (up_congr (u.tables i (lt.trans_le R.low.1) h))
theorem Since.sites : ∀ y ∈ X.all, ∀ η, InRange η → y.At (up X.named (a.θ h)) true η := fun y m η r => let ⟨x, k, e⟩ := P.all y m
  ((R.plated.sites y m).1.congr tame_up tame_up (fun i j => up_congr (u.tables i (R.sites y m i j) h)) r).2 (((P.filled h
      (u.le.path p)).met x k).sites y e η r)
theorem Since.met (T : X.Staged rooted loose x) (m : x ∈ plans) : x.Met (up X.named (a.θ h)) true :=
  R.plated.met T tame_up tame_up (fun i j => up_congr (u.tables i (R.here T i j) h).symm) ((P.filled h (u.le.path p)).met x m)
theorem Since.down {y} (m : y ∈ X.ys) : tabsP (up X.named (a.θ h)) y.id = a.θ h y.id := down_up (R.off (R.plated.tables y m).2.1)
    (u.neat R P p m).2.2
end
omit P in
theorem Ready.over (T : X.Staged rooted loose x) {i} (m : i ∈ X.integers ++ x.roots rooted) : i < X.lo := (mem_append.1 m).elim
  (fun m => (T.low i (T.whole m)).trans_le R.low.1) fun m => let ⟨y, k, _, e⟩ := R.hashed T m; e ▸ R.low.2.1 y k
theorem Pending.copy (h : Poised A lo X.named s d a g ρ) (low : ∀ i < X.lo, lo i) (u : X.Since τ L₀ a) {k n y far σ c z more S' r'}
    (m : k ∈ a.w.1.copies)
    (o : X.Origin k y ∧ a.Sheer k.whole.id) (j : X.Pending a S r) (B : Between X.all S r n) (le : a.s.count ≤ n ∧ n ≤ z.id)
    (C : Copied X.first X.all y far σ c z more) (L : Leading a.w.last k y c.toGrid far σ) (whole : c.toGrid.table = k.whole)
    (e : S'.all = more ++ S.all ∧ S'.copies = S.copies ++ [c] ∧ r'.tables = r.tables ++ [z]) : X.Pending a S' r' := by
  obtain ⟨⟨v, -, -, its⟩, sheer⟩ := o; have K := h.idle.copies k m
  have same : k.pieces.id = k.whole.id := let ⟨_, _, e, _⟩ := K.of.pieces; e ▸ rfl
  have id : c.id = k.whole.id := congrArg (·.id) whole
  refine ⟨e.2.2 ▸ forall_mem_append.2 ⟨j.new, by simpa using le.1.trans le.2⟩, ?_, fun x p => ?_⟩
  · rw [e.2.1, ids, map_append]; exact forall_mem_append.2 ⟨j.last, forall_mem_singleton.2 ⟨mem_map.2 ⟨k, m, same.trans id.symm⟩,
        (id ▸ sheer :)⟩⟩
  have down : tabsP (up X.named (a.θ x)) k.whole.id = a.θ x k.whole.id := down_up
    (R.off (R.low.1.trans (not_lt.1 fun lt => K.rider (h.low _ (low _ lt)).1))) (same ▸ right_bits K.right (same ▸ sheer) p)
  obtain ⟨Θ, f⟩ := j.found x p
  refine f.more B C ⟨R.low.1.trans u.count, le⟩ (fun x b i q =>
      (R.sites x b i q).trans_le u.count) ⟨(R.low.2.1 y v).trans_le u.count, id ▸ sheer.1⟩ e
    tame_up (u.grids R P p) (fun η l j lt => (((L _ tame_up (clean_congr (K.right.2.2 x p).2 (same ▸ down))).2 _).1
      (is_congr (K.is x) down fun q n => ?_) η l j lt).resolve_right (· tame_up)) (u.sites R P p)
  have : q.table.toTable = y.toGrid.table := mem_singleton.1 (by rw [← (K.of.own _ its).1]; exact mem_map_of_mem n)
  exact this ▸ u.down R P p v
/-- **The prover finds the further tables.** -/
theorem Pending.kept (h : Poised A lo X.named s d a g ρ) (low : ∀ i < X.lo, lo i) (u : X.Since τ L₀ a) (j : X.Pending a S r)
    (T : X.Staged rooted loose x) (m : x ∈ plans)
    (roots : X.Rooting x) {n n' z numbers named} (le : a.s.count ≤ n ∧ n ≤ n') (B : Between X.all S r n)
        (C : Completed x S r n n' z numbers)
    (known : ∀ y ∈ named, (y ∈ X.named ∨ Linking a.w y) ∧ (y.carried → y.reads ⊆ x.stays ++ x.loose))
        (weights : weightsOf named = weightsOf X.named)
    (short : ∀ y ∈ named, y ∈ X.named ∨ ∀ θ, y.Short θ)
    {extra} (few : extra ⊆ x.left X.weights) (read : z.exact.flatMap Tensor.reads.V ⊆ named.flatMap (·.reads) ++ ids z.closing ++ ids S.copies ++ extra) :
    let b := a.below a.o { a.s with count := n' } (a.L.think (Mind.seconds ((z.closing.drop x.closing.length).map
        (·.toGrid.table)) z.exact named))
    a.On g b g ∧ Poised A lo X.named s d b g ρ ∧ (z.toDue named (ids S.copies)).Kept (· < X.lo) X.named b := by
  obtain ⟨more, exact, perm, rfl⟩ := id C.same
  have left i (q : i ∈ x.stays ++ x.loose) := R.here T i (mem_append_right _
      (by rw [Plan.V.left, append_assoc]; exact mem_append_right _ q))
  have atoms y (k : y ∈ named) : ∀ i ∈ y.reads, i < X.lo := (known y k).1.elim (fun c => if e : y.carried then
    fun i q => left i ((known y k).2 e q) else (if_neg e).mp (P.kinds y c)) fun ⟨_, _, _, _, L⟩ => by simp [L.isPublic.1]
  have reads v (k : v ∈ exact) i (q : i ∈ Tensor.reads.V v) : a.Sheer i ∨ i ∈ ids (r.tables ++ numbers) := by
    have := read (mem_flatMap.2 ⟨v, k, q⟩); simp only [ids, mem_append, map_append, mem_flatMap] at this
    obtain ((⟨y, c, e⟩ | c | c) | c) | c := this
    exacts [.inl (h.low i (low i (atoms y c i e))).2, let ⟨y, c, e⟩ := mem_map.1 c; .inl (h.low i (low i (e ▸ R.low.2.1 y (T.closes c)))).2,
      .inr ((perm.map _).subset c), .inl (j.last i c).2, .inl (h.low i (low i (R.here T i (mem_append_right _ (few c))))).2]
  simp -zeta only [drop_left]; set ts := more.map (·.toGrid.table); intro b
  have mem {i} : i ∈ ts.map (·.id) ↔ i ∈ ids (r.tables ++ numbers) := by rw [map_map]; exact (perm.map _).mem_iff
  have aux t (k : t ∈ r.tables ++ numbers) : t.toGrid.table.Plain ∧ a.s.count ≤ t.id ∧ t.id < n' := (mem_append.1 k).elim
    (fun k => ⟨(B.tables t k).1.plain (B.tables t k).2.2.1, j.new t k, (B.numbered.2 t k).trans_le le.2⟩)
    fun k => let ⟨e, _, f⟩ := C.tables t k; ⟨e.1.plain e.2.2.1, le.1.trans f.1, f.2⟩
  let E (h : Hid) := Offer.pick h.leaves Offer.joined (Extends ts exact named (a.θ h))
  have is h i : b.θ h i = if i ∈ ts.map (·.id) then E h i else a.θ h i :=
      by simp [b, Ledger.tables, Ledger.think, Mind.seconds]; rfl
  have spec h (p : a.L.path h) : Extends ts exact X.named (a.θ h) (E h) := by
    obtain ⟨Θ, f⟩ := j.found h p
    have e : Extends ts exact X.named = Extends ts exact named := by unfold Extends; rw [up_named weights]
    exact e ▸ Offer.pick_spec (e ▸ f.extends B C R.cards ⟨R.low.1.trans u.count, le.1⟩ j.new (fun w k =>
        (R.weights w k).2.trans_le (R.low.1.trans u.count))
      (fun y k => ⟨T.among k, fun i q => (R.sites y (T.among k) i q).trans_le u.count⟩) (fun v k => ⟨T.good v
          (by simp [k]), fun i q =>
        (R.here T i ((T.exact v k).2 q)).trans_le u.count⟩) (fun v k i q => (reads v k i q).imp_left (·.1)) (u.grids R P p)
            (u.met R P p T m) perm)
  obtain ⟨on, h'⟩ : a.On g b g ∧ _ := h.tables (le.1.trans le.2) (fun _ e => Function.update_of_ne e ..) (fun i lt => funext
      fun y => (is y i).trans (if_neg fun q =>
    let ⟨t, k, e⟩ := mem_map.1 (mem.1 q); lt.not_ge (e ▸ (aux t k).2.1))) fun y y' e => funext fun i =>
      (is y i).trans (.trans (by simp only [E, show a.θ y = a.θ y' from h.stands.1.tables y y' e, e.leaves]) (is y' i).symm)
  have u' := u.far on.far
  have new t (k : t ∈ more) : b.Right t.toGrid.table ∧ b.Sheer t.id := by
    have q : t.id ∈ ts.map (·.id) := mem_map_of_mem
        (mem_map_of_mem k); have e y := (is y _).trans (if_pos q); obtain ⟨c, -, lt⟩ := aux t (perm.subset k)
    have neat y p := neat_congr ((spec y p).2.1 _ (mem_map_of_mem k)) (e y)
    refine ⟨⟨c, lt, fun y p => (neat y p).imp_right And.left⟩, lt, fun y y' p p' l => ?_, fun y p l _ => (neat y p).2.2 l⟩
    simp only [e, E]; rw [l, extends_congr fun v k i q o => ((reads v k i q).resolve_right (mt mem.2 o)).2.1 y y' p p' l]
  refine ⟨on, h', forall_mem_map.2 (forall_mem_append.2 ⟨fun y k =>
      have lt := low _ (R.low.2.1 y (T.closes k)); ⟨⟨(T.closing y k).2.2.2.2.elim (And.elim (R.plated.tables y (T.closes k)).1.decoded)
    (R.plated.plain (T.closes k) <| .inr ·), h'.under lt, fun _ p => (u'.neat R P p (T.closes k)).imp_right And.left⟩,
        (h'.low _ lt).2⟩, new⟩), ?_,
    fun i k => (j.last i k).2.far on.far, weights, forall_mem_map.2 fun v k => ?_, fun v k => ⟨fun i q => (reads v k i q).elim
        (·.far on.far) fun q => ?_,
      fun y p η e => ((C.good v k).val_reads fun i q => up_congr ((is y i).trans ?_)).trans ((spec y p).2.2 v k η e)⟩, fun y k =>
          ?_,
    fun w k => (R.weights w k).2.trans_le R.low.1, fun y p w k => ?_⟩
  · have k t (q : t ∈ r.tables ++ numbers) := And.intro (aux t q).1.paged (aux t q).2.2
    replace roots t q := (roots t q).imp_right fun ⟨y, c, e⟩ => (congrArg Hashed.id e).symm.trans_lt (h'.under (low _ (R.low.2.1 y c)))
    simp only [Plan.V.toDue, forall_mem_append, forall_mem_map] at k roots ⊢
    exact ⟨roots.1, ⟨k.1, roots.2⟩, k.2⟩
  · have G := (T.good v (by simp [k])).toP; have o := T.due v (by simp [k]); rw [← toP_tensorReads] at o
    refine ⟨G, fun i q => R.over T (o q), fun y p η e => (G.val_reads fun i q => ?_).trans ((tensorVal_toP _ (T.good v (by simp [k])) _).trans
        ((u'.met R P p T m).due v k η e))⟩
    refine (mem_append.1 (o q)).elim (fun c => ?_) fun c => let ⟨t, c, _, e⟩ := R.hashed T c; e ▸ (u'.down R P p c).symm
    have e := u'.tables i (R.over T (o q)) y
    rw [e, ← (P.filled y (u.le.path p)).whole i c]; unfold tabsP; rw [up_congr e]
  · obtain ⟨t, c, rfl⟩ := mem_map.1 q; exact (new t (perm.symm.subset c)).2
  · split; exacts [rfl, ((spec y p).1 v k i q ‹_›).symm]
  · refine ⟨atoms y k, fun e z p => (short y k).elim (fun c => ?_) (· _)⟩
    simpa only [Atom.V.Short, (R.blind (known y k).1).1.fine.reads _ _ fun i q => up_congr (u'.tables i (atoms y k i q) z)] using
      (P.filled z (u.le.path p)).short y c e
  · simpa only [u'.tables _ ((R.weights w k).2.trans_le R.low.1)] using (P.filled y (u.le.path p)).limbed w k
omit P
variable [Unclassed] {p L} (P' : X.Prepared A Q own τ L₀ plans)
include P'
theorem Stride.run (h : X.Stride A τ L₀ p L) (T : X.Staged rooted loose x) (m : x ∈ plans) (fit : X.Fit Q own x) :
    hp A (Plan.run.V (sending Q own) x) p L fun cs p' L' => L ≤ L' ∧ X.Stride A τ L₀ p' L' ∧ Forall₂ (Sends A Q own L')
        (x.outputs.map (·.toP)) cs := by
  let _ := A.judge; let _ := A.walk
  obtain ⟨⟨S, r⟩, s, d, _⟩ := p; obtain ⟨a₀, g, n, ⟨⟩, rfl, le, h, weights, u, book, j⟩ := h
  unfold Plan.run.V; extract_lets _ rest
  suffices ∀ W, let a : Spot' := ⟨(W, a₀.w.2), a₀.L, a₀.ν⟩; W.copies = a₀.w.1.copies → Poised A (· < X.lo) X.named s d a g →
      hp A (rest ⟨⟩) ((S, r), s, d, a.w.more a.w.2.d.links n) a.L _ from
    let ⟨k, st⟩ := h.stands.books (S := { a₀.w.1 with widest := 60 }) h.stands.1.plain (fun _ _ => id) ⟨rfl, rfl⟩
    hp_ite (fun _ => hp_bind (hp_lift (hp_lift (hp_lift (hp_modifyGet (this _ rfl (h.step k st .refl rfl))))))) fun _ =>
        this _ rfl h
  intro W a e h
  replace j : X.Pending a S r := { j with last := e ▸ j.last }
  refine hp_bind (hp_of (wp_completed (w := a.w.more _ n) R { book with } T) ?_)
  rintro ⟨z, _⟩ _ ⟨S₁, r₁, n', numbers, rfl, le', C, rfl, -, book₁, none, none', -⟩
  obtain ⟨more, exact, perm, rfl⟩ := id C.same
  set named := S₁.named.filter fun y => y.carried → y.reads ⊆ x.stays ++ x.loose
  have known y (k : y ∈ named) := And.intro (book₁.named y (mem_filter.1 k).1) (of_decide_eq_true (mem_filter.1 k).2)
  have aux : ∀ t ∈ r.tables ++ numbers, t.hashed ∧ X.lo ≤ t.id := forall_mem_append.2 ⟨fun t k => ⟨(book.between.tables t k).2.1,
      book.seconds t k⟩,
    fun t k => ⟨(C.tables t k).1.2.1, book.count.trans (C.tables t k).2.2.1⟩⟩
  obtain ⟨due, sub⟩ := R.due T C (aux · · |>.2) (known · · |>.1) (fun i k => (j.last i k).1) weights
  refine hp_bind (hp_get (hp_bind (hp_lift (hp_lift (hp_lift (hp_pure (hp_bind (hp_get
      (hp_bind ?_))))))))); iterate 8 refine hp_lift ?_
  refine hp_wp (wp_require fun read => hp_bind ?_); iterate 8 refine hp_lift ?_
  refine hp_ghost (hp_bind (hp_lift (hp_map ?_))); simp only [map_id']
  obtain ⟨on, h, kept⟩ := j.kept R P'.1 h (fun _ => id) { u with } T m fit.1 ⟨le, le'⟩ book.between C known (sub.antisymm fun _ ⟨y, k, q⟩ => ⟨y,
      mem_filter.2
    ⟨book₁.sub k, decide_eq_true fun c => let ⟨_, _, q, _⟩ := q; absurd (by rw [q]) ((if_pos c).mp (P'.kinds y k))⟩, q⟩)
    (fun y k => book₁.short y (mem_of_mem_filter k)) (fun _ k => mem_append_left _ (mem_append_right _ k)) (of_decide_eq_true read)
  replace u := Since.far (a := a) { u with } on.far
  refine hp_mono (h.stage { due with } kept (G := fun cs L => Forall₂ (Sends A Q own L) (x.outputs.map (·.toP)) cs)
      (fun _ _ _ le => .imp fun _ _ => .mono le)
    fun b g d₁ d w k I => .mapM (fun l cs d w => Afoot A b g d₁ d w ∧ Forall₂ (Sends A Q own w.2) l cs) ⟨I, .nil⟩
        fun _ o _ _ _ _ e ⟨I, all⟩ =>
      (I.send R.cards (fun y p => P'.aim y ((u.far k).le.good y p)) fun f => ?_).mono
        fun _ _ _ q => ⟨q.1, rel_append (all.imp fun _ _ => .mono q.2.1) (.cons q.2.2 .nil)⟩) ?_
  · obtain ⟨o, c, rfl⟩ := mem_map.1 (e ▸ by simp : o ∈ x.outputs.map (·.toP))
    refine ⟨fit.2 o c f, fun y p v t => (P'.told y ((u.far k).le.path p) o (mem_flatMap.2 ⟨x, m, c⟩) v f t).congr
        (fit.2 o c f)
      (forall_mem_map.2 fun q t i l => ((u.far k).tables i (R.over T ?_) y).symm) (fun _ _ => rfl) fun _ _ _ _ => rfl⟩
    exact T.due _ (mem_append_right _ (mem_flatMap.2 ⟨o, c, mem_map_of_mem t⟩)) (toP_tensorReads ▸ l)
  rintro ⟨ks, ⟨cs, _⟩, _⟩ ⟨s₂, d₂, w₂⟩ L₂ ⟨ν, g₂, k, h₂, com, sent, is, sources⟩
  dsimp only at is; have mem q (c : q ∈ ks) := mem_of_mem_filter (is ▸ c); replace u := u.far k
  refine hp_bind (hp_of (wp_takeCopies (P := fun q _ => Spot'.Sheer _ q.whole.id) R
      (book₁.later k.count k.queries) h₂.stands.1.d.1 (fun q c => ?_) (fun _ => X.Pending ⟨w₂, L₂, ν⟩)
    (.start ⟨none, none'⟩) fun _ q _ _ _ _ _ _ _ _ _ _ _ c o => Pending.copy R P'.1 h₂ (fun _ => id) u (mem q c) o) ?_)
  · have K := h₂.idle.copies q (mem q c); obtain ⟨_, _, e, _⟩ := K.of.pieces
    refine ⟨K.some, K.last ▸ K.of, by simpa [e] using K.right.2.1, fun y v i => ?_⟩
    obtain ⟨t, its, i⟩ := Option.map_eq_some_iff.1 i.symm
    obtain ⟨rfl, sheer⟩ := sources q c t its _ (mem_map_of_mem v) i.symm; have free := (K.of.own _ its).2.1
    replace v := (mem_append.1 v).resolve_right fun v => by simp [show _ = _ from (aux y (perm.subset v)).1] at free
    exact ⟨⟨T.closes v, free, (T.closing y v).1, its⟩, sheer⟩
  rintro _ _ ⟨S₃, r₃, links, n₃, rfl, le₃, ok, sub, book₃, j⟩
  obtain ⟨k₃, h₃⟩ := h₂.links sub ok
  exact hp_pure ⟨on.grown.le.trans k.grown.le, ⟨⟨w₂.more links _, L₂, ν⟩, g₂, n₃, rfl, rfl, le₃, h₃, com ▸ weights, u.far k₃.far,
      book₃, { j with }⟩, sent⟩
/-- **All stages.** -/
theorem Stride.loop {l : List Plan.V} (h : X.Stride A τ L₀ p L)
    (T : AllStaged X.first X.all X.ys X.weights X.integers rooted loose l) (sub : l ⊆ plans)
    (fit : ∀ x ∈ l, X.Fit Q own x) : hp A (l.flatMapM (Plan.run.V (sending Q own))) p L fun cs p' L' =>
      L ≤ L' ∧ X.Stride A τ L₀ p' L' ∧ Forall₂ (Sends A Q own L') ((outputs l).map (·.toP)) cs := by
  let _ := A.judge
  induction l generalizing rooted loose p L with
  | nil => exact hp_pure ⟨le_rfl, h, .nil⟩
  | cons x later ih =>
    rw [flatMapM_cons, outputs, flatMap_cons, map_append]
    exact hp_then (h.run R P' T.1 (sub (.head _)) (fit x (.head _))) fun _ _ _ u => hp_then (ih u.2.1 T.2
        (subset_of_cons_subset sub) fun y m => fit y (.tail _ m))
      fun _ _ _ v => hp_pure ⟨u.1.trans v.1, v.2.1, rel_append (u.2.2.imp fun _ _ => .mono v.1) v.2.2⟩
end Bill
end Readable.Direct.Dy
