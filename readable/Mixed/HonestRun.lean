-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch with houses, for the honest prover. -/
import Floats.HonestRun
import Mixed.Run
import Mixed.HonestExact
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct.Ho
open List
variable [Setting] [Unclassed] {A : Aim} {a b : Spot'} {g : Aside} {σ : Hid → Sides} {s : Floats.V} {l : Lodging.V} {d : Descent.V} {k : Copy.V}
theorem returned_right (idle : a.Idle g) (h : a.Lodged g σ l) (m : k ∈ l.returned a.w.1) : 0 < a.w.2.d.queries.size ∧ k.From a.w.last (a.w.2.d.queries.size - 1) ∧
    a.Right k.pieces ∧ g.base ∌ k.whole.id ∧ (∀ t ∈ k.source, t.hashed = false) ∧ ∀ x, a.L.path x → k.IsBy a.w.last (a.θ x) (a.θ x) := by
  obtain ⟨some, m | ⟨C, u, m⟩⟩ := returned_cases m
  · have K := idle.copies k m; have O : k.Of a.w.last.toFolded.tables _ _ := K.last ▸ K.of
    exact ⟨K.some, .inl O, K.right, K.rider, fun t u => (O.own t u).2.1, fun x _ => O.isBy.2 (K.is x)⟩
  obtain ⟨H, X, z, v, K, -, is⟩ := h.houses C u; have Z := idle.copies z v
  obtain ⟨f, p, o, q⟩ := copied_from K (Z.last ▸ Z.of) m some; obtain ⟨y, p, e⟩ := mem_map.1 p
  refine ⟨Z.some, f, e ▸ H.1 y p, ((congrArg (·.id) e).trans f.same.1) ▸ (h.apart.2 y (mem_flatMap.2 ⟨C, u, p⟩)).1, fun t u => ?_, is k m⟩
  obtain ⟨x, v, rfl⟩ := mem_map.1 (q t u); simpa [K.plain.1, o] using K.built.1.free x v
/-- The numbers since a are the function's. -/
theorem poised_since {lo named} (h : Poised A lo named s d b g) (H : b.Lodged g σ l) (idle : a.Idle g) (old : a.Lodged g σ l) (n)
    (e : b.w.1 = a.w.1 ∧ b.s.count = n := by exact ⟨rfl, rfl⟩) : let g' := g.grow (Set.Ico a.s.count n); Poised A lo named s d b g' ∧ b.Lodged g' σ l :=
  ⟨{ h with
    stands := ⟨h.stands.1.grow fun _ m => e.2 ▸ m.2, h.stands.2⟩, low i m := (h.low i m).imp_left .inl
    idle := h.idle.grow (e.1 ▸ ⟨fun Y m z => (idle.syndromes Y m).1.2.1.not_ge z.1, fun y m z => (idle.copies y m).lt.not_ge z.1⟩)
    pages := { h.pages with rooted x m := (h.pages.rooted x m).imp_left .inl } },
  { H with apart := H.apart.imp_right fun u y m => (u y m).imp_left fun _ => ((lodged_grow old fun _ => And.left).apart.2 y m).1 }⟩
end Readable.Direct.Ho
namespace Readable.Direct.Dy.Ho
open List Bfloat Direct.Ho Bill KL
variable [Setting] [Unclassed] [Bfloat] {a b : Spot'} {g : Aside} (A : Aim) (X : Bill) (Q : Readable.Seating.V) (own : String → Own) (τ : Hid → Tabs Direct.F) (L₀ : Ledger)
/-- If the table has a side, then its name is its own. -/
def Named (sides : List (String × ℕ × ℕ)) (y : Ruled.V) : Prop := (sides.find? (·.1 = y.toGrid.table.name)).isSome → Tenanted X.all y
/-- **The function's tables rest where their side is off.** -/
def Vacant (sides : List (String × ℕ × ℕ)) (σ : Hid → Sides) (τ : Hid → Tabs Direct.F) (L₀ : Ledger) : Prop := ∀ y ∈ X.ys,
  ∀ q ∈ sides.find? (·.1 = y.toGrid.table.name), Tenanted X.all y →
    ∀ h, L₀.path h → (σ h).at q.2.1 q.2.2 = false → Quiet X.all y (up X.named (τ h))
/-- The copies' second entries have numbers, and can be found. -/
structure Pending (sides : List (String × ℕ × ℕ)) (l : Lodging.V) (a : Spot') (S : Sites.V) (r : Relation.V) : Prop where
  (new : ∀ z ∈ r.tables, a.s.count ≤ z.id) (last : ∀ i ∈ ids S.copies, i ∈ (l.returned a.w.1).map (·.whole.id) ∧ a.Sheer i)
  found : ∀ h, a.L.path h → ∃ Θ, Seconded a.s.count S r (up X.named (a.θ h)) Θ
  still : ∀ z ∈ r.tables, ∃ y ∈ X.ys, z.toGrid.table.name = y.toGrid.table.name ++ "/copy/second" ∧ (l.bits.isSome → Named X sides y) ∧ ∀ h, a.L.path h →
    ∀ Θ, Tame Θ → (∀ i < a.s.count, Θ i = up X.named (a.θ h) i) → Quiet X.all y Θ → Doubled S r Θ →
      ∀ x ∈ S.all, x.id = z.id → ∀ η, InRange η → Bf16.Alike x.entry.still (x.bits Θ η) 0 x.entry.width
/-- What holds of the lodging between stages. -/
structure Abode (sides : List (String × ℕ × ℕ)) (σ : Hid → Sides) (s : Floats.V) (l : Lodging.V) (a : Spot') (g : Aside) : Prop where
  (lodged : a.Lodged g σ l) (unlet : Unlet l s a.s.count) (sides : l.bits.isSome → l.sides = sides)
/-- **Between stages.** Numbers have been given since a. -/
def Stride (sides : List (String × ℕ × ℕ)) (σ : Hid → Sides) (p : (Sites.V × Relation.V) × (Floats.V × Lodging.V) × Descent.V × All) (L : Ledger) : Prop :=
  ∃ a g n, p.2.2.2 = a.w.more a.w.2.d.links n ∧ L = a.L ∧ a.s.count ≤ n ∧ Poised A (· < X.lo) X.named p.2.1.1 p.2.2.1 a g ∧
    (∀ i, (p.2.2.1.commitments i).isSome → i ∈ X.weights) ∧ X.Since τ L₀ a ∧ X.Book p.1.1 p.1.2 p.2.2.2 ∧ Pending X sides p.2.1.2 a p.1.1 p.1.2 ∧
    Abode sides σ p.2.1.1 p.2.1.2 a g
variable {A X Q own τ L₀} {plans : List Plan.V} {s : Floats.V} {l : Lodging.V} {d : Descent.V} {S : Sites.V} {r : Relation.V} {rooted loose : List ℕ}
  {x : Plan.V} {sides : List (String × ℕ × ℕ)} {σ : Hid → Sides} {first : First}
theorem Pending.start (e : r.tables = [] ∧ S.copies = []) : Pending X sides l a S r :=
  ⟨by simp [e], by simp [e, ids], (Bill.Pending.start e).found, by simp [e]⟩
theorem Stride.start (h : Poised A (· < X.lo) X.named s d a g) (weights : ∀ i, (d.commitments i).isSome → i ∈ X.weights) (u : X.Since τ L₀ a)
    (B : X.Book S r a.w) (e : r.tables = [] ∧ S.copies = []) (H : Abode sides σ s l a g) : Stride A X τ L₀ sides σ ((S, r), (s, l), d, a.w) a.L :=
  ⟨a, g, _, rfl, rfl, le_rfl, h, weights, u, B, .start e, H⟩
theorem Stride.poised {p L} (h : Stride A X τ L₀ sides σ p L) : ∃ ν g, let b : Spot' := ⟨p.2.2.2, L, ν⟩
    Poised A (· < X.lo) X.named p.2.1.1 p.2.2.1 b g ∧ Abode sides σ p.2.1.1 p.2.1.2 b g ∧ X.Since τ L₀ b := by
  obtain ⟨a, g, n, e, rfl, le, h, -, v, -, -, H⟩ := h
  obtain ⟨k, u⟩ := h.tables (f := id) le (fun _ _ => rfl) (fun _ _ => rfl) h.stands.1.tables
  rw [e]; exact ⟨_, g, u, ⟨H.lodged.on h.idle k .refl, fun i c => (H.unlet i c).imp_left (·.trans_le le), H.sides⟩, v.far k.far⟩
variable (R : X.Ready) (P : X.Prepared A Q own τ L₀ plans)
include R P
theorem Pending.copy (h : Poised A (· < X.lo) X.named s d a g) (H : a.Lodged g σ l) (u : X.Since τ L₀ a) {k n y far ρ c z more S' r'} (m : k ∈ l.returned a.w.1)
    (o : X.Origin k y ∧ a.Sheer k.whole.id ∧ (l.bits.isSome → Named X sides y)) (j : Pending X sides l a S r) (B : Between X.all S r n)
    (le : a.s.count ≤ n ∧ n ≤ z.id) (C : Copied X.first X.all y far ρ c z more) (L : LeadingBy a.w.last k y c.toGrid far ρ) (whole : c.toGrid.table = k.whole)
    (e : S'.all = more ++ S.all ∧ S'.copies = S.copies ++ [c] ∧ r'.tables = r.tables ++ [z]) : Pending X sides l a S' r' := by
  obtain ⟨⟨v, -, -, its⟩, sheer, named⟩ := o; obtain ⟨-, F, right, rider, -, is⟩ := returned_right h.idle H m
  have same := F.same.1; have id : c.id = k.whole.id := congrArg (·.id) whole
  have own : y.id < a.s.count ∧ c.id < a.s.count := ⟨(R.low.2.1 y v).trans_le u.count, id ▸ sheer.1⟩
  have led x (p : a.L.path x) η (l : Led c.toGrid far ρ η) j (lt : j < y.toGrid.table.width) : c.toGrid.at (up X.named (a.θ x)) η j = y.toGrid.at (up X.named (a.θ x)) η j := by
    have down : tabsP (up X.named (a.θ x)) k.whole.id = a.θ x k.whole.id := down_up
      (R.off (R.low.1.trans (not_lt.1 fun lt => rider (h.low _ lt).1))) (same ▸ right_bits right (same ▸ sheer) p)
    exact (((L _ tame_up (clean_congr (right.2.2 x p).2 (same ▸ down))).2 _).1
      (isBy_congr (is x p) down fun q n => F.same.2 _ its q n ▸ u.down R P.1 p v) η l j lt).resolve_right (· tame_up)
  refine ⟨e.2.2 ▸ forall_mem_append.2 ⟨j.new, by simpa using le.1.trans le.2⟩, ?_, fun x p => ?_, e.2.2 ▸ forall_mem_append.2 ⟨fun t b => ?_,
    forall_mem_singleton.2 ⟨y, v, C.name, named, fun x p Θ T old quiet D w b i η q => ?_⟩⟩⟩
  · rw [e.2.1, ids, map_append]; exact forall_mem_append.2 ⟨j.last, forall_mem_singleton.2 ⟨mem_map.2 ⟨k, m, id.symm⟩, (congrArg a.Sheer id).mpr sheer⟩⟩
  · obtain ⟨Θ, f⟩ := j.found x p
    exact f.more B C ⟨R.low.1.trans u.count, le⟩ (fun x b i q => (R.sites x b i q).trans_le u.count) own e tame_up (u.grids R P.1 p) (led x p) (u.sites R P.1 p)
  · obtain ⟨y', v', name, named, k⟩ := j.still t b
    refine ⟨y', v', name, named, fun x p Θ T old quiet D w c i => k x p Θ T old quiet (fun η i => ?_) w ((mem_append.1 (e.1 ▸ c)).resolve_left fun c => ?_) i⟩
    · have := D η i; simp only [e, ids, map_append, mem_append] at this
      exact ⟨fun y m => this.1 y (.inl m), fun y m c => this.2.1 y (.inr m) (.inl c), fun y m => this.2.2 y (.inl m)⟩
    · exact ((B.numbered.2 t b).trans_le le.2).ne (i.symm.trans (C.its w c))
  · have := D η q; simp only [e, ids, map_append, mem_append] at this
    refine C.idle Θ T (fun η l j lt => ?_) quiet η q (this.1 z (.inr (.head _))) (fun x m => this.2.1 x (.inl m) (.inr (by simp [C.its x m])))
      (this.2.2 c (.inr (.head _))) w
      ((mem_append.1 (e.1 ▸ b)).resolve_right fun b => (((B.sites w b).2.2 _ (.head _)).trans_le le.2).ne i)
    rw [at_congr (fun _ _ => rfl) (old _ own.2), at_congr (fun _ _ => rfl) (old _ own.1), led x p η l j lt]
/-- **The prover finds the further tables.** -/
theorem Pending.kept (h : Poised A (· < X.lo) X.named s d a g) (u : X.Since τ L₀ a) (j : Pending X sides l a S r) (T : X.Staged rooted loose x) (m : x ∈ plans)
    (roots : X.Rooting x) {n n' z numbers named} (le : a.s.count ≤ n ∧ n ≤ n') (B : Between X.all S r n) (C : Completed x S r n n' z numbers)
    (known : ∀ y ∈ named, (y ∈ X.named ∨ Linking a.w y) ∧ (y.carried → y.reads ⊆ x.stays ++ x.loose)) (weights : weightsOf named = weightsOf X.named)
    (short : ∀ y ∈ named, y ∈ X.named ∨ ∀ θ, y.Short θ)
    (read : z.exact.flatMap Tensor.reads.V ⊆ named.flatMap (·.reads) ++ ids z.closing ++ ids S.copies ++ z.stays) :
    let b := a.below a.o { a.s with count := n' } (a.L.think (Mind.seconds ((z.closing.drop x.closing.length).map (·.toGrid.table)) z.exact named))
    a.On g b g ∧ Poised A (· < X.lo) X.named s d b g ∧ (z.toDue named (ids S.copies)).Kept (· < X.lo) X.named b := by
  obtain ⟨more, exact, perm, rfl⟩ := id C.same
  have left i (q : i ∈ x.stays ++ x.loose) := R.here T i (mem_append_right _ (by rw [Plan.V.left, append_assoc]; exact mem_append_right _ q))
  have atoms y (k : y ∈ named) : ∀ i ∈ y.reads, i < X.lo := (known y k).1.elim (fun c => if e : y.carried then
    fun i q => left i ((known y k).2 e q) else (if_neg e).mp (P.kinds y c)) fun ⟨_, _, _, _, L⟩ => by simp [L.isPublic.1]
  have reads v (k : v ∈ exact) i (q : i ∈ Tensor.reads.V v) : a.Sheer i ∨ i ∈ ids (r.tables ++ numbers) := by
    have := read (mem_flatMap.2 ⟨v, k, q⟩); simp only [ids, mem_append, map_append, mem_flatMap] at this
    obtain ((⟨y, c, e⟩ | c | c) | c) | c := this
    exacts [.inl (h.low i (atoms y c i e)).2, let ⟨y, c, e⟩ := mem_map.1 c; .inl (h.low i (e ▸ R.low.2.1 y (T.closes c))).2,
      .inr ((perm.map _).subset c), .inl (j.last i c).2, .inl (h.low i (left i (mem_append_left _ c))).2]
  simp -zeta only [drop_left]; set ts := more.map (·.toGrid.table); intro b
  have mem {i} : i ∈ ts.map (·.id) ↔ i ∈ ids (r.tables ++ numbers) := by rw [map_map]; exact (perm.map _).mem_iff
  have aux t (k : t ∈ r.tables ++ numbers) : t.toGrid.table.Plain ∧ a.s.count ≤ t.id ∧ t.id < n' := (mem_append.1 k).elim
    (fun k => ⟨(B.tables t k).1.plain (B.tables t k).2.2.1, j.new t k, (B.numbered.2 t k).trans_le le.2⟩)
    fun k => let ⟨e, _, f⟩ := C.tables t k; ⟨e.1.plain e.2.2.1, le.1.trans f.1, f.2⟩
  let E (h : Hid) := Offer.pick h.leaves Offer.joined (Extends ts exact named (a.θ h))
  have is h i : b.θ h i = if i ∈ ts.map (·.id) then E h i else a.θ h i := by simp [b, Ledger.tables, Ledger.think, Mind.seconds]; rfl
  have spec h (p : a.L.path h) : Extends ts exact X.named (a.θ h) (E h) := by
    obtain ⟨Θ, f⟩ := j.found h p
    have e : Extends ts exact X.named = Extends ts exact named := by unfold Extends; rw [up_named weights]
    exact e ▸ Offer.pick_spec (e ▸ f.extends B C R.cards ⟨R.low.1.trans u.count, le.1⟩ j.new (fun w k => (R.weights w k).2.trans_le (R.low.1.trans u.count))
      (fun y k => ⟨T.among k, fun i q => (R.sites y (T.among k) i q).trans_le u.count⟩) (fun v k => ⟨T.good v (by simp [k]), fun i q =>
        (R.here T i ((T.exact v k).2 q)).trans_le u.count⟩) (fun v k i q => (reads v k i q).imp_left (·.1)) (u.grids R P.1 p) (u.met R P.1 p T m) perm)
  obtain ⟨on, h'⟩ : a.On g b g ∧ _ := h.tables (le.1.trans le.2) (fun _ e => Function.update_of_ne e ..) (fun i lt => funext fun y => (is y i).trans (if_neg fun q =>
    let ⟨t, k, e⟩ := mem_map.1 (mem.1 q); lt.not_ge (e ▸ (aux t k).2.1))) fun y y' e => funext fun i =>
      (is y i).trans (.trans (by simp only [E, show a.θ y = a.θ y' from h.stands.1.tables y y' e, e.leaves]) (is y' i).symm)
  have u' := u.far on.far
  have new t (k : t ∈ more) : b.Right t.toGrid.table ∧ b.Sheer t.id := by
    have q : t.id ∈ ts.map (·.id) := mem_map_of_mem (mem_map_of_mem k); have e y := (is y _).trans (if_pos q); obtain ⟨c, -, lt⟩ := aux t (perm.subset k)
    have neat y p := neat_congr ((spec y p).2.1 _ (mem_map_of_mem k)) (e y)
    refine ⟨⟨c, lt, fun y p => (neat y p).imp_right And.left⟩, lt, fun y y' p p' l => ?_, fun y p l _ => (neat y p).2.2 l⟩
    simp only [e, E]; rw [l, extends_congr fun v k i q o => ((reads v k i q).resolve_right (mt mem.2 o)).2.1 y y' p p' l]
  refine ⟨on, h', forall_mem_map.2 (forall_mem_append.2 ⟨fun y k => have lt := R.low.2.1 y (T.closes k); ⟨⟨(T.closing y k).2.2.2.2.elim (And.elim (R.plated.tables y (T.closes k)).1.decoded)
    (R.plated.plain (T.closes k) <| .inr ·), h'.under lt, fun _ p => (u'.neat R P.1 p (T.closes k)).imp_right And.left⟩, (h'.low _ lt).2⟩, new⟩), ?_,
    fun i k => (j.last i k).2.far on.far, weights, forall_mem_map.2 fun v k => ?_, fun v k => ⟨fun i q => (reads v k i q).elim (·.far on.far) fun q => ?_,
      fun y p η e => ((C.good v k).val_reads fun i q => up_congr ((is y i).trans ?_)).trans ((spec y p).2.2 v k η e)⟩, fun y k => ?_,
    fun w k => (R.weights w k).2.trans_le R.low.1, fun y p w k => ?_⟩
  · have k t (q : t ∈ r.tables ++ numbers) := And.intro (aux t q).1.paged (aux t q).2.2
    replace roots t q := (roots t q).imp_right fun ⟨y, c, e⟩ => (congrArg Hashed.id e).symm.trans_lt (h'.under (R.low.2.1 y c))
    simp only [Plan.V.toDue, forall_mem_append, forall_mem_map] at k roots ⊢
    exact ⟨roots.1, ⟨k.1, roots.2⟩, k.2⟩
  · have G := (T.good v (by simp [k])).toP; have o := T.due v (by simp [k]); rw [← toP_tensorReads] at o
    refine ⟨G, fun i q => R.over T (o q), fun y p η e => (G.val_reads fun i q => ?_).trans ((tensorVal_toP _ (T.good v (by simp [k])) _).trans ((u'.met R P.1 p T m).due v k η e))⟩
    refine (mem_append.1 (o q)).elim (fun c => ?_) fun c => let ⟨t, c, _, e⟩ := R.hashed T c; e ▸ (u'.down R P.1 p c).symm
    have e := u'.tables i (R.over T (o q)) y
    rw [e, ← (P.filled y (u.le.path p)).whole i c]; unfold tabsP; rw [up_congr e]
  · obtain ⟨t, c, rfl⟩ := mem_map.1 q; exact (new t (perm.symm.subset c)).2
  · split; exacts [rfl, ((spec y p).1 v k i q ‹_›).symm]
  · refine ⟨atoms y k, fun e z p => (short y k).elim (fun c => ?_) (· _)⟩
    simpa only [Atom.V.Short, (R.blind (known y k).1).1.fine.reads _ _ fun i q => up_congr (u'.tables i (atoms y k i q) z)] using
      (P.filled z (u.le.path p)).short y c e
  · simpa only [u'.tables _ ((R.weights w k).2.trans_le R.low.1)] using (P.filled y (u.le.path p)).limbed w k
/-- **Tables whose side is off are idle.** -/
theorem Pending.vacant (V : Vacant X sides σ τ L₀) (j : Pending X sides l a S r) (k : a.Far b) (u : X.Since τ L₀ a) (T : X.Staged rooted loose x) {n n' z numbers named}
    (B : Between X.all S r n) (old : ∀ y ∈ S.all, y ∈ X.all ∨ X.lo ≤ y.id) (C : Completed x S r n n' z numbers) (kept : (z.toDue named (ids S.copies)).Kept (· < X.lo) X.named b) {tenancies}
    (lets : Letting X x z S.all { l with tenancies }) (on : l.bits.isSome) (same : l.sides = sides) : ∀ t ∈ z.closing.map (·.toGrid.table),
      ∀ ρ ∈ tenancies.lookup t.id, ∀ h, b.L.path h → (σ h).at ρ.bit ρ.side = false → ρ.Idles t (b.θ h) := by
  refine forall_mem_map.2 fun t m ⟨bit, side, _⟩ e h p off => ?_
  obtain ⟨rfl, lined, q, sides', cases⟩ := lets.each t m on _ e
  obtain ⟨more, exact, perm, rfl⟩ := id C.same; have u' := u.far k; have p' := k.grown.le.path p
  obtain ⟨right, sheer⟩ := kept.closing _ (mem_map_of_mem m); have clean := (right.2.2 h p).2
  have down y (m : y ∈ x.closing ++ more) (le : X.first ≤ y.id) := let ⟨a, b⟩ := kept.closing _ (mem_map_of_mem m); down_up (R.off le) (right_bits a b p)
  have quiet y (m : y ∈ X.ys) (e : sides.find? (·.1 = y.toGrid.table.name) = some q) (n : Named X sides y) : Quiet X.all y (up X.named (b.θ h)) := fun x c i =>
    (V y m q e (n (e ▸ rfl)) h (u'.le.path p) (by rwa [sides']) x c i).imp_right fun v η r => by
      have eq i j := up_congr (named := X.named) (u'.tables i (R.sites x c i j) h)
      rw [Tensor.V.rat, (R.plated.sites x c).1.S.1.val_reads fun i j => eq i (.tail _ (mem_flatMap.2 ⟨_, .head _, j⟩))]
      unfold Site.V.bits; rw [at_congr (fun _ _ => rfl) (eq _ (.head _))]; exact v η r
  obtain ⟨c, e⟩ | ⟨c, some, e⟩ := cases
  · obtain ⟨G, le, -⟩ := R.plated.tables t (T.closes c)
    refine idles G ((T.closing t c).1 ▸ R.cards) tame_up lined (down t m le) clean fun y v i η r => ((quiet t (T.closes c) (same ▸ e)
      (fun s => lets.named t c on (same ▸ s) _ B.all) y ((old y v).resolve_right fun lo => (i ▸ R.low.2.1 t (T.closes c)).not_ge lo) i).2 η r).2
  obtain c | c := mem_append.1 (perm.subset ((mem_append.1 m).resolve_left c)); swap
  · obtain ⟨y, v⟩ := exists_mem_of_ne_nil _ some; rw [mem_on] at v
    exact absurd (v.2.symm.trans_lt ((B.sites y v.1).2.2 _ (.head _))) (C.tables t c).2.2.1.not_gt
  obtain ⟨y, v, name, named, still⟩ := j.still t c; obtain ⟨e₁, e₂⟩ := C.sound _ tame_up fun a v => (kept.exact a v).2 h p
  have G w (c : w ∈ r.tables) := And.intro (B.tables w c) (down w (mem_append_right _ (perm.symm.subset (mem_append_left _ c))) (R.low.1.trans (u.count.trans (j.new w c))))
  refine idles (G t c).1.1 ((G t c).1.2.2.2.1 ▸ R.cards) tame_up lined (G t c).2 clean (still h p' _ tame_up (fun i lt => k.up lt h)
    (quiet y v (by simpa [name, same] using e) (named on)) fun η r => ⟨fun w c => ?_, fun w c i => e₂ w (mem_append_left _ ?_) η r,
      fun w c a i => e₁ a (mem_append_right _ (mem_flatMap.2 ⟨w, c, i⟩)) η r⟩)
  · obtain ⟨⟨g, -, -, card, plain⟩, dn⟩ := G w c
    exact at_of_clean (card ▸ R.cards) g plain tame_up (clean_congr ((kept.closing _ (mem_map_of_mem (mem_append_right _
      (perm.symm.subset (mem_append_left _ c))))).1.2.2 h p).2 dn) η r
  · obtain ⟨t, c', e⟩ := mem_map.1 i; exact mem_flatMap.2 ⟨t, c', mem_on.2 ⟨c, e.symm⟩⟩
variable {p L}
theorem Stride.run (V : Vacant X sides σ τ L₀) (h : Stride A X τ L₀ sides σ p L) (T : X.Staged rooted loose x) (m : x ∈ plans) (fit : X.Fit Q own x) :
    hp A (run.V (sending Q own first) x) p L fun cs p' L' => L ≤ L' ∧ Stride A X τ L₀ sides σ p' L' ∧ Forall₂ (Sends A Q own L') (x.outputs.map (·.toP)) cs := by
  let _ := A.judge; let _ := A.walk
  obtain ⟨⟨S, r⟩, ⟨s, l⟩, d, _⟩ := p; obtain ⟨a₀, g, n, ⟨⟩, rfl, le, h, weights, u, book, j, H, -, same⟩ := h
  unfold run.V; extract_lets _ rest
  suffices ∀ W, let a : Spot' := ⟨(W, a₀.w.2), a₀.L, a₀.ν⟩; W.copies = a₀.w.1.copies → Poised A (· < X.lo) X.named s d a g → a.Lodged g σ l →
      hp A (rest ⟨⟩) ((S, r), (s, l), d, a.w.more a.w.2.d.links n) a.L _ from
    let ⟨k, st⟩ := h.stands.books (S := { a₀.w.1 with widest := 60 }) h.stands.1.plain (fun _ _ => id) ⟨rfl, rfl⟩
    hp_ite (fun _ => hp_bind (hp_lift (hp_lift (hp_lift (hp_modifyGet (this _ rfl (h.step k st .refl rfl) (H.on h.idle k .refl))))))) fun _ => this _ rfl h H
  clear H; intro W a e h H
  replace j : Pending X sides l a S r := { j with last := by unfold Lodging.V.returned; rw [show a.w.1.copies = _ from e]; exact j.last }
  refine hp_bind (hp_of (wp_completed (w := a.w.more _ n) R { book with } T) ?_)
  rintro ⟨z, _⟩ _ ⟨S₁, r₁, n', numbers, rfl, le', C, rfl, apart, book₁, none, none', -, all⟩
  obtain ⟨more, exact, perm, rfl⟩ := id C.same
  set named := S₁.named.filter fun y => y.carried → y.reads ⊆ x.stays ++ x.loose
  have known y (k : y ∈ named) := And.intro (book₁.named y (mem_filter.1 k).1) (of_decide_eq_true (mem_filter.1 k).2)
  have aux : ∀ t ∈ r.tables ++ numbers, t.hashed ∧ X.lo ≤ t.id := forall_mem_append.2 ⟨fun t k => ⟨(book.between.tables t k).2.1, book.seconds t k⟩,
    fun t k => ⟨(C.tables t k).1.2.1, book.count.trans (C.tables t k).2.2.1⟩⟩
  obtain ⟨due, sub⟩ := R.due T C (aux · · |>.2) (known · · |>.1) (nil_subset _) weights
  refine hp_bind (hp_get (hp_bind (hp_lift (hp_of (wp_tenancies R T rfl (fun t k => (aux t (perm.subset k)).2) ((perm.map _).nodup_iff.2 apart)) ?_))))
  rintro _ _ ⟨tenancies, rfl, lets⟩; rw [all] at lets
  refine hp_bind (hp_get (hp_bind ?_)); iterate 8 refine hp_lift ?_
  refine hp_wp (wp_require fun read => hp_bind ?_); iterate 8 refine hp_lift ?_
  refine hp_ghost (hp_bind (hp_lift (hp_map ?_))); simp only [map_id']
  have idle := h.idle; obtain ⟨on, h, kept⟩ := j.kept R P h { u with } T m fit.1 ⟨le, le'⟩ book.between C known (sub.antisymm fun _ ⟨y, k, q⟩ => ⟨y, mem_filter.2
    ⟨book₁.sub k, decide_eq_true fun c => let ⟨_, _, q, _⟩ := q; absurd (by rw [q]) ((if_pos c).mp (P.kinds y k))⟩, q⟩)
    (fun y k => book₁.short y (mem_of_mem_filter k)) (of_decide_eq_true read)
  have vacant on' := j.vacant R P V on.far { u with } T book.between (let ⟨_, e, k⟩ := book.sites; e ▸ fun y c => (mem_append.1 c).symm.imp_right (k y)) C kept lets on' (same on')
  replace u := Since.far (a := a) { u with } on.far
  obtain ⟨h, H⟩ := poised_since h (H.on idle on .refl) idle H n'
  refine hp_mono (hp_stage (l := { l with tenancies }) h { H with keyed := { H.keyed with keys h D μ v := { H.keyed.keys h D μ v with } } } ⟨{ due with }, fun i k => (j.last i k).1, lets.fits⟩ kept
    (forall_mem_map.2 (forall_mem_append.2 ⟨fun t k => (h.low _ (R.low.2.1 t (T.closes k))).1, fun t k => .inr ((mem_append.1 (perm.subset k)).elim
      (fun k => ⟨j.new t k, (book.between.numbered.2 t k).trans_le le'⟩) fun k => (C.tables t k).2.2.imp_left le.trans)⟩)) vacant (G := fun cs L => Forall₂ (Sends A Q own L) (x.outputs.map (·.toP)) cs) (fun _ _ _ le => .imp fun _ _ => .mono le)
    fun b g d₁ d w k I => .mapM (fun l cs d w => Afoot A b g d₁ d w ∧ Forall₂ (Sends A Q own w.2) l cs) ⟨I, .nil⟩ fun _ o _ _ _ _ e ⟨I, all⟩ =>
      (I.send R.cards (fun y p => P.aim y ((u.far k).le.good y p)) fun f => ?_).mono
        fun _ _ _ q => ⟨q.1, rel_append (all.imp fun _ _ => .mono q.2.1) (.cons q.2.2 .nil)⟩) ?_
  · obtain ⟨o, c, rfl⟩ := mem_map.1 (e ▸ by simp : o ∈ x.outputs.map (·.toP))
    refine ⟨fit.2 o c f, fun y p v t => (P.told y ((u.far k).le.path p) o (mem_flatMap.2 ⟨x, m, c⟩) v f t).congr (fit.2 o c f)
      (forall_mem_map.2 fun q t i l => ((u.far k).tables i (R.over T ?_) y).symm) (fun _ _ => rfl) fun _ _ _ _ => rfl⟩
    exact T.due _ (mem_append_right _ (mem_flatMap.2 ⟨o, c, mem_map_of_mem t⟩)) (toP_tensorReads ▸ l)
  rintro ⟨ks, ⟨cs, _⟩, _⟩ ⟨⟨s₂, l₂⟩, d₂, w₂⟩ L₂ ⟨ν, g₂, k, h₂, H₂, after, unlet, com, sent, is, sources⟩
  dsimp only at is; have mem q (c : q ∈ ks) : q ∈ l₂.returned w₂.1 := is ▸ c; replace u := u.far k
  have on₂ (e : l₂.bits.isSome) : l.bits.isSome ∧ l₂.sides = l.sides := after.2.2.elim (fun v => ⟨v.1 ▸ e, v.2⟩) fun v => nomatch (show l₂.bits = _ from v) ▸ e
  refine hp_bind (hp_of (wp_takeCopies (P := fun q y => Spot'.Sheer _ q.whole.id ∧ (l₂.bits.isSome → Named X sides y)) R (book₁.later k.count k.queries) h₂.stands.1.d.1 (fun q c => ?_) (fun _ => Pending X sides l₂ ⟨w₂, L₂, ν⟩)
    (.start ⟨none, none'⟩) fun _ q _ _ _ _ _ _ _ _ _ _ _ c o => Pending.copy R P h₂ H₂ u (mem q c) o) ?_)
  · obtain ⟨pos, F, right, -, free, -⟩ := returned_right h₂.idle H₂ (mem q c)
    refine ⟨pos, F, fun e => ?_, F.same.1 ▸ right.2.1, fun y v i => ?_⟩
    · have K := h₂.idle.copies q (mem_of_mem_filter (returned_none (Direct.Ho.bare H₂.keyed h₂.stands.1 e).2.1 _ ▸ mem q c)); exact K.last ▸ K.of
    obtain ⟨t, its, i⟩ := Option.map_eq_some_iff.1 i.symm
    obtain ⟨rfl, sheer⟩ := sources q c t its _ (mem_map_of_mem v) i.symm; replace free := free _ its
    replace v := (mem_append.1 v).resolve_right fun v => by simp [show _ = _ from (aux y (perm.subset v)).1] at free
    exact ⟨⟨T.closes v, free, (T.closing y v).1, its⟩, sheer, fun e c => lets.named y v (on₂ e).1 (same (on₂ e).1 ▸ c) _ book.between.all⟩
  rintro _ _ ⟨S₃, r₃, links, n₃, rfl, le₃, ok, sub, book₃, j⟩
  obtain ⟨k₃, h₃⟩ := h₂.links sub ok
  exact hp_pure ⟨on.grown.le.trans k.grown.le, ⟨⟨w₂.more links _, L₂, ν⟩, g₂, n₃, rfl, rfl, le₃, h₃, com ▸ weights, u.far k₃.far, book₃, { j with },
    H₂.on h₂.idle k₃ .refl, unlet, fun e => (on₂ e).2.trans (same (on₂ e).1)⟩, sent⟩
/-- **All stages.** -/
theorem Stride.loop (V : Vacant X sides σ τ L₀) {l : List Plan.V} (h : Stride A X τ L₀ sides σ p L) (T : AllStaged X.first X.all X.ys X.weights X.integers rooted loose l) (sub : l ⊆ plans)
    (fit : ∀ x ∈ l, X.Fit Q own x) : hp A (l.flatMapM (run.V (sending Q own first))) p L fun cs p' L' =>
      L ≤ L' ∧ Stride A X τ L₀ sides σ p' L' ∧ Forall₂ (Sends A Q own L') ((outputs l).map (·.toP)) cs := by
  let _ := A.judge
  induction l generalizing rooted loose p L with
  | nil => exact hp_pure ⟨le_rfl, h, .nil⟩
  | cons x later ih =>
    rw [flatMapM_cons, outputs, flatMap_cons, map_append]
    exact hp_then (h.run R P V T.1 (sub (.head _)) (fit x (.head _))) fun _ _ _ u => hp_then (ih u.2.1 T.2 (subset_of_cons_subset sub) fun y m => fit y (.tail _ m))
      fun _ _ _ v => hp_pure ⟨u.1.trans v.1, v.2.1, rel_append (u.2.2.imp fun _ _ => .mono v.1) v.2.2⟩
end Readable.Direct.Dy.Ho
