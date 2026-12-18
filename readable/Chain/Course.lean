-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of long requests, for soundness. -/
import Chain.Mid
import Chain.Opened
import Chain.ToldSound
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy.Account
open List Bfloat Stand Readable.Chain Chain
attribute [local instance] strictWalk
section
variable [Setting] [Unclassed] [Bfloat] {X : Account} {A A' : Hashes → Prop} {rooted loose : List ℕ} {E E' : List Table.V} {m : ℕ} {v v' : Direct.F} {γ γ' : Ghost}
  {s : Floats.V} {d d' : Descent.V} {w w' : All} (h : X.Held A rooted loose E m v γ s d w)
include h
theorem Held.mono (g : ∀ Ω, Alike w Ω γ.Ω → A Ω → A' Ω) (e : E' ⊆ E := by exact Subset.refl _) : X.Held A' rooted loose E' m v γ s d w :=
  { h with holds a b c Ω u := g Ω u (h.holds a b c Ω u), late t k := h.late t (e k) }
/-- Steps that leave the tables as they are. -/
theorem Held.step {lo K} (l : w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2) (θ : γ'.θ = γ.θ) (base : γ.base ⊆ γ'.base) (rest : AtRest lo K γ' s d' w')
    (old : ∀ i, K i → i < m ∧ (i < X.lo → i ∈ rooted ∨ (d.commitments i).isSome)) (same : d'.commitments = d.commitments)
    (back : γ'.Holds w' (d'.owed γ'.θ + v') → γ.Holds w (d.owed γ.θ + v)) : X.Held A rooted loose E m v' γ' s d' w' := by
  have alike Ω (a : Alike w' Ω γ'.Ω) : Alike w Ω γ.Ω := fun u k => (a u (l.hashed u k).1).trans (l.past.hashed u k).2
  refine ⟨rest.widen (fun _ => id) (fun _ => And.left) fun i k => ⟨spare rest (rest.hard i k), same ▸ old i k⟩, fun i c => (h.low i c).imp_left (base ·),
    same ▸ h.weights, h.mark.imp_right (·.trans l.count), fun Ω a => θ ▸ h.refs Ω (alike Ω a), fun y j k => (l.hashed _ (h.roots y j k)).1,
    fun t k => let ⟨a, b, c, e⟩ := h.late t k; ⟨a, ⟨b.1, base b.2.1, (l.hashed _ b.2.2.1).1, θ ▸ b.2.2.2.trans (under_congr (l.past.hashed _ b.2.2.1).2).symm⟩,
      c.imp_left (base ·), e⟩, h.carried, fun a b c Ω u => h.holds (back a) b (fun y k => ?_) Ω (alike Ω u)⟩
  have := c y k; have e := (l.keeps _ (h.rest.carried y k).2).2
  simpa only [Number.Ranged, Carried.V.Right, numbersOf, Number.at, SecretV.at, e, θ] using this
theorem Held.more {n links} (le : w.2.s.count ≤ n) (ok : (w.more links n).2.d.Ok) (sub : w.2.d.links ⊆ links) : let γ' := γ.grow (Set.Ico w.2.s.count n)
    X.Held A rooted loose E m v γ' s d (w.more links n) ∧ w.2.Past γ.μ γ.Ω γ.μ γ.Ω (w.more links n).2 ∧ ∀ i, w.2.s.count ≤ i → i < n → Spare γ' s i :=
  let ⟨a, b, c⟩ := h.rest.more le ok sub; ⟨h.step b rfl (fun _ => .inl) a (fun _ => And.right) rfl (c _), b.past, fun _ p q =>
    ⟨.inr ⟨p, q⟩, fun x k => (((h.rest.paged.made x k).2.2.trans_le h.rest.fine.base).trans_le p).ne⟩⟩
end
variable [Setting] [Unclassed] [M : Far] (X : Account) (Q : Readable.Seating.V) (own : String → Own) (all : List Holder) (μ : Meanings) (Ω : Hashes)
abbrev Entry := Dy.Chain.Region.V × Fold.V × Table.V
def Ranged (c : Entry) : Prop := ∀ n ∈ c.2.1.words, n.Ranged μ
/-- What a layer's stage leaves owed, and what the prime's stage gives. -/
def Owed (c : Entry) : Prop := Ranged μ c ∧ c.2.1.Right (X.exact Ω c.1.number) (numbersOf μ)
def Paid (c : Entry) : Prop := Ranged μ c ∧ ∀ Θ, Θ c.2.2.id = (.lift <| c.2.2.under Ω ·) → (∀ i < X.lo, Θ i = X.exact Ω i) →
  c.2.1.Summed (c.1.pairs Θ) 0 (c.1.keys.val Θ) (numbersOf μ)
structure Entered (c : Entry) : Prop where
  (fold : c.2.1.Fine) (late : X.Late c.2.2) (region : c.1.toP.Fine)
  keys : c.1.keys.Good ∧ Tensor.reads.V c.1.keys ⊆ c.2.2.id :: Region.reads.V c.1 ∧ c.1.keys.axes ⊆ Model.tokens ++ Bfloat.heads
abbrev Whole := (Sites.V × Relation.V) × Floats.V × Descent.V × All
variable (B : Hashes → Prop) (T : Hashes → Holder → Prop) (k : ℕ)
/-- Sums with tables under k are paid. -/
def Yielded (told : Told.V) (old new : List Entry) : Prop :=
  (∀ c ∈ old, c.2.2.id < k ∨ X.Paid μ Ω c) → (∀ c ∈ new, X.Owed μ Ω c) → B Ω ∧ told.Gives own all μ (T Ω)
/-- **Between stages.** The claim gives B, and T of each reader, and v rides beside it. -/
structure Mid (rooted loose : List ℕ) (first : List Table.V) (v : Direct.F) (a : Dy.Chain.Course.V)
    (γ : Ghost) (p : Whole) (s : Floats.V) (u : Direct.F) (m : ℕ) (old new : List Entry) : Prop where
  (riders : p.2.1 = { s with riders := p.2.1.riders } ∧ Direct.Lasting p.2.1.riders u γ.μ p.2.2.2.2.s)
  stays : a.stays ⊆ rooted ∧ rooted ⊆ ids (X.ys.filter (·.hashed)) ∧ ∀ i ∈ X.weights ++ rooted ++ loose, i < X.lo
  held : X.Held (X.Yielded own all γ.μ · B T k a.told old new) rooted loose (first ++ Course.keys.V { a with carried := old } a.stays)
    m (u + v) γ s p.2.2.1 p.2.2.2
  (split : a.carried = old ++ new ∧ a.newest = new.map (·.2.2)) (book : (X.given 0 []).Book p.1.1 p.1.2 p.2.2.2) (told : a.told.Fixed own p.2.2.2.2.s)
  entered : ∀ c ∈ a.carried, X.Entered c ∧ ∀ n ∈ c.2.1.words, p.2.2.2.2.s.Fixed (Number.words.V n cardCount).key
  fresh : k ≤ m ∧ let l := p.1.2.tables.map (·.toGrid.table) ++ a.newest; (l.map (·.id)).Nodup ∧ ∀ t ∈ l, m ≤ t.id ∧ Spare γ s t.id
  rules : (∀ y ∈ a.rules, X.Extra rooted loose a.newest y) ∧ ∀ μ Ω, (∀ y ∈ a.rules, X.Zero a.newest Ω y) → ∀ c ∈ new, X.Paid μ Ω c → X.Owed μ Ω c
  last : ids p.1.1.copies ⊆ p.2.2.2.1.copies.map (·.pieces.id)
  right : ∀ c ∈ p.2.2.2.1.copies, c.source.isSome → ∀ u, (X.given u []).Copies γ p.2.2.2 (Doubled p.1.1 p.1.2) c
def Tells (x : Step.V) (h : Holder) : Prop := ∀ y ∈ x.toPlan.outputs, Chain.Said y.toP (X.ref Ω) (h.arrays own)
def kin (r : Dy.Chain.Region.V) : Tabs Direct.F → Chain.Bits := r.toP.bits
variable {X Q own all μ Ω} {μ' : Meanings} {c : Entry}
omit M in
theorem words_congr {x : Fold.V} (e : ∀ n ∈ x.words, μ' (Number.words.V n cardCount).key = μ (Number.words.V n cardCount).key) :
    (∀ n ∈ x.words, n.Ranged μ' → n.Ranged μ) ∧ x.number (R := Dya) (numbersOf μ' · ·) = x.number (R := Dya) (numbersOf μ · ·) := by
  have k n (m : n ∈ x.words) : n.at μ' = n.at μ := by simp only [Number.at, SecretV.at, e n m]
  exact ⟨fun n m => by simp only [Number.Ranged, k n m, imp_self], by simp only [Fold.V.number, numbersOf, k _ (.head _), k _ (.tail _ (.head _))]⟩
theorem debt_congr (e : ∀ n ∈ c.2.1.words, μ' (Number.words.V n cardCount).key = μ (Number.words.V n cardCount).key) :
    (X.Owed μ' Ω c → X.Owed μ Ω c) ∧ (X.Paid μ' Ω c → X.Paid μ Ω c) := have k := words_congr e
  ⟨.imp (fun a n m => k.1 n m (a n m)) k.2.symm.trans, .imp (fun a n m => k.1 n m (a n m)) fun a Θ b c => k.2.symm.trans (a Θ b c)⟩
variable {B T k rooted loose first v a γ p s u m old new held} {S : Sites.V} {r : Relation.V} {z : Floats.V} {d d' : Descent.V} {w w' : All} {γ' : Ghost}
theorem Mid.past (h : X.Mid own all B T k rooted loose first v a γ p s u m old new) {Ω'} (l : p.2.2.2.2.Past γ.μ γ.Ω μ Ω' w'.2) :
    (∀ c ∈ a.carried, X.Entered c ∧ ∀ n ∈ c.2.1.words, w'.2.s.Fixed (Number.words.V n cardCount).key) ∧
    ∀ c ∈ old ++ new, ∀ Ω, (X.Owed μ Ω c → X.Owed γ.μ Ω c) ∧ (X.Paid μ Ω c → X.Paid γ.μ Ω c) :=
  ⟨fun c j => (h.entered c j).imp_right fun e n i => (l.keeps (e n i)).1,
    fun c j _ => debt_congr fun n i => (l.keeps ((h.entered c (h.split.1 ▸ j)).2 n i)).2 (words_picks n).2⟩
theorem Mid.step (h : X.Mid own all B T k rooted loose first v a γ ((S, r), z, d, w) s u m old new) {v'} (l : w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2)
    (same : γ'.ref = γ.ref ∧ γ.base ⊆ γ'.base ∧ w'.1.copies = w.1.copies ∧ ∃ l, w'.last = { w.last with onCopies := l })
    (H : ∀ {A E}, X.Held A rooted loose E m (u + v) γ s d w → X.Held A rooted loose E m (u + v') γ' s d' w') :
    X.Mid own all B T k rooted loose first v' a γ' ((S, r), z, d', w') s u m old new :=
  let ⟨e, base, copies, _, last⟩ := same; have ⟨b, c⟩ := h.past l.past; have t := h.told.later (all := all) fun i _ => l.keeps i
  { h with
    riders := h.riders.imp_right (·.past l.past), book := h.book.later l.count l.queries, told := t.1, entered := b, last := copies ▸ h.last
    held := (H h.held).mono fun Ω _ y p q => (y (fun x j => (p x j).imp_right (c x (mem_append_left _ j) Ω).2)
      fun x j => (c x (mem_append_right _ j) Ω).1 (q x j)).imp_right (t.2 _)
    fresh := h.fresh.imp_right (.imp_right fun y x j => (y x j).imp_right (.imp_left (base ·)))
    right x i j v Ω y Θ b c f g q := by
      rw [e, last]; exact h.right x (copies ▸ i) j v Ω (fun t n => (y t (l.hashed t n).1).trans (l.past.hashed t n).2) Θ b c f g q }
theorem Mid.later (h : X.Mid own all B T k rooted loose first v a γ ((S, r), z, d, w) s u m old new) {v'} (l : γ.Later w γ' w')
    (rest : AtRest (Spare γ s) (fun i => Spare γ s i ∧ i < m ∧ (i < X.lo → i ∈ rooted ∨ (d.commitments i).isSome)) γ' s d' w')
    (e : d'.commitments = d.commitments) (back : γ'.Holds w' (d'.owed γ'.θ + (u + v')) → γ.Holds w (d.owed γ.θ + (u + v))) :
    X.Mid own all B T k rooted loose first v' a γ' ((S, r), z, d', w') s u m old new :=
  h.step l.low ⟨l.same.2.1, l.same.2.2.1.ge, l.riders.2.1, l.last⟩ (·.step l.low l.same.1 l.same.2.2.1.ge rest (fun _ => And.right) e back)
omit M in
theorem mem_keys {a : Dy.Chain.Course.V} {l t} : t ∈ Dy.Chain.Course.keys.V a l ↔ ∃ c ∈ a.carried, c.1.k.table.id ∈ l ∧ c.2.2 = t := by
  simp only [Dy.Chain.Course.keys.V, mem_map, mem_filter, decide_eq_true_eq, and_assoc]
omit M in
/-- What the text hands to the stage. -/
theorem dues {x z : Plan.V} {a : Dy.Chain.Course.V} {p q : Table.V → Bool} {n named opens copies lasting H} (e : z.ahead = x.ahead ∧ x.behind ⊆ z.behind)
    (early : ∀ t ∈ (x.ahead.partition p).1, Table.asHashed.V t ∈ H) :
    let closing := first ++ z.closing.flatMap fun t => t.toGrid.table :: Dy.Chain.Course.keys.V a [t.toGrid.table.id]
    let l := ((x.ahead.partition p).2 ++ z.behind).partition q; (∀ t ∈ closing, t.id ∉ Dy.Chain.Course.all.V a x.stays) →
    Dues x z ⟨closing, l.2, a.newest ++ l.1, x.due.map (·.toP), z.exact.take n ++ a.rules ++ z.exact.drop n, named, opens, copies, lasting,
      (· ∈ Dy.Chain.Course.all.V a x.stays)⟩ a.newest (first ++ Dy.Chain.Course.keys.V a (ids z.closing)) (Dy.Chain.Course.keys.V a x.stays) a.rules H := by
  intro closing l apart
  have c t : t ∈ closing ↔ t ∈ z.closing.map (·.toGrid.table) ++ (first ++ Dy.Chain.Course.keys.V a (ids z.closing)) := by
    simp only [closing, mem_append, mem_flatMap, mem_cons, mem_keys, ids, mem_map, not_mem_nil, or_false, and_or_left, exists_or]
    exact or_left_comm.trans (or_congr (by simp [eq_comm]) (or_congr_right
      ⟨fun ⟨y, j, c, i, e, o⟩ => ⟨c, i, ⟨y, j, e.symm⟩, o⟩, fun ⟨c, i, ⟨y, j, e⟩, o⟩ => ⟨y, j, c, i, e.symm, o⟩⟩))
  refine ⟨c, fun t => ?_, fun t => ?_, rfl, fun y => ?_, fun _ => decide_eq_true_iff, fun t i y j o =>
    apart y ((c y).2 (mem_append_right _ j)) (o ▸ mem_append_right _ (mem_map_of_mem i))⟩
  · simp only [l, partition_eq_filter_filter, mem_append, mem_filter, e.1]; tauto
  · have := early t; have := @e.2 t; cases b : p t <;> cases o : q t <;> simp [l, b, o] at * <;> tauto
  · conv_rhs => rw [← take_append_drop n z.exact]
    simp only [mem_append]; tauto
variable [Lengthy] (R : X.Ready) (f : Framed)
include R f
/-- The table of folded values, for every judge. -/
theorem wp_fold [Judge] (book : (X.given 0 []).Book S r w) {fold q} (p : q.2.1.Paired q.2.2) (fine : ∀ y ∈ fold, y.Fine) :
    wp (declaring (foldKeys.V fold q)) ((S, r), z, d, w) fun c p => ∃ y ∈ fold, ∃ keys t known n, c.1 = ({ q.2.1 with keys }, y, t) ∧
      p = (({ S with numbers := known }, r), z, d, w.more w.2.d.links n) ∧ (w.2.s.count ≤ t.id ∧ t.id < n) ∧ Keyed q.2.1 q.2.2 y keys t c.2 ∧
      X.Entered c.1 ∧ Tensor.reads.V c.2 ⊆ t.id :: Tensor.reads.V q.2.2 ∧ (X.given 0 []).Book p.1.1 r p.2.2.2 := by
  obtain ⟨name, g, values⟩ := q; obtain _ | y := fold; · exact wp_declaring (P := ⊥) .fail fun _ _ _ => False.elim
  refine wp_declaring' (Places.lift (makes_residues (fine y rfl)) _ _ _ book.between.cached) ?_
  rintro ⟨⟨c, _⟩, _⟩ n le ⟨⟨⟨_, rfl⟩, k, rfl⟩, is⟩
  refine wp_declaring' (gives_foldValues f p (R.ready 0 []).cards (fine y rfl) is k) ?_
  rintro ⟨⟨⟨_, t, rule⟩, _⟩, _⟩ n' le'; dsimp only; rintro ⟨keys, known, rfl, rfl, rfl, k, lt, K⟩
  refine wp_declaring' (Places.lift .require _ _ _ k) ?_
  rintro ⟨⟨c, _⟩, _⟩ n'' le''; dsimp only; rintro ⟨⟨⟨_, rfl⟩, cached, rfl⟩, e⟩; replace e := of_decide_eq_true e
  refine wp_declaring (.pure (Q := fun y _ => y = _) rfl) ?_; rintro _ n₃ le₃ rfl
  have := book.later (w' := w.more w.2.d.links n₃) (le.trans (le'.trans (le''.trans le₃))) fun _ q j => ⟨q.onCopies, j⟩
  exact ⟨y, rfl, keys, t, _, _, rfl, rfl, ⟨le.trans lt.1, lt.2.trans_le (le''.trans le₃)⟩, K, ⟨fine y rfl, ⟨K.plain.1, K.plain.2.1, K.plain.2.2,
    book.count.trans (le.trans lt.1)⟩, { p.fine with }, K.good.2, e.2⟩, e.1, { this with between := { this.between with cached } }⟩
variable (far : Distant) (fit : Tellers Q own) (few : all.length ≤ requests.V Q * (42 + verdicts))
include far fit few
theorem Mid.run (h : X.Mid own all B T k rooted loose first v a γ p s u m old new) {x : Step.V} (U : X.Staged x.own rooted loose x.toPlan) (F : X.Fit x) :
    wp (Step.run.V Q own held first a x) p fun a' p' => ∃ γ' m new, p.2.2.2.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p'.2.2.2.2 ∧
      new.map (kin ·.1) = (pairing [x]).map (kin ·.2.1) ∧ X.Mid own all (fun Ω => B Ω ∧ X.Shown Ω x.toPlan) (fun Ω h => T Ω h ∧ X.Tells own Ω x h) k
        x.toPlan.stays x.toPlan.loose [] v a' γ' p' p'.2.1 0 m a.carried new := by
  obtain ⟨⟨S, r⟩, z, d, w⟩ := p; have Q₀ := R.ready 0 []; unfold Step.run.V
  refine wp_bind (wp_get (wp_then (Bill.wp_completed (R.ready 0 x.own) { h.book with } U.staged) ?_))
  rintro ⟨y, _⟩ _ ⟨S₁, r₁, n, numbers, rfl, le, C, rfl, -, book₁, none, none', -⟩
  refine wp_bind (wp_get (wp_bind ?_)); iterate 8 refine wp_lift ?_
  refine wp_require fun e => wp_bind ?_; iterate 8 refine wp_lift ?_
  refine wp_ghost ?_; obtain ⟨-, apart, among⟩ := of_decide_eq_true e; clear e
  obtain ⟨-, -, spare⟩ := h.held.more le h.held.rest.fine.low.d.1 (Subset.refl _)
  obtain ⟨-, l₀, -⟩ := h.held.rest.more le h.held.rest.fine.low.d.1 (Subset.refl _)
  have h₁ := h.step (γ' := γ.grow _) l₀ ⟨rfl, fun _ => .inl, rfl, _, rfl⟩ fun k => (k.more le k.rest.fine.low.d.1 (Subset.refl _)).1
  extract_lets rest
  suffices ∀ γ₂ w₂, (γ.grow _).Later (w.more w.2.d.links n) γ₂ w₂ → X.Mid own all B T k rooted loose first v a γ₂ ((S, r), z, d, w₂) s u m old new →
      (∀ t ∈ (x.toPlan.ahead.partition _).1, Table.asHashed.V t ∈ w₂.2.b.hashed) → wp (rest ()) ((S₁, r₁), z, d, w₂) _ from
    wp_ite (fun e => this _ _ .refl h₁ (isEmpty_iff.1 e ▸ nofun)) fun _ => wp_bind (wp_lift (wp_lift (wp_lift (wp_mono h₁.held.rest.hashTables
      fun _ _ ⟨_, j, _, b, c⟩ => this _ _ j.later (h₁.later j.later b rfl fun o => (j.holds (j.later.same.1 ▸ o)).1) c))))
  clear h₁; intro γ₂ w₂ l₁ h₂ early
  have under t j := ((h.fresh.2.2 t j).2.1).trans_le h.held.rest.fine.base
  have shape : y.ahead = x.toPlan.ahead ∧ x.toPlan.behind ⊆ y.behind := by obtain ⟨_, _, -, rfl⟩ := C.same; exact ⟨rfl, fun _ k => mem_append_left _ (mem_append_right _ k)⟩
  have order := (perm_append_comm (l₁ := numbers.map (·.toGrid.table)) (l₂ := a.newest)).append_left (r.tables.map (·.toGrid.table))
  rw [← append_assoc, ← append_assoc, ← map_append] at order; replace book₁ := book₁.later l₁.low.count l₁.low.queries
  obtain ⟨⟨refs, fine, sub, bits⟩, next⟩ := h₂.held.stage R U F.roots C (dues shape early fun t j => of_decide_eq_true (all_eq_true.1 apart t j)) (fun t j => by
      simp only [mem_append, mem_keys, h.split, mem_map, all_eq_true, decide_eq_true_eq, ids, Ruled.V.id] at j among ⊢; grind)
    (forall_mem_append.2 ⟨h.book.between.tables, fun t j => (C.tables t j).1⟩)
    (h.split.2 ▸ forall_mem_map.2 fun c j => (h.entered c (h.split.1 ▸ mem_append_right _ j)).1.late) rfl ((order.map _).nodup_iff.2 (by
      rw [map_append, map_map]; exact nodup_append.2 ⟨h.fresh.2.1, C.nodup, forall_mem_map.2 fun t i => forall_mem_map.2 fun c j =>
        ((under t i).trans_le (C.tables c j).2.2.1).ne⟩)) (fun t j => (mem_append.1 (order.subset j)).elim (h₂.fresh.2.2 t) fun j =>
      let ⟨c, i, e⟩ := mem_map.1 j; have b := (C.tables c i).2.2; e ▸ ⟨h.held.mark.2.trans b.1, (spare _ b.1 b.2).imp_left (l₁.same.2.2.1.ge ·)⟩)
    h.rules.1 (fun c j => (mem_filter.1 j).imp (book₁.named c) of_decide_eq_true) h₂.last h₂.right
  refine wp_bind (wp_lift (wp_map ?_)); simp only [map_id']; rw [show z = _ from h₂.riders.1]
  refine wp_mono (@AtRest.wide _ _ _ _ _ _ _ Direct.telling h₂.held.rest far _ _ _ _ _ _ _ _ _ v refs fine sub bits h₂.riders.2 (forall_mem_nil _) (fun b _ => b.Fixed own)
    (fun b θ μ => ∀ T, a.told.Gives own all γ₂.μ T → b.Gives own all μ fun h => T h ∧ ∀ y ∈ _, Chain.Said y θ (h.arrays own))
    (fun _ _ _ => goes_stepPast fit few (forall_mem_map.2 fun o j => (F.said o j).toP) h₂.told) _ (does_carrying f)) ?_
  rintro ⟨ks, ⟨told, late⟩, _⟩ ⟨s₃, d₃, w₃⟩ ⟨γ₃, Ω₁, μ, _, K, fixed, keeps, back⟩; let _ := Direct.telling
  have zero : late.elim 0 (fun z => z.1.pending z.2 γ₃.θ) = 0 := by
    cases late; exacts [rfl, by simp [LateSum.V.pending, (carried_fold (K.late _ rfl).1).1]]
  obtain ⟨H, sums, sources⟩ := @next Direct.telling _ _ _ _ _ _ (0 + v) _ _ K fun a b c e =>
    let ⟨i, j, l, o, q, _⟩ := back (by rwa [zero, add_comm v]) b c e; ⟨i, j, l, o, q⟩
  have past := K.crossed.past; have l := past.choose_spec.1; obtain ⟨entered, debts⟩ := h₂.past past
  obtain ⟨fixed, gives⟩ := fixed.later (all := all) fun i _ => keeps i
  replace book₁ : (X.given 0 []).Book S₁ r₁ w₃ := { book₁.later l.count l.queries with }
  have is := K.copies; dsimp only at *
  suffices ∀ (new' : List Entry) rules S₂ n, w₃.2.s.count ≤ n → new'.map (kin ·.1) = (pairing [x]).map (kin ·.2.1) → S₂.copies = [] →
      (X.given 0 []).Book S₂ r₁ (w₃.more w₃.2.d.links n) → (∀ c ∈ new', new' = [c] ∧ (w₃.2.s.count ≤ c.2.2.id ∧ c.2.2.id < n) ∧ X.Entered c ∧
        ∀ n ∈ c.2.1.words, w₃.2.s.Fixed (Number.words.V n cardCount).key) → (∀ Ω, Alike w₃ Ω γ₃.Ω → (∀ c ∈ new', X.Owed γ₃.μ Ω c) → ∀ z ∈ late,
        let D := carryDuty (x.pairs.map (·.2.1.number)); (∀ n ∈ z.1.rest.last D.more, n.Ranged γ₃.μ) ∧ D.Owed z.1.rest (up X.named γ₃.θ) (z.1.rest.at γ₃.θ) (numbersOf γ₃.μ)) →
      (∀ y ∈ rules, X.Extra x.toPlan.stays x.toPlan.loose (new'.map (·.2.2)) y) ∧ (∀ μ Ω, (∀ y ∈ rules, X.Zero (new'.map (·.2.2)) Ω y) → ∀ c ∈ new', X.Paid μ Ω c → X.Owed μ Ω c) →
      wp (takeCopies.V y.closing ks >>= fun _ => pure (⟨told, _, a.carried ++ new', new'.map (·.2.2), rules⟩ : Dy.Chain.Course.V))
        ((S₂, r₁), s₃, d₃, w₃.more w₃.2.d.links n) _ by
    refine wp_bind (wp_elim (fun e => wp_pure ?_) fun q e => ?_)
    · have := this [] [] _ _ le_rfl (by simp [e]) none' book₁ (by simp) (fun _ _ _ z j => by
        obtain ⟨-, b, -, c⟩ := carried_fold (K.late z j).1; dsimp only; rw [b, c, e]; simp) (by simp)
      rw [append_nil] at this; exact this
    obtain ⟨paired, reads, blind, reads', imp⟩ := F.pairs q e; have mine : q.2.1.number ∈ x.own := by simp [e]
    rw [show (x.pairs.map _).elim _ _ = late.map (foldOf.V ·.1) by rw [e]; rfl]
    refine wp_then (wp_fold R f book₁ paired fun y j => let ⟨z, j, o⟩ := Option.map_eq_some_iff.1 j; o ▸ (carried_fold (K.late z j).1).2.2.1 (by simp [e])) ?_
    rintro ⟨_, rule⟩ _ ⟨_, j, keys, t, known, n, rfl, rfl, lt, keyed, entry, read, book⟩; obtain ⟨z, rfl, rfl⟩ := Option.map_eq_some_iff.1 j
    obtain ⟨-, b, -, g⟩ := carried_fold (K.late z rfl).1; have words := (K.late z rfl).2; rw [b, e] at words
    refine wp_bind ?_; iterate 8 refine wp_lift ?_
    refine wp_ghost (wp_pure (this [_] [rule] { S₁ with numbers := known } n (lt.1.trans lt.2.le) (by simp [e]; rfl) none' book (forall_mem_singleton.2 ⟨rfl, lt, entry, words⟩)
      (fun Ω i o => ?_) ⟨forall_mem_singleton.2 ⟨keyed.good.1, List.Subset.trans read (cons_subset_cons _ reads'), fun Θ Θ' i => keyed.blind _ _
        (i.1 _ fun y j o => absurd (o ▸ R.site j) entry.late.2.2.2.not_gt) fun _ => i.blind R.plated.good paired.good.1 blind⟩,
        fun μ Ω zero => forall_mem_singleton.2 (.imp_right fun paid => ?_)⟩))
    · rintro _ ⟨⟩; dsimp only; rw [b, g, e]; refine (o _ (.head _)).imp_right ?_
      rintro o _ ⟨⟩; rwa [up_congr (sums Ω i _ mine), R.up_ref]
    let Θ : Tabs Dya := Function.update (X.exact Ω) t.id (.lift <| t.under Ω ·)
    have low i (j : i < X.lo) : Θ i = X.exact Ω i := Function.update_of_ne (j.trans_le entry.late.2.2.2).ne ..
    have same i (j : i ∈ x.toPlan.stays ++ x.toPlan.loose) : X.toBill.exact Ω i = Θ i := let ⟨y, b, c⟩ := R.tabled U (.inr j)
      c ▸ ((low _ (Q₀.low.2.1 y b)).trans (R.off (R.table b)).1).symm
    refine (paid Θ (Function.update_self ..) low).trans ((keyed.folds Θ (fun i l o => ?_)
      (zero rule (.head _) Θ (forall_mem_singleton.2 (Function.update_self ..)) low)).symm.trans (congrArg _ ?_))
    · simp only [Θ, Function.update_apply]; split; exacts [lift_bit (under_bit ..), tame (X := X) (Ω := Ω) i l o]
    · rw [R.exact_number (U.sub mine) (imp _), limbs_congr paired (fun i j => same i (mem_append_left _ (reads j)))
        fun _ _ => paired.good.1.val_reads fun i j => same i (reads' j)]
  intro new' rules S₂ n le₂ kins none' book each owed extra
  obtain ⟨H₂, past₂, spare₂⟩ := H.more le₂ H.rest.fine.low.d.1 (Subset.refl _); have V := H.rest.between
  refine wp_then (Bill.wp_takeCopies (P := fun _ u => ∀ Ω, Alike w₃ Ω γ₃.Ω → γ₃.ref u.id = X.ref Ω u.id) Q₀ book H.rest.fine.low.d.1 (fun k j => ?_) (fun done S r => (∀ z ∈ r.tables, n ≤ z.id) ∧
    ids S.copies ⊆ w₃.1.copies.map (·.pieces.id) ∧ ∀ k ∈ done, ∀ u, (X.given u []).Copies γ₃ w₃ (Doubled S r) k) ⟨by simp [none], by simp [none', ids], by simp⟩ ?_) ?_
  · obtain ⟨a, b, -, -, c, e, -⟩ := V.copies k (mem_of_mem_filter (is ▸ j)); exact ⟨a, (e ▸ b :), c.trans_le le₂, sources k j⟩
  · rintro done k S r n y f σ c z more S' r' m o ⟨a, b, j⟩ - le C L whole ⟨e₁, e₂, e₃⟩
    replace m := mem_of_mem_filter (is ▸ m); obtain ⟨_, -, e, -⟩ := (V.copies k m).2.1.pieces
    refine ⟨e₃ ▸ forall_mem_append.2 ⟨a, by simpa using le.1.trans le.2⟩, ?_, forall_mem_append.2 ⟨fun k m q Ω u Θ t g v i P => j k m q Ω u Θ t g v i fun η i => ?_,
      forall_mem_singleton.2 fun u => (R.ready u []).copies V m (R.source o) C L (by simp [e₁, e₂, e₃])⟩⟩
    · rw [e₂, ids, map_append]; exact append_subset.2 ⟨b, by simpa using ⟨k, m, by rw [e, Ruled.V.id, whole]⟩⟩
    · have := P η i; simp only [e₁, e₂, e₃, ids, map_append, forall_mem_append, mem_append] at this
      exact ⟨fun _ m => this.1 _ (.inl m), fun y m c => this.2.1 y (.inr m) (.inl c), fun _ m => this.2.2 _ (.inl m)⟩
  rintro _ _ ⟨S₃, r₃, links, n₃, rfl, le₃, ok, sub, book₃, a₃, b, j⟩
  obtain ⟨H₃, past₃, spare₃⟩ := H₂.more le₃ ok sub; replace past₂ := past₂.trans past₃
  refine wp_pure ⟨(γ₃.grow _).grow _, _, new', l₀.past.trans (l₁.low.past.trans (past.trans past₂)), kins, ⟨rfl, H.rest.riders ▸ lasting_nil⟩,
    ⟨Subset.refl _, U.staged.stays, fun _ i => R.under U (mem_append_right _ ((((sublist_append_left ..).append_right _).append_right _).subset i))⟩,
    H₃.mono fun Ω i o paid c => ?_, ⟨rfl, rfl⟩, book₃, (fixed.later (all := all) fun _ e o => (past₂.keeps o).imp_right (· e)).1,
    fun c i => ((mem_append.1 i).elim (entered c) (each c · |>.2.2)).imp_right fun o n j => (past₂.keeps (o n j)).1,
    ⟨h.fresh.1.trans (h₂.held.mark.2.trans l.count), ?_, forall_mem_append.2 ⟨forall_mem_map.2 fun t i => ⟨le₂.trans (a₃ t i),
      spare₃ _ (a₃ t i) (book₃.between.numbered.2 t i)⟩, forall_mem_map.2 fun c i => let e := (each c i).2.1; ⟨e.1, (spare₂ _ e.1 e.2).imp_left .inl⟩⟩⟩,
    extra, b, fun k m c => j k (is ▸ mem_filter.2 ⟨m, c⟩)⟩
  · obtain ⟨was, ⟨g, whole⟩, shown, zero⟩ := o (owed Ω i c); rw [h.split.1] at paid
    obtain ⟨b, t⟩ := was (fun c j => have j := mem_append_left _ j; (paid c j).imp_right (debts c j Ω).2) fun c j =>
      h.rules.2 _ _ zero c j ((debts c (mem_append_right _ j) Ω).2 ((paid c (mem_append_right _ j)).resolve_left
        (h.fresh.1.trans (h.fresh.2.2 _ (mem_append_right _ (h.split.2 ▸ mem_map_of_mem j))).1).not_gt))
    exact ⟨⟨b, shown⟩, (gives _ (g _ t)).mono fun _ => .imp_right fun e o j => (e _ (mem_map_of_mem j)).congr ((F.said o j).toP)
      (forall_mem_map.2 fun q c i b => whole i (U.staged.due _ (mem_flatMap.2 ⟨o, j, mem_map_of_mem c⟩) (toP_tensorReads ▸ b)))⟩
  · rw [map_append, map_map, map_map]
    refine nodup_append.2 ⟨book₃.between.numbered.1, ?_, forall_mem_map.2 fun t i => forall_mem_map.2 fun c e => ((each c e).2.1.2.trans_le (a₃ t i)).ne'⟩
    cases new'; exacts [.nil, (each _ (.head _)).1 ▸ nodup_singleton _]
end Readable.Direct.Dy.Account
