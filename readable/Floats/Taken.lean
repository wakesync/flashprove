-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The declarations between stages, for every judge. -/
import Floats.Refs
import Floats.BatchTwins
import Direct.BatchDraw
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open List Bfloat
variable [Setting] [Bfloat] {s : Floats.V} {d : Descent.V} {w : All} {x z : Plan.V} {S : Sites.V} {r : Relation.V} {rooted loose : List ℕ}
def Linking (w : All) (a : Atom.V) : Prop := ∃ d t source, d.stage < w.2.d.queries.size ∧
    Links w.2.d.queries[d.stage]! a d t source
def Bfloat.Plan.V.toDue (z : Plan.V) (named : List Atom.V) (copies : List ℕ) : Readable.Due.V := ⟨z.closing.map (·.toGrid.table),
    z.ahead ++ z.behind,
  [], z.due.map (·.toP), z.exact, named, z.opened, copies, z.lasting, (· ∈ z.stays)⟩
theorem Linking.later {w a} {queries : Array Queries.V} (h : Linking w a) (e : ∀ k : ℕ, ∀ q ∈ w.2.d.queries[k]?, ∃ l,
    queries[k]? = some { q with onCopies := l }) :
    ∃ d t source, d.stage < queries.size ∧ Links queries[d.stage]! a d t source := by
  obtain ⟨d, t, u, lt, L⟩ := h; obtain ⟨l, e⟩ := e _ _ (Array.getElem?_eq_getElem lt)
  rw [getElem!_pos w.2.d.queries _ lt] at L
  exact ⟨d, t, u, (Array.getElem?_eq_some_iff.1 e).1, by rw [getElem!_def, e]; exact { L with }⟩
omit [Bfloat] in
theorem Bfloat.Plan.V.part (x : Plan.V) {y} (m : y ∈ x.closing) : if y.hashed then y.id ∈ x.hashed else y.id ∈ x.prescribed := by
  split <;> exact mem_map_of_mem (mem_filter.2 ⟨m, by simp [*]⟩)
theorem Between.later {all n m} (h : Between all S r n) (le : n ≤ m) : Between all S r m := { h with
  sites y u := (h.sites y u).imp_right (.imp_right fun k i c => (k i c).trans_le le), numbered := h.numbered.imp_right
      fun k i c => (k i c).trans_le le
  copies y u a v := (h.copies y u a v).imp_right fun k i c => (k i c).trans_le le }
theorem wp_declaring' [Judge] {α β} {m : XV α} {f : α → XV β} {P Q} (h : Gives (m S r) w.2.s.count P) (g : ∀ y n,
    w.2.s.count ≤ n → P y n →
    wp (declaring (f y.1.1)) ((y.1.2, y.2), s, d, w.more w.2.d.links n) Q) : wp (declaring (m >>= f)) ((S, r), s, d, w) Q :=
        fun goal k a =>
  h.wp (C := fun y t => ∃ n, _ ∧ _ ∧ t = _) (fun _ n u v => ⟨n, u, v, rfl⟩) goal _ fun y _ ⟨n, u, v, e⟩ => e ▸ g y n u v goal k a
theorem wp_declaring [Judge] {β} {m : XV β} {P Q} (h : Gives (m S r) w.2.s.count P) (g : ∀ y n, w.2.s.count ≤ n → P y n →
    Q y.1.1 ((y.1.2, y.2), s, d, w.more w.2.d.links n)) : wp (declaring m) ((S, r), s, d, w) Q :=
  wp_state.2 (wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (h.wp fun y n a b =>
      by exact wp_pure (g y n a b))))))))))
namespace Bill
variable (X : Bill)
def Blind (a : Atom.V) : Prop := ∀ Θ Θ', Akin X.all Θ Θ' → ∀ η, InRange η → a.val Θ (a.axes.map η) = a.val Θ' (a.axes.map η)
def Rooting (x : Plan.V) : Prop :=
  ∀ t ∈ x.ahead ++ x.behind, t.paged = none ∧ ∃ y ∈ X.ys, Table.asHashed.V y.toGrid.table = Table.asHashed.V t
def Origin (k : Copy.V) (y : Ruled.V) : Prop := y ∈ X.ys ∧ y.hashed = false ∧ y.toGrid.card = Model.card ∧
    k.source = some y.toGrid.table
/-- What is declared between stages. -/
structure Book (S : Sites.V) (r : Relation.V) (w : All) : Prop where
  (between : Between X.all S r w.2.s.count) (count : X.lo ≤ w.2.s.count) (seconds : ∀ z ∈ r.tables, X.lo ≤ z.id)
  (sites : ∃ more, S.all = more ++ X.all ∧ ∀ y ∈ more, X.lo ≤ y.id) (named : ∀ a ∈ S.named, a ∈ X.named ∨ Linking w a)
  (sub : X.named ⊆ S.named) (short : ∀ a ∈ S.named, a ∈ X.named ∨ ∀ θ, a.Short θ)
variable {X}
theorem Book.later (h : X.Book S r w) {w' : All} (le : w.2.s.count ≤ w'.2.s.count)
    (e : ∀ k : ℕ, ∀ q ∈ w.2.d.queries[k]?, ∃ l, w'.2.d.queries[k]? = some { q with onCopies := l }) : X.Book S r w' :=
  { h with between := h.between.later le, count := h.count.trans le, named a m := (h.named a m).imp_right (·.later e) }
variable (R : X.Ready)
include R
theorem Ready.blind {a} (h : a ∈ X.named ∨ Linking w a) : a.Good ∧ X.Blind a := by
  obtain h | ⟨_, _, _, -, L⟩ := h
  · exact ⟨(good_atom.1 (R.named a h).1).1, fun _ _ k η i => by
      simpa only [val_atom] using k.blind (fun x m => (R.plated.sites x m).1) (R.named a h).1 (R.named a h).2.1 i⟩
  · exact ⟨L.good, fun _ _ _ _ _ => congrFun (L.good.fine.reads _ _ (by simp [L.isPublic.1])) _⟩
theorem Ready.stay (T : X.Staged rooted loose x) {more : List Ruled.V} (aux : ∀ t ∈ more, X.lo ≤ t.id) (i)
    (k : i ∈ x.left X.weights) :
    i < X.lo ∧ ∀ t ∈ (x.closing ++ more).map (·.toGrid.table), t.id ≠ i := by
  have lt := R.here T i (mem_append_right _ k)
  refine ⟨lt, forall_mem_map.2 (forall_mem_append.2 ⟨fun y m => (nodup_append.1 T.nodup).2.2 _ ?_ _ k, fun y m => (lt.trans_le
      (aux y m)).ne'⟩)⟩
  have := x.part m; split at this; exacts [mem_append_left _ this, mem_append_right _ this]
theorem Ready.due (T : X.Staged rooted loose x) {n n' numbers named copies} (C : Completed x S r n n' z numbers)
    (aux : ∀ t ∈ r.tables ++ numbers, X.lo ≤ t.id)
    (known : ∀ a ∈ named, a ∈ X.named ∨ Linking w a) (last : copies ⊆ w.1.copies.map (·.pieces.id)) (weights : ∀ i,
        (d.commitments i).isSome → i ∈ X.weights) :
    (z.toDue named copies).Fine (· < X.lo) d w ∧ weightsOf named ⊆ weightsOf X.named := by
  obtain ⟨more, exact, perm, rfl⟩ := C.same
  refine ⟨⟨rfl, forall_mem_map.2 fun a m => (T.good a
      (by simp [m])).toP.sound, last, fun _ _ _ a b c e => ⟨a, C.good, fun a m => (R.blind (known a m)).1, b, c,
    fun a m k => ((known a m).resolve_left fun u => (R.named a u).2.2 k).later e⟩, fun i k => R.stay T (fun t m => aux t
        (perm.subset m)) i ?_⟩, ?_⟩
  · have := weights i; have := k.imp_left of_decide_eq_true; simp only [Plan.V.left, mem_append]; tauto
  rintro v ⟨a, m, b, c, e⟩; refine ⟨a, (known a m).resolve_right ?_, b, c, e⟩
  rintro ⟨_, _, _, -, ⟨_, _, u, -⟩, -⟩; cases u.symm.trans e.1
variable [Judge] (B : X.Book S r w)
include B
theorem wp_completed (T : X.Staged rooted loose x) : wp (declaring (Plan.completed.V x)) ((S, r), s, d, w) fun y p =>
    ∃ S' r' n numbers,
    p = ((S', r'), s, d, w.more w.2.d.links n) ∧ w.2.s.count ≤ n ∧ Completed x S r w.2.s.count n y.1 numbers ∧
        y.2 = ids S.copies ∧
    (ids (r.tables ++ numbers)).Nodup ∧ X.Book S' r' p.2.2.2 ∧ r'.tables = [] ∧ S'.copies = [] ∧ S'.named = S.named := by
  refine wp_declaring (gives_completed R.plated T B.between (fun i m => (R.here T i m).trans_le B.count) (forall_mem_map.2
      fun t m u => ?_)) ?_
  · obtain ⟨y, u, e⟩ := mem_map.1 u; exact (R.low.2.1 y u).not_ge (e ▸ B.seconds t m)
  rintro ⟨⟨y, _⟩, r'⟩ n le ⟨⟨numbers, C⟩, e, b, none, _, rfl⟩
  refine ⟨_, _, n, numbers, rfl, le, C, e, ?_, ⟨b, B.count.trans le,
      by simp [show r'.tables = [] from none], B.sites, B.named, B.sub, B.short⟩, none, rfl, rfl⟩
  rw [ids, map_append]
  exact nodup_append.2 ⟨B.between.numbered.1, C.nodup, forall_mem_map.2 fun t m => forall_mem_map.2 fun u k =>
    ((B.between.numbered.2 t m).trans_le (C.tables u k).2.2.1).ne⟩
theorem wp_takeCopies {closing ks} {P : Copy.V → Ruled.V → Prop} (ok : w.2.d.Ok)
    (of : ∀ k ∈ ks, 0 < w.2.d.queries.size ∧ k.Of w.last.toFolded.tables w.last.g (w.2.d.queries.size - 1) ∧
        k.whole.id < w.2.s.count ∧
      ∀ y ∈ closing, some y.id = k.source.map (·.id) → X.Origin k y ∧ P k y) (J : List Copy.V → Sites.V → Relation.V → Prop)
          (start : J [] S r)
    (step : ∀ done k S r n y far σ c z more S' r', k ∈ ks → X.Origin k y ∧ P k y → J done S r → Between X.all S r n →
        w.2.s.count ≤ n ∧ n ≤ z.id →
      Copied X.first X.all y far σ c z more → Leading w.last k y c.toGrid far σ → c.toGrid.table = k.whole →
      S'.all = more ++ S.all ∧ S'.copies = S.copies ++ [c] ∧ r'.tables = r.tables ++ [z] → J (done ++ [k]) S' r') :
    wp (takeCopies.V closing ks) ((S, r), s, d, w) fun _ p => ∃ S' r' links n, p = ((S', r'), s, d, w.more links n) ∧
        w.2.s.count ≤ n ∧
      p.2.2.2.2.d.Ok ∧ w.2.d.links ⊆ links ∧ X.Book S' r' p.2.2.2 ∧ J ks S' r' := by
  refine wp_forM (fun ks p => ∃ S' r' links n, p = ((S', r'), s, d, w.more links n) ∧ w.2.s.count ≤ n ∧
    p.2.2.2.2.d.Ok ∧ w.2.d.links ⊆ links ∧ X.Book S' r' p.2.2.2 ∧ J ks S' r') ⟨_, _, _, _, rfl, le_rfl, ok, Subset.refl _, B,
        start⟩ ?_
  rintro done k rest _ rfl ⟨S, r, links, n, rfl, le, ok, sub, B, j⟩
  have m : k ∈ done ++ k :: rest := by simp
  obtain ⟨pos, O, lt, src⟩ := of k m
  refine wp_elim (fun _ => by wp_step) fun y e => ?_
  have o := src y (mem_of_find?_eq_some e) (of_decide_eq_true (find?_some e :)); obtain ⟨⟨u, free, card, its⟩, -⟩ := id o
  have G := (R.plated.tables y u).1
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_map (wp_lift (wp_lift (wp_mono (wp_linkOf ok
      (Nat.sub_one_lt pos.ne') O its G.grid) ?_)))))))
  rintro ⟨t, link⟩ _ ⟨q, n', le', rfl, ok', one, whole, L⟩
  obtain ⟨card', far, σ, leads, leading⟩ := L.leads (card ▸ R.cards) (ok.1 _ (get_mem (Nat.sub_one_lt pos.ne'))) O its one whole G
  obtain ⟨old, all, high⟩ := B.sites; have count := B.count
  dsimp only at *
  refine wp_declaring' (w := w.more _ n') (gives_copySites R.plated u free (card'.trans card)
      (B.between.later le') ?_ leads ?_) ?_
  · rw [all, Site.on.V, filter_append, filter_eq_nil_iff.2 fun v c =>
        by simpa using ((R.low.2.1 y u).trans_le (high v c)).ne']; rfl
  · exact forall_mem_cons.2 ⟨whole ▸ lt.trans_le (le.trans le'), forall_mem_map.2 fun v c => (R.low.2.1 v c).trans_le
        (count.trans le')⟩
  rintro ⟨⟨c, _⟩, _⟩ n'' le'' ⟨z, more, g, C, rfl, new, rfl, rfl, b⟩
  refine fun _ _ a => a _ _ ⟨_, _, _, n'', rfl, le.trans (le'.trans le''), ok', Subset.trans sub (subset_cons_self ..), ⟨b _,
      count.trans (le'.trans le''),
    forall_mem_append.2 ⟨B.seconds, forall_mem_singleton.2 (count.trans (le'.trans new))⟩, ⟨more ++ old,
        by simp [all], forall_mem_append.2
      ⟨fun v c => C.its v c ▸ count.trans (le'.trans new), high⟩⟩, forall_mem_cons.2 ⟨.inr ⟨q, c.toGrid, y.toGrid, ?_⟩, B.named⟩,
          Subset.trans B.sub (subset_cons_self ..),
      forall_mem_cons.2 ⟨.inr fun θ η i => by rw [← val_atom, leads.val θ η i]; split; exacts [⟨2 ^ 133, by norm_num; decide +kernel⟩, ⟨0, by simp⟩], B.short⟩⟩,
    step _ _ _ _ _ _ _ _ _ _ _ _ _ m o j B.between ⟨le, le'.trans new⟩ C leading whole ⟨rfl, rfl, rfl⟩⟩
  rw [(Of.mem O (one ▸ mem_singleton_self _)).2.1]; exact ⟨Nat.sub_one_lt pos.ne', L⟩
end Bill
end Readable.Direct.Dy
