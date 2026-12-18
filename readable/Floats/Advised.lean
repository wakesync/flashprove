-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The two halves of a stage with advice, and the last stages, for soundness. -/
import Floats.Resting
import Floats.AdvisedParts
import Floats.Rests
noncomputable section
open scoped Classical
namespace Readable.Direct
open Stand List
attribute [local instance] strictWalk
variable [Setting] {lo : ℕ → Prop} {K : ℕ → Prop} {γ : Ghost} {s : Floats.V} {d : Descent.V} {w : All}
section
variable {α β : Type} {f : α → LV β} {Q : β → _ → Prop}
theorem onS {m} (h : wp m w fun a w' => wp (f a) (s, d, w') Q) : wp (StateT.lift (StateT.lift m) >>= f) (s, d, w) Q := wp_bind
    (wp_lift (wp_lift h))
theorem onP {m} (h : wp m w.2.s fun a t => wp (f a) (s, d, w.withO w.2.o t) Q) : wp (StateT.lift (StateT.lift (liftO
    (.lift m))) >>= f) (s, d, w) Q :=
  onS (wp_fromP h)
theorem wp_unless {p} [Decidable p] {m} {f : Unit → LV β} {x} (P) (h : p → P x) (k : wp m x fun _ => P) (g : ∀ y, P y → wp (f
    ()) y Q) :
    wp (if p then f () else m >>= f) x Q := wp_ite (fun e => g _ (h e)) fun _ => wp_then k fun _ => g
end
attribute [local irreducible] wp
theorem wp_numbered {l : List Page.V} {t : State} (h : ∀ x ∈ l, x.Made ∧ KL.largePrime x.modulus) : wp (l.mapM
    (Page.numbered.V ·)) t fun l u =>
    ∃ n, t.count ≤ n ∧ u = { t with count := n } ∧ ∀ y ∈ l, (y.Made ∧ KL.largePrime y.modulus) ∧ y.table.id ∈ Set.Ico t.count n :=
        by
  refine wp_mapM (fun _ => _) ?_ ?_; · exact ⟨_, le_rfl, rfl, by simp⟩
  rintro _ x _ l _ e ⟨n, le, rfl, all⟩; obtain ⟨a, b⟩ := h x (e ▸ by simp); obtain ⟨_, t⟩ := a.table
  exact wp_bind (wp_fresh fun k u => wp_pure ⟨k + 1, le.trans (u.trans k.le_succ), rfl, forall_mem_append.2 ⟨fun y m =>
      (all y m).imp_right
    (.imp_right (·.trans_le (u.trans k.le_succ))), forall_mem_singleton.2 ⟨⟨{ a with table := ⟨k,
        by rw [t]⟩ }, b⟩, le.trans u, k.lt_succ_self⟩⟩⟩)
theorem wp_beginAdvised [Unclassed] (h : AtRest lo K γ s d w) {tables laid held ref riders r} (R : Refs K γ w tables laid ref) :
    wp (beginAdvised.V tables laid held) ({ s with riders }, d, w) fun x p => ∃ waiting γ',
      p.1 = { s with newest := [], waiting, gathered := [], riders } ∧ p.2.1 = d ∧
      Switched lo γ w tables (laid ++ held) ref γ' p.2.2 ∧ γ'.Fine p.2.2 ∧ Begun x.1 γ' p.2.2 ∧ γ.base ⊆ γ'.base ∧
          x.1.plain = none ∧ Paged lo p.1 γ' p.2.2 ∧
      p.2.2.2.d.queries.size = w.2.d.queries.size ∧ (∀ t ∈ x.1.tables, t.toTable ∈ tables ∨ t.toTable.hashed) ∧
      (γ'.Holds p.2.2 (d.owed γ'.θ + r) → Back γ (d.owed γ.θ + r) w tables (ref γ'.Ω) γ'.θ) := by
  unfold beginAdvised.V; simp only [splitAt_eq]
  refine wp_bind (wp_get (onP (wp_mono (wp_numbered h.paged.newest) ?_)))
  rintro new _ ⟨n, le, rfl, fresh⟩
  obtain ⟨h₁, l₁, b₁⟩ := h.more le h.fine.low.d.1 (Subset.refl _)
  set γ₁ := γ.grow (Set.Ico w.2.s.count n); set tabs := new.map (·.table)
  refine onP (wp_ghost ?_)
  refine wp_unless (fun p => ∃ γ₂, ∃ w₂ : All, p = ({ s with riders }, d, w₂) ∧ γ₁.Step (w.more w.2.d.links n)
      (r + d.owed γ.θ) γ₂ w₂ (r + d.owed γ.θ) ∧
    w₂.1 = w.1 ∧ ∀ t ∈ held ++ tabs.drop 1, Table.asHashed.V t ∈ w₂.2.b.hashed) (fun e => ⟨_, _, rfl, .refl h₁.fine, rfl, by
      rw [show held ++ _ = [] by simpa using e]; nofun⟩) (wp_lift (wp_lift (wp_mono (wp_hashTables h₁.fine)
      fun _ _ ⟨_, a, b, _, c⟩ => ⟨_, _, rfl, a, b, c⟩))) ?_
  rintro _ ⟨γ₂, w₂, rfl, k₂, S, second⟩
  refine onP (wp_require fun apart => ?_)
  obtain ⟨θ₂, r₂, b₂, -⟩ := k₂.later.same; have P := h₁.paged.later k₂.later.low θ₂ b₂; have l₂ := l₁.trans k₂.later.low
  let pages := s.gathered ++ (new ++ s.waiting)
  replace apart : (tables.map (·.id) ++ pages.map (·.table.id)).Nodup := by simpa [pages, Function.comp_def] using apart
  obtain ⟨-, once, apart⟩ := nodup_append.1 apart
  have old x (m : x ∈ s.rooted) : x ∈ pages := by simp only [pages, Floats.V.rooted, mem_append] at *; tauto
  have page x (m : x ∈ pages) : x.Made ∧ ¬lo x.table.id ∧ x.table.id ≺ γ₂.base := if u : x ∈ new then
    ⟨(fresh x u).1.1, fun a => ((h.low _ a).trans_le h.fine.base).not_ge (fresh x u).2.1, b₂ ▸ .inr (fresh x u).2⟩
    else P.made x (by simp only [pages, Floats.V.rooted, mem_append] at *; tauto)
  let ref' (Ω) : Tabs F := fun i => (pages.find? (·.table.id = i)).elim (ref Ω i) (·.table.under Ω)
  have on Ω x (m : x ∈ pages) : ref' Ω x.table.id = x.table.under Ω := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := (·.table.id = x.table.id)).2 ⟨x, m, by simp⟩)
    obtain rfl := inj_on_of_nodup_map once (mem_of_find?_eq_some e) m (by simpa using find?_some e)
    simp only [ref', e]; rfl
  have off Ω i (n : ∀ x ∈ pages, x.table.id ≠ i) : ref' Ω i = ref Ω i :=
      by simp only [ref']; rw [find?_eq_none.2 (by simpa using n)]; rfl
  have low Ω i (m : lo i) := off Ω i fun x u e => (page x u).2.1 (e ▸ m)
  have own Ω t (m : t ∈ tables) := off Ω t.id fun x u e => apart _ (mem_map_of_mem m) _ (mem_map_of_mem u) e.symm
  have refs (Ω : Hashes) (e : ∀ x ∈ w₂.2.b.hashed, Ω.bits x = γ₂.Ω.bits x) := R.refs Ω fun x m => (e x
      (l₂.past.hashed x m).1).trans (l₂.past.hashed x m).2
  have has i y : w₂.1.Has i y → i ≺ γ₂.base → _ := fun m b => h₁.rows i (b₂ ▸ b) y (S ▸ m :)
  have gathered x (m : x ∈ s.gathered) := page x (mem_append_left _ m)
  have B := h₁.between.later h₁.fine k₂.later fun _ y m => .inr ⟨y, (S ▸ m :)⟩
  refine onS (wp_mono (wp_beginLoose (r := r) k₂.fine B ref' d.owed ⟨forall_mem_append.2 ⟨fun t m => ⟨(R.plain t m).1,
    b₂ ▸ .inl (R.plain t m).2.1⟩, forall_mem_map.2 fun x m => ⟨(gathered x m).1.plain.1, (gathered x m).2.2⟩⟩,
        forall_mem_append.2 ⟨R.laid, fun t m => ?_⟩⟩
    fun Ω e => ⟨forall_mem_append.2 ⟨fun t m => ?_, forall_mem_map.2 fun x m => (if_pos (gathered x m).1.plain.2).mpr (on Ω x
        (mem_append_left _ m))⟩,
      fun i b y m => ?_⟩) ?_)
  · obtain ⟨x, u, rfl⟩ := mem_map.1 (mem_of_mem_take m); exact (fresh x u).1.1.plain.1.paged
  · simpa only [Table.V.Refers, Table.V.Columns, Slab.entry, Table.V.slab, own Ω t m] using (refs Ω e).1 t m
  · obtain k | ⟨x, u, rfl⟩ := has i y m b
    · rw [low Ω i (h.hard i k), (refs Ω e).2 i k, θ₂]
    · rw [on Ω x (old x u), (P.rooted x u).2, under_congr (e _ (P.rooted x u).1)]
  rintro x w₃ ⟨γ₃, l₃, f₃, begun, -, b₃, last, -, size, all, roots, under, back⟩
  have other i (a : ∀ t ∈ tables, t.id ≠ i) (b : ∀ x ∈ s.gathered, x.table.id ≠ i) (m : i ≺ γ₂.base) : γ₃.θ i = ref' γ₃.Ω i :=
    ((under i m).2.1 (forall_mem_append.2 ⟨a, forall_mem_map.2 b⟩)).trans (under i m).1
  have stay x (m : x ∈ new ++ s.waiting) : γ₃.θ x.table.id = x.table.under γ₃.Ω := have u := mem_append_right s.gathered m
    (other _ (fun t k => apart _ (mem_map_of_mem k) _ (mem_map_of_mem u)) (fun y k => (nodup_append.1 (map_append ▸ once :)).2.2 _
      (mem_map_of_mem k) _ (mem_map_of_mem m)) (page x u).2.2).trans (on _ x u)
  refine wp_bind (wp_mono (wp_mapM_each (fun p => ∃ t, p = ({ s with riders }, d, w₃.withO w₃.2.o t) ∧ Gains w₃.2.s t 0)
    (fun x y => x.Like y ∧ y.Tested (γ₃.θ x.table.id)) ⟨_, rfl, .refl f₃.low.o.state.1⟩ ?_) ?_)
  · rintro y m _ ⟨t, rfl, g⟩
    exact wp_lift (wp_lift (wp_fromP (wp_mono (wp_pageTest (fresh y m).1.1 (fresh y m).1.2 g.fine fun _ _ _ _ _ _ _ _ _ _ =>
      stay y (mem_append_left _ m) ▸ under_bit ..) fun _ _ q => ⟨q.2, _, rfl, by simpa using g.trans q.1⟩)))
  rintro tested _ ⟨like, t, rfl, g⟩
  have k₄ := f₃.gains g (r + d.owed γ₃.θ); have l := l₂.past.trans l₃
  have hashed t (m : t ∈ held ++ tabs.drop 1) := (l₃.hashed _ (second t m)).1
  have each (y : Page.V) (m : y ∈ s.waiting ++ tested.reverse ++ []) : (y.Made ∧ ¬lo y.table.id ∧ y.table.id ≺ γ₃.base) ∧
      (Table.asHashed.V y.table ∈ w₃.2.b.hashed ∧ γ₃.θ y.table.id = y.table.under γ₃.Ω) ∧ y.Tested (γ₃.θ y.table.id) := by
    rw [append_nil] at m; obtain m | m := mem_append.1 m
    · have u := P.rooted y (mem_append_left _ m); have v := stay y (mem_append_right _ m)
      exact ⟨b₃ ▸ P.made y (mem_append_left _ m), ⟨(l₃.hashed _ u.1).1, v⟩,
          by rw [v, under_congr (l₃.hashed _ u.1).2, ← u.2]; exact P.tested y m⟩
    obtain ⟨z, u, a, b⟩ := forall₂_right_mem like (mem_reverse.1 m); have e : y.table = z.table := by rw [a]
    have p := page z (by simp [pages, u]); have := mem_map_of_mem (f := (·.table)) u
    rw [← take_append_drop 1 (map _ new)] at this
    refine e ▸ ⟨⟨(p.1.like a).1, b₃ ▸ p.2⟩, ⟨?_, stay z (mem_append_left _ u)⟩, b⟩
    exact (mem_append.1 this).elim (roots _ <| mem_append_right _ ·) (hashed _ <| mem_append_right _ ·)
  have lo' i (m : lo i) : i ≺ γ₂.base := b₂ ▸ .inl (h.low i m)
  have kept i (m : lo i) (a) := (other i a (fun x u e => (gathered x u).2.1 (e ▸ m)) (lo' i m)).trans (low _ i m)
  refine wp_bind (wp_modifyGet (wp_pure ⟨_, γ₃, rfl, rfl, ⟨l.later k₄.later.low,
      forall_mem_append.2 ⟨(roots · <| mem_append_left _ ·),
    (hashed · <| mem_append_left _ ·)⟩, fun i m => ⟨(under i (lo' i m)).1.trans (low _ i m), kept i m⟩⟩, k₄.fine,
        begun.later f₃ k₄.later,
    by rw [b₃, b₂]; exact Set.subset_union_left, by simpa using last, ⟨by simp, fun y m => (each y m).1,
      fun y m => (each y m).2.1, fun y m => (each y (mem_append_left _ m)).2.2⟩, size.trans k₂.later.riders.2.2.2, fun t m => ?_,
          fun a => ?_⟩))
  · have := all ▸ mem_map_of_mem (f := Placed.V.toTable) m
    simp only [mem_append, mem_map] at this
    obtain (a | ⟨y, a, e⟩) | ⟨y, a, e⟩ | a := this
    exacts [.inl a, .inr (e ▸ (gathered y a).1.plain.2), .inr
        (let ⟨_, o, _⟩ := B.copies y a; let ⟨_, _, u, _⟩ := o.pieces; e ▸ u ▸ o.whole.2.1),
      .inr (B.syndromes _ a).2.1]
  obtain ⟨clean, agree, back⟩ := back (by simpa using (k₄.holds (add_comm r _ ▸ a)).1)
  have same t (m : t ∈ tables) u := ((agree t (mem_append_left _ m) u).trans (under _ (b₂ ▸ .inl (R.plain t m).2.1)).1).trans
      (own _ t m)
  refine ⟨fun t m => ?_, same, fun is => add_comm r _ ▸ b₁ _ (k₂.holds (θ₂ ▸ back (fun t m y u => agree t m ?_)
    (owed_reads h.terms fun t m f u i v => ?_) ?_)).1⟩
  · obtain ⟨u, k, rfl⟩ := mem_map.1 (show t ∈ x.tables.map (·.toTable) by rw [all, S]; simp only [mem_append] at *; tauto)
    exact ⟨clean.1 u k, begun.toWithin.bits f₃ k (clean.1 u k)⟩
  · obtain m | m := mem_append.1 m
    · exact (R.plain t m).2.2 ((has _ y u (b₂ ▸ .inl (R.plain t m).2.1)).resolve_right fun ⟨z, a, e⟩ =>
        apart _ (mem_map_of_mem m) _ (mem_map_of_mem (old z a)) e.symm)
    · obtain ⟨z, a, rfl⟩ := mem_map.1 m; exact (gathered z a).1.plain.2
  · have k := h.reads t m f u i v
    rw [θ₂, ← (refs _ fun x m => (l₃.hashed x m).2).2 i k]
    by_cases e : ∃ t ∈ tables, t.id = i
    · obtain ⟨t, m, rfl⟩ := e; exact same t m ((R.plain t m).2.2 k)
    · exact kept i (h.hard i k) fun t m n => e ⟨t, m, n⟩
  · obtain ⟨_, e⟩ := k₂.later.last; rw [e, r₂, S]; exact is
theorem wp_gatherPages (fine : γ.Fine w) (paged : Paged lo s γ w) {ripe hurried r} {riders : List (FV Unit × Load)}
    (each : ∀ q ∈ riders, (Vault.sound γ w ⊤).Adds q.1 d q.2) : wp (gather.V ripe hurried (riders.map (·.1))) (s, d, w) fun _ p =>
    ∃ waiting gathered γ', p.1 = { s with waiting, gathered } ∧ s.rooted ⊆ p.1.rooted ∧ p.2.1 = d ∧ Paged lo p.1 γ' p.2.2 ∧
      p.2.2.1.onU = w.1.onU ∧ γ.Step w (r + (riders.map (·.2 γ.θ γ.μ)).sum) γ' p.2.2 r := by
  unfold gather.V; simp only [partition_eq_filter_filter]
  refine wp_bind (wp_modifyGet (wp_lift (wp_state.2 (wp_mono (adds_joinPages each (fun x m => have m := mem_of_mem_filter m
    ⟨(paged.made x (mem_append_left _ m)).1, trivial, fun _ => paged.tested x m, trivial⟩) _ w (fun _ _ => r)
    ⟨.start fine id, rfl, fun _ _ => .inr⟩) ?_))))
  rintro ⟨_, _⟩ w' ⟨rfl, -, ⟨γ', l, f, a, -⟩, u, -⟩
  have sub {p q} x (m : x ∈ s.waiting.filter p ++ (s.gathered ++ s.waiting.filter q)) : x ∈ s.rooted := by
    simp only [Floats.V.rooted, mem_append, mem_filter] at *; tauto
  refine ⟨_, _, γ', rfl, fun x => ?_, rfl, .later ?_ l.low l.same.1 l.same.2.2.1, u, l, f, fun k => ⟨a
      (by simpa using k), trivial⟩⟩
  swap; · exact ⟨paged.newest, (paged.made · <| sub _ ·), (paged.rooted · <| sub _ ·), (paged.tested · <| mem_of_mem_filter ·)⟩
  simp only [Floats.V.rooted, mem_append, mem_filter, Function.comp, Bool.not_eq_true']; cases (_ && _ : Bool) <;> tauto
variable [Unclassed]
theorem wp_endAdvised (far : Distant) {x ripe opens stays more r} (fine : γ.Fine w) (begun : Begun x γ w) (last : x.plain = none)
    (paged : Paged lo s γ w) (served : Provided γ d w) (own : ∀ i, stays i → i ≺ γ.base) (riders : Ridden s.riders w.2.s) :
    wp (endAdvised.V x ripe opens stays more) (s, d, w) fun y p => ∃ waiting gathered closed γ',
      p.1 = { s with waiting, gathered, closed, riders := [] } ∧ p.2.1 = d ∧ w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω p.2.2.2 ∧
      (γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base) ∧ γ'.Fine p.2.2 ∧ Between γ' p.2.2 ∧ Paged lo p.1 γ' p.2.2 ∧
      (∀ i, i ≺ γ.base → ∀ z, p.2.2.1.Has i z → stays i ∨ ∃ x ∈ p.1.rooted, x.table.id = i) ∧ p.2.2.1.before.tables = x.tables ∧
      y.1 = p.2.2.1.copies.filter (·.source.isSome) ∧ Further more y.2.2 ∧ (γ'.Holds p.2.2 r → γ.Holds w
          (r + riding s.riders γ.θ γ.μ)) := by
  obtain ⟨numbers, riders, old⟩ := riders
  unfold endAdvised.V
  refine wp_bind (wp_modifyGet (onP (wp_ghost (onS (wp_mono
    (wp_beginBeside (r := r) fine (ridden s.riders γ.θ γ.μ)) ?_)))))
  rintro ⟨sheet, left⟩ w₁ ⟨⟨_, moved⟩, γ₁, k₁, -⟩
  rw [value_riding, owed_riding (by simpa using moved.left.length_eq)] at k₁
  have := wp_gatherPages (s := { s with riders := [] }) (d := d) (ripe := ripe) (hurried := []) (r := r) k₁.fine
    { paged.later k₁.later.low k₁.later.same.1 k₁.later.same.2.2.1 with }
    (riders := [(_, _)]) (forall_mem_singleton.2 (adds_restAll moved fun y m => let ⟨_, u⟩ := riders y m; ⟨u.plain, fun _ =>
      u.rest _ d _ (Vault.takes_sound (served.later k₁.later)) (fun y m => (k₁.later.low.keeps _ (old y m).1).1) fun _ _ =>
          trivial⟩))
  simp only [map_singleton, sum_singleton] at this
  rw [map_congr_left (g := (leftOf · γ.θ γ.μ)) fun q m => by
    obtain ⟨_, u⟩ := riders _ (of_mem_zip m).1
    simp only [leftOf, k₁.later.same.1]; rw [u.reads _ _ γ.μ fun y m _ _ => congrFun (k₁.later.low.keeps.at
        (old y m).1 _) _]] at this
  refine wp_then this ?_
  rintro - ⟨_, d, w₂⟩ ⟨wa, ga, γ₂, rfl, -, rfl : d = _, P₂, -, k₂⟩
  replace k₂ := k₁.trans k₂; obtain ⟨θ₂, r₂, b₂, -⟩ := k₂.later.same
  have opens {γ' : Ghost} (b : γ'.base = γ.base) {i l} (k : decide (stays i ∨ i ∈ (wa ++ ga).map
      (·.table.id) ++ l)) : i ≺ γ'.base ∨ i ∈ l := by
    obtain k | k := of_decide_eq_true k; · exact .inl (b ▸ own i k)
    exact (mem_append.1 k).imp_left fun m => let ⟨y, u, e⟩ := mem_map.1 m; e ▸ b ▸ b₂ ▸ (P₂.made y u).2.2
  refine wp_bind (wp_get (wp_bind (wp_get (onS (wp_openOn fun rows => ?_)))))
  replace rows : w₂.1.Open (x.Opens γ₂) := fun i y m => (opens b₂ (rows i y m)).imp_right (.inl <| mem_map.1 ·)
  refine onS (wp_mono (wp_rootMore (r := r) k₂.fine (begun.later fine k₂.later) rows) ?_)
  rintro y w₃ ⟨further, γ₃, l₃, e₃, f₃, a₃, rooted, -, has⟩
  refine onS (wp_get (onS (wp_mono (wp_foldHurried (r := r) f₃ far rooted fun i z m =>
    (has i z m).elim (fun m => (rows i z m).imp_left (e₃.2.2 ▸ ·)) (.inr <| .inl ·)) ?_)))
  generalize flatMap _ _ = hurried
  rintro ⟨f, onU⟩ w₄ ⟨γ₄, t₄, rolled, -, shape⟩
  obtain ⟨before, tables, -, lies, -, -, z, m, -⟩ := rolled.fold
  have fixed := t₄.fine.onU; rw [m] at fixed; obtain ⟨_, _, fixed⟩ := fixed; replace fixed := before ▸ fixed.u.2.1
  let g (q : Placed.V × LeftOnU.V) := if q.1.toTable.id ∈ hurried then q.2.due x.layout q.1.slab (x.layout.row
      (f.u.at γ₄.μ)) else 0
  let all := r + ((x.tables.zip onU).map g).sum
  refine wp_then (wp_for (fun l p => ∃ waiting gathered γ', p.1 = { s with waiting, gathered, riders := [] } ∧
      wa ++ ga ⊆ p.1.rooted ∧ p.2.1 = d ∧
    Paged lo p.1 γ' p.2.2 ∧ p.2.2.1.onU = w₄.1.onU ∧ γ₄.Step w₄ all γ' p.2.2 (all - (l.map g).sum)) ⟨_, _, γ₄, rfl, Subset.refl _,
        rfl,
      (P₂.later l₃ e₃.1 e₃.2.2).later t₄.low t₄.same.1 t₄.same.2.2, rfl, by simpa using .refl t₄.fine⟩ ?_) ?_
  · rintro l q _ ⟨_, d, v⟩ e ⟨_, _, δ, rfl, sub, rfl : d = _, P, u, k⟩
    have mem : q ∈ f.tables.zip onU := e ▸ by simp
    refine wp_ite (fun c => onS (wp_mono (k.fine.spec (spec_hurry lies (of_mem_zip mem).1 rolled.laid.2.2.1
      (shape q (tables ▸ mem)) (k.later.low.keeps _ fixed).1) (all - ((l ++ [q]).map g).sum)) ?_))
      fun c => wp_pure ⟨rfl, _, _, δ, rfl, sub, rfl, P, u, by simpa [g, c] using k⟩
    rintro _ _ ⟨μ, o, t, rfl, -, j⟩
    refine wp_then (wp_gatherPages (riders := []) (r := all - ((l ++ [q]).map g).sum) j.fine
        (P.later j.later.low rfl rfl) nofun) ?_
    rintro - ⟨_, d, v'⟩ ⟨_, _, δ', rfl, sub', rfl : d = _, P', u', j'⟩
    refine wp_pure ⟨rfl, _, _, δ', rfl, Subset.trans sub sub', rfl, P', u'.trans u, ((k.cast rfl ?_ id).trans (j.trans
        (j'.cast rfl rfl id))).cast rfl rfl And.left⟩
    simp [g, c, k.later.low.keeps.at fixed]; ring
  rintro - ⟨_, d, w₅⟩ ⟨_, _, γ₅, rfl, sub, rfl : d = _, P₅, u, k₅⟩
  have same : γ₅.θ = γ.θ ∧ γ₅.ref = γ.ref ∧ γ₅.base = γ.base := by simp only [k₅.later.same, t₄.same, e₃, θ₂, r₂, b₂, and_self]
  refine onS (wp_openOn fun rows => wp_bind (wp_modifyGet (onS (wp_mono (wp_queryBare (r := r) k₅.fine
    (rolled.later t₄.fine k₅.later u fun i z m => (opens same.2.2 (rows i z m)).imp_right fun e => ⟨mem_singleton.1 e,
        last⟩)) ?_))))
  rintro ks w₆ ⟨γ₆, t₆, between, b₆, -, is, -, e₆⟩
  refine wp_pure ⟨_, _, _, γ₆, rfl, rfl, k₂.later.low.trans (l₃.trans (t₄.low.trans (k₅.later.low.trans t₆.low))),
      by simp only [t₆.same, same, and_self],
    t₆.fine, between, { P₅.later t₆.low t₆.same.1 t₆.same.2.2 with }, fun i b z m => ?_, b₆ ▸ tables, is last, further,
    fun a => (k₂.holds (a₃ (t₄.holds (k₅.holds (by simpa [all, show f.tables = _ from tables] using t₆.holds a)).1))).1⟩
  refine (of_decide_eq_true (rows i z (by rwa [Stages.V.Has, ← e₆]))).imp_right fun k => (mem_append.1 k).elim
    (fun m => let ⟨y, u, e⟩ := mem_map.1 m; ⟨y, sub u, e⟩) fun e => (begun.Y.2.2.2.1 (mem_singleton.1 e ▸ b :)).elim
/-- The end: what is left for the layers under S. -/
theorem AtRest.endingWith (h : AtRest lo K γ s d w) (far : Distant) {first G} {P : Prop} (test : Testing first G)
    (old : ∀ ν, (∀ k, Even k → w.2.s.Fixed k → ν k = γ.μ k) → G ν → P) : wp closeLarge.V (d, w) fun _ p => wp
        (advisedRiders.V.run' s) p fun _ p =>
    wp (StateT.lift (endStages.V first)) p fun _ p => s.carried = [] ∧ ∃ μ Ω, w.2.unsigned.Past γ.μ γ.Ω μ Ω p.2.2 ∧
        p.2.2.Fine μ Ω ∧
      (Descent.empty.V p.1 → Stages.empty.V p.2.1 → p.2.2.Holds μ Ω 0 → γ.Holds w (d.owed γ.θ) ∧ P) := by
  have I : Inside γ w d (γ.Holds w (d.owed γ.θ)) d w := ⟨.refl, h.terms, h.served,
      by simpa [Descent.V.readings, h.alone] using .start h.fine id⟩
  refine wp_state.2 (wp_mono (goes_closeLarge (Ground.floor nofun) I.stands.1) ?_)
  rintro ⟨_, d₁⟩ w₁ ⟨near, terms, -, γ₁, l₁, f₁, a₁, -⟩
  refine wp_run' ?_; unfold advisedRiders.V
  refine wp_bind (wp_get (onS (wp_get (wp_bind (wp_lift (wp_get (onS (wp_openOn fun rows =>
    onP (wp_require fun k => ?_)))))))))
  simp only [decide_eq_true_eq, List.isEmpty_iff, map_append, mem_append, mem_map] at k rows; obtain ⟨none, plain, empty,
      alone⟩ := k
  have P₁ := h.paged.later l₁.low l₁.same.1 l₁.same.2.2.1; have com := (near_same near).1
  replace rows i y (m : w₁.1.Has i y) : (∃ x ∈ s.rooted, x.table.id = i) ∨ ∃ Y ∈ w₁.1.syndromes, Y.id = i := by
    simpa [Floats.V.rooted, or_and_right, exists_or, or_assoc] using rows i y m
  have B := h.between.later' h.fine l₁ fun i y m => (rows i y m).imp_left fun ⟨x, u, e⟩ => e ▸ (P₁.made x u).2.2
  have owed θ : d₁.owed θ = d₁.owed γ.θ := owed_reads terms (by simp [empty])
  refine wp_then (wp_for (fun _ p => p.2.1 = d₁ ∧ p.1.carried = [] ∧ (∀ y ∈ p.2.2.1.copies, y.source = .none) ∧ ∃ δ,
      AtRest lo K δ p.1 d₁ p.2.2 ∧
    w.2.Past γ.μ γ.Ω δ.μ δ.Ω p.2.2.2 ∧ (δ.Holds p.2.2 (d₁.owed γ.θ) → γ.Holds w (d.owed γ.θ))) ⟨rfl, none,
        (by simpa using plain : ∀ y ∈ w₁.1.copies, _), γ₁,
      ⟨f₁, B, P₁, h.riders, l₁.same.2.2.1 ▸ h.low, h.hard, terms, alone, fun n q m => (h.served.later l₁) n q (com ▸ m),
          com ▸ h.weights, by simp [empty],
        fun i b y m => .inr ((rows i y m).resolve_right fun ⟨Y, u, e⟩ => (B.syndromes Y u).2.2.1 (e ▸ b)), by simp [none]⟩,
      l₁.low.past, fun a => a₁ (zero_add (d₁.owed γ.θ) ▸ a :)⟩ ?_) ?_
  · rintro _ n _ ⟨t, d₁, v⟩ - ⟨rfl : d₁ = _, none, plain, δ, g, l, a⟩; dsimp only at none g
    refine wp_bind (wp_get (wp_ite (fun _ => wp_then (wp_beginAdvised (ref := fun _ => δ.θ) (riders := t.riders) (r := 0) g
      ⟨nofun, nofun, fun _ _ => ⟨nofun, fun _ _ => rfl⟩⟩) ?_) fun _ => wp_pure ⟨rfl, rfl, none, plain, δ, g, l, a⟩))
    rintro ⟨x, ripe⟩ ⟨_, d₁, v₁⟩ ⟨_, δ₁, rfl, rfl : d₁ = _, sw, f, begun, base, last, P, -, hashed, back⟩
    have serve : Provided δ₁ d₁ v₁ := fun n q m => (sw.refs n (g.hard n (g.weights n (Option.isSome_of_mem m)))).2 nofun ▸
        (g.served n q m).past sw.past
    refine wp_bind ((wp_then (wp_endAdvised (r := d₁.owed γ.θ) far f begun last P serve nofun ⟨[],
        by simp [g.riders], nofun⟩) ?_))
    rintro y ⟨_, d₁, v₂⟩ ⟨_, _, _, δ₂, rfl, rfl : d₁ = _, l₂, e, f₂, B₂, P₂, rows, before, -, -, a₂⟩
    refine wp_pure <| wp_pure ⟨rfl, rfl, none, fun k m => Option.eq_none_iff_forall_not_mem.2 fun u c => ?_, δ₂, { g with
      fine := f₂, between := B₂, paged := P₂, riders := rfl, low i m := e.2.2 ▸ base (g.low i m), carried := by simp [none]
      served n q m := e.1 ▸ (serve n q m).past l₂.past, rows i b z m := (rows i (e.2.2 ▸ b) z m).imp_left nofun }, l.trans
          (sw.past.later l₂),
      fun k => a (by simpa [owed] using (back (by simpa [owed, g.riders, riding] using a₂ k)).holds fun y m c => by simp [plain y m] at c)⟩
    have O := (B₂.copies k m).2.1; obtain ⟨z, p, rfl⟩ := mem_map.1 (O.source_mem c)
    simpa [(O.own _ c).2.1] using hashed z (before ▸ p)
  rintro - ⟨t, d₁, v⟩ ⟨rfl : d₁ = _, -, -, δ, g, l, a⟩
  refine wp_bind (wp_get (wp_lift (wp_lift (wp_fromP (wp_require fun _ => wp_lift (wp_mono (wp_endStagesWith (r :=
      d₁.owed γ.θ) g.fine far g.between test
    fun ν e => old ν fun k u f => (e k u (l.keeps f).1).trans ((l.keeps f).2 u)) fun _ _ ⟨μ, Ω, x, y, z⟩ =>
      ⟨none, μ, Ω, l.unsigned.trans x, y, fun e S k => (z S ?_).imp_left a⟩))))))
  simp only [Descent.empty.V, decide_eq_true_eq, List.isEmpty_iff] at e; simpa [Descent.V.owed, e]
theorem AtRest.ending (h : AtRest lo K γ s d w) (far : Distant) : wp closeLarge.V (d, w) fun _ p => wp
    (advisedRiders.V.run' s) p fun _ p =>
    wp (StateT.lift (endStages.V (pure ()))) p fun _ p => s.carried = [] ∧ ∃ μ Ω, w.2.unsigned.Past γ.μ γ.Ω μ Ω p.2.2 ∧
        p.2.2.Fine μ Ω ∧
      (Descent.empty.V p.1 → Stages.empty.V p.2.1 → p.2.2.Holds μ Ω 0 → γ.Holds w (d.owed γ.θ)) :=
  wp_mono (h.endingWith far testing_pure fun _ _ => id) fun _ _ k => wp_mono k fun _ _ k => wp_mono k fun _ _ =>
    .imp_right fun ⟨_, _, a, b, c⟩ => ⟨_, _, a, b, fun x y z => (c x y z).1⟩
end Readable.Direct
