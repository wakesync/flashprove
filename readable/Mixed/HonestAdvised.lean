-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The two halves of a stage with advice and houses, and the last stages, for the honest prover. -/
import Floats.Rests
import Mixed.HonestEither
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct.Ho
open List Sumcheck
attribute [local irreducible] endStages.V closeLarge.V Ho.advisedRiders.V Ho.beginAdvised.V Ho.endAdvised.V
variable [Setting] [Unclassed] {A : Aim} {a b : Spot'} {g g' : Aside} {lo : ℕ → Prop} {named : List Dy.Atom.V} {σ : Hid → Sides} {s : Floats.V} {l : Lodging.V}
  {d : Descent.V} {r : Hid → F} {x : Stage.V}
theorem lodged_grow (h : a.Lodged g σ l) {N : Set ℕ} (n : ∀ i ∈ N, a.s.count ≤ i) : a.Lodged (g.grow N) σ l := { h with
  apart := h.apart.imp_right fun u y m => (u y m).imp_left fun v c => c.elim v fun c => let ⟨C, p, q⟩ := mem_flatMap.1 m
    ((h.houses C p).1.1 y q).2.1.not_ge (n _ c) }
theorem housing_on (h : a.Housing g σ l x) (k : a.On g b g') (same : a.Same b) : b.Housing g' σ l x :=
  ⟨{ h.toLodges with apart := h.apart.imp_right fun u y m => (u y m).imp_left (·.trans_le k.count) }, (h.toWithin.on k same.1).1, h.keyed.on k same.2.1,
    fun X m => (h.housed X m).on (let ⟨t, u, e⟩ := mem_map.1 (h.houses X m).2.1; (congrArg Table.V.id e ▸ (h.tables t u).2.1 :)) k⟩
theorem begunIn_retouch {own m} (same : ∀ name ≠ "beside", m.get name = a.L.mind.get name) (h : a.BegunIn g σ l x) : (a.retouch own m).BegunIn g σ l x := by
  have θ := Spot'.retouch_θ (own := own) same
  have paged : _ ∧ ∀ R ∈ x.regions, (a.retouch own m).Paged R := h.lodged.imp_right fun u R v => by unfold Spot'.Paged; rw [θ]; exact u R v
  refine ⟨⟨h.toLodges, { h.toWithin with tables t u := (h.tables t u).retouch same, Y := h.Y.imp_left (·.retouch same), sums z D μ u := ?_, lodged := paged },
    ⟨θ ▸ h.keyed.read, θ ▸ h.keyed.spelled, h.keyed.low, fun z D μ u => h.keyed.keys z D μ ⟨Spot'.retouch_allows same u.1, u.2⟩, h.keyed.sheet⟩,
    fun X c => ⟨fun y u => ((h.housed X c).1 y u).retouch same, θ ▸ (h.housed X c).2⟩⟩, θ ▸ h.print⟩
  have := h.sums z D μ (Spot'.retouch_allows same u)
  unfold Spot'.θ Ledger.tables Mind.committed Mind.syndromeSums Mind.tabs at *; rwa [same "table" (by decide)]
theorem hp_unless {c} [Decidable c] {β} {m : Ho.LV Unit} {k : Ho.LV β} {p L Q} (P) (a : P p L) (b : hp A m p L fun _ => P) (h : ∀ p L, P p L → hp A k p L Q) :
    hp A (if c then k else m >>= fun _ => k) p L Q := letI := A.judge; hp_ite (fun _ => h _ _ a) fun _ => hp_then b fun _ => h
theorem hp_gather {ripe hurried y w} {t : Load} {riders : List (FV Unit × Load)} (pages : a.Pages g s)
    (each : ∀ q ∈ riders, @Vault.Adds _ A.judge A.walk (.honest A a y) q.1 d q.2) (h : Borne a y w fun θ μ => t θ μ +
        (riders.map (·.2 θ μ)).sum) :
    hp A (Readable.gather.V ripe hurried (riders.map (·.1))) (s, d, w.1) w.2 fun _ p L =>
      (∃ waiting gathered, p.1 = { s with waiting, gathered } ∧ waiting ++ gathered ⊆ s.rooted) ∧
      p.2.1 = d ∧ a.Pages g p.1 ∧ Borne a y (p.2.2, L) t := by
  let _ := A.judge; let _ := A.walk; unfold Readable.gather.V; hp_step; rw [partition_eq_filter_filter]
  have old y (m : y ∈ s.waiting) := And.intro (pages.made y (by simp [Floats.V.rooted, m])) (pages.rooted y (mem_append_left _ m))
  refine hp_ofGoes ((adds_joinPages (Φ := { Vault.honest A a y with θ := a.θ default }) each (fun x m => have m := (mem_filter.1
      m).1
    ⟨(old x m).1, trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => congrFun ((old x m).2.2 _) _, fun _ _ _ _ _ =>
    ⟨(old x m).2.2 _, pages.tested x m⟩⟩) True w t h).mono fun _ _ _ ⟨e, _, u⟩ => ⟨⟨_, _, rfl, fun x m => ?_⟩, e, ⟨fun x m => pages.made x ?_,
      fun x m => pages.rooted x ?_, fun x m => pages.tested x (mem_filter.1 m).1⟩, by simpa using! u⟩) <;>
    simp only [Floats.V.rooted, mem_append, mem_filter] at m ⊢ <;> tauto
theorem hp_beginAdvised (st : a.Stands g r) (idle : a.Idle g) (lodged : a.Lodged g σ l) (pages : a.Pages g s) {tables laid}
    (right : ∀ t ∈ tables, a.Right t ∧ t.id ≺ g.base) (plain : ∀ t ∈ laid, t.paged = none ∧ t.id < a.s.count)
    (lets : ∀ i, l.Lets i → i < a.s.count ∧ ((∃ t ∈ tables, t.id = i) ∨ ∀ x ∈ s.rooted, x.table.id ≠ i))
    (vacant : l.bits.isSome → ∀ t ∈ tables, ∀ τ ∈ l.tenancies.lookup t.id, ∀ h, a.L.path h → (σ h).at τ.bit τ.side = false → τ.Idles t (a.θ h)) :
    hp A (beginAdvised.V tables laid []) ((s, l), d, a.w) a.L fun x p L => ∃ waiting ν g' N new,
      let b : Spot' := ⟨p.2.2, L, ν⟩; p.1 = ({ s with newest := [], waiting, gathered := [] }, { l with houses := new ++ l.houses }) ∧ p.2.1 = d ∧
      a.On (g.grow N) b g' ∧ b.Stands g' r ∧ b.BegunIn g' σ p.1.2 x.1 ∧ b.Pages g' p.1.1 ∧ Unlet l p.1.1 b.s.count ∧ (tables.map (·.id)).Nodup ∧
      ∀ t, t ∈ x.1.tables.map (·.toTable) ∧ (∀ X ∈ p.1.2.houses, X.id ≠ t.id) ∨ t ∈ p.1.2.all.map (·.toTable) → t ∈ tables ∨ t.hashed := by
  let _ := A.judge; let _ := A.walk; obtain ⟨⟨S, B, q, i, o, s₀⟩, L, ν⟩ := a; obtain ⟨_, _, fine⟩ := st.1.sure.shape
  unfold beginAdvised.V; hp_sure wp_numbering fun x m => pages.made x (mem_append_left _ m)
  rintro new _ ⟨n, le, rfl, apart, all⟩; hp_step
  obtain ⟨bits, rest, u⟩ := Mind.advice_get apart L.mind
  obtain ⟨k, st₁⟩ := st.newTables (f := (·.advice new)) (fine.state.1.more le) (fun n m => u n (by simp_all))
    (fun j lt => rest j fun m => let ⟨y, m, e⟩ := mem_map.1 m; (e ▸ (all y m).2.1).not_gt lt)
    (.pi fun j => (em (j ∈ new.map (·.table.id))).elim (fun m _ _ _ => by
      obtain ⟨y, v, rfl⟩ := mem_map.1 m; exact (congrFun (bits y v) _).trans (congrFun (bits y v) _).symm) fun m => by
      simpa only [Mind.tabs, rest j m] using! st.1.tables.map (· j)) (idle.low st.1.base)
  let N := Set.Ico s₀.count n
  replace k : Spot'.On _ (g.grow N) _ (g.grow N) := { k with base := rfl }
  replace st₁ : Spot'.Stands _ (g.grow N) r := ⟨st₁.1.grow fun _ m => m.2, st₁.2⟩
  replace lodged := lodged_grow lodged (N := N) fun _ => And.left
  replace idle := idle.grow (N := N) ⟨fun Y m z => (idle.syndromes Y m).1.2.1.not_ge z.1, fun y m z => (idle.copies y
      m).lt.not_ge z.1⟩
  have low (t : Table.V) (m : t ∈ new.map (·.table)) : t.paged = none ∧ t.id < n := by
    obtain ⟨y, v, rfl⟩ := mem_map.1 m; exact ⟨by rw [(all y v).1.table.choose_spec], (all y v).2.2⟩
  let a₁ := Spot'.below ⟨(S, B, q, i, o, s₀), L, ν⟩ o { s₀ with count := n } (L.think (·.advice new))
  refine hp_unless (fun p L => p.1 = (s, l) ∧ p.2.1 = d ∧ ∃ ν g', a₁.On (g.grow N) ⟨p.2.2, L, ν⟩ g' ∧ Spot'.Stands ⟨p.2.2, L, ν⟩ g'
      r ∧ p.2.2.1 = S ∧
    a₁.Same ⟨p.2.2, L, ν⟩) ⟨rfl, rfl, _, _, .refl st₁.1.toBase, st₁, rfl, .refl⟩ (hp_lift (hp_lift (hp_mono (hp_hashTables st₁
        fun t m => (low t (mem_of_mem_tail (by simpa using m))).2) fun _ _ _ => (⟨rfl, rfl, ·⟩)))) ?_
  rintro ⟨_, d, S, B, q, i, o, s₂⟩ L₂ ⟨rfl, rfl, ν₂, g₂, k₂, st₂, rfl, same⟩; have k' := k.trans k₂
  hp_step; rename_i once
  replace once : (tables.map (·.id) ++ (s.gathered ++ (new ++ s.waiting)).map (·.table.id)).Nodup := by simpa [Function.comp_def] using once
  have unlet y (m : y ∈ s.gathered ++ (new ++ s.waiting)) (u : l.Lets y.table.id) : False := let ⟨a, b⟩ := lets _ u; if v : y ∈ new then a.not_ge (all y v).2.1 else
    b.elim (fun ⟨t, k, e⟩ => (nodup_append.1 once).2.2 _ (mem_map_of_mem k) _ (mem_map_of_mem m) e) (· y (by simp only [Floats.V.rooted, mem_append] at *; tauto) rfl)
  have made y (m : y ∈ s.gathered) := pages.made y (by simp [Floats.V.rooted, m])
  refine hp_mono (hp_begin st₂ (idle.on k' same fun _ y m => .inr ⟨y, m⟩) (lodged.on idle k' same) (forall_mem_append.2 ⟨fun t m => ⟨(right t m).1.on k',
    k'.base ▸ .inl (right t m).2⟩, forall_mem_map.2 fun y m => have p := pages.rooted y (mem_append_right _ m)
      ⟨(Spot'.page_right (made y m) (p.1.trans_le st.1.base) p.2).on k', k'.base ▸ .inl p.1⟩⟩) (once.sublist (by simp [Function.comp_def]))
    (forall_mem_append.2 ⟨fun t m => (plain t m).imp_right (·.trans_le k'.count), fun t m =>
      (low t (mem_of_mem_take (by simpa using m))).imp_right (·.trans_le k₂.count)⟩) fun e => forall_mem_append.2 ⟨fun t m τ u h p c => ?_,
      forall_mem_map.2 fun y m τ u => (unlet y (mem_append_left _ m) ⟨e, Option.isSome_of_mem u⟩).elim⟩) ?_
  · simpa only [Tenancy.Idles, Table.V.Columns, Slab.entry, Table.V.slab, k'.tables _ (right t m).1.2.1 h] using vacant e t m τ u h (k'.grown.le.path p) c
  rintro x ⟨_, d, w₃⟩ L₃ ⟨ν₃, g₃, houses, N', rfl, rfl, k₃, st₃, begun, tenants, tabs⟩
  refine hp_then (hp_mapM_each (fun p L => p.1 = (s, { l with houses := houses ++ l.houses }) ∧ p.2.1 = d ∧
      Spot'.Same ⟨w₃, L₃, ν₃⟩ ⟨p.2.2, L, ν₃⟩ ∧ Spot'.Till ⟨w₃, L₃, ν₃⟩ g₃
      ⟨p.2.2, L, ν₃⟩ g₃ r)
    (fun x y => x.Like y ∧ y.gap y.bits = 0) ⟨rfl, rfl, .refl, st₃.till⟩ ?_) ?_
  · rintro y m ⟨_, d, S, B, q, i, o, z⟩ L ⟨rfl, rfl, e, t⟩; obtain ⟨_, _, f⟩ := t.2.1.sure.shape
    hp_use hp_pageTest (all y m).1 f.state.1 t.2.1.sure.calm.going
    rintro _ _ _ ⟨gains, like, gap, f, rfl, keeps⟩; have T := keeps "table" (by decide) (by decide)
    exact ⟨⟨like, gap⟩, rfl, rfl, e, t.trans (t.2.thinks gains (fun n m => keeps n
        (by simp_all) (by simp_all)) (.inl (keeps "stage" (by decide) (by decide) ▸ rfl))
      (fun _ _ => T ▸ rfl) (by unfold Mind.tabs; rw [T]; exact t.2.1.tables))⟩
  rintro tested ⟨_, d, w₄⟩ L₄ ⟨like, rfl, rfl, e, k₄, st₄⟩; hp_step
  replace k₂ : a₁.On ((g.grow N).grow N') _ g₃ := .trans (g' := g₂.grow N') { k₂ with base := congrArg (· ∪ N') k₂.base } (k₃.trans k₄)
  replace k : Spot'.On _ (g.grow (N ∪ N')) a₁ ((g.grow N).grow N') := { k with base := Set.union_assoc .. }
  have far := pages.far st.1.base (k.trans k₂).far (g' := g₃) (k₂.base ▸ fun _ m => .inl (.inl m))
  have each y (m : y ∈ tested.reverse) : y.Made ∧ (y.table.id ≺ g₃.base ∧ ∀ h, L₄.tables h y.table.id = y.bits) ∧ y.gap y.bits
      = 0 := by
    obtain ⟨x, m, u, v⟩ := forall₂_right_mem like (mem_reverse.1 m); obtain ⟨a, b⟩ := (all x m).1.like u
    rw [b] at v ⊢; rw [show y.table = x.table by rw [u]]
    exact ⟨a, ⟨k₂.base ▸ .inl (.inr (all x m).2), fun h => (k₂.tables _ (all x m).2.2 h).trans (congrFun (bits x m) h)⟩, v⟩
  refine ⟨_, ν₃, g₃, _, houses, rfl, rfl, k.trans k₂, st₄, begun.on k₄ e, ⟨?_, ?_, ?_⟩, fun j u => ⟨(lets j u).1.trans_le (k.trans k₂).count, fun y m c => ?_⟩,
    (nodup_append.1 once).1, fun t m => ?_⟩
  · simp only [Floats.V.rooted, nil_append, append_nil, forall_mem_append]; exact ⟨fun y m => far.made y (by simp [Floats.V.rooted, m]), (each · · |>.1)⟩
  · simp only [Floats.V.rooted, nil_append, append_nil, forall_mem_append]; exact ⟨fun y m => far.rooted y (mem_append_left _ m), (each · · |>.2.1)⟩
  · exact forall_mem_append.2 ⟨far.tested, (each · · |>.2.2)⟩
  · obtain m | m := mem_append.1 (show y ∈ s.waiting ++ tested.reverse by simpa [Floats.V.rooted] using m); · exact unlet y (by simp [m]) (c ▸ u)
    obtain ⟨z, m, v, -⟩ := forall₂_right_mem like (mem_reverse.1 m); exact unlet z (by simp [m]) (by rwa [← c, v] at u)
  have during t (m : t ∈ tables ++ s.gathered.map (·.table)) : t ∈ tables ∨ t.hashed :=
    (mem_append.1 m).imp_right fun m => let ⟨y, a, e⟩ := mem_map.1 m; e ▸ (made y a).plain.2
  obtain ⟨m, no⟩ | m := m
  · obtain ⟨t, k, rfl⟩ := mem_map.1 m
    exact (tabs t k).elim (during _) (·.elim .inr fun ⟨X, u, e⟩ => (no X (mem_append_left _ u) (congrArg Table.V.id e)).elim)
  obtain ⟨y, k, rfl⟩ := mem_map.1 m; obtain ⟨X, u, m⟩ := mem_flatMap.1 k
  exact (mem_append.1 u).elim (fun u => during _ (tenants X u y m)) fun u => .inr (let ⟨_, _, _, _, c, _⟩ := lodged.houses X u; copied_hashed c m)
theorem hp_endAdvised {x ripe opens stays} (steady : a.Steady g) (claim : a.Claim fun h D μ => a.owing g h D μ + (r h + riding s.riders (a.θ h) μ))
    (begun : a.BegunIn g σ l x) (pages : a.Pages g s) (terms : d.Fine) (supplied : Supplied A a d) (low : ∀ n, (d.commitments n).isSome → n < a.s.count)
    (own : ∀ i, stays i → i ≺ g.base) (riders : a.L.Ridden s.riders) :
    hp A (endAdvised.V x ripe opens stays []) ((s, l), d, a.w) a.L fun y p L => ∃ waiting gathered closed ν g', let b : Spot' := ⟨p.2.2, L, ν⟩
      p.1.1 = { s with waiting, gathered, closed, riders := [] } ∧ l.After p.1.2 ∧ p.2.1 = d ∧ a.Far b ∧ L.own = a.L.own ∧ g'.base = g.base ∧ b.Stands g' r ∧
      b.Idle g' ∧ b.Lodged g' σ p.1.2 ∧ b.Pages g' p.1.1 ∧ p.1.1.rooted ⊆ s.rooted ∧ y.1 = p.1.2.returned p.2.2.1 ∧
      ∀ k ∈ y.1, ∀ t ∈ k.source, t ∈ x.tables.map (·.toTable) ∧ (∀ X ∈ l.houses, X.id ≠ t.id) ∨ t ∈ l.all.map (·.toTable) := by
  let _ := A.judge; let _ := A.walk; obtain ⟨⟨S, B, q, i, o, s₀⟩, L, ν⟩ := a
  unfold endAdvised.V; simp only [gather_eq]; hp_step
  have same n (e : n ≠ "beside") : (L.mind.riding s.riders).get n = L.mind.get n := Function.update_of_ne e ..
  obtain ⟨G, u₁⟩ := steady.retouch (own := L.own) same (sure_think (f := (·.riding s.riders)) steady.sure (by simp [same])).1
  have θ₁ := Spot'.retouch_θ (a := ⟨(S, B, q, i, o, s₀), L, ν⟩) (own := L.own) same
  let f h (y : Ride) := y.operand (L.tables h) (L.mind.meanings h)
  have Y : (L.mind.riding s.riders).beside = fun n _ h => s.riders[n]?.elim 0 (f h) :=
      by funext; simp [Mind.beside, Mind.riding]; rfl
  have is y m h D μ (v : L.Allows h D μ) : f h y = y.operand (L.tables h) μ := riders.operand m _ (L.allows v.path) v (.refl
      v.path)
  refine hp_mono (hp_reduce (r := r) ⟨u₁, fun h D μ v w => ?_⟩ (begunIn_retouch same begun) fun n lt _ h h' e => ?_) ?_
  · simp only [Y, (sums_riders _ (f h)).1, map_congr_left fun y m => congrArg (fun z => y.summand.value fun _ => z) (is y m h D
        μ (G.allows v.1))]
    exact claim.retouch same h D μ v w
  · replace e := G.le.same _ _ e; rw [length_map] at lt
    simp only [Y, getElem?_eq_getElem lt, Option.elim, f, steady.tables _ _ e]
    exact riders.operand (getElem_mem lt) _ (L.allows e.left) (L.allows e.right) e
  rintro ⟨sheet, left⟩ ⟨_, d, w₂⟩ L₂ ⟨ν₂, g₂, _, rfl, rfl, k₂, st₂, rfl, ⟨_, moved⟩, same₂, θ₂, begun₂⟩; replace θ₂ := θ₂.trans θ₁
  have far : Spot'.Far ⟨(S, B, q, i, o, s₀), L, ν⟩ _ := .trans ⟨G, fun _ _ _ v => ⟨G.allows v, later_refl⟩, le_rfl, fun _ _ _
      => θ₁ ▸ rfl, fun _ _ m => ⟨_, m⟩⟩ k₂.far
  have paged := pages.far steady.base far k₂.base.ge
  refine hp_bind (hp_beside (hp_mono (hp_gather (w := (w₂, L₂)) (t := 0) (s := { s with riders := [] }) (riders := [(_, _)]) { paged with }
      (forall_mem_singleton.2 <|
    adds_restAll moved fun z m => let ⟨_, a, _⟩ := riders; let ⟨_, u⟩ := a _ m
      ⟨u.plain, fun _ => u.rest _ d _ (Vault.takes_honest (far.supplied supplied low)) (fun _ _ => trivial) fun _ _ => trivial⟩)
    (show Spot'.Bears _ g₂ r _ _ from .start st₂.1.toBase fun h D μ v w => ?_)) ?_))
  · convert st₂.2 h D μ v w using 2
    simp only [Y, (sums_riders _ (f h)).2 _
        (by simpa using moved.left.length_eq), θ₂, map_singleton, sum_singleton, Pi.zero_apply, add_zero, zero_add, add_assoc]
    rw [map_congr_left fun z m => (congrArg (fun y => z.2.owed z.1.summand fun _ => y) (is _ (of_mem_zip m).1 h D μ
        (far.grown.allows v.1))).symm]; rfl
  rintro _ ⟨_, d, w₃⟩ L₃ ⟨⟨wait, gath, rfl, sub⟩, rfl, paged, bears⟩
  obtain ⟨ν₃, p₃, k₃, same₃, st₃⟩ := Spot'.Bears.out bears st₂.1
  have based more i (m : decide (stays i ∨ i ∈ (wait ++ gath).map (·.table.id) ++ more)) : i ≺ g₂.base ∨ i ∈ more :=
    (or_assoc.2 ((of_decide_eq_true m).imp_right mem_append.1)).imp_left (·.elim (k₂.base ▸ own i) (forall_mem_map.2
        (paged.rooted · · |>.1) i))
  hp_step; refine hp_open fun rows => ?_
  hp_use hp_root st₃ (begun₂.on k₃ same₃) ⟨rfl, rfl⟩
  rintro y ⟨_, d, S₄, w₄⟩ L₄ ⟨ν₄, g₄, _, rfl, rfl, k₄, st₄, ⟨u₄, owed, rfl⟩, rooted, has⟩
  hp_use hp_fold st₄ rooted fun i z m => (has i z m).elim (fun m => (rows i z m).elim
    (fun c => (based _ i c).imp (k₄.base ▸ id) (.inl <| mem_map.1 ·)) fun c => .inr (.inr c.2)) .inr
  rintro ⟨u, onU⟩ ⟨_, d, w₅⟩ L₅ ⟨ν₅, g₅, _, rfl, rfl, k₅, st₅, ⟨veils, veiled, rfl⟩, housed, shape⟩
  have rolled := housed.rolled; let l₅ : Lodging.V := { l with s := u₄, owed, onU := veils, veiled }
  generalize flatMap _ _ = hurried at st₅ ⊢
  obtain ⟨v, got, settled⟩ := rolled.has st₅.1.toBase; obtain ⟨before, tables, lies', lies, -, -, _, waits, -⟩ := rolled.fold
  have k := k₃.trans (k₄.trans k₅); let a₅ : Spot' := ⟨w₅, L₅, ν₅⟩
  let due (l : List (Placed.V × LeftOnU.V)) : Load := fun _ μ => (l.map fun z =>
    if z.1.toTable.id ∈ hurried then z.2.due x.layout z.1.slab (x.layout.row (u.u.at μ)) else 0).sum
  refine hp_then (hp_for (fun l (p : _ × _ × All) L => (∃ waiting gathered, p.1 = ({ s with waiting, gathered, riders := [] }, l₅) ∧
      waiting ++ gathered ⊆ s.rooted) ∧ p.2.1 = d ∧ a₅.Pages g₅ p.1.1 ∧
    a₅.Bears g₅ r (p.2.2, L) (due (u.tables.zip onU) - due l)) ⟨⟨_, _, rfl, sub⟩, rfl, paged.far st₂.1.base k.far k.base.ge,
      .start st₅.1.toBase fun h D μ e w => ?_⟩ ?_) ?_
  · convert st₅.2 h D μ e w using 2
    have X : a₅.X x h = _ := laid_congr (forall_mem_map.2 fun t m => k₅.entry (rooted.tables t m).2.1 h)
    simp only [due, show u.tables = _ from tables, hurriedOn, Pi.sub_apply, Pi.zero_apply, map_nil, sum_nil, sub_zero,
        add_zero, add_assoc]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg List.sum (map_congr_left fun z m => if_congr .rfl ?_ rfl)))
    unfold LeftOnU.V.due Layout.places; iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [Finset.mem_range] at *
    rw [rolled.u h D μ e.1 _ ‹_› _ (lies.ok.has_lt ⟨mem_map_of_mem (of_mem_zip m).1, ‹_›, ‹_›, ‹_›⟩), X]; rfl
  · rintro l z _ ⟨_, d, w⟩ L e ⟨⟨_, _, rfl, sub⟩, rfl, paged, bears⟩; have m : z ∈ u.tables.zip onU := by simp [e]
    refine hp_ite (fun c => ?_) fun c => hp_pure ⟨rfl, ⟨_, _, rfl, sub⟩, rfl, paged, by simpa [due, c] using bears⟩
    obtain ⟨_, p, -⟩ := id bears
    have := Borne.serves (A := A) (r := due (u.tables.zip onU) - due (l ++ [z])) (left := 0) (taken := fun _ μ => z.2.due _ _
        (x.layout.row (u.u.at μ)))
      (show a₅.Bears g₅ r _ _ from Firm.shift bears fun _ _ _ _ _ => by simp [due, c]; ring)
      (serves_hurry lies (of_mem_zip m).1 lies'.cards (shape z (tables ▸ m))
      (fun _ _ _ e => got _ _ _ (p.after.allows _ _ _ e).1) (settled.mono p.after.le))
    refine hp_bind (hp_lift (hp_lift (hp_mono this fun _ w L h => hp_bind (hp_beside (hp_mono (hp_gather (riders := []) (w := (w, L)) paged
        (forall_mem_nil _) h.2) ?_)))))
    exact fun _ _ _ ⟨⟨_, _, e, v⟩, b⟩ => hp_pure ⟨rfl, ⟨_, _, by rw [e], Subset.trans v sub⟩, b⟩
  rintro _ ⟨_, d, w₆⟩ L₆ ⟨⟨_, _, rfl, sub⟩, rfl, paged, bears⟩
  obtain ⟨ν₆, p₆, k₆, same₆, st₆⟩ := Spot'.Bears.out (sub_self (due _) ▸ bears) st₅.1
  obtain ⟨within, X⟩ := rolled.toWithin.on k₆ same₆.1
  hp_step; refine hp_open fun rows => ?_
  replace rows i z c := (rows i z c).resolve_right fun e => by rw [p₆.S] at e; simp [show w₅.1.onU = _ from waits] at e
  have far₆ := far.trans (k.trans k₆).far
  hp_use hp_query st₆ ⟨housing_on housed.toHousing k₆ same₆, ⟨within, by rw [p₆.S, p₆.d.1]; exact rolled.fold, fun i z m => (based _ i (rows i z m)).imp (k.base ▸ id)
    (⟨mem_singleton.1 ·, begun.plain⟩), fun h D μ e => X ▸ rolled.u h D μ (k₆.grown.allows e)⟩, housed.owed⟩ terms (far₆.supplied supplied low)
  rintro ks ⟨_, d, _⟩ _ ⟨ν₇, g₇, l₇, rfl, rfl, k₇, st₇, after, idle, lodged, is, sources⟩; replace k₇ := k₆.trans k₇; have k' := k.trans k₇
  exact hp_pure ⟨_, _, _, ν₇, g₇, rfl, after, rfl, far.trans k'.far, k'.own.trans k₂.own, k'.base.trans k₂.base, st₇, idle, lodged,
    { paged.far st₅.1.base k₇.far k₇.base.ge with }, sub, is, sources⟩
theorem last (h : Poised A lo named s d a g) (lodged : a.Lodged g σ l) (unlet : Unlet l s a.s.count) :
    hp A closeLarge.V (d, a.w) a.L fun _ p L => hp A (advisedRiders.V.run' (s, l))
    p L fun _ p L =>
    ∃ ν g' r, let b : Spot' := ⟨p.2, L, ν⟩; a.Far b ∧ b.Stands g' r ∧ b.Idle g' ∧ (Descent.empty.V p.1 → r = 0) := by
  let _ := A.walk; let _ := A.judge
  have I : Afoot A a g d d (a.w, a.L) := ⟨.refl, h.fine, h.supplied, by
    rw [Descent.V.readings, h.shared]; exact .start h.stands.1.toBase (by simpa using h.stands.2)⟩
  refine hp_ofGoes ((goes_closeLarge Firm.floor I.stands).mono fun _ d₁ ⟨⟨S, B, q, i, o, z⟩, L⟩ ⟨near, u⟩ => ?_)
  obtain ⟨ν₁, -, k₁, same, s₁⟩ := u.2.2.out h.stands.1; have com := (near_same near).1
  obtain ⟨r, s₁, zero⟩ : ∃ r, Spot'.Stands _ g r ∧ (Descent.empty.V d₁ → r = 0) := ⟨_, s₁, fun e => funext fun _ =>
      by simp [owed_empty e]⟩
  have bare : S.regionCopies = [] := s₁.1.bare.2.1
  unfold advisedRiders.V; hp_step; refine hp_wp (wp_openBoth fun rows => ?_); hp_step
  have L₁ := lodged.on h.idle k₁ same
  refine hp_mono (hp_for (fun _ p L => p.1.1.riders = [] ∧ p.2.1 = d₁ ∧ ∃ ν g', let b : Spot' := ⟨p.2.2, L, ν⟩
    a.Far b ∧ b.Stands g' r ∧ b.Idle g' ∧ b.Pages g' p.1.1 ∧ b.Lodged g' σ p.1.2 ∧ Unlet p.1.2 p.1.1 b.s.count)
    ⟨h.riders, rfl, ν₁, g, k₁.far, s₁, ⟨same.2.2.2.1 ▸ fun Y m =>
        (h.idle.syndromes Y m).imp_left (·.on k₁),
      fun j y m => let ⟨t, v, e⟩ := mem_map.1 (of_decide_eq_true (rows j y m))
        (mem_append.1 v).imp (fun v => let ⟨x, v, z⟩ := mem_map.1 v; e ▸ z ▸ (h.pages.rooted x v).1) (⟨t, ·, e⟩),
      same.2.2.1 ▸ fun y m => (h.idle.copies y m).on k₁ same.2.1 same.2.2.2.2.1,
      by simp [Stages.V.Riding, bare], by simp [bare]⟩, h.pages.far h.stands.1.base k₁.far le_rfl, L₁,
      fun i u => (unlet i u).imp_left (·.trans_le k₁.count)⟩ ?_) ?_
  · rintro _ _ _ ⟨⟨s, l⟩, d₁, w⟩ L - ⟨none, rfl, ν, g, far, st, idle, pages, lodged, unlet⟩
    refine hp_bind (hp_get (hp_ite (fun _ => hp_then (hp_beginAdvised (s := s) (l := l) st idle lodged pages (forall_mem_nil _) (forall_mem_nil _)
      (fun i u => ⟨(unlet i u).1, .inr (unlet i u).2⟩) fun _ => forall_mem_nil _) ?_) fun _ => hp_pure ⟨rfl,
        none, rfl, ν, g, far, st, idle, pages, lodged, unlet⟩))
    rintro x ⟨_, d₂, w⟩ L ⟨_, _, _, _, _, rfl, (rfl : d₂ = d₁), k, st, begun, pages, unlet, -⟩; replace far := far.trans k.far
    have low n m := h.under (h.weights n (com ▸ m))
    have step := hp_endAdvised (A := A) (ripe := x.2) (opens := []) (stays := fun _ => false) (r := r) st.1 (by simpa [show s.riders = [] from none, riding] using st.2) begun pages u.1
      (far.supplied (by rw [Supplied, com]; exact h.supplied) low) (fun n m => (low n m).trans_le far.count) nofun ⟨[], by simp
          [show s.riders = [] from none]⟩
    refine hp_bind (hp_then step ?_)
    rintro _ ⟨⟨_, _⟩, d₃, w⟩ L ⟨_, _, _, ν, g, rfl, after, (rfl : d₃ = d₂), k, -, -, st, idle, lodged, pages, sub, -⟩
    refine hp_pure (hp_pure ⟨rfl, rfl, rfl, ν, g, far.trans k, st, idle, pages, lodged, fun i u => ?_⟩)
    have v := unlet i (after.lets u :); exact ⟨v.1.trans_le k.count, fun y m => v.2 y (sub m)⟩
  rintro _ ⟨s, d₁, S, B, q, i, o, z⟩ L ⟨-, rfl, ν, g, far, st, idle, -⟩; hp_step
  exact ⟨ν, g, _, far, st, idle, zero⟩
theorem hp_ending (h : Poised A lo named s d a g) (lodged : a.Lodged g σ l) (unlet : Unlet l s a.s.count) :
    hp A closeLarge.V (d, a.w) a.L fun _ p L => hp A (advisedRiders.V.run' (s, l)) p L fun _ p L =>
    hp A (StateT.lift (endStages.V (pure ()))) p L fun _ p L => ∃ ν g', let b : Spot' := ⟨p.2, L, ν⟩
      a.Far b ∧ (Stages.empty.V p.2.1 → b.Steady g' ∧ (Descent.empty.V p.1 → b.Claim 0)) := by
  let _ := A.judge; have := last h lodged unlet; refine hp_mono this ?_; intro _ p L u; refine hp_mono u ?_
  rintro _ ⟨d, w⟩ _ ⟨_, _, _, far, st, idle, zero⟩; refine hp_lift (hp_mono (hp_endStages st idle) ?_)
  rintro _ _ _ ⟨ν, g, k, e⟩
  exact ⟨ν, g, far.trans k.far, fun S => ⟨(e S).1.1, fun z =>
      by simpa only [(e S).2, zero z, Pi.zero_apply, add_zero] using! (e S).1.2⟩⟩
end Readable.Direct.Ho
