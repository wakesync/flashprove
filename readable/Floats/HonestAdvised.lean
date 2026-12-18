-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The two halves of a stage with advice, and the last stages, for the honest prover. -/
import Floats.HonestResting
import Floats.CloseHonest
import Floats.Rests
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open List Sumcheck
attribute [local irreducible] beginRootC.V Stage.rootC.V Stage.fold.V Stage.query.V endStages.V advisedRiders.V gather.V
    hurry.V closeLarge.V
  beginAdvised.V endAdvised.V
variable [Setting] {A : Aim} {a : Spot'} {g : Aside} {lo : ℕ → Prop} {named : List Dy.Atom.V} {s : Floats.V} {d : Descent.V} {r
    : Hid → F}
theorem Spot'.page_right {x : Page.V} (made : x.Made) (lt : x.table.id < a.s.count) (e : ∀ h, a.θ h x.table.id = x.bits) :
    a.Right x.table :=
  ⟨let ⟨_, u⟩ := made.table; u ▸ ⟨rfl, nofun, four_pos, Nat.zero_le _, nofun⟩, lt, fun h _ => ((clean_bits made (e
      h)).imp_right (e h ▸ ·)).symm⟩
theorem wp_numbering [Judge] {l : List Page.V} (made : ∀ x ∈ l, x.Made) {z : State} : wp (l.mapM (Page.numbered.V ·)) z fun new
    z' => ∃ n, z.count ≤ n ∧
    z' = { z with count := n } ∧ (new.map (·.table.id)).Nodup ∧ ∀ y ∈ new, y.Made ∧ z.count ≤ y.table.id ∧ y.table.id < n := by
  refine wp_mapM (M := V) (fun _ (new : List Page.V) z' => ∃ n, z.count ≤ n ∧ z' = { z with count := n } ∧ (new.map
      (·.table.id)).Nodup ∧
    ∀ y ∈ new, y.Made ∧ z.count ≤ y.table.id ∧ y.table.id < n) ⟨_, le_rfl, rfl, .nil, forall_mem_nil _⟩ ?_
  rintro _ x _ _ _ e ⟨n, le, rfl, apart, all⟩; have := made x (by simp [e])
  refine wp_bind (wp_fresh fun k u => wp_pure ⟨k + 1, (le.trans u).trans k.le_succ, rfl, ?_, forall_mem_append.2 ⟨fun y m =>
      (all y m).imp_right
    (.imp_right (·.trans_le (u.trans k.le_succ))), forall_mem_singleton.2 ⟨{ this with table := ⟨k, ?_⟩ }, le.trans u,
        k.lt_succ_self⟩⟩⟩)
  · simpa [nodup_append, apart] using fun y m => ((all y m).2.2.trans_le u).ne
  · obtain ⟨_, e⟩ := this.table; rw [e]
theorem hp_ofGoes {β} {m : FV β} {w L} {Q : β → _ → _ → Prop} (h : A.Goes m d (w, L) fun b d' w' => Q b (d', w'.1) w'.2) : hp A m
    (d, w) L Q :=
  letI := A.judge; hp_state.2 h
theorem hp_unless {c} [Decidable c] {β} {m : LV Unit} {k : LV β} {p L Q} (P) (a : P p L) (b : hp A m p L fun _ => P) (h : ∀ p
    L, P p L → hp A k p L Q) :
    hp A (if c then k else m >>= fun _ => k) p L Q := letI := A.judge; hp_ite (fun _ => h _ _ a) fun _ => hp_then b fun _ => h
theorem hp_beginAdvised [Unclassed] (st : a.Stands g r) (idle : a.Idle g) (pages : a.Pages g s) {tables laid held} (right : ∀ t ∈ tables,
    a.Right t)
    (plain : ∀ t ∈ laid, t.paged = none ∧ t.id < a.s.count) (old : ∀ t ∈ held, t.id < a.s.count := by nofun) :
    hp A (beginAdvised.V tables laid held) (s, d, a.w) a.L fun x p L => ∃ waiting ν g' N,
      let b : Spot' := ⟨p.2.2, L, ν⟩; p.1 = { s with newest := [], waiting, gathered := [] } ∧ p.2.1 = d ∧ a.On (g.grow N) b g'
          ∧ b.Stands g' r ∧
      b.Begun g' x.1 ∧ x.1.plain = none ∧ b.Pages g' p.1 ∧ tables ⊆ x.1.tables.map (·.toTable) := by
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
  replace idle := idle.grow (N := N) ⟨fun Y m z => (idle.syndromes Y m).1.2.1.not_ge z.1, fun y m z => (idle.copies y
      m).lt.not_ge z.1⟩
  have low (t : Table.V) (m : t ∈ new.map (·.table)) : t.paged = none ∧ t.id < n := by
    obtain ⟨y, v, rfl⟩ := mem_map.1 m; exact ⟨by rw [(all y v).1.table.choose_spec], (all y v).2.2⟩
  let a₁ := Spot'.below ⟨(S, B, q, i, o, s₀), L, ν⟩ o { s₀ with count := n } (L.think (·.advice new))
  refine hp_unless (fun p L => p.1 = s ∧ p.2.1 = d ∧ ∃ ν g', a₁.On (g.grow N) ⟨p.2.2, L, ν⟩ g' ∧ Spot'.Stands ⟨p.2.2, L, ν⟩ g'
      r ∧ p.2.2.1 = S ∧
    a₁.Same ⟨p.2.2, L, ν⟩) ⟨rfl, rfl, _, _, .refl st₁.1.toBase, st₁, rfl, .refl⟩ (hp_lift (hp_lift (hp_mono (hp_hashTables st₁
        (forall_mem_append.2
      ⟨fun t m => (old t m).trans_le le, fun t m => (low t (mem_of_mem_tail
          (by simpa using m))).2⟩)) fun _ _ _ => (⟨rfl, rfl, ·⟩)))) ?_
  rintro ⟨s, d, S, B, q, i, o, s₂⟩ L₂ ⟨rfl, rfl, ν₂, g₂, k₂, st₂, rfl, same⟩; have k' := k.trans k₂
  hp_use hp_beginBare st₂ (idle.on k' same fun _ y m => .inr ⟨y, m⟩) (forall_mem_append.2 ⟨fun t m => (right t m).on k',
      forall_mem_map.2 fun y m =>
      have p := pages.rooted y (mem_append_right _ m); (Spot'.page_right (pages.made y
          (by simp [Floats.V.rooted, m])) (p.1.trans_le st.1.base) p.2).on k'⟩)
    (forall_mem_append.2 ⟨fun t m => (plain t m).imp_right (·.trans_le k'.count), fun t m =>
      (low t (mem_of_mem_take (by simpa using m))).imp_right (·.trans_le k₂.count)⟩)
  rintro x w₃ L₃ ⟨ν₃, g₃, k₃, st₃, begun, -, last, -, -, -, tables, -⟩
  refine hp_then (hp_mapM_each (fun p L => p.1 = s ∧ p.2.1 = d ∧ Low.i p.2.2.2 = Low.i w₃.2 ∧ Spot'.Till ⟨w₃, L₃, ν₃⟩ g₃
      ⟨p.2.2, L, ν₃⟩ g₃ r)
    (fun x y => x.Like y ∧ y.gap y.bits = 0) ⟨rfl, rfl, rfl, st₃.till⟩ ?_) ?_
  · rintro y m ⟨s, d, S, B, q, i, o, z⟩ L ⟨rfl, rfl, e, t⟩; obtain ⟨_, _, f⟩ := t.2.1.sure.shape
    hp_use hp_pageTest (all y m).1 f.state.1 t.2.1.sure.calm.going
    rintro _ _ _ ⟨gains, like, gap, f, rfl, keeps⟩; have T := keeps "table" (by decide) (by decide)
    exact ⟨⟨like, gap⟩, rfl, rfl, e, t.trans (t.2.thinks gains (fun n m => keeps n
        (by simp_all) (by simp_all)) (.inl (keeps "stage" (by decide) (by decide) ▸ rfl))
      (fun _ _ => T ▸ rfl) (by unfold Mind.tabs; rw [T]; exact t.2.1.tables))⟩
  rintro tested ⟨s, d, w₄⟩ L₄ ⟨like, rfl, rfl, e, k₄, st₄⟩; hp_step
  replace k₂ := k₂.trans (k₃.trans k₄); have far := pages.far st.1.base (k.trans k₂).far (g' := g₃) (k₂.base ▸
      Set.subset_union_left)
  have each y (m : y ∈ tested.reverse) : y.Made ∧ (y.table.id ≺ g₃.base ∧ ∀ h, L₄.tables h y.table.id = y.bits) ∧ y.gap y.bits
      = 0 := by
    obtain ⟨x, m, u, v⟩ := forall₂_right_mem like (mem_reverse.1 m); obtain ⟨a, b⟩ := (all x m).1.like u
    rw [b] at v ⊢; rw [show y.table = x.table by rw [u]]
    exact ⟨a, ⟨k₂.base ▸ .inr (all x m).2, fun h => (k₂.tables _ (all x m).2.2 h).trans (congrFun (bits x m) h)⟩, v⟩
  refine ⟨_, ν₃, g₃, N, rfl, rfl, k.trans k₂, st₄, begun.on k₄ (congrArg _ e),
      by simpa using last, ⟨?_, ?_, ?_⟩, by simp [tables]⟩ <;>
    simp only [Floats.V.rooted, nil_append, append_nil, forall_mem_append]
  exacts [⟨fun y m => far.made y
      (by simp [Floats.V.rooted, m]), (each · · |>.1)⟩, ⟨fun y m => far.rooted y (mem_append_left _ m), (each · · |>.2.1)⟩,
    ⟨far.tested, (each · · |>.2.2)⟩]
theorem sums_riders (l : List Ride) (f : Ride → Values) : let Y (n _ : ℕ) := l[n]?.elim 0 f
    valueAll (l.map (·.summand)) Y = (l.map fun y => y.summand.value fun _ => f y).sum ∧ ∀ left : List Reduced.V, l.length =
        left.length →
      owedAll (l.map (·.summand)) Y left = ((l.zip left).map fun q => q.2.owed q.1.summand fun _ => f q.1).sum := by
  unfold valueAll owedAll
  induction l with
  | nil => simp
  | cons y l ih =>
    refine ⟨by simpa [Finset.sum_range_succ', add_comm] using ih.1, ?_⟩
    rintro (_ | ⟨z, left⟩) e; · cases e
    simpa [Finset.sum_range_succ', add_comm] using ih.2 _ (Nat.succ.inj e)
theorem Ledger.Ridden.operand {L : Ledger} {l y} (h : L.Ridden l) (m : y ∈ l) (θ) {z z' D D' μ μ'} (u : L.Allows z D μ) (v :
    L.Allows z' D' μ')
    (same : L.Same z z') : y.operand θ μ = y.operand θ μ' := let ⟨_, a, b⟩ := h; let ⟨_, f⟩ := a y m
  f.reads _ _ _ fun x n _ box => let ⟨_, k, e⟩ := b x n
    (e _ _ _ u _ box).trans ((congrFun (k _ _ same) _).trans (e _ _ _ v _ box).symm)
abbrev Spot'.Bears (a : Spot') (g : Aside) (r : Hid → F) := Borne a fun h D μ => a.owing g h D μ + r h
theorem Spot'.Bears.out {w} (h : a.Bears g r w 0) (st : a.Steady g) : ∃ ν, let b : Spot' := ⟨w.1, w.2, ν⟩
    a.Past b False ∧ a.On g b g ∧ a.Same b ∧ b.Stands g r := by
  obtain ⟨ν, p, b, c, -⟩ := h; obtain ⟨u, v, x, y⟩ := st.past p b
  exact ⟨ν, p, v, x, u, by rw [y]; simpa using c⟩
theorem hp_ripe {ripe hurried y w} {t : Load} {riders : List (FV Unit × Load)} (pages : a.Pages g s)
    (each : ∀ q ∈ riders, @Vault.Adds _ A.judge A.walk (.honest A a y) q.1 d q.2) (h : Borne a y w fun θ μ => t θ μ +
        (riders.map (·.2 θ μ)).sum) :
    hp A (gather.V ripe hurried (riders.map (·.1))) (s, d, w.1) w.2 fun _ p L =>
      (∃ waiting gathered, p.1 = { s with waiting, gathered }) ∧
      p.2.1 = d ∧ a.Pages g p.1 ∧ Borne a y (p.2.2, L) t := by
  let _ := A.judge; let _ := A.walk; unfold gather.V; hp_step; rw [partition_eq_filter_filter]
  have old y (m : y ∈ s.waiting) := And.intro (pages.made y (by simp [Floats.V.rooted, m])) (pages.rooted y (mem_append_left _ m))
  refine hp_ofGoes ((adds_joinPages (Φ := { Vault.honest A a y with θ := a.θ default }) each (fun x m => have m := (mem_filter.1
      m).1
    ⟨(old x m).1, trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => congrFun ((old x m).2.2 _) _, fun _ _ _ _ _ =>
    ⟨(old x m).2.2 _, pages.tested x m⟩⟩) True w t h).mono fun _ _ _ ⟨e, _, u⟩ => ⟨⟨_, _, rfl⟩, e, ⟨fun x m => pages.made x ?_,
      fun x m => pages.rooted x ?_, fun x m => pages.tested x (mem_filter.1 m).1⟩, by simpa using! u⟩) <;>
    simp only [Floats.V.rooted, mem_append, mem_filter] at m ⊢ <;> tauto
theorem Spot'.Rolled.has {x f} (h : a.Rolled g x f) (b : a.Base) : ∃ v, a.L.Has f.u v ∧ a.L.Settled v := by
  obtain ⟨-, -, -, lies, -⟩ := h.fold; let L := x.layout
  refine ⟨fun z l => f.of L (a.X x z) l[1]! (512 * l[2]! + (512 / L.cards * l[0]! + l[3]!)), fun z D μ u l box => ?_,
    fun _ _ e => by simp only [X, Mind.laid, show a.L.mind.tabs _ = a.L.mind.tabs _ from b.tables _ _ e]⟩
  obtain _ | ⟨p, _ | ⟨q, _ | ⟨j, _ | ⟨k, ⟨⟩⟩⟩⟩⟩ := lies.shape ▸ box
  exact (Layout.row_at lies.ok _ _ p k).symm.trans (h.u z D μ u _ q _ ((digits_lt j ((digits_lt p k).trans_eq (Layout.run_eq
      lies.ok))).trans_le
    (Nat.div_mul_le_self ..)))
variable [Unclassed]
theorem hp_endAdvised {x ripe opens stays more} (steady : a.Steady g) (claim : a.Claim fun h D μ => a.owing g h D μ + (r h +
    riding s.riders (a.θ h) μ))
    (begun : a.Begun g x) (last : x.plain = none) (pages : a.Pages g s) (supplied : Supplied A a d) (low : ∀ n, (d.commitments
        n).isSome → n < a.s.count)
    (own : ∀ i, stays i → i ≺ g.base) (riders : a.L.Ridden s.riders) :
    hp A (endAdvised.V x ripe opens stays more) (s, d, a.w) a.L fun y p L => ∃ waiting gathered closed ν g', let b : Spot' :=
        ⟨p.2.2, L, ν⟩
      p.1 = { s with waiting, gathered, closed, riders := [] } ∧ p.2.1 = d ∧ a.Far b ∧ L.own = a.L.own ∧ g'.base = g.base ∧
          b.Stands g' r ∧
      b.Idle g' ∧ b.Pages g' p.1 ∧ p.2.2.1.before.tables = x.tables ∧ y.1 = p.2.2.1.copies.filter (·.source.isSome) ∧
      Forall₂ (L.Shares a.θ) more y.2.2 := by
  let _ := A.judge; let _ := A.walk; obtain ⟨⟨S, B, q, i, o, s₀⟩, L, ν⟩ := a
  unfold endAdvised.V; hp_step
  have same n (e : n ≠ "beside") : (L.mind.riding s.riders).get n = L.mind.get n := Function.update_of_ne e ..
  obtain ⟨G, u₁⟩ := steady.retouch (own := L.own) same (sure_think (f := (·.riding s.riders)) steady.sure (by simp [same])).1
  have θ₁ := Spot'.retouch_θ (a := ⟨(S, B, q, i, o, s₀), L, ν⟩) (own := L.own) same
  let f h (y : Ride) := y.operand (L.tables h) (L.mind.meanings h)
  have Y : (L.mind.riding s.riders).beside = fun n _ h => s.riders[n]?.elim 0 (f h) :=
      by funext; simp [Mind.beside, Mind.riding]; rfl
  have is y m h D μ (v : L.Allows h D μ) : f h y = y.operand (L.tables h) μ := riders.operand m _ (L.allows v.path) v (.refl
      v.path)
  refine hp_mono (hp_beginBeside (r := r) ⟨u₁, fun h D μ v w => ?_⟩ fun n lt _ h h' e => ?_) ?_
  · simp only [Y, (sums_riders _ (f h)).1, map_congr_left fun y m => congrArg (fun z => y.summand.value fun _ => z) (is y m h D
        μ (G.allows v.1))]
    exact claim.retouch same h D μ v w
  · replace e := G.le.same _ _ e; rw [length_map] at lt
    simp only [Y, getElem?_eq_getElem lt, Option.elim, f, steady.tables _ _ e]
    exact riders.operand (getElem_mem lt) _ (L.allows e.left) (L.allows e.right) e
  rintro ⟨sheet, left⟩ w₂ L₂ ⟨ν₂, g₂, k₂, st₂, ⟨_, moved⟩, same₂, -, θ₂⟩; replace θ₂ := θ₂.trans θ₁
  have far : Spot'.Far ⟨(S, B, q, i, o, s₀), L, ν⟩ _ := .trans ⟨G, fun _ _ _ v => ⟨G.allows v, later_refl⟩, le_rfl, fun _ _ _
      => θ₁ ▸ rfl, fun _ _ m => ⟨_, m⟩⟩ k₂.far
  have paged := pages.far steady.base far k₂.base.ge
  refine hp_then (hp_ripe (w := (w₂, L₂)) (t := 0) (s := { s with riders := [] }) (riders := [(_, _)]) { paged with }
      (forall_mem_singleton.2 <|
    adds_restAll moved fun z m => let ⟨_, a, _⟩ := riders; let ⟨_, u⟩ := a _ m
      ⟨u.plain, fun _ => u.rest _ d _ (Vault.takes_honest (far.supplied supplied low)) (fun _ _ => trivial) fun _ _ => trivial⟩)
    (show Spot'.Bears _ g₂ r _ _ from .start st₂.1.toBase fun h D μ v w => ?_)) ?_
  · convert st₂.2 h D μ v w using 2
    simp only [Y, (sums_riders _ (f h)).2 _
        (by simpa using moved.left.length_eq), θ₂, map_singleton, sum_singleton, Pi.zero_apply, add_zero, zero_add, add_assoc]
    rw [map_congr_left fun z m => (congrArg (fun y => z.2.owed z.1.summand fun _ => y) (is _ (of_mem_zip m).1 h D μ
        (far.grown.allows v.1))).symm]; rfl
  rintro _ ⟨_, d, w₃⟩ L₃ ⟨⟨wait, gath, rfl⟩, rfl, paged, bears⟩
  obtain ⟨ν₃, p₃, k₃, same₃, st₃⟩ := Spot'.Bears.out bears st₂.1
  have based more i (m : decide (stays i ∨ i ∈ (wait ++ gath).map (·.table.id) ++ more)) : i ≺ g₂.base ∨ i ∈ more :=
    (or_assoc.2 ((of_decide_eq_true m).imp_right mem_append.1)).imp_left (·.elim (k₂.base ▸ own i) (forall_mem_map.2
        (paged.rooted · · |>.1) i))
  hp_step; refine hp_openOn fun rows => ?_
  hp_use hp_rootMore st₃ (((begun.retouch same).on k₂ same₂.1).on k₃ same₃.1)
  rintro y ⟨S₄, w₄⟩ L₄ ⟨ν₄, g₄, k₄, st₄, ⟨rooted, has⟩, shares⟩; rw [Spot'.θ, p₃.tables.trans θ₂] at shares
  hp_use hp_foldHurried st₄ rooted fun i z m => (has i z m).elim (fun m => (based _ i (rows i z m)).imp (k₄.base ▸ id)
      (.inl <| mem_map.1 ·)) (.inr <| .inl ·)
  rintro ⟨u, onU⟩ w₅ L₅ ⟨ν₅, g₅, k₅, st₅, rolled, -, shape⟩
  generalize flatMap _ _ = hurried at st₅ ⊢
  obtain ⟨v, got, settled⟩ := rolled.has st₅.1.toBase; obtain ⟨before, tables, lies', lies, -⟩ := rolled.fold
  have k := k₃.trans (k₄.trans k₅); let a₅ : Spot' := ⟨w₅, L₅, ν₅⟩
  let due (l : List (Placed.V × LeftOnU.V)) : Load := fun _ μ => (l.map fun z =>
    if z.1.toTable.id ∈ hurried then z.2.due x.layout z.1.slab (x.layout.row (u.u.at μ)) else 0).sum
  refine hp_then (hp_for (fun l (p : _ × _ × All) L => (∃ waiting gathered, p.1 = { s with waiting, gathered, riders := [] }) ∧
      p.2.1 = d ∧ a₅.Pages g₅ p.1 ∧
    a₅.Bears g₅ r (p.2.2, L) (due (u.tables.zip onU) - due l)) ⟨⟨_, _, rfl⟩, rfl, paged.far st₂.1.base k.far k.base.ge,
      .start st₅.1.toBase fun h D μ e w => ?_⟩ ?_) ?_
  · convert st₅.2 h D μ e w using 2
    have X : a₅.X x h = _ := laid_congr (forall_mem_map.2 fun t m => k₅.entry (rooted.tables t m).2.1 h)
    simp only [due, show u.tables = _ from tables, hurriedOn, Pi.sub_apply, Pi.zero_apply, map_nil, sum_nil, sub_zero,
        add_zero, add_assoc]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg List.sum (map_congr_left fun z m => if_congr .rfl ?_ rfl)))
    unfold LeftOnU.V.due Layout.places; iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [Finset.mem_range] at *
    rw [rolled.u h D μ e.1 _ ‹_› _ (lies.ok.has_lt ⟨mem_map_of_mem (of_mem_zip m).1, ‹_›, ‹_›, ‹_›⟩), X]; rfl
  · rintro l z _ ⟨_, d, w⟩ L e ⟨⟨_, _, rfl⟩, rfl, paged, bears⟩; have m : z ∈ u.tables.zip onU := by simp [e]
    refine hp_ite (fun c => ?_) fun c => hp_pure ⟨rfl, ⟨_, _, rfl⟩, rfl, paged, by simpa [due, c] using bears⟩
    obtain ⟨_, p, -⟩ := id bears
    have := Borne.serves (A := A) (r := due (u.tables.zip onU) - due (l ++ [z])) (left := 0) (taken := fun _ μ => z.2.due _ _
        (x.layout.row (u.u.at μ)))
      (show a₅.Bears g₅ r _ _ from Firm.shift bears fun _ _ _ _ _ => by simp [due, c]; ring)
      (serves_hurry lies (of_mem_zip m).1 lies'.cards (shape z (tables ▸ m))
      (fun _ _ _ e => got _ _ _ (p.after.allows _ _ _ e).1) (settled.mono p.after.le))
    refine hp_bind (hp_lift (hp_lift (hp_mono this fun _ w L h => hp_then (hp_ripe (riders := []) (w := (w, L)) paged
        (forall_mem_nil _) h.2) ?_)))
    exact fun _ _ _ ⟨⟨_, _, e⟩, b⟩ => hp_pure ⟨rfl, ⟨_, _, e⟩, b⟩
  rintro _ ⟨_, d, w₆⟩ L₆ ⟨⟨_, _, rfl⟩, rfl, paged, bears⟩
  obtain ⟨ν₆, p₆, k₆, same₆, st₆⟩ := Spot'.Bears.out (sub_self (due _) ▸ bears) st₅.1
  obtain ⟨within, X⟩ := rolled.toWithin.on k₆ same₆.1
  hp_step; refine hp_openOn fun rows => ?_
  hp_use hp_queryBare st₆ ⟨within,
      by rw [p₆.S, p₆.d.1]; exact rolled.fold, fun i z m => (based _ i (rows i z m)).imp (k.base ▸ id)
    (⟨mem_singleton.1 ·, last⟩), fun h D μ e => X ▸ rolled.u h D μ (k₆.grown.allows e)⟩
  rintro ks _ _ ⟨ν₇, g₇, k₇, st₇, idle, before, -, is, -⟩; replace k₇ := k₆.trans k₇; have k' := k.trans k₇
  exact hp_pure ⟨_, _, _, ν₇, g₇, rfl, rfl, far.trans k'.far, k'.own.trans k₂.own, k'.base.trans k₂.base, st₇, idle,
    { paged.far st₅.1.base k₇.far k₇.base.ge with }, before ▸ tables, is last, shares.imp fun _ _ u => u.grown (k₅.trans
        k₇).grown⟩
theorem Poised.last (h : Poised A lo named s d a g) : hp A closeLarge.V (d, a.w) a.L fun _ p L => hp A (advisedRiders.V.run' s)
    p L fun _ p L =>
    ∃ ν g' r, let b : Spot' := ⟨p.2, L, ν⟩; a.Far b ∧ b.Stands g' r ∧ b.Idle g' ∧ (Descent.empty.V p.1 → r = 0) := by
  let _ := A.walk; let _ := A.judge
  have I : Afoot A a g d d (a.w, a.L) := ⟨.refl, h.fine, h.supplied, by
    rw [Descent.V.readings, h.shared]; exact .start h.stands.1.toBase (by simpa using h.stands.2)⟩
  refine hp_ofGoes ((goes_closeLarge Firm.floor I.stands).mono fun _ d₁ ⟨⟨S, B, q, i, o, z⟩, L⟩ ⟨near, u⟩ => ?_)
  obtain ⟨ν₁, -, k₁, same, s₁⟩ := u.2.2.out h.stands.1; have com := (near_same near).1
  obtain ⟨r, s₁, zero⟩ : ∃ r, Spot'.Stands _ g r ∧ (Descent.empty.V d₁ → r = 0) := ⟨_, s₁, fun e => funext fun _ =>
      by simp [owed_empty e]⟩
  have none : S.regionCopies = [] := s₁.1.bare.2.1
  unfold advisedRiders.V; hp_step; refine hp_openOn fun rows => ?_; hp_step
  refine hp_mono (hp_for (fun _ p L => p.1.riders = [] ∧ p.2.1 = d₁ ∧ ∃ ν g', let b : Spot' := ⟨p.2.2, L, ν⟩
    a.Far b ∧ b.Stands g' r ∧ b.Idle g' ∧ b.Pages g' p.1) ⟨h.riders, rfl, ν₁, g, k₁.far, s₁, ⟨same.2.2.2.1 ▸ fun Y m =>
        (h.idle.syndromes Y m).imp_left (·.on k₁),
      fun j y m => let ⟨t, v, e⟩ := mem_map.1 (of_decide_eq_true (rows j y m))
        (mem_append.1 v).imp (fun v => let ⟨x, v, z⟩ := mem_map.1 v; e ▸ z ▸ (h.pages.rooted x v).1) (⟨t, ·, e⟩),
      same.2.2.1 ▸ fun y m => (h.idle.copies y m).on k₁ same.2.1 same.2.2.2.2.1,
      by simp [Stages.V.Riding, none], by simp [none]⟩, h.pages.far h.stands.1.base k₁.far le_rfl⟩ ?_) ?_
  · rintro _ _ _ ⟨s, d₁, w⟩ L - ⟨none, rfl, ν, g, far, st, idle, pages⟩
    refine hp_bind (hp_get (hp_ite (fun _ => hp_then (hp_beginAdvised st idle pages nofun nofun) ?_) fun _ => hp_pure ⟨rfl,
        none, rfl, ν, g, far, st, idle, pages⟩))
    rintro x ⟨_, d₂, w⟩ L ⟨_, _, _, _, rfl, (rfl : d₂ = d₁), k, st, begun, last, pages, -⟩; replace far := far.trans k.far
    have low n m := h.under (h.weights n (com ▸ m))
    refine hp_bind (hp_then (hp_endAdvised st.1 (by simpa [show s.riders = [] from none, riding] using st.2) begun last pages
      (far.supplied (by rw [Supplied, com]; exact h.supplied) low) (fun n m => (low n m).trans_le far.count) nofun ⟨[], by simp
          [show s.riders = [] from none]⟩) ?_)
    rintro _ ⟨_, d₃, w⟩ L ⟨_, _, _, ν, g, rfl, (rfl : d₃ = d₂), k, -, -, st, idle, pages, -⟩
    exact hp_pure (hp_pure ⟨rfl, rfl, rfl, ν, g, far.trans k, st, idle, pages⟩)
  rintro _ ⟨s, d₁, S, B, q, i, o, z⟩ L ⟨-, rfl, ν, g, far, st, idle, -⟩; hp_step
  exact ⟨ν, g, _, far, st, idle, zero⟩
theorem Poised.ending (h : Poised A lo named s d a g) : hp A closeLarge.V (d, a.w) a.L fun _ p L => hp A (advisedRiders.V.run'
    s) p L fun _ p L =>
    hp A (StateT.lift (endStages.V (pure ()))) p L fun _ p L => ∃ ν g', let b : Spot' := ⟨p.2, L, ν⟩
      a.Far b ∧ (Stages.empty.V p.2.1 → b.Steady g' ∧ (Descent.empty.V p.1 → b.Claim 0)) := by
  let _ := A.judge; refine hp_mono h.last fun _ _ _ u => hp_mono u ?_
  rintro _ ⟨d, w⟩ _ ⟨_, _, _, far, st, idle, zero⟩; refine hp_lift (hp_mono (hp_endStages st idle) ?_)
  rintro _ _ _ ⟨ν, g, k, e⟩
  exact ⟨ν, g, far.trans k.far, fun S => ⟨(e S).1.1, fun z =>
      by simpa only [(e S).2, zero z, Pi.zero_apply, add_zero] using! (e S).1.2⟩⟩
end Readable.Direct
