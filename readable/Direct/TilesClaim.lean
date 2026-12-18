-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims on tensors in tiles, and on rows of tiles. -/
import Direct.TilesWeighed
import Direct.DescentHandMath
import Direct.BatchDraw
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable
open Direct List TermOf Tiled
local notation "F" => Direct.F
variable [Setting] {T : Tree} {s : Tiled} {u : Values} {θ : Tabs F} {η : Axis → ℕ} {t x : TermV} {A : Axes} {k one : FactorV} {R : List FactorV}
local notation "c" => cardCount
theorem speltBy_flat (n : A.Nodup) (lt : ∀ v ∈ A, η v < v.size) : ∀ v ∈ A, speltBy A (flat.V A (A.map η)) v = η v := by
  induction A with
  | nil => nofun
  | cons a A ih =>
    obtain ⟨k, n⟩ := nodup_cons.1 n; replace lt v m := lt v (mem_cons_of_mem _ m)
    have := cut_up (a := η a) (flat_lt lt []); rw [append_nil] at this
    rw [map_cons, flat_cons (by simp), speltBy, this.1, this.2]
    exact forall_mem_cons.2 ⟨Function.update_self .., fun v m => (Function.update_of_ne (by rintro rfl; exact k m) ..).trans (ih n lt v m)⟩
theorem Tree.Fine.like (h : T.Fine) {part p q} (a : p ∈ T.pieces part) (b : q ∈ T.pieces part) : p.1 = { q.1 with scale := p.1.scale } :=
  h.same p (mem_filter.1 a).1 q (mem_filter.1 b).1 ((of_decide_eq_true (mem_filter.1 a).2).trans (of_decide_eq_true (mem_filter.1 b).2).symm)
theorem Tree.Fine.tensor_at (h : T.Fine) {part q} (m : q ∈ T.pieces part) (n : (bare q.1.axes).Nodup) (lt : ∀ v ∈ bare q.1.axes, η v < v.size) :
    T.tensor u [part, flat.V (bare q.1.axes) ((bare q.1.axes).map η)] = T.entry u part η := congrArg List.sum <| map_congr_left fun p a => by
  have e {p} (a : p ∈ T.pieces part) : p.1.axes = q.1.axes := by rw [h.like a m]
  simp only [getElem!_cons_zero, getElem!_cons_succ, e (head!_mem_self (ne_nil_of_mem m)),
    (h.each p (mem_filter.1 a).1).1.reads (by rw [e a]; exact speltBy_flat n lt : ∀ v ∈ _, speltBy (bare q.1.axes) _ v = η v)]
theorem Tree.Fine.cards (h : T.Fine) {y} (m : y ∈ T.areas) : 2 ^ log2 c = c := by
  obtain ⟨n, -, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ (h.fits.1 y m).2); rw [show c = _ from e, log2_power]
/-- A public factor on these axes. -/
def FactorOn (f : FactorV) (A : Axes) (e : Values) : Prop := f.2 = bare A ∧ Goods [f] ∧ AllShown [f] ∧ ∀ θ, f.1.val θ = e
theorem makes_factor {e} : Makes (knownOn.V (bare A) e "public" >>= fun y => pure (y, bare A)) (FactorOn · A e) := (makes_known unmasked_bare).bind
  fun _ ⟨g, a, k, _, _, _, v⟩ => .pure ⟨rfl, goods_iff.2 (forall_mem_singleton.2 ⟨g, by rw [a], unmasked_bare⟩), forall_mem_singleton.2 (.inl ⟨_, k⟩), v⟩
theorem FactorOn.prod {e} (h : FactorOn k A e) : prodVal θ (R ++ [k]) η = e ((bare A).map η) * prodVal θ R η := by
  rw [prodVal_append, mul_comm, prodVal_eq (fs := [k])]; simp [h.1, h.2.2.2]
theorem vars_snoc {v d} : v ∈ vars.V (⟨d, t.factors ++ [k]⟩ : TermV) ↔ v ∈ vars.V t ∨ v ∈ k.2 := by simp [mem_varsV, or_and_right, exists_or, -Prod.exists]
theorem FactorOn.val {e free} (h : FactorOn k A e) (sub : bare A ⊆ free) : val θ free ⟨t.coef, t.factors ++ [k]⟩ η = e ((bare A).map η) * t.val θ free η :=
  val_gated (g := fun η => e ((bare A).map η)) rfl (fun _ => h.prod) (fun _ _ z => congrArg e (map_congr_left fun v m => z v (sub m)))
    fun v n => vars_snoc.trans (or_iff_left fun m => n (sub (h.1 ▸ m)))
/-- The factor that picks the card. -/
def OnCard (s : Tiled) (R : List FactorV) (k : FactorV) : Prop := s.shared.elim
  (FactorOn k [s.cardAxis c] fun i => if s.byCard then 1 else if i.head! = 0 then 1 else 0) fun q => if q.1 ∉ variablesOf.V R then FactorOn k [] 1
  else FactorOn k [q.1, s.cardAxis c, q.2] fun i => if i[0]! = q.2.size * i[1]! + i[2]! then 1 else 0
theorem OnCard.good (h : OnCard s R k) : Goods [k] ∧ AllShown [k] := by
  unfold OnCard at h; revert h; cases s.shared <;> simp only [Option.elim] <;> (try split) <;> exact fun h => ⟨h.2.1, h.2.2.1⟩
theorem OnCard.val (h : s.Apart c) (on : OnCard s R k) (good : t.Good) (r : InRange η) (fresh : ∀ v ∈ s.news c, v ∉ variablesOf.V R) :
    let U := s.axes.take s.line ++ (s.axes.drop s.line).filter (·.size = 1) ++ s.above
    (∀ v, v ∈ vars.V t ↔ v ∈ variablesOf.V R ∨ v ∈ bare (U.filter (·.masks ≠ []))) →
    val θ (bare (s.cardAxis c :: s.places.reverse)) ⟨t.coef, t.factors ++ [k]⟩ (s.up c η) = t.val θ (bare U) (s.up c η) := by
  intro U has; have r' := h.range_up r
  have sub {v} (m : v ∈ U) : v ∈ s.axes ∨ v ∈ s.above := (mem_append.1 m).imp_left fun m =>
    (mem_append.1 m).elim mem_of_mem_take fun m => mem_of_mem_drop (mem_filter.1 m).1
  have old v (m : v ∈ vars.V t) : ¬(v = Model.axis "its card" c ∨ ∃ q ∈ s.shared, v = q.2) := fun n => ((has v).1 m).elim
    (fresh v (by obtain rfl | ⟨q, e, rfl⟩ := n <;> simp_all [news])) fun m => by
      obtain ⟨a, m, e⟩ := mem_map.1 m; exact (sub (mem_filter.1 m).1).elim ((h.news_out n).1 <| e ▸ mem_bare ·) ((h.news_out n).2 <| e ▸ mem_bare ·)
  have free v (m : v ∈ vars.V t) (ne : v.size ≠ 1) : v ∈ bare (s.cardAxis c :: s.places.reverse) ↔ v ∈ bare U ∧ ∀ q ∈ s.shared, v ≠ q.1 := by
    rw [h.free_iff (by have := (good.pos v m).1; omega) (old v m), bare_append, bare_append, mem_append, mem_append, or_iff_left (b := _ ∈ bare (filter _ _)) fun m => ?_]
    obtain ⟨a, m, e⟩ := mem_map.1 m; exact ne (e ▸ of_decide_eq_true (mem_filter.1 m).2)
  have card : s.up c η (s.cardAxis c) = s.card η := Function.update_self ..
  unfold OnCard at on
  obtain e | ⟨⟨a, q⟩, e⟩ := s.shared.eq_none_or_eq_some <;> simp only [e, Option.elim] at on free
  · rw [on.val (free := bare (_ :: _)) (cons_subset_cons _ (nil_subset _)), val_free_congr r' fun v m n => (free v m n).trans (and_iff_left nofun)]
    refine (congrArg (· * _) ?_).trans (one_mul _)
    split; exacts [rfl, if_pos ((congrArg _ card_bare).trans (card.trans (by simp [Tiled.card, *])))]
  obtain ⟨x, y, size, a', q', m, -, b⟩ := h.run (η := η) e
  have m' : a ∈ bare (s.axes.take s.line) := ((filter_sublist.trans (drop_sublist ..)).map _).subset m
  have m'' : a ∈ bare s.axes := ((take_sublist ..).map _).subset m'
  split at on <;> rename_i z
  · rw [on.val (nil_subset _), Pi.one_apply, one_mul]
    refine val_free_congr r' fun v n i => (free v n i).trans (and_iff_left ?_)
    rintro _ ⟨⟩ rfl; obtain ⟨w, i, j⟩ := mem_map.1 (((has _).1 n).resolve_left z); obtain ⟨i, l⟩ := mem_filter.1 i
    refine (sub i).elim (fun i => of_decide_eq_true l ?_) fun i => h.row_out m (j ▸ mem_bare i)
    rw [inj_on_of_nodup_map (nodup_append.1 h.nodup).2.1 i (all_sub.subset (by simp [(h.shared _ e).2.1] : v ∈ _)) (j.trans a'.symm), ← a']
  have av := (has a).2 (.inl (not_not.1 z)); have aU : a ∈ bare U := by simp only [U, bare_append, mem_append, m', true_or]
  have its : s.cardAxis c = Model.axis "its card" c := if_neg (by simp [b])
  have k' : bare [a, s.cardAxis c, q] = [a, s.cardAxis c, q] := by rw [its]; exact congrArg₂ (· :: _ :: [·]) a' q'
  have out {v} (n : v = Model.axis "its card" c ∨ ∃ q ∈ s.shared, v = q.2) {ξ ζ : Axis → ℕ} (i : ∀ v ∉ [a], ξ v = s.up c η v)
      (j : ∀ v ∉ (vars.V t).removeAll (bare U), ζ v = ξ v) : ζ v = s.up c η v :=
    (j v fun m => old v (mem_remove.1 m).1 n).trans (i v fun m => old v (mem_singleton.1 m ▸ av) n)
  rw [val_eq_sumOn (A := [a] ++ (vars.V t).removeAll (bare U)) r' ((nodup_cons.2 ⟨fun m => (mem_remove.1 m).2 aU, nodup_others⟩).filter _) fun v n => ?_,
    sumOn_append, sumOn_congr' (g := fun ξ => ind (∀ v ∈ [a], ξ v = s.up c η v) * t.val θ (bare U) ξ) fun ξ _ i => ?_,
    sumOn_ind (nodup_singleton _) (forall_mem_singleton.2 (r' a (good.pos a av).1))]
  · simp only [ite_self]
  · rw [val_eq, ← sumOn_smul]; refine sumOn_congr' fun ζ _ j => ?_
    rw [on.prod, k', mul_left_comm, forall_mem_singleton, h.up_of m'']
    simp only [map, getElem!_cons_zero, getElem!_cons_succ, out (.inl its) i j, out (.inr ⟨_, e, rfl⟩) i j, card, x, y, Nat.div_add_mod,
      j a fun m => (mem_remove.1 m).2 aU]
    congr
  rw [vars_snoc, on.1, k', singleton_append, mem_cons, mem_remove]
  by_cases f : v ∈ vars.V t; · rw [free v f n]; by_cases g : v = a <;> simp [f, g, av]
  refine iff_of_false (by rintro (rfl | ⟨i, -⟩) <;> contradiction) fun ⟨i, j⟩ => j ?_
  obtain rfl | rfl | rfl : v = a ∨ v = s.cardAxis c ∨ v = q := by simpa [f] using i
  exacts [(f av).elim, card_bare ▸ mem_cons_self, mem_cons_of_mem _ (h.mem_places.2 ⟨.inl ((h.mem_rows e).2 (.inl rfl)),
    by have := Nat.pos_of_mul_pos_left (size ▸ (good.pos a av).1); omega⟩)]
def Tree.made (T : Tree) (s : Tiled) (first : TermV) (second : List (ℕ × TermV)) (more : List FactorV) : TileClaim.V :=
  let places := s.cardAxis c :: s.places.reverse; let second := second.map fun x => (x.1, weighedOn.V ⟨x.2.coef, x.2.factors ++ more⟩ places true)
  ⟨T.tiles, weighedOn.V first (s.front ++ s.columns) s.byCard, second, [], s.byCard, (s.above.map fun x => second.head!.2.known.head!.1.idxOf (places.idxOf x)).zip
    ((stacked (s.above.map (2 ^ log2 ·.size)) 9).map fun d => (d.first, d.size))⟩
section
variable {second : List (ℕ × TermV)} (h : s.Headed c) (on : OnCard s R k) (unit : FactorOn one s.above 1)
  (same : ∀ q ∈ second, ∀ p ∈ second, ∀ v, v ∈ vars.V q.2 ↔ v ∈ vars.V p.2)
include h on unit same
theorem made_front {q} (m : q ∈ (T.made s t second [k, one]).places) (l) : (s.byCard → (q.2.front l).head! = l[0]!) ∧
    (T.made s t second [k, one]).above.map (fun a => ((q.2.front l)[a.1]!, a.2.2)) =
      s.above.map fun a => (l[(s.cardAxis c :: s.places.reverse).idxOf a]!, 2 ^ log2 a.size) := by
  obtain ⟨p, i, rfl⟩ := mem_map.1 m
  obtain _ | ⟨p₀, second⟩ := second; · cases i
  refine ⟨fun b => front_head (mem_varsV.2 ⟨k, by simp, ?_⟩) l, ?_⟩
  · obtain e | ⟨q, e⟩ := s.shared.eq_none_or_eq_some; swap; · simp [(h.shared q e).1] at b
    rw [OnCard, e] at on; exact on.1 ▸ mem_cons_self
  refine ext_getElem (by simp [Tree.made, stacked]) fun _ _ lt => ?_
  simp only [Tree.made, map_cons, head!_cons, weighed_known, getElem_map, getElem_zip, stacked, getElem_mapIdx]
  generalize_proofs
  rw [ownAxes_congr (u := ⟨p.2.coef, p.2.factors ++ [k, one]⟩) fun v => by
      simpa only [mem_varsV, mem_append, or_and_right, exists_or] using or_congr_left (same _ (.head _) p i v),
    front_at (mem_cons_of_mem _ (h.above (getElem_mem _))) (mem_varsV.2 ⟨one, by simp, unit.1 ▸ mem_bare (getElem_mem _)⟩)]
theorem made_fits (pow : 2 ^ log2 c = c) (each : ∀ q ∈ second, ∃ y ∈ T.areas, (s.bits, q.1) ∈ y.tensors) : (T.made s t second [k, one]).Fits := by
  have size : [s.cardAxis c].map (2 ^ log2 ·.size) = [c] := by simp [h.card_size, pow]
  refine ⟨⟨s.above.map (log2 ·.size), (h.bits ▸ weighed_cubic ?_ :), (map_snd_zip (by simp [stacked])).trans (by rw [map_map]; rfl)⟩,
    forall_mem_map.2 fun q m => (each q m).imp fun y e => ⟨e.1, _, e.2, ?_⟩, nofun, fun q m => ?_⟩
  · refine .trans (b := (bare s.front).map (2 ^ log2 ·.size)) (by simp [bare]) ?_; rw [h.front_eq]; cases s.byCard; exacts [rfl, size]
  · simpa only [Tiled.bits, bitsOfAxes, map_reverse, sum_reverse, singleton_append] using weighed_cubic (A := s.places.reverse) (b := true) size
  replace m : q ∈ (T.made s t second [k, one]).places := by simpa [Tree.made] using m
  have f := made_front h on unit same m
  obtain ⟨p, -, rfl⟩ := mem_map.1 m
  refine ⟨nofun, fun l box => ?_⟩; rw [weighed_sizes] at box
  refine ⟨fun b => ?_, fun a m => ?_⟩
  · rw [(f l).1 b]; obtain _ | ⟨a, -⟩ := box; exact a.trans_eq (cons.inj size).1
  obtain ⟨v, m, e⟩ := mem_map.1 ((f l).2 ▸ mem_map_of_mem m); obtain ⟨a, b⟩ := Prod.mk.inj e
  have lt := idxOf_lt_length_iff.2 (mem_cons_of_mem (s.cardAxis c) (h.above m)); have len := box.length_eq.trans (length_map _)
  have := (forall₂_iff_get.1 box).2 _ (len ▸ lt) (by rwa [length_map])
  rwa [get_eq_getElem, get_eq_getElem, getElem_map, getElem_idxOf, ← getElem!_pos, a, b] at this
end
theorem made_worth {second L} (h : s.Apart c) (on : OnCard s R k) (unit : FactorOn one s.above 1) (cards : 0 < c) (fit : Fitted s.axes) {p}
    (pad : FactorOn p [s.pad] fun i => if i.head! = 0 then 1 else 0) (good : Goods (L ++ R)) (shown : AllShown (L ++ R))
    (fresh : ∀ v ∈ s.news c, v ∉ variablesOf.V L ∧ v ∉ variablesOf.V R) (first : Again (under.V ⟨1, p :: L⟩ s.long) t)
    (apart : ∀ v, 1 < v.size → v ∈ bare (s.axes.take s.line) ++ variablesOf.V R → v ∉ bare (s.axes.drop s.line) ++ variablesOf.V L)
    (each : ∀ q ∈ second, (q.2.coef.den : F) ≠ 0 ∧
      Again (under.V ⟨q.2.coef, R⟩ (s.axes.take s.line ++ (s.axes.drop s.line).filter (·.size = 1) ++ s.above)) q.2) :
    (T.made s t second [k, one]).worth u = sumOn (bare s.axes) (fun η => val θ (bare (s.axes.take s.line)) ⟨1, R⟩ η * val θ (bare (s.axes.drop s.line)) ⟨1, L⟩ η *
      ind (Alive s.axes η) * (second.map fun q => (q.2.coef : F) * T.tiles.tile u q.1 (s.card η) (s.place η) (s.word η)).sum) 0 := by
  obtain ⟨gL, gR⟩ := goods_append.1 good; obtain ⟨sL, sR⟩ := forall_mem_append.1 shown
  have many {fs v} (g : Goods fs) (m : v ∈ variablesOf.V fs) (n : v.size ≠ 1) : 1 < v.size := by have := (Good.pos g v m).1; omega
  have long {v} (m : v ∈ bare s.long) : v ∈ bare (s.axes.drop s.line) := (filter_sublist.map _).subset m
  have cols {v} : v ∈ bare (s.front ++ s.columns) ↔ v ∈ bare s.front ∨ v = s.pad ∨ v ∈ bare s.long := by
    rw [h.columns_perm.mem_iff, bare_append, mem_append]; exact or_congr_right mem_cons
  generalize hU : _ ++ _ ++ s.above = U at each
  have fine : Fitted U ∧ ∀ v ∈ U, 0 < v.size := by
    have sub : s.axes.take s.line ++ (s.axes.drop s.line).filter (·.size = 1) ⊆ s.axes :=
      append_subset.2 ⟨take_subset .., (filter_sublist.trans (drop_sublist ..)).subset⟩
    exact hU ▸ ⟨fitted_append.2 ⟨fit.sub sub, h.fitted fit⟩, forall_mem_append.2 ⟨fun v m => h.pos v (sub m),
      fun v m => (h.mem_places.1 (mem_bare (h.above m))).2.le⟩⟩
  have g q m := (each q m).2.good (under_good (gR.sub (each q m).1 fun _ => id) fine.1 fine.2)
  have has q m v := (each q m).2.vars.trans (under_vars (v := v))
  have fr := @made_front _ T _ t _ _ _ _ h.toHeaded on unit fun q m p n v => (has q m v).trans (has p n v).symm
  have mem : s.cardAxis c ∈ bare (s.cardAxis c :: s.places.reverse) := card_bare ▸ mem_cons_self
  let G (q : ℕ × TermV) := val θ (bare (s.cardAxis c :: s.places.reverse)) ⟨q.2.coef, q.2.factors ++ [k]⟩
  refine (value_weighed (θ := θ) (first.good (under_good (goods_append.2 ⟨pad.2.1, gL⟩) (fit.sub long_sub.subset) fun v m => h.pos v (long_sub.subset m)))
    (first.shown (under_shown (forall_mem_append.2 ⟨pad.2.2.1, sL⟩))) (h.columns_perm.nodup_iff.2 h.nodup_columns) _).trans ?_
  simp only [← sum_map_mul_left, TileClaim.V.operand, TileClaim.V.later, show (T.made s t second [k, one]).rows = [] from rfl, map_nil, append_nil, map_map,
    sumOn_listSum, show (T.made s t second [k, one]).places = second.map _ from rfl, Function.comp_def]
  refine congrArg _ (map_congr_left fun q m => .trans (sumOn_congr .zero fun η r _ => ?_) ((h.sum_eq cards
    (f := fun η => ind (Alive s.long η) * val θ (bare s.long) ⟨1, L⟩ η) (g := G q) (T.tiles.tile u q.1) (fun η ξ e => by
      simp only [alive_congr e, reads_val η ξ fun v m => e v m.2]) (reads_val.mono fun _ => And.right) fun ξ r z b e => ?_).trans (sumOn_congr .zero fun η r _ => ?_)))
  · rw [first.val r, under_val fun v m => cols.2 (.inr (.inr m)), val_perm (perm_append_singleton p L).symm, pad.val (t := ⟨1, L⟩) (cons_subset.2 ⟨cols.2 (.inr (.inl rfl)), nil_subset _⟩),
      val_free_congr (t := ⟨1, L⟩) (B := bare s.long) r fun v m n => cols.trans ((or_iff_right fun i => apart v (many gL m n) (mem_append_left _ (((take_sublist ..).map _).subset i))
        (mem_append_right _ m)).trans (or_iff_right fun e => (fresh v (e ▸ mem_cons_self)).1 m)),
      value_weighed (θ := θ) (t := ⟨_, _ ++ [k, one]⟩) ((g q m).append (goods_append.2 ⟨on.good.1, unit.2.1⟩)) (forall_mem_append.2 ⟨(each q m).2.shown (under_shown sR),
        forall_mem_append.2 ⟨on.good.2, unit.2.2.1⟩⟩) h.apart, mul_left_comm]
    refine congrArg₂ (· * ·) (by congr) (congrArg (sumOn _ · 0) (funext fun ξ => congrArg₂ (· * ·) ?_ ?_))
    · rw [append_cons]; exact (unit.val (t := ⟨_, _⟩) fun v m => let ⟨a, m, e⟩ := mem_map.1 m; e ▸ mem_bare (mem_cons_of_mem _ (h.above m))).trans (one_mul _)
    obtain ⟨a, b⟩ := fr (mem_map_of_mem m) ((bare (s.cardAxis c :: s.places.reverse)).map ξ)
    have f := h.front_eq
    have n : (T.made s t second [k, one]).columns.number (T.made s t second [k, one]).byCard.toNat ((bare (s.front ++ s.columns)).map η) = bitIndex s.columns η :=
      (weighed_number _).trans (by rw [drop_left' (length_bare.symm.trans (by rw [f]; show _ = s.byCard.toNat; cases s.byCard <;> rfl))])
    have z : ((bare (s.cardAxis c :: s.places.reverse)).map ξ)[0]! = ξ (s.cardAxis c) := congrArg ξ card_bare
    rw [TileClaim.V.meets, b, n, Summand.V.byNumber, weighed_number, z, map_congr_left (g := fun a => (ξ a.bare, 2 ^ log2 a.size)) fun v m => by
      simp [bare, getElem?_idxOf (mem_cons_of_mem (s.cardAxis c) (h.above m)), -map_cons, -map_reverse], bitIndex_digits, ind]
    congr 3; refine propext (imp_congr_right fun y => ?_)
    rw [a y, z, bare_append, f, if_pos (show s.byCard = true from y)]; rfl
  · rw [OnCard, e] at on; unfold G at z; rw [on.val (free := bare (_ :: _)) (cons_subset_cons _ (nil_subset _)), if_neg (by simp [b])] at z
    exact (congrArg ξ card_bare).symm.trans (by_contra fun y => z (mul_eq_zero_of_left (if_neg y) _))
  have r' := h.range_up r; subst hU
  rw [show G q _ = _ from on.val h (g q m) r (fun v m => (fresh v m).2) (has q m), (each q m).2.val r', under_val fun _ => id, val_coef («c» := q.2.coef),
    ← h.alive r fit, ind_and, val_free_congr (t := ⟨1, R⟩) (B := bare (s.axes.take s.line)) r' fun v m n => ?_,
    reads_val (t := ⟨1, R⟩) (free := bare (s.axes.take s.line)) (s.up c η) η fun v m => h.up_of (((take_sublist ..).map _).subset m.2), val_free_congr (t := ⟨1, L⟩) (B := bare (s.axes.drop s.line)) r fun v m n => ⟨long, fun i => ?_⟩]
  · ring
  · obtain ⟨a, j, rfl⟩ := mem_map.1 i; exact mem_bare (mem_filter.2 ⟨j, decide_eq_true (many gL m n :)⟩)
  have out i := apart v (many gR m n) (mem_append_right _ m) (mem_append_left _ i)
  rw [bare_append, bare_append, mem_append, mem_append, or_iff_left fun i => (h.above_cases i).elim (out ∘ long) fun i => (fresh v (by simp [news, i])).2 m]
  exact or_iff_left fun i => out ((filter_sublist.map _).subset i)
theorem makes_all {α β} {l : List α} {f : α → Direct.V β} {Q} (h : ∀ a ∈ l, Makes (f a) (Q a)) : Makes (l.mapM f) (Forall₂ Q l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih => rw [mapM_cons]; exact (h a (.head _)).bind fun _ x => (ih fun a m => h a (.tail _ m)).bind fun _ y => .pure (.cons x y)
theorem partner {α β} {Q : α → β → Prop} {l m b} (h : Forall₂ Q l m) (k : b ∈ m) : ∃ a ∈ l, Q a b := by
  induction h with
  | nil => cases k
  | cons q _ ih => obtain rfl | k := mem_cons.1 k; exacts [⟨_, by simp, q⟩, (ih k).imp fun _ => .imp_left (mem_cons_of_mem _)]
theorem makes_claimOn (h : T.Fine) : Makes (Tree.claimOn.V T x) fun y => y.place = T.tiles ∧ y.Fits ∧ (x.Good → x.factors.head!.2.Nodup →
    ∀ θ u, (∀ n part rows line, x.factors.head!.1.kind = .weight n part rows line → θ n = T.tensor u) → y.worth u = x.val θ [] 0) := by
  unfold Tree.claimOn.V
  obtain ⟨d, _ | ⟨⟨w, vs⟩, fs⟩⟩ := x; · exact .fail
  simp only [head!_cons, splitAt_eq, tail_cons]; cases e : w.kind <;> try exact .fail
  rename_i n part _ _
  have sub : ∀ f ∈ (weights.V ⟨d, (w, vs) :: fs⟩).flatten, f ∈ (w, vs) :: fs := fun f m => let ⟨_, k, m⟩ := mem_flatten.1 m; (mem_filter.1 (mem_grouped k m)).1
  generalize hQ : (fun y : TileClaim.V => _ ∧ _) = Q
  simp only [pure_bind]; rw [show filter _ _ = T.pieces part from rfl]
  generalize hs : (T.pieces part).head!.1 = s, hp : Prod.map _ _ _ = LR
  replace sub : LR.1 ++ LR.2 ⊆ (w, vs) :: fs := by
    rw [← hp, partition_eq_filter_filter]; exact append_subset.2 ⟨fun f m => sub f (filter_sublist.flatten.subset m), fun f m => sub f (filter_sublist.flatten.subset m)⟩
  obtain ⟨L, R⟩ := LR; clear hp
  refine Makes.require.bind fun _ ok => makes_evaluable.bind fun _ shown => makes_factor.bind fun p pad => makes_again'.bind fun t first =>
    (makes_all (Q := fun q y => y.1 = q.2 ∧ OnceMore (under.V ⟨d * q.1.scale, R⟩ _) y.2) fun q _ => makes_again'.bind fun y a => .pure ⟨rfl, a⟩).bind fun second all => ?_
  obtain ⟨ne, rfl, axes, head, apart, fresh, split⟩ := of_decide_eq_true ok
  have m : (T.pieces part).head! ∈ T.pieces part := head!_mem_self (by simpa using ne)
  have like q (k : q ∈ T.pieces part) := hs ▸ h.like k m
  obtain ⟨fine, _, area, -⟩ := hs ▸ h.each _ (mem_filter.1 m).1
  have of q (k : q ∈ second) : ∃ p ∈ T.pieces part, _ := partner all k
  suffices ∀ k, OnCard s R k → Makes ((knownOn.V (bare s.above) 1 "public" >>= fun y => pure (y, bare s.above)) >>= fun one =>
      pure (T.made s t second [k, one])) Q by
    unfold OnCard at this; revert this; cases s.shared <;> simp only [Option.elim] <;> (try split) <;> exact makes_factor.bind
  subst hQ; refine fun k on => makes_factor.bind fun one unit => .pure ⟨rfl, made_fits ⟨fine, head⟩ on unit (fun q a p b v => ?_) (h.cards area) fun q a => ?_,
    fun g nodup θ u is => ?_⟩
  · obtain ⟨_, -, -, a, -⟩ := of q a; obtain ⟨_, -, -, b, -⟩ := of p b; rw [a, b, under_vars, under_vars]; rfl
  · obtain ⟨p, a, b, -⟩ := of q a; have := (h.each p (mem_filter.1 a).1).2; rwa [like p a, ← b] at this
  have W := (g.atoms _ mem_cons_self).fine; have good : Goods (L ++ R) := g.sub (by simp) sub
  have ax : bare s.axes = w.axes := axes ▸ bare_masked.trans (Unmasked.bare fun v m => (W.axes v m).2)
  obtain ⟨n₁, -, fresh⟩ := nodup_append.1 fresh
  replace fresh v m f (k : f ∈ (w, w.axes) :: fs) (i : v ∈ f.2) := fresh v m v (mem_varsV.2 ⟨f, k, i⟩) rfl
  have A : s.Apart c := ⟨⟨fine, head⟩, apart, nodup_append.2 ⟨n₁, ax ▸ nodup, by rintro v m _ k rfl; exact fresh v m _ (.head _) (ax ▸ k)⟩,
    fun v m => (W.axes v.bare (ax ▸ mem_bare m)).1⟩
  have fit : Fitted s.axes := axes ▸ W.masks
  have den (p : Tiled × ℕ) : ((d * p.1.scale).den : F) ≠ 0 := den_times_ne g.coef (by simp)
  have sub' : s.axes.take s.line ++ (s.axes.drop s.line).filter (·.size = 1) ⊆ s.axes :=
    append_subset.2 ⟨take_subset .., (filter_sublist.trans (drop_sublist ..)).subset⟩
  replace all := all.imp fun p q a => a.imp_right fun a => a.2 (under_good ((goods_append.1 good).2.sub (den p) fun _ => id) (fitted_append.2 ⟨fit.sub sub', fine.fitted fit⟩)
    (forall_mem_append.2 ⟨fun v m => A.pos v (sub' m), fun v m => (A.mem_places.1 (mem_bare (fine.above m))).2.le⟩))
  refine (made_worth (θ := θ) A on unit (h.cards area ▸ Nat.two_pow_pos _) fit pad good shown (fun v m => by
    constructor <;> exact fun k => let ⟨f, a, b⟩ := mem_variablesOf.1 k; fresh v m f (sub (by simp [a])) b)
    (first.2 (under_good (goods_append.2 ⟨pad.2.1, (goods_append.1 good).1⟩) (fit.sub long_sub.subset) fun v m => A.pos v (long_sub.subset m)))
    (fun v lt => (pairwise_pair.1 (splits_apart split)) v lt nofun) fun q a => let ⟨p, _, _, a⟩ := partner all a; a.coef ▸ ⟨den p, a⟩).trans ?_
  have whole : bare (s.axes.take s.line) ++ bare (s.axes.drop s.line) = bare s.axes := by rw [← bare_append, take_append_drop]
  rw [head_val nodup, ax]; refine sumOn_congr .zero fun η r _ => ?_
  rw [val_coef («c» := d), parted_val (vs := w.axes) (g.sub (by simp) (subset_cons_self ..)) (by simp [goods_append.1 good]) (by simp [whole, ax]) split r]
  simp only [map_cons, map_nil, prod_cons, prod_nil]
  rw [atom_val_eq, e, Kind.V.val, is _ _ _ _ rfl, show masked w.axes w.masks = s.axes from axes.symm, ← ax, opened_true (by trivial),
    (hs ▸ h.tensor_at m :) (ax ▸ nodup) fun v => A.lt r, Tree.entry, map_congr_left (l := T.pieces part) (g := fun p => (p.1.scale : F) *
      T.tiles.tile u p.2 (s.card η) (s.place η) (s.word η)) fun q k => by rw [like q k]; rfl,
    sum_related all (f := fun p => d * (p.1.scale * T.tiles.tile u p.2 (s.card η) (s.place η) (s.word η))) fun p q a => by
      rw [a.1, a.2.coef, ← mul_assoc]; exact congrArg (· * _) ((Rat.cast_mul_of_ne_zero g.coef (by simp)).trans (by simp)), sum_map_mul_left]
  ring
variable {o : Oracles.V} {st : State}
theorem exact_addTile [Judge] {m : Direct.V TileClaim.V} {P : TileClaim.V → Prop} (h : Makes m fun y => y.place.1 = 0 ∧ y.Fits ∧ P y) :
    ∀ [Decoding] μ₀, o.Fine μ₀ st → wp (StateT.lift m >>= TileClaim.add.V) (o, st) fun _ p => ∃ y n, P y ∧
      p = ({ o with tileClaims := y :: o.tileClaims }, { st with count := n }) ∧ ∀ [Decoding] μ, o.Fine μ st → o.Later μ st μ p.1 p.2 ∧ p.1.Fine μ p.2 ∧
      ∀ r, (p.1.Holds μ p.2 r ↔ o.Holds μ st (r + y.worth (stackRows o.stack[0]!))) := fun _ _ =>
  wp_bind (wp_lift ((h _).wp fun y n le ⟨a, b, d⟩ => wp_modifyGet ⟨y, n, d, rfl, fun μ fine => have g := fine.state.1.more le; have f := (fine_gains fine g).1
    ⟨later_of (g.toKeeps μ), { f with claims := ⟨f.claims.1, forall_mem_cons.2 ⟨b, f.claims.2⟩⟩ }, fun r => .trans (b := o.Holds μ _ (r + y.worth (stackRows o.stack[0]!))) (and_congr (Eq.congr_left (by
      simp only [Oracles.V.worth, map_cons, sum_cons, a]; ring)) ⟨fun h => { h with }, fun h => { h with }⟩) ((holds_gains fine g).trans (by simp))⟩⟩))
/-- **A claim on a tensor in tiles.** -/
theorem exact_claim [Judge] (h : T.Fine) (g : x.Good) (n : x.factors.head!.2.Nodup) :
    Exact (Tree.claim.V T x) o st (fun _ => x.val (fun _ => T.tensor (stackRows o.stack[0]!)) [] 0) (fun _ _ => 0) fun _ o' s' =>
      (o' = { o with tileClaims := o'.tileClaims } ∧ s'.pending = st.pending) ∧ ∀ θ u, (∀ n part rows line,
        x.factors.head!.1.kind = .weight n part rows line → θ n = T.tensor u) → x.val θ [] 0 = x.val (fun _ => T.tensor u) [] 0 := fun μ₀ f₀ =>
  wp_mono (exact_addTile ((makes_claimOn h).mono fun _ => .imp_left (· ▸ rfl)) μ₀ f₀) fun _ _ ⟨_, _, p, e, q⟩ _ μ f => have v u := p g n _ u fun _ _ _ _ _ => rfl
    ⟨(q μ f).1, (q μ f).2.1, ⟨e ▸ ⟨rfl, rfl⟩, fun θ u is => (p g n θ u is).symm.trans (v u)⟩, fun r => by rw [add_zero, (q μ f).2.2, v]⟩
theorem spec_claim {μ} (h : T.Fine) (g : x.Good) (n : x.factors.head!.2.Nodup)
    (is : ∀ n part rows line, x.factors.head!.1.kind = .weight n part rows line → θ n = T.tensor (stackRows o.stack[0]!)) :
    Spec (Tree.claim.V T x) μ o st (x.val θ [] 0) 0 fun _ μ' o' _ => μ' = μ ∧ o' = { o with tileClaims := o'.tileClaims } := fun r f =>
  wp_mono (exact_addTile ((makes_claimOn h).mono fun _ => .imp_left (· ▸ rfl)) μ f) fun _ _ ⟨_, _, p, e, q⟩ =>
    ⟨μ, (q μ f).1, (q μ f).2.1, e ▸ ⟨rfl, rfl⟩, fun k => ⟨p g n θ _ is ▸ ((q μ f).2.2 r).1 (add_zero r ▸ k), trivial⟩⟩
/-- Any claim keeps the state in order. -/
theorem wild_claim {μ} (h : T.Fine) (f : o.Fine μ st) : wp (Tree.claim.V T x) (o, st) fun _ p =>
    o.Later μ st μ p.1 p.2 ∧ p.1.Fine μ p.2 ∧ p.1 = { o with tileClaims := p.1.tileClaims } :=
  wp_mono (exact_addTile ((makes_claimOn h).mono fun _ => .imp_left (· ▸ rfl)) μ f) fun _ _ ⟨_, _, _, e, q⟩ => ⟨(q μ f).1, (q μ f).2.1, e ▸ rfl⟩
open Finset in
/-- **A claim on rows of tiles.** -/
theorem exact_claimRows [Judge] {y : Area} {first rows} {a low word : ArrV} (h : T.Fine) (m : y ∈ T.areas) (room : first + rows ≤ y.rows)
    (ha : a.shape = [c, rows, y.places / 2 ^ y.tile]) (hl : low.shape = [2 ^ y.tile]) (hw : word.shape = [512]) :
    Exact (Tree.claimRows.V T y first a low word) o st (fun _ => ∑ card ∈ range c, ∑ row ∈ range rows, ∑ k ∈ range (y.places / 2 ^ y.tile),
      ∑ j ∈ range (2 ^ y.tile), ∑ e ∈ range 512, a [card, row, k] * low [j] * word [e] *
        T.tiles.cell (stackRows o.stack[0]!) card (y.first + first + row) (2 ^ y.tile * k + j) e) (fun _ _ => 0)
      fun _ o' s' => s' = st ∧ o' = { o with tileClaims := o'.tileClaims } := by
  have f := (h.fits.1 y m).1
  intro _ _ _; refine wp_bind (wp_lift (wp_pure (wp_modifyGet fun μ fine => ?_)))
  simp only [ha, Arr.size.V, hl, getElem!_cons_succ, getElem!_cons_zero, List.prod_singleton]
  generalize hx : TileClaim.V.mk .. = z
  have size : Arr.size.V word = 512 := by simp [Arr.size.V, hw]
  refine ⟨later_of .refl, { fine with claims := ⟨fine.claims.1, List.forall_mem_cons.2 ⟨hx ▸ ⟨⟨[], ⟨[9, 0], rfl, rfl, rfl, rfl, 0, by
    simp only [overColumns.V, size]; rfl⟩, rfl⟩, nofun, forall_mem_singleton.2 ⟨y, m, rows, le_trans (by dsimp only; omega) f.room, .inr ⟨_, _,
      (Nat.div_mul_cancel f.tile).symm, rfl, rfl, rfl, _, stacked_cons ..⟩⟩, forall_mem_singleton.2 ⟨nofun, fun l box => ⟨fun _ => ?_, nofun⟩⟩⟩,
    fine.claims.2⟩⟩ }, ⟨trivial, trivial⟩, fun r => and_congr (Eq.congr_left ?_) ⟨fun h => { h with }, fun h => { h with }⟩⟩
  · obtain _ | ⟨a, -⟩ := box; exact a
  generalize hv : (Finset.sum (Finset.range c) _ : F) = v
  suffices z.worth (stackRows o.stack[z.place.1]!) = v by simp only [Oracles.V.worth, List.map_cons, List.sum_cons, this]; ring
  subst hx hv
  refine value_columns.trans (sum_congr rfl fun card lt => ?_)
  have cut e (m : e ∈ Finset.range 512) : e / 512 = 0 ∧ e % 512 = e := by have := Finset.mem_range.1 m; omega
  simp only [sum_comm (t := Finset.range 512), size]; refine sum_congr rfl fun e m => ?_
  simp [TileClaim.V.operand, TileClaim.V.later, TileClaim.V.meets, Summand.V.value, Summand.V.number, Summand.V.front, Summand.V.byPlace, Area.summand.V,
    overColumns.V, stacked, digits.V, cut e m, sum_ite_irrel, Finset.mem_range.1 lt, mul_sum, mul_assoc, mul_left_comm (word [e])]
  rfl
end Readable
