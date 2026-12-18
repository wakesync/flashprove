-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The declarations ahead of the stages of long requests. -/
import Chain.Account
import Chain.Twins
import Chain.Values
import Floats.Billed
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Readable.Bfloat Readable.Chain Chain
variable [Setting] [Unclassed] [M : Far]
abbrev Chain.Step.V.own (x : Step.V) : List ℕ := (x.pairs.map (·.2.1.number)).toList
namespace Account
variable (X : Account)
/-- What the loop needs of a step. -/
structure Fit (x : Step.V) : Prop where
  (roots : X.Rooting x.toPlan) (said : ∀ o ∈ x.toPlan.outputs, SayableBy o)
  pairs : ∀ q ∈ x.pairs, q.2.1.Paired q.2.2 ∧ Region.reads.V q.2.1 ⊆ x.toPlan.stays ∧ blind.V X.all 8 q.2.2.terms ∧
    Tensor.reads.V q.2.2 ⊆ x.toPlan.stays ++ x.toPlan.loose ∧ ∀ Θ, X.imp Θ q.2.1.number = q.2.1.sums q.2.2 Θ
def Steps : (rooted loose : List ℕ) → List Step.V → Prop
  | _, _, [] => True
  | a, b, x :: later => (X.Staged x.own a b x.toPlan ∧ X.Fit x) ∧ Steps x.toPlan.stays x.toPlan.loose later
theorem Steps.each {X : Account} {rooted loose l} (h : X.Steps rooted loose l) : ∀ x ∈ l, (∃ a b, X.Staged x.own a b x.toPlan) ∧ X.Fit x := by
  induction l generalizing rooted loose with
  | nil => exact forall_mem_nil _
  | cons x l ih => exact forall_mem_cons.2 ⟨h.1.imp_left (⟨_, _, ·⟩), ih h.2⟩
theorem Steps.stacked {X : Account} {a b l σ} (h : X.Steps a b l) : Steps { X with stack := σ } a b l := by
  induction l generalizing a b with
  | nil => trivial
  | cons x l ih => exact ⟨⟨{ h.1.1 with }, { h.1.2 with }⟩, ih h.2⟩
variable {X} (R : X.Ready) {i : ℕ} (n : i ∈ X.numbers)
include R n
theorem Ready.unnamed : ∀ w ∈ weightsOf X.named, w.1 ≠ i := fun w m e => (R.low i n).2 (by simpa [e] using ((R.ready 0 []).weights w m).1)
theorem Ready.exact_number {Ω Θ values} {r : Dy.Chain.Region.V} (e : X.imp (X.toBill.exact Ω) i = r.sums values Θ) :
    X.exact Ω i = (.lift <| r.sums values Θ ·) := R.up_ref ▸ up_sums (R.unnamed n) ((R.ref_number n).trans e)
end Account
omit M in
theorem Staged.narrow [Bfloat] {first all ys W N own integers rooted loose x} (h : Staged first all ys (W ++ N) integers rooted loose x)
    (sub : own.Sublist N) (whole : integers ⊆ W) (reads : ∀ i ∈ x.exact.flatMap Tensor.reads.V ++ x.sites.flatMap (·.reads), i ∈ N → i ∈ own)
    (apart : ∀ y ∈ all, y.id ∈ x.prescribed ++ x.loose → ∀ i ∈ y.reads, i ∉ N) : Staged first all ys (W ++ own) integers rooted loose x := by
  have k {i} (m : i ∈ x.here (W ++ N)) (u : i ∈ N → i ∈ own) : i ∈ x.here (W ++ own) := by
    simp only [Plan.V.here, Plan.V.left, mem_append] at m ⊢; tauto
  refine { h with
    nodup := h.nodup.sublist ((((sub.append_left _).append_right _).append_right _).append_left _), whole := subset_append_of_subset_left _ whole
    exact a m := (h.exact a m).imp_right fun s i u => k (s u) (reads i (mem_append_left _ (mem_flatMap_of_mem m u)))
    sites a m := (h.sites a m).imp_right fun s i u => k (s u) (reads i (mem_append_right _ (mem_flatMap_of_mem m u)))
    low i m := h.low i ((sub.append_left _).subset m), sums y m c i u := ?_ }
  have := h.sums y m c u; have := apart y m c i u; simp only [Plan.V.left, mem_cons, mem_append] at *; tauto
variable (kept : Shelves) (S : Sites.V) (r : Relation.V) (lo : ℕ) (steps late : List Step.V)
def Shelves.account (θ : Tabs Direct.F) (p : Prop) : Account := let numbers := (pairing steps).map (·.2.1.number)
  { kept.bill (plansOf steps) S lo θ p with
    first := largest (kept.map (·.1) ++ numbers) + 1, numbers, imp Θ i := ((pairing steps).find? (·.2.1.number = i)).elim 0 fun q => q.2.1.sums q.2.2 Θ }
/-- **What the stages start from.** -/
structure Begins (b : Branch) (met held : Spec.World → Prop) (marks : List Table.V) : Prop where
  ready : ∀ {u v θ}, kept.Hold u v θ → (kept.account S lo (steps ++ late) θ (b.Format (Bfloat.weightsIn u))).Ready
  staged : ∀ θ p, (kept.account S lo (steps ++ late) θ p).Steps (marks.map (·.id)) [] (steps ++ late)
  marks : ∀ t ∈ marks, ∃ y ∈ closings (plansOf (steps ++ late)), y.hashed ∧ Table.asHashed.V y.toGrid.table = Table.asHashed.V t
  (between : Between S.all S r lo) (none : r.tables = [] ∧ S.copies = []) (sizes : Sizes) (pairs : pairing late = [] ∧ (pairing steps).length = Model.layers)
  (sited : ∀ y ∈ S.all, ∃ x ∈ plansOf (steps ++ late), y ∈ x.sites) (stock : (kept.map (·.1)).Nodup ∧ ∀ q ∈ kept, (q.2.2, q.2.1) ∈ Bfloat.stock)
  kinds : ∀ y ∈ S.named, if y.carried then ¬y.kind matches .weight .. else ∀ i ∈ y.reads, i < lo
  realizes : ∀ {u v θ Θ}, kept.Hold u v θ → Tame Θ → (∀ i ∈ kept.map (·.1) ++ (pairing steps).map (·.2.1.number), Θ i = up S.named θ i) →
    b.Format (Bfloat.weightsIn u) → ∃ n, Realizes b met held ((pairing steps).map (·.2.1.number)) n S steps late (Bfloat.weightsIn u) (guardIn v) Θ
variable [Judge] {s : Floats.V} {d : Descent.V} {w : All}
theorem wp_numbers {l : List ℕ} {p} : wp (l.mapM fun _ => (.lift (.lift (.lift (fromP V.fresh))) : YV ℕ)) (p, s, d, w) fun y z => ∃ n,
    z = (p, s, d, w.more w.2.d.links n) ∧ w.2.s.count ≤ n ∧ y.length = l.length ∧ y.Nodup ∧ ∀ i ∈ y, w.2.s.count ≤ i ∧ i < n := by
  induction l generalizing w with
  | nil => exact wp_pure ⟨_, rfl, le_rfl, rfl, .nil, nofun⟩
  | cons _ l ih =>
    rw [mapM_cons]
    refine wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (Gives.fresh.wp fun i n a b => wp_then (ih (w := w.more _ n)) ?_)))))))))
    rintro y _ ⟨k, rfl, c, e, f, g⟩
    exact wp_pure ⟨k, rfl, a.trans c, by simp [e], nodup_cons.2 ⟨fun m => b.2.not_ge (g i m).1, f⟩,
      forall_mem_cons.2 ⟨b.imp_right (·.trans_le c), fun j m => (g j m).imp_left a.trans⟩⟩
theorem wp_opened {b met held m} (C : Evaluates b met held m) (fit : Bfloat.Fit ∧ guardFits) (cards : M.cards = cardCount)
    {W : Bf16.Whole} (frame : W.Z = M.frame) (format : ∀ w, b.Format w → W.Format w) (lines : W.ends.lines = volume Model.embeddingLines) :
    wp (declaring (declareAll.V oracles)) ((⟨#[], [], [], [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩], [], [], [], []⟩, ⟨[], #[], [], [], []⟩), s, d, w) fun kept p =>
    wp ((range Model.layers).mapM fun _ => (.lift (.lift (.lift (fromP V.fresh))) : YV ℕ)) p fun numbers p =>
    wp (declaring (m numbers)) p fun y p => ∃ S r n, p = ((S, r), s, d, w.more w.2.d.links n) ∧ w.2.s.count ≤ n ∧
      (wellPlanned.V S (kept ++ numbers.map (·, default)) y.1 ((y.2.1 ++ y.2.2).map Step.bare.V) ∧
        (y.2.1 ++ y.2.2).all (Step.fits.V · S.all ((kept.filter (·.2.1.stack ≠ 0)).map (·.1)) numbers) ∧ S.named.all (!·.kind.links) →
        Begins kept S r n y.2.1 y.2.2 b met held y.1) := by
  refine wp_declaring (gives_declareAll rfl) ?_
  rintro ⟨⟨kept, _⟩, r₀⟩ k le₀ ⟨filed, some, -, e⟩; dsimp only at e; subst e
  refine wp_mono wp_numbers ?_; rintro numbers _ ⟨n, rfl, le, len, once, among⟩
  refine wp_declaring (C _ _ _ _ _ _ filed (filter_subset_self _) (by simpa using len) once among le) ?_
  rintro ⟨⟨⟨marks, steps, late⟩, S⟩, r⟩ lo le' ⟨sched, sizes, ⟨more, named, new⟩, paged, good, ⟨rfl, ⟨none, -⟩, paired⟩, renders⟩
  refine ⟨_, _, _, rfl, le₀.trans (le.trans le'), fun ⟨well, fits, links⟩ => ?_⟩
  dsimp only at *
  have ids := filed.ids; simp only [map_map, Function.comp_def, forall_mem_map] at ids
  have same : pairing (steps ++ late) = pairing steps := by rw [pairing, filterMap_append]; exact append_right_eq_self.2 none
  set numbers := (pairing steps).map (·.2.1.number); set first := largest (kept.map (·.1) ++ numbers) + 1; set l := steps ++ late
  have lt i (m : i ∈ kept.map (·.1) ++ numbers) : i < first := Nat.lt_succ_of_le (Ring.le_largest m)
  have low : first ≤ n := by
    obtain _ | ⟨q, t⟩ := kept; · cases some.nil_eq
    refine foldlRecOn (motive := (· < n)) _ max ((ids.2 q (.head _)).2.trans_le le).bot_lt fun _ a i m => max_lt a ?_
    exact (mem_append.1 m).elim (fun m => let ⟨q, m, e⟩ := mem_map.1 m; (e ▸ (ids.2 q m).2).trans_le le) (among _ · |>.2)
  have off q (m : q ∈ kept) : q.1 ∉ numbers := fun c => (ids.2 q m).2.not_ge (among _ c).1
  have bare : closings (l.map Step.bare.V) = closings (plansOf l) := by simp only [closings, flatMap_map]; rfl
  have sched' : Scheduled first (l.map Step.bare.V) S r lo := { sched with
    tables y m := (sched.tables y (bare ▸ m)).imp_right (.imp_left low.trans), among := forall_mem_map.2 (forall_mem_map.1 sched.among :)
    rules := forall_mem_map.2 fun x m a u => sched.rules _ (mem_map_of_mem m) a (mem_append_right _ u) }
  obtain ⟨plated, sited, blind, roots, staged⟩ := planned sched' well fun q m => lt _ (by simpa [Function.comp_def] using mem_map_of_mem (f := (·.1)) m)
  have between := sched'.between (low.trans le') staged sited
  rw [filter_append, (filter_eq_nil_iff (l := numbers.map _)).2 (forall_mem_map.2 fun _ _ => by simp; rfl), append_nil, bare,
    show map _ (kept ++ _) = kept.map (·.1) ++ numbers by simp [Function.comp_def]] at staged
  rw [bare] at plated roots; rw [flatMap_map] at roots paged
  replace sited y m : ∃ x ∈ l, y ∈ x.toPlan.sites := let ⟨_, a, b⟩ := sited y m; let ⟨x, a, e⟩ := mem_map.1 a; ⟨x, a, by cases e; exact b⟩
  simp only [Step.fits.V, all_eq_true, decide_eq_true_eq, Option.all_eq_true, removeAll, mem_filter] at fits
  have apart y (m : y ∈ S.all) (c : y.hashed = false) : ∀ i ∈ y.reads, i ∉ numbers := let ⟨x, a, b⟩ := sited y m
    fun i u => by simpa [c] using (fits x a).2.2.1 y b i u
  have all x : x ∈ weightsOf S.named ↔ x ∈ weightsOf r₀.weights ∧ x.2.2 = 0 := by
    simp only [named, weightsOf, Set.mem_setOf, mem_append, mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨a, m, p, q, e⟩ => have m := m.resolve_left fun k => (new a k).2 (by rw [e.1]); ⟨⟨a, m.1, p, q, e⟩, e.2 ▸ m.2⟩,
      fun ⟨⟨a, m, p, q, e⟩, z⟩ => ⟨a, .inr ⟨m, e.2.trans z⟩, p, q, e⟩⟩
  have float x (m : x ∈ weightsOf S.named) : ∃ q ∈ kept, q.1 = x.1 ∧ q.2.1.stack = 0 := by
    obtain ⟨m, z⟩ := (all x).1 m; obtain ⟨_, c, e, y, k, -⟩ := (filed_named filed).1 m; obtain ⟨q, c', rfl⟩ := mem_map.1 c
    exact ⟨q, c', e, (filed_float filed c k).1 (by rwa [e, ← z])⟩
  have plain {u v θ} (h : Shelves.Hold kept u v θ) : ∃ θ' : Tabs Direct.F, (∀ q ∈ filedOf kept, θ' q.2 = Bfloat.stocked u v q.1) ∧ ∀ q ∈ kept, θ q.1 = bitsOnly θ' q.1 :=
    (Shelves.exists_hold ids.1 fun q => Bfloat.stocked u v (q.2, q.1)).imp fun _ e => ⟨forall_mem_map.2 e, fun q m => by rw [h q m, ← e q m]; rfl⟩
  replace renders {u v θ Θ} (h : Shelves.Hold kept u v θ) (t : Tame Θ) (e : ∀ i ∈ kept.map (·.1) ++ numbers, Θ i = up S.named θ i) := renders u v Θ t (by
    obtain ⟨θ', a, c⟩ := plain h
    refine forall_mem_map.2 fun q m => ?_
    rw [e _ (mem_append_left _ (mem_map_of_mem m)), up_congr (c q m), up, bitsOnly_twice]; exact filed_stocks filed all a _ (mem_map_of_mem m))
    fun i m => ⟨bitsOnly θ i, (e i (mem_append_right _ m)).trans (funext fun _ => if_neg fun k => let ⟨q, a, e, _⟩ := float _ k.2; off q a (e ▸ m))⟩
  refine ⟨fun {u v θ} h => ?_, fun θ p => ?_, fun t m => ?_, between, ⟨sched.left.2.2.2.1, sched.left.2.2.1⟩, sizes, ⟨none, by simpa [numbers] using len⟩,
    fun y m => let ⟨_, a, b⟩ := sited y m; ⟨_, mem_map_of_mem a, b⟩, ids.imp_right fun a q m => (a q m).1,
    named ▸ forall_mem_append.2 ⟨fun a m => (if_pos (new a m).1).mpr (new a m).2, fun a m => have m := mem_of_mem_filter m
      let ⟨_, _, _, _, _, k⟩ := filed.each a m; (if_neg (by simp [k.plain])).mpr fun i c => (filed.low a m i c).trans_le (le.trans le')⟩,
    fun h t e f => ⟨n, renders h t e f⟩⟩ <;> (try unfold Shelves.account; rw [same])
  · refine ⟨fun z own => ?_, fun i m => ⟨lt i (mem_append_right _ m), fun c => let ⟨q, a, e⟩ := mem_map.1 c; off q a (e ▸ m)⟩, apart⟩
    replace h : Shelves.Hold kept u v fun i => if i ∈ numbers then z i else θ i := fun q m => (if_neg (off q m)).trans (h q m)
    obtain ⟨θ', a, c⟩ := plain h
    refine ⟨plated, cards, ⟨low.trans le', fun y m => (sched.tables y m).2.2, fun x m i k => (between.sites x m).2.2 i (.tail _ k)⟩,
      fun a m => ⟨sched.named a m, blind a m, by
        have := all_eq_true.1 links a m; revert this; cases a.kind <;> simp [Kind.V.links]⟩, fun x m => let ⟨q, c, e, _⟩ := float x m
        have c := mem_map_of_mem (f := (·.1)) c; e ▸ ⟨mem_append_left _ c, lt _ (mem_append_left _ c)⟩, forall_mem_map.2 fun q m => funext fun l => ?_,
      fun one => ⟨fun x m i => ?_, fun Θ t e => (renders h t (fun i m => e i (lt i m)) one).grids Θ t fun _ _ => rfl⟩⟩
    · rw [mem_filter] at m
      rw [tabsP, up_congr (c q m.1), up, bitsOnly_twice, exactly, if_neg, Dya.into_lift]; · exact congrFun (c q m.1).symm l
      intro k; obtain ⟨p, a, e, z⟩ := float _ k.2; simp [← inj_on_of_nodup_map ids.1 a m.1 e, z] at m
    · obtain ⟨q, k, e, -⟩ := float x m; have := filed_limbed filed all a fit frame lines (format _ one) x m i
      rw [← e] at this ⊢; rw [show Bill.θ _ q.1 = _ from c q k]; simpa [bitsOnly] using! this
  · have sub := Subset.refl l; revert sub staged; generalize marks.map _ = rooted, ([] : List ℕ) = loose
    suffices ∀ t : List Step.V, AllStaged _ _ _ _ _ rooted loose (t.map Step.bare.V) → t ⊆ l → Account.Steps _ rooted loose t from this l
    intro t; induction t generalizing rooted loose with
    | nil => exact fun _ _ => trivial
    | cons x t ih =>
    refine fun h sub => ⟨?_, ih _ _ h.2 (subset_of_cons_subset sub)⟩
    have m := sub (.head _); obtain ⟨a, b, c, e⟩ := fits x m
    have pair q (u : q ∈ x.pairs) : q ∈ pairing steps := same ▸ mem_filterMap.2 ⟨x, m, u⟩
    have imp q (u : q ∈ x.pairs) : (pairing steps).find? (·.2.1.number = q.2.1.number) = .some q := by
      cases z : (pairing steps).find? _; · simpa using find?_eq_none.1 z q (pair q u)
      rw [inj_on_of_nodup_map once (mem_of_find?_eq_some z) (pair q u) (of_decide_eq_true (find?_some z :))]
    have own : x.own.Sublist numbers := by
      unfold Step.V.own; cases z : x.pairs; exacts [nil_sublist _, singleton_sublist.2 (mem_map_of_mem (pair _ z))]
    refine ⟨⟨h.1.narrow own (map_subset _ (filter_subset_self _)) (forall_mem_append.2 ⟨fun i u => by simpa using b i u, fun i u => ?_⟩) fun y u z => apart y u ?_,
      own.subset, fun y u => ⟨sched.rules _ (mem_map_of_mem m) y (mem_append_left _ u), fun _ z => a (mem_flatMap_of_mem u z)⟩, fun i u Θ Θ' z => ?_⟩,
      fun t u => have u := mem_flatMap_of_mem m u; ⟨paged t u, mem_map.1 (roots (mem_map_of_mem (mem_append_right _ u)))⟩,
      fun o u => good o (mem_flatMap_of_mem (mem_map_of_mem m) u), fun q u => ⟨paired q (pair q u), (e q u).1, (e q u).2.1, (e q u).2.2,
        fun Θ => by dsimp only; rw [imp q u]; rfl⟩⟩
    · obtain ⟨y, u, z⟩ := mem_flatMap.1 u; have := c y u i z; split at this; exacts [by simpa using this, (absurd · (of_decide_eq_true this))]
    · obtain ⟨t, j, k⟩ := mem_map.1 (plated.free h.1 z); rw [mem_filter] at j
      exact (Site.V.frame ((plated.tables t j.1).2.2.2.1 y (mem_on.2 ⟨u, k.symm⟩))).2.2.2.trans (by simpa using j.2)
    · replace u := Option.map_eq_some_iff.1 (Option.mem_toList.1 u); obtain ⟨q, u, rfl⟩ := u; have p := paired q (pair q u); dsimp only; rw [imp q u]
      exact limbs_congr p (fun i j => z i (mem_append_left _ ((e q u).1 j))) fun _ _ => p.good.1.val_reads fun i j => z i ((e q u).2.2 j)
  obtain ⟨y, k, e⟩ := mem_map.1 (roots (mem_map_of_mem (mem_append_left _ m)))
  change ∃ y ∈ closings (plansOf l), _; clear_value l; obtain _ | ⟨x, l⟩ := l; · cases k
  obtain ⟨z, c, e'⟩ := mem_map.1 ((mem_append.1 (staged.1.roots.subset (mem_append_right _ (mem_map_of_mem m)))).elim
    (map_subset _ (filter_subset _ staged.1.closes) ·) (staged.1.stays ·))
  rw [mem_filter] at c
  exact ⟨y, k, inj_on_of_nodup_map plated.nodup c.1 k (e'.trans (congrArg (·.id) e).symm) ▸ c.2, e⟩
end Readable.Direct.Dy
