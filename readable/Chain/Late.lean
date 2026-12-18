-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The chain and the stages behind it, for soundness. -/
import Chain.Course
import Chain.Link
import Chain.LetGo
import Chain.Run
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy.Account
open List Bfloat Stand Readable.Chain Chain
attribute [local instance] strictWalk
variable [Setting] [Unclassed]
theorem unweighed {i} : ∀ w ∈ weightsOf [], w.1 ≠ i := fun _ ⟨_, m, _⟩ => nomatch m
theorem only_bits {θ : Tabs Direct.F} {i} {t : Table.V} (bits : ∀ l, Direct.Bit (θ i l)) (cut : KL.clip (t.slab.shape cardCount) (θ i) = θ i) :
    onlyBits θ i = θ i := funext fun l => by
  unfold onlyBits; split_ifs with c; · exact c.2.symm
  refine ((bits l).resolve_right fun e => c ⟨by_contra fun n => ?_, e⟩).symm
  rw [← cut, KL.clip, if_neg fun u => n u.length_eq] at e; exact zero_ne_one e
variable [M : Far] {X : Account} {Q : Readable.Seating.V} {own : String → Own} {all : List Holder} {B B' : Hashes → Prop}
  {T T' : Hashes → Holder → Prop} {k m : ℕ} {rooted loose held : List ℕ} {first : List Table.V} {u v : Direct.F} {a : Course.V} {γ : Ghost} {p : Whole}
  {s : Floats.V} {old new : List Entry}
abbrev regions (l : List Entry) := (l.map (·.1)).map (·.toP)
abbrev folds (l : List Entry) : Folds.V := ⟨l.map fun c => (c.1.keys, c.2.1), fun θ => (pairsIn (regions l) θ).lows⟩
theorem folds_on (e : ∀ c ∈ a.carried, X.Entered c) (reads : (a.carried.map (·.1)).flatMap Region.reads.V ⊆ a.stays) :
    (∀ c ∈ a.carried, Region.reads.V c.1 ⊆ a.stays ∧ c.2.2 ∈ Course.keys.V a a.stays) ∧ (∀ q ∈ regions a.carried, q.Fine) ∧
    (∀ θ θ', (∀ i ∈ a.stays, θ i = θ' i) → ∀ q ∈ regions a.carried, q.bits θ = q.bits θ') ∧
    (folds a.carried).On (pairsIn (regions a.carried)) (Course.all.V a a.stays) := by
  have b c (j : c ∈ a.carried) : Region.reads.V c.1 ⊆ a.stays := fun _ i => reads (mem_flatMap_of_mem (mem_map_of_mem j) i)
  have g c j := mem_keys.2 ⟨c, j, b c j (by simp [Region.reads.V]), rfl⟩
  have o θ θ' (n : ∀ i ∈ a.stays, θ i = θ' i) : ∀ q ∈ regions a.carried, q.bits θ = q.bits θ' :=
    forall_mem_map.2 (forall_mem_map.2 fun c j => bits_congr (e c j).region fun i l => n i (b c j l))
  exact ⟨fun c j => ⟨b c j, g c j⟩, forall_mem_map.2 (forall_mem_map.2 fun c j => (e c j).region), o, rfl, fun _ _ n => pairsIn_congr
    (o _ _ fun i j => n i (mem_append_left _ j)), forall_mem_map.2 fun c j => (e c j).keys.imp_right (.imp_left fun n => List.Subset.trans n
      (cons_subset.2 ⟨mem_append_right _ (mem_map_of_mem (g c j)), subset_append_of_subset_left _ (b c j)⟩))⟩
theorem summed_at {l : List Entry} {θ c} (j : c ∈ l.zipIdx) :
    c.1.2.1.Summed (pairsIn (regions l) θ) c.2 = c.1.2.1.Summed (Chain.pairsOf fun _ => c.1.1.toP.bits θ) 0 := by
  funext; rw [Fold.V.Summed, pairsIn, summed_layer]; simp [mem_zipIdx_iff_getElem?.1 j, Fold.V.Summed]
theorem Entered.summed {c Θ Θ' θ} (E : X.Entered c) (b : ∀ i ∈ Region.reads.V c.1, tabsP Θ i = θ i) (e : ∀ i ∈ c.2.2.id :: Region.reads.V c.1, Θ i = Θ' i) :
    c.2.1.Summed (c.1.pairs Θ) 0 (c.1.keys.val Θ) = c.2.1.Summed (Chain.pairsOf fun _ => c.1.toP.bits θ) 0 (c.1.keys.val Θ') := by
  rw [Region.V.pairs, bits_congr E.region b, show c.1.keys.val Θ = _ from funext fun _ => E.keys.1.val_reads fun i j => e i (E.keys.2.1 j)]
theorem joining_congr {W l θ θ'} (e : ∀ q ∈ l, q.1.bits θ = q.1.bits θ') : joining W l θ = joining W l θ' :=
  congrArg List.sum (map_congr_left fun q j => by rw [e q j])
theorem pairs_kin {l : List Entry} {steps θ} (e : l.map (kin ·.1) = (pairing steps).map (kin ·.2.1)) :
    pairsIn (regions l) θ = pairsIn ((pairing steps).map (·.2.1.toP)) θ := by
  have := congrArg (map (· θ)) e; simp only [pairsIn, map_map] at this ⊢; exact congrArg (fun l => Chain.pairsOf (l[·]!)) this
omit M in
theorem has_of {S : Stages.V} {i} (n : !(S.rowValues.getD i []).isEmpty) : ∃ y, S.Has i y := by
  unfold Assoc.getD at n; cases e : S.rowValues[i]? <;> rw [e] at n; · cases n
  exact (exists_mem_of_ne_nil _ (by simpa using n)).imp fun _ m => ⟨_, e, m⟩
theorem wp_ready [Judge] {l Z} (go : a.newest = [] ∧ p.1.1.copies = [] ∧ p.1.2.tables = [] → flatMap Region.reads.V l ⊆ a.stays → Z () p) :
    wp (Course.ready.V a l) p Z := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := p
  refine wp_bind (wp_get (wp_bind (wp_get ?_))); iterate 8 refine wp_lift ?_
  exact wp_require fun e => let ⟨a, b, c, d⟩ := of_decide_eq_true e; go ⟨isEmpty_iff.1 a, isEmpty_iff.1 b, isEmpty_iff.1 c⟩ d
theorem Mid.mono (h : X.Mid own all B T k rooted loose first v a γ p s u m old new) (b : ∀ Ω, B Ω → B' Ω) (t : ∀ Ω h, T Ω h → T' Ω h) :
    X.Mid own all B' T' k rooted loose first v a γ p s u m old new :=
  { h with held := h.held.mono fun Ω _ y i j => (y i j).imp (b Ω) (·.mono (t Ω)) }
theorem alike_past {w w' : All} {μ μ' Ω Ω' Ω''} (l : w.2.Past μ Ω μ' Ω' w'.2) (a : Alike w' Ω'' Ω') : Alike w Ω'' Ω :=
  fun u k => (a u (l.hashed u k).1).trans (l.hashed u k).2
variable [Lengthy] (R : X.Ready) (f : Framed) (far : Distant) (fit : Tellers Q own) (few : all.length ≤ requests.V Q * (42 + verdicts))
include R f far
/-- **The prime's stage and the run.** -/
theorem Mid.chain (h : X.Mid own all B T 0 rooted loose [] 0 a γ p p.2.1 0 m old new) (none : a.newest = [] ∧ p.1.1.copies = [] ∧ p.1.2.tables = [])
    (reads : (a.carried.map (·.1)).flatMap Region.reads.V ⊆ a.stays) : let rs := regions a.carried; let P := pairsIn rs γ.θ
    wp (chain.V (Course.all.V a a.stays) rs (folds a.carried).all) p.2 fun y q => ∃ γ' s u m, p.2.2.2.2.Past γ.μ γ.Ω γ'.μ γ'.Ω q.2.2.2 ∧
      y.1.2.1.Fine q.2.2.2.s ∧ (∀ c ∈ a.carried, c.2.2.id < m) ∧ let C := y.1.2.1.Holds γ'.μ ∧ P.Tame ∧ P.Even
      X.Mid own all (fun Ω => C → B Ω ∧ P.Tabled) (fun Ω h => C → T Ω h) m rooted loose y.1.1 (joining y.1.2.2 rs.zipIdx γ.θ) a γ' (p.1, q) s u m a.carried [] := by
  intro rs P; obtain ⟨⟨S, r⟩, s, d, w⟩ := p; have Q₀ := R.ready 0 []
  obtain rfl : new = [] := map_eq_nil_iff.1 (h.split.2.symm.trans none.1)
  obtain rfl : a.carried = old := h.split.1.trans (append_nil _)
  have H := h.held; obtain ⟨each, -, bits, on⟩ := folds_on (fun c j => (h.entered c j).1) reads; obtain ⟨stays, hashed, under⟩ := h.stays
  have sub i (j : i ∈ a.stays) := mem_append_left loose (mem_append_right X.weights (stays j))
  have table i (j : i ∈ a.stays) Ω : X.first ≤ i ∧ ∃ t : Table.V, X.ref Ω i = t.under Ω := by
    obtain ⟨y, b, rfl⟩ := mem_map.1 (hashed (stays j)); rw [mem_filter] at b; exact ⟨(R.plated.tables y b.1).2.1, _, R.ref_at b.1 b.2⟩
  unfold chain.V; refine wp_bind ?_; iterate 7 refine wp_lift ?_
  refine wp_tiling f fun Z tiles => wp_then (wp_primeStage f Q₀.cards.symm tiles on H.rest far (forall_mem_append.2 ⟨fun i j => ?_,
    forall_mem_map.2 fun t j => ?_⟩) (forall_mem_flatMap.2 (forall_mem_map.2 fun c j => (h.entered c j).2))) ?_
  · obtain ⟨-, t, e⟩ := table i j γ.Ω; rw [← H.refs _ (fun _ _ => rfl) i (sub i j)] at e; have lt := under i (sub i j)
    exact ⟨⟨H.low i lt, lt.trans_le H.mark.1, fun _ => .inl (stays j)⟩, only_bits (e ▸ under_bit _ _) (e ▸ under_clip)⟩
  · obtain ⟨b, ⟨-, -, -, e⟩, c, g⟩ := H.late t j
    exact ⟨⟨c, g, (absurd · b.2.2.2.not_gt)⟩, only_bits (e ▸ under_bit _ _) (e ▸ under_clip)⟩
  rintro x ⟨_, d₁, w₁⟩ ⟨γ₁, s₁, l, u, rfl, com, rest, past, same, lasting, ⟨bare, bare', len⟩, plain, cells, back⟩
  have now := bits γ₁.θ γ.θ fun i j => same i (H.low i (under i (sub i j)))
  refine wp_then (Chain.wp_run (r := d₁.owed γ₁.θ + u) f Q₀.cards.symm tiles rest.fine rest.between (by simpa using len) cells
    fun θ e => bits _ _ fun i j => e i (rest.low i (H.low i (under i (sub i j))))) ?_
  rintro y ⟨_, _, w₂⟩ ⟨γ₂, ⟨rfl, rfl⟩, g, fine₂, ends, roots, run⟩
  obtain ⟨rest₂, owed⟩ := rest.grows g fine₂ le_rfl; have both := past.trans g.low.past; have l := both.choose_spec.1
  have still i (j : Spare γ s i) : γ₂.θ i = γ.θ i := (g.old i (.inr (rest.low i j))).trans (same i j)
  have count : X.lo ≤ w₁.2.s.count := h.book.count.trans past.choose_spec.1.count
  have told := h.told.later (all := all) fun i e o => (both.keeps o).imp_right (· e)
  rw [pairsIn_congr now, joining_congr fun q j => now _ (fst_mem_of_mem_zipIdx j)] at run
  have late t (j : t ∈ y.1 ++ Course.keys.V a a.stays) : X.Late t ∧ γ₂.Roots w₂ t ∧ Spare γ₂ s₁ t.id := (mem_append.1 j).elim
    (fun j => let ⟨b, c, e, n⟩ := roots t j; ⟨⟨c, e, b.1, count.trans n⟩, b, spare rest₂ (.inr ⟨n, b.2.1⟩)⟩) fun j => let ⟨b, c, e, _⟩ := H.late t j
      ⟨b, g.roots ⟨c.1, rest.low _ e, (past.hashed _ c.2.2.1).1, (same _ e).trans (c.2.2.2.trans (under_congr (past.hashed _ c.2.2.1).2).symm)⟩,
        spare rest₂ (.inl e)⟩
  refine wp_pure ⟨γ₂, s₁, u, _, both, ends, fun c j => (late _ (mem_append_right _ (each c j).2)).2.2.1.trans_le fine₂.base,
    ⟨rfl, lasting.past g.low.past⟩, h.stays, ⟨rest₂.widen (fun _ => id) (fun _ => And.left) fun i j => ⟨spare rest₂ (rest₂.hard i j),
      (rest₂.low i (rest₂.hard i j)).trans_le fine₂.base, fun c => com ▸ j.elim (·.2.2 c) fun j => absurd (count.trans j.1) c.not_ge⟩,
      fun i j => spare rest₂ (.inl (H.low i j)), com ▸ H.weights, ⟨h.book.count.trans l.count, le_rfl⟩,
      fun Ω e i j => (still i (H.low i (under i j))).trans (H.refs Ω (alike_past both e) i j), fun y i j => (both.hashed _ (H.roots y i j)).1,
      fun t j => let ⟨b, c, e⟩ := late t j; ⟨b, c, e, e.1.trans_le fine₂.base⟩, by simp [bare'], fun holds one _ Ω e _ _ => ?_⟩,
    h.split, h.book.later l.count l.queries, told.1, (h.past both).1, by simp [show r.tables = [] from none.2.2, none.1], h.rules,
    by simp [show S.copies = [] from none.2.1, ids], fun c j o => by simp [plain c (g.riders.2.1 ▸ j)] at o⟩
  suffices _ → (B Ω ∧ P.Tabled) ∧ a.told.Gives own _ γ₂.μ (T Ω) from ⟨(this · |>.1), fun a b c d e f g C => (this C).2 a b c d e f g⟩
  rintro ⟨C, tame, even⟩; replace e := alike_past both e
  obtain ⟨holds, right, tabled⟩ := run (by rwa [add_assoc, ← owed]) C tame even; obtain ⟨holds, ranged, summed⟩ := back holds right
  refine (H.holds (by simpa using holds) one (by simp [Floats.V.Owes, show s.carried = [] from bare]) Ω e (fun c j => .inr
    ⟨fun n i => ranged n (mem_flatMap_of_mem (mem_map_of_mem j) i), fun Θ b o => ?_⟩) (by simp)).imp (⟨·, tabled⟩) (told.2 _)
  have low i (j : i ∈ a.stays) : Θ i = (.lift <| γ.θ i ·) ∧ ∀ l, Direct.Bit (γ.θ i l) := by
    obtain ⟨le, t, n⟩ := table i j Ω; rw [o i (under i (sub i j)), ← R.up_ref, H.refs Ω e i (sub i j)]
    exact (and_iff_right_of_imp (up_bits (Q₀.off le))).2 (n ▸ under_bit _ _)
  obtain ⟨i, o⟩ := getElem?_of_mem j; replace o := (mem_zipIdx_iff_getElem? (x := (c, i))).2 o
  have := summed (Prod.map _ id (c, i)) (zipIdx_map ▸ mem_map_of_mem o); erw [summed_at o] at this
  obtain ⟨-, ⟨-, -, n, is⟩, -⟩ := H.late _ (each c j).2
  rwa [(h.entered c j).1.summed (Θ' := up [] γ.θ) (θ := γ.θ) (fun i n => by unfold tabsP; simp [low i ((each c j).1 n)]) (forall_mem_cons.2
    ⟨?_, fun i z => let z := low i ((each c j).1 z); z.1.trans (up_bits unweighed z.2).symm⟩)]
  rw [b, under_congr (e _ n), up_bits unweighed (is ▸ under_bit _ _), is]
include fit few
theorem Mid.loop {l later} (h : X.Mid own all B T k rooted loose [] v a γ p p.2.1 0 m old new) (steps : X.Steps rooted loose (l ++ later)) :
    wp (l.foldlM (Step.run.V Q own held []) a) p fun a' p' => ∃ γ' rooted loose m old new, p.2.2.2.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p'.2.2.2.2 ∧
      X.Steps rooted loose later ∧ a'.carried.map (kin ·.1) = a.carried.map (kin ·.1) ++ (pairing l).map (kin ·.2.1) ∧
      X.Mid own all (fun Ω => B Ω ∧ ∀ x ∈ l, X.Shown Ω x.toPlan) (fun Ω h => T Ω h ∧ ∀ x ∈ l, X.Tells own Ω x h) k rooted loose [] v a' γ' p' p'.2.1 0 m old new := by
  induction l generalizing B T rooted loose a γ p m old new with
  | nil => exact wp_pure ⟨_, _, _, _, _, _, .refl, steps, by simp, h.mono (by simp) (by simp)⟩
  | cons x l ih =>
    rw [foldlM_cons]
    exact wp_then (h.run R f far fit few steps.1.1 steps.1.2) fun _ _ ⟨_, _, _, b, c, h⟩ => wp_mono (ih h steps.2) fun _ _ ⟨_, _, _, _, _, _, e, g, i, j⟩ =>
      ⟨_, _, _, _, _, _, b.trans e, g, by rw [i, h.split.1, map_append, c, append_assoc, ← map_append, ← filterMap_append]; rfl,
        j.mono (by simp [and_assoc]) (by simp [and_assoc])⟩
variable {W : OnPairs.V} {θ : Tabs Direct.F}
abbrev inP (l : List (Dy.Chain.Region.V × ℕ)) := l.map (Prod.map (·.toP) id)
variable (X γ p θ) in
def Sees (l : List (Dy.Chain.Region.V × ℕ)) : Prop := ∀ q ∈ l, q.1.toP.Fine ∧ ∀ Ω, Alike p.2.2.2 Ω γ.Ω → kin q.1 θ = kin q.1 (X.ref Ω)
theorem Mid.joined {x : Step.V × _} (h : X.Mid own all B T k rooted loose first (joining W (inP x.2) θ + v) a γ p s u m old new)
    (U : X.Staged x.1.own rooted loose x.1.toPlan ∧ X.Fit x.1) (sees : X.Sees γ p θ x.2) (none : x.1.pairs = none) :
    wp (Dy.Chain.joined.V Q own held W first a x) p fun a' p' => ∃ γ' m, p.2.2.2.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p'.2.2.2.2 ∧ X.Mid own all (fun Ω => B Ω ∧ X.Shown Ω x.1.toPlan)
      (fun Ω h => T Ω h ∧ X.Tells own Ω x.1 h) k x.1.toPlan.stays x.1.toPlan.loose [] v a' γ' p' p'.2.1 0 m a.carried [] := by
  obtain ⟨⟨S, r⟩, z, d, w⟩ := p; have H := h.held
  have sub i (j : i ∈ a.stays) := mem_append_left loose (mem_append_right X.weights (h.stays.1 j))
  have hard i (j : i ∈ a.stays) := have lt := h.stays.2.2 i (sub i j)
    And.intro (H.low i lt) (And.intro (lt.trans_le H.mark.1) fun _ : i < X.lo => Or.inl (b := (d.commitments i).isSome) (h.stays.1 j))
  refine wp_bind (wp_ready fun _ reads => wp_bind (wp_lift (wp_lift (wp_bind (wp_lift (wp_get (wp_bind (wp_state.2 (wp_mono (goes_joinLayers f (Ground.floor nofun)
    moves_ground (forall_mem_map.2 fun q j => (sees q j).1) (r := fun _ => u + v) (H.rest.stands id)) ?_)))))))))
  rintro ⟨_, d'⟩ w' ⟨near, stands, alone⟩
  refine wp_bind (wp_get (wp_bind (wp_lift (wp_fromP (wp_require fun e => wp_lift (wp_openOn fun rows => ?_))))))
  simp only [all_eq_true, decide_eq_true_eq] at e
  obtain ⟨γ', l, rest, back⟩ := AtRest.descended { H.rest with terms := (stands_ways keeps_readStates (H.rest.stands (R := 0) id)).1 } near stands alone rfl
    (fun t i y j _ n => hard _ (e t i y j n)) fun i y j => (of_decide_eq_true (rows i y j)).imp (hard i) has_of
  · refine wp_mono ((h.later (v' := v) l rest (near_same near).1 fun o => ?_).run R f far fit few U.1 U.2) fun _ _ ⟨_, m, _, b, c, h⟩ => ⟨_, m, l.low.past.trans b, ?_⟩
    · rw [add_comm _ v, ← add_assoc u, joining_congr (l := inP x.2) (θ := θ) (θ' := γ.θ) (forall_mem_map.2 fun q j => ((sees q j).2 _ fun _ _ => rfl).trans
        (bits_congr (sees q j).1 fun i n => ?_))]; · exact back o
      exact (H.refs _ (fun _ _ => rfl) i (sub i (reads (mem_flatMap_of_mem (mem_map_of_mem j) n)))).symm
    · rwa [map_eq_nil_iff.1 (c.trans (by simp [none]))] at h
theorem Mid.closes {l : List (Step.V × _)} (h : X.Mid own all B T k rooted loose [] (joining W (inP (l.flatMap (·.2))) θ) a γ p p.2.1 0 m old [])
    (steps : X.Steps rooted loose (l.map (·.1))) (sees : X.Sees γ p θ (l.flatMap (·.2))) (none : ∀ x ∈ l, x.1.pairs = none) :
    wp (l.foldlM (Dy.Chain.joined.V Q own held W []) a) p fun a' p' => ∃ γ' rooted loose m, p.2.2.2.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p'.2.2.2.2 ∧ X.Mid own all
      (fun Ω => B Ω ∧ ∀ x ∈ l, X.Shown Ω x.1.toPlan) (fun Ω h => T Ω h ∧ ∀ x ∈ l, X.Tells own Ω x.1 h) k rooted loose [] 0 a' γ' p' p'.2.1 0 m old [] := by
  induction l generalizing B T rooted loose a γ p m with
  | nil => exact wp_pure ⟨_, _, _, _, .refl, h.mono (by simp) (by simp)⟩
  | cons x l ih =>
    rw [foldlM_cons]; obtain rfl : a.carried = old := h.split.1.trans (append_nil _)
    simp only [flatMap_cons, Sees, forall_mem_append, forall_mem_cons, joining, map_append, sum_append] at h sees none
    exact wp_then (h.joined R f far fit few steps.1 sees.1 none.1) fun _ _ ⟨_, _, b, h⟩ => wp_mono (ih h steps.2 (fun q j => (sees.2 q j).imp_right
      fun e Ω o => e Ω (alike_past b o)) none.2) fun _ _ ⟨_, _, _, _, e, j⟩ => ⟨_, _, _, _, b.trans e, j.mono (by simp [and_assoc]) (by simp [and_assoc])⟩
end Readable.Direct.Dy.Account
