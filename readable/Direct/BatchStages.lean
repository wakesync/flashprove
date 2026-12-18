-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch, for soundness. -/
import Direct.Twins.Batch
import Direct.TellGround
import Direct.ReadersOutput
import Direct.Sheet
import Direct.Output
import Direct.BatchPlan
import Direct.BatchHoused
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Model Stand List
attribute [local instance] strictWalk
variable [Setting] {Q : Seating.V} {own : String → Own} {all : List Holder} {θ θ' : Tabs F} {A : Prop} {γ : Ghost} {d d₁ : Descent.V} {w w₁ : All}
section
variable [Outline] {x : Output.V} {cs cs' : List OwnCheck.V}
variable (Q own all) in
/-- Who passes these checks has been told the output. -/
def HeardBy (cs : List OwnCheck.V) (θ : Tabs F) (x : Output.V) : Prop := (Sendable Q x ∧ Output.fits.V Q x own) ∧ ∀ h ∈ all, ∀ h' : Holder,
  h'.arrays own = h.arrays own → h' 0 = h 0 → (∀ c ∈ cs, Passes (own "verdict") c h') → x.Told Q θ (h.arrays own)
theorem HeardBy.mono (h : HeardBy Q own all cs θ x) (s : cs ⊆ cs') (e : ∀ p ∈ x.parts, ∀ i ∈ Tensor.reads.V p.2.2, θ i = θ' i) :
    HeardBy Q own all cs' θ' x := ⟨h.1, fun a m b p q u => (h.2 a m b p q fun c k => u c (s k)).congr h.1.1 e (fun _ _ => rfl) fun _ _ _ _ => rfl⟩
theorem spec_seal {n μ o s} : Spec (Output.seal.V Q x n) μ o s 0 0 fun y _ _ s' => y.Picks ∧ s'.Fixed y.key := fun r fine => by
  unfold Output.seal.V
  refine wp_then (spec_masks r fine) fun y ⟨o', s'⟩ ⟨μ', l, f, q, k⟩ => wp_bind (wp_lift (wp_mono (wp_fixed f.state.1) fun _ t ⟨g, x⟩ =>
    wp_bind (wp_get (wp_then (wp_forM (fun _ p => p = (o', t)) rfl ?_) ?_))))
  · rintro _ _ _ _ - rfl; exact wp_lift (wp_foretell fun _ => rfl)
  · rintro _ _ rfl; exact wp_pure ⟨μ', later_trans l (fine_gains f g).2, (fine_gains f g).1, ⟨q.2.2.2.2.2.1, x⟩,
      fun a => k (by simpa using (holds_gains f g).1 a)⟩
theorem goes_send (few : all.length ≤ requests.V Q * (42 + verdicts)) (G : Output.fits.V Q x own → Sendable Q x) (h : Inside γ w₁ d₁ A d w) :
    Goes (Output.send.V Q x own) d w fun c => Inside γ w₁ d₁ (A ∧ HeardBy Q own all [c] γ.θ x) := by
  unfold Output.send.V
  refine .bind (.require fun fits => have ⟨fits, apart⟩ := of_decide_eq_true fits; (h.liftO fun _ => spec_seal).then fun z d w ⟨⟨p, fix⟩, h⟩ => ?_)
  obtain ⟨γ', e, -, h, back⟩ := h.anew; replace G := G fits
  let masks (η : Place) := z.at γ'.μ 1 ((Output.told.V Q x).map η)
  refine (h.liftP fun f => wp_mono (wp_draw (θ := γ'.θ) (own := own) G (catches few) fun h => short Q x (h.arrays own) (h 0 []) masks)
    fun _ _ ⟨⟨_, _, e⟩, q⟩ => ⟨q, e ▸ (Gains.refl f).to_at ..⟩).then fun y d w ⟨⟨size, v, drew, luck⟩, h⟩ => ?_
  refine (h.liftP (P := fun t _ => ∀ θ, Has t θ (x.value Q y.1 v θ)) fun f => (makes_combined G drew _).wp fun _ _ le q => ⟨q, f.more le⟩).then fun t d w ⟨q, h⟩ => ?_
  refine (h.tell fix p (q 0).1 G.told).then fun sent d w h => .pure (back _ _ _ (h.mono fun ⟨a, b⟩ => ⟨a, ⟨G, fits⟩, fun u m u' c c' pass => ?_⟩))
  refine e ▸ luck u m ?_
  rw [← c, ← c']
  exact (check_eq_short G drew (fun η r => (q _).2 η r ▸ b η r) _).symm.trans ((passes_check fits apart size).1 (pass _ (.head _)))
end
variable [M : Outline] {first : ℕ} {ys : List Ruled.V} {Ω Ω' : Hashes} {H : List Hashed} {K : ℕ → Prop} {hashed : List ℕ} {y : Ruled.V}
/-- Hashed tables are the bits under their roots. -/
def rooted (ys : List Ruled.V) (θ : Tabs F) (Ω : Hashes) : Tabs F := fun i =>
  (ys.find? fun y => y.id = i ∧ y.hashed).elim (θ i) fun y => Ω.bits (Table.asHashed.V y.toGrid.table)
abbrev SameBits (H : List Hashed) (Ω' Ω : Hashes) : Prop := ∀ x ∈ H, Ω'.bits x = Ω.bits x
abbrev UnderRoots (ys : List Ruled.V) (hashed : List ℕ) (H : List Hashed) : Prop := ∀ y ∈ ys, y.id ∈ hashed → Table.asHashed.V y.toGrid.table ∈ H
omit M in
theorem rooted_low (T : Tables first ys) {i} (h : i < first) : rooted ys θ Ω i = θ i := by
  rw [rooted, find?_eq_none.2 fun y m => by have := (T.each y m).2.2; simp; omega]; rfl
omit M in
theorem rooted_same (T : Tables first ys) (u : UnderRoots ys hashed H) (s : SameBits H Ω' Ω) (i) (h : i < first ∨ i ∈ hashed) :
    rooted ys θ Ω i = rooted ys θ Ω' i := by
  refine h.elim (fun h => by rw [rooted_low T h, rooted_low T h]) fun h => ?_
  unfold rooted; cases e : ys.find? _; · rfl
  exact (s _ (u _ (mem_of_find?_eq_some e) ((of_decide_eq_true (find?_some e :)).1 ▸ h))).symm
omit M in
theorem rooted_at (T : Tables first ys) (m : y ∈ ys) (h : y.hashed) : rooted ys θ Ω y.id = Ω.bits (Table.asHashed.V y.toGrid.table) := by
  unfold rooted; cases e : ys.find? _; · simpa [h] using find?_eq_none.1 e y m
  rw [inj_on_of_nodup_map T.nodup (mem_of_find?_eq_some e) m (of_decide_eq_true (find?_some e :)).1]; rfl
omit M in
theorem asHashed_base {t u : Table.V} (h : t.base = u.base) : Table.asHashed.V t = Table.asHashed.V u := by
  have (t : Table.V) : Table.asHashed.V t = Table.asHashed.V t.base := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _ | _⟩ := t <;> rfl
  rw [this, h, ← this]
theorem ordered' {x later} (h : inOrder first hashed ((x :: later).map Planned.numbers.V)) : ∃ s, Ordered first hashed x later s ∧
    staying hashed ((x :: later).map Planned.numbers.V) =
      ids s :: staying ((x.roots ++ hashed).removeAll (ids x.closing)) (later.map Planned.numbers.V) := by
  have f : (later.map Planned.numbers.V).flatMap (·.2.1) = (closings later).map reader.V := by simp [flatMap_map, map_flatMap, Planned.numbers.V]
  refine ⟨_, ordered_filter h, ?_⟩
  rw [map_cons, Planned.numbers.V, staying, f]; simp only [filter_map, map_map]; rfl
variable (Q own first ys θ) in
/-- What the loop needs of the tables ys, which close in these stages among others. -/
structure StagesReady (X : Course) (plans : List Planned.V) : Prop where
  (tables : Tables first ys) (sub : (closings plans).Sublist ys) (ref : X.Ref = fun Ω => reference ys (rooted ys θ Ω))
  (base : (∀ i < first, i ≺ X.γ.base) ∧ ∀ y ∈ ys, y.id ≺ X.γ.base) (cards : M.cards = cardCount) (paging : Paging)
  roots : ∀ x ∈ plans, ∀ t ∈ x.lasting ++ x.hashed, ∃ y ∈ ys, y.toGrid.table.base = t.base
  (due : ∀ x ∈ plans, ∀ a ∈ x.due, a.Fair) (outputs : ∀ o ∈ outputs plans, Output.fits.V Q o own → Sendable Q o)
  forced : X.One → ∀ Ω all, all ⊆ ys → Inward first all → ∀ y ∈ all, y.hashed = false → ∀ θ η, InRange η → y.toGrid.live η →
    (∀ i ∈ y.reads, i ≠ y.id → θ i = X.Ref Ω i) → y.AtPlace θ false η → ∀ j < y.toGrid.table.width, y.toGrid.at θ η j = y.toGrid.at (X.Ref Ω) η j
variable {X : Course} {x : Planned.V} {later : List Planned.V} {s : List Ruled.V}
theorem StagesReady.closes (R : StagesReady Q own θ first ys X (x :: later)) (o : Ordered first hashed x later s) :
    X.Closes x.closing x.due fun i => i < first ∨ i ∈ ids s := by
  have sub := o.within.trans R.sub; have n := R.tables.nodup.sublist (sub.map _)
  have lt i (h : i < first ∨ i ∈ ids (x.closing ++ s)) : i ≺ X.γ.base := h.elim (R.base.1 _) fun h => by
    obtain ⟨y, m, rfl⟩ := mem_map.1 h; exact R.base.2 y (sub.subset m)
  rw [map_append, nodup_append] at n
  refine ⟨n.1, fun y m => ?_, fun a m => ⟨R.due x (by simp) a m, fun i k => lt i (o.reads a (by simp [m]) i k)⟩, fun i h => ?_,
    fun one Ω y m => R.forced one Ω _ sub.subset o.closed y (by simp [m])⟩
  · have k := sub.subset (mem_append_left _ m); obtain ⟨G, p, -⟩ := R.tables.each y k; have g := G.grid
    have c : y.toGrid.card.size = cardCount := (o.closing y m).2.1.1 ▸ R.cards
    refine ⟨G, p, c, g.housable fun _ => R.paging, R.base.2 y k, fun Ω => ⟨?_, R.ref ▸ R.tables.dark sub.subset o.closed (mem_append_left _ m)⟩, fun i h => ?_⟩
    · rw [R.ref]; cases e : y.hashed
      · exact refers_fill g c e (R.tables.prescribed sub.subset o.closed (mem_append_left _ m) e) fun η r k lt _ ⟨l, _, a, b⟩ => b ▸ (a.at r l).bits k lt
      · exact (if_pos e).mpr ((R.tables.hashed k e).trans ((rooted_at R.tables k e).trans (under_plain g.plain.2.1 _).symm))
    · simpa [or_left_comm] using (o.closing y m).2.2 i h
  · replace h := of_decide_eq_true h
    refine ⟨lt i (h.imp_right fun h => ((sublist_append_right ..).map _).subset h), fun k => h.elim (fun h => ?_) fun h => n.2.2 i k i h rfl⟩
    obtain ⟨y, m, rfl⟩ := mem_map.1 k; exact (o.closing y m).1.not_gt h
theorem StagesReady.housed {plans} (R : StagesReady Q own θ first ys X plans) {t : Table.V} (h : ∃ y ∈ ys, y.toGrid.table.base = t.base) :
    t.Housable ∧ t.id ≺ X.γ.base := let ⟨y, k, e⟩ := h
  ⟨housable_base e ((R.tables.each y k).1.grid.housable fun _ => R.paging) (R.tables.each y k).1.grid.plain.2.1, (show y.id = t.id from congrArg (·.id) e) ▸ R.base.2 y k⟩
variable {ways} [Fact (KeepsValue ways)] (far : Distant) (few : all.length ≤ requests.V Q * (42 + verdicts))
include far few
theorem goes_run {last} (R : StagesReady Q own θ first ys X (x :: later)) (o : Ordered first hashed x later s) (h : X.Rest Ω H K A d w)
    (stable : ∀ Ω Ω', SameBits H Ω' Ω → ∀ i, K i → X.Ref Ω' i = X.Ref Ω i) (low : ∀ n, (d.commitments n).isSome → n < first) :
    Goes (Planned.run.V Q x last (fun i => i < first ∨ i ∈ ids s) own ways) d w fun cs d' w' => d'.commitments = d.commitments ∧ ∃ Ω', SameBits H Ω' Ω ∧
      X.Rest Ω' (x.hashed.map Table.asHashed.V ++ (x.lasting.map Table.asHashed.V ++ H)) (fun i => decide (i < first ∨ i ∈ ids s))
        (A ∧ (∀ u ∈ x.outputs, HeardBy Q own all cs (X.Ref Ω') u) ∧ x.Met (X.Ref Ω') false) d' w' := by
  have C := R.closes o
  refine let post := _; show Goes _ d w post from ?_
  have stage {Ω₁ w} (e : SameBits H Ω₁ Ω) (h : X.Rest Ω₁ (x.lasting.map Table.asHashed.V ++ H) K A d w) : Goes _ d w post :=
    (h.runStage (after := x.outputs.mapM (Output.send.V Q · own)) (laid := x.hashed) (opens := x.opened) (ways := ways)
      (fun _ k => stable _ _ fun u m => k u (by simp [m])) far C
      (fun t m => R.housed (R.roots x (by simp) t (by simp [m])))
      (fun n k => by simp [low n k]) (fun cs θ => ∀ u ∈ x.outputs, HeardBy Q own all cs θ u)
      (fun _ _ _ e k u m => (k u m).mono (fun _ => id) fun p a i b => e i <| (o.reads _ (by simp; exact .inr ⟨u, m, _, _, a⟩) i b).elim
        (R.base.1 _) fun h => by obtain ⟨y, m, rfl⟩ := mem_map.1 h; exact R.base.2 y ((o.within.trans R.sub).subset m))
      fun γ w₁ d₁ A d w k => .mapM (fun l cs => Inside γ w₁ d₁ (A ∧ ∀ u ∈ l, HeardBy Q own all cs γ.θ u)) (k.mono (⟨·, nofun⟩))
        fun _ u _ _ _ _ e k => (goes_send few (R.outputs u (by simp [e])) k).mono fun _ _ _ k => k.mono fun ⟨⟨a, b⟩, c⟩ => ⟨a, forall_mem_append.2
          ⟨fun v m => (b v m).mono (by simp) fun _ _ _ _ => rfl, by simpa using c.mono (by simp) fun _ _ _ _ => rfl⟩⟩).mono
      fun _ _ _ ⟨a, Ω', k, r⟩ => ⟨a, Ω', fun u m => (k u (by simp [m])).trans (e u m), r⟩
  have root {w} (h : X.Rest Ω H K A d w) := Goes.ite (c := (!x.lasting.isEmpty) = true)
    (fun _ => (h.hashRegions (stable _) fun t m => R.housed (R.roots x (by simp) t (by simp [m]))).then fun _ _ _ h => h.then fun _ _ _ ⟨e, _, a, b⟩ => e ▸ stage a (e ▸ b))
    fun e => stage (fun _ _ => rfl) (by simpa [show x.lasting = [] by simpa using e] using h)
  exact .ite (fun _ => h.narrowRiders.then fun _ _ _ ⟨e, h⟩ => e ▸ root (e ▸ h)) fun _ => root h
theorem goes_loop {plans : List Planned.V} {n k f} (lead : ∀ (p : (Planned.V × List ℕ) × ℕ) {Ω H K A d w P}, X.Rest Ω H K A d w → (∀ w, X.Rest Ω H K A d w →
    Goes (Planned.run.V Q p.1.1 (p.2 = n) (fun i => i < first ∨ i ∈ p.1.2) own ways) d w P) → Goes (f p) d w P) (R : StagesReady Q own θ first ys X plans) (o : inOrder first hashed (plans.map Planned.numbers.V))
    (h : X.Rest Ω H K A d w) (u : UnderRoots ys hashed H) (stable : ∀ Ω Ω', SameBits H Ω' Ω → ∀ i, K i → X.Ref Ω' i = X.Ref Ω i)
    (low : ∀ n, (d.commitments n).isSome → n < first) : Goes (((plans.zip (staying hashed (plans.map Planned.numbers.V))).zipIdx k).flatMapM f)
      d w fun cs d' w' => ∃ Ω' H' K', SameBits H Ω' Ω ∧
      X.Rest Ω' H' K' (A ∧ ∀ x ∈ plans, (∀ u ∈ x.outputs, HeardBy Q own all cs (X.Ref Ω') u) ∧ x.Met (X.Ref Ω') false) d' w' := by
  induction plans generalizing hashed Ω H K A d w k with
  | nil => exact .pure ⟨Ω, H, K, fun _ _ => rfl, h.mono fun _ => (⟨·, nofun⟩)⟩
  | cons x later ih =>
    obtain ⟨s, o, e⟩ := ordered' o
    rw [e, zip_cons_cons, zipIdx_cons, flatMapM_cons]
    have u' : UnderRoots ys (x.roots ++ hashed) (x.hashed.map Table.asHashed.V ++ (x.lasting.map Table.asHashed.V ++ H)) := fun y m k => by
      refine (mem_append.1 k).elim (fun k => ?_) fun k => by simp [u y m k]
      obtain ⟨t, a, b⟩ := mem_map.1 k; obtain ⟨z, c, e⟩ := R.roots x (by simp) t a
      rw [inj_on_of_nodup_map R.tables.nodup m c (b.symm.trans (congrArg (·.id) e).symm), asHashed_base e, ← append_assoc, ← map_append]
      exact mem_append_left _ (mem_map_of_mem (by simpa [or_comm] using a))
    have fixed {Ω Ω'} k := o.fixed R.tables R.sub.subset (rooted_same (θ := θ) (Ω := Ω) (Ω' := Ω') R.tables u' k)
    refine (lead ((x, ids s), k) h fun _ h => goes_run far few R o h stable low).then fun cs d w ⟨c, Ω₁, a, h⟩ => ?_
    refine (ih { R with sub := (sublist_append_right ..).trans R.sub, roots y m := R.roots y (.tail _ m), due y m := R.due y (.tail _ m)
                        outputs y m := R.outputs y (mem_append_right _ m) } o.next h (fun y m k => u' y m (mem_of_mem_filter k))
      (fun _ _ k i p => R.ref ▸ (fixed k i ((of_decide_eq_true p).imp_right fun h => ((sublist_append_right ..).map _).subset h)).symm)
      (c ▸ low)).then fun cs' d w ⟨Ω', H', K', b, h⟩ => .pure ⟨Ω', H', K', fun y m => (b y (by simp [m])).trans (a y m), h.mono ?_⟩
    rintro - ⟨⟨p, q, r⟩, t⟩; rw [R.ref] at q r t ⊢
    exact ⟨p, forall_mem_cons.2 ⟨⟨fun v m => (q v m).mono (by simp) fun p a i c => fixed b i (o.reads _ (by simp; exact .inr ⟨v, m, _, _, a⟩) i c),
      o.met R.tables R.sub.subset (rooted_same R.tables u' b) (R.due x (by simp)) r⟩,
      fun y m => (t y m).imp_left fun k v n => (k v n).mono (by simp) fun _ _ _ _ => rfl⟩⟩
end Readable.Direct
