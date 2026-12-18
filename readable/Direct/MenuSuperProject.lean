-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Queries, keys and values of the hybrid family, and its heads' output. -/
import Direct.MenuSuperKit
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open Readable.Menu.Hybrid
open Nemotron (laid prescribed cell tok each roundRule rounded)
open KL.Super (clampRules clamped timesCoded afterNarrow)
open KL.Super.Hybrid (Source d query keyHead attended ending switch)
open KL.Super.Hybrid (AttentionRules.heads AttentionRules.mixed AttentionRules.update)
open KL.Super.Axis (byte)
open Nemotron.Axis (c)
open scoped Classical
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] {B : Batch} [S : Classy B] [Menu.Reach] {layer : String} {i : ℕ} [Y : LayerNo layer i] {st : List String}
  {x : Both} {H : Known} {w : String → Tensor.V} {old into : Menu.Stream.V} {r : Source} {tabs : List Tab}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
local notation "ι" => (256 + (i + 1) : ℕ)
local notation "κ" => under i "attention" st
local notation "ζ" => zone layer "attention"
local notation "μ" => kindOf layer "attention"
omit Y in
theorem Does.keep {K Z D p c g a name} (S : Berth K Z D (Part.V.grid p) c g) (n) (z : Spec.Cell → Spec.Ex) (o : K.stored n) (e : K.sums (z c) = z c ∧ (z c).free ⊆ varsOf c.ixs) :
    Does (Part.store.V p name a) fun y l => Bordered y (Grid.sized.V p.grid) ∧ Tends S (fun x => Zoned Z x D a ((z c).val x.W)) l [n] { zero := [.leaf n c.ixs - z c] } {} (S.Named · n y) :=
  Does.store S n _ o e.2 fun _ _ k => e.1.symm ▸ k.1
omit Y in
theorem form_clamped {K : Masks} {c f a b} : K.sums (clamped c f a b) = clamped c f a b ∧ (clamped c f a b).free ⊆ varsOf c.ixs := ⟨by simp [clamped], by frees [clamped]⟩
omit Y in
theorem form_rounded {K : Masks} {c f a b} : K.sums (rounded c f a b) = rounded c f a b ∧ (rounded c f a b).free ⊆ varsOf c.ixs := ⟨by simp [Nemotron.rounded], by frees [Nemotron.rounded]⟩
macro "within" : tactic => `(tactic| simp +contextual [List.subset_def, or_imp])
theorem fit_attention (h : PlainWording x) : Fit' κ ζ x (qD :: hD :: cD :: bD :: dD :: tileSeats B) :=
  (((((Fit'.seats (fun e _ => switch_is h "attention" (by decide) e) fun q k => by
    have := named k; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega).cons h.gate_wide.masked).plain _ _).plain _ _).cons h.gate_keyHead.masked).cons h.gate_query0.masked
instance : (zone layer "attention").Marks queries := by unfold queries; exact inferInstanceAs (Zone.Marks _ [boundedOf "query0" 4, _, boundedOf "key_head" 32])
instance : (zone layer "attention").Marks [Bounds.keyHead] := inferInstanceAs (Zone.Marks _ [boundedOf "key_head" 32])
variable (B i r)
def queryTab : Tab := let t := KL.Super.Hybrid.AttentionRules.queries B ι
  prescribed t 25 0 (clampRules t 0 9 11 4 (timesCoded ι (r.features B) "q" (each AttentionRules.heads) d))
def keyTab : Tab := let t := KL.Super.Hybrid.AttentionRules.keys B ι
  prescribed t 82 2 (clampRules t 0 18 12 10 (KL.Super.times ι (r.x B) "k" (each [keyHead, c]) d) ++ clampRules t 41 18 14 8 (KL.Super.times ι (r.x B) "v" (each [keyHead, c]) d))
def projections : List Spec.Ex := let q := KL.Super.Hybrid.AttentionRules.queries B ι; let k := KL.Super.Hybrid.AttentionRules.keys B ι
  [KL.Super.stored B ι "attention/project/q" AttentionRules.heads - clamped q 0 9 11, KL.Super.stored B ι "attention/project/k" [keyHead, c] - clamped k 0 18 12,
    KL.Super.stored B ι "attention/project/v" [keyHead, c] - clamped k 41 18 14]
abbrev queryGroups : List Axes := Seats.groups B ++ [qD, hD, cD].map (·.2)
abbrev keyGroups' : List Axes := Seats.groups B ++ [hD, cD].map (·.2)
variable {B i r}
variable (B layer i w old r) in
/-- What attention reads. -/
def Attending' (x : Both) : Prop :=
  PlainWording x ∧ Weights layer i w x ∧ Entered B ζ μ old r x
theorem Does.projected (o : (∀ k ∈ ["q", "k", "v"], "attention/project/" ++ k ∈ st) ∧ ∀ k ∈ ["queries", "keys"], "attention/project/" ++ k ∉ st)
    (tq : (κ).tab (queryTab B i r) ∈ tabs ∧ (κ).tab (keyTab B i r) ∈ tabs) (h : ∀ x, H x → Attending' B layer i w old r x) :
    Does (projected.V μ w old) fun y l => ((∀ v ∈ l, v.Inside) ∧ Bordered y.1 ((μ).tokens ++ (queries ++ entries))) ∧
      Tells H l (["queries", "q", "keys", "k", "v"].map (cell ι <| "attention/project/" ++ ·))
        (fun x => Dimmed κ x (queryTab B i r).own ∧ Dimmed κ x (keyTab B i r).own ∧ ∀ z ∈ projections B i, x.Zero ((κ).rule z)) tabs fun x =>
        NamedOn x (cell ι "attention/project/q") (queryGroups B) ((μ).tokens ++ (queries ++ entries)) y.1 ∧
        NamedOn x (cell ι "attention/project/k") (keyGroups' B) ((μ).tokens ++ Bounds.keyHead :: entries) y.2.1 ∧
        NamedOn x (cell ι "attention/project/v") (keyGroups' B) ((μ).tokens ++ Bounds.keyHead :: entries) y.2.2 := by
  simp only [List.forall_mem_cons, String.reduceAppend] at o
  have fit x k {D} (s : D ⊆ qD :: hD :: cD :: bD :: dD :: tileSeats B := by within) : Fit' κ ζ x D := (fit_attention (h x k).1).mono s
  unfold Hybrid.projected.V
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, LawfulMonad.pure_bind]
  refine (Does.byToken ζ (cell ι "attention/project/queries") (queryGroups B) 0 (by exact ⟨List.cons_ne_nil _ _, by computes⟩) (by computes)).bind fun t l0 ⟨L, N⟩ => ?_
  have S1 := Berth.each (K := κ) (Z := ζ) (n := cell ι "attention/project/queries") [qD, hD, cD] N.on.fair (.of_eq N.sized) (Dict.valid _) (.of_eq (by rfl)) plainly (by simp [SuperCut.underBy, cell, o]) (by simp [Dict.vars])
  refine Does.bind (Tending.clamp (S := S1) (H := H) (z := timesCoded ι (r.features B) "q" (each AttentionRules.heads) d) N.fielded (by decide) ⟨?_, fun x _ k => ?_⟩) fun a l1 T1 =>
    (Does.keep S1 (cell ι "attention/project/q") (clamped · 0 9 11) (by simp [SuperCut.underBy, cell, o]) form_clamped).bind fun q l2 ⟨bq, T2⟩ =>
    (Does.byToken ζ (cell ι "attention/project/keys") (keyGroups' B) 2 (by exact ⟨List.cons_ne_nil _ _, by computes⟩) (by computes)).bind fun u l3 ⟨L', N'⟩ => ?_
  · frees [timesCoded, KL.Super.times, Source.features, AttentionRules.heads, Dict.vars, List.map]
  · exact Weighs.onto [bD, dD] [qD, hD, cD] _ [qD, hD, cD, bD, dD] ((h x k).2.1.nth 14) (h x k).2.2.features.on ((h x k).2.2.features.axes _ (by simp [Dict.axes]; rfl)) rfl (by simp) (Dict.valid _) (fit x k)
  have S2 := Berth.each (K := κ) (Z := ζ) (n := cell ι "attention/project/keys") [hD, cD] N'.on.fair (.of_eq N'.sized) (Dict.valid _) (.of_eq (by rfl)) plainly (by simp [SuperCut.underBy, cell, o]) (by simp [Dict.vars])
  have feeds key (W : ∀ x, H x → Weighs ζ x ⟨.weight, ι, key⟩ ([hD, cD, dD].map (·.2)) (w key)) : Feeds S2 H (times.V old.x (w key)) (KL.Super.times ι (r.x B) key (each [keyHead, c]) d) :=
    ⟨by frees [KL.Super.times, Source.x, Dict.vars, List.map], fun x _ k => Weighs.onto [dD] [hD, cD] _ [hD, cD, dD] (W x k) (h x k).2.2.value.on ((h x k).2.2.value.axes _) rfl (by simp) (Dict.valid _) (fit x k)⟩
  refine Does.bind (Tending.clamp (p := Part.part.V u "k") (S := S2) N'.fielded.left.part (by decide) (feeds "k" fun x k => (h x k).2.1.nth 15)) fun a' l4 T4 =>
    (Does.keep S2 (cell ι "attention/project/k") (clamped · 0 18 12) (by simp [SuperCut.underBy, cell, o]) form_clamped).bind fun k l5 ⟨_, T5⟩ =>
    Does.bind (Tending.clamp (p := Part.part.V u "v") (S := S2) (f := 41) (N'.fielded.right (by decide)).part (by decide) (feeds "v" fun x k => (h x k).2.1.nth 16)) fun a'' l6 T6 =>
    (Does.keep S2 (cell ι "attention/project/v") (clamped · 41 18 14) (by simp [SuperCut.underBy, cell, o]) form_clamped).bind fun v l7 ⟨_, T7⟩ => .pure ⟨⟨?_, N.sized ▸ bq⟩, ?_⟩
  · simp only [List.forall_mem_append]; exact ⟨L.inside S1, T1.calm, T2.calm, L'.inside S2, T4.calm, T5.calm, T6.calm, T7.calm, nofun⟩
  obtain ⟨l3, rfl, L'⟩ := L'; have T3 := L' _ _ _ _ S2 fun _ => True
  refine Tells.recast (L.table N S1 T1 (by decide) (fun x k => ⟨fit x k, fun _ => k⟩) (fun _ => ⟨tq.1, List.nil_subset _⟩) (T2.ahead (fun x k => ⟨k.2.2.1, k.2.2.2.1⟩)
    (S2.table ⟨N'.width, by decide⟩ (fun x k => fit x k.1.1) (T3.ahead (fun x k => ⟨k.2.2, trivial⟩) (T4.ahead (fun x k => ⟨k.1.2.2, k.1.1.1.1⟩)
    (T5.ahead (fun x k => ⟨k.1.1.2.2, k.2.1⟩) (T6.ahead (fun x k => ⟨k.1.1.1.2.2, k.1.1.1.1.1.1⟩) (T7.ahead (fun x k => ⟨k.1.1.1.1.2.2, k.2.1⟩)
    (.nil fun x k => ⟨N.sized ▸ k.1.1.1.1.1.1.2.named, N'.sized ▸ k.1.1.2.named, N'.sized ▸ k.2.named⟩)))))) fun e =>
    S2.pins tq.2 ⟨rfl, N'.width.symm⟩ _ .rfl (List.forall_mem_append.2 ⟨T3.free, List.forall_mem_append.2 ⟨T4.free, T6.free⟩⟩) (fun x k => fit x k.1.1) fun x k _ s y η e' p i z =>
      at_both (T3.pin e (by within) (List.nil_subset _) s trivial y p i z).2 (at_both (T4.pin e (by within) (List.nil_subset _) s k.1.1 y p i z).2
        (T6.pin e (by within) (List.nil_subset _) s k.1.1 y p i z).2)))) .rfl fun x _ => ?_
  simp only [queryTab, keyTab, prescribed, projections, known_zero, dimmed_laid (w := 82), List.forall_mem_append, List.forall_mem_cons]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, _⟩ => ⟨a, ⟨⟨c, d⟩, e, g⟩, b.1, f.1, h⟩, fun ⟨a, ⟨⟨c, d⟩, e, g⟩, b, f, h⟩ => ⟨a, ⟨b, nofun⟩, c, d, e, ⟨f, nofun⟩, g, h, trivial⟩⟩
omit Y in
theorem suits {C : KL.Super.Cut} {j scope code out kind} (c : C ∈ [afterNarrow, KL.Super.afterExperts, KL.Super.afterWide])
    (o : scope ++ "sums" ∈ st ∧ ∀ k ∈ ["rest", "root", "factor"], scope ++ k ∉ st) : Suits (KL.Super.Hybrid.site j scope C code out) B (under i kind st) C channels := by
  refine ⟨rfl, ?_, Dict.valid (rowDict B), by rw [S.channels]; exact ⟨List.cons_ne_nil _ _, rfl⟩, ?_, plainly, ⟨decide_eq_true o.1, fun k m e => o.2 k m (of_decide_eq_true e)⟩, (by decide : 6 ≠ 94), List.nil_subset _⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c <;> rcases c with rfl | rfl | rfl <;> first | exact ⟨by decide, (by decide : 1 < KL.Super.streamBox.held ∧ 0 < KL.Super.streamBox.excess)⟩ | (rw [S.channels]; computes)
omit Y in
theorem middle_facts {K : Masks} : K.sums (KL.Super.Hybrid.middle B i).step = (KL.Super.Hybrid.middle B i).step ∧ (KL.Super.Hybrid.middle B i).step.free ⊆ varsOf (tok B []) := by
  open KL.Super.Hybrid in
  cases i <;> exact ⟨by simp [KL.Super.Hybrid.middle, KL.Super.Hybrid.after, ofMiddle, ofStream, switch, KL.Menu.word, Site.step],
    by frees [KL.Super.Hybrid.middle, KL.Super.Hybrid.after, ofMiddle, ofStream, switch, KL.Menu.word, Site.step, KL.Super.Hybrid.Site.words]⟩
variable (B i) in
def averageTab (further spare : ℕ) (z : Spec.Ex) : Tab := let t := AttentionRules.mixed B ι
  prescribed t (56 + further) spare [roundRule t 0 (55 + further) (41 + further) z]
/-- The heads' output is rounded, and the block ends. -/
theorem averaged {sums z further spare} (e : spareOf (queries ++ entries).dropLast (56 + further) = spare) (c : Coded into.table tokens)
    (o : (∀ k ∈ ["average/o", "add/sums"], "attention/" ++ k ∈ st) ∧ ∀ k ∈ ["average/table", "add/rest", "add/root", "add/factor"], "attention/" ++ k ∉ st)
    (tq : (κ).tab (averageTab B i further spare z) ∈ tabs ∧ (κ).tab ((attended (i + 1)).rest B) ∈ tabs)
    (free : z.free ⊆ varsOf (tok B AttentionRules.heads) ∧ r.step.free ⊆ varsOf (tok B [])) (plain : (κ).sums r.step = r.step)
    (h : ∀ x, H x → Attending' B layer i w old r x ∧ Target B into (cell (i + 1) "stream") (cell (i + 1) "stream/x") x ∧
      Zoned ζ x ([qD, hD, cD] ++ Seats.dict B) sums (((κ).sums z).val x.W)) : let s := attended (i + 1)
    Ends B into H (averaged.V μ w sums further old into) (cell ι "attention/average/table" :: cell ι "attention/average/o" :: cutNames s)
      (fun x => Dimmed κ x (averageTab B i further spare z).own ∧
        x.Zero ((κ).rule (KL.Super.stored B ι "attention/average/o" AttentionRules.heads - rounded (AttentionRules.mixed B ι) 0 (55 + further) (41 + further))) ∧
        Dimmed κ x (s.rules B (KL.Super.Hybrid.added B ι "o" r (AttentionRules.update B ι)) (KL.Super.Hybrid.least afterNarrow ι "o"))) tabs
      (switch (i + 1) "attention" * s.step B) (switch (i + 1) "attention" * s.marker B) := by
  simp only [List.forall_mem_cons, String.reduceAppend] at o
  have fit x k {D} (s : D ⊆ qD :: hD :: cD :: bD :: dD :: tileSeats B := by within) : Fit' κ ζ x D := (fit_attention (h x k).1.1).mono s
  unfold Ends Hybrid.averaged.V
  refine (Does.byToken ζ (cell ι "attention/average/table") (queryGroups B) spare (by exact ⟨List.cons_ne_nil _ _, by computes⟩) (by exact e) (by simp)).bind fun t l0 ⟨L, N⟩ => ?_
  have S1 := Berth.each (K := κ) (Z := ζ) (n := cell ι "attention/average/table") [qD, hD, cD] N.on.fair (.of_eq N.sized) (Dict.valid _) (.of_eq (by rfl)) plainly (by simp [SuperCut.underBy, cell, o]) (by simp [Dict.vars])
  refine Does.bind (Tending.round (S := S1) (H := H) (z := z) (show 56 + further = 55 + further + 1 by omega ▸ N.fielded) (by omega) ⟨free.1, fun x _ k => (h x k).2.2⟩) fun a l1 T1 =>
    (Does.keep S1 (cell ι "attention/average/o") (rounded · 0 (55 + further) (41 + further)) (by simp [SuperCut.underBy, cell, o]) form_rounded).bind fun q l2 ⟨bq, T2⟩ =>
    (ended (K := κ) (Z := ζ) (j := ι) (scope := "attention/add/") (H := fun x => H x ∧ S1.Named x (cell ι "attention/average/o") q) (z := AttentionRules.update B ι) (suits (by simp) (by simp [o])) c (bare_eq Names.bare) ⟨?_, free.2⟩ plain (Dict.valid _)
      fun x k => ⟨⟨fit x k.1, (h x k.1).2.1, (h x k.1).1.1.number (key := "super/start_count") (by simp [modelNumbers])⟩, (h x k.1).1.2.2, ?_,
        List.forall_mem_cons.2 ⟨(h x k.1).1.2.1.nth 18, List.forall_mem_singleton.2 ((h x k.1).1.2.1.nth 19)⟩⟩).mono fun s l3 ⟨⟨i3, b⟩, T3⟩ => ⟨⟨?_, b⟩, ?_⟩
  · frees [AttentionRules.update, KL.Super.times, KL.Super.stored, AttentionRules.heads]
  · exact Weighs.onto [qD, hD, cD] [dD] _ [dD, qD, hD, cD] ((h x k.1).1.2.1.nth 17) k.2.on
      ((Local.mk k.2.on (N.sized ▸ bq) (N.sized ▸ k.2.named.off) : Local ζ μ x _ _ q _).axes _ rfl) rfl (by simp) (Dict.valid _) (fit x k.1)
  · simp only [List.forall_mem_append]; exact ⟨L.inside S1, T1.calm, T2.calm, i3⟩
  rw [← List.append_nil l3]
  exact Tells.recast (L.table N S1 T1 (by simp [widthOf]) (fun x k => ⟨fit x k, fun _ => k⟩) (fun _ => ⟨tq.1, List.nil_subset _⟩) (T2.ahead (fun x k => ⟨k.2.2.1, k.2.2.2.1⟩)
    (T3.append (fun x k => ⟨k.1.1, k.2⟩) (List.cons_subset.2 ⟨tq.2, List.nil_subset _⟩) (.nil fun _ => And.right)))) .rfl fun x _ => by
      simp only [known_zero, List.forall_mem_singleton, and_true]; rfl
end Readable.Direct.Super
