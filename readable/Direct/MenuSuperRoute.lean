-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The router of the hybrid family's experts. -/
import Direct.MenuSuperProject
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open Readable.Menu.Hybrid
open Nemotron (laid prescribed cell tok each roundRule rounded)
open KL.Super.Hybrid (Source ExpertRules.data d)
open KL.Super.Hybrid.ExpertRules (router high low edgeAt shares ratio hot share every score which)
open KL.Super (sigmoid)
open scoped Classical
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] {B : Batch} [S : Classy B] [Menu.Reach] {layer : String} {i : ℕ} [Y : LayerNo layer i] {st : List String}
  {x : Both} {H : Known} {w : String → Tensor.V} {r : Source} {tabs : List Tab}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
local notation "ι" => (256 + (i + 1) : ℕ)
local notation "κ" => under i "experts" st
local notation "ζ" => zone layer "experts"
local notation "μ" => kindOf layer "experts"
abbrev pickAxis : Axis := boundedOf "pick" Depth.picks.2
abbrev expertAxis : Axis := boundedOf "expert" 64
omit Y in
include S in
theorem choice_perm {m : Menu.View} {a b} : (card :: [] ++ [m.slot, span] ++ [a] ++ [b] ++ [Model.pos]).Perm (m.tokens ++ [a, b]) := by
  rw [Menu.View.tokens, S.position]; exact .cons _ (.cons _ (.cons _ (List.perm_middle (l₁ := [a, b]) (l₂ := []))))
omit Y in
theorem axes_berth {K Z G t c g} (s : Berth K Z G t c g) {A} (e : (Grid.sized.V t).Perm A) {E : Dict} (p : (Readable.bare A).Perm E.axes) (u) : u ∈ Grid.axes.V t ↔ u ∈ E.axes := by
  rw [← s.sized]; exact ((e.map _).trans p).mem_iff
include Y in
theorem bare_kind {A} (E : Dict) (e : Readable.bare A = E.axes) : (Readable.bare ((μ).tokens ++ A)).Perm (E ++ Seats.dict B).axes := by
  rw [bare_append, Inner.tokens (Z := ζ), e, axes_append]; exact List.perm_append_comm.trans (tok_axes.symm.append_left _)
include Y in
/-- A rule on a sum over one more axis of the table. -/
theorem wears_pick {t a u} (q : (Grid.sized.V t).Perm ((μ).tokens ++ [pickAxis, u])) (h : Wears a (Grid.sized.V t)) {v C} (V : Dict.Valid ((v, Readable.bare C) :: pD :: Seats.dict B)) :
    Wears (Tensor.summed.V a C - 1) ((μ).tokens ++ [pickAxis]) :=
  .sub_left ((h.sub fun _ k => q.symm.subset ((List.mem_append.1 k).elim (List.mem_append_left _) fun k => List.mem_append_right _ (List.mem_singleton.1 k ▸ .head _))).summed V.proper
    fun _ k _ c => (List.nodup_append.1 V.nodup).2.2 _ c _ ((bare_kind [pD] rfl).subset (mem_bare k)) rfl) .ofNat
omit Y in
theorem zoned_plane {Z G t c k} (h : SitsOn Z x G t c) (w : k < t.table.width) : Zoned Z x G (t.run k 1) ((c.plane k).val x.W) := (Zoned.run h w).congr fun _ _ _ _ => by simp
omit Y in
theorem dark_form {Z : Zone} {t a} (A) [Z.Marks A] (f : FormOn t a) (G : a.Fair) (s : A ⊆ Grid.sized.V t) : Dark Z x a (Readable.bare A) :=
  ((f.off G).mono fun _ _ c l => c (Alive.sub l s)).dark' fun _ => .inl
omit Y in
theorem free_one {n} {v : Var} (h : 3 < v.name ∧ v.name ≠ 23) (u) :
    u ∈ (.sum v ((⟨n, tok B [KL.Super.Hybrid.pick, v]⟩ : Spec.Cell).plane 0) - 1 : Spec.Ex).free ↔ u ∈ varsOf (tok B (Dict.vars [pD])) := by
  free_simp [Free.token, Dict.vars, List.map]
  exact ⟨fun ⟨a, b⟩ => a.imp_right (·.resolve_right b), fun a => ⟨a.imp_right .inl, by rintro rfl; rcases a with (a | a | a | a) | a <;> simp [a, Batch.card, Batch.slot, Batch.span, Spec.pos] at h⟩⟩
omit Y in
theorem one_sum {K Z a v z A} (h : Zoned Z x ([pD, (v, Readable.bare A)] ++ Seats.dict B) a ((Masks.sums K z).val x.W)) (V : Dict.Valid ((v, Readable.bare A) :: pD :: Seats.dict B))
    (o : Dark Z x a (Readable.bare A)) (f : Fit' K Z x ([pD, (v, Readable.bare A)] ++ Seats.dict B)) :
    Zoned Z x ([pD] ++ Seats.dict B) (Tensor.summed.V a A - 1) ((K.sums (.sum v z - 1)).val x.W) :=
  ((Zoned.sumK v (h.mono (List.Perm.swap ..).subset) V o (f.mono (List.Perm.swap ..).subset)).sub (.ofNat (k := 1))).congr fun _ _ _ _ => by rw [Masks.sums_sub, Ex.val_sub]; rfl
omit Y in
theorem dimmed_one {K c zs} : Dimmed K x (laid c 1 0 zs) ↔ (x.Bits (c, 1) ∧ Both.Dim K x (c, 1)) ∧ ∀ z ∈ zs, x.Zero (K.rule z) := by
  simp [masked_iff, Nemotron.laid, and_comm]
include Y
theorem Does.homeHot (o : "experts/choice0/table" ∉ st) (h : ∀ x, H x → PlainWording x) : Does (Hybrid.oneHot.V μ home) fun y l => (∀ v ∈ l, v.Inside) ∧
    Tells H l [cell ι "experts/choice0/table"] (Dimmed κ · (Nemotron.laid (high B ι) 1 0 [.sum Nemotron.Axis.home ((high B ι).plane 0) - 1])) tabs fun x =>
      Zoned ζ x ([pD, homeD] ++ Seats.dict B) y (((high B ι).plane 0).val x.W) ∧ Dark ζ x y pD.2 ∧ ∀ u, u ∈ y.axes ↔ u ∈ Dict.axes ([pD, homeD] ++ Seats.dict B) := by
  have fit x k {G} (s : G ⊆ _ := by within) : Fit' κ ζ x G := (fit_experts (B := B) (h x k)).mono s
  unfold Hybrid.oneHot.V narrowed.V
  refine .one (Does.tableOn (cell ι "experts/choice0/table") (Seats.groups B ++ [pD, homeD].map (·.2)) (Zone.Marks.sized ζ (A := [(μ).slot, span, pickAxis, home])).1.1
    (by simp [Unmasked, Model.pos, axis])) fun t ⟨N, sz, _⟩ => ?_
  have q : (Grid.sized.V t).Perm ((μ).tokens ++ [pickAxis, home]) := sz ▸ choice_perm
  have S1 := Berth.each (K := κ) (Z := ζ) (n := cell ι "experts/choice0/table") [pD, homeD] N.fair q (Dict.valid _) (.of_eq rfl) plainly (by simp [SuperCut.underBy, cell, o]) (by simp [Dict.vars])
  have on {x} (s : S1.Has x) := zoned_plane s.2 (k := 0) (N.width ▸ by decide)
  rw [show Grid.field.V t "on" = t.run 0 1 from N.field _]
  simp only [show home.masks.isEmpty = true from rfl, if_true]
  refine .one .ruled fun _ _ => ?_
  have V : Dict.Valid ((Nemotron.Axis.home, Readable.bare (Readable.bare [home])) :: pD :: Seats.dict B) := Dict.valid (homeD :: pD :: Seats.dict B)
  refine Does.pure (y := t.run 0 1) ⟨by simp [Event.Inside], Tells.recast (S1.table (w := 1) ⟨N.width, by decide⟩ (fun x k => fit x k) (.ruleK V.tail (.sum Nemotron.Axis.home ((high B ι).plane 0) - 1)
    ⟨by loose, (Exactly.tok lacks [pD] fun _ => .rfl).congr (free_one (by decide))⟩ (spans_kind [pD] (.of_eq rfl) .rfl) (fun x k => ⟨fit x k.1, wears_pick q (FormOn.run.wears (on k.2.2).fair) V, ?_⟩)
    (.nil fun x k => ⟨on k.2.2, dark_form [pickAxis] .run (on k.2.2).fair (by simp [sz]; exact .inr (.inr (.inr (.inl rfl)))), axes_berth S1 q (bare_kind _ rfl)⟩))
    (by simp [N.hashed])) .rfl fun x _ => by rw [dimmed_one, List.forall_mem_singleton, and_true]; rfl⟩
  exact one_sum (on k.2.2) V (.free (on k.2.2).fair (KindZone.all [home])) (fit x k.1 (G := [pD, homeD] ++ Seats.dict B))
theorem Does.expertHot (o : "experts/choice1/table" ∉ st) (h : ∀ x, H x → PlainWording x) : Does (Hybrid.oneHot.V μ expertAxis) fun y l => (∀ v ∈ l, v.Inside) ∧
    Tells H l [cell ι "experts/choice1/table"] (Dimmed κ · (Nemotron.laid (low B ι every) 1 0
      [.sum KL.Super.Hybrid.expert ((low B ι KL.Super.Hybrid.expert).plane 0) - 1, .sum every ((low B ι every).plane 0) - 1])) tabs fun x =>
      Zoned ζ x ([pD, eD] ++ Seats.dict B) y (((low B ι KL.Super.Hybrid.expert).plane 0).val x.W) ∧ Dark ζ x y eD.2 ∧ ∀ u, u ∈ y.axes ↔ u ∈ Dict.axes ([pD, eD] ++ Seats.dict B) := by
  let Z := (ζ).without ["expert"]; let allD : Var × Axes := (every, eD.2)
  have all : ∀ u ∈ eD.2, ∀ j, Z.live u j := List.forall_mem_singleton.2 (Zone.without_free (.head _))
  have : Z.Marks [pickAxis] := Zone.Marks.without (by simp [boundedOf, axis])
  have : Z.Marks eD.2 := .bare (show Bare [axis "expert" 64] from Names.bare) all
  have : Z.Marks [pickAxis, axis "expert" 64] := inferInstanceAs (Z.Marks ([pickAxis] ++ eD.2))
  have : Stands every eD.2 38 := stands
  have fit x k {G} (s : G ⊆ _ := by within) : Fit' κ ζ x G := (fit_experts (B := B) (h x k)).mono s
  have fit' x k : Fit' κ Z x ([pD, allD] ++ Seats.dict B) := ((Fit'.tokens (Z := Z) (fit x k (G := [])).1 fun q m => by
    have := named m; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega).free rfl all).cons (h x k).gate_pick.masked
  unfold Hybrid.oneHot.V narrowed.V
  refine .one (Does.tableOn (cell ι "experts/choice1/table") (Seats.groups B ++ [pD, allD].map (·.2)) (Zone.Marks.sized Z (A := [(μ).slot] ++ [span] ++ [pickAxis, axis "expert" 64])).1.1
    (by simp [Unmasked, Model.pos, axis])) fun t ⟨N, sz, _⟩ => ?_
  have q : (Grid.sized.V t).Perm ((μ).tokens ++ [pickAxis, axis "expert" 64]) := sz ▸ choice_perm
  have S1 := Berth.each (K := κ) (Z := Z) (n := cell ι "experts/choice1/table") [pD, allD] N.fair q (Dict.valid _) (.of_eq rfl) plainly (by simp [SuperCut.underBy, cell, o]) (by simp [Dict.vars, allD])
  have on {x} (s : S1.Has x) := zoned_plane s.2 (k := 0) (N.width ▸ by decide)
  have on' {x} (s : Spread x (cell ι "experts/choice1/table") (Seats.groups B ++ [pD, allD].map (·.2)) t) : Zoned ζ x ([pD, eD] ++ Seats.dict B) (t.run 0 1) (((low B ι KL.Super.Hybrid.expert).plane 0).val x.W) :=
    zoned_plane (s.on N.fair (spells_with [pD, eD] rfl fun _ => id) fun up v k b j lt l => S1.spans.1 up v k b j lt fun d _ => l d) (N.width ▸ by decide)
  have mark {x} {y : Atom.V} (p : ShowsOn y [expertAxis] fun _ => if true then 1 else 0) : Zoned ζ x ([pD, eD] ++ Seats.dict B) y fun _ => 1 :=
    .shows p (Zone.lights fun _ m => .inl (axes_mono (E := [eD]) (by within) (by simpa [Dict.axes] using m))) fun _ _ _ _ => by simp
  rw [show Grid.field.V t "on" = t.run 0 1 from N.field _]
  simp only [show expertAxis.masks.isEmpty = false from rfl, Bool.false_eq_true, if_false]
  have nar : Makes (marking.V [expertAxis] (fun _ => true) >>= fun y => Pure.pure (t.run 0 1 * y)) fun a => ∃ y : Atom.V, a = t.run 0 1 * y ∧ ShowsOn y [expertAxis] fun _ => if true then 1 else 0 :=
    (showsOn_marking (Zone.Marks.sized ζ).1).bind fun y p => .pure ⟨y, rfl, p⟩
  refine .one .ruled fun _ _ => .made nar ?_
  rintro _ ⟨y, rfl, p⟩
  refine .one .ruled fun _ _ => (Does.lift nar).mono ?_
  rintro _ _ ⟨rfl, y', rfl, p'⟩
  have V : Dict.Valid ((every, Readable.bare (Readable.bare [expertAxis])) :: pD :: Seats.dict B) := Dict.valid (allD :: pD :: Seats.dict B)
  have V' : Dict.Valid (eD :: pD :: Seats.dict B) := Dict.valid _
  have ex := Exactly.tok (K := κ) (B := B) lacks [pD] fun _ => .rfl
  refine ⟨by simp [Event.Inside], Tells.recast (S1.table (w := 1) ⟨N.width, by decide⟩ fit' (.ruleK (Z := Z) V.tail (.sum every ((low B ι every).plane 0) - 1)
    ⟨by loose, ex.congr (free_one (by simp))⟩ (spans_kind [pD] (.of_eq rfl) .rfl) (fun x k => ⟨(fit' x k.1).mono (by within), wears_pick q (FormOn.run.wears (on k.2.2).fair) V, ?_⟩)
    (.ruleK (Z := ζ) V.tail (.sum KL.Super.Hybrid.expert ((low B ι KL.Super.Hybrid.expert).plane 0) - 1) ⟨by loose, ex.congr (free_one (by simp))⟩ (spans_kind [pD] (.of_eq rfl) .rfl)
      (fun x k => ⟨fit x k.1, wears_pick q (.mul_left (FormOn.run.wears (on k.2.2).fair) (.shows p) (.inl rfl) nofun) V', ?_⟩)
    (.nil fun x k => ⟨((on' k.2.1.1).mul (mark p')).congr fun _ _ _ _ => mul_one _, .right (on k.2.2).fair ((Off.shows p').dark' fun _ => .inl), fun u => mem_mul.trans ?_⟩)))
    (by simp [N.hashed])) .rfl fun x _ => by rw [dimmed_one, List.forall_mem_cons, List.forall_mem_singleton, and_true, and_comm (a := x.Zero _)]; rfl⟩
  · exact one_sum (on k.2.2) V (.free (on k.2.2).fair all) (fit' x k.1)
  · exact one_sum (((on' k.2.1.1).mul (mark p)).congr fun _ _ _ _ => mul_one _) V' (.right (on k.2.2).fair ((Off.shows p).dark' fun _ => .inl)) (fit x k.1)
  · refine (or_iff_left_of_imp fun m => ?_).trans (axes_berth S1 q (bare_kind [pD, allD] rfl) u)
    exact (axes_berth S1 q (bare_kind [pD, allD] rfl) u).2 (axes_mono (E := [allD]) (by within) (List.mem_append_left [] (show u ∈ Readable.bare [expertAxis] from p'.1.1.1.1 ▸ m)))
omit Y in
theorem spare_masked {a : Axis} {k} (h : a.masks.isEmpty = false) : spareOf [a] k = (4 - k % 4) % 4 := by
  have (n : ℕ) : firstSlot [a] n = 1 := by simp [firstSlot, List.findIdx_cons, h]
  by_cases e : k % 4 = 0 <;> simp [spareOf, this, roundUp, ceilDiv, volume, List.find?_cons, e] <;> omega
omit Y in
theorem spare_quad {A : Axes} {n} (h : 4 ∣ n) : spareOf A n = 0 := by
  have (v : ℕ) : roundUp n (4 / v.gcd 4) = n := by
    have d : 4 / v.gcd 4 ∣ 4 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)
    have p := Nat.pos_of_dvd_of_pos d (by decide); obtain ⟨c, rfl⟩ := d.trans h
    rw [roundUp, ceilDiv, Nat.add_sub_assoc p, Nat.mul_add_div p, Nat.div_eq_of_lt (by omega), add_zero, mul_comm]
  simp only [spareOf, this, Nat.sub_self]
omit Y in
theorem form_curve {K : Masks} {C : KL.Super.Curve} {c f} : K.sums (C.out c f) = C.out c f ∧ (C.out c f).free ⊆ varsOf c.ixs :=
  ⟨by simp [KL.Super.Curve.out, Nemotron.Pieces.pick], by frees [KL.Super.Curve.out, Nemotron.Pieces.pick]⟩
omit Y in
theorem zoned_count {y} (q : Based ExpertRules.data x.W) (s : ShowsOn y [home, expertAxis] fun η => index (Readable.bare [home, expertAxis]) η) :
    Zoned ζ x ([homeD, eD] ++ Seats.dict B) y ((datum "super/count" [Nemotron.Axis.home, KL.Super.Hybrid.expert]).val x.W) :=
  .shows s (Zone.lights fun _ m => .inl (axes_mono (E := [homeD, eD]) (by within) m)) fun η e m _ => by
    have := q.data _ (.head _) [e Nemotron.Axis.home, e KL.Super.Hybrid.expert] (.cons (m.ok _) (.cons (m.ok _) .nil))
    rw [show Readable.bare [home, expertAxis] = homeD.2 ++ eD.2 from rfl, index_append, ← m.get (v := Nemotron.Axis.home) (by simp), ← m.get (v := KL.Super.Hybrid.expert) (by simp),
      show Readable.volume eD.2 = 64 from rfl]
    simp [datum, each, this]
omit Y in
/-- Experts by their owners. -/
theorem owned {a f} (h : Zoned ζ x ([pD, homeD, eD] ++ Seats.dict B) a f) (e : ∀ u, u ∈ a.axes ↔ u ∈ Dict.axes ([pD, homeD, eD] ++ Seats.dict B)) :
    Zoned ζ x ([ownD, eD, pD] ++ Seats.dict B) (Tensor.rename.V a [home] [owner]) f ∧ ∀ u, u ∈ (Tensor.rename.V a [home] [owner]).axes ↔ u ∈ Dict.axes ([ownD, eD, pD] ++ Seats.dict B) := by
  have V : Dict.Valid (homeD :: ([pD, eD] ++ Seats.dict B)) := Dict.valid _
  have off u (m : u ∈ Dict.axes ([pD, eD] ++ Seats.dict B)) : newName [home] [owner] u = u :=
    (newName_cases _ _ u).resolve_right fun k => (List.nodup_append.1 V.nodup).2.2 _ (List.of_mem_zip k).1 u m rfl
  have on : newName [home] [owner] home = owner := by simp [newName]
  have key y (m : y ∈ [pD, eD] ++ Seats.dict B) : y.2.map (newName [home] [owner]) = y.2 := (List.map_congr_left fun u k => off u (List.mem_flatMap.2 ⟨y, m, k⟩)).trans (List.map_id _)
  refine ⟨h.rename (show Bare [home] from Names.bare) (show Bare [owner] from Names.bare) (List.forall_mem_singleton.2 rfl) (fun y m => ?_)
    fun p m j _ => KindZone.all [home] (by decide +kernel) _ (List.of_mem_zip m).1 j, fun u => (mem_rename Names.bare Names.bare).trans ?_⟩
  · show (y.1, y.2.map (newName [home] [owner])) ∈ _
    obtain rfl | m : y = homeD ∨ y ∈ [pD, eD] ++ Seats.dict B := List.mem_cons.1 ((List.Perm.swap ..).subset m)
    · rw [List.map_singleton, on]; exact .head _
    · rw [key y m]; exact .tail _ ((List.Perm.swap ..).subset m)
  have a v : v ∈ Dict.axes ([pD, homeD, eD] ++ Seats.dict B) ↔ v = home ∨ v ∈ Dict.axes ([pD, eD] ++ Seats.dict B) := by simp [Dict.axes, or_left_comm]
  have b v : v ∈ Dict.axes ([ownD, eD, pD] ++ Seats.dict B) ↔ v = owner ∨ v ∈ Dict.axes ([pD, eD] ++ Seats.dict B) := by simp [Dict.axes, or_left_comm]
  simp only [e, a, b, or_and_right, exists_or, exists_eq_left, on]
  exact or_congr eq_comm ⟨fun ⟨v, m, k⟩ => k ▸ (off v m).symm ▸ m, fun m => ⟨u, m, off u m⟩⟩
omit Y in
theorem free_shares : (Ex.sums [Nemotron.Axis.home, KL.Super.Hybrid.expert] (hot B ι * score B ι)).free ⊆ varsOf (tok B (Dict.vars [pD])) ∧
    (Ex.sums [Nemotron.Axis.home, KL.Super.Hybrid.expert] (hot B ι * Nemotron.weights ι "expert_scale" which) + 1024).free ⊆ varsOf (tok B (Dict.vars [pD])) := by
  constructor <;> frees [hot, high, low, score, which, KL.Super.entry, KL.Super.stored, Dict.vars, List.map]
omit Y in
theorem free_top (v) : v ∈ (.sum KL.Super.Hybrid.pick (hot B ι) - (router B ι).plane 155 : Spec.Ex).free ↔ v ∈ varsOf (tok B (Dict.vars [homeD, eD])) := by
  frees [hot, high, low, router, KL.Super.entry, Dict.vars, List.map]
def routeKeys : List String := ["route/table", "route/score", "route/words", "choice0/table", "choice1/table", "shares/words", "shares/ratio"]
variable (B i r) in
def routerTab : Tab := (KL.Super.Hybrid.ExpertRules.tabs B ι r)[1]'(of_decide_eq_true rfl)
set_option maxHeartbeats 800000 in
/-- **The picks as one-hots, and their shares.** -/
theorem Does.route {y : Atom.V} {step coded} (o : "experts/route/score" ∈ st ∧ ∀ k ∈ routeKeys.erase "route/score", "experts/" ++ k ∉ st)
    (tab : (κ).tab (routerTab B i r) ∈ tabs)
    (h : ∀ x, H x → (PlainWording x ∧ Based ExpertRules.data x.W ∧ Weights layer i w x) ∧ Local ζ μ x (rowDict B) channels y ((r.x B).val x.W) ∧
      Zoned ζ x (Seats.dict B) step (((KL.Super.Hybrid.ExpertRules.small (ι)).step B).val x.W)) :
    Does (route.V μ w y step) fun z l => (∀ v ∈ l, v.Inside) ∧ Tells H l (routeKeys.map (cell ι <| "experts/" ++ ·))
      (fun x => Dimmed κ x (routerTab B i r).own ∧ ∀ R ∈ (KL.Super.Hybrid.ExpertRules.others B ι r coded).extract 1 6, Dimmed κ x R) tabs
      fun x => (Zoned ζ x ([ownD, eD, pD] ++ Seats.dict B) z.1 ((hot B ι).val x.W) ∧ ∀ u, u ∈ z.1.axes ↔ u ∈ Dict.axes ([ownD, eD, pD] ++ Seats.dict B)) ∧
        Zoned ζ x (pD :: Seats.dict B) z.2 ((share B ι).val x.W) ∧ Dark ζ x z.2 pD.2 := by
  simp only [routeKeys, String.reduceEq, List.erase_cons, beq_iff_eq, if_true, if_false, List.forall_mem_cons, String.reduceAppend] at o
  have fit x k {G} (s : G ⊆ _ := by within) : Fit' κ ζ x G := (fit_experts (B := B) (h x k).1.1).mono s
  have wt x key (W : Weighs ζ x ⟨.weight, ι, key⟩ (List.map Prod.snd [homeD, eD]) (w key)) {G : Dict} (s : [homeD, eD] ⊆ G := by within) :
    Zoned ζ x G (w key) ((Nemotron.weights ι key which).val x.W) := W.on G _ (spells_each [homeD, eD] rfl s) (axes_mono s)
  have : (ζ).Marks expertAxes := inferInstanceAs ((ζ).Marks [home, expertAxis]); have : (ζ).Marks [Bounds.pick] := inferInstanceAs ((ζ).Marks [pickAxis])
  unfold Hybrid.route.V; simp only [bind_assoc, LawfulMonad.pure_bind]
  refine (Does.words ζ (cell ι "experts/route/table") (Seats.groups B ++ [homeD, eD].map (·.2)) 0 (spare_quad (by decide +kernel))).bind fun t l0 ⟨L0, N0⟩ => ?_
  have S0 := Berth.each (K := κ) (Z := ζ) (n := cell ι "experts/route/table") [homeD, eD] N0.on.fair (N0.sized ▸ wordAxes_perm) (Dict.valid _) (.of_eq (by rfl)) plainly
    (by simp [SuperCut.underBy, cell, o]) (by simp [Dict.vars])
  refine Does.bind (Tending.curve (S := S0) (H := H) (z := Nemotron.weights ι "router_scale" which * KL.Super.times ι (r.x B) "router" which d) N0.fielded.left (by decide +kernel)
      ⟨by frees [KL.Super.times, Source.x, which, Dict.vars, List.map], fun x _ k => (wt x "router_scale" ((h x k).1.2.2.nth 21)).mul
        (Weighs.onto (K := κ) (z := r.x B) [dD] [homeD, eD] _ [homeD, eD, dD] ((h x k).1.2.2.nth 20) (h x k).2.1.on ((h x k).2.1.axes _) rfl (by simp) (Dict.valid _) (fit x k))⟩) fun a l1 T1 =>
    (Does.keep S0 (cell ι "experts/route/score") (sigmoid.out · 0) (by simp [SuperCut.underBy, cell, o])
      form_curve).bind fun sc l2 ⟨_, T2⟩ =>
    (Does.words ζ (cell ι "experts/route/words") (Seats.groups B ++ ([] : Dict).map (·.2)) 2 (by computes)).bind fun u l3 ⟨L3, N3⟩ =>
    .made (showsOn_counting (Zone.Marks.sized ζ).1) fun ct pc => ?_
  have empty {v : Part.V} {n fs sp} (N : Lain v (wordAxes μ []) fs sp true) (o : ¬(κ).stored n) := Berth.each (K := κ) (Z := ζ) (n := n) [] N.on.fair (N.sized ▸ wordAxes_perm) (Dict.valid _) .rfl plainly o nofun
  have S3 := empty N3 (n := cell ι "experts/route/words") (by simp [SuperCut.underBy, cell, o])
  rw [show Grid.field.V u.grid (u.start ++ "edge") = u.grid.run 0 42 from N3.fielded.field _ (.head _)]
  let H₁ x := (H x ∧ S0.Named x (cell ι "experts/route/score") sc) ∧ S3.Has x
  refine Does.bind (Tending.hold (S := S0) (H := H₁) (f := 114) (z := 512 * (score B ι + 256 * Nemotron.weights ι "bonus" which) -
      datum "super/count" [Nemotron.Axis.home, KL.Super.Hybrid.expert] - ((edgeAt B ι).number 0 42 - .num (2 ^ 42))) (N0.fielded.right (by decide)) (by decide)
      ⟨by frees [score, KL.Super.stored, which, datum, edgeAt, KL.Super.entry, Dict.vars, List.map], fun x _ k => ?_⟩) fun mg l4 T4 =>
    (Does.homeHot (st := st) (tabs := tabs) (H := H) o.2.2.2.1 fun x k => (h x k).1.1).bind fun hi l5 ⟨i5, T5⟩ =>
    (Does.expertHot (st := st) (tabs := tabs) (H := H) o.2.2.2.2.1 fun x k => (h x k).1.1).bind fun lo l6 ⟨i6, T6⟩ => .one .ruled fun _ _ =>
    (Does.words ζ (cell ι "experts/shares/words") (Seats.groups B ++ [pD].map (·.2)) 3 (by exact spare_masked rfl)).bind fun s l7 ⟨L7, N7⟩ => ?_
  · have := k.1.2.on; have := wt x "bonus" ((h x k.1.1).1.2.2.nth 22) (G := [homeD, eD] ++ Seats.dict B); have := zoned_count (B := B) (layer := layer) (h x k.1.1).1.2.1 pc
    have := (Zoned.run k.2.2 (first := 0) (k := 42) (N3.width ▸ by decide)).mono (E := [homeD, eD] ++ Seats.dict B) (by within)
    exact .congr (by lit) fun _ _ _ _ => by simp [score, KL.Super.stored, datum, edgeAt, KL.Super.entry, Nemotron.weights, Dict.vars]
  have S7 := Berth.each (K := κ) (Z := ζ) (n := cell ι "experts/shares/words") [pD] N7.on.fair (N7.sized ▸ wordAxes_perm) (Dict.valid _) (.of_eq (by rfl)) plainly
    (by simp [SuperCut.underBy, cell, o]) (by simp [Dict.vars])
  let Hot x := Zoned ζ x ([pD, homeD, eD] ++ Seats.dict B) (hi * lo) ((hot B ι).val x.W) ∧ (Dark ζ x (hi * lo) pD.2 ∧ Dark ζ x (hi * lo) eD.2) ∧
    ∀ u, u ∈ (hi * lo).axes ↔ u ∈ Dict.axes ([pD, homeD, eD] ++ Seats.dict B)
  let H₂ x := (H x ∧ S0.Named x (cell ι "experts/route/score") sc) ∧ Hot x
  have across {x b z} (k : H₂ x) (p : Zoned ζ x ([homeD, eD] ++ Seats.dict B) b (((κ).sums z).val x.W)) : Zoned ζ x ([pD] ++ Seats.dict B) (Tensor.summed.V (hi * lo * b) expertAxes)
      (((κ).sums (.sums [Nemotron.Axis.home, KL.Super.Hybrid.expert] (hot B ι * z))).val x.W) :=
    have q := (k.2.1.mono (E := [homeD, eD] ++ ([pD] ++ Seats.dict B)) (by within)).mul (p.mono (by within))
    Zoned.sumsK [homeD, eD] q (Dict.valid _) (.of_eq rfl) ((Dark.free q.fair (KindZone.all [home])).append (Dark.sub (A := eD.2) (k.2.2.1.2.left p.fair) (by simp))) (fit x k.1.1)
  have run {x f n} (s : S7.Has x) (le : f + n ≤ 108 := by decide) := Zoned.run s.2 (first := f) (k := n) (N7.width ▸ le)
  refine Does.bind (Tending.hold (S := S7) (H := H₂) (f := 0) (z := .sums [Nemotron.Axis.home, KL.Super.Hybrid.expert] (hot B ι * score B ι)) (N7.fielded.pick [("score", 31)] 0) (by decide)
      ⟨(free_shares (i := i)).1, fun x _ k => across k k.1.2.on⟩) fun own l8 T8 =>
    Does.bind (Tending.hold (S := S7) (H := H₂) (f := 31) (z := .sums [Nemotron.Axis.home, KL.Super.Hybrid.expert] (hot B ι * Nemotron.weights ι "expert_scale" which) + 1024)
      (N7.fielded.pick [("scale", 11)] 31) (by decide) ⟨(free_shares (i := i)).2, fun x _ k =>
        ((across (z := Nemotron.weights ι "expert_scale" which) k (wt x "expert_scale" ((h x k.1.1).1.2.2.nth 23))).add ((Zoned.ofNat (k := 2)).pow (k := 10))).congr fun _ _ _ _ => rfl⟩) fun scale l9 T9 =>
    (Does.words ζ (cell ι "experts/shares/ratio") (Seats.groups B ++ ([] : Dict).map (·.2)) 2 (by computes)).bind fun v l10 ⟨L10, N10⟩ => ?_
  have S10 := empty N10 (n := cell ι "experts/shares/ratio") (by simp [SuperCut.underBy, cell, o])
  refine Does.bind (Tending.divide (S := S10) (H := fun x => H₂ x ∧ S7.Has x) (z := .num (2 ^ 24) * ((KL.Super.Hybrid.ExpertRules.small ι).step B * (KL.Super.Hybrid.ExpertRules.small ι).step B))
      (z' := .sum KL.Super.Hybrid.pick ((shares B ι).number 0 31)) N10.fielded (by decide) N10.on.hashed
      ⟨by frees [KL.Super.Hybrid.Site.step, KL.Super.Hybrid.Site.words, Dict.vars, List.map], fun x _ k => ?_⟩ ⟨by frees [shares, KL.Super.entry, Dict.vars, List.map], fun x _ k => ?_⟩) fun rt l11 T11 =>
    Does.bind (Tending.round (S := S7) (H := fun x => H₂ x ∧ S10.Has x) (f := 42) (z := (shares B ι).number 0 31 * ((shares B ι).number 31 11 - 1024) * (ratio B ι).number 0 40)
      (N7.fielded.pick [("value", 63)] 42) (by decide) ⟨by frees [shares, ratio, KL.Super.entry, Dict.vars, List.map], fun x p k => ?_⟩) fun sh l12 T12 => .pure ⟨?_, ?_⟩
  · have := (h x k.1.1.1).2.2; exact .congr (by lit) fun _ _ _ _ => by simp [KL.Super.Hybrid.Site.step]
  · rw [T8.known k.2 k.1]
    exact Zoned.sumK (A := [pickAxis]) _ ((run k.2).congr fun _ _ _ _ => by rw [Masks.sums_number]; rfl) (Dict.valid _)
      (dark_form [pickAxis] .run (run k.2).fair fun _ m => N7.sized ▸ wordAxes_perm.symm.subset (List.mem_append_right _ m)) (fit x k.1.1.1)
  · rw [T8.known p k.1, T9.known p k.1, T11.known k.2 ⟨k.1, p⟩]
    have := run p (f := 0) (n := 31); have := run p (f := 31) (n := 11)
    have := (Zoned.run k.2.2 (first := 0) (k := 40) (N10.width ▸ by decide)).mono (E := [pD] ++ Seats.dict B) (by within)
    exact .congr (by lit) fun _ _ _ _ => by simp [shares, ratio, KL.Super.entry, Dict.vars]
  · simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨L0.inside S0, T1.calm, T2.calm, L3.inside S3, T4.calm, i5, i6, trivial, L7.inside S7, T8.calm, T9.calm, L10.inside S10, T11.calm, T12.calm, nofun⟩
  have mem : Event.table u.grid (cell ι "experts/route/words") (Seats.groups B ++ ([] : Dict).map (·.2)) ∈ l3 := by obtain ⟨_, rfl, -⟩ := L3; exact .head _
  obtain ⟨l0, rfl, L0⟩ := L0; have T0 := L0 _ _ _ _ S0 fun _ => True
  refine Tells.recast (S0.table ⟨N0.width, by decide⟩ (fun x k => fit x k) (T0.ahead (fun x k => ⟨k.2.2, trivial⟩) (T1.ahead (fun x k => ⟨k.1.2.2, k.1.1⟩)
    (T2.ahead (fun x k => ⟨k.1.1.2.2, k.2.1⟩) (.know (fun x => (H x ∧ S0.Named x (cell ι "experts/route/score") sc) ∧ S0.Has x) (fun x k => ⟨⟨k.1.1.1.1, k.2⟩, k.1.1.1.2.2⟩)
    (L3.first N3 S3 (by decide) (fun x k => fit x k.2.1.1) (T4.ahead (fun x k => ⟨k.1.2.2, k.1.2.1, k.2.2⟩)
    (T5.append (fun x k => k.1.1.2.1.1) (fun _ => id) (T6.append (fun x k => k.1.1.1.2.1.1) (fun _ => id)
    (.know H₂ (fun x k => ⟨k.1.1.1.1.2.1, (k.1.2.1.mono (by within)).mul (k.2.1.mono (by within)), ⟨k.1.2.2.1.left k.2.1.fair, .right k.1.2.1.fair k.2.2.1⟩, fun u => ?_⟩)
    (.ruleK S0.valid (.sum KL.Super.Hybrid.pick (hot B ι) - (router B ι).plane 155) (S0.exactly ⟨by loose, free_top⟩) S0.spans (fun x k => ⟨fit x k.2.1.1, ?_⟩)
    (L7.first N7 S7 (by decide) (fun x k => fit x k.2.1.1) (T8.ahead (fun x k => ⟨k.2.2, k.1.2⟩) (T9.ahead (fun x k => ⟨k.1.2.2, k.1.1.2⟩)
    (L10.first N10 S10 (by decide) (fun x k => fit x k.1.1.1.2.1.1) (T11.ahead (fun x k => ⟨k.2.2, k.1.1.1.1.2, k.1.1.1.2.2⟩)
    (T12.ahead (fun x k => ⟨k.1.1.1.1.2.2, k.1.1.1.1.1.2, k.1.2.2⟩) (.nil fun x k => ⟨owned k.1.1.1.1.1.1.2.2.1 k.1.1.1.1.1.1.2.2.2.2, k.2.1,
      dark_form [pickAxis] k.2.2 k.2.1.fair fun _ m => N7.sized ▸ wordAxes_perm.symm.subset (List.mem_append_right _ m)⟩))))))))))))))))) fun e =>
    S0.pins tab ⟨rfl, N0.width.symm⟩ _ (by same_rules [routerTab, KL.Super.Hybrid.ExpertRules.tabs, prescribed, Nemotron.laid, spareRules, List.getElem_cons_succ, List.getElem_cons_zero, if_true])
      (List.forall_mem_append.2 ⟨T1.free, List.forall_mem_append.2 ⟨T2.free, T4.free⟩⟩) (fun x k => fit x k) fun x k g s y η e' p j z =>
      have a := T1.pin e (by within) (List.nil_subset _) s k y p j z; have b := T2.pin e (by within) (List.Subset.refl _) s a.1.1 y p j z
      at_both a.2 (at_both b.2 (T4.pin e (by within) (List.nil_subset _) s ⟨⟨k, b.1⟩, fit x k,
        Spread.on (g (.table ..) (by simp only [List.append_eq, List.mem_cons, List.mem_append, mem, true_or, or_true])) S3.fair S3.spells S3.spans.1⟩ y p j z).2)) .rfl fun x _ => ?_
  · rw [mem_mul, k.1.2.2.2, k.2.2.2]; simp [Dict.axes]; tauto
  · have s := k.1.1.1.1.1.2.2
    have top : Tensor.top.V mg 1 = t.grid.run 155 1 := by
      have : 114 + 42 ≤ t.grid.table.width := N0.width.ge
      rw [(show mg = _ from k.1.1.1.2), Tensor.top.V, bits_run this, from_run this]; rfl
    have p := zoned_plane s.2 (k := 155) (N0.width ▸ by decide)
    have q := Zoned.sumK (K := κ) (z := hot B ι) (A := [pickAxis]) _ k.2.2.1 (Dict.valid (pD :: ([homeD, eD] ++ Seats.dict B))) k.2.2.2.1.1 (fit x k.2.1.1)
    rw [top]; exact ⟨.sub_right (FormOn.run.wears p.fair) q.fair, (q.sub p).congr fun _ _ _ _ => by rw [Masks.sums_sub, Ex.val_sub]; rfl⟩
  simp only [routerTab, KL.Super.Hybrid.ExpertRules.tabs, KL.Super.Hybrid.ExpertRules.others, List.getElem_cons_succ, List.getElem_cons_zero, prescribed, List.extract, List.drop, List.take,
    Nat.reduceSub, List.forall_mem_cons, known_zero, dimmed_laid (w := 156), dimmed_laid (s := 2), dimmed_laid (s := 3), List.not_mem_nil, false_imp_iff, implies_true, and_true, List.cons_append, List.nil_append]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, j, k, l, m, n, o, p⟩ => ⟨⟨⟨a, b⟩, d, f, c⟩, ⟨e, j⟩, g, h, ⟨k, l, m, p⟩, n, o⟩,
    fun ⟨⟨⟨a, b⟩, d, f, c⟩, ⟨e, j⟩, g, h, ⟨k, l, m, p⟩, n, o⟩ => ⟨a, b, c, d, e, f, g, h, j, k, l, m, n, o, p⟩⟩
end Readable.Direct.Super
