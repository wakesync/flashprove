-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The further norms of the family wide are those of KL.Broad. -/
import Direct.MenuWide
import Direct.MenuNorm
import Direct.MenuIntsHeads
import Direct.MenuNeurons
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Nemotron Function KL.Broad
open KL.Menu (Depth)
open KL.Wide (yA)
open Llama (pA cA)
attribute [local instance] KL.Broad.aimed
variable [Setting] [Booked] {x : Both} {Z : Zone} {D : Dict} {a : Tensor.V} {A : Axes} {K : Masks} {H S' post : Known} {l : Log} {names : List Nm} {tabs : List Tab}
/-- The constraint a, once it is declared, says R. -/
def Awaits (a : Tensor.V) (R : Known) (x : Both) : Prop := let v := Event.ruled (Tensor.on.V a (Tensor.sized.V a true)); v.Good ∧ (v.Holds x ↔ R x)
theorem Awaits.of (V : D.Valid) (z) (o : Loose K z ∧ Exactly K D z.free) (u : Z.Spans D A)
    (s : Fit' K Z x D ∧ Wears a A ∧ Zoned Z x D a ((K.sums z).val x.W)) : Awaits a (·.Zero (K.rule z)) x :=
  have T := (Tells.ruleK (H := (· = x)) (tabs := []) V z o u (by rintro _ rfl; exact s) (.nil (post := fun _ => True) fun _ _ => trivial)).1
  ⟨T.good x ⟨rfl, by simp [Event.Given], by simp [Event.Kept]⟩ _ (.head _), by simpa using T.all x rfl (by simp [Event.Given])⟩
theorem Tells.awaited {R} (s : ∀ x, H x → Awaits a R x) (h : Tells H l names S' tabs post) :
    Tells H (.ruled (Tensor.on.V a (Tensor.sized.V a true)) :: l) names (fun x => R x ∧ S' x) tabs post :=
  cons trivial (fun x k => (s x k).1) (fun x k _ => (s x k).2) (fun _ k _ _ => k) h nofun
/-- The last part of a log. -/
theorem Tells.last {K P R} (h : Tells K l names R [] P) (s : ∀ x, H x → K x) (p : ∀ x, H x → P x → post x) : Tells H l names R tabs post :=
  ⟨(h.mono s .rfl (fun _ _ => .rfl) (List.nil_subset _)).1, fun x k => p x k.1 (h.2 x ⟨s x k.1, k.2⟩)⟩
namespace Broader
variable [Depth] [O : Orderly] [Fact Sane] [M : Outline] [Menu.Reach] {B : Batch} [S : Classy B] {layer key : String} {i : ℕ} [Y : LayerNo layer i] {y : Site.V}
def furtherView (layer key : String) : Menu.View :=
  { kindView layer "wide" key with slot.masks := (kindView layer "wide" key).slot.masks ++ (kindView layer "wide" "block").slot.masks }
include S Y
theorem kinded_further (m : key ∈ normedKinds) : Kinded (zone layer key) (furtherView layer key) :=
  have : Switch layer "wide" key := switchOn (.tail _ (.tail _ (.tail _ m)))
  have : Inner (zone layer key) (kindView layer "wide" "block") := inner_view (by have := O.further i Y.lt key m; rwa [← Y.name] at this)
  Kinded.both
omit Y in
theorem makes_further (a : At y layer "block") : Makes (Menu.Broad.further.V y key) (· = { y with m := furtherView layer key }) :=
  (makes_kind (B := B)).bind fun _ e => .pure (by subst e; simp only [furtherView, a.named, a.m, a.axles]; rfl)
theorem fit_whole (h : WideWording x) [KindZone Z] (m : key ∈ ["block", "plain", "experts", "q", "k", "o", "down"]) (u : Z.up ↔ Up layer "wide" key) :
    Fit' (furtherK (i + 1) key) Z x (Seats.dict B) := .tokens (fun e _ => by rw [u]; exact val_switch h m e) (by simp [wholeK])
/-- The rules of a further norm, but for the one that waits. -/
def normedNow (B : Batch) (j : ℕ) (key : String) (us : List Var) : Rules := let R := normed B j key us 0; ⟨R.zero.tail, R.bits, []⟩
def normedLater (B : Batch) (j : ℕ) (key : String) (us : List Var) (squares : Spec.Ex) : Spec.Ex := (normed B j key us squares).zero.headD 0
theorem makes_long' (a : y.toAxles = wideAxles ∧ y.layer = layer) (near : Depth.far = false) {key} (m : key ∈ wideLayer.long)
    (long : key.endsWith "_eps" ∨ key.endsWith "_target") :
    Makes (Site.word.V y key []) fun w => Single' w ∧ ∀ x D, WideWording x → Is x D w ((wordOf (i + 1) ("words/" ++ key)).val x.W) :=
  (makes_siteLong m (by rw [a.1]; rfl) long).mono fun _ h => ⟨h.1, fun x D k => h.2 x D _ (a.2 ▸ k.wideLayer near)⟩
theorem makes_plain (a : y.toAxles = wideAxles ∧ y.layer = layer) (near : Depth.far = false) {key} (m : key ∈ wideLayer.short)
    (short : ¬(key.endsWith "_eps" ∨ key.endsWith "_target")) : Makes (Site.word.V y key []) fun w => (Single' w ∧ w.Good) ∧
      ∀ x D, WideWording x → Is x D w ((wordOf (i + 1) ("words/" ++ key)).val x.W) := (makes_siteWords sized_nil short).mono fun _ ⟨_, e, h⟩ =>
  have h := single_told h; e ▸ ⟨⟨h.1, (h.2 0).1⟩, fun x _ k => .of (h.2 _) fun _ _ _ => .trans (by simp [a.1, a.2]; rfl) (val_wordOf ((k.wideLayer (layer := layer) near).short key m))⟩
set_option maxHeartbeats 800000 in
theorem Does.normed (a : y.toAxles = wideAxles ∧ y.layer = layer ∧ y.m = furtherView layer key) (near : Depth.far = false) (m : key ∈ normedKinds)
    {C} [(zone layer key).Marks C] (G : Dict) (V : (G ++ Seats.dict B).Valid) (p : (Readable.bare C).Perm G.axes) (fresh : ∀ v ∈ G.vars, v.name ≠ 94)
    (z : Spec.Ex) (free : z.free ⊆ varsOf (tok B G.vars)) {squares u} (roots) : let K := furtherK (i + 1) key; let Z := zone layer key
    Does (Menu.Broad.normed.V y key squares C u roots) fun r l => ∃ c, ((∀ v ∈ l, v.Inside) ∧ r.2 = roots ++ [c]) ∧
      ((∀ v, v ∈ r.1.axes ↔ v ∈ tokens ++ Readable.bare C ∨ v ∈ u.axes) ∧
        ∀ v k, u.Fair → r.1.Bears v k → u.Bears v k ∨ Bounds' (y.m.tokens ++ C) v k) ∧
      Tells (fun x => (WideWording x ∧ Fit' K Z x (G ++ Seats.dict B)) ∧ Zoned Z x (G ++ Seats.dict B) squares ((K.sums z).val x.W)) l
        [nm (i + 1) (key ++ "/roots"), nm (i + 1) (key ++ "/factors")] (Dimmed K · (normedNow B (i + 1) key G.vars)) []
        (Awaits c (·.Zero (K.rule (normedLater B (i + 1) key G.vars z)))) ∧
      ∀ x D f, WideWording x → (∀ v ∈ l, v.Given x) → (∀ η e, Match D η e → Match (G ++ Seats.dict B) η e) → (G ++ Seats.dict B).axes ⊆ D.axes → card ∈ u.axes →
        Zoned (zone layer "block") x D u f → Eqs (zone layer "block") x D r.1 fun e => (factorOf B (i + 1) key G.vars).val x.W e * f e := by
  intro K Z
  have kind : Kinded Z y.m := a.2.2 ▸ kinded_further m
  have w1 : key ++ "_target" ∈ wideLayer.long ∧ key ++ "_eps" ∈ wideLayer.long ∧ "plain_" ++ key ∈ wideLayer.short := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> simp [wideLayer]
  have w2 : (key ++ "_target").endsWith "_target" ∧ (key ++ "_eps").endsWith "_eps" ∧
      ¬(("plain_" ++ key).endsWith "_eps" ∨ ("plain_" ++ key).endsWith "_target") ∧ ¬kept (nm 0 (key ++ "/roots")) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> decide +kernel
  let g := Seats.groups B ++ G.map (·.2); let j := i + 1
  let T : Spec.Cell := ⟨nm j (key ++ "/factors"), tok B G.vars⟩; let R : Spec.Cell := ⟨nm j (key ++ "/roots"), tok B G.vars⟩
  have e := Usual.exact (B := B) K G
  unfold Menu.Broad.normed.V; waits
  refine .one (.siteWords Z y R.table g) fun r hr => .one (.siteWords Z y T.table g) fun t ht => .one .ruled fun _ _ =>
    .made (makes_long' ⟨a.1, a.2.1⟩ near w1.1 (.inr w2.1)) fun target ⟨_, h1⟩ => ?_
  have e1 : Grid.field.V r "root" = r.run 0 51 := hr.field _; have e2 : Grid.field.V r "left" = r.run 51 52 := hr.field _
  have e3 : Grid.field.V r "spare" = r.run 103 52 := hr.field _; have e4 : Grid.field.V t "m" = t.run 0 20 := ht.field _
  have rw : r.table.width = 155 := hr.width; have tw : t.table.width = 122 := ht.width
  have sr := spans_kind (Z := Z) G p hr.sized; have st := spans_kind (Z := Z) G p ht.sized
  refine (Does.quotient Z K (c := T) (further := []) ht.toFieldsOn V st (wordOf j ("words/" ++ key ++ "_target")) (R.number 0 51 + 1)
    ⟨e, by omega, e.sub (by unbound [R])⟩).bind fun _ l ⟨ins, quo⟩ => .made (makes_long' ⟨a.1, a.2.1⟩ near w1.2.1 (.inl w2.2.1)) fun eps ⟨_, h2⟩ =>
    .made (makes_plain ⟨a.1, a.2.1⟩ near w1.2.2 w2.2.2.1) fun plain ⟨s3, h3⟩ => .pure ⟨_, ⟨?_, rfl⟩, ⟨fun v => ?_, fun v k G b => ?_⟩, ?_, fun x D f h given sub sub' cd o => ?_⟩
  · simpa [Event.Inside] using ins
  · rw [mem_add, mem_mul, mem_mul, s3.1.1, e4, axes_run, (ht.axes' Z).mem_iff]; simp
  · have P := s3.2; rw [e4] at b
    refine ((bears_add ((Tensor.V.Fair.run ht.fair).mul G) (P.1.mul G)).1 b).elim (fun b => (bears_mul (.run ht.fair) G b).symm.imp_right fun b => ?_)
      fun b => .inl ((bears_mul P.1 G b).resolve_left (P.plain _ _))
    exact let ⟨w, i, k⟩ := (bears_form ht.fair.axes).1 b; ⟨w, ht.sized.subset i, k⟩
  · rw [List.append_nil, e1, e2, e3] at *
    refine (Tells.table' Z G V p hr ⟨rw, by omega⟩ fresh (fun x k => k.1.2) (.table' Z G V p ht ⟨tw, by omega⟩ fresh (fun x k => k.1.1.2) (
      .ruleK V (R.number 51 52 + R.number 103 52 - 2 * R.number 0 51) ⟨.sub rfl, e.congr fun v => by free_simp [R]⟩ sr ?_ <|
      .last quo ?_ ?_) (by simp [ht.hashed])) (by simp [hr.hashed])).mono (fun _ => id) .rfl
        (fun x _ => by
          simp only [masked_iff, normedNow, KL.Broad.normed, List.tail, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
          exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨c, d, e⟩, a, b⟩, fun ⟨⟨c, d, e⟩, a, b⟩ => ⟨a, b, c, d, e⟩⟩) fun _ => id
    · rintro x ⟨⟨⟨⟨-, f⟩, -⟩, -, s⟩, -⟩
      exact ⟨f, (Zoned.subForm ((Zoned.run s (by omega)).add (.run s (by omega))) (Zoned.ofNat.mul (.run s (by omega))) (by form_on)).imp_right
        (·.congr fun _ _ _ _ => by valued [])⟩
    · rintro x ⟨⟨⟨⟨h, f⟩, -⟩, -, s⟩, -, s'⟩
      exact ⟨f, s', by rw [sums_wordOf, String.append_assoc]; exact (h1 x _ h).on, by agreed []⟩
    · rintro x ⟨⟨⟨⟨h, f⟩, q⟩, -, s⟩, -⟩ -
      have := h2 x (G ++ Seats.dict B) h; have root := Zoned.run s (first := 0) (k := 51) (by omega); have left := Zoned.run s (first := 51) (k := 52) (by omega)
      refine .of V _ ⟨.sub rfl, e.congr ?_⟩ sr ⟨f, (((Wears.run hr.fair).add_right (root.mul root).fair).sub_left q.fair).sub_left this.fair,
        ((((root.mul root).add left).sub q).sub this.on).congr fun _ _ _ _ => by valued [normedLater, KL.Broad.normed, List.headD, sums_wordOf, String.append_assoc]⟩
      intro v; have := @free v; free_simp [normedLater, KL.Broad.normed, List.headD] at this ⊢; clear * - this; tauto
  · have s : SitsOn Z x (G ++ Seats.dict B) t T := ht.sits Z G (given _ (.tail _ (.head _))) p.subset
    have up : Switch layer "wide" key := switchOn (.tail _ (.tail _ (.tail _ m)))
    have μ := ((Zoned.run s (first := 0) (k := 20) (by omega)).pull id sub sub').inside (Y := (zone layer "block").and (Up layer "wide" key)) (zoneAt_inside And.right)
    have : Z.Marks (Grid.sized.V t) := .sub ht.sized.subset
    have off : Off x (t.run 0 20) fun _ => ¬Up layer "wide" key := (Off.run ht.fair (by omega)).shut' (Z := Z)
      (kind.switched.mono fun u k => ht.sized.symm.subset (by simp at k; simp [View.tokens, k]))
    rw [e4]
    refine (((μ.mul (o.inside Zone.inside_and)).1.switched (.left off o.fair) fun e _ => val_switch h (.tail _ (.tail _ (.tail _ m))) e).add
      ((h3 x D h).on.mul o).1 ⟨List.ne_nil_of_mem (mem_mul.2 (.inr cd)), List.ne_nil_of_mem (mem_mul.2 (.inr cd))⟩).congr fun _ _ _ _ => ?_
    valued [factorOf, Ints.cell, T, j, nm, ← String.append_assoc, id, toString]

/-! ## Of q and k -/
omit S Y
def headNorming (B : Batch) (j : ℕ) (key : String) : Norming := let K := furtherK j key
  ⟨some (factorOf B j key KL.Broad.H), [nm j (key ++ "/roots"), nm j (key ++ "/factors")], (Dimmed K · (normedNow B j key KL.Broad.H)), (·.length = 1),
    fun l x => ∀ c ∈ l, Awaits c (·.Zero (K.rule (normedLater B j key KL.Broad.H (squaresOf B j key)))) x⟩
include S Y
theorem fit_keys (h : WideWording x) {γ D} {p} (f : Fit' (wholeK (i + 1) γ) (zoneAt layer p) x D) : Fit' (wholeK (i + 1) γ) (zoneAt layer p) x (wideKeys ++ D) :=
  (f.plain _ _).cons (.masked h.gate_wideHeads)
omit Y in
theorem unmasked_pair {m : Menu.View} [KindZone Z] [Inner Z m] {k} (s : A ⊆ wideAxles.queries) : ¬Bounds' (m.tokens ++ A) pair k := by
  rintro ⟨w, i, e, j⟩
  rcases List.mem_append.1 i with i | i
  · exact (Names.disjoint tokens [pair] : ∀ a ∈ _, _) pair (by rw [← Inner.tokens (Z := Z) (m := m), ← e]; exact mem_bare i) (.head _)
  · have : ∀ w ∈ wideAxles.queries, w.name = "pair" → w.masks = [] := by simp [wideAxles, Axles.queries, Axles.keys, boundedOf, axis, pair]; exact fun a m _ => (Names.bare a m).2
    simp [this w (s i) (congrArg (·.name) e)] at j
set_option maxHeartbeats 800000 in
theorem normed_heads (a : At y layer "block") (near : Depth.far = false) (m : key ∈ ["q", "k"]) {E A} (e : Heading E A) (h : ∀ x, H x → WideWording x) :
    Normed B (i + 1) E (zone layer "block") (furtherK (i + 1) "block") y H (Menu.Broad.headNorm.V y) key A (headNorming B (i + 1) key) := by
  refine ⟨?_, fun u roots b => ?_⟩
  · rintro _ ⟨⟩; rw [e.vars]; unbound [factorOf]
  have m' : key ∈ normedKinds := List.mem_append_left ["o", "down"] m
  let Z := zone layer key; let K := furtherK (i + 1) key; let j := i + 1; let D := Seats.dict B
  have kind : Kinded Z (furtherView layer key) := kinded_further m'
  have mk : Z.Marks A := .sub e.axes.2.1; have mk' : (zone layer "block").Marks A := .sub e.axes.2.1; have blk : Kinded (zone layer "block") y.m := a.m ▸ inferInstance
  have w : ¬((key ++ "_weights").endsWith "_eps" ∨ (key ++ "_weights").endsWith "_target") ∧
      ¬((key ++ "_together").endsWith "_eps" ∨ (key ++ "_together").endsWith "_target") := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> decide +kernel
  have sized {A} [Z.Marks A] : Sized A := (Zone.Marks.sized (Z := Z)).1
  intro named; unfold Menu.Broad.headNorm.V; rw [a.axles]; waits
  refine .made (makes_further a) ?_
  rintro _ rfl
  refine .made (makes_own' (Z := Z)) fun o ho => .made (makes_siteWords (A := wideAxles.keys) sized w.1) ?_
  rintro _ ⟨w1, rfl, h1⟩; refine .made (makes_siteWords (A := wideAxles.heads ++ others) sized w.2) ?_
  rintro _ ⟨w2, rfl, h2⟩
  have ua : u.axes = tokens ++ Readable.bare A := b.1.1.trans (Inner.bare_with (zone layer "block"))
  refine (Does.normed (y := { y with m := furtherView layer key }) ⟨a.axles, a.named, rfl⟩ near m' (C := wideAxles.heads) wideKeys (Dict.valid _) .rfl (by simp [Dict.vars])
    (squaresOf B j key) (by unbound [squaresOf]) roots).mono fun r l ⟨c, ⟨ins, er⟩, ⟨ax, be⟩, tl, vl⟩ =>
    ⟨[c], ⟨ins, er, rfl⟩, ⟨(ax _).2 (.inl (.head _)), fun k => ?_, fun k G n => ?_⟩, (tl.mono (fun x k => ⟨⟨h x k.1, fit_keys (h x k.1) (fit_whole (h x k.1)
      (.tail _ (.tail _ (.tail _ m'))) .rfl)⟩, ?_⟩) .rfl (fun _ _ => .rfl) fun _ => id).imp_right fun p x k => List.forall_mem_singleton.2 (p x k),
      fun x k given => ?_⟩
  · refine (Names.nodup (Model.other :: (tokens ++ Readable.bare wideAxles.queries))).notMem (((ax _).1 k).elim (fun k => ?_) fun k => ?_)
    · exact List.append_subset.2 ⟨List.subset_append_left .., fun _ m => List.mem_append_right _ (.tail _ (List.mem_append_left [_, _, _] m))⟩ k
    · exact List.append_subset.2 ⟨List.subset_append_left .., fun _ m => List.mem_append_right _ (List.map_subset _ e.axes.2.1 m)⟩ (ua ▸ k)
  · refine (be _ _ G n).elim (fun n => ?_) fun n => ?_
    · exact unmasked_pair (Z := zone layer "block") e.axes.2.1 (b.bears.1 n)
    · exact unmasked_pair (Z := Z) (A := wideAxles.heads) (fun _ c => .tail _ (List.mem_append_left _ c)) n
  · have W := (h x k.1).wideLayer (layer := layer) near
    let G : Dict := [(KL.Sized.gA, [axis "one_query" 1]), (pA, [pair]), (cA, coordinate)]; let D1 := G ++ (keysBy hB yB ++ D)
    have all : Readable.bare wideAxles.queries ⊆ D1.axes := by included [D1, G, bare_queries]
    have st := ho _ _ b k.2.fair (.inr ⟨_, rfl, by rw [a.m]; rfl⟩) fun v c => (by
      have : ∀ v ∈ coordinate, v.name ≠ "slot" := by decide
      simpa [wideAxles, Axles.queries, Axles.keys, boundedOf, axis, pair] using this : ∀ v ∈ wideAxles.queries, v.name ≠ "slot") v (e.axes.2.1 c)
    have own : Zoned Z x D1 o ((held j (key ++ "/sum") (tok B [hB, yB, pA, cA])).val x.W) :=
      (k.2.eqs (ixs := B.token ++ (each [hB, yB] ++ each inOneHead.vars)) (by rw [entryGroups, List.map_append]; exact (Seats.spells.mono (by included [D1, D])).append ((e.spells hB yB D1 (by included [D1])).append
        (spells_each inOneHead rfl (by included [D1, G]))))).stores st (lights_tokens fun v c => .inl (all (List.map_subset _ e.axes.2.1 c)))
    have rd {s shape} (c : ∀ key ∈ ["q", "k"], ∃ l, (shape, l) ∈ wideLayer.arrays ∧ key ++ s ∈ l) : x.Reads ⟨.weight, j, "words/" ++ key ++ s⟩
        (.flat s!"{y.layer}/{y.toAxles.family}/{key ++ s}" shape) := by
      obtain ⟨l, c, c'⟩ := c key m; rw [String.append_assoc, a.named, a.axles]; exact W.arrays _ c _ c'
    have wt : Zoned Z x D1 w1 ((weight j ("words/" ++ key ++ "_weights") (each [hB, yB, pA, cA])).val x.W) :=
      .told h1 (rd (shape := [64, 2, 2, 64]) (by simp [wideLayer])) (spells_each (keysBy hB yB ++ inOneHead) rfl (by included [D1, G])) ⟨rfl, fun _ _ => rfl⟩
        (Zone.lights fun v c => .inl (all (.tail _ c)))
    have one := ((wt.mul own).mul own).sums' (A := axis "one_query" 1 :: pair :: coordinate) G (Dict.valid D1) .rfl (KindZone.all (axis "one_query" 1 :: pair :: coordinate))
    have off u (m : u ∈ D.axes) := (Names.disjoint tokens (Readable.bare wideAxles.heads) : ∀ a ∈ _, _) u (tok_axes.subset m)
    have moved := one.rename (A := wideAxles.heads) (B := others) (E := othersBy ++ (wideKeys ++ D)) Names.bare Names.bare (by simp [wideAxles, boundedOf, axis])
      (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨.head _, List.forall_mem_singleton.2 (.tail _ (.head _))⟩, fun q c => by
        rw [map_newName_wide fun u i => off u (List.mem_flatMap.2 ⟨q, c, i⟩)]; simp [c]⟩)
      (List.forall_mem_cons.2 ⟨le_rfl, List.forall_mem_cons.2 ⟨le_rfl, List.forall_mem_singleton.2 le_rfl⟩⟩)
    have tg : Zoned Z x (othersBy ++ (wideKeys ++ D)) w2 ((weight j ("words/" ++ key ++ "_together") (each [hA, yA, hB, yB])).val x.W) :=
      .told h2 (rd (shape := [64, 2, 64, 2]) (by simp [wideLayer])) (spells_each (wideKeys ++ othersBy) rfl (by simp)) ⟨rfl, fun _ _ => rfl⟩
        (Zone.lights fun v c => .inl (by revert c v; included [bare_append, bare_heads]))
    have f : Fit' K Z x othersBy := (Fit'.plain ⟨(fit_whole (B := B) (h x k.1) (.tail _ (.tail _ (.tail _ m'))) .rfl).1, fun _ m => absurd m List.not_mem_nil⟩ _ _).cons (.masked (h x k.1).gate_otherHeads)
    let s := held j (key ++ "/sum") (tok B [hB, yB, pA, cA])
    refine (Zoned.sumsK othersBy (z := weight j ("words/" ++ key ++ "_together") (each [hA, yA, hB, yB]) *
      (weight j ("words/" ++ key ++ "_weights") (each [hB, yB, pA, cA]) * s * s).sums [pA, cA]) ((tg.mul moved).congr fun _ ε _ _ => ?_) (Dict.valid _) .rfl
      (.left ((Off.shows h2).dark' fun v c => .inl (List.mem_append_right [_, _, _] c)) moved.fair) f).congr fun _ _ _ _ => ?_
    · have z {ε k} : vals (update ε KL.Sized.gA k) B.token = vals ε B.token := vals_token (by simp [vars_eq])
      simp only [G, Dict.vars, List.map, Spec.summed, Masks.sums_mul, Masks.sums_weight, Ex.sums_cons, Ex.sums_nil, Masks.sums_sum, s, Masks.sums_held, Ex.val_mul, Ex.val_sum,
        show ∀ a, K.masked pA a = a from fun _ => rfl, show ∀ a, K.masked cA a = a from fun _ => rfl, show KL.Sized.gA.top + 1 = 1 from rfl, Finset.sum_range_one, id]
      refine congrArg _ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_)
      rw [← Ex.val_mul, ← Ex.val_mul, ← Ex.val_mul, ← Ex.val_mul]
      refine Ex.val_free _ fun v m => ?_
      have : v ≠ KL.Sized.gA := by rintro rfl; revert m; free_simp [Free.token]; simp [vars_eq, Batch.card, Batch.slot, Batch.span, Spec.pos]
      simp only [update_apply, this, if_false]
    · simp only [squaresOf, s, Dict.vars, List.map, Ex.sums_cons, Ex.sums_nil, Masks.sums_sum, Masks.sums_mul, Masks.sums_weight, Masks.sums_held, Ex.val_sum, Ex.val_mul,
        Masks.val_masked (a := _ * _), Masks.val_masked (a := .sum ..), Finset.mul_sum, mul_assoc, show ∀ a, K.masked pA a = a from fun _ => rfl,
        show ∀ a, K.masked cA a = a from fun _ => rfl, show ∀ a, K.masked yB a = a from fun _ => rfl]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg _ ?_
      refine .trans (congrArg (· * _) (Ex.val_free _ fun v m => ?_)) ((one_mul _).symm.trans ((one_mul _).symm.trans (one_mul _).symm))
      have : v ≠ pA ∧ v ≠ cA := by constructor <;> rintro rfl <;> revert m <;> free_simp [id] <;> simp [vars_eq]
      simp only [update_apply, this, if_false]
  · have sp : Spells (entriesOn B E) (tok B E.entries) (entryGroups B E) := spells_with (E ++ inOneHead) (by simp [Dict.vars]) (.refl _)
    have in' : Readable.bare A ⊆ (entriesOn B E).axes := by rw [e.axes.2.2]; included [id]
    refine (vl x (entriesOn B E) _ (h x k.1) given (fun η ε q => ⟨q.range, q.ok, List.forall_mem_append.2 ⟨(e.refines η ε (q.mono (by simp))).same,
      fun z c => q.same z (by simp [c])⟩⟩) ?_ (ua ▸ .head _) (k.2.on sp (lights_tokens fun v c => .inl (in' c)))).congr fun _ _ _ _ => ?_
    · rw [Dict.axes, List.flatMap_append]
      exact List.append_subset.2 ⟨fun _ c => in' (List.map_subset _ e.axes.1 (List.mem_append_left _ c)), by included [id]⟩
    · valued [headNorming, timesBy, Option.elim, factorOf, sums_wordOf, switch]

/-! ## Of the outputs -/
theorem fit_channels (h : WideWording x) {γ D} {p} (f : Fit' (wholeK (i + 1) γ) (zoneAt layer p) x D) :
    Fit' (wholeK (i + 1) γ) (zoneAt layer p) x ((KL.Menu.channel, Readable.bare channels) :: D) := f.cons (.masked h.gate_wide)
theorem Does.outputNorm (a : At y layer "block") (near : Depth.far = false) (m : key ∈ ["o", "down"]) {input : Menu.View → V Tensor.V} {C} {u : Tensor.V} (F : Dict) (z : Spec.Ex) {ixs}
    (h : ∀ x, H x → WideWording x ∧ Fit' (furtherK (i + 1) key) (zone layer key) x F)
    (L : Columns (zone layer key) (Direct.onChannels B) F C s!"{layer}/{"wide"}/{"second_" ++ key}" ⟨.weight, i + 1, "second_" ++ key⟩ ixs)
    (read : Makes (input (furtherView layer key)) fun b => ∀ x, H x → Zoned (zone layer key) x (F ++ Direct.onChannels B) b (z.val x.W))
    (plain : (furtherK (i + 1) key).sums z = z) (free : ∀ v ∈ z.free ++ varsOf ixs, v ∉ F.vars → v ∈ varsOf (tok B [KL.Menu.channel])) (cd : card ∈ u.axes) (roots) :
    let K := furtherK (i + 1) key; let n := "second_" ++ key ++ "/sums"
    Does (Menu.Broad.outputNorm.V y key input C u roots) fun r l => ∃ c, ∃ s : Atom.V, ((∀ v ∈ l, v.Inside) ∧ r.2 = roots ++ [c] ∧ r.1.2 = s ∧ card ∈ r.1.1.axes) ∧
      Tells H l [nm (i + 1) n, nm (i + 1) (key ++ "/roots"), nm (i + 1) (key ++ "/factors")]
        (fun x => x.Zero (K.rule (KL.Broad.onChannels B (i + 1) n - (z * weight (i + 1) ("second_" ++ key) ixs).sums F.vars)) ∧ Dimmed K x (normedNow B (i + 1) key []))
        [] fun x => (Awaits c (·.Zero (K.rule (normedLater B (i + 1) key [] (squaredOf B (i + 1) n)))) x ∧
          NamedOn x (nm (i + 1) n) (byChannel B) ((furtherView layer key).tokens ++ channels) s) ∧
          ∀ f, Zoned (zone layer "block") x (Direct.onChannels B) u f →
            Eqs (zone layer "block") x (Direct.onChannels B) r.1.1 fun e => (factorOf B (i + 1) key []).val x.W e * f e := by
  intro K n
  have m' : key ∈ normedKinds := List.mem_append_right ["q", "k"] m; have m'' := List.Mem.tail "block" (.tail "plain" (.tail "experts" m'))
  let Z := zone layer key; let j := i + 1
  have kind : Kinded Z (furtherView layer key) := kinded_further m'
  have st : kept (nm j n) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> simp [n, stores]
  unfold Menu.Broad.outputNorm.V Site.weight.V; waits
  refine .made (makes_further a) ?_
  rintro _ rfl
  refine .made read fun b hb => .one (.columns (by rw [a.named, a.axles]; exact L)) fun w hw =>
    .one (.siteStore Z { y with m := furtherView layer key } (nm j n) (byChannel B)) fun s hs => ?_
  refine (Does.normed (y := { y with m := furtherView layer key }) ⟨a.axles, a.named, rfl⟩ near m' (C := []) [] (Dict.valid _) .rfl nofun
    (squaredOf B j n) (by unbound [squaredOf, KL.Broad.onChannels]) roots).bind fun r l ⟨c, ⟨ins, er⟩, ⟨ax, _⟩, tl, vl⟩ =>
    .pure ⟨c, s, ⟨by simpa [Event.Inside] using ins, er, rfl, (ax _).2 (.inr cd)⟩, ?_⟩
  rw [List.append_nil]
  have T' : Tells _ l _ _ [] fun x => _ ∧ ∀ v ∈ l, v.Given x := ⟨tl.1, fun x k => ⟨tl.2 x k, k.2.1⟩⟩
  refine ((hw H []).append (fun _ => id) (fun _ => id) (.kept_at Z [(KL.Menu.channel, Readable.bare channels)] (Dict.valid _) (by simp [Dict.axes])
    ((z * weight j ("second_" ++ key) ixs).sums F.vars) hs
    ⟨st, fun v k => let k := Free.sums.1 k; free v k.1 k.2⟩ (fun x k => ⟨fit_channels (h x k.1).1 (fit_whole (h x k.1).1 m'' .rfl),
      (Zoned.sumsK F (z := z * weight j ("second_" ++ key) ixs) ((plain.symm ▸ hb x k.1 :).mul k.2.1) L.valid L.summed (.right (hb x k.1).fair k.2.2) (h x k.1).2).1⟩) <|
    .last T' (fun x k => ⟨⟨(h x k.1.1).1, fit_whole (h x k.1.1).1 m'' .rfl⟩, ?_⟩) fun x k u => ⟨⟨u.1, k.2⟩, fun f o =>
      vl x _ f (h x k.1.1).1 u.2 (fun _ _ q => q.mono (List.subset_cons_self ..)) (List.subset_append_right ..) cd o⟩)).mono (fun _ => id) .rfl (fun _ _ => by simp only [true_and, and_true]; rfl) fun _ => id
  have f := Feeds.named B j Z _ k.2
  exact .sumK KL.Menu.channel (z := _ * _) (f.1.mul f.1) (Dict.valid _) (.left f.2 f.1.fair) (fit_channels (h x k.1.1).1 (fit_whole (h x k.1.1).1 m'' .rfl))
end Broader
end Readable.Direct
