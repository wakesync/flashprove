-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The experts of the hybrid family. -/
import Direct.MenuSuperRoute
import Direct.MenuSuperProject
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open Readable.Menu.Hybrid
open Nemotron (laid prescribed cell tok each)
open KL.Super (afterExperts)
open KL.Super.Hybrid (Source d gathered ending switch middle latentForms ExpertRules.data)
open scoped Classical
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] {B : Batch} [S : Classy B] [Menu.Reach] {layer : String} {i : ℕ} [Y : LayerNo layer i] {st : List String}
  {x : Both} {H : Known} {w : String → Tensor.V} {r : Source} {tabs : List Tab}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
local notation "ι" => (256 + (i + 1) : ℕ)
local notation "κ" => under i "experts" st
local notation "ζ" => zone layer "experts"
local notation "μ" => kindOf layer "experts"
variable (B i) in
def expertsPart : Kind := let m := middle B i
  ⟨"experts", (gathered (i + 1)).rest B :: KL.Super.Hybrid.ExpertRules.tabs B ι m, .all [.all (KL.Super.Hybrid.ExpertRules.others B ι m (latentForms B (i + 1))),
    ending B (i + 1) (gathered (i + 1)) afterExperts "shared_down" m (KL.Super.Hybrid.ExpertRules.update B ι)], {}⟩
def expertKeys : List String := (["latent/rest", "latent/sums", "latent/root", "latent/factor", "latent/value", "latent/out", "latent/features"] ++ routeKeys ++
  ["routed/table", "routed/plus", "routed/total", "routed/gathered", "after_experts/table", "after_experts/rest", "after_experts/sums", "after_experts/root",
    "after_experts/factor"]).map ("experts/" ++ ·)
open KL.Super (mirrored clamped clampRules rectified timesCoded)
open KL.Super.Hybrid (pick expert neuron piece)
open KL.Super.Hybrid.ExpertRules (hot share raised down features routed plus total common update)
open KL.Super.Axis (quarter narrow byte)
open Nemotron.Axis (latent)
local notation "σ" => KL.Super.Hybrid.ExpertRules.small (256 + (i + 1))
abbrev uD : Var × Axes := (quarter, quarters)
abbrev vD : Var × Axes := (narrow, inQuarter)
abbrev strandD : Var × Axes := (KL.Super.Axis.strand, [Hybrid.strand])
omit Y in
theorem bare_latent : Readable.bare (quarters ++ inQuarter) = quarters ++ inQuarter := bare_eq Names.bare
omit Y in
theorem mem_seats {u} : u ∈ (Seats.dict B).axes ↔ u ∈ tokens := tok_axes.mem_iff
variable (p : PlainWording x) (W : Weights layer i w x) {a b c : Tensor.V}
  (A : Zoned (zone layer "experts") x ([ownD, eD, pD] ++ Seats.dict B) a ((hot B (256 + (i + 1))).val x.W) ∧ ∀ u, u ∈ a.axes ↔ u ∈ Dict.axes ([ownD, eD, pD] ++ Seats.dict B))
include W
theorem on_latent : Weighs ζ x ⟨.weight, ι, "latent"⟩ ([lD, dD].map (·.2)) (w "latent") ∧ Weighs ζ x ⟨.weight, ι, "routed_out"⟩ ([dD, lD].map (·.2)) (w "routed_out") ∧
    Weighs ζ x ⟨.weight, ι, "up"⟩ ([ownD, eD, nD, yD layer, lD].map (·.2)) (w "up") := by
  have a : Weighs ζ x ⟨.weight, ι, "latent"⟩ [Readable.bare (quarters ++ inQuarter), dD.2] _ := W.nth 24
  have b : Weighs ζ x ⟨.weight, ι, "routed_out"⟩ [dD.2, Readable.bare (quarters ++ inQuarter)] _ := W.nth 27
  have c : Weighs ζ x ⟨.weight, ι, "up"⟩ [ownD.2, eD.2, nD.2, (yD layer).2, Readable.bare (quarters ++ inQuarter)] _ := W.nth 33
  rw [bare_latent] at a b c; exact ⟨a, b, c⟩
include p
theorem latent_on {y : Atom.V} (h : Local ζ μ x (rowDict B) channels y ((r.x B).val x.W)) :
    Zoned ζ x (lD :: Seats.dict B) (times.V y (w "latent")) (((κ).sums (KL.Super.times ι (r.x B) "latent" (each [latent]) d)).val x.W) :=
  Weighs.onto [dD] [lD] _ [lD, dD] (on_latent W).1 h.on (h.axes _) rfl (by simp) (Dict.valid _) ((fit_experts p).mono (by within))
include A
theorem raised_on {y : Atom.V} (h : Local ζ μ x ([yD layer, lD] ++ Seats.dict B) (superByte layer :: (quarters ++ inQuarter)) y ((features B ι).val x.W)) :
    Zoned ζ x ([pD, nD] ++ Seats.dict B) (times.V (a * y) (w "up")) (((κ).sums (raised B ι)).val x.W) := by
  have u := h.axes [yD layer, lD] (by rw [← List.singleton_append, bare_append, bare_latent]; simp [Dict.axes])
  have a' : Zoned ζ x ([ownD, eD, yD layer, lD] ++ pD :: Seats.dict B) a _ := A.1.mono (by within)
  have z : Zoned ζ x ([ownD, eD, yD layer, lD] ++ pD :: Seats.dict B) (a * y) (((κ).sums (hot B ι * features B ι)).val x.W) :=
    .congr (.mul a' (h.on.mono (by within))) fun _ _ _ _ => rfl
  refine (Weighs.onto [ownD, eD, yD layer, lD] [nD] (pD :: Seats.dict B) [ownD, eD, nD, yD layer, lD] (on_latent W).2.2 z ⟨fun v m => mem_mul.2 ?_, fun v m => ?_⟩ rfl (by simp) (Dict.valid _)
    ((fit_experts p).mono (by within))).mono (by within)
  · exact (List.mem_append.1 (axes_append (E := [ownD, eD]) ▸ m)).imp (fun k => (A.2 v).2 (axes_mono (by within) k)) (u.1 ·)
  · exact (mem_mul.1 m).elim (fun k => axes_mono (by within) ((A.2 v).1 k)) fun k => axes_mono (by within) (u.2 k)
theorem down_on {s : Tensor.V} (h : Zoned ζ x ([pD, nD] ++ Seats.dict B) b ((mirrored (routed B ι) (plus B ι)).val x.W))
    (e : ∀ u, u ∈ b.axes ↔ u ∈ tokens ∨ u ∈ Readable.bare (Bounds.pick :: routedNeurons))
    (k : Zoned ζ x (pD :: Seats.dict B) s ((share B ι).val x.W) ∧ Dark ζ x s pD.2) :
    Zoned ζ x ([strandD, vD] ++ Seats.dict B) (Tensor.summed.V (s * times.V (a * b * w "grade") (w "down")) [Bounds.pick]) (((κ).sums (down B ι)).val x.W) := by
  have G : Weighs ζ x ⟨.weight, ι, "grade"⟩ ([ownD, eD, nD].map (·.2)) (w "grade") := W.nth 25
  have G' : Weighs ζ x ⟨.weight, ι, "down"⟩ ([ownD, eD, strandD, vD, nD].map (·.2)) (w "down") := W.nth 26
  have fit {D} (s : D ⊆ _ := by within) : Fit' κ ζ x D := (fit_experts (B := B) p).mono s
  have g := G.on ([ownD, eD, nD] ++ pD :: Seats.dict B) _ (spells_each [ownD, eD, nD] rfl (by within)) (axes_mono (E := [ownD, eD, nD]) (by within))
  let z := hot B ι * (mirrored (routed B ι) (plus B ι) * Nemotron.weights ι "grade" (KL.Super.Hybrid.ExpertRules.which ++ each [neuron]))
  have a' : Zoned ζ x ([ownD, eD, nD] ++ pD :: Seats.dict B) a _ := A.1.mono (by within)
  have y : Zoned ζ x ([ownD, eD, nD] ++ pD :: Seats.dict B) (a * b * w "grade") (((κ).sums z).val x.W) :=
    .congr (.mul (.mul a' (h.mono (by within))) g) fun _ _ _ _ => by
      rw [show (κ).sums z = z by simp [z, hot, KL.Super.mirrored, plus, KL.Super.stored], mul_assoc]; rfl
  have u : (a * b * w "grade").axes ⊆ Dict.axes ([ownD, eD, nD] ++ pD :: Seats.dict B) := fun v m => by
    obtain m | m := mem_mul.1 m; swap; · exact axes_mono (E := [ownD, eD, nD]) (by within) (show v ∈ List.flatten _ from G.axes.1 ▸ m)
    refine (mem_mul.1 m).elim (fun k => axes_mono (by within) ((A.2 v).1 k)) fun k => ((e v).1 k).elim (fun k => axes_mono (by within) (mem_seats.2 k)) fun k => ?_
    exact axes_mono (E := [pD, nD]) (by within) (by rw [Dict.axes, List.flatMap_cons, List.flatMap_singleton]; exact k)
  have t := Weighs.onto [ownD, eD, nD] [strandD, vD] (pD :: Seats.dict B) [ownD, eD, strandD, vD, nD] G' y ⟨fun v m => mem_mul.2 (.inr (G.axes.1 ▸ m)), u⟩ rfl (by simp) (Dict.valid _) fit
  have q : Zoned ζ x (pD :: ([strandD, vD] ++ Seats.dict B)) _ (((κ).sums (share B ι * (z * .leaf ⟨.weight, ι, "down"⟩ (each (Dict.vars [ownD, eD, strandD, vD, nD]))).sums
      (Dict.vars [ownD, eD, nD]))).val x.W) :=
    .congr (.mul (k.1.mono (by within)) (t.mono (by within))) fun _ _ _ _ => by rw [Masks.sums_mul, Ex.val_mul, KL.Super.Hybrid.ExpertRules.share, form_rounded.1]
  exact Zoned.sumK (A := [boundedOf "pick" Depth.picks.2]) pick q (Dict.valid _) (k.2.left t.fair) fit
omit A W p in
theorem braided_on {y : Atom.V} (q : Based ExpertRules.data x.W) (p : PlainWording x)
    (s : Shows y (quarters ++ [Hybrid.strand]) fun η => ((List.range 20).map fun i => KL.Super.Experts.braid (i / 5) (i % 5)).getD (index (quarters ++ [Hybrid.strand]) η) 0)
    (h : Zoned ζ x ([strandD, vD] ++ Seats.dict B) b (((κ).sums (down B ι)).val x.W)) :
    Zoned ζ x ([uD, vD] ++ Seats.dict B) (Tensor.summed.V (y * b) [Hybrid.strand])
      (((κ).sums (.sum KL.Super.Axis.strand (datum "super/braid" [quarter, KL.Super.Axis.strand] * down B ι))).val x.W) := by
  have t : Zoned ζ x ([strandD] ++ ([uD, vD] ++ Seats.dict B)) y ((datum "super/braid" [quarter, KL.Super.Axis.strand]).val x.W) := (Is.shows s fun η e m => by
    have a : e quarter ≤ 3 := m.ok _
    have b : e KL.Super.Axis.strand ≤ 4 := m.ok _
    have := q.data _ (.tail _ (.head _)) [e quarter, e KL.Super.Axis.strand] (.cons a (.cons b .nil))
    rw [index_append, ← m.get (v := quarter) (by simp), ← m.get (v := KL.Super.Axis.strand) (by simp), show Readable.volume [Hybrid.strand] = 5 from rfl,
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp [datum, each, this, Nat.mul_add_div, Nat.div_eq_of_lt (Nat.lt_succ_of_le b), Nat.mod_eq_of_lt (Nat.lt_succ_of_le b)]).on
  have z := t.mul (h.mono (by within))
  exact Zoned.sumsK [strandD] z (Dict.valid _) (.of_eq rfl) (.free z.fair (KindZone.all [Hybrid.strand] (by decide +kernel))) ((fit_experts p).mono (by within))
omit A in
theorem update_on {y : Atom.V} (h : Local ζ μ x (lD :: Seats.dict B) (quarters ++ inQuarter) y ((KL.Super.stored B ι "experts/routed/gathered" [latent]).val x.W))
    (k : Zoned ζ x ([sD] ++ Seats.dict B) b ((rectified (common B ι) 13 6).val x.W)) (e : ∀ u, u ∈ b.axes ↔ u ∈ tokens ∨ u ∈ Readable.bare sharedNeurons) :
    Zoned ζ x (rowDict B) (times.V y (w "routed_out") + w "shared_down_scale" * times.V b (w "shared_down")) (((κ).sums (update B ι)).val x.W) := by
  have fit {D} (s : D ⊆ _ := by within) : Fit' κ ζ x D := (fit_experts (B := B) p).mono s
  exact (Weighs.onto (K := κ) (z := KL.Super.stored B ι "experts/routed/gathered" [latent]) [lD] [dD] _ [dD, lD] (on_latent W).2.1 h.on (h.axes _ (by simp [Dict.axes, bare_latent]))
    rfl (by simp) (Dict.valid _) fit).add (((W.nth 30).on _ _ (spells_each [dD] rfl (by within)) (axes_mono (E := [dD]) (by within))).mul
    (Weighs.onto (K := κ) (z := rectified (common B ι) 13 6) [sD] [dD] _ [dD, sD] (W.nth 29) (k.congr fun _ _ _ _ => by simp [rectified])
      ⟨fun v m => (e v).2 (.inr (by simpa [Dict.axes] using m)), fun v m => ((e v).1 m).elim (fun k => axes_mono (by within) (mem_seats.2 k))
        fun k => axes_mono (E := [sD]) (by within) (by simpa [Dict.axes] using k)⟩ rfl (by simp) (Dict.valid _) fit))
omit p W A
omit Y in
theorem spare_four {A : Axes} {n} (h : 4 ∣ n) : spareOf A n = 0 := by
  have (v : ℕ) : roundUp n (4 / v.gcd 4) = n := by
    have d : 4 / v.gcd 4 ∣ 4 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)
    have p := Nat.pos_of_dvd_of_pos d (by decide); obtain ⟨c, rfl⟩ := d.trans h
    rw [roundUp, ceilDiv, Nat.add_sub_assoc p, Nat.mul_add_div p, Nat.div_eq_of_lt (by omega), add_zero, mul_comm]
  simp only [spareOf, this, Nat.sub_self]
omit Y in
theorem run_inj {t u : Grid.V} {a b} (h : t.run a b = u.run a b) : t = u :=
  congrArg Prod.fst (Option.some.inj (form?_form.symm.trans ((congrArg Tensor.form?.V h).trans form?_form)))
/-- The cut of the latent row. -/
theorem Does.latentCut {old : Menu.Stream.V} (o : (∀ k ∈ ["sums", "out"], "experts/latent/" ++ k ∈ st) ∧ ∀ k ∈ ["rest", "root", "factor", "value"], "experts/latent/" ++ k ∉ st)
    (tab : (κ).tab ((σ).rest B) ∈ tabs) (h : ∀ x, H x → PlainWording x ∧ Weights layer i w x ∧ Entered B ζ μ old r x) {name} :
    let L := quarters ++ inQuarter; let t := (σ).value B
    Does (cut.V { μ with name } KL.Super.Experts.latentCut KL.Super.Experts.latentBox L (times.V old.x (w "latent")) 1024 0
      (byToken.V μ "latent" L [("code", 11)] true >>= fun v => Part.store.V v "out" (Grid.field.V v.grid (v.start ++ "code") - 1024) >>= fun y =>
        pure (Grid.field.V v.grid (v.start ++ "code"), y))) fun y l => (∀ v ∈ l, v.Inside) ∧ ∃ v : Grid.V,
      (y.2 = v.run 0 11 ∧ v.Fair ∧ 11 ≤ v.table.width ∧ Grid.sized.V v = (μ).tokens ++ L) ∧
      Tells H l (cutNames (σ) ++ [t.table, (σ).out]) (fun x => Dimmed κ x ((σ).rules B (KL.Super.times ι (r.x B) "latent" (each [latent]) d) 0) ∧
        Dimmed κ x (Nemotron.laid t 11 0 []) ∧ x.Zero ((κ).rule ((σ).x B - (t.number 0 11 - 1024)))) tabs fun x =>
        Zoned ζ x (Seats.dict B) (Grid.field.V y.1.grid (y.1.start ++ "step")) (((σ).step B).val x.W) ∧ SitsOn ζ x (lD :: Seats.dict B) v t := by
  intro L t
  simp only [List.forall_mem_cons, String.reduceAppend] at o
  have := Kinded.renamed (Z := ζ) (m := μ) name
  have cd : cutDict (σ) B L = lD :: Seats.dict B := congrArg (fun A => (Nemotron.Axis.latent, A) :: Seats.dict B) bare_latent
  have fit x k : Fit' κ ζ x (lD :: Seats.dict B) := (fit_experts (h x k).1).mono (by within)
  have ne : L ≠ [] ∧ L.getLast!.masks = [] := ⟨List.cons_ne_nil _ _, by computes⟩
  have ok : Suits (σ) B κ KL.Super.Experts.latentCut L := ⟨rfl, by dsimp only [KL.Super.Hybrid.ExpertRules.small]; decide, cd ▸ Dict.valid _, ne, by dsimp only [KL.Super.Hybrid.ExpertRules.small]; computes, plainly,
    by simp [SuperCut.underBy, KL.Super.Hybrid.ExpertRules.small, KL.Super.Hybrid.Site.name, o], (by decide : 20 ≠ 94), List.nil_subset _⟩
  refine (Does.cutWith (s := σ) (A := L) (K := κ) (Z := ζ) (H := H) (fun a => ∃ v : Grid.V, a = v.run 0 11 ∧ v.Fair ∧ 11 ≤ v.table.width ∧ Grid.sized.V v = (μ).tokens ++ L)
    (U := fun y x => ∀ v : Grid.V, y.1 = v.run 0 11 → SitsOn ζ x (lD :: Seats.dict B) v t)
    ok ⟨by frees [KL.Super.times, Source.x, KL.Super.Hybrid.ExpertRules.small], List.nil_subset _⟩ tab
    (fun x k => ⟨cd ▸ fit x k, cd ▸ (latent_on (h x k).1 (h x k).2.1 (h x k).2.2.value).1, .congr (.mul .natCast .ofNat) fun _ _ _ _ => rfl, .ofNat⟩)
    ((Does.byToken ζ t.table (Seats.groups B ++ [lD].map (·.2)) 0 ne (by computes)).bind fun v l0 ⟨A, N⟩ => ?_)).mono
    fun y l ⟨⟨a, v, b⟩, T⟩ => ⟨a, v, b, T.1, fun x k => let ⟨R, _, u⟩ := T.2 x k; ⟨R.step.1 ▸ .run R.sits R.step.2, u v b.1⟩⟩
  have S1 := Berth.each (K := κ) (Z := ζ) (n := t.table) [lD] N.on.fair (.of_eq N.sized) (Dict.valid _) (.of_eq (by simp [Dict.axes, L, bare_latent])) plainly
    (by simp [SuperCut.underBy, t, KL.Super.Hybrid.ExpertRules.small, KL.Super.Hybrid.Site.value, cell, o]) (by simp [Dict.vars])
  have e : Grid.field.V v.grid (v.start ++ "code") = v.grid.run 0 11 := N.fielded.field "code" (.head _)
  have le : 11 ≤ v.grid.table.width := N.width.ge
  rw [e]
  refine .one (.storedOn (σ).out (Seats.groups B ++ [lD].map (·.2)) S1.fair.masks) fun y s => ?_
  have free : (t.number 0 11 - 1024 : Spec.Ex).free ⊆ varsOf (tok B (Dict.vars [lD])) := by frees [t, KL.Super.Hybrid.Site.value, KL.Super.Hybrid.ExpertRules.small, Dict.vars, List.map]
  have T1 := Tends.kept (S := S1) (H := fun _ => True) (fun _ => Tells.keptK (n := (σ).out) S1.valid _ S1.spells s (S1.sized ▸ S1.covers) S1.spans
    ⟨by simp [SuperCut.underBy, KL.Super.Hybrid.ExpertRules.small, cell, o], S1.exact, free⟩ (fun x k => ⟨k.1.1, (Zoned.congr (.sub (.run k.1.2 le) .ofNat) fun _ _ _ _ => by rw [Masks.sums_sub, Masks.sums_number]; rfl).1⟩)
    (.nil fun _ => And.right)) (List.append_subset.2 ⟨fun _ => id, free⟩)
  refine .pure ⟨⟨List.forall_mem_append.2 ⟨A.inside S1, T1.calm⟩, fun a n g m => ?_⟩, v.grid, ⟨⟨rfl, le⟩, _, rfl, N.on.fair, le, N.sized⟩, ?_⟩
  · obtain ⟨u, rfl, k⟩ := A
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, Event.kept.injEq, List.not_mem_nil, or_false] at m
    exact m.elim (fun m => nomatch ((k _ _ _ _ S1 fun _ => True).tell []).names.subset (List.mem_filterMap.2 ⟨_, m, rfl⟩)) fun m => m.1 ▸ rfl
  · exact Tells.recast (A.first (l' := _ ++ []) N S1 (by decide) fit (T1.ahead (fun x k => ⟨k.2.2, trivial⟩) (.nil fun x k =>
      ⟨⟨cd ▸ k.1.2.2.2, cd ▸ k.2.on⟩, fun u q => run_inj q ▸ k.1.2.2.2⟩))) .rfl fun x _ => by simp only [known_zero, List.forall_mem_singleton, and_true]; rfl
omit Y in
include S in
theorem Lain.axes {p A fields n h} (N : Lain p ((μ).tokens ++ A) fields n h) [Switch layer "super" "experts"] (u) :
    u ∈ Grid.axes.V p.grid ↔ u ∈ tokens ∨ u ∈ Readable.bare A := by
  rw [← N.on.fair.axes.2.1.unmasked.bare, ← bare_masked (ms := p.grid.masks), ← Grid.sized.V, N.sized, bare_append, Inner.tokens (Z := ζ), List.mem_append]
instance : (zone layer "experts").Marks (Bounds.pick :: routedNeurons) := inferInstanceAs (Zone.Marks _ ([boundedOf "pick" Depth.picks.2] ++ routedNeurons))
/-- **Experts.** -/
theorem experts {K : String → Masks} (e : K "experts" = κ) (o : ∀ key ∈ expertKeys, key ∈ st ↔ key ∈ KL.Super.Hybrid.storedKeys)
    (h : ∀ x, H x → PlainWording x ∧ Based ExpertRules.data x.W) :
    Closes B "experts" (gathered (i + 1)) (Hybrid.experts.V · · layer) H layer i (expertKeys.map (cell ι)) K (expertsPart B i) := by
  intro w old into c
  have yes key (m : key ∈ expertKeys ∧ key ∈ KL.Super.Hybrid.storedKeys := by decide +kernel) : key ∈ st := (o key m.1).2 m.2
  have no key (m : key ∈ expertKeys ∧ key ∉ KL.Super.Hybrid.storedKeys := by decide +kernel) : key ∉ st := fun k => m.2 ((o key m.1).1 k)
  have on key (m : key ∈ st) : (κ).stored (cell ι key) := decide_eq_true m
  have off key (m : key ∉ st) : ¬(κ).stored (cell ι key) := fun k => m (of_decide_eq_true k)
  generalize hH : (fun x => H x ∧ Weights layer i w x ∧ Entered B ζ μ old (middle B i) x ∧ Target B into (cell (i + 1) "stream") (cell (i + 1) "stream/x") x) = H₀
  have k₀ x (k : H₀ x) : (PlainWording x ∧ Based ExpertRules.data x.W) ∧ Weights layer i w x ∧ Entered B ζ μ old (middle B i) x ∧
    Target B into (cell (i + 1) "stream") (cell (i + 1) "stream/x") x := (hH ▸ k :).imp_left (h x)
  generalize hT : tabsOf K [expertsPart B i] = tabs
  have tab q (m : q ∈ (expertsPart B i).tabs) : (κ).tab q ∈ tabs := hT ▸ List.mem_flatMap.2 ⟨_, .head _, e ▸ List.mem_map_of_mem m⟩
  have nth n (lt : n < 5 := by decide) : (κ).tab ((KL.Super.Hybrid.ExpertRules.tabs B ι (middle B i))[n]'lt) ∈ tabs := tab _ (.tail _ (List.getElem_mem _))
  have fit x k {D} (s : D ⊆ _ := by within) : Fit' κ ζ x D := (fit_experts (B := B) (k₀ x k).1.1).mono s
  let L := quarters ++ inQuarter; let F : Dict := [yD layer, lD]; let t := (σ).value B
  unfold Ends Hybrid.experts.V
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, LawfulMonad.pure_bind]
  refine .made makes_superByte ?_
  rintro _ rfl
  have mb : (ζ).Marks (superByte layer :: L) := inferInstanceAs (Zone.Marks _ ([superByte layer] ++ L))
  have sb : Sized [superByte layer] := (Zone.Marks.sized ζ).1
  refine (Does.latentCut (r := middle B i) (H := H₀) ⟨by simp only [List.forall_mem_cons]; exact ⟨yes _, yes _, nofun⟩,
    by simp only [List.forall_mem_cons]; exact ⟨no _, no _, no _, no _, nofun⟩⟩ (tab _ (.tail _ (.head _)))
    fun x k => ⟨(k₀ x k).1.1, (k₀ x k).2.1, (k₀ x k).2.2.1⟩).bind fun y l1 ⟨i1, v, ⟨ev, G, le, sv⟩, T1⟩ => ?_
  rw [ev]
  refine .made makes_view ?_
  rintro _ ⟨rfl, _⟩
  refine (Does.coded _ sb ⟨le, by decide⟩ (by decide)).bind ?_
  rintro c2 _ ⟨⟨rfl, a2, -⟩, v2⟩
  refine .made makes_view ?_
  rintro _ ⟨rfl, _⟩
  refine (Does.coded _ sb ⟨le, by decide⟩ (by decide)).bind ?_
  rintro c3 _ ⟨⟨rfl, a3, -⟩, v3⟩
  refine .one (.storedOn (cell ι "experts/latent/features") (Seats.groups B ++ F.map (·.2)) (Zone.Marks.sized (Z := ζ) (A := (μ).tokens ++ superByte layer :: L)).1.1) fun f sf => ?_
  let H₁ : Known := fun x => (H₀ x ∧ Zoned ζ x (Seats.dict B) (Grid.field.V y.1.grid (y.1.start ++ "step")) (((σ).step B).val x.W) ∧ SitsOn ζ x (lD :: Seats.dict B) v t) ∧
    NamedOn x (cell ι "experts/latent/features") (Seats.groups B ++ F.map (·.2)) ((μ).tokens ++ superByte layer :: L) f
  refine (Does.route (r := middle B i) (H := H₁) (coded := latentForms B (i + 1)) ⟨yes _, fun k m => no _ (by revert k; decide +kernel)⟩ (nth 1)
    fun x k => ⟨⟨(k₀ x k.1.1).1.1, (k₀ x k.1.1).1.2, (k₀ x k.1.1).2.1⟩, (k₀ x k.1.1).2.2.1.value, k.1.2.1⟩).bind fun z l2 ⟨i2, T2⟩ => ?_
  let H₂ : Known := fun x => H₁ x ∧ (Zoned ζ x ([ownD, eD, pD] ++ Seats.dict B) z.1 ((hot B ι).val x.W) ∧ ∀ u, u ∈ z.1.axes ↔ u ∈ Dict.axes ([ownD, eD, pD] ++ Seats.dict B)) ∧
    Zoned ζ x (pD :: Seats.dict B) z.2 ((KL.Super.Hybrid.ExpertRules.share B ι).val x.W) ∧ Dark ζ x z.2 pD.2
  have bf : Readable.bare (superByte layer :: L) = F.axes := by rw [← List.singleton_append, bare_append, bare_latent]; simp [F, Dict.axes]
  have loc {x n g A D ixs} {a : Atom.V} [(ζ).Marks A] (k : NamedOn x n g ((μ).tokens ++ A) a) (s : Spells D ixs g) (u : Readable.bare A ⊆ Dict.axes D) :
    Local ζ μ x D A a ((Spec.Ex.leaf n ixs).val x.W) := ⟨k.on s (lights_tokens fun _ m => .inl (u m)), k.bounded, k.off⟩
  refine (Does.byToken ζ (cell ι "experts/routed/table") (Seats.groups B ++ [pD, nD].map (·.2)) 0 ⟨List.cons_ne_nil _ _, by rw [routedNeurons_eq]; rfl⟩
    (spare_four (by decide))).bind fun p l3 ⟨A3, N3⟩ => ?_
  have S3 := Berth.each (K := κ) (Z := ζ) [pD, nD] N3.on.fair (.of_eq N3.sized) (Dict.valid _) (.of_eq (by simp [Dict.axes]; rfl)) plainly (off _ (no "experts/routed/table")) (by simp [Dict.vars])
  refine Does.bind (Tending.mirror (S := S3) (H := H₂) (z := raised B ι) (cell ι "experts/routed/plus") N3.fielded (on _ (yes _)) ⟨?_, fun x _ k =>
    raised_on (k₀ x k.1.1.1).1.1 (k₀ x k.1.1.1).2.1 k.2.1 (loc k.1.2 (spells_with F rfl fun _ => id) (bf ▸ axes_mono (List.subset_append_left ..)))⟩) fun a l4 T4 =>
    .made (makes_numbers' Names.bare) fun br sbr => (Does.byToken ζ (cell ι "experts/routed/total") (Seats.groups B ++ [L]) 0 (by exact ⟨List.cons_ne_nil _ _, by computes⟩)
      (spare_four (by decide))).bind fun q l5 ⟨A5, N5⟩ => ?_
  · frees [raised, KL.Super.times, hot, KL.Super.Hybrid.ExpertRules.features, KL.Super.Hybrid.ExpertRules.high, KL.Super.Hybrid.ExpertRules.low, KL.Super.Hybrid.ExpertRules.which,
      KL.Super.stored, KL.Super.entry, Dict.vars, List.map]
  have S5 := Berth.kind (K := κ) (Z := ζ) (ixs := [.on [quarter, narrow]]) (more := [L]) [uD, vD] N5.on.fair (.of_eq N5.sized) (Dict.valid _) (.of_eq (by simp [Dict.axes, bare_latent]))
    ⟨.two (by simp) (by simp) .nil, .of_eq (by simp [L, bare_latent]), fun _ => .rfl⟩ plainly (off _ (no "experts/routed/total")) (by simp [Dict.vars])
  let H₃ : Known := fun x => H₂ x ∧ Zoned ζ x ([pD, nD] ++ Seats.dict B) a ((mirrored (routed B ι) (plus B ι)).val x.W) ∧ Across x p.grid a
  refine Does.bind (Tending.clamp (S := S5) (H := H₃) (z := .sum KL.Super.Axis.strand (datum "super/braid" [quarter, KL.Super.Axis.strand] * down B ι)) N5.fielded (by decide)
    ⟨?_, fun x _ k => have j := k₀ x k.1.1.1.1; braided_on j.1.2 j.1.1 sbr.1 (down_on j.1.1 j.2.1 k.1.2.1 k.2.1 (fun u => (k.2.2.axes u).trans (N3.axes u)) k.1.2.2)⟩) fun b l6 T6 =>
    (Does.keep S5 (cell ι "experts/routed/gathered") (clamped · 0 25 22) (on _ (yes _)) form_clamped).bind fun g l7 T7 =>
    (Does.byToken ζ (cell ι "experts/after_experts/table") (Seats.groups B ++ [sD].map (·.2)) 0 (by exact ⟨List.cons_ne_nil _ _, rfl⟩) (spare_four (by decide))).bind fun u l8 ⟨A8, N8⟩ => ?_
  · frees [down, datum, KL.Super.Hybrid.ExpertRules.share, Nemotron.rounded, KL.Super.Hybrid.ExpertRules.shares, KL.Super.times, hot, KL.Super.mirrored, routed, plus,
      KL.Super.Hybrid.ExpertRules.high, KL.Super.Hybrid.ExpertRules.low, KL.Super.Hybrid.ExpertRules.which, KL.Super.stored, KL.Super.entry]
  have S8 := Berth.each (K := κ) (Z := ζ) [sD] N8.on.fair (.of_eq N8.sized) (Dict.valid _) (.of_eq (by simp [Dict.axes])) plainly (off _ (no "experts/after_experts/table")) (by simp [Dict.vars])
  refine Does.bind (Tending.rectifier (S := S8) (H := H₀) (z := timesCoded ι ((middle B i).features B) "shared_up" (each [KL.Super.Hybrid.shared]) d) N8.fielded ⟨?_, fun x _ k =>
    Weighs.onto [bD, dD] [sD] _ [sD, bD, dD] ((k₀ x k).2.1.nth 28) (k₀ x k).2.2.1.features.on ((k₀ x k).2.2.1.features.axes _ (by simp [Dict.axes]; rfl)) rfl (by simp) (Dict.valid _) (fit x k)⟩)
    fun s l9 T9 => (ended (K := κ) (Z := ζ) (j := ι) (scope := "experts/after_experts/") (z := update B ι) (H := fun x => (H₀ x ∧ S5.Named x (cell ι "experts/routed/gathered") g) ∧
        Zoned ζ x ([sD] ++ Seats.dict B) s ((rectified (common B ι) 13 6).val x.W) ∧ Across x u.grid s)
      (suits (by simp) ⟨yes _, by simp only [List.forall_mem_cons]; exact ⟨no _, no _, no _, nofun⟩⟩) c (bare_eq Names.bare) ⟨?_, (middle_facts (K := κ)).2⟩ middle_facts.1 (Dict.valid _)
      fun x k => have j := k₀ x k.1.1; ⟨⟨fit x k.1.1, j.2.2.2, j.1.1.number (key := "super/start_count") (by simp [modelNumbers])⟩, j.2.2.1,
        update_on j.1.1 j.2.1 (loc (N5.sized ▸ k.1.2.named) (spells_with [lD] rfl fun _ => id) (by simp [Dict.axes, bare_latent])) k.2.1 fun u => (k.2.2.axes u).trans (N8.axes u),
        List.forall_mem_cons.2 ⟨j.2.1.nth 31, List.forall_mem_singleton.2 (j.2.1.nth 32)⟩⟩).mono fun s' l10 ⟨⟨i10, b10⟩, T10⟩ => ⟨⟨?_, b10⟩, ?_⟩
  · frees [timesCoded, KL.Super.times, Source.features, Dict.vars, List.map]
  · frees [update, KL.Super.times, KL.Super.stored, KL.Super.matrix, rectified, KL.Super.Hybrid.ExpertRules.common, KL.Super.entry]
  · simp only [List.nil_append, List.forall_mem_append, List.forall_mem_cons]
    exact ⟨i1, trivial, i2, A3.inside S3, T4.calm, A5.inside S5, T6.calm, T7.2.calm, A8.inside S8, T9.calm, i10⟩
  rw [← List.append_nil l10]
  refine Tells.recast (T1.append (fun _ => id) (fun _ => id) (.keptK (K := κ) (Z := ζ) (D := F ++ Seats.dict B) (Dict.valid _) (latentForms B (i + 1)) (spells_with F rfl fun _ => id) sf
    (covers_tok sf.1.1.2.1 (.of_eq ?_)) (spans_kind F (.of_eq bf) .rfl) ⟨on _ (yes _), .tok lacks F fun _ => .rfl, ?_⟩ (fun x k => ⟨fit x k.1 (by simp +contextual [F, List.subset_def, or_imp]), ?_⟩)
    (T2.append (fun _ => id) (fun _ => id)
    (A3.table N3 S3 T4 (by decide) (fun x k => ⟨fit x k.1.1.1, fun _ => k⟩) (fun _ => ⟨nth 2, List.Subset.refl _⟩)
    (A5.table N5 S5 T6 (by decide) (fun x k => ⟨fit x k.1.1.1.1, fun _ => ⟨k.1, k.2.2.2.1, k.2.2.2.2.1⟩⟩) (fun _ => ⟨nth 4, List.nil_subset _⟩)
    (T7.2.ahead (fun x k => ⟨k.2.2.1, k.2.2.2.1⟩)
    (A8.table N8 S8 T9 (by decide) (fun x k => ⟨fit x k.1.1.1.1.1.1, fun _ => k.1.1.1.1.1.1⟩) (fun _ => ⟨nth 3, List.nil_subset _⟩)
    (T10.append (fun x k => ⟨⟨k.1.1.1.1.1.1.1, k.1.2⟩, k.2.2.2⟩) (List.cons_subset.2 ⟨tab _ (.head _), List.nil_subset _⟩) (.nil fun _ => And.right))))))))) (.of_eq ?_) fun x _ => ?_
  · rw [bare_append, Inner.tokens (Z := ζ), bf]; rfl
  · frees [latentForms, switch, KL.Menu.word, KL.Super.Hybrid.forms, KL.Super.Hybrid.Site.value, KL.Super.Hybrid.ExpertRules.small, F, Dict.vars, List.map]
  · have part kind [Switch layer "super" kind] {a φ} (m : kind ∈ _ := by decide) (z : Zoned ζ x (F ++ Seats.dict B) a φ) : Eqs ζ x (F ++ Seats.dict B)
        (Menu.View.on.V (kindOf layer kind) * a) fun e => (switch (i + 1) kind).val x.W e * φ e :=
      (Eqs.on (Z := zone layer kind) fun e _ => switch_is (k₀ x k.1).1.1 kind m e).mul z.1 (.inl rfl)
    have li : (ζ).Lights (F ++ Seats.dict B) (Bounds' [superByte layer]) := Zone.lights fun _ m => .inl (axes_mono (E := [yD layer]) (by simp [F]) (by simpa [Dict.axes] using m))
    have si := k.2.2.mono (E := F ++ Seats.dict B) (by simp +contextual [F, List.subset_def, or_imp])
    refine (Eqs.added (.cons (part "two_bytes" (z := v2 _ _ _ _ piece si (.head _) li)) (.cons (part "three_bytes" (z := v3 _ _ _ _ piece si (.head _) li)) .nil)) ?_).congr
      fun _ _ _ _ => by simp [latentForms, switch, KL.Menu.word, KL.Super.Hybrid.forms, t]
    simp only [List.forall_mem_cons]
    exact ⟨List.ne_nil_of_mem (mem_mul.2 (.inr ((a2 _).2 (.inl (.head _))))), List.ne_nil_of_mem (mem_mul.2 (.inr ((a3 _).2 (.inl (.head _))))), nofun⟩
  · simp [expertKeys, routeKeys, cutNames, KL.Super.Hybrid.Site.name, KL.Super.Hybrid.Site.value, KL.Super.Hybrid.ExpertRules.small, KL.Super.Hybrid.site, cell]
  · simp only [known, expertsPart, KL.Super.Hybrid.Part.rules, List.forall_mem_singleton, e, masked_all, List.forall_mem_cons, List.map_cons, List.map_nil, ending,
      KL.Super.Hybrid.Site.rules, KL.Super.Hybrid.ExpertRules.tabs, KL.Super.Hybrid.ExpertRules.others, routerTab, known_zero, dimmed_laid (w := 11), List.extract, List.drop, List.take,
      List.getElem_cons_succ, List.getElem_cons_zero, prescribed, masked_iff (R := { zero := _ })]
    exact ⟨fun ⟨⟨⟨t0, o0⟩, ⟨s, _⟩, z1⟩, z2, ⟨t1, o1, o2, o3, o4, o5⟩, t2, t4, z, t3, ⟨g, n⟩, _⟩ =>
      ⟨⟨⟨g, t0, t1, t2, t3, t4⟩, ⟨o0, o1, o2, o3, o4, o5, ⟨s, z1, z2⟩, z, nofun, nofun⟩, n⟩, nofun, fun _ => nofun⟩,
      fun ⟨⟨⟨g, t0, t1, t2, t3, t4⟩, ⟨o0, o1, o2, o3, o4, o5, ⟨s, z1, z2⟩, z, _⟩, n⟩, _⟩ =>
        ⟨⟨⟨t0, o0⟩, ⟨s, nofun⟩, z1⟩, z2, ⟨t1, o1, o2, o3, o4, o5⟩, t2, t4, z, t3, ⟨g, n⟩, trivial⟩⟩
end Readable.Direct.Super
