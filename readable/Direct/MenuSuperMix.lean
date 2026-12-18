-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- State space blocks between the stream and its weights. -/
import Direct.MenuSuperFamily
import Direct.MenuMamba
import Direct.MenuMambaNear
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid
open KL.Menu (Depth)
open scoped Classical
open KL.Super.Hybrid (d group head after mixing mixer kindAt switch number storedKeys mixerPart least)
open KL.Super.Mamba (last)
open KL.Super.Axis (byte)
open Nemotron (tok each)
open Mamba (sideD stateD nearKeys near geoNear)
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] {B : Batch} [S : Classy B] [Menu.Reach] {layer : String} {i : ℕ} [Y : LayerNo layer i]
  {H : Known} {K : Masks} {Z : Zone} {x : Both} {w : String → Tensor.V} {old into : Menu.Stream.V} {r : KL.Super.Hybrid.Source} {y : Atom.V} {m : Menu.View} {n : Nm} {a b : Tensor.V}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
abbrev gD : Var × Axes := (group, Readable.bare [boundedOf "group" 8])
abbrev mD : Var × Axes := (head, Readable.bare [boundedOf "member0" 8, axis "member1" 2])
abbrev tapD : Var × Axes := (Nemotron.Axis.tap, [tap])
def breed (wide : Bool) : String := if wide then "wide" else "narrow"
instance {wide} : Fact (breed wide ∈ ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"]) := ⟨by cases wide <;> decide⟩
instance : Fact ("state_space" ∈ ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"]) := ⟨by decide⟩
include Y in
theorem breed_in {wide} (h : Up layer "super" (breed wide)) : Up layer "super" "state_space" :=
  (O.two (layer := layer) (family := "super") (whole := "state_space") (a := "narrow") (b := "wide")).1.2 (by cases wide; exacts [.inl h, .inr h])
instance {wide} : Inner (zone layer (breed wide)) (kindOf layer "state_space") := inner_view breed_in
omit Y in
theorem step_plain : (after B i).step.free ⊆ Spec.varsOf (tok B []) ∧ K.sums (after B i).step = (after B i).step := by
  cases i <;> refine ⟨?_, rfl⟩ <;> frees [KL.Super.Hybrid.after, KL.Super.Hybrid.ofStream, switch, KL.Menu.word, KL.Super.Hybrid.Site.step, KL.Super.Hybrid.Site.words]
omit Y in
theorem Ends.recast {act names R R' tabs tabs' step step' cap cap'} (h : Ends B into H act names R tabs step cap) (r : ∀ x, R x ↔ R' x) (u : tabs ⊆ tabs')
    (s : step = step') (c : cap = cap') : Ends B into H act names R' tabs' step' cap' :=
  s ▸ c ▸ h.mono fun _ _ => .imp_right (·.mono (fun _ => id) .rfl (fun x _ => r x) u)
local notation "ι" => (256 + (i + 1) : ℕ)
def lastSum (B : Batch) (i : ℕ) (wide : Bool) (n : Nm) : Spec.Ex :=
  .sums [group, head] (KL.Super.times (256 + (i + 1)) (.leaf n (tok B [group, head, Nemotron.Axis.channel])) (last wide) (each [d, group, head]) Nemotron.Axis.channel)
/-- The last matrix, and the cut. -/
theorem closes (wide) (p : Plainly' K) (o : let s := mixing (i + 1) wide; K.stored (s.name "sums") ∧ ∀ k ∈ ["rest", "root", "factor"], ¬K.stored (s.name k))
    (c : Coded into.table (kindOf layer "state_space").tokens) : let Z := zone layer (breed wide); let m := kindOf layer (breed wide); let s := mixing (i + 1) wide
    (∀ x, H x → (PlainWording x ∧ Weights layer i w x ∧ Fit' K Z x (gD :: mD :: Mamba.cD :: rowDict B)) ∧ Target B into s.code s.out x ∧ Entered B Z m old (after B i) x ∧
      NamedOn x n (Seats.groups B ++ [gD, mD, Mamba.cD].map (·.2)) (m.tokens ++ (mixerHeads ++ headChannels)) y) →
    Ends B into H (ended.V m w (last wide) (mixer wide) old (times.V y (w (last wide))) into) (cutNames s)
      (Dimmed K · (s.rules B (KL.Super.Hybrid.added B ι (last wide) (after B i) (lastSum B i wide n)) (least (mixer wide) ι (last wide)))) [K.tab (s.rest B)]
      (K.switch * s.step B) (K.switch * s.marker B) := by
  intro Z m s h
  have : Z.Marks mixerHeads := have := KindZone.marks (Z := Z) [axis "member1" 2]; inferInstanceAs (Z.Marks [boundedOf "group" 8, boundedOf "member0" 8, _])
  refine ended (Z := Z) ⟨rfl, ⟨by cases wide <;> decide, Nat.one_lt_two, (by decide : 0 < 5)⟩, Dict.valid (rowDict B), by rw [S.channels]; exact ⟨nofun, rfl⟩,
    by rw [S.channels]; cases wide <;> computes, p, o, (by decide : 6 ≠ 94), nofun⟩ c (Inner.tokens (Z := Z)) ⟨by frees [lastSum, KL.Super.times], (step_plain (K := K)).1⟩ step_plain.2
    (Dict.valid _) fun x k => ?_
  obtain ⟨⟨p, W, f⟩, t, e, q⟩ := h x k
  have l : Local Z m x ([gD, mD, Mamba.cD] ++ Seats.dict B) _ y _ := ⟨q.on (spells_with _ rfl fun _ => id) (lights_tokens fun _ k => .inl (List.mem_append_left (Seats.dict B).axes k)), q.bounded, q.off⟩
  refine ⟨⟨f.mono (by part_of), t, p.number (key := "super/start_count") (by simp [modelNumbers])⟩, e,
    Weighs.onto [gD, mD, Mamba.cD] [dD] _ [dD, gD, mD, Mamba.cD] ?_ l.on (l.axes _ rfl) rfl (by simp) (Dict.valid _) (f.mono (by simp)), ?_⟩ <;> cases wide
  exacts [W.nth 34, W.nth 37, List.forall_mem_cons.2 ⟨W.nth 35, List.forall_mem_singleton.2 (W.nth 36)⟩, List.forall_mem_cons.2 ⟨W.nth 38, List.forall_mem_singleton.2 (W.nth 39)⟩]
abbrev mixDict (B : Batch) [Classy B] : Dict := gD :: mD :: Mamba.cD :: sideD :: stateD :: tapD :: bD :: (nearKeys B ++ rowDict B)
theorem fit_mixer {kind st} (h : PlainWording x) (k : kind ∈ ["state_space", "narrow", "wide"]) : Fit' (under i kind st) (zone layer kind) x (mixDict B) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl | rfl <;>
    exact (((((((((fit_row h (by decide)).plain _ _).plain _ _).plain _ _).plain _ _).plain _ _).plain _ _).plain _ _).cons h.gate_member.masked).cons h.gate_group.masked
omit Y in
theorem coded_sum [Inner Z m] (F : Dict) {key} (f : Fit' K Z x (mixDict B)) (l : Local Z m x (wideDict B) (three :: channels) y ((r.features B).val x.W))
    (W : Weighs Z x ⟨.weight, ι, key⟩ ((F ++ [bD, dD]).map (·.2)) a) (V : Dict.Valid ([bD, dD] ++ (F ++ Seats.dict B)) := by exact Dict.valid _) :
    Zoned Z x (F ++ Seats.dict B) (times.V y a) ((K.sums ((r.features B * .leaf ⟨.weight, ι, key⟩ (each (F ++ [bD, dD]).vars)).sums (Dict.vars [bD, dD]))).val x.W) :=
  W.onto [bD, dD] F _ _ l.on (l.axes _ (by simp [Dict.axes]; rfl)) rfl (by simp +contextual [List.subset_def, or_imp]) V (f.mono (by simp))
variable (h : B.spans = 32 ∨ B.spans = 128 ∨ B.spans = 256)
include h
omit Y h in
include S in
theorem zn_near {p} : Mamba.Zn (zoneAt layer p) :=
  { (inferInstance : KindZone _) with
    group := inferInstanceAs (Zone.Marks _ [boundedOf "group" 8]), member := inferInstanceAs (Zone.Marks _ [boundedOf "member0" 8])
    text := by rw [Mamba.text_near B]; exact KindZone.all ([span, Model.pos] ++ [keySpan, Model.key]) }
omit Y in
theorem tapped_sum [Inner Z m] [Mamba.Zn Z] (F : Dict) {key back} (f : Fit' K Z x (mixDict B)) (l : Local Z m x (wideDict B) (three :: channels) y ((r.features B).val x.W))
    (W : Weighs Z x ⟨.weight, ι, key⟩ ((gD :: F ++ [bD, dD]).map (·.2)) a) (T : Weighs Z x ⟨.weight, ι, key ++ "_taps"⟩ ((gD :: F ++ [tapD]).map (·.2)) b)
    (R : Mamba.Recent (B := B) K (· = x) back) (V : Dict.Valid ([bD, dD] ++ (tapD :: nearKeys B ++ (gD :: F ++ Seats.dict B))) := by exact Dict.valid _) :
    Zoned Z x (gD :: F ++ Seats.dict B) (Tensor.summed.V (back.recent * b * times.V (earlier.V y) a) (tap :: keys))
      ((K.sums (Mamba.tapped B ι r key (Dict.vars (gD :: F)))).val x.W) := by
  let _ := near B ι r; let _ := geoNear ι r h
  have e : Zoned Z x (nearKeys B ++ (gD :: [bD, dD] ++ Seats.dict B)) _ fun e => (r.features B).val x.W (e ∘ Mamba.toKey B) := (l.on.mono (E := Mamba.atG [bD, dD]) (List.subset_cons_self ..)).earlier (Mamba.still _)
  have ax := l.axes (B := B) [bD, dD] (by simp [Dict.axes]; rfl); have nd := V.nodup
  have far : ∀ u ∈ Dict.axes [bD, dD], u ∉ text := Names.disjoint ([three] ++ (Readable.bare channels ++ [])) text
  have t := W.times (z := .leaf (r.name "features") (Nemotron.earlier B [byte 3, d])) [bD, dD] ((e.mono (by part_of)).congr fun _ e _ _ => by
      simp [KL.Super.Hybrid.Source.features, Nemotron.earlier, tok, Batch.token, Mamba.toKey_text, Mamba.toKey_other])
    (spells_each _ rfl (by part_of)) (List.flatMap_def ▸ axes_mono (by part_of)) V (f.mono (by simp)) fun u => by
      rw [← List.flatMap_def, ← Dict.axes, axes_append, Hybrid.earlier.V, mem_rename Names.bare Names.bare]
      refine ⟨fun k => ⟨⟨u, ax.1 k, (newName_cases ..).resolve_right fun c => far u k (List.of_mem_zip c).1⟩, List.mem_append_right _ k⟩, fun ⟨⟨v, j, e⟩, k⟩ => (List.mem_append.1 k).resolve_left fun k => ?_⟩
      simp only [axes_append, List.nodup_append, List.mem_append] at nd ax
      obtain q | q := newName_cases text keys v <;> rw [e] at q
      · exact (List.mem_append.1 (ax.2 (q ▸ j))).elim (nd.2.2 _ · _ (.inr (.inl k)) rfl) (nd.2.1.2.1.2.2 _ k _ · rfl)
      · exact nd.2.1.2.2 u (.tail _ (List.of_mem_zip q).2) u (.inl k) rfl
  have z := ((R x rfl).on.mono (by part_of)).mul (T.on _ _ (spells_each _ rfl (by part_of)) (List.flatMap_def ▸ axes_mono (by part_of))) |>.mul t
  refine Zoned.sumsK (A := tap :: keys) (z := _ * _ * KL.Super.timesCoded ι _ key (each (Dict.vars (gD :: F))) d) (tapD :: nearKeys B) (z.congr fun _ _ _ _ => ?_) (V.sub (List.sublist_append_right ..)) (.of_eq rfl)
    (.free z.fair (KindZone.all [tap, keySpan, Model.key])) (f.mono (by simp))
  simp [KL.Super.timesCoded, KL.Super.times, KL.Super.matrix, Nemotron.weights, Dict.vars, each]
omit Y h in
theorem kit_near {kind} : Mamba.Kit (under i kind storedKeys) :=
  ⟨lacks, rfl, fun _ k m => decide_eq_true ((by decide +kernel : ∀ k ∈ Mamba.keptKeys, k ∈ storedKeys) k m),
    fun _ k m c => (by decide +kernel : ∀ k ∈ Mamba.tableKeys, k ∉ storedKeys) k m (of_decide_eq_true c)⟩
theorem weighted_near {p} (W : Weights layer i w x) (u : p → Up layer "super" "state_space") : letI := near B ι r; letI := geoNear ι r h
    Mamba.Weighted K (zoneAt layer p) w x := by
  let _ := near B ι r; let _ := geoNear ι r h
  have on (F : Dict) {key} (k : Weighs (zone layer "state_space") x ⟨.weight, ι, key⟩ (F.map (·.2)) (w key)) := (k.inside u).on (F ++ Seats.dict B) _
    (spells_each _ rfl (List.subset_append_left ..)) (List.flatMap_def ▸ axes_mono (List.subset_append_left ..))
  refine ⟨?_, ?_, on [gD, sideD, stateD] (W.nth 5)⟩ <;> simp only [List.forall_mem_cons]
  exacts [⟨on [gD, mD] (W.nth 9), on [gD, mD] (W.nth 10), on [gD, mD] (W.nth 11), on [gD, mD] (W.nth 12), on [gD, mD] (W.nth 13), nofun⟩,
    ⟨on [gD, mD, Mamba.cD] (W.nth 2), on [gD, mD, Mamba.cD] (W.nth 7), nofun⟩]
def mixNames (i : ℕ) : List Nm := let own wide := Mamba.ownNames (kindAt (i + 1) wide) ++ cutNames (mixing (i + 1) wide); Mamba.sharedNames (256 + (i + 1)) ++ own false ++ own true
set_option maxHeartbeats 400000 in
open KL.Super.Hybrid.MambaRules in
/-- **State space blocks** on shared slots. -/
theorem mixes {back} (base : ∀ x, H x → PlainWording x ∧ Based (data B) x.W)
    (b : ∀ K : Masks, K.Lacks [35] → @Mamba.Behinds _ _ _ _ (near B ι (after B i)) S (geoNear ι _ h) K H back ∧ Mamba.Recent (B := B) K H back) :
    Mixes B (fun kinds m w old => stateSpace.V back m w (sums.V back w old.features) kinds old) H layer i (mixNames i) (SuperCut.under (i + 1))
      [⟨"state_space", tabs B ι (after B i), .all (hashed B ι), promised B ι⟩, mixerPart B i false, mixerPart B i true] := by
  intro w old into c
  let Sc := near B ι (after B i); let _ := geoNear ι (after B i) h; have := Mamba.closedNear ι (after B i) (step_plain (K := under i "" [])).1
  have {p} := zn_near (B := B) (layer := layer) (p := p); have {kind} := kit_near (i := i) (kind := kind)
  generalize e : (fun x => H x ∧ _) = H'
  have k x := (congrFun e x).mpr
  have sub : nearKeys B ++ (gD :: mD :: Seats.dict B) ⊆ mixDict B := by part_of
  have recent kind x (a : H' x) : Mamba.Recent (B := B) (under i kind storedKeys) (· = x) back := by rintro _ rfl; exact (b _ lacks).2 _ (k _ a).1
  let T wide : Mamba.Breed := let s := mixing (i + 1) wide; let K := under i (breed wide) storedKeys
    ⟨K, zone layer (breed wide), kindOf layer (breed wide), kindAt (i + 1) wide, cutNames s, (Dimmed K · (s.rules B (KL.Super.Hybrid.added B ι (last wide) (after B i)
      (update B ι (kindAt (i + 1) wide) wide)) (least (mixer wide) ι (last wide)))), [K.tab (s.rest B)], K.switch * s.step B, K.switch * s.marker B⟩
  have handed wide : Mamba.Handed (zone layer "state_space") H' w (sums.V back w old.features) old into (after B i) ι (number "group_epsilon") wide (T wide) := by
    have fit x (a : H' x) : Fit' (T wide).K (T wide).Z x (mixDict B) := fit_mixer (base x (k x a).1).1 (by cases wide <;> decide)
    have own : Makes (Menu.View.own.V (T wide).k old.features) fun y => ∀ x, H' x →
        Local (T wide).Z (T wide).k x (wideDict B) (three :: Outline.channels) y (((after B i).features B).val x.W) :=
      (makes_own' (Z := (T wide).Z)).mono fun y p x a => have f := (k x a).2.2.1.features
        .of (p _ _ f.bounded f.on.fair (.inr ⟨_, rfl, rfl⟩) not_slot) (f.on.1.inside (zoneAt_inside breed_in)) (List.cons_subset_cons three (List.subset_append_left ..))
    refine ⟨fun _ => zoneAt_inside breed_in, fun x a => ⟨(fit x a).mono sub, weighted_near h (k x a).2.1 breed_in, (k x a).2.2.1.reads fun _ => zoneAt_inside breed_in,
      fun _ => Mamba.windows_near (base x (k x a).1).2 lacks rfl rfl ⟨rfl, rfl⟩ (by rw [← S.spans.1]; omega)⟩,
      own.bind fun y l => .pure fun x a => tapped_sum h [mD, Mamba.cD] (fit x a) (l x a) (((k x a).2.1.nth 0).inside breed_in) (((k x a).2.1.nth 1).inside breed_in) (recent _ x a),
      own.bind fun y l => .pure fun x a => coded_sum [gD, mD, Mamba.cD] (fit x a) (l x a) (((k x a).2.1.nth 6).inside breed_in),
      ⟨rfl, (makes_short (by decide)).mono fun _ v x a => (v.2 x _ 0 _).2 ((base x (k x a).1).1.number (key := "super/group_epsilon") (by simp [modelNumbers]))⟩,
      fun o s y U but u => closes wide plainly ⟨decide_eq_true (by decide +kernel : "mamba/add/" ++ "sums" ∈ storedKeys), fun j u c =>
        (by decide +kernel : ∀ j ∈ ["rest", "root", "factor"], "mamba/add/" ++ j ∉ storedKeys) j u (of_decide_eq_true c)⟩ (but.1.1 ▸ c) fun x a =>
        have ⟨p, q, z⟩ := u x a; have t := (k x p).2.2.2
        ⟨⟨(base x (k x p).1).1, (k x p).2.1, (fit x p).mono (by part_of)⟩, ⟨but.1.1 ▸ t.code, but.1.2.1 ▸ t.value⟩, z, q⟩⟩
  have o := (b (under i "state_space" storedKeys) lacks).1
  have shared : Mamba.Shared (under i "state_space" storedKeys) (zone layer "state_space") H' w (sums.V back w old.features) ι back (kindOf layer "state_space") :=
    ⟨⟨fun x a => o.last x (k x a).1, fun x a => o.opening x (k x a).1, o.number.mono fun _ p x a => p x (k x a).1⟩, fun x a =>
      have f := fit_mixer (B := B) (layer := layer) (st := storedKeys) (base x (k x a).1).1 (.head _); have l := (k x a).2.2.1.features; have W := (k x a).2.1
      ⟨f.mono sub, weighted_near h W id, tapped_sum h [sideD, stateD] f l (W.nth 3) (W.nth 4) (recent _ x a), coded_sum [gD, mD] f l (W.nth 8)⟩,
      Mamba.marking_near h fun x a => (base x (k x a).1).2⟩
  have main := Mamba.stateSpace shared (handed false) (handed true)
  rw [show (T false).k = kindOf layer "narrow" from rfl, show (T true).k = kindOf layer "wide" from rfl] at main
  refine Ends.recast main (fun x => ?_) ?_ (by computes) (by computes)
  · simp only [known, List.forall_mem_cons]
    simp only [(Mamba.near_promised B _ 0 false _).1, Mamba.Breed.told, Mamba.Told, T, Sc, Mamba.sharedRules, Mamba.ownRules, Mamba.near_tabs, Mamba.near_hashed, Mamba.near_own, Mamba.near_norm, Mamba.near_square,
      Mamba.near_promised, mixerPart, KL.Super.Hybrid.Part.rules, KL.Super.Hybrid.Site.rules, KL.Super.Hybrid.ending, masked_all, List.forall_mem_cons, List.forall_mem_append,
      List.map_cons, x.hold_iff, promised, ownPromised, breed, SuperCut.under, under, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, if_true,
      Bool.false_eq_true, if_false, imp_and]
    refine ⟨fun q => ?_, fun q => ?_⟩ <;> casesm* _ ∧ _ <;> (repeat' with_reducible apply And.intro) <;> with_reducible assumption
  · simp +contextual [tabsOf, Mamba.Breed.all, T, Sc, Mamba.near_tabs, Mamba.near_own, mixerPart, breed, SuperCut.under, List.subset_def, or_imp, -List.mem_map]
omit h in
include Y in
theorem mix_owned : Owned "mamba/" KL.Super.Hybrid.keys (i + 1) (mixNames i) := by
  have := Y.lt; have := KL.Menu.layers_le
  have f : Function.Injective fun q : ℕ × String => Nemotron.cell (q.1 + (i + 1)) q.2 := fun _ _ e => Prod.ext (Nat.add_right_cancel (congrArg (·.layer) e)) (congrArg (·.key) e)
  have : ∃ l : List (ℕ × String), mixNames i = l.map (fun q => Nemotron.cell (q.1 + (i + 1)) q.2) ∧ l.Nodup ∧
      ∀ q ∈ l, q.1 % 128 = 0 ∧ q.2 ∈ KL.Super.Hybrid.keys ∧ "mamba/".toList <+: q.2.toList :=
    ⟨(@mixNames ⟨.plain⟩ 0).map fun n => (n.layer - 1, n.key), rfl, by decide +kernel⟩
  obtain ⟨l, e, u, v⟩ := this
  exact e ▸ ⟨u.map f, List.forall_mem_map.2 fun q j => ⟨⟨rfl, by have := (v q j).1; show (_ + _) % _ = _; omega, (v q j).2.1⟩, (v q j).2.2⟩⟩
end Readable.Direct.Super
