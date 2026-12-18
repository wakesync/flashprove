-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A layer of the hybrid family, from its blocks. -/
import Direct.MenuSuperWeights
import Direct.MenuCut
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open scoped Classical
open KL.Super.Hybrid (Source d after middle mixing switch forms attended gathered ofMiddle ofStream)
open KL.Super (streamCode)
open KL.Super.Axis (byte)
open Nemotron (laid cell tok)
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] {B : Batch} [S : Classy B] [Menu.Reach] {layer : String} {i : ℕ}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
abbrev Kind := KL.Super.Hybrid.Part
theorem code_forms {t : Grid.V} (F : FieldsOn t [("code", 14)] true) : Does (Hybrid.forms.V (Grid.field.V t "code")) fun y l =>
    l = [] ∧ (y.1.axes ≠ [] ∧ y.2.axes ≠ []) ∧ ∀ x, (Off x y.1 (¬t.live ·) ∧ Off x y.2 (¬t.live ·)) ∧ ∀ Z D c v, SitsOn Z x D t c →
      Zoned Z x D y.1 ((c.number 0 14 - 8194).val x.W) ∧ Zoned Z x ((v, [three]) :: D) y.2 ((forms streamCode c v).val x.W) := by
  rw [show Grid.field.V t "code" = t.run 0 14 from F.field _]
  exact (Does.forms F.width.ge).mono fun y _ ⟨⟨e, f, a, o⟩, v⟩ => ⟨e, ⟨f.axes.1 ▸ List.cons_ne_nil _ _, List.ne_nil_of_mem ((a _).2 (.inl rfl))⟩, fun x =>
    ⟨⟨f.off (v ⟨False, fun _ _ => True⟩ x [] ⟨embedded, []⟩ ⟨⟨F.fair, nofun⟩, fun _ _ _ k => k.1.elim⟩).1.fair, o x F.fair⟩,
      fun Z D c u s => ⟨(v Z x D c s).1, (v Z x _ c (s.mono (List.subset_cons_self ..))).2 u (.head _)⟩⟩⟩
variable (B i) in
def layerPart : Kind := let s := after B i; let m := middle B i; let code := (mixing (i + 1) true).value B
  let either a b := switch (i + 1) "state_space" * a + switch (i + 1) "through" * b
  ⟨"layer", [], { zero := [m.x B - either (code.number 0 14 - 8194) (s.x B), m.features B - either (forms streamCode code (byte 3)) (s.features B)] }, {}⟩
theorem Tallies.congr {x a f g} (h : Tallies B x a f) (e : ∀ η, f η = g η) : Tallies B x a g := funext e ▸ h
theorem Stepped.congr {x a f g} (h : Stepped B x a f) (e : ∀ η, f η = g η) : Stepped B x a g := funext e ▸ h
theorem Tallies.zero {x} : Tallies B x 0 fun _ => 0 := ⟨(Zoned.ofNat (k := 0)).1, nofun, by rintro _ ⟨⟩; rfl⟩
theorem Stepped.zero {x} : Stepped B x 0 fun _ => 0 := ⟨Tallies.zero, ⟨nofun, fun _ _ => (bears_number (c := 0) rfl · |>.elim)⟩, .inl rfl⟩
theorem Tallies.add {x a b f g} (h : Tallies B x a f) (k : Tallies B x b g) : Tallies B x (a + b) fun e => f e + g e :=
  have := h.1.add' k.1 ⟨h.2.2, k.2.2⟩; ⟨this.1, fun _ m => (mem_add.1 m).elim (h.2.1 ·) (k.2.1 ·), this.2⟩
theorem Stepped.add {x a b f g} (h : Stepped B x a f) (k : Stepped B x b g) : Stepped B x (a + b) fun e => f e + g e :=
  ⟨Tallies.add h.1 k.1, ⟨(Tallies.add h.1 k.1).2.1, fun v m z => ((bears_add h.1.1.1 k.1.1.1).1 z).elim (h.2.1.2 v m) (k.2.1.2 v m)⟩,
    h.2.2.elim (fun a => k.2.2.imp (fun b => by subst a b; exact congrArg Tensor.number.V (add_zero 0)) fun b => mem_add.2 (.inr b)) fun a => .inr (mem_add.2 (.inl a))⟩
theorem unnumbered_atom {y : Atom.V} : Unnumbered y := fun _ k => by
  obtain e | ⟨e, -⟩ := number?_some k <;> simp at e
/-- The step, where a kind is on. -/
theorem Stepped.here {x a f Z m} {γ : Env → ℤ} [K : Kinded Z m] (h : Stepped B x a f) (s : ∀ e, Ok e → γ e = if Z.up then 1 else 0) :
    Stepped B x (Menu.View.here.V m a) fun e => γ e * f e := by
  have G := h.1.1.1; have o v (j : v ∈ a.axes) := slot_only (h.2.1.1 j)
  have on : Zoned Z x (Seats.dict B) (Menu.View.here.V m a) f := .here (h.1.1.inside fun _ => ⟨trivial, fun _ _ _ _ _ => trivial⟩) (fun _ v j c => (c.1 (h.2.1.2 v j c.2.1 ▸ rfl)).elim) o
  have off : Off x (Menu.View.here.V m a) fun _ => ¬Z.up := h.2.2.elim (by rintro rfl; exact ⟨G, fun η r _ => ((Val.number (c := 0) (by simp)).2 η r).trans (by simp)⟩) fun k => .here' G ⟨k, o⟩
  refine ⟨⟨.switched (on.1.inside fun k => ⟨k.2, fun v j _ _ _ => @KindZone.all _ Z _ K.toKindZone tokens _ (by decide +kernel) v (tok_axes.subset j) _⟩) off s, (h.2.here (Z := Z) G).1.1, ?_⟩, h.2.here (Z := Z) G⟩
  unfold Menu.View.here.V; split; exacts [h.1.2.2, unnumbered_atom]
theorem Zoned.switched {x D a f p q} {γ : Env → ℤ} (h : Zoned (zoneAt layer p) x D a f) (o : Off x a fun _ => ¬p) (s : ∀ e, γ e = if p then 1 else 0) :
    Eqs (zoneAt layer q) x D a fun e => γ e * f e := .switched (h.1.inside (Y := (zoneAt layer q).and p) (zoneAt_inside And.right)) o fun e _ => s e
theorem switched {Z m A} [h : Kinded Z m] : Z.Switched (m.tokens ++ A) := h.switched.mono (by simp [Menu.View.tokens])
theorem spells_row : Spells (rowDict B) (tok B [d]) (rowGroups B) := spells_with [(d, _)] rfl fun _ => id
theorem spells_wide : Spells (wideDict B) (tok B [byte 3, d]) (Seats.groups B ++ [[three], Readable.bare channels]) := spells_with [(byte 3, _), (d, _)] rfl fun _ => id
/-- A stream by its names. -/
theorem Reads.named {Z x T} {s : Menu.Stream.V} {r : Source} (t : Seated T) (a : NamedOn x (r.name "x") (rowGroups B) (T ++ channels) s.x)
    (b : NamedOn x (r.name "features") (Seats.groups B ++ [[three], Readable.bare channels]) (T ++ three :: channels) s.features)
    (c : Stepped B x s.step (r.step.val x.W)) [KindZone Z] : Reads B Z s r x :=
  ⟨⟨T, t, a.bounded, b.bounded⟩, a.eqs spells_row, b.eqs spells_wide, c.1.1.inside fun _ => ⟨trivial, fun _ _ _ _ _ => trivial⟩, c.2⟩
theorem known_append {K L L' x} : known K (L ++ L') x ↔ known K L x ∧ known K L' x := by simp only [known, List.forall_mem_append, imp_and]; tauto
theorem Does.unassoc {α β γ} {m : RV α} {k : α → RV β} {k' : β → RV γ} {Q} (h : Does ((m >>= k) >>= k') Q) : Does (m >>= fun y => k y >>= k') Q := h
theorem Does.quiet {α β} {m : RV α} {k : α → RV β} {P : α → Prop} {Q} (h : Does m fun y l => l = [] ∧ P y) (g : ∀ y, P y → Does (k y) Q) : Does (m >>= k) Q :=
  h.bind fun y _ ⟨e, p⟩ => e ▸ g y p
theorem Tells.recast {H l names names' R R' tabs post} (h : Tells H l names R tabs post) (p : names.Perm names') (r : ∀ x, H x → (R x ↔ R' x)) :
    Tells H l names' R' tabs post := h.mono (fun _ => id) p r fun _ => id
theorem Target.but {s s' code out x} (b : Menu.Stream.V.But s s' 1) (h : Target B s code out x) : Target B s' code out x := ⟨b.1.1 ▸ h.1, b.1.2.1 ▸ h.2⟩
instance : Stands (byte 3) [three] 28 := stands
variable [Y : LayerNo layer i]
theorem switch_is {x} (h : PlainWording x) (kind) (m : kind ∈ ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"] := by decide) (e) :
    (switch (i + 1) kind).val x.W e = if Up layer "super" kind then 1 else 0 := h.switch (layer := layer) e ⟨_, .tail _ (.tail _ (.head _)), rfl, m⟩
omit Y in
theorem named {i st kind q} (m : q ∈ (SuperCut.underBy i kind st).axes) : q.1.name ∈ [6, 8, 9, 17, 16, 23, 22, 24, 25, 37] :=
  List.mem_map_of_mem (f := (·.1.name)) (List.mem_filter.1 m).1
theorem fit_row {x st kind} (h : PlainWording x) (m : kind ∈ ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"] := by decide) :
    Fit' (SuperCut.underBy (i + 1) kind st) (zone layer kind) x (rowDict B) :=
  (Fit'.tokens (fun e _ => switch_is h kind m e) fun q m => by
    have := named m; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega).cons (h.gate_wide.masked (by simp [Masks.find, SuperCut.underBy, SuperCut.masks, KL.Super.Hybrid.axesOf]))
omit Y in
theorem lacks {i st kind names} (h : ∀ n ∈ [6, 8, 9, 17, 16, 23, 22, 24, 25, 37], n ∉ names := by decide) : (SuperCut.underBy i kind st).Lacks names := fun _ m => h _ (named m)
omit Y in
theorem known_layer {K x} : known K [layerPart B i] x ↔ ∀ z ∈ (layerPart B i).others.zero, x.Zero ((K "layer").rule z) := by
  simp [known, layerPart, KL.Super.Hybrid.Part.rules, masked_all, masked_iff (R := { zero := _ })]
omit Y in
theorem known_space {K x c w tabs rest prom L} : known K (⟨"state_space", tabs, .all [laid c w 0 [], rest], prom⟩ :: L) x ↔
    (x.Bits (c, w) ∧ Both.Dim (K "state_space") x (c, w)) ∧ known K (⟨"state_space", tabs, rest, prom⟩ :: L) x := by
  simp only [known, KL.Super.Hybrid.Part.rules, List.forall_mem_cons, masked_all, masked_iff (R := laid c w 0 [])]
  simp only [Nemotron.laid, if_true, List.append_nil, List.not_mem_nil, false_imp_iff, implies_true, List.forall_mem_singleton, and_true, true_and]
  tauto
/-- **A layer.** -/
theorem Does.block {mix attend H st} {K : String → Masks} {nm na ne tabs rest prom P Q A E old into}
    (w : ∀ x, H x → PlainWording x) (b : BookedAt id layer "super" (256 + (i + 1)) (superWeights layer))
    (whole : K "layer" = SuperCut.underBy (i + 1) "layer" st ∧ "middle/x" ∈ st ∧ "middle/features" ∈ st)
    (space : (∀ x, H x → Fit' (K "state_space") (zone layer "state_space") x (rowDict B)) ∧ (K "state_space").Lacks [0, 1, 2, 3] ∧ (K "state_space").switch.free = [])
    (mixes : Mixes B mix H layer i nm K [⟨"state_space", tabs, rest, prom⟩, P, Q]) (attends : Closes B "attention" (attended (i + 1)) attend H layer i na K A)
    (experts : Closes B "experts" (gathered (i + 1)) (Hybrid.experts.V · · layer) H layer i ne K E) (c : Coded into.table tokens) :
    let L : List Kind := [layerPart B i, ⟨"state_space", tabs, .all [Nemotron.laid ((mixing (i + 1) true).value B) 14 0 [], rest], prom⟩, P, Q, A, E]
    Ends B into (fun x => (H x ∧ old.Core B i x ∧ Stepped B x old.step ((after B i).step.val x.W)) ∧ into.Core B (i + 1) x) (Hybrid.block.V mix attend i old into)
      (["stream", "x", "features"].map (cell (256 + (i + 1)) <| "middle/" ++ ·) ++ (nm ++ (na ++ ne))) (known K L) (tabsOf K L) (after B (i + 1)).step (SuperCut.now B (i + 1)) := by
  intro L
  have sw kind (m : kind ∈ ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"] := by decide) : Switch layer "super" kind :=
    O.switches ⟨_, .tail _ (.tail _ (.head _)), rfl, m⟩
  have := sw "layer"; have := sw "state_space"; have := sw "through"; have := sw "attention"; have := sw "experts"
  unfold Ends Hybrid.block.V
  rw [show toString "layer" ++ toString i = layer from Y.name.symm]; dsimp only
  refine Does.unassoc ((Does.weights b).bind fun all l0 ⟨i0, T0⟩ => .made makes_view ?_)
  rintro _ ⟨rfl, -⟩; refine .made makes_view ?_
  rintro _ ⟨rfl, -⟩; refine .made makes_view ?_
  rintro _ ⟨rfl, -⟩
  let G := Seats.groups B ++ [[three], Readable.bare channels]
  have mk kind [Switch layer "super" kind] {A} [(zone layer kind).Marks A] : Fitted ((kindOf layer kind).tokens ++ A) := (Zone.Marks.sized (Z := zone layer kind)).1.1
  refine .one ((Does.streamTable (g := rowGroups B) (cell (256 + (i + 1)) "middle/stream") ⟨(Zone.Marks.sized (Z := zone layer "state_space")).1.1, rfl⟩).mono fun _ _ => id) fun t C =>
    Does.quiet (code_forms C.toFieldsOn) fun y ⟨ny, F⟩ => .made makes_view ?_
  rintro _ ⟨rfl, -⟩; refine .made makes_view ?_
  rintro _ ⟨rfl, -⟩
  refine Does.quiet (Does.entered (B := B) (Z := zone layer "state_space")) fun o ⟨_, ent⟩ => .made (makes_own' (Z := zone layer "through")) fun ox px =>
    .one (.storedOn (cell (256 + (i + 1)) "middle/x") (rowGroups B) (mk "layer" (A := channels))) fun mx sx => .made (makes_own' (Z := zone layer "through")) fun of pf =>
    .one (.storedOn (cell (256 + (i + 1)) "middle/features") G (mk "layer" (A := three :: channels))) fun mf sf => (mixes (keyed layer all) o _ C).bind fun mid l1 ⟨⟨i1, b1⟩, T1⟩ => .made makes_view ?_
  rintro _ ⟨rfl, -⟩; refine .made makes_view ?_
  rintro _ ⟨rfl, -⟩
  refine Does.quiet (Does.entered (B := B) (Z := zone layer "attention")) fun oa ⟨_, enta⟩ => (attends (keyed layer all) oa { into with caps := into.caps + mid.caps } c).bind fun s2 l2 ⟨⟨i2, b2⟩, T2⟩ => .made makes_view ?_
  rintro _ ⟨rfl, -⟩; refine .made makes_view ?_
  rintro _ ⟨rfl, -⟩
  refine Does.quiet (Does.entered (B := B) (Z := zone layer "experts")) fun oe ⟨_, ente⟩ => (experts (keyed layer all) oe s2 (b2.1.1 ▸ c)).mono fun s3 l3 ⟨⟨i3, b3⟩, T3⟩ => ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons]; exact ⟨i0, trivial, trivial, trivial, i1, i2, i3⟩
  · exact ⟨⟨b3.1.1.trans b2.1.1, b3.1.2.1.trans b2.1.2.1, b3.1.2.2.trans b2.1.2.2⟩, fun j lt ne => (b3.2 j lt ne).trans (b2.2 j lt ne)⟩
  let Z := zone layer; have V : (wideDict B).Valid := Dict.valid _
  have bare kind [Switch layer "super" kind] A : Readable.bare ((kindOf layer kind).tokens ++ A) = tokens ++ Readable.bare A := by rw [bare_append, Inner.tokens (Z := Z kind)]
  have sp kind [Switch layer "super" kind] : (Z kind).Spans (rowDict B) ((kindOf layer kind).tokens ++ channels) := spans_kind [(d, _)] (by simp [Dict.axes]) .rfl
  have ax : Grid.axes.V t = tokens ++ Readable.bare channels := by rw [← bare "state_space", ← C.sized]; exact (bare_masked.trans C.fair.axes.2.1.unmasked.bare).symm
  have ex {K : Masks} (l : K.Lacks [0, 1, 2, 3]) : Exactly K (rowDict B) (varsOf (tok B [d])) := .tok l [(d, _)] fun _ => .rfl
  have dead {x a} (h : Off x a (¬t.live ·)) : Off x a fun _ => ¬(Z "state_space").up := .shutOf' h C.sized switched
  have nz {u : Atom.V} {A} (h : Bordered u ((kindOf layer "through").tokens ++ A)) : (u : Tensor.V).axes ≠ [] := h.1.1 ▸ nofun
  let zx := switch (i + 1) "state_space" * (((mixing (i + 1) true).value B).number 0 14 - 8194) + switch (i + 1) "through" * (after B i).x B
  let zf := switch (i + 1) "state_space" * KL.Super.Hybrid.forms streamCode ((mixing (i + 1) true).value B) (byte 3) + switch (i + 1) "through" * (after B i).features B
  rw [← List.append_nil l3, ← List.append_nil ne]
  refine Tells.recast (T0.append (fun _ _ => trivial) (by simp) (.know (fun x => PlainWording x ∧ ∀ kind, Reads B (Z kind) old (after B i) x)
    (fun x k => ⟨w x k.1.1.1, fun _ => .named (.inl rfl) k.1.1.2.1.value k.1.1.2.1.features k.1.1.2.2⟩)
    (.tableK V.tail spells_row C.fair (C.sized ▸ sp _) (covers_tok C.fair.axes.1 (by simp [ax])) ⟨C.width, by decide⟩ ⟨ex space.2.1, ?_⟩ (fun x k => space.1 x k.1.1.1.1)
    (.keptK (K := K "layer") V.tail zx spells_row sx (covers_tok sx.1.1.2.1 (by simp [bare, Hybrid.D])) (sp _) ⟨by simp [whole, SuperCut.underBy, cell], ex (whole.1 ▸ lacks), ?_⟩ (fun x k => ?_)
    (.keptK (K := K "layer") V zf spells_wide sf (covers_tok sf.1.1.2.1 (by simp [bare, Hybrid.D, Hybrid.featureAxes]; rfl)) (spans_kind (Z := Z "layer") (A := three :: channels) [(byte 3, [three]), (d, _)] (by simp [Dict.axes]; rfl) .rfl)
      ⟨by simp [whole, SuperCut.underBy, cell], .tok (whole.1 ▸ lacks) [(byte 3, _), (d, _)] fun _ => .rfl, ?_⟩ (fun x k => ?_)
    (T1.append (fun x k => ⟨k.1.1.1.1.1.1.1, k.1.1.1.1.2, ent _ x (k.1.1.1.2.2 _), k.1.1.2.1, _, .inr ⟨_, rfl, rfl⟩, k.1.2⟩) ?_
    (.know (fun x => ∀ kind, Reads B (Z kind) { mid with step := mid.step + Menu.View.here.V (kindOf layer "through") old.step } (middle B i) x) (fun x k kind => ?_)
    (T2.append (fun x k => ⟨k.1.1.1.1.1.1.1.1.1, k.1.1.1.1.1.1.2, enta _ x (k.2 _), k.1.1.1.1.1.1.1.2.code, _, .inl rfl, k.1.1.1.1.1.1.1.2.value⟩) ?_
    (T3.append (fun x k => ⟨k.1.1.1.1.1.1.1.1.1.1, k.1.1.1.1.1.1.1.2, ente _ x (k.1.2 _), .but b2 ⟨k.1.1.1.1.1.1.1.1.2.code, _, .inl rfl, k.1.1.1.1.1.1.1.1.2.value⟩⟩) ?_
    (.nil fun x k => ?_))))))) (by simp [C.hashed])))) .rfl fun x _ => ?_
  · rw [space.2.2]; simp [Free.plane, Free.tok, Free.token, Batch.card, Batch.slot, Batch.span, Spec.pos]
  · frees [zx, switch, KL.Menu.word, Source.x, mixing, KL.Super.Hybrid.site, KL.Super.Hybrid.Site.value]
  · have r := k.1.2.2 "through"; obtain ⟨T, tT, bx, -⟩ := r.shape; have p := k.1.2.1
    have u := Local.of (px T _ bx r.value.1 tT fun v j => not_slot v (.tail _ j)) r.value (by simp [Dict.axes])
    exact ⟨whole.1 ▸ fit_row p, ((Zoned.switched ((F x).2 _ _ _ (byte 3) k.2.2).1 (dead (F x).1.1) (switch_is p "state_space")).add
      (Zoned.switched u.on (u.off.shut (Z := Z "through") switched) (switch_is p "through")) ⟨ny.1, nz u.bounded⟩).congr fun _ _ _ _ => by simp [zx, Source.x, mixing, KL.Super.Hybrid.site, KL.Super.Hybrid.Site.value, switch, KL.Menu.word]⟩
  · frees [zf, switch, KL.Menu.word, Source.features, mixing, KL.Super.Hybrid.site, KL.Super.Hybrid.Site.value, KL.Super.Hybrid.forms]
  · have r := k.1.1.2.2 "through"; obtain ⟨T, tT, -, bx⟩ := r.shape; have p := k.1.1.2.1
    have u := Local.of (pf T _ bx r.features.1 tT not_slot) r.features (by simp [Dict.axes, show Readable.bare (three :: channels) = three :: Readable.bare channels from rfl])
    exact ⟨whole.1 ▸ (fit_row p).plain _ _ ((lacks (names := [28])).find), ((Zoned.switched ((F x).2 _ _ _ (byte 3) k.1.2.2).2 (dead (F x).1.2) (switch_is p "state_space")).add
      (Zoned.switched u.on (u.off.shut (Z := Z "through") switched) (switch_is p "through")) ⟨ny.2, nz u.bounded⟩).congr fun _ _ _ _ => by simp [zf, Source.features, mixing, KL.Super.Hybrid.site, KL.Super.Hybrid.Site.value, switch, KL.Menu.word, KL.Super.Hybrid.forms]⟩
  · simp +contextual [tabsOf, L, List.subset_def, or_imp]
  · exact .named (.inr ⟨kindOf layer "layer", rfl, rfl⟩) ((show mid.x = mx from b1.1.2.1) ▸ k.1.1.2) ((show mid.features = mf from b1.1.2.2) ▸ k.1.2)
      (((k.2.1 _ .zero).add (k.1.1.1.1.1.1.1.2.2.here (Z := Z "through") fun e _ => switch_is k.1.1.1.1.2.1 "through" (by decide) e)).congr fun _ => by simp [KL.Super.Hybrid.middle])
  · simp +contextual [tabsOf, L, List.subset_def, or_imp]
  · simp +contextual [tabsOf, L, List.subset_def, or_imp]
  · exact ⟨fun f h => (k.2.1 _ (k.1.2.1 f h)).congr fun _ => by simp [KL.Super.Hybrid.after, ofStream, add_assoc], fun f =>
      ⟨fun h => Tallies.congr ((k.2.2 _).1 ((k.1.2.2 _).1 (Tallies.add h ((k.1.1.1.2.2 _).1 Tallies.zero)))) fun _ => by simp [SuperCut.now, ofStream, add_assoc],
        fun h => Tallies.congr ((k.2.2 _).2 ((k.1.2.2 f).2 h)) fun _ => by simp⟩⟩
  · rw [show L = [layerPart B i] ++ ([_, P, Q] ++ ([A] ++ [E])) from rfl]
    rw [known_append, known_append, known_append, known_layer, known_space]
    exact ⟨fun ⟨_, a, b, c, e, f, g, _⟩ => ⟨List.forall_mem_cons.2 ⟨b, List.forall_mem_singleton.2 c⟩, ⟨a, e⟩, f, g⟩,
      fun ⟨h, ⟨a, e⟩, f, g⟩ => ⟨trivial, a, h _ (.head _), h _ (.tail _ (.head _)), e, f, g, trivial⟩⟩
end Readable.Direct.Super
