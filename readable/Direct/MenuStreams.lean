-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Streams, skipped layers and the head's input (KL.Menu.streamRules, headRules). -/
import Direct.MenuStages
import Direct.MenuKinds
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model List Readable.Menu
open KL.Menu (Depth)
variable [Setting] {Z : Zone} {x : Both} {D : Dict} {n : Nm} {ixs : List Spec.Ix} {γ z : Spec.Ex}
theorem defined_iff (V : D.Valid) (g : ∀ η e, Match D η e → γ.val x.W e = if Z.In D η then 1 else 0) :
    Defined Z x D 1 n ixs (z.val x.W) ↔ x.Zero (.leaf n ixs - γ * z) := by
  refine ⟨fun h e o => ?_, fun h η e m => ?_⟩
  · obtain ⟨η, m⟩ := V.place o; simpa [g η e m] using h η e m
  · simpa [g η e m] using h e m.ok
theorem Defined.dead {f} (V : D.Valid) (h : Defined Z x D 1 n ixs f) (g : ∀ η e, Match D η e → Z.In D η → γ.val x.W e = 1) :
    x.Zero (.leaf n ixs - .leaf n ixs * γ) := fun e o => by
  obtain ⟨η, m⟩ := V.place o; have := h η e m
  by_cases i : Z.In D η
  · simp [g η e m i]
  · simp only [i, if_false, one_mul, sub_zero] at this; simpa only [Ex.val_sub, Ex.val_mul, Ex.val_leaf] using dvd_sub this (this.mul_right _)
theorem Gate.at {v A δ η e} (h : Gate Z v A δ) (up : Z.up) (m : Match D η e) (k : (v, A) ∈ D) : δ e = if Z.Along A η then 1 else 0 :=
  h up η e (m.mono (by simpa))
variable [Booked] [M : Outline] {B : Batch} [S : Classy B] [Depth] {families : List Family.V} {fs : List KL.Menu.Family} {H : Known} {byte : Axis} {t : Grid.V}
theorem Does.each {α β γ} {k : α → RV β} {P : β → γ → Prop} {l m} (h : Forall₂ (fun a c => Does (k a) fun y l => l = [] ∧ P y c) l m) :
    Does (l.mapM k) fun ys l => l = [] ∧ Forall₂ P ys m := by
  induction h with
  | nil => exact .pure ⟨rfl, .nil⟩
  | cons a _ ih => rw [mapM_cons]; exact a.bind fun _ _ ⟨e, p⟩ => ih.bind fun _ _ ⟨e', q⟩ => .pure ⟨by simp [e, e'], .cons p q⟩
theorem Eqs.byFamily {ys f} (h : Forall₂ (fun F G => Forms B F G H byte) families fs) (k : H x) (s : Seats.dict B ⊆ D) (up : Z.up := by trivial)
    (y : Forall₂ (fun a G => a.axes ≠ [] ∧ Eqs Z x D a ((f G).val x.W)) ys fs) : Eqs Z x D (byFamily.V families ys) ((KL.Menu.byFamily fs f).val x.W) := by
  have : Forall₂ (fun (a : Tensor.V) G => a.axes ≠ [] ∧ Eqs Z x D a fun e => (G.switch 0 "family" * f G).val x.W e)
      (families.zipWith (View.on.V ·.owner * ·) ys) fs := by
    induction h generalizing ys with
    | nil => cases y; exact .nil
    | cons a _ ih =>
      obtain _ | ⟨⟨p, q⟩, y⟩ := y; obtain ⟨v, m⟩ := exists_mem_of_ne_nil _ p
      exact .cons ⟨ne_nil_of_mem (mem_mul.2 (.inr m)), (((a.owner x k).mono s).inside fun _ => ⟨trivial, fun _ _ _ _ _ => trivial⟩).mul q (.inl rfl)⟩ (ih y)
  refine (Eqs.added (fs := fs.map fun G e => (G.switch 0 "family" * f G).val x.W e) (forall₂_map_right_iff.2 (this.imp fun _ _ => And.right))
    fun a m => by
      obtain ⟨i, lt, rfl⟩ := getElem_of_mem m; exact (this.get lt (this.length_eq ▸ lt)).1).congr fun _ _ _ _ => by simp [KL.Menu.byFamily, Function.comp_def]
abbrev wideZone (A : Axes := []) : Zone := .of True (A ++ channels)
include S in
theorem marks_wide {A l} [Names (Readable.bare A) l] (s : Readable.Sized A ∧ ∀ a ∈ A, 1 < a.size ∨ a.masks = [])
    (h : ((l ++ ["d0", "d1", "d2", "d3", "d4", "d"]).map stem).Nodup := by decide +kernel) : (wideZone A).Marks (A ++ channels) :=
  have c := (inferInstance : (zoneAt "" True).Marks channels).sized
  .of ⟨⟨fitted_append.2 ⟨s.1.1, c.1.1⟩, forall_mem_append.2 ⟨s.1.2, c.1.2⟩⟩, forall_mem_append.2 ⟨s.2, c.2⟩⟩ (Names.nodup _ h)
include S in
theorem free_wide {A C l k} [Names (Readable.bare A) l] [Names C k]
    (h : ((k ++ (l ++ ["d0", "d1", "d2", "d3", "d4", "d"])).map stem).Nodup := by decide +kernel) : ∀ u ∈ C, ∀ i, (wideZone A).live u i :=
  fun u m _ _ ⟨_, a, e, _⟩ => (Names.disjoint C (Readable.bare (A ++ channels)) h u m (e ▸ mem_bare a)).elim
include S in
theorem kind_wide {A} (h : ∀ a ∈ A, a.name ∈ limited) : KindZone (wideZone A) := ⟨fun v n _ _ ⟨w, a, e, m⟩ => (n <| e ▸ (mem_append.1 a).elim (h w) fun a => by
  rw [S.channels] at a; obtain rfl | a := mem_cons.1 a; · exact (by decide : "d0" ∈ limited)
  rw [(Names.bare (A := channelTail) (l := ["d1", "d2", "d3", "d4", "d"]) (self := by unfold channelTail; infer_instance) w a).2] at m; cases m).elim⟩
instance : KindZone wideZone := kind_wide nofun
instance : wideZone.Marks channels := marks_wide (A := []) (l := []) ⟨⟨forall_mem_nil _, forall_mem_nil _⟩, forall_mem_nil _⟩
instance : wideZone.Marks tokens := .bare Names.bare (free_wide (A := []) (l := []))
instance : wideZone.Marks [three] := .bare Names.bare (free_wide (A := []) (l := []))
include S in
theorem bare_tokens : Readable.bare tokens = tokens := bare_eq Names.bare
theorem in_wide {η} (E : Dict) (free : ∀ u ∈ E.axes, ∀ i, Z.live u i) (tok : ∀ u ∈ tokens, ∀ i, Z.live u i) (up : Z.up) :
    Z.In (E ++ onChannels B) η ↔ Z.Along (Readable.bare channels) η := by
  simp only [Zone.In, Zone.Along, up, true_and, Dict.axes, flatMap_append, flatMap_cons, forall_mem_append]
  exact ⟨fun h => h.2.1, fun h => ⟨fun u m => free u m _, h, fun u m => tok u (tok_axes.subset m) _⟩⟩
theorem wide_val (w : PlainWording x) (E : Dict) (free : ∀ u ∈ E.axes, ∀ i, wideZone.live u i) η e (m : Match (E ++ onChannels B) η e) :
    KL.Menu.wide.on.val x.W e = if wideZone.In (E ++ onChannels B) η then 1 else 0 := by
  rw [in_wide E free (free_wide (A := []) (l := [])) trivial]
  exact (gate_channels (v := KL.Menu.channel) (w.star (key := "d0") (name := "d0") (.head _))).at trivial m (by simp)
theorem spans_wide {A} (E : Dict) [Z.Marks (tokens ++ (A ++ channels))] (up : Z.up) (p : Readable.bare A = E.axes) :
    Z.Spans (E ++ onChannels B) (tokens ++ (A ++ channels)) := Zone.spans (fun _ _ _ => up) fun u => .inl <| by
  simp only [bare_append, bare_tokens, p, Dict.axes, flatMap_append, flatMap_cons, mem_append, ← (tok_axes (B := B)).mem_iff]; tauto
theorem spells_stream : Spells (onChannels B) (KL.Menu.stream B 0).ixs (Seats.groups B ++ [Readable.bare channels]) :=
  spells_with [(KL.Menu.channel, Readable.bare channels)] rfl fun _ => id
include S in
theorem Coded.axes (c : Coded t tokens) : Grid.axes.V t = tokens ++ Readable.bare channels := by
  rw [← bare_tokens, ← bare_append, ← c.sized, Grid.sized.V, bare_masked, bare_eq c.fair.axes.2.1]
theorem Coded.dead {i} (c : Coded t tokens) (u : Unlit x ⟨.cell, i, "stream"⟩ (Seats.groups B ++ [Readable.bare channels]) t) :
    DeadOut wideZone x (onChannels B) (KL.Menu.stream B i) 14 := fun η e m d k lt => by
  have s := spans_wide (Z := wideZone) (A := []) [] trivial rfl
  have := u η m.range (fun a => d (s.2 η m.range (Alive.many (c.sized ▸ a)))) k (c.width ▸ lt)
  rwa [← spells_stream η e m] at this

variable (B fs)
def streamKeys := ["stream", "stream/x", "stream/features"]
/-- What the text says of stream i. -/
def StreamLaid (i : ℕ) (x : Both) : Prop := let c := KL.Menu.stream B i
  (x.Bits (c, 14) ∧ DeadOut wideZone x (onChannels B) c 14) ∧ x.Zero (KL.Menu.x B i - KL.Menu.wide.on * KL.Menu.byFamily fs (·.x.on c)) ∧
    x.Zero (KL.Menu.features B i - KL.Menu.wide.on * KL.Menu.byFamily fs (KL.Menu.featuresOn B i))
def skipping (i : ℕ) : Spec.Ex :=
  KL.Menu.word (i + 1) KL.Menu.skips * KL.Menu.wide.on * ((KL.Menu.stream B (i + 1)).number 0 14 - (KL.Menu.stream B i).number 0 14)
def headInputRule : Spec.Ex := KL.Menu.headEx B - KL.Menu.bytes.on * KL.Menu.wide.on * KL.Menu.byFamily fs (KL.Menu.headOn B)
variable {B fs} (words : ∀ x, H x → PlainWording x)
include words
theorem Does.newStream {name} (i) (h : Forall₂ (fun F G => Forms B F G H byte) families fs) : Does (newStream.V families name) fun s l =>
    (Coded s.table tokens ∧ (Bordered s.x (tokens ++ channels) ∧ ∃ k g, .kept s.x k g ∈ l) ∧ s.step = 0 ∧ s.caps = 0 ∧ s.capsLater = 0) ∧
      Declared H streamKeys i (StreamLaid B fs i) [] (s.Core B i) l := by
  have m : wideZone.Marks (tokens ++ ([three] ++ channels)) := inferInstance; have m' : wideZone.Marks (tokens ++ channels) := inferInstance
  refine .one (.streamTable (g := Seats.groups B ++ [Readable.bare channels]) ⟨.cell, i, "stream"⟩ ⟨Names.bare.unmasked.fitted, rfl⟩) fun t c =>
    (Does.each (h.imp fun F G f => (f.forms t c).mono fun y l p => (⟨p.1.1, p.1.2, p.2⟩ : _ ∧ (fun y G => _ ∧ _) y G))).bind fun ys _ ⟨e, y⟩ => ?_
  subst e
  refine .one (.storedOn ⟨.cell, i, "stream/x"⟩ (Seats.groups B ++ [Readable.bare channels]) m'.sized.1.1) fun u a =>
    .one (.storedOn ⟨.cell, i, "stream/features"⟩ (Seats.groups B ++ [[three], Readable.bare channels]) m.sized.1.1) fun v b =>
    .pure ⟨⟨c, ⟨a.1, _, _, .tail _ (.head _)⟩, rfl, rfl, rfl⟩, .of (c := []) (own := streamKeys) rfl ?_⟩
  have s := spans_wide (Z := wideZone) (A := []) [] trivial rfl; have V := Dict.valid (onChannels B)
  let E : Dict := [(Ints.three, [three])]; have V' := Dict.valid (E ++ onChannels B)
  refine (Tells.tableOn (Z := wideZone) V spells_stream c.fair (c.sized ▸ s) (c.axes ▸ covers_tok (Names.nodup _) (by simp)) c.width (fun _ _ => .rfl)
    (.keptOn (Z := wideZone) V spells_stream a (by rw [bare_append, bare_tokens]; exact covers_tok (Names.nodup _) (by simp))
      (fun x k => ⟨s, .byFamily h k.1 (by simp) trivial ?_, defined_iff V (wide_val (words x k.1) [] nofun)⟩)
      (.keptOn (Z := wideZone) V' (spells_with (E ++ [(KL.Menu.channel, Readable.bare channels)]) rfl fun _ => id) b
        (by rw [bare_append, bare_tokens]; exact covers_tok (Names.nodup (tokens ++ ([three] ++ Readable.bare channels))) (by simp; rfl))
        (fun x k => ⟨spans_wide (A := [three]) E trivial rfl, .byFamily h k.1.1 (by simp [E]) trivial ?_,
          defined_iff V' (wide_val (words x k.1.1) E (free_wide (A := []) (l := []) (C := [three])))⟩)
        (.nil fun x k => ⟨k.1.1.2.1, k.1.2, k.2⟩))) (by simp [c.hashed])).mono (fun _ => id) .rfl (fun _ _ => by simp only [and_true]; rfl) fun _ => id
  · rw [unzip_fst, forall₂_map_left_iff]; exact y.imp fun _ _ p => ⟨p.1.1, (p.2 i x k.1 k.2.2).1⟩
  · rw [unzip_snd, forall₂_map_left_iff]; exact y.imp fun _ _ p => ⟨p.1.2, (p.2 i x k.1.1 k.1.2.2).2⟩
variable [Orderly]
/-- A layer that is skipped keeps the codes. -/
theorem Tells.skipping {i} (lt : i < KL.Menu.layers) {s s' : Menu.Stream.V} (c : Coded s.table tokens) (c' : Coded s'.table tokens) :
    Tells (fun x => H x ∧ s.Core B i x ∧ s'.Core B (i + 1) x) [.ruled (Tensor.on.V (Grid.field.V s'.table "code" - Grid.field.V s.table "code")
      (kindView s!"layer{i}" "all" "identity").tokens)] [] (·.Zero (skipping B i)) [] fun _ => True := by
  have : LayerNo s!"layer{i}" i := ⟨rfl, lt⟩; have : Switch s!"layer{i}" "all" "identity" := Orderly.switches
  let Z := Zone.everywhere.and (Up s!"layer{i}" "all" "identity")
  have K : Kinded Z (kindView s!"layer{i}" "all" "identity") := kinded_view (and_iff_right trivial)
  have sp : Z.Spans (onChannels B) _ := append_nil (View.tokens _) ▸ spans_tokens (m := kindView s!"layer{i}" "all" "identity") (A := []) fun _ => .inr fun _ => trivial
  have V := Dict.valid (onChannels B); have ne {t} (c : Coded t tokens) : (t.run 0 14).axes ≠ [] := by simp [axes_run, c.axes, tokens]
  refine (Tells.ruled (Z := Z) V (fun x k => ⟨⟨(inferInstance : Z.Marks _).sized.1.1, sp.among fun u m _ => ?_⟩, by
    rw [c.field, c'.field]; exact (k.2.2.code.2.run (first := 0) (k := 14) k.2.2.code.1 c'.fair spells_stream c'.width.ge).sub
      (k.2.1.code.2.run (first := 0) (k := 14) k.2.1.code.1 c.fair spells_stream c.width.ge) ⟨ne c', ne c⟩, ?_⟩) (.nil fun _ _ => trivial)).mono
    (fun _ => id) .rfl (fun _ _ => and_iff_left trivial) fun _ => id
  · rw [mem_sub, c.field, axes_run, c.axes]; exact .inr (mem_append_left _ (Inner.tokens (Z := Z) (m := kindView s!"layer{i}" "all" "identity") ▸ mem_bare m))
  have val η e (m : Match (onChannels B) η e) : (Direct.skipping B i).val x.W e = if Z.up then
      ((KL.Menu.stream B (i + 1)).number 0 14).val x.W e - ((KL.Menu.stream B i).number 0 14).val x.W e else 0 := by
    have zero {j} (d : ∀ k < 14, (KL.Menu.stream B j).bits x.W e k = 0) : ((KL.Menu.stream B j).number 0 14).val x.W e = 0 := by
      simp only [Cell.val_number, spell]; exact Finset.sum_eq_zero fun k u => by rw [d _ (by simpa using u), mul_zero]
    rw [Direct.skipping, Ex.val_mul, Ex.val_mul, Ex.val_sub, wide_val (words x k.1) [] nofun η e m,
      show (KL.Menu.word (i + 1) KL.Menu.skips).val x.W e = _ from (words x k.1).switch (layer := s!"layer{i}") (family := "all") (kind := "identity") e]
    by_cases w : wideZone.In ([] ++ onChannels B) η
    · rw [if_pos w]; simp [Z, Zone.and, Zone.everywhere]
    · simp [zero (c.dead k.2.1.code.2 η e m w), zero (c'.dead k.2.2.code.2 η e m w)]
  refine ⟨fun h e o => ?_, fun h η e m u => by have := h e m.ok; rwa [val η e m, if_pos u.1] at this⟩
  obtain ⟨η, m⟩ := V.place o; rw [val η e m]; split; exacts [h η e m ⟨‹_›, fun _ _ => trivial⟩, dvd_zero _]
abbrev headByte := boundedOf "head_byte" 3
abbrev byteDict : Dict := [(KL.Menu.byte, [axis "head_byte" 3])]
instance : Stands KL.Menu.byte [axis "head_byte" 3] 28 := ⟨rfl, rfl⟩
omit words in
instance : (wideZone [headByte]).Marks ([headByte] ++ channels) := marks_wide (inferInstance : (zoneAt "" True).Marks [headByte]).sized
omit words in
instance : KindZone (wideZone [headByte]) := kind_wide (forall_mem_singleton.2 (by decide : "head_byte" ∈ limited))
omit words in
theorem head_vals (w : PlainWording x) {η e} (m : Match (byteDict ++ onChannels B) η e) : let Z := wideZone [headByte]
    (KL.Menu.bytes.on.val x.W e = if Z.Along [axis "head_byte" 3] η then 1 else 0) ∧
    (KL.Menu.wide.on.val x.W e = if Z.Along (Readable.bare channels) η then 1 else 0) ∧
    (Z.In (byteDict ++ onChannels B) η ↔ Z.Along [axis "head_byte" 3] η ∧ Z.Along (Readable.bare channels) η) := by
  intro Z; have : Z.Marks [headByte] := .sub (A := [headByte] ++ channels) (by simp); have : Z.Marks channels := .sub (A := [headByte] ++ channels) (by simp)
  refine ⟨(Gate.cycle (A := []) (C := []) (v := KL.Menu.byte) (w.star (key := "head_byte") (name := "head_byte") (.tail _ (.head _))) ⟨rfl, rfl⟩ nofun).at trivial m (.head _),
    (gate_channels (v := KL.Menu.channel) (w.star (key := "d0") (name := "d0") (.head _))).at trivial m (by simp), ?_⟩
  simp only [Zone.In, Zone.Along, Dict.axes, flatMap_append, flatMap_cons, forall_mem_append, flatMap_nil, append_nil]
  exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨trivial, h.1, h.2, fun u m => (free_wide (A := [headByte]) (C := tokens) :) u (tok_axes.subset m) _⟩⟩
omit words in
theorem head_defined (w : PlainWording x) : Defined (wideZone [headByte]) x (byteDict ++ onChannels B) 1 KL.Menu.headInput
    (B.token ++ [.on [KL.Menu.byte, KL.Menu.channel]]) ((KL.Menu.byFamily fs (KL.Menu.headOn B)).val x.W) ↔ x.Zero (headInputRule B fs) :=
  defined_iff (Dict.valid _) fun η e m => by
    obtain ⟨a, b, c⟩ := head_vals w m; rw [Ex.val_mul, a, b, c]; split_ifs <;> simp_all
theorem Does.headInput (h : Forall₂ (fun F G => Forms B F G H headByte) families fs) (c : Coded t tokens) :
    Does (families.mapM (·.headForm (Grid.field.V t "code") headByte) >>= fun ys => store.V "head/input" (byFamily.V families ys) (headByte :: channels))
      fun y l => Bordered y (tokens ++ headByte :: channels) ∧ Declared (fun x => H x ∧ Spread x ⟨.cell, KL.Menu.layers, "stream"⟩
        (Seats.groups B ++ [Readable.bare channels]) t) ["head/input"] KL.Menu.layers (·.Zero (headInputRule B fs)) []
        (NamedOn · KL.Menu.headInput (Seats.groups B ++ [Readable.bare (headByte :: channels)]) (tokens ++ headByte :: channels) y) l := by
  let Z := wideZone [headByte]; have : Z.Marks tokens := .bare Names.bare free_wide
  have m : Z.Marks (tokens ++ ([headByte] ++ channels)) := inferInstance
  have : Z.Marks channels := .sub (A := [headByte] ++ channels) (by simp)
  refine (Does.each (h.imp fun F G f => (f.head t c).mono fun y l p => (⟨p.1.1, p.1.2, p.2⟩ : _ ∧ (fun y G => _ ∧ _) y G))).bind fun ys _ ⟨e, y⟩ => ?_
  subst e
  refine (Does.storedOn KL.Menu.headInput (Seats.groups B ++ [Readable.bare (headByte :: channels)]) m.sized.1.1).mono fun u _ ⟨e, a⟩ =>
    e ▸ ⟨a.1, .of (c := []) (own := ["head/input"]) rfl ?_⟩
  refine (Tells.keptOn (Z := Z) (Dict.valid (byteDict ++ onChannels B)) ((Seats.spells.mono (by simp)).append (.two (A := [axis "head_byte" 3]) (.head _) (.tail _ (.head _)) .nil)) a
    (by rw [bare_append, bare_tokens]; exact covers_tok (Names.nodup _) (by simp)) (fun x k => ⟨spans_wide (A := [headByte]) byteDict trivial rfl,
      .byFamily h k.1 (by simp) trivial (y.imp fun _ _ p => ⟨p.1, p.2 x k.1 (k.2.on c.fair spells_stream (c.sized ▸ Zone.lights (Z := Z) fun u v => .inl ?_))⟩),
      head_defined (words x k.1)⟩) (.nil fun x k => k.2)).mono (fun _ => id) .rfl (fun _ _ => and_iff_left trivial) fun _ => id
  simpa only [bare_append, bare_tokens, Dict.axes, flatMap_cons, mem_append, ← (tok_axes (B := B)).mem_iff, or_comm] using v
end Readable.Direct
