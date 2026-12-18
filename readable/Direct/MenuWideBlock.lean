-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A block of the family wide, up to its last norm. -/
import Direct.MenuWideSums
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Readable.Direct.Broader
open KL KL.Spec KL.Ints Model Readable.Menu Nemotron Function KL.Broad
open KL.Menu (Depth)
open Llama (pA cA member)
attribute [local instance] KL.Broad.aimed
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (L : Starts)
variable {B L} {layer : String} {i : ℕ} [Y : LayerNo layer i] {y : Site.V} {H : Known} {x : Both}
include S Y
set_option maxHeartbeats 4000000 in
theorem Does.block (near : Depth.far = false) (long : Spec.Reach.spans = longest) (seats : KL.Menu.seats B) (k : ∀ x, H x → Given B x ∧ HasTiles B L x)
    (s : Sited B L y) (a : At y layer "block") {d} (f : Distant B L d) (b : BookedAt id layer "wide" (i + 1) (wideWeights layer)) (old : Menu.Stream.V) :
    Does (Menu.Broad.block.V y d old []) fun r l => ((∀ v ∈ l, v.Inside) ∧ r.2.length = 4) ∧
      Tells (fun x => H x ∧ old.Core B i x ∧ carried B i (.inl old.wide) x) l (bodyKeys.map (nm (i + 1))) (Body B (i + 1)) (Kinds.tabs (KL.Broad.kinds B (i + 1))) fun x =>
        NamedOn x (nm (i + 1) "end") (byChannel B) (y.m.tokens ++ channels) r.1 ∧
        List.Forall₂ (fun c k => Awaits c (·.Zero ((furtherK (i + 1) k).rule ((further B (i + 1) k).zero.headD 0))) x) r.2 normedKinds := by
  let Z := zone layer "block"; let Z' := zone layer "experts"; let K := furtherK (i + 1) "block"; let K' := partK (i + 1); let D := Seats.dict B
  let N := wideDense layer ++ inGroup; let N' := wideChosen layer :: boundedOf "wide_group" 64 :: inGroup; let ch := (KL.Menu.channel, Readable.bare channels)
  let H0 : Known := fun x => H x ∧ old.Core B i x ∧ carried B i (.inl old.wide) x
  have kind : Kinded Z y.m := a.m ▸ inferInstance
  have heads : HeadVars Z K y.toAxles wideAsks wideKeys := a.axles ▸ headed_wide Few.lacks fun _ => by simp [K, wholeK, stores, KL.Sized.stores]
  have word {x} (h : H x) := (k x h).1.1
  have fit {x} (h : H x) : Fit' K Z x D := fit_whole (word h) (.head _) .rfl
  have single {key} m s := makes_single (y := y) (i := i) ⟨a.axles, a.named⟩ near (key := key) m s
  have sized {A} [Z.Marks A] : Sized A := (Zone.Marks.sized (Z := Z)).1
  unfold Menu.Broad.block.V Site.weight.V; waits; rw [a.named]
  refine .made makes_wideDense ?_; rintro _ rfl; refine .made makes_wideChosen ?_; rintro _ rfl; refine .made makes_wideRouted ?_; rintro _ rfl
  refine .made (makes_siteWords sized (by decide +kernel)) ?_
  rintro _ ⟨pick, rfl, hp⟩; rw [a.named, a.axles] at hp
  have turn {u key} m := makes_turn (H := H0) (a := u) (key := key) near long seats (fun x h => k x h.1) s.toPlaced' a.axles m hp
  refine .made (makes_own' (Z := Z)) fun f hf => .made (turn (.head _)) fun cos hc => .made (single (key := "still") (by simp [wideLayer]) (by decide +kernel))
    fun still ⟨s1, s2⟩ => .made (turn (.tail _ (.head _))) fun sin hs => ?_
  have own {m : Menu.View} {Y : Zone} [Inner Y m] {x n g A} {u w : Atom.V} {G : Dict} {ixs} [Y.Marks A] {T} (e : T = tokens ∨ ∃ m' : Menu.View, T = m'.tokens ∧ m'.slot.name = "slot") (o : ∀ w ∈ A, w.name ≠ "slot")
      (h : ∀ T A, Bordered u (T ++ A) → (u : Tensor.V).Fair → (T = tokens ∨ ∃ m' : Menu.View, T = m'.tokens ∧ m'.slot.name = "slot") → (∀ w ∈ A, w.name ≠ "slot") →
        Stores w (m.tokens ++ A) u) (c : NamedOn x n g (T ++ A) u) (sp : Spells G ixs g) (sub : Readable.bare A ⊆ G.axes) :
      Zoned Y x G w ((Spec.Ex.leaf n ixs).val x.W) ∧ card ∈ (w : Tensor.V).axes :=
    ⟨(c.eqs sp).stores (h _ _ c.bounded c.fair e o) (lights_tokens fun _ m => .inl (sub m)), (h _ _ c.bounded c.fair e o).1.1.1 ▸ .head _⟩
  have slotless : ∀ w ∈ channels, w.name ≠ "slot" := by rw [S.channels]; simp [boundedOf, channelTail, axis]
  have mine : ∃ m' : Menu.View, y.m.tokens = m'.tokens ∧ m'.slot.name = "slot" := ⟨_, rfl, by rw [a.m]; rfl⟩
  have plain {v} (h : Var.name v ∈ [7, 8, 9, 35, 36] := by simp) {γ} z : (wholeK (i + 1) γ).masked v z = z := Masks.masked_none (Masks.Lacks.find Few.lacks h)
  have three' : Z.Marks (Model.three :: channels) := have := KindZone.marks (Z := Z) [Model.three]; inferInstanceAs (Z.Marks ([Model.three] ++ channels))
  refine (Does.projectOn B (i + 1) Z K y (H := H0) (Llama.atStart B) (Llama.pastStart B) _ _ _ _ (headNorming B (i + 1) "q") (headNorming B (i + 1) "k")
    (.of (i + 1) wideAsks y wideKeys (by rw [a.named, a.axles]; exact fun q m => b q (List.mem_append_left _ m)) (by rw [a.named, a.axles]; exact a.m) ⟨rfl, rfl⟩) (fun x h => ?_) ?_ (by omega) (by omega) s.swap
    ⟨(hc _ _ heading_keys).2 _ s1 s2, (hs _ _ heading_keys).1⟩ ⟨(hc _ _ heading_asks).2 _ s1 s2, (hs _ _ heading_asks).1⟩
    (a.axles ▸ normed_heads a near (.head _) heading_asks fun x h => word h.1) (a.axles ▸ normed_heads a near (.tail _ (.head _)) heading_keys fun x h => word h.1)).bind ?_
  · have w := (word h.1).wideLayer (layer := layer) near; have t := (k x h.1).2
    have same (z : Var → Spec.Ex) (e : ∀ v, K.sums (z v) = z v) : K.sums (Spec.byPosition B B.listed z) = Spec.byPosition B B.listed z := by
      unfold Spec.byPosition; split; exacts [by rw [Masks.sums_sum, Masks.sums_mul, e, plain (by simp [Batch.listed])]; rfl, e _]
    refine ⟨⟨(fit_asked (word h.1) (fit h.1)).mono (by simp), (fit_keys (word h.1) (fit h.1)).mono (by simp), (fit_channels (word h.1) (fit h.1)).mono (by simp)⟩,
      (own (.inl rfl) (List.forall_mem_cons.2 ⟨by simp [Model.three, axis], slotless⟩) hf h.2.1.features (spells_with [(Ints.three, [Model.three]), ch] rfl fun _ => id) ?_).1, ?_, ?_⟩
    · exact List.cons_subset_cons _ (List.subset_append_left ..)
    · simp only [HeadWords, a.named, a.axles]; exact ⟨w.arrays ([64, 2, 64], _) (by repeat constructor) "q" (by simp), w.arrays ([64, 2, 64], _) (by repeat constructor) "k" (by simp)⟩
    · rw [Llama.atStart, Llama.pastStart, same _ fun _ => rfl, same _ fun _ => rfl]; exact ⟨(s.first.2 x t).on, (s.notFirst.2 x t).on⟩
  · intro v; unfold Llama.atStart Llama.pastStart Spec.byPosition; clear * -; split <;> freed [Batch.reads, Free.token]
  rintro _ l1 ⟨q, kk, v, cq, ck, ⟨i1, rfl, sq, sk⟩, -, T1⟩
  obtain ⟨cq, rfl⟩ := List.length_eq_one_iff.1 sq; obtain ⟨ck, rfl⟩ := List.length_eq_one_iff.1 sk
  let H1 : Known := fun x => H x ∧ AttendReads B L (i + 1) Z K y wideAsks wideKeys q kk v x
  refine (Does.attendCurve B L (i + 1) (H := H1) (scoreOf B (i + 1)) s.toCommons seats (fun _ => And.right)
    (powered_curve (i + 1) (Dict.valid _) ?_ ?_) (fun u => a.axles ▸ Does.scored near long seats (fun x h => k x h.1) a ‹_› u) score_under).bind fun o l2 ⟨⟨i2, oa⟩, T2⟩ => ?_
  · exact spells_each (D := tilesOn B wideAsks) ([(B.card, [card]), (B.slot, [slot]), (tileVar B, [Menu.row, fold]), (Spec.pos, [Model.pos])] ++ wideAsks ++ [(Axis.key, [Model.key])]) rfl (by simp)
  · clear * -; exactly [cellVars, tiledBy, tiled, tileVar, Axis.tile, Axis.key]
  let qs : Dict := ch :: asked; let C := Direct.onChannels B; have VC := Dict.valid C
  have col {key kind} (m : (key, kind, channels :: wideQueries ++ [[pair], coordinate], channels ++ wideAxles.queries) ∈ wideWeights layer) (Z : Zone)
      [Inner Z (kindView layer "wide" kind)] [Z.Marks (channels ++ wideAxles.queries)] :=
    columns b m (Z := Z) (D := C) (F := asked) (C := wideAxles.queries) qs rfl (by simp [qs, ch, C]) (Dict.valid _) (.of_eq bare_append) .rfl
      (List.subset_cons_self ..) ⟨h0, by simp [wideAxles, Axles.queries, Axles.keys], nofun⟩
  have further {key} (m : key ∈ ["o", "down"]) : Kinded (zone layer key) (furtherView layer key) ∧ Switch layer "wide" key ∧ ∀ G, (zone layer key).Inside Z G :=
    ⟨kinded_further (List.mem_append_right ["q", "k"] m), switchOn (List.mem_append_right ["block", "plain", "experts", "q", "k"] m),
      fun _ => zoneAt_inside (Y.name ▸ O.further i Y.lt key (List.mem_append_right ["q", "k"] m))⟩
  obtain ⟨ko, so, io⟩ := further (.head _); obtain ⟨kd, sd, id'⟩ := further (.tail _ (.head _))
  have wide : entriesOn B wideAsks ⊆ asked ++ C := List.append_subset.2 ⟨List.subset_append_left .., fun _ m => List.mem_append_right _ (.tail _ m)⟩
  have summed {u : Tensor.V} {F : Dict} {A} (m : card ∈ u.axes) (V : (F ++ C).Valid) (p : (Readable.bare A).Perm F.axes) : card ∈ (Tensor.summed.V u A).axes := by
    have n : (F.axes ++ C.axes).Nodup := by simpa only [Dict.axes, List.flatMap_append] using V.nodup
    rw [summed_bare]; exact (mem_summed fun v m => (V.sub (List.sublist_append_left ..)).bare v (p.subset m)).2
      ⟨m, fun m => (List.nodup_append.1 n).2.2 _ (p.subset m) _ (List.mem_append_right _ (tok_axes.symm.subset (.head _))) rfl⟩
  let value := held (i + 1) "o/value" (tok B KL.Broad.Q) + 128
  rw [a.axles] at oa ⊢; have c₁ := col (key := "o") (kind := "block") (by repeat constructor) Z
  refine .one (.columns c₁) fun wo ho => (Does.outputNorm (H := fun x => H x ∧ Zoned Z x (entriesOn B wideAsks) o (value.val x.W)) a near (.head _) asked value
    (fun x h => ⟨word h.1, (fit_asked (word h.1) (fit_whole (word h.1) (by simp) .rfl)).mono (List.subset_append_left ..)⟩) (col (key := "second_o") (kind := "o") (by repeat constructor) _)
    (.pure fun x h => have := (h.2.mono wide).inside (io _); .here this.1 (this.2.mono (fun _ => id) fun _ _ k => k.2.1) fun u m e => ?h₁) rfl ?h₂
    (summed (mem_mul.2 (.inl ((oa _).2 (.head _)))) c₁.valid c₁.summed) _).bind ?_
  case h₁ =>
    have := (oa u).1 m; simp [tokens, S.position, wideAxles, Axles.queries, Axles.keys, bare_eq (Names.bare : Bare (pair :: coordinate))] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | this <;> try first | rfl | simp [card, cardAxis, span, Model.pos, axis, pair] at e
    exact absurd e ((by decide +kernel : ∀ u ∈ coordinate, u.name ≠ "slot") u this)
  case h₂ => clear * -; unbound [value, qs, ch, Free.token]
  rintro ⟨⟨update, _⟩, _⟩ l4 ⟨co, aside, ⟨i4, rfl, rfl, cu⟩, T4⟩
  refine .made (makes_own' (Z := Z)) fun carry hcarry => .made (makes_own' (Z := Z)) fun xs hxs => .one (.siteStore Z y (nm (i + 1) "middle") (byChannel B)) fun V hV => ?_
  have branch {kind} (m : kind ∈ ["plain", "experts"]) {K} [Usual K] [Switch layer "wide" kind] : InnerBranch Z y kind { y with m := kindView layer "wide" kind } (zone layer kind) K :=
    ⟨makes_kind.mono fun _ e => by rw [e, a.axles, a.named]; rfl, ⟨_, rfl⟩, inferInstance, inferInstance, inferInstance, part_of m, fun _ _ => rfl⟩
  let y' : Site.V := { y with m := kindView layer "wide" "experts" }; have a' : At y' layer "experts" := ⟨a.axles, a.named, rfl⟩
  have at' {key} (m : key ∈ wideLayer.long ∨ key ∈ wideLayer.short) (e : (key.endsWith "_eps" ∨ key.endsWith "_target") ↔ key ∈ wideLayer.long) : WordAt (i + 1) y key H := by
    by_cases c : key ∈ wideLayer.long
    · exact (makes_long' ⟨a.axles, a.named⟩ near c (e.2 c)).mono fun _ q x h => q.2 x _ (word h)
    · exact (single (m.resolve_left c) (mt e.1 c)).mono fun _ q x h => q.2 x _ (word h)
  have router := b ("router", "experts", _, _) (by repeat constructor)
  have mr : Z'.Marks (laidOn (kindView layer "wide" "experts") (Menu.share :: [ex] ++ channels)) := marks_laidOn (.inl ⟨ex, by simp, nofun⟩)
  refine (Does.innerNormOn B (i + 1) Z K y (H := H) Aim.whole.inner 10 (branch (.head _) (K := startK (switch (i + 1) "plain"))) (branch (.tail _ (.head _)) (K := K'))
    (at' (by simp [wideLayer]) (by simp [wideLayer]; decide +kernel)) (fun _ => at' (by simp [wideLayer]) (by simp [wideLayer]; decide +kernel)) (by decide) (e := expert) (E := dealt Menu.share) (Dict.valid _)
    ⟨by rw [a.named, a.axles]; exact router, mr.sized.2, Zone.lights fun u m => .inl ?h₃⟩ (Q := fun _ => True) (names := ["logits", "choice"].map (nm (i + 1))) (tabs := [])
    (R := (Dimmed K' · (gapRules B (i + 1)))) (post := fun r x => Zoned Z' x D r.1 ((KL.Wide.best B (i + 1)).val x.W) ∧ Zoned Z' x (onExperts B Menu.share) r.2 ((gapOf B (i + 1)).val x.W))
    fun sums top => (Does.gaps a' near sums top).mono fun r l ⟨⟨p, e⟩, T⟩ => by
      subst e; exact ⟨⟨p, trivial⟩, T.mono (fun x h => ⟨(k x h.1).1, h.2⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩).bind ?_
  case h₃ => rw [bare_laidOn, bare_append] at m; revert u; clear * -; included [List.mem_append, Readable.bare, List.map]
  rintro ⟨_, _, top, gap⟩ l6 ⟨fine, scaled, ⟨i6, -, rfl, rfl⟩, T6⟩
  refine .made (P := (· = y')) (a.named ▸ (branch (.tail _ (.head _)) (K := K')).made) ?_; rintro _ rfl
  refine (Does.ranked a' near top gap).bind ?_; rintro ⟨picked, _⟩ l7 ⟨shares, ⟨i7, rfl⟩, T7⟩
  have mN : Z.Marks N := inferInstance; have mN' : Z'.Marks N' := inferInstance
  let Dn := denseBy layer ++ D; let Dr := routedBy chosen KL.Sized.group ++ D
  have bn : Dict.axes (denseBy layer) = Readable.bare N := by simp [N, Dict.axes, bare_append, bare_eq (Names.bare : Bare inGroup)]
  have br : Dict.axes (routedBy chosen KL.Sized.group) = Readable.bare N' := show _ :: _ :: (inGroup ++ []) = _ :: _ :: Readable.bare inGroup by rw [bare_eq (Names.bare : Bare inGroup), List.append_nil]; rfl
  have bytes : (Readable.bare (Menu.coded codeFine)).Perm bytesBy.axes := by simp [Dict.axes]; rfl
  have nd : Neural K Z Dn (i + 1) "" y.m.tokens N (N.take 2) dense _ _ := .site (Dict.valid _) bn ⟨_, _, rfl⟩ ⟨List.take_subset .., .head _⟩ (by simp) (by simp [Dict.vars])
  have nr : Neural K' Z' Dr (i + 1) "routed_" (kindView layer "wide" "experts").tokens N' [N'[1]!] KL.Sized.group _ _ :=
    .site (Dict.valid _) br ⟨_, _, rfl⟩ ⟨by simp [N'], .tail _ (.head _)⟩ (by simp) (by simp [Dict.vars])
  have mb : Z.Marks (Menu.coded codeFine) := inferInstanceAs (Z.Marks ([Menu.byte codeFine] ++ channels))
  have mb' : Z'.Marks (Menu.coded codeFine) := inferInstanceAs (Z'.Marks ([Menu.byte codeFine] ++ channels))
  refine (Does.plainHalf (F := bytesBy) (z := held (i + 1) "inner/features" (tok B [Ints.two, KL.Menu.channel])) (wixs := each (denseBy layer ++ bytesBy).vars) nd nofun (fun key m => ?h₄) ?h₅).bind
    fun h l8 ⟨⟨i8, bh⟩, T8⟩ => .made (makes_siteWords (A := wideDense layer) sized (by decide +kernel)) ?_
  case h₄ =>
    rw [a.named, a.axles]
    exact columns b (key := key) (kind := "block") (A := wideDense layer ++ inGroup ++ Menu.coded codeFine) (by simp at m; rcases m with rfl | rfl <;> repeat constructor) (denseBy layer ++ bytesBy) (by simp [bare_eq (Names.bare : Bare inGroup)]; rfl)
      (by simp [Dn]) (Dict.valid _) (by rw [bare_append, Dict.axes, List.flatMap_append]; exact (List.Perm.of_eq bn.symm).append bytes) bytes (List.subset_append_right ..) ⟨_, .head _, nofun⟩
  case h₅ => clear * -; unbound [Free.token]
  rintro _ ⟨loud, rfl, hloud⟩; rw [a.named, a.axles] at hloud
  have down {key kind} (m : (key, kind, [channels, wideDense layer, inGroup], channels ++ N) ∈ wideWeights layer) (Z : Zone) [Inner Z (kindView layer "wide" kind)] [Z.Marks (channels ++ N)] :=
    columns b m (Z := Z) (D := C) (F := denseBy layer) (C := N) (ch :: denseBy layer) (by simp [ch, bare_eq (Names.bare : Bare inGroup)]) (by simp [ch, C]) (Dict.valid _)
      (.of_eq (by rw [bare_append, ← bn]; rfl)) (.of_eq bn.symm) (List.subset_cons_self ..) ⟨_, List.mem_append_right _ (.head _), nofun⟩
  have c₂ := down (key := "down") (kind := "block") (by repeat constructor) Z
  have sp : Spells (denseBy layer ++ C) (tok B [dense, member]) (Seats.groups B ++ (denseBy layer).map (·.2)) :=
    spells_with (denseBy layer) rfl (List.append_subset.2 ⟨List.subset_append_left .., fun _ m => List.mem_append_right _ (.tail _ m)⟩)
  have inN : Readable.bare N ⊆ Dict.axes (denseBy layer ++ C) := by rw [← bn, Dict.axes, Dict.axes, List.flatMap_append]; exact List.subset_append_left ..
  refine .one (.columns c₂) fun wd hd => (Does.outputNorm (H := fun x => H x ∧ NamedOn x (nm (i + 1) "h") (Seats.groups B ++ (denseBy layer).map (·.2)) (y.m.tokens ++ N) h) a near (.tail _ (.head _))
    (denseBy layer) (onDense B (i + 1)) (fun x h => ⟨word h.1, (fit_dense (word h.1) (fit_whole (word h.1) (by simp) .rfl)).mono (List.subset_append_left ..)⟩)
    (down (key := "second_down") (kind := "down") (by repeat constructor) _) ((makes_own' (Z := zone layer "down")).bind fun u hu => .pure fun x h =>
      (own (.inr mine) (by simp [N, wideDense, boundedOf, axis]; decide +kernel) hu h.2 sp inN).1) rfl ?h₆
    (summed (mem_mul.2 (.inl (mem_mul.2 (.inr (show card ∈ h.axes by rw [bh.1.1]; exact .head _))))) c₂.valid c₂.summed) _).bind ?_
  case h₆ => clear * -; unbound [onDense, Free.token]
  rintro ⟨⟨update', _⟩, _⟩ l10 ⟨cd, _, ⟨i10, rfl, rfl, cu'⟩, T10⟩
  refine .made (makes_siteWords (A := grouped) (Zone.Marks.sized (Z := Z')).1 (by decide +kernel)) ?_
  rintro _ ⟨loud', rfl, hloud'⟩; rw [a.named, a.axles] at hloud'
  have owned : (Readable.bare [owner, ex]).Perm (dealt owner) := .swap ..
  refine (Does.routedHalf (F := bytesBy) (A := dealt owner) (v := expert) (χ := picks B (i + 1) chosen expert) (z := held (i + 1) "routed/features" (tok B [Ints.two, KL.Menu.channel]))
    (wixs := each [expert, KL.Sized.group, member, Ints.two, KL.Menu.channel]) (show Neural K' Z' Dr (i + 1) "routed_" (kindView y.layer y.toAxles.family "experts").tokens N' [N'[1]!] KL.Sized.group
      (tok B (routedBy chosen KL.Sized.group).vars) (Seats.groups B ++ (routedBy chosen KL.Sized.group).map (·.2)) by rw [a.named, a.axles]; exact nr) (fun key m => ?h₇) ?h₈ ?h₉ (kept_stores (i + 1) "routed_gate_sums" (by decide))).bind fun h' l11 ⟨⟨i11, _⟩, T11⟩ => ?_
  case h₇ =>
    rw [a.named, a.axles]
    exact columns b (key := key) (kind := "experts") (A := owner :: [ex] ++ (grouped ++ inGroup) ++ Menu.coded codeFine) (by simp at m; rcases m with rfl | rfl <;> repeat constructor)
      ((expert, dealt owner) :: (routedBy chosen KL.Sized.group).tail ++ bytesBy) (by simp [bare_eq (Names.bare : Bare inGroup)]; rfl) (by simp [Dr]) (Dict.valid _)
      (by simp only [bare_append, Dict.axes, List.flatMap_append, List.flatMap_cons, List.tail, bare_eq (Names.bare : Bare inGroup), List.flatMap_nil, List.append_nil]; exact (owned.append .rfl).append (by simpa [Dict.axes] using bytes))
      (by rw [bare_append]; exact owned.append bytes) (by simp) ⟨ex, by simp, nofun⟩
  case h₈ => clear * -; unbound [picks, KL.Wide.hot, Free.token]
  case h₉ => intro u m; free_simp [picks, KL.Wide.hot, Free.token]; simp [Dict.vars] at m; rcases m with rfl | rfl <;> simp [Batch.card, Batch.slot, Batch.span, Spec.pos, vars_eq]
  have c₃ := columns b (key := "routed_down") (kind := "experts") (A := owner :: [ex] ++ channels ++ (grouped ++ inGroup)) (by repeat constructor) (Z := Z') (D := C) (F := downBy)
    (C := owner :: [ex] ++ (grouped ++ inGroup)) [(every, dealt owner), ch, (groups, Readable.bare grouped), (member, inGroup)] (by simp [ch, bare_eq (Names.bare : Bare inGroup)]) (by simp [ch, C]) (Dict.valid _)
    (by simp only [bare_append, Dict.axes, List.flatMap_cons, bare_eq (Names.bare : Bare inGroup), List.flatMap_nil, List.append_nil, List.append_assoc]; exact owned.append .rfl)
    (by simp only [bare_append, Dict.axes, List.flatMap_cons, bare_eq (Names.bare : Bare inGroup), List.flatMap_nil, List.append_nil]; exact owned.append .rfl) (by simp) ⟨ex, by simp, nofun⟩
  refine .one (.columns c₃) fun wr hr => .made (single (key := "keep") (by simp [wideLayer]) (by decide +kernel)) fun keep ⟨_, hkeep⟩ =>
    .made (single (key := "aside") (by simp [wideLayer]) (by decide +kernel)) fun side ⟨⟨_, rs, _⟩, hside⟩ => .one (.siteStore Z y (nm (i + 1) "end") (byChannel B)) fun last hl => .pure ⟨⟨?_, rfl⟩, ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨i1, i2, trivial, i4, trivial, i6, i7, i8, trivial, i10, i11, trivial, trivial, nofun⟩
  rw [a.named, a.axles] at T8 T11; dsimp only at T4 T6 T7 T10 cu cu' hV hl ⊢
  have chp : (Readable.bare channels).Perm (Dict.axes [ch]) := by simp [ch, Dict.axes]
  have tabs {t} : letI := KL.Sized.folded B; t ∈ [K.tab (queryTable B (i + 1)), K.tab (keyTable B (i + 1)), K.tab (Ints.scoreTable B (i + 1) KL.Broad.H (scoreOf B (i + 1))),
      K.tab (outputRest B (i + 1) KL.Broad.H [pA, cA]), K.tab (plainTable B (i + 1)), (startK (switch (i + 1) "plain")).tab (inner.inner B (i + 1) none),
      K'.tab (routedInner B (i + 1)), K'.tab (lines B (i + 1)), K'.tab (routedTable B (i + 1))] → t ∈ Kinds.tabs (KL.Broad.kinds B (i + 1)) := fun m => by
    simp only [Kinds.tabs, KL.Broad.kinds, under_whole, under_part, under_wide, Nat.succ_ne_zero, if_false, tables, List.flatMap_cons, List.map]
    exact .tail _ m
  have eight (z) := plain (v := Ints.eight) (γ := switch (i + 1) "block") (z := z)
  refine (Tells.append T1 (fun _ => id) (fun _ m => tabs (List.mem_append_left (_ :: _ :: _) m)) <| .append T2 ?g₁ (fun _ m => tabs (.tail _ (.tail _ (List.mem_append_left (_ :: _) m)))) <|
    (ho _ _).append (fun _ => id) (fun _ => id) <| .append T4 (fun _ h => ⟨h.1.1.1.1, h.1.2⟩) (List.nil_subset _) <|
    .stored Z (K := K) (n := nm (i + 1) "middle") [ch] VC chp (middleBy B (i + 1)) hV ⟨kept_stores (i + 1) "middle" (by decide), ?g₂⟩ ?g₃ <|
    .append T6 ?g₄ (fun _ m => tabs (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left (_ :: _) m))))))) <|
    .append T7 (fun x h => ⟨(k x h.1.1.1.1.1.1.1).1, h.2.2.2⟩) (fun _ m => tabs (List.mem_singleton.1 m ▸ by simp)) <|
    .append T8 ?g₅ (fun _ m => tabs (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left (_ :: _) m)))))) <|
    (hd _ _).append (fun _ => id) (fun _ => id) <| .append T10 (fun _ h => ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.2⟩) (List.nil_subset _) <|
    .append T11 ?g₆ (fun _ m => tabs (List.mem_append_right [_, _, _, _, _, _, _, _] m)) <| (hr _ _).append (fun _ => id) (fun _ => id) <|
    .stored Z (K := K) (n := nm (i + 1) "end") [ch] VC chp (endBy B (i + 1)) hl ⟨kept_stores (i + 1) "end" (by decide), ?g₇⟩ ?g₈ (.nil ?g₉)).mono (fun _ => id) ?names (fun x _ => ?rules) fun _ => id
  case g₁ =>
    rintro x ⟨⟨h, -⟩, ⟨p, q, r⟩, -⟩
    exact ⟨h, (fit_asked (word h) (fit h)).mono (by simp), (k x h).2, by
      simp only [HeadWords, a.named, a.axles]; exact ((word h).wideLayer (layer := layer) near).arrays ([64, 2], _) (by repeat constructor) "o" (by simp), p, q, r⟩
  case g₂ =>
    clear * -; unbound [middleBy, factorOf, outputOf, awake, KL.Broad.onChannels, Free.token]
  case g₃ =>
    rintro x ⟨⟨⟨⟨⟨h, core, _, m, ⟨⟩, named, hc⟩, -⟩, p⟩, q⟩, -, r⟩
    have f := fit_channels (word h) (fit h)
    have c := own (Y := Z) (A := []) (.inr ⟨m, rfl, named⟩) (by simp) hcarry hc ((spells_tokens B).mono (List.subset_cons_self ch _)) (List.nil_subset _)
    have d := own (Y := Z) (.inl rfl) slotless hxs core.value (spells_channels B) (List.subset_append_left ..)
    have p := p.mono wide
    have u := r _ (Zoned.sumsK (K := K) asked (z := value * weight (i + 1) "o" (each qs.vars)) (p.mul q.1) c₁.valid c₁.summed (.right p.fair q.2) ((fit_asked (word h) (fit h)).mono (by simp)))
    refine ⟨f, ((c.1.mul d.1).1.add u ⟨List.ne_nil_of_mem (mem_mul.2 (.inl c.2)), List.ne_nil_of_mem cu⟩).congr fun _ e _ j => ?_⟩
    change _ = (awake i).val x.W e * _ * _ + (K.sums (factorOf B (i + 1) "o" [])).val x.W e * _
    rw [val_before (word h) j.1, one_mul, show K.sums (factorOf B (i + 1) "o" []) = _ by simp [factorOf, sums_wordOf, switch]; rfl]; rfl
  case g₄ =>
    rintro x ⟨⟨⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩, -⟩, p⟩
    exact ⟨h, s.last x (word h), ⟨fit_channels (word h) (fit h),
      (Fit'.tokens (fun e _ => val_switch (word h) (by simp) e) (by simp [startK])).cons (.masked (word h).gate_wide), (fit_part (word h) .rfl).cons (.masked (word h).gate_wide)⟩, p⟩
  case g₅ =>
    rintro x ⟨⟨⟨⟨⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, p, -⟩, -⟩
    exact ⟨⟨((fit_dense (word h) (fit h)).cons (.masked (word h).gate_wide)).plain _ _, ((word h).wideLayer (layer := layer) near).curves ⟨_, by repeat constructor, by simp⟩ ⟨_, by repeat constructor, by simp⟩⟩,
      p.on (spells_with bytesBy rfl (by simp +contextual [Dn, D, List.subset_def])) (lights_tokens fun _ m => .inl (by rw [Dict.axes, List.flatMap_append]; exact List.mem_append_left _ (bytes.subset m)))⟩
  case g₆ =>
    rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -, p, -⟩, r⟩, -⟩, -⟩, -⟩
    exact ⟨⟨⟨fit_routed (word h), ((word h).wideLayer (layer := layer) near).curves ⟨_, by repeat constructor, by simp⟩ ⟨_, by repeat constructor, by simp⟩⟩,
      p.on (spells_with bytesBy rfl (by simp +contextual [Dr, D, List.subset_def])) (lights_tokens fun _ m => .inl (by rw [Dict.axes, List.flatMap_append]; exact List.mem_append_left _ (bytes.subset m)))⟩,
      .masked (((fit_routed (word h)).mono (List.subset_append_right ..)).cons (.masked ((word h).gate_wideOwner (B := B)))) ((r.picked chosen expert (Dict.valid _)).mono (by simp +contextual [Dr, D, List.subset_def]))⟩
  case g₇ =>
    clear * -; unbound [endBy, countedBy, factorOf, onDense, KL.Broad.routedOf, KL.Broad.among, picks, KL.Wide.hot, KL.Broad.onChannels, Free.token]
  case g₈ =>
    rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩, ⟨-, p⟩, -⟩, q⟩, -⟩, r⟩, t⟩, u⟩, -, z⟩, t'⟩, u'⟩
    have f := fit_channels (word h) (fit h); have w := (word h).wideLayer (layer := layer) near
    have q' := q.on (Z := Z) (spells_channels B) (lights_channels Z y.m (.head _))
    have one := (((hside x C (word h)).on.mul (p.on (Z := zone layer "o") (spells_channels B) (lights_channels _ _ (.head _)))).1.inside (Y := Z.and (Up layer "wide" "o")) (zoneAt_inside And.right)).switched
      (.right (hside x C (word h)).fair (p.off.shut (Z := zone layer "o") (ko.switched.mono (by simp [Menu.View.tokens])))) fun e _ => val_switch (word h) (by simp) e
    have l := (Zoned.told (Z := Z) (D := denseBy layer ++ C) hloud (w.arrays ([256], _) (by repeat constructor) "loudness" (by simp)) (spells_each [(dense, Readable.bare (wideDense layer))] rfl (by simp))
      ⟨rfl, fun _ _ => by simp⟩ (Zone.lights fun _ m => .inl (List.mem_append_left _ m))).mul (t.on sp (lights_tokens fun _ m => .inl (inN m)))
    have two := z _ (Zoned.sumsK (K := K) (denseBy layer) (z := weight (i + 1) "words/loudness" (each [dense]) * onDense B (i + 1) * weight (i + 1) "down" (each [KL.Menu.channel, dense, member]))
      (l.mul u.1) c₂.valid c₂.summed (.right l.fair u.2) ((fit_dense (word h) (fit h)).mono (List.subset_append_left ..)))
    have three := Eqs.routed (r := (picked, shares)) (word h) near r hloud' t' u'
    have cV : card ∈ (V : Tensor.V).axes := q.bounded.1.1 ▸ .head _
    have ne := mem_mul (a := keep).2 (.inr cV)
    refine ⟨f, (((((hkeep x C (word h)).on.mul q').1.add one ⟨List.ne_nil_of_mem ne, List.ne_nil_of_mem (mem_mul.2 (.inr (show card ∈ aside.axes from p.bounded.1.1 ▸ .head _)))⟩).add two
      ⟨List.ne_nil_of_mem (mem_add.2 (.inl ne)), List.ne_nil_of_mem cu'⟩).add three.1 ⟨List.ne_nil_of_mem (mem_add.2 (.inr cu')), List.ne_nil_of_mem three.2⟩).congr fun _ e _ _ => ?_⟩
    have none (v : Var) (m : v.name ∈ [17, 176, 178, 179]) z : K.masked v z = z := Masks.masked_none (Masks.Lacks.find Few.lacks m)
    have : K.sums (KL.Broad.routedOf B (i + 1)) = KL.Broad.routedOf B (i + 1) := by simp [KL.Broad.routedOf, KL.Broad.among, picks, none]
    simp only [endBy, Masks.sums_add, Masks.sums_mul, sums_wordOf, this, factorOf, Masks.sums_number, Ex.val_add, Ex.val_mul]; rfl
  case g₉ =>
    rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -, p, q⟩, -⟩, -⟩, ⟨r, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨t, -⟩, -⟩, -⟩, -⟩, u⟩
    exact ⟨u, .cons (p _ (.head _)) (.cons (q _ (.head _)) (.cons r (.cons t .nil)))⟩
  case names =>
    exact List.Perm.map (nm (i + 1)) (l₁ := ["q/sum", "k/sum", "queries", "keys", "q", "k", "v", "q/roots", "q/factors", "k/roots", "k/factors", "heads", "scores", "coarse", "fine", "P", "mix", "o", "o/value",
      "o/rest", "at_top", "second_o/sums", "o/roots", "o/factors", "middle"] ++ innerKeys' ++ ["logits", "choice"] ++ rankNames ++ ["u", "neurons", "a", "b", "s", "h", "second_down/sums", "down/roots", "down/factors",
      "routed_gate_sums", "routed_u", "routed_neurons", "routed_a", "routed_b", "routed_s", "routed_h", "end"]) (by decide +kernel)
  case rules =>
    refine .trans ?_ (body_iff B (i + 1)).symm
    rw [show y.last.isSome = true from s.some, show (widePromised B (i + 1)).within = [_, _, _, _] from rfl]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, Fires]
    exact ⟨fun ⟨⟨a, a', b⟩, c, d, e, f, g, ⟨h, h', h''⟩, i, ⟨j, j', k, k'⟩, l⟩ => ⟨⟨⟨a, b⟩, c, d, e, f, g, ⟨h, h'⟩, i, ⟨j, j', k⟩, l⟩, fun o => ⟨(a' o).1, (a' o).2, h'' o, k' o⟩⟩,
      fun ⟨⟨⟨a, b⟩, c, d, e, f, g, ⟨h, h'⟩, i, ⟨j, j', k⟩, l⟩, o⟩ => ⟨⟨a, fun u => ⟨(o u).1, (o u).2.1⟩, b⟩, c, d, e, f, g, ⟨h, h', fun u => (o u).2.2.1⟩, i, ⟨j, j', k, fun u => (o u).2.2.2⟩, l⟩⟩
end Readable.Direct.Broader
