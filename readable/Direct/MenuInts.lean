-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Blocks of the family ints are those of KL.Sized, given the heads. -/
import Direct.MenuIntsParts
import Direct.MenuViews
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
open Ints (held codeFine codeFinest)
open Nemotron (tok each)
open KL.Sized (awake gA hA queryMask headMask denseMask stores)
open KL.Menu (Depth channel)
open Llama (pA cA member)
attribute [local instance] IntsCut.cut
variable [Setting] [Booked] [Depth] [Orderly] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (L : Starts)
/-- The family's site, on the public tensors C. -/
structure IntsSite (C : Menu.Common.V) (x : Site.V) : Prop extends Placed' B L x (allSpans :: Model.pos :: coordinate) where
  (axles : x.toAxles = intsAxles) (common : x.toCommon = C) (last : x.last = none)
def blockOf (x : Site.V) (layer : String) : Site.V := { x with layer, m := kindView layer "ints" "block" }
/-- What the heads declare by layer: names, tables and rules Sized.under the block's masks, and further kinds. -/
structure HeadRules where
  (stored : Nm → Bool) (names : ℕ → List Nm) (tabs : ℕ → List Tab) (rules : ℕ → List Rules) (more : ℕ → Kinds)
  usual : ∀ i, ∀ k ∈ stores, stored ⟨.cell, i, k⟩
namespace HeadRules
variable (A : HeadRules) (i : ℕ)
def own : Kinds := (wholeBy A.stored i, A.tabs i, .all (A.rules i)) :: A.more i
def kinds : Kinds := (wholeBy A.stored i, IntsCut.tablesBy B i (A.tabs i), IntsCut.layerBy B i (A.rules i)) ::
  if i = 0 then [] else A.more i ++ IntsCut.halves B i
end HeadRules
def keptHeads (i : ℕ) : Rules := ⟨[], [], (Sized.promisedWhole B i).within.take 2⟩
/-- **What a block needs of its heads.** -/
def IntsHeaded (C : Menu.Common.V) (heads : Site.V → Tensor.V → RV Tensor.V) (A : HeadRules) (H : Known) : Prop :=
  ∀ x layer i [LayerNo layer i], IntsSite B L C x → BookedAt id layer "ints" (i + 1) (intsWeights layer) → ∀ input,
    Does (heads (blockOf x layer) input) fun o l => (∀ v ∈ l, v.Inside) ∧ Tells (fun y => H y ∧
      Zoned (intsZone layer "block") y ((Ints.three, [Menu.byte codeFinest]) :: onChannels B) input ((held i "stream/features" (tok B [Ints.three, channel])).val y.W))
      l (A.names (i + 1)) ((A.own (i + 1)).known (keptHeads B (i + 1))) (A.own (i + 1)).tabs
      fun y => Zoned (intsZone layer "block") y (entriesOn B intsQueries) o ((held (i + 1) "o/value" (tok B [gA, hA, pA, cA]) + 128).val y.W)
def intsTail : List String := "middle" :: innerKeys' ++ "choice" :: ["u", "neurons", "a", "b", "s", "h"] ++ "routed_gate_sums" ::
  ["u", "neurons", "a", "b", "s", "h"].map ("routed_" ++ ·) ++ "end" :: Sized.closingKeys
def intsNames (A : HeadRules) : ℕ → List Nm | 0 => Sized.closingKeys.map (cellKey 0) | i + 1 => A.names (i + 1) ++ intsTail.map (cellKey (i + 1))
/-- The carry of stream i. -/
def intsOwn (i : ℕ) (p : Atom.V ⊕ Tensor.V) (y : Both) : Prop :=
  ∃ a, ∃ m : Menu.View, p = .inl a ∧ m.slot.name = "slot" ∧ NamedOn y (cellKey i "carry") (Seats.groups B) (m.tokens ++ []) a
abbrev intsShown (A : HeadRules) : Shown' := shownBy (A.kinds B) (IntsCut.promised B) (fun _ => 0) (fun i => awake i * (Sized.outer i).capped B i) (intsNames A) (intsOwn B)
theorem HeadRules.keyed (A : HeadRules) {keys} (tail : intsTail ⊆ keys)
    (h : ∀ i < layers, (A.names (i + 1)).Nodup ∧ ∀ n ∈ A.names (i + 1), (n.kind = .cell ∧ n.layer % 128 = i + 1 ∧ n.key ∈ keys) ∧ n.key ∉ intsTail)
    (few : layers < 128) : Keyed' (intsNames A) keys := by
  have inj (i) : Function.Injective (cellKey i) := fun _ _ e => congrArg Nm.key e
  rintro (_ | i) le
  · exact ⟨.map (inj 0) (by decide +kernel), List.forall_mem_map.2 fun k m => ⟨rfl, rfl, tail (List.mem_append_right _ (.tail _ m))⟩⟩
  refine ⟨List.nodup_append.2 ⟨(h i le).1, .map (inj _) (by decide +kernel), fun n m _ u e => ?_⟩,
    List.forall_mem_append.2 ⟨fun n m => ((h i le).2 n m).1, List.forall_mem_map.2 fun k m => ⟨rfl, Nat.mod_eq_of_lt (le.trans_lt few), tail m⟩⟩⟩
  obtain ⟨k, w, rfl⟩ := List.mem_map.1 u; exact ((h i le).2 n m).2 (e ▸ w)
variable [Fact Sane] {C : Menu.Common.V} {heads : Site.V → Tensor.V → RV Tensor.V} {A : HeadRules} {H : Known} {layer : String} {j : ℕ}
theorem Does.intsLeave (Z K) [Usual K] (x : Site.V) [Kinded Z x.m] [Z.Marks channels] (i norm key) {a into} (m : norm ∈ [0, 2])
    (words : WordAt i x "outer_eps" H ∧ WordAt i x "gain" H) (c : Coded into.table tokens) : let N := Llama.outer norm
    Does (Integer.leave.V x a norm into) fun s l => ((∀ v ∈ l, v.Inside) ∧ into.But s 0) ∧
      Tells (fun y => (H y ∧ Fit' K Z y (onChannels B) ∧ Feeds B i Z key a y) ∧ into.Core B i y) l (Sized.closingKeys.map (cellKey i))
        (Dimmed K · (closingOf B i (fullWidth N) key)) [K.tab ((fullWidth N).rest B i key)] fun y =>
          intsOwn B i (s.part 0) y ∧ Capped B into s 0 (K.switch * (fullWidth N).capped B i) y := by
  have ok : ∀ n ∈ [0, 2], let N := Llama.outer n; N.floored = false ∧ N.name = "outer" ∧ N.top ≤ 14 ∧ 0 < N.root ∧ 0 < N.top ∧ 0 < N.m := by decide
  refine (outerNormOn B i Z K x _ key words.1 words.2 (by simp [(ok _ m).1]) (ok _ m).2 c).bind fun r l ⟨⟨p, ts, d, e⟩, T⟩ => .pure ?_
  rw [List.append_nil]
  refine ⟨⟨p, by simp [e], fun k lt ne => ?_⟩, T.1, fun y k => ⟨⟨_, x.m, rfl, congrArg (·.name) (Inner.bare (Z := Z)), (T.2 y k).1⟩, (T.2 y k).2⟩⟩
  obtain _ | _ | k := k <;> simp [e, Menu.Stream.V.part] at ne ⊢
omit [Booked] in
theorem rule_congr {K : Masks} {a b b' : Spec.Ex} {x : Both} (h : (K.head a).isSome) (s : b.free ⊆ a.free ∧ b'.free ⊆ a.free)
    (e : ∀ e, (K.sums b).val x.W e = (K.sums b').val x.W e) : x.Zero (K.rule (a - b)) ↔ x.Zero (K.rule (a - b')) := by
  have k {b : Spec.Ex} (s : b.free ⊆ a.free) : K.rule (a - b) = K.sums a + K.live a.free (-K.sums b) := if_pos ⟨h, s⟩
  simp only [Both.Zero, k s.1, k s.2, Masks.live, Ex.val_add, Ex.val_mul, val_foldr, Ex.val_neg, e]
include S in
theorem channels_slot : ∀ w ∈ channels, w.name ≠ "slot" := by rw [S.channels]; simp [channelTail, boundedOf, axis]
theorem ints_axes_mono {D E : Dict} (h : D ⊆ E) : D.axes ⊆ E.axes := fun _ m => let ⟨q, a, b⟩ := List.mem_flatMap.1 m; List.mem_flatMap.2 ⟨q, h a, b⟩
theorem bare_named {u s A} [h : Name u s] : Readable.bare (u :: A) = u :: Readable.bare A := congrArg (· :: _) (unmask h.bare.2)
macro "bares" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [Dict.axes, bare_append, bare_named, bare_eq (Names.bare : Bare inGroup),
  bare_eq (Names.bare : Bare coordinate), show Readable.bare [] = [] from rfl, Axles.queries, Axles.keys, intsAxles, Menu.coded, $l,*])
theorem NamedOn.bytes {Z : Zone} {m y i key D} {a : Atom.V} [Inner Z m] [Z.Marks (Menu.coded codeFine)]
    (h : NamedOn y (cellKey i key) (byByte B (Menu.byte codeFine)) (m.tokens ++ Menu.coded codeFine) a) (s : Seats.dict B ⊆ D) :
    Zoned Z y (bytesOn ++ D) a ((held i key (tok B [Ints.two, channel])).val y.W) :=
  h.on (spells_with bytesOn rfl (List.append_subset.2 ⟨List.subset_append_left .., List.subset_append_of_subset_right _ s⟩)) (lights_tokens fun _ u => .inl (by revert u; bares []; tauto))
def intsAt (x : Site.V) (layer kind : String) : Site.V := { x with toAxles := intsAxles, last := none, layer, m := kindView layer "ints" kind }
abbrev weightName (layer key : String) : String := s!"{layer}/{"ints"}/{key}"
abbrev channelOn : Var × Axes := (channel, Readable.bare channels)
abbrev ownedOn : Var × Axes := (Sized.expert, Readable.bare (owner :: intsExperts))
include S in
theorem wide_mask {X : Axes} (e : channels ⊆ X) : ∃ a ∈ X, a.masks ≠ [] := ⟨boundedOf "d0" 16, e (by simp [S.channels]), nofun⟩
instance {p} : (zoneAt layer p).Marks (Menu.coded codeFine) := by unfold Menu.coded; infer_instance
instance {p} : (zoneAt layer p).Marks intsAxles.queries := inferInstanceAs (Zone.Marks _ (boundedOf "query" 16 :: (intsHeads ++ pair :: coordinate)))
theorem Columns.ints {Z : Zone} (kind key) {i} (G : Dict) {D F on} (A) [Inner Z (kindView layer "ints" kind)] [Z.Marks A]
    (b : Booked.on (weightName layer key) ⟨.weight, i, key⟩ (G.map (·.2)) (laidOn (kindView layer "ints" kind) A)) (p : G ⊆ F ++ D ∧ F ⊆ G) (e : Readable.bare A = G.axes)
    (big : ∃ a ∈ A, a.masks ≠ []) (V : (F ++ D).Valid) (q : (Readable.bare on).Perm F.axes) : Columns Z D F on (weightName layer key) ⟨.weight, i, key⟩ (each G.vars) :=
  .site b (spells_each G rfl p.1) (.inl big) V (e ▸ ⟨ints_axes_mono p.1, ints_axes_mono p.2⟩) q
variable [Y : LayerNo layer j] {x : Site.V}
instance {kind} [Switch layer "ints" kind] : Kinded (intsZone layer kind) (intsAt x layer kind).m := inferInstanceAs (Kinded _ (kindView layer "ints" kind))
theorem words_at (k : ∀ y, H y → IntsWording y) (key) (p : key ∈ intsLayer.short ∧ ¬(key.endsWith "_eps" ∨ key.endsWith "_target") ∨
    key ∈ intsLayer.long ∧ (key.endsWith "_eps" ∨ key.endsWith "_target") := by decide +kernel) : WordAt (j + 1) (intsAt x layer "block") key H :=
  (p.elim (fun p => makes_siteShort p.1 rfl p.2) fun p => makes_siteLong p.1 rfl p.2).mono fun _ h y u => h.2 y _ _ ((k y u).intsLayer (layer := layer))
theorem fit_block {σ y} (h : IntsWording y) : Fit' (wholeBy σ (j + 1)) (intsZone layer "block") y (onChannels B) :=
  (fit_intsWhole (B := B) h).mono (by simp +contextual [List.subset_def])
variable (b : BookedAt id layer "ints" (j + 1) (intsWeights layer))
include b
theorem BookedAt.nth (n) (h : n < 13 := by decide) : let q := (intsWeights layer)[n]'h
    Booked.on (weightName layer q.1) ⟨.weight, j + 1, q.1⟩ (q.2.2.1.map Readable.bare) (laidOn (kindView layer "ints" q.2.1) q.2.2.2) := b _ (List.getElem_mem _)
theorem columns_o : Columns (intsZone layer "block") (onChannels B) (intsQueries ++ inOneHead) intsAxles.queries (weightName layer "o") ⟨.weight, j + 1, "o"⟩
    (each [channel, gA, hA, pA, cA]) := .ints "block" "o" (channelOn :: (intsQueries ++ inOneHead)) (channels ++ intsAxles.queries) (b.nth 5)
  (by simp +contextual [List.subset_def]) (by bares []) (wide_mask B (by simp +contextual [Menu.coded, List.subset_def])) (Dict.valid _) (.of_eq (by bares []))
theorem columns_down : Columns (intsZone layer "block") (onChannels B) (denseOn layer) (intsDense layer ++ inGroup) (weightName layer "down") ⟨.weight, j + 1, "down"⟩
    (each [channel, Sized.dense, member]) := .ints "block" "down" (channelOn :: denseOn layer) (channels ++ (intsDense layer ++ inGroup)) (b.nth 8)
  (by simp +contextual [List.subset_def]) (by bares []) (wide_mask B (by simp +contextual [Menu.coded, List.subset_def])) (Dict.valid _) (.of_eq (by bares []))
theorem columns_routed : Columns (intsZone layer "experts") (onChannels B) (ownedOn :: routedOn IntsCut.groups) (owner :: intsExperts ++ (intsRouted ++ inGroup))
    (weightName layer "routed_down") ⟨.weight, j + 1, "routed_down"⟩ (each [Sized.expert, channel, IntsCut.groups, member]) :=
  .ints "experts" "routed_down" (ownedOn :: channelOn :: routedOn IntsCut.groups) (owner :: intsExperts ++ channels ++ (intsRouted ++ inGroup)) (b.nth 12)
    (by simp +contextual [List.subset_def]) (by bares []) (wide_mask B (by simp +contextual [Menu.coded, List.subset_def])) (Dict.valid _) (.of_eq (by bares []))
theorem Does.intsPlain {p r c N' G'} : let i := j + 1; let K := wholeBy A.stored i; let Z := intsZone layer "block"; let N := intsDense layer
    let T := (kindView layer "ints" "block").tokens
    Does (Site.halves.V (intsAt x layer "block") p r c (N ++ inGroup) N' G').1 fun h l => (∀ v ∈ l, v.Inside) ∧
      Tells (fun y => IntsWording y ∧ ∃ a : Atom.V, p = a ∧ NamedOn y (cellKey i "inner/features") (byByte B (Menu.byte codeFine)) (T ++ Menu.coded codeFine) a) l (neuronNames i "")
        (Fires K i "" Sized.dense (tok B [Sized.dense, member]) (Sized.plainSum B i "gate") (Sized.plainSum B i "up")) [K.tab (Sized.plainTable B i)]
        (NamedOn · (cellKey i "h") (Seats.groups B ++ [Readable.bare N, inGroup]) (T ++ (N ++ inGroup)) h) := by
  intro i K Z N T; have := usual_whole A.usual i
  have col {key} b : Columns Z (denseOn layer ++ Seats.dict B) bytesOn (Menu.coded codeFine) _ _ (each [Sized.dense, member, Ints.two, channel]) := .ints (layer := layer) "block" key (i := i) (denseOn layer ++ bytesOn) (intsDense layer ++ inGroup ++ Menu.coded codeFine) b
    (by simp +contextual [List.subset_def]) (by bares []) (wide_mask B (by simp +contextual [Menu.coded, List.subset_def])) (Dict.valid _) (.of_eq (by bares []))
  refine (Does.plainHalf (s := intsAt x layer "block") (K := K) (F := bytesOn) (z := held i "inner/features" (tok B [Ints.two, channel]))
    (Neural.site (E := denseOn layer) (N := intsDense layer ++ inGroup) (Dict.valid _) (by bares []) ⟨_, _, rfl⟩ ⟨List.subset_append_left .., .head _⟩ (by simp) (by simp [Dict.vars, member])) (List.cons_ne_nil _ _)
    (List.forall_mem_cons.2 ⟨col (b.nth 6), List.forall_mem_singleton.2 (col (b.nth 7))⟩) (by freed [Dict.vars, List.map])).mono fun h l ⟨p, t⟩ => ⟨p.1, t.mono ?_ .rfl (fun _ _ => .rfl) fun _ => id⟩
  rintro y ⟨w, a, rfl, n⟩
  exact ⟨⟨(fit_intsWhole (B := B) w).mono (by simp +contextual [List.subset_def]), (w.intsLayer (layer := layer)).curves ⟨_, by repeat constructor, by simp⟩ ⟨_, by repeat constructor, by simp⟩⟩,
    n.bytes B (List.subset_append_right ..)⟩
theorem Does.intsRouted {p r c N} : let i := j + 1; let K := expertMasks i; let Z := intsZone layer "experts"; let T := (kindView layer "ints" "experts").tokens
    let on key := held i key (tok B [Sized.group, member])
    Does (Site.halves.V (intsAt x layer "block") p r c N (intsRouted ++ inGroup) intsRouted).2 fun h l => (∀ v ∈ l, v.Inside) ∧
      Tells (fun y => (IntsWording y ∧ Chosen B i Z c y) ∧ ∃ a : Atom.V, r = a ∧ NamedOn y (cellKey i "routed/features") (byByte B (Menu.byte codeFine)) (T ++ Menu.coded codeFine) a) l
        (cellKey i "routed_gate_sums" :: neuronNames i "routed_") (fun y => y.Zero (K.rule (on "routed_gate_sums" - Sized.routedSum B i "routed_gate")) ∧
          Fires K i "routed_" Sized.group (tok B [Sized.group, member]) (1 * on "routed_gate_sums") (Sized.routedSum B i "routed_up") y) [K.tab (Sized.routedTable B i)]
        (NamedOn · (cellKey i "routed_h") (Seats.groups B ++ [Readable.bare Direct.intsRouted, inGroup]) (T ++ (Direct.intsRouted ++ inGroup)) h) := by
  intro i K Z T on
  have col {key} b : Columns Z (routedOn Sized.group ++ Seats.dict B) (ownedOn :: bytesOn) (owner :: intsExperts ++ Menu.coded codeFine) _ _ (each [Sized.expert, Sized.group, member, Ints.two, channel]) :=
    .ints (layer := layer) "experts" key (i := i) (ownedOn :: routedOn Sized.group ++ bytesOn) (owner :: intsExperts ++ (Direct.intsRouted ++ inGroup) ++ Menu.coded codeFine) b
      (by simp +contextual [List.subset_def]) (by bares []) (wide_mask B (by simp +contextual [Menu.coded, List.subset_def])) (Dict.valid _) (.of_eq (by bares []))
  refine (Does.routedHalf (s := intsAt x layer "block") (K := K) (z := held i "routed/features" (tok B [Ints.two, channel])) (χ := Sized.live * (Sized.choice B i).plane 50)
    (Neural.site (m := kindView layer "ints" "experts") (E := routedOn Sized.group) (N := Direct.intsRouted ++ inGroup) (Dict.valid _) (by bares []) ⟨_, _, rfl⟩
      ⟨List.subset_append_left .., .head _⟩ (by simp) (by simp [Dict.vars, member]))
    (List.forall_mem_cons.2 ⟨col (b.nth 10), List.forall_mem_singleton.2 (col (b.nth 11))⟩) (by freed [Dict.vars, List.map, Sized.live, Sized.choice])
    (by free_simp [Sized.live, Sized.choice, Dict.vars, List.map, Free.token]; simp [Batch.card, Batch.slot, Batch.span, Spec.pos, Sized.expert, Ints.two, channel])
    (Usual.stored _ _ (by decide +kernel))).mono fun h l ⟨p, t⟩ => ⟨p.1, t.mono ?_ .rfl (fun y _ => ?_) fun _ => id⟩
  · rintro y ⟨⟨w, c⟩, a, rfl, n⟩
    exact ⟨⟨⟨fit_intsExperts w, (w.intsLayer (layer := layer)).curves ⟨_, by repeat constructor, by simp⟩ ⟨_, by repeat constructor, by simp⟩⟩, n.bytes B (List.subset_append_right ..)⟩,
      c.chooses w (List.subset_append_right ..) rfl⟩
  refine and_congr (rule_congr rfl ⟨?_, ?_⟩ fun e => ?_) (and_congr_left' (rule_congr rfl ⟨?_, ?_⟩ fun e => ?_))
  all_goals first
    | (simp only [Sized.routedSum, Sized.picked, Masks.sums_sum, Masks.sums_mul, Ex.val_sum, Masks.val_masked (a := _ * _), Ex.val_mul, mul_assoc]; rfl)
    | freed [on, Dict.vars, List.map, Sized.live, Sized.choice, Sized.routedSum, Sized.picked]
def bytesRule (B : Batch) (i : ℕ) : Spec.Ex := held i "inner/features" (tok B [Ints.two, channel]) -
  (Sized.switch i "plain" * Sized.coded B i "inner" 32 + Sized.switch i "experts" * Sized.coded B i "routed/inner" 32)
theorem Does.intsInner (k : ∀ y, H y → IntsWording y ∧ Based Sized.numbers y.W) {V : Atom.V} : let i := j + 1; let K := wholeBy A.stored i; let K' := expertMasks i
    let T kind := (kindView layer "ints" kind).tokens; let plain := Sized.inner.inner B i none
    Does (Site.innerNorm.V (intsAt x layer "block") V Llama.inner 8 Integer.choose.V) fun r l => ∃ u w : Atom.V, ((∀ v ∈ l, v.Inside) ∧ r.1 = u ∧ r.2.1 = w) ∧
      Tells (fun y => H y ∧ NamedOn y (cellKey i "middle") (byChannel B) (T "block" ++ channels) V) l (innerKeys'.map (cellKey i) ++ [cellKey i "choice"])
        (fun y => (Dimmed K y (Sized.inner.words B i "middle" 0) ∧ y.Zero (K.rule (bytesRule B i))) ∧ Dimmed (plainMasks i) y plain.own ∧ Dimmed K' y (Sized.routedInner B i).own ∧
          Dimmed K' y (Sized.router B i) ∧ y.Zero (Sized.chosenPlanes B i - Sized.chosenPlanes B i * Sized.live)) [(plainMasks i).tab plain, K'.tab (Sized.routedInner B i)] fun y =>
        NamedOn y (cellKey i "inner/features") (byByte B (Menu.byte codeFine)) (T "block" ++ Menu.coded codeFine) u ∧
        NamedOn y (cellKey i "routed/features") (byByte B (Menu.byte codeFine)) (T "experts" ++ Menu.coded codeFine) w ∧ Chosen B i (intsZone layer "experts") r.2.2 y := by
  intro i K K' T plain; have := usual_whole A.usual i; let Z := intsZone layer "block"
  have branch (kind) [Switch layer "ints" kind] (L) [Usual L] (up : Up layer "ints" kind → Up layer "ints" "block") :
      InnerBranch Z (intsAt x layer "block") kind (intsAt x layer kind) (intsZone layer kind) L :=
    ⟨makes_kind, ⟨_, rfl⟩, inferInstance, inferInstance, inferInstance, up, fun _ _ => rfl⟩
  have two := (Orderly.two (layer := layer) (family := "ints") (whole := "block") (a := "plain") (b := "experts")).1.2
  let logits := Spec.Ex.sum channel ((fullWidth Llama.inner).innerX B i * Ints.weight i "router" (each [Sized.expert, channel])); let best := (sigmoidTo 8).argument (Llama.shares B i)
  have router : (intsZone layer "experts").Marks (laidOn (kindView layer "ints" "experts") (Menu.share :: intsExperts ++ channels)) := marks_laidOn (.inl (wide_mask B (by simp +contextual [List.subset_def])))
  refine (innerNormOn B i Z K (intsAt x layer "block") (H := H) Llama.inner 8 (branch "plain" (plainMasks i) fun u => two (.inl u)) (branch "experts" K' fun u => two (.inr u))
    (words_at (fun y u => (k y u).1) _) nofun (by decide) (e := Sized.expert) (E := Readable.bare (Menu.share :: intsExperts)) (Dict.valid _)
    (A := laidOn (kindView layer "ints" "experts") (Menu.share :: intsExperts ++ channels)) ⟨b.nth 9, router.sized.2, Zone.lights fun _ u => .inl (by rw [bare_laidOn] at u; revert u; bares []; tauto)⟩
    fun _ _ => Does.choose (i := i) (K := K') (a := logits) (b := best) rfl (intsAt x layer "experts") rfl
      ⟨by freed [logits, Ints.Norm.innerX, show (fullWidth Llama.inner).channel = channel from rfl], by freed [best, Ints.Placed.argument, Ints.Placed.overOf, Ints.Placed.underOf, Llama.shares],
        by simp [best, Ints.Placed.argument, Ints.Placed.overOf, Ints.Placed.underOf]⟩ fun y u => ⟨k y u, fun e _ => (k y u).1.intsSwitch (by simp) e⟩).mono
    fun r l ⟨u, w, p, t⟩ => ⟨u, w, ⟨p.1, p.2.2⟩, t.mono (fun y q => have w := (k y q.1).1; ⟨q.1, nofun, ⟨fit_block B w, fit_plain w, (fit_intsExperts w).mono (by simp +contextual [List.subset_def])⟩, q.2⟩)
      .rfl (fun y _ => and_congr_right' (and_congr_right' (and_assoc.trans (and_congr_right' (and_assoc.symm.trans (and_congr_left' ?_)))))) fun _ => id⟩
  simp only [masked_iff, choosing, Sized.router, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, ⟨d, e, f⟩, g⟩ => ⟨⟨d, e, f, a, b⟩, c, g⟩, fun ⟨⟨d, e, f, a, b⟩, c, g⟩ => ⟨⟨⟨a, b⟩, c⟩, ⟨d, e, f⟩, g⟩⟩
omit b in
theorem Tells.as {l names names' R R' tabs post} (h : Tells H l names R tabs post) (p : names.Perm names') (r : ∀ y, R y ↔ R' y) : Tells H l names' R' tabs post :=
  h.mono (fun _ => id) p (fun y _ => r y) fun _ => id
omit b in
theorem Tells.given {K l names R tabs tabs' post} (h : Tells K l names R tabs' post) (s : ∀ y, H y → K y) (u : tabs' ⊆ tabs) : Tells H l names R tabs post :=
  h.mono s .rfl (fun _ _ => .rfl) u
omit b in
theorem ints_tabs : let i := j + 1; let K := wholeBy A.stored i; let K' := expertMasks i; (A.kinds B i).tabs = K.tab ((fullWidth (Llama.outer 2)).rest B i "end") ::
    ((A.tabs i).map K.tab ++ [K.tab (Sized.plainTable B i)]) ++ (Kinds.tabs (A.more i) ++
      [(plainMasks i).tab (Sized.inner.inner B i none), K'.tab (Sized.routedInner B i), K'.tab (Sized.routedTable B i)]) := by
  simp only [HeadRules.kinds, Kinds.tabs, IntsCut.tablesBy, if_neg j.succ_ne_zero, List.flatMap_cons, List.flatMap_append, List.map_cons, List.map_append]; rfl
omit b in
theorem ints_rules {y : Both} : let i := j + 1; let K := wholeBy A.stored i; let K' := expertMasks i; let on key := held i key (tok B [Sized.group, member])
    (A.own i).known (keptHeads B i) y ∧ True ∧ y.Zero (K.rule (held i "middle" (tok B [channel]) - middleOf' B i)) ∧
    ((Dimmed K y (Sized.inner.words B i "middle" 0) ∧ y.Zero (K.rule (bytesRule B i))) ∧ Dimmed (plainMasks i) y (Sized.inner.inner B i none).own ∧
      Dimmed K' y (Sized.routedInner B i).own ∧ Dimmed K' y (Sized.router B i) ∧ y.Zero (Sized.chosenPlanes B i - Sized.chosenPlanes B i * Sized.live)) ∧
    Fires K i "" Sized.dense (tok B [Sized.dense, member]) (Sized.plainSum B i "gate") (Sized.plainSum B i "up") y ∧ True ∧
    (y.Zero (K'.rule (on "routed_gate_sums" - Sized.routedSum B i "routed_gate")) ∧
      Fires K' i "routed_" Sized.group (tok B [Sized.group, member]) (1 * on "routed_gate_sums") (Sized.routedSum B i "routed_up") y) ∧ True ∧
    y.Zero (K.rule (held i "end" (tok B [channel]) - endOf B i)) ∧ Dimmed K y (closingOf B i (fullWidth (Llama.outer 2)) "end") ↔ (A.kinds B i).known (IntsCut.promised B i) y := by
  have zero (K l) : Dimmed K y { zero := l } ↔ ∀ z ∈ l, y.Zero (K.rule z) := by simp [masked_iff]
  simp only [Kinds.known, HeadRules.kinds, HeadRules.own, keptHeads, IntsCut.layerBy, IntsCut.halves, IntsCut.promised, IntsCut.block, Sized.routing, Sized.routed, Sized.promisedWhole, Sized.promisedPart,
    if_neg j.succ_ne_zero, masked_all, zero, Fires, String.reduceAppend, List.forall_mem_cons, List.forall_mem_append, List.take, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, imp_and]
  simp only [Rules.all, List.flatMap_cons, List.flatMap_nil, List.forall_mem_cons, List.nil_append, List.cons_append, List.append_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true, imp_and]
  exact ⟨fun ⟨⟨⟨a1, a2⟩, q, k⟩, mid, ⟨⟨w, f⟩, p, ri, ro, ch⟩, ⟨u, pt, h⟩, ⟨g, ru, rt, rh⟩, e, c⟩ => ⟨⟨⟨c, a1, w, pt, mid, f, u, e⟩, a2, p, ri, rt, ro, g, ru⟩, ch, q, k, h, rh⟩,
    fun ⟨⟨⟨c, a1, w, pt, mid, f, u, e⟩, a2, p, ri, rt, ro, g, ru⟩, ch, q, k, h, rh⟩ => ⟨⟨⟨a1, a2⟩, q, k⟩, mid, ⟨⟨w, f⟩, p, ri, ro, ch⟩, ⟨u, pt, h⟩, ⟨g, ru, rt, rh⟩, e, c⟩⟩
theorem Does.intsBlock {old into} (s : IntsSite B L C x) (a : IntsHeaded B L C heads A H) (k : ∀ y, H y → IntsWording y ∧ Based Sized.numbers y.W) (c : Coded into.table tokens) :
    Writes B (intsShown B A) 0 (j + 1) (fun y => H y ∧ old.Core B j y ∧ intsOwn B j (old.part 0) y) into (Integer.block.V heads (blockOf x layer) old into) := by
  have heads := a x layer j s b
  rw [show blockOf x layer = intsAt x layer "block" by rw [intsAt, ← s.axles, ← s.last]; rfl] at heads ⊢
  let Z := intsZone layer "block"; let i := j + 1; let K := wholeBy A.stored i; let T := (kindView layer "ints" "block").tokens
  have := usual_whole A.usual i; have word := @words_at _ _ _ _ _ _ _ H layer j _ x fun y u => (k y u).1
  have fits : Sized (intsDense layer) ∧ Sized Direct.intsRouted := ⟨(Zone.Marks.sized (Z := Z)).1, (Zone.Marks.sized (Z := Z)).1⟩
  unfold Writes Integer.block.V
  refine .made makes_intsDense ?_; rintro _ rfl; refine .made makes_intsRouted ?_; rintro _ rfl
  refine .made (makes_own' (Z := Z)) fun u hu => (heads u).bind fun o l1 ⟨I1, T1⟩ => .made (makes_own' (Z := Z)) fun c' hc => .made (makes_own' (Z := Z)) fun X hX =>
    .made (word "weight") fun w hw => .assoc <| .one (.columns (columns_o (layer := layer) B b)) fun Wo To => .pure_bind <|
    .one (.siteStore Z _ (cellKey i "middle") (byChannel B)) fun V hV => (intsInner B (A := A) b k).bind ?_
  rintro ⟨_, _, ch⟩ l2 ⟨p, r, ⟨I2, rfl, rfl⟩, T2⟩
  refine .made (word "keep") fun kp hk => .made (makes_siteWords fits.1 (by decide +kernel)) ?_
  rintro _ ⟨n, rfl, hn⟩
  refine (intsPlain B (A := A) b).bind fun h l3 ⟨I3, T3⟩ => .assoc <| .one (.columns (columns_down (layer := layer) B b)) fun Wd Td => .pure_bind <| .made (makes_siteWords fits.2 (by decide +kernel)) ?_
  rintro _ ⟨n', rfl, hn'⟩
  refine (Does.intsRouted B b).bind fun h' l4 ⟨I4, T4⟩ => .assoc <| .one (.columns (columns_routed (layer := layer) B b)) fun Wr Tr => .pure_bind <|
    .one (.siteStore Z _ (cellKey i "end") (byChannel B)) fun U hU =>
    (intsLeave B Z K _ i 2 "end" (by simp) ⟨word _, word _⟩ c).mono fun s l5 ⟨⟨I5, but⟩, T5⟩ => ⟨⟨?_, but⟩, ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons]; exact ⟨I1, trivial, trivial, I2, I3, trivial, I4, trivial, trivial, I5⟩
  have tabs : (intsShown B A).tabs (j + 1) = _ := ints_tabs B
  have U' : (onChannels B).Valid := Dict.valid _; have sp : Z.Spans (onChannels B) (T ++ channels) := spans_kind [(channel, _)] (by simp [Dict.axes]) .rfl
  have laid {y a} (h : Stores y (T ++ channels) a) : Covers (byChannel B) _ := h.laid Z (by simp)
  have kept (key) (p : key ∈ stores) {z : Spec.Ex} (q : z.free ⊆ varsOf (tok B [channel])) :=
    And.intro (Usual.stored (K := K) i key p) (And.intro (Usual.exact (B := B) K [(channel, Readable.bare channels)]) q)
  have mine {y n g C} {a b : Atom.V} {E : Dict} [Z.Marks C] (h : NamedOn y n g (tokens ++ C) a) (s : Stores b (T ++ C) a) {ixs} (p : Spells (E ++ Seats.dict B) ixs g)
      (q : Readable.bare C ⊆ (E ++ Seats.dict B).axes) : Zoned Z y (E ++ Seats.dict B) b ((Spec.Ex.leaf n ixs).val y.W) := (h.eqs p).stores s (lights_tokens fun _ m => .inl (q m))
  rw [tabs]
  change Tells _ _ (intsNames A i) ((A.kinds B i).known (IntsCut.promised B i)) _ fun y => intsOwn B i (s.part 0) y ∧ Capped B into s 0 (K.switch * (fullWidth (Llama.outer 2)).capped B i) y
  refine Tells.as (T1.append (fun y p => ⟨p.1.1, ?_⟩) (by simp +contextual [HeadRules.own, Kinds.tabs, List.subset_def, or_imp]) <| (To _ _).append (fun _ => id) (fun _ => id) <|
    .keptK U' (middleOf' B i) (spells_channels B) hV (laid hV) sp (kept _ (by decide +kernel) ?_) (fun y p => ⟨fit_block B (k y p.1.1.1.1).1, ?_⟩) <|
    T2.append (fun y p => ⟨p.1.1.1.1.1, p.2⟩) (by simp [i]) <| T3.append (fun y p => ⟨(k y p.1.1.1.1.1.1).1, _, rfl, p.2.1⟩) (by simp [i]) <|
    (Td _ _).append (fun _ => id) (fun _ => id) <| T4.append (fun y p => ⟨⟨(k y p.1.1.1.1.1.1.1.1).1, p.1.1.2.2.2⟩, _, rfl, p.1.1.2.2.1⟩) (by simp [i]) <|
    (Tr _ _).append (fun _ => id) (fun _ => id) <|
    .keptK U' (endOf B i) (spells_channels B) hU (laid hU) sp (kept _ (by decide +kernel) ?_) (fun y p => have q := p.1.1.1.1.1.1.1.1.1.1; have w := (k y q).1
      ⟨fit_block B w, .ending w (hk y q) p.1.1.1.1.1.2 hn hn' p.1.1.1.2 p.1.2 p.1.1.2 p.2 p.1.1.1.1.2.2.2⟩) <|
    T5.given (fun y p => have q := p.1.1.1.1.1.1.1.1.1; ⟨⟨q.1.1, fit_block B (k y q.1.1).1, .named B i Z _ p.2⟩, q.2⟩) (by simp [i, K])) ?_ fun y => ints_rules B
  · exact mine (E := [(_, _), (_, _)]) p.1.2.1.features (hu _ _ p.1.2.1.features.bounded p.1.2.1.features.fair (.inl rfl) (List.forall_mem_cons.2 ⟨by decide, channels_slot B⟩))
      (spells_with [(_, _), (_, _)] rfl fun _ => id) (by bares []; exact .inl rfl)
  · freed [middleOf', awake, Sized.switch]
  · obtain ⟨⟨⟨⟨q, core, a, m', e, slot, hn⟩, -⟩, ho⟩, hW⟩ := p
    cases e
    exact (Zoned.intsMiddle (k y q).1 ((hn.eqs (spells_tokens B)).stores (hc _ _ hn.bounded hn.fair (.inr ⟨_, rfl, slot⟩) nofun) (lights_tokens nofun))
      (mine (E := [(_, _)]) core.value (hX _ _ core.value.bounded core.value.fair (.inl rfl) (channels_slot B)) (spells_channels B) (by bares [])) (hw y q) ho hW).1
  · freed [endOf, Sized.switch, Sized.down, Sized.picked, IntsCut.overGroups, Sized.live, Sized.choice]
  · exact .of_eq (by simp [intsNames, intsTail, neuronNames, i])
omit b Y
/-- **The family ints**, given its heads. -/
theorem makes_intsFamily {G byte} (deep : layers = KL.Menu.layers) (c : Commons B L C) (seats : KL.Menu.seats B) (a : IntsHeaded B L C heads A H)
    (b : ∀ i < layers, BookedAt id s!"layer{i}" "ints" (i + 1) (intsWeights s!"layer{i}")) (k : ∀ y, H y → IntsWording y ∧ Based Sized.numbers y.W)
    (g : Integral G false ∧ G.name = "ints") (U : Dict.Valid ((KL.Menu.byte, Readable.bare [byte]) :: onChannels B)) (s : Sized (byte :: channels)) :
    Makes (Integer.family.V heads C) fun F => Forms B F G H byte ∧ Blocks B F (intsShown B A) 0 H embedded := by
  refine makes_intsAxles.bind fun _ e => ?_
  subst e
  refine (makes_site c seats Names.bare).bind fun x ⟨p, a1, a2, a3, a4, a5⟩ => .pure ?_
  have : Kinded (intsZone "start" "family") x.m := a5 ▸ inferInstanceAs (Kinded _ (kindView "start" "ints" "family"))
  refine ⟨integral_forms B x (a3 ▸ g.1) U s (fun _ _ => by rw [Lasts, a3]; nofun) ⟨rfl, rfl⟩ fun y u => .on (Z := intsZone "start" "family") fun e _ => ?_, fun y into C _ => ?_, fun i lt old into _ C _ => ?_⟩
  · refine .trans ?_ ((k y u).1.owner (family := "ints") (by simp) e); simp [KL.Menu.Family.switch, KL.Menu.Family.key, g.2]
  · have := usual_whole A.usual 0; let Z := intsZone "start" "family"
    have word (key) (p : key ∈ intsStart.short ∧ ¬(key.endsWith "_eps" ∨ key.endsWith "_target") ∨ key ∈ intsStart.long ∧ (key.endsWith "_eps" ∨ key.endsWith "_target")) : WordAt 0 x key H :=
      (p.elim (fun p => makes_siteShort p.1 (a1 ▸ rfl) p.2) fun p => makes_siteLong p.1 (a1 ▸ rfl) p.2).mono fun _ h y u => h.2 y _ _ (a4 ▸ (k y u).1.intsStart)
    refine .made (makes_own' (Z := Z)) fun u hu => (Does.intsLeave B Z (wholeBy A.stored 0) x 0 0 "embedded" (by simp) ⟨word _ (by decide +kernel), word _ (by decide +kernel)⟩ C).mono
      fun s l ⟨q, T⟩ => ⟨q, T.mono (fun w ⟨⟨h, n⟩, o⟩ => ⟨⟨h, fit_start (k w h).1, ?_⟩, o⟩) .rfl (fun w _ => ?_) fun _ => id⟩
    · have st := hu _ _ n.bounded n.fair (.inl rfl) (channels_slot B)
      exact ⟨(n.eqs (spells_channels B)).stores st (lights_channels Z x.m (.head _)), (Off.stores st n.fair).dark fun _ m => .inl (bare_append ▸ List.mem_append_right _ m)⟩
    · simp only [Kinds.known, HeadRules.kinds, IntsCut.layerBy, IntsCut.promised, if_true, masked_all, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; rfl
  · have : LayerNo s!"layer{i}" i := ⟨rfl, deep ▸ lt⟩
    refine .made makes_kind fun z e => ?_
    obtain rfl : z = blockOf x s!"layer{i}" := by rw [e, blockOf, ← show x.toAxles.family = "ints" by rw [a1]; rfl]
    exact Does.intsBlock B L (b i lt) ⟨p, a1, a2, a3⟩ a k C
end Readable.Direct
