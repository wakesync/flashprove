-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums and rules of a block of the family wide. -/
import Direct.MenuWideNorms
import Direct.MenuWideRanks
import Direct.MenuWidePublic
import Direct.MenuIntsParts
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Readable.Direct.Broader
open KL KL.Spec KL.Ints Model Readable.Menu Nemotron Function KL.Broad
open KL.Menu (Depth)
open Llama (pA cA member)
attribute [local instance] KL.Broad.aimed
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (L : Starts)
/-- The carry of stream i. -/
def carried (i : ℕ) (p : Atom.V ⊕ Tensor.V) (y : Both) : Prop :=
  ∃ a, ∃ m : Menu.View, p = .inl a ∧ m.slot.name = "slot" ∧ NamedOn y (nm i "carry") (Seats.groups B) (m.tokens ++ []) a
def bodyKeys : List String := (layerKeys.erase "gate_sums").drop 4
/-- All rules of layer j but those of the last norm, and the first of each further norm. -/
def Body (j : ℕ) (x : Both) : Prop := letI := KL.Sized.folded B
  ((∀ R ∈ [(queryTable B j).own, (keyTable B j).own, project B j, attention B j KL.Broad.H [pA, cA] KL.Broad.Q (scoreOf B j), inner.words B j "middle" 0,
      (plainTable B j).own, block B j], Dimmed (furtherK j "block") x R) ∧ Dimmed (startK (switch j "plain")) x (inner.inner B j none).own ∧
    Dimmed (partK j) x (routing B j) ∧ ∀ k ∈ normedKinds, let R := further B j k; Dimmed (furtherK j k) x { R with zero := R.zero.tail }) ∧
  (x.honest → ∀ q ∈ (widePromised B j).within, x.Within q)
abbrev bytesBy : Dict := [(Ints.two, [Menu.byte codeFine]), (KL.Menu.channel, Readable.bare channels)]
abbrev denseBy (layer : String) : Dict := [(dense, Readable.bare (wideDense layer)), (member, inGroup)]
abbrev grouped : Axes := [boundedOf "wide_group" 64]
abbrev routedBy (u v : Var) : Dict := [(u, ranks'), (v, Readable.bare grouped), (member, inGroup)]
abbrev asked : Dict := wideAsks ++ inOneHead
instance {layer} : Stands dense (Readable.bare (wideDense layer)) 16 := stands
instance : Stands KL.Sized.group (Readable.bare grouped) 16 := stands
instance : Stands groups (Readable.bare grouped) 179 := stands
variable {B L} {layer : String} {i : ℕ} [Y : LayerNo layer i] {y : Site.V} {H : Known} {x : Both}
include S Y
section
variable (h : WideWording x) {γ p D} (f : Fit' (wholeK (i + 1) γ) (zoneAt layer p) x D)
include h f
theorem fit_asked : Fit' (wholeK (i + 1) γ) (zoneAt layer p) x (asked ++ D) := (((f.plain cA coordinate).plain pA [pair]).plain _ _).cons (.masked h.gate_wideQueries)
theorem fit_dense : Fit' (wholeK (i + 1) γ) (zoneAt layer p) x (denseBy layer ++ D) := (f.plain member inGroup).cons (.masked h.gate_wideDense)
end
theorem fit_routed (h : WideWording x) : Fit' (partK (i + 1)) (zone layer "experts") x (bytesBy ++ (routedBy chosen KL.Sized.group ++ Seats.dict B)) :=
  (((((fit_part h .rfl).plain member inGroup).cons (.masked h.gate_wideGroup)).cons (.masked (h.gate_chosen (layer := layer)))).cons (.masked h.gate_wide)).plain _ _
theorem val_before (h : WideWording x) (up : Up layer "wide" "block") (e) : (awake i).val x.W e = 1 := by
  have o := O.lead i Y.lt ("wide", "block") (by simp) (Y.name ▸ up)
  obtain _ | k := i; · exact (h.owner (family := "wide") (by simp) e).trans (if_pos o.1)
  have : LayerNo s!"layer{k}" k := ⟨rfl, Nat.lt_of_succ_lt Y.lt⟩
  exact (val_switch h (.head _) e).trans (if_pos (o.2 k k.lt_succ_self))
theorem part_of {kind} (m : kind ∈ ["plain", "experts"]) (u : Up layer "wide" kind) : Up layer "wide" "block" :=
  (O.two (a := "plain") (b := "experts")).1.2 (by simp at m; rcases m with rfl | rfl <;> simp [u])
/-- A matrix of the kind, whose index groups are those of G. -/
theorem columns (b : BookedAt id layer "wide" (i + 1) (wideWeights layer)) {key kind g A} (m : (key, kind, g, A) ∈ wideWeights layer) {Z : Zone}
    [Inner Z (kindView layer "wide" kind)] [Z.Marks A] {D F : Dict} {C} (G : Dict) (e : g.map Readable.bare = G.map (·.2)) (s : G ⊆ F ++ D) (V : (F ++ D).Valid)
    (p : (Readable.bare A).Perm G.axes) (q : (Readable.bare C).Perm F.axes) (u : F ⊆ G) (big : ∃ a ∈ A, a.masks ≠ []) :
    Columns Z D F C s!"{layer}/{"wide"}/{key}" ⟨.weight, i + 1, key⟩ (each G.vars) :=
  have sub {F G : Dict} (h : F ⊆ G) : F.axes ⊆ G.axes := fun _ k => let ⟨q, a, b⟩ := List.mem_flatMap.1 k; List.mem_flatMap.2 ⟨q, h a, b⟩
  .site (b _ m) (e ▸ spells_each G rfl s) (.inl big) V ⟨fun _ k => sub s (p.subset k), fun _ k => p.symm.subset (sub u k)⟩ q
/-- For the sums over ranks, experts and groups in the block's rule. -/
def amongK (j : ℕ) : Masks := ⟨[(rank, star j "mask/wide/chosen*"), (every, star 0 "mask/wide_expert*"), (groups, star 0 "mask/wide_group*")], switch j "experts", kept⟩
abbrev downBy : Dict := [(every, dealt owner), (groups, Readable.bare grouped), (member, inGroup)]
abbrev routedAxes (layer : String) : Axes := wideChosen layer :: boundedOf "wide_group" 64 :: inGroup
omit S Y in
theorem val_routed (j W e) : ((amongK j).sums ((held j "given" (tok B [rank]) * picks B j rank every * (weight j "words/routed_loudness" (each [groups]) *
    held j "routed_h" (tok B [rank, groups, member])) * weight j "routed_down" (each [every, KL.Menu.channel, groups, member])).sums [rank, every, groups, member])).val W e =
    (KL.Broad.routedOf B j).val W e := by
  have off (z : Spec.Ex) (v) (h : v ∉ z.free) e a : z.val W (update e v a) = z.val W e := Ex.val_free _ fun u m => update_of_ne (ne_of_mem_of_not_mem m h) ..
  have n (v : Var) (h : v.name ∈ [178, 179, 17]) : v ∉ (held j "given" (tok B [rank])).free ∧ (v ≠ every → v ∉ (picks B j rank every).free) := by
    free_simp [picks, KL.Wide.hot, Free.token]; obtain ⟨_, _⟩ := v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [Batch.card, Batch.slot, Batch.span, Spec.pos, vars_eq]
  have m₁ a : (amongK j).masked rank a = weight j "mask/wide/chosen*" (each [rank]) * a := rfl
  have m₂ a : (amongK j).masked every a = weight 0 "mask/wide_expert*" (each [every]) * a := rfl
  have m₃ a : (amongK j).masked groups a = weight 0 "mask/wide_group*" (each [groups]) * a := rfl
  have m₄ a : (amongK j).masked member a = a := rfl
  simp only [KL.Broad.routedOf, KL.Broad.among, Ex.sums_cons, Ex.sums_nil, Masks.sums_sum, Masks.sums_mul, Masks.sums_held, Masks.sums_weight, picks, Masks.sums_plane, m₁, m₂, m₃, m₄,
    Ex.val_sum, Ex.val_mul, Finset.mul_sum, String.reduceAppend]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  have p := fun v h u => off _ v ((n v h).2 u); simp only [picks] at p
  rw [off _ _ (n member (by simp)).1, off _ _ (n groups (by simp)).1, off _ _ (n every (by simp)).1, p member (by simp) (by decide), p groups (by simp) (by decide)]
  show _ = _ * (_ * (_ * (_ * (_ * (_ * _ * (weight j "routed_down" (each [every, KL.Menu.channel, groups, member])).val W _))))); ring
theorem Eqs.routed (h : WideWording x) (near : Depth.far = false) {r : Tensor.V × Atom.V} {n a : Atom.V} {w : Tensor.V} (c : Ranked B layer (i + 1) r x) :
    let Z := zone layer "experts"; let y := Tensor.summed.V (r.2 * r.1 * (n * a) * w) (owner :: [ex] ++ routedAxes layer)
    ShowsOn n grouped (fun η => Readable.wordOf s!"{layer}/{"wide"}/{"routed_loudness"}" (index (Readable.bare grouped) η)) →
    NamedOn x (nm (i + 1) "routed_h") (Seats.groups B ++ [ranks', Readable.bare grouped, inGroup]) ((kindView layer "wide" "experts").tokens ++ routedAxes layer) a →
    Zoned Z x (downBy ++ Direct.onChannels B) w ((weight (i + 1) "routed_down" (each [every, KL.Menu.channel, groups, member])).val x.W) ∧ Dark Z x w downBy.axes →
    Eqs (zone layer "block") x (Direct.onChannels B) y ((switch (i + 1) "experts" * KL.Broad.routedOf B (i + 1)).val x.W) ∧ card ∈ y.axes := by
  intro Z y hn ha hw
  let F : Dict := (rank, ranks') :: downBy; let D := F ++ Direct.onChannels B; have seats : Seats.dict B ⊆ D := fun _ m => List.mem_append_right _ (.tail _ m)
  have V : D.Valid := Dict.valid _
  have s := c.shares.on (Z := Z) (D := D) (spells_with [(rank, ranks')] rfl (List.cons_subset_cons _ fun _ m => List.mem_append_right _ (.tail _ m)))
    (lights_tokens fun _ m => .inl (List.mem_append_left _ m))
  have p := (c.picked rank every (Dict.valid _)).mono (E := D) (List.cons_subset.2 ⟨.tail _ (.head _), List.cons_subset.2 ⟨.head _, seats⟩⟩)
  have l := Zoned.told (Z := Z) (D := D) hn ((h.wideLayer (layer := layer) near).arrays ([64], _) (by repeat constructor) "routed_loudness" (by simp))
    (spells_each [(groups, Readable.bare grouped)] rfl (List.cons_subset.2 ⟨.tail _ (.tail _ (.head _)), nofun⟩)) ⟨rfl, fun _ _ => rfl⟩
    (Zone.lights fun _ m => .inl (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m))))
  have perm : (Readable.bare (owner :: [ex] ++ routedAxes layer)).Perm F.axes :=
    show (owner :: axis "wide_expert" 32 :: Menu.Broad.rank :: axis "wide_group" 64 :: Readable.bare inGroup).Perm
      (Menu.Broad.rank :: axis "wide_expert" 32 :: owner :: axis "wide_group" 64 :: (inGroup ++ [])) by
      rw [bare_eq (Names.bare : Bare inGroup), List.append_nil]; exact (List.Perm.swap ..).trans ((List.Perm.cons _ (.swap ..)).trans (.swap ..))
  have u := ha.on (Z := Z) (D := D) (spells_with (routedBy rank groups) rfl (List.append_subset.2 ⟨by simp [D, F], seats⟩)) (lights_tokens fun _ m => .inl (by
    rw [Dict.axes, List.flatMap_append]; exact List.mem_append_left _ (perm.subset (.tail _ (.tail _ m)))))
  have w' := hw.1.mono (E := D) (List.subset_cons_self ..)
  have all := ((s.mul p).mul (l.mul u)).mul w'
  have off : Off x (r.2 * r.1 * (n * a) * w) fun _ => ¬Z.up := .left (.left (.left (c.shares.off.shut (Z := Z) ((Kinded.switched (m := kindView layer "wide" "experts")).mono (by simp [Menu.View.tokens]))) p.fair) (l.mul u).fair) w'.fair
  have fit : Fit' (amongK (i + 1)) Z x F := (((Fit'.plain ⟨fun e _ => val_switch h (kind := "experts") (by simp) e, fun _ m => absurd m List.not_mem_nil⟩ member inGroup).cons
    (.masked h.gate_wideGroup)).cons (.masked (h.gate_wideOwner (B := B)))).cons (.masked (h.gate_chosen (layer := layer)))
  have dark : Dark Z x (r.2 * r.1 * (n * a) * w) F.axes := .append (.left (.left (.left (c.shares.off.dark fun _ m => .inl (bare_append ▸ List.mem_append_right _ m)) p.fair)
    (l.mul u).fair) w'.fair) (.right ((s.mul p).mul (l.mul u)).fair hw.2)
  have U := V.sub (List.sublist_append_left F _); have proper := U.proper_axes.of_sub (perm.nodup_iff.2 U.nodup) perm.subset
  refine ⟨(Eqs.switched (Z := zone layer "block") ((Zoned.sumsK (K := amongK (i + 1)) (z := held (i + 1) "given" (tok B [rank]) * picks B (i + 1) rank every *
    (weight (i + 1) "words/routed_loudness" (each [groups]) * held (i + 1) "routed_h" (tok B [rank, groups, member])) *
    weight (i + 1) "routed_down" (each [every, KL.Menu.channel, groups, member])) F all V perm dark fit).1.inside (zoneAt_inside And.right)) (off.summed' proper)
    fun e _ => val_switch h (by simp) e).congr fun _ e _ _ => congrArg _ (val_routed ..), ?_⟩
  have n : (F.axes ++ (Direct.onChannels B).axes).Nodup := by simpa only [D, Dict.axes, List.flatMap_append] using V.nodup
  unfold y; rw [summed_bare]
  exact (mem_summed proper.2.1).2 ⟨mem_mul.2 (.inl (mem_mul.2 (.inr (mem_mul.2 (.inr (show card ∈ a.axes by rw [ha.bounded.1.1]; exact .head _)))))),
    fun m => (List.nodup_append.1 n).2.2 _ (perm.subset m) _ (List.mem_append_right _ (tok_axes.symm.subset (.head _))) rfl⟩
omit S Y
variable (B) (j : ℕ)
def middleBy : Spec.Ex := awake (j - 1) * held (j - 1) "carry" (tok B []) * KL.Broad.onChannels B (j - 1) "stream/x" + factorOf B j "o" [] * outputOf B j "o"
def countedBy : Spec.Ex := (weight j "words/loudness" (each [dense]) * onDense B j * weight j "down" (each [KL.Menu.channel, dense, member])).sums [dense, member]
def endBy : Spec.Ex := wordOf j "words/keep" * KL.Broad.onChannels B j "middle" + switch j "o" * (wordOf j "words/aside" * KL.Broad.onChannels B j "second_o/sums") +
  factorOf B j "down" [] * countedBy B j + switch j "experts" * KL.Broad.routedOf B j
/-- The rules in the order of the text. -/
theorem body_iff {x : Both} : letI := KL.Sized.folded B; let K := furtherK j "block"; let K' := partK j; let o := KL.Broad.onChannels B j
    let zero (K : Masks) z := x.Zero (K.rule z); let now k us := Dimmed (furtherK j k) x (normedNow B j k us)
    let w := (widePromised B j).within
    Body B j x ↔ (((Dimmed K x (queryTable B j).own ∧ Dimmed K x (keyTable B j).own ∧ Dimmed K x (project B j)) ∧ now "q" KL.Broad.H ∧ now "k" KL.Broad.H) ∧
      Dimmed K x (attention B j KL.Broad.H [pA, cA] KL.Broad.Q (scoreOf B j)) ∧ (zero (furtherK j "o") (o "second_o/sums" - outputOf B j "second_o") ∧ now "o" []) ∧
      zero K (o "middle" - middleBy B j) ∧ ((Dimmed K x (inner.words B j "middle" 0) ∧ zero K ((block B j).zero.getD 1 0)) ∧ Dimmed (startK (switch j "plain")) x (inner.inner B j none).own ∧
        (Dimmed K' x (routedInner B j).own ∧ Dimmed K' x ⟨features B j "routed/features" (KL.Sized.coded B j "routed/inner" (inner.shift + 14 + inner.excess + 1 + 15)) ::
          KL.Wide.sigmoidAt.rules (Llama.shares B j), [(Llama.shares B j, 102)], []⟩) ∧ Dimmed K' x (gapRules B j)) ∧
      (Dimmed K' x (lines B j).own ∧ Dimmed K' x (rankRules B j) ∧ Dimmed K' x (sharing B j)) ∧
      (zero K (held j "u" (tok B [dense, member]) - plainSum B j "up") ∧ Dimmed K x (plainTable B j).own) ∧
      (zero (furtherK j "down") (o "second_down/sums" - (onDense B j * weight j "second_down" (each [KL.Menu.channel, dense, member])).sums [dense, member]) ∧ now "down" []) ∧
      (zero K' (onRouted B j "gate_sums" - routedSum B j "routed_gate") ∧ zero K' (onRouted B j "u" - routedSum B j "routed_up") ∧ Dimmed K' x (routedTable B j).own) ∧
      zero K (o "end" - endBy B j)) ∧ (x.honest → ∀ q ∈ w, x.Within q) := by
  refine and_congr_left' ?_
  have r : Dimmed (partK j) x (ranking B j) ↔ Dimmed (partK j) x (rankRules B j) ∧ Dimmed (partK j) x (gapRules B j) ∧
      Dimmed (partK j) x ⟨KL.Wide.sigmoidAt.rules (Llama.shares B j), [(Llama.shares B j, 102)], []⟩ := by
    simp only [masked_iff, rankRules, gapRules, ranking, List.take, List.drop, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun ⟨⟨a, b, c, d, e, f, g, h, i⟩, j, k, l, m⟩ => ⟨⟨⟨a, b, c, d, e, f, g⟩, j, m⟩, ⟨h, l⟩, i, k⟩, fun ⟨⟨⟨a, b, c, d, e, f, g⟩, j, m⟩, ⟨h, l⟩, i, k⟩ => ⟨⟨a, b, c, d, e, f, g, h, i⟩, j, k, l, m⟩⟩
  have late k z : Dimmed (furtherK j k) x ⟨(normedNow B j k []).zero ++ [z], (normedNow B j k []).bits, []⟩ ↔ x.Zero ((furtherK j k).rule z) ∧ Dimmed (furtherK j k) x (normedNow B j k []) := by
    simp only [masked_iff, List.forall_mem_append, List.forall_mem_singleton, show (normedNow B j k []).within = [] from rfl]; tauto
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, routing, masked_all, r, masked_iff (R := block B j), masked_iff (R := ⟨_, [], _⟩),
    masked_iff (R := ⟨_, [_], _⟩), block, List.getD_cons_succ, List.getD_cons_zero]
  exact ⟨fun ⟨⟨a, b, c, d, e, f, g, h, i, j⟩, k, ⟨l, m, n, ⟨o, p, q, q'⟩, r, s, t, u⟩, v, w, y, z⟩ =>
      ⟨⟨⟨a, b, c⟩, v, w⟩, d, (late ..).1 y, g, ⟨⟨e, h⟩, k, ⟨l, ⟨s, q⟩, q'⟩, p⟩, ⟨m, o, r⟩, ⟨i, f⟩, (late ..).1 z, ⟨t, u, n⟩, j⟩,
    fun ⟨⟨⟨a, b, c⟩, v, w⟩, d, y, g, ⟨⟨e, h⟩, k, ⟨l, ⟨s, q⟩, q'⟩, p⟩, ⟨m, o, r⟩, ⟨i, f⟩, z, ⟨t, u, n⟩, j⟩ =>
      ⟨⟨a, b, c, d, e, f, g, h, i, j⟩, k, ⟨l, m, n, ⟨o, p, q, q'⟩, r, s, t, u⟩, v, w, (late ..).2 y, (late ..).2 z⟩⟩
end Readable.Direct.Broader
