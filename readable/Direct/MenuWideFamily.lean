-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The family wide of the text is KL.Broad's. -/
import Direct.MenuWideBlock
import Direct.MenuWideSite
import Direct.MenuViews
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Readable.Direct.Broader
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
theorem outer_succ (a : KL.Broad.Aim) (i) : a.outer 1 = a.outer (i + 1) := by
  simp only [KL.Broad.Aim.outer, KL.Wide.outer, Nat.succ_ne_zero, if_false]
theorem capped_width (N : Ints.Norm) (w B i) : Ints.Norm.capped { N with width := w } B i = N.capped B i := rfl
theorem spilled_succ (B i) : KL.Broad.switch (i + 1) "block" * (KL.Broad.Aim.outer .whole 1).capped B (i + 1) = KL.Broad.spilled B (i + 1) := by
  rw [outer_succ _ i, ← capped_width _ (KL.Broad.rooms.c + 1)]; rfl
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (L : Starts)
def names : ℕ → List Nm | 0 => KL.Sized.closingKeys.map (nm 0) | i + 1 => (KL.Broad.layerKeys.erase "gate_sums").map (nm (i + 1))
abbrev shown : Shown' := shownBy (KL.Broad.kinds B) (widePromised B) (fun _ => 0) (KL.Broad.spilled B) names (carried B)
theorem keyed (few : layers < 128) : Keyed' names KL.Broad.layerKeys := by
  have n : KL.Broad.layerKeys.Nodup ∧ KL.Sized.closingKeys.Nodup ∧ KL.Sized.closingKeys ⊆ KL.Broad.layerKeys := by decide +kernel
  have inj i : Function.Injective (nm i) := fun _ _ e => (Nm.mk.inj e).2.2
  rintro (_ | i) le
  · exact ⟨n.2.1.map (inj _), List.forall_mem_map.2 fun _ m => ⟨rfl, rfl, n.2.2 m⟩⟩
  · exact ⟨(n.1.erase _).map (inj _), List.forall_mem_map.2 fun _ m => ⟨rfl, Nat.mod_eq_of_lt (le.trans_lt few), List.mem_of_mem_erase m⟩⟩
variable {C : Menu.Common.V} {H : Known}
omit O M S in
theorem awaited_all {rs : List Tensor.V} {Rs : List Known} {tabs} (n : rs.length = Rs.length) (h : ∀ x, H x → List.Forall₂ (Awaits · · x) rs Rs) :
    Tells H (rs.map fun a => .ruled (Tensor.on.V a (Tensor.sized.V a true))) [] (fun x => ∀ R ∈ Rs, R x) tabs fun _ => True := by
  induction rs generalizing Rs with
  | nil => cases List.length_eq_zero_iff.1 n.symm; exact (Tells.nil fun _ _ => trivial).mono (fun _ => id) .rfl (by simp) fun _ => id
  | cons a rs ih =>
    obtain _ | ⟨R, Rs⟩ := Rs; · cases n
    exact (Tells.awaited (fun x k => (List.forall₂_cons.1 (h x k)).1) (ih (by simpa using n) fun x k => (List.forall₂_cons.1 (h x k)).2)).mono (fun _ => id) .rfl (by simp) fun _ => id
open KL.Broad in
/-- The last norm of layer i, and the constraints that waited for it. -/
theorem Does.leave (Z K) [Usual K] (x : Site.V) [Kinded Z x.m] [Z.Marks channels] (i j) (key) {V into rs} {Rs : List Known} (n : List.length rs = Rs.length)
    (w : ∀ k ∈ ["outer_eps", "gain", "outer_floor"], WordAt i x k H) (c : Coded into.table tokens) : let N := Aim.outer .whole j
    Does (Menu.Broad.leave.V x V j into rs) fun s l => ((∀ v ∈ l, v.Inside) ∧ into.But s 2) ∧
      Tells (fun y => (H y ∧ Fit' K Z y (onChannels B) ∧ Feeds B i Z key V y ∧ List.Forall₂ (Awaits · · y) rs Rs) ∧ into.Core B i y) l (KL.Sized.closingKeys.map (nm i))
        (fun y => Dimmed K y (closingOf B i (fullWidth N) key) ∧ ∀ R ∈ Rs, R y) [K.tab ((fullWidth N).rest B i key)]
        fun y => carried B i (s.part 2) y ∧ Capped B into s 0 (K.switch * N.capped B i) y := by
  intro N
  refine (Does.outerNormOn B i Z K x N key (w _ (by simp)) (w _ (by simp)) (fun _ => w _ (by simp)) (by cases j <;> simp [N, Aim.outer, KL.Wide.outer]) c).bind ?_
  rintro ⟨_, a, t⟩ l ⟨⟨k, ts, cs, rfl⟩, T⟩
  refine (Does.forIn (fun done _ log => log = done.map fun a => Event.ruled (Tensor.on.V a (Tensor.sized.V a true))) rfl ?_).bind ?_
  · rintro done z _ _ _ - rfl; exact .one .ruled fun _ _ => .pure ⟨_, rfl, by simp⟩
  rintro _ _ rfl
  refine .pure ⟨⟨List.forall_mem_append.2 ⟨k, by simp [Event.Inside]⟩, ⟨rfl, rfl, rfl⟩, fun j lt ne => by interval_cases j <;> first | rfl | cases ne rfl⟩, ?_⟩
  refine (Tells.append T (fun _ h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, h.2⟩) (fun _ => id) <| .append (awaited_all n fun _ h => h) (fun _ h => h.1.1.2.2.2) (List.nil_subset _)
    (.nil fun y h => ⟨⟨a, x.m, rfl, congrArg Axis.name (Inner.bare (Z := Z)), h.1.2.1⟩, h.1.2.2⟩)).mono (fun _ => id) (by simp) (by simp) fun _ => id
omit O M S in
theorem dimmed_head {K x} {R : Rules} (ne : R.zero ≠ []) : Dimmed K x R ↔ x.Zero (K.rule (R.zero.headD 0)) ∧ Dimmed K x { R with zero := R.zero.tail } := by
  obtain ⟨_ | _, _, _⟩ := R; · cases ne rfl
  simp only [masked_iff, List.forall_mem_cons, List.headD, List.tail, and_assoc]
/-- **The family wide.** -/
theorem makes_wide {byte} (deep : layers = KL.Menu.layers) (near : Depth.far = false) (long : Spec.Reach.spans = longest) (seats : KL.Menu.seats B)
    (c : Commons B L C) (b : ∀ i < layers, BookedAt id s!"layer{i}" "wide" (i + 1) (wideWeights s!"layer{i}")) (k : ∀ y, H y → Given B y ∧ HasTiles B L y)
    (U : Dict.Valid ((KL.Menu.byte, Readable.bare [byte]) :: onChannels B)) (s : Readable.Sized (byte :: channels)) :
    Makes (Menu.Broad.family.V C) fun F => Forms B F KL.Broad.family H byte ∧ Blocks B F (shown B) 2 H embedded := by
  refine (makes_family near seats c).mono ?_
  rintro _ ⟨x, d, ⟨sx, f, lay, m⟩, rfl⟩
  let Z := zoneAt "start" (Up "start" "wide" "family"); have : Kinded Z x.m := m ▸ inferInstance
  have sw y (h : H y) e : (KL.Broad.switch 0 "family").val y.W e = if Z.up then 1 else 0 := (k y h).1.1.owner (family := "wide") (by simp) e
  have words {y : Site.V} {i w} (o : Worded.family w = y.toAxles.family) (a : "outer_eps" ∈ w.long ∧ "gain" ∈ w.short ∧ "outer_floor" ∈ w.short) {G : Known}
      (h : ∀ z, G z → SiteWords w y.layer i z) : ∀ k ∈ ["outer_eps", "gain", "outer_floor"], WordAt i y k G := by
    simp only [List.forall_mem_cons]
    exact ⟨(makes_siteLong a.1 o (by decide +kernel)).mono fun _ q z g => q.2 z _ _ (h z g), (makes_siteShort a.2.1 o (by decide +kernel)).mono fun _ q z g => q.2 z _ _ (h z g),
      (makes_siteShort a.2.2 o (by decide +kernel)).mono fun _ q z g => q.2 z _ _ (h z g), nofun⟩
  have other : ∀ w ∈ channels, w.name ≠ "slot" := by rw [S.channels]; simp [boundedOf, channelTail, axis]
  refine ⟨integral_forms B x (sx.some ▸ integral_wide) U s (fun y h => sx.last y (k y h).1.1) ⟨rfl, rfl⟩ fun y h => Eqs.on (Z := Z) fun e _ => sw y h e,
    fun y into c _ => .made (makes_own' (Z := Z)) fun a ha => ?_, fun i lt old into _ c _ => .made makes_kind ?_⟩
  · refine (Does.leave B Z (startK (KL.Broad.switch 0 "family")) x 0 0 "embedded" (Rs := []) rfl
      (words (w := wideStart) (by rw [sx.axles]; rfl) (by decide) fun z h => lay ▸ (k z h).1.1.wideStart near) c).mono fun r l ⟨p, T⟩ => ⟨p, ?_⟩
    refine T.mono (fun z ⟨⟨h, q⟩, u⟩ => ⟨⟨h, ?_, ?_, .nil⟩, u⟩) .rfl (fun z _ => ?_) ?_
    · exact (Fit'.tokens (fun e _ => sw z h e) (by simp [startK])).cons (k z h).1.1.gate_wide.masked
    · have st := ha _ _ q.bounded q.off.1 (.inl rfl) other
      exact ⟨(q.eqs (spells_channels B)).stores st (lights_channels Z x.m (.head _)),
        (Off.stores st q.off.1).dark fun _ u => .inl (bare_append ▸ List.mem_append_right _ u)⟩
    · simp only [Kinds.known, KL.Broad.kinds, widePromised, if_true, List.forall_mem_singleton, List.not_mem_nil, false_imp_iff, implies_true, and_true,
        KL.Broad.layer, masked_all, show KL.Broad.whole 0 = [KL.Menu.wide] from rfl, under_wide]; rfl
    · simp only [Kinds.tabs, KL.Broad.kinds, if_true, show KL.Broad.whole 0 = [KL.Menu.wide] from rfl, under_wide]; exact fun _ => id
  rintro _ rfl
  have : LayerNo s!"layer{i}" i := ⟨rfl, deep ▸ lt⟩
  generalize hy : ({ x with layer := _, m := _ } : Site.V) = y
  have at' : At y s!"layer{i}" "block" := by subst y; exact ⟨sx.axles, rfl, by rw [sx.axles]; rfl⟩
  have sy : Sited B L y := by subst y; exact ⟨sx.toPlaced'.moved, sx.axles, sx.some, sx.last⟩
  let Y := zone s!"layer{i}" "block"; have : Kinded Y y.m := at'.m ▸ inferInstance; let K := furtherK (i + 1) "block"
  refine (Does.block near long seats k sy at' f (b i lt) old).bind fun r l ⟨⟨p, n⟩, T⟩ => (Does.leave B Y K y (i + 1) 1 "end"
    (Rs := KL.Broad.normedKinds.map fun k y => y.Zero ((furtherK (i + 1) k).rule ((@KL.Broad.further KL.Broad.aimed B (i + 1) k).zero.headD 0))) n
    (words (w := wideLayer) (by rw [at'.axles]; rfl) (by simp [wideLayer]) fun z h => at'.named ▸ (k z h).1.1.wideLayer near) c).mono fun s' l' ⟨p', T'⟩ =>
      ⟨⟨List.forall_mem_append.2 ⟨p, p'.1⟩, p'.2⟩, ?_⟩
  rw [show K.switch * _ = _ from spilled_succ B i] at T'
  have whole : KL.Broad.awake (i + 1) = KL.Broad.switch (i + 1) "block" := rfl
  refine (Tells.append T (fun _ h => h.1) (fun _ => id) (T'.mono (fun z h => ⟨⟨h.1.1.1, ?_, .named B _ Y y.m h.2.1, List.forall₂_map_right_iff.2 h.2.2⟩, h.1.2⟩) .rfl (fun _ _ => .rfl) ?_)).mono
    (fun _ => id) (List.map_append ▸ List.Perm.map _ (by decide +kernel)) (fun z _ => ?_) fun _ => id
  · exact (Fit'.tokens (fun e _ => val_switch (k z h.1.1.1).1.1 (.head _) e) (by simp [K, wholeK])).cons (k z h.1.1.1).1.1.gate_wide.masked
  · simp only [Kinds.tabs, KL.Broad.kinds, under_whole, whole, List.cons_subset, List.nil_subset, and_true]; exact .head _
  · have ne : ∀ k ∈ KL.Broad.normedKinds, (@KL.Broad.further KL.Broad.aimed B (i + 1) k).zero ≠ [] := by simp [KL.Broad.normedKinds, KL.Broad.further, KL.Broad.normed, Rules.all]
    simp only [Body, Kinds.known, KL.Broad.kinds]; generalize KL.Broad.normedKinds = ks at ne ⊢
    simp only [Nat.succ_ne_zero, if_false, List.forall_mem_cons, List.forall_mem_map, KL.Broad.layer, masked_all, under_whole, under_part,
      under_wide, whole, show (widePromised B (i + 1)).zero = [] from rfl, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and]
    exact ⟨fun ⟨⟨⟨a, b, c, d⟩, e⟩, f, g⟩ => ⟨⟨⟨f, a⟩, b, c, fun k m => (dimmed_head (ne k m)).2 ⟨g k m, d k m⟩⟩, e⟩,
      fun ⟨⟨⟨f, a⟩, b, c, g⟩, e⟩ => ⟨⟨⟨a, b, c, fun k m => ((dimmed_head (ne k m)).1 (g k m)).2⟩, e⟩, f, fun k m => ((dimmed_head (ne k m)).1 (g k m)).1⟩⟩
end Readable.Direct.Broader
