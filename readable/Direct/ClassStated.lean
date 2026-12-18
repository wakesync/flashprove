-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the commit proof of a class states of its rows is the format of its rules. -/
import Direct.ClassOnce
import Direct.ClassLaid
import Direct.ClassFormat
import Direct.MenuBooks
import Direct.Lit
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Menu.Class
open Direct Model List
open KL.Bridge (Entry Tidy neat tensors)
open KL.Menu (Depth fulfilled lined affordable)
mute stated.V bounds.V declare.V
theorem zero_ranged (name bits) : Once.Among (weightRange name bits).1 (weightRange name bits).2 0 := by
  refine ⟨0, (?_ : _ ∧ _).imp_right (⟨·, rfl⟩)⟩
  unfold weightRange; extract_lets key family ones own half
  have : 0 ≤ ones := Int.ediv_nonneg (by positivity) (by decide); have : 0 < half := by positivity
  split_ifs <;> try (dsimp only; omega)
  cases e : largestEntry.lookup key; · dsimp only [Option.elim]; omega
  have := (by decide : ∀ q ∈ largestEntry, 0 ≤ q.2) _ (mem_of_lookup e); dsimp only [Option.elim] at *; omega
variable [Setting] {K : Class} {Y : Shapes} {E : List Entry} {oracles : List ℕ}
theorem bound_of [s : Fact Sane] {name n} (h : (Reading.flat s!"mask/{name}" [n]).Filed) : Said.Bound name n := by
  obtain ⟨a, b⟩ := h _ (.head _); simp only [prod_singleton] at a b
  exact ⟨(filed_mask a b).2, s.out.fits (filed_mask a b)⟩
variable [Depth]
theorem Laid.filing [Fact Sane] {u} (h : K.Laid Y E u) : Said.Filing := by
  have listed {r : Reading} (k : r.Filed) : r.Listed := by cases r <;> first | trivial | exact (k _ (.head _)).1
  have mask {l} {q : _ × _ × _ × _} (m : q ∈ l) : (_, .flat s!"mask/{q.2.1}" [q.2.2.1]) ∈ maskReadings l := mem_flatMap.2 ⟨q, m, .head _⟩
  have switch {place l q k} (m : q ∈ l) (n : k ∈ Prod.snd q) : (_, .flat s!"mask/{s!"{place}/{q.1}/{k}"}" [1]) ∈ switchReadings place l := mem_flatMap.2 ⟨q, m, mem_map_of_mem n⟩
  have l {q : String × Reading} {a b} (m : q ∈ a) := mem_append_left b m
  refine ⟨fun q m => bound_of (h.filed.1 _ (l (l (l (l (l (mask m))))))), fun i lt q m => String.append_assoc ▸ bound_of (h.filed.2 i lt _
      (l (l (l (mask (mem_map_of_mem (f := fun (key, bound) => (key, s!"{s!"layer{i}"}/{key}", bound, 1)) m)))))),
    fun f m => bound_of (h.filed.1 _ (l (l (l (l (mem_append_right _ (switch (mem_map_of_mem (f := (·, ["family"])) m) (.head _)))))))),
    fun i lt q m k n => bound_of (h.filed.2 i lt _ (l (l (mem_append_right _ (switch m n))))), forall_mem_map.2 (forall_mem_append.2
      ⟨fun q m => listed (h.filed.1 q m), forall_mem_flatMap.2 fun i l q m => listed (h.filed.2 i (mem_range.1 l) q m)⟩)⟩
variable (K Y E oracles) in
/-- The tensors of neat rows, for the text and for the rules. -/
def Backs (θ : Tabs Direct.F) (w : KL.Spec.Tensors) : Prop := ∃ u, K.Laid Y E u ∧ Neat (K.laid Y).2.1 K.inner (K.sets Y) u ∧ w = tensors .weight E u ∧
  ∀ q ∈ oracles.zip (K.laid Y).2.1, θ q.1 = q.2.tensor u
theorem weighs [M : Outline] [T : Said.Stating] {r m name n g A has Format} (filed : Filed (Y.map (·.2)) oracles r m) (new : T.advice ∉ oracles)
    (two : T.doubled = doubled (K.laid Y).2.1) (deep : M.layers = K.host.layers) (fine : ∀ T ∈ (K.laid Y).2.1, T.Fine ∧ T.fits)
    (fit : ∀ x ∈ Y.flatMap (·.2), Sized (x.rows ++ x.columns)) (b : (classBooks (Y.flatMap (·.2)) has Format).on name n g A) :
    let w := (r.weights.find? (·.name = name)).get!; Said.Weighs (Said.knows (K.Backs Y E oracles) []) w name w.bits A n g ∧
      ∀ k, (name, k) ∈ (Y.flatMap (·.2)).map (fun x => (x.name, x.bits)) → w.bits = k := by
  obtain ⟨x, m, cut, rfl, b, rfl, rfl⟩ := b
  have one := filed.names ▸ filed.nodup; rw [← flatMap_def] at one
  obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (find?_isSome (xs := r.weights) (p := (·.name = x.name)).2 (by
    simpa using mem_map.1 (filed.names ▸ mem_map_of_mem (flatMap_def ▸ m))))
  obtain ⟨i, j, o, p, l, q, y, u, s⟩ := filed.each w (mem_of_find?_eq_some e)
  have named : w.name = x.name := by simpa using find?_some e
  rw [getElem?_map, Option.mem_def, Option.map_eq_some_iff] at q; obtain ⟨z, q, rfl⟩ := q
  obtain rfl : y = x := inj_on_of_nodup_map one (mem_flatMap.2 ⟨_, mem_of_getElem? q, mem_of_getElem? u⟩) m (s.name.symm.trans named)
  have lt : i < (K.laid Y).2.1.length := by simpa [laid, laidClass] using (List.getElem?_eq_some_iff.1 q).1
  have home : K.Houses Y _ j y := ⟨i, z, q, getElem?_eq_getElem lt, u⟩
  rw [e, Option.get!_some]; refine ⟨⟨s.bounded, s.fair, named, rfl, s.reads ▸ fun k => new (mem_singleton.1 k ▸ mem_of_getElem? p), ?_⟩, fun k v => ?_⟩; swap
  · obtain ⟨v, a, c⟩ := mem_map.1 v; obtain ⟨d, rfl⟩ := Prod.mk.inj c; exact s.bits.trans (by rw [inj_on_of_nodup_map one a m d])
  rintro θ W ⟨small, -, u, laid, neat, is, tabs⟩
  refine ⟨small.small, fun η k => ?_⟩
  have val := laid.weights neat.bits.sane _ j y home n cut (deep ▸ b) η k
  rw [← is, show W.weights n.layer n.key = W n by rw [KL.Spec.World.weights, ← show n.kind = _ from booked_kind b]] at val
  refine ⟨⟨?_, fun d => ?_⟩, fun c => ?_⟩
  · rw [val, (s.val θ).2 η k, tabs (o, _) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨p, getElem?_eq_getElem lt⟩)), s.bounded.1.1]
  · rw [ind_neg d, zero_mul] at val; exact KL.Spec.eq_of_small (Once.cast_eq.1 (val.trans Int.cast_zero.symm)) (small.small ..) (by simp)
  · simp only [named, s.bits, two] at c ⊢; rw [val]
    by_cases d : Alive (y.rows ++ y.columns) η
    · rw [ind_pos d, one_mul]; exact laid.ranged neat _ j y home (fine _ (getElem_mem lt)) (fit y m).1 c η k
    · rw [ind_neg d, zero_mul]; exact zero_ranged ..
/-- What the declarations give. -/
def Declared (K : Class) (Y : Shapes) (channels : Axes) (B : Hybrid.Bounds) : Prop := let _ := K.outline channels; let ws := Y.flatMap (·.2)
  (channels = boundedOf "d0" 16 :: channelTail ∧ B = superBounds) ∧ ((Depth.ints ∧ Depth.super ∧ Depth.broad = !Depth.far) ∧ Depth.kinds = [] ∧ Depth.blocks = 64) ∧
  (∀ x ∈ ws, Sized (x.rows ++ x.columns)) ∧ @AllBooked _ _ _ (classBooks ws ⊥ ⊥) ∧ (∀ i < layers, Bytes i ws) ∧
    [("embedding/lines", 24), ("head/lines", 16), ("head/unused", 8)] ⊆ ws.map fun x => (x.name, x.bits)
omit [Depth] in
theorem bounds_lines [Outline] (lines) : @Hybrid.bounds.V _ _ (K.depth lines) = @Hybrid.bounds.V _ _ K.depth := by
  have : @Depth.picks (K.depth lines) = @Depth.picks K.depth ∧ @Depth.grain (K.depth lines) = @Depth.grain K.depth := by
    unfold depth; cases K.chunks <;> exact ⟨rfl, rfl⟩
  simp only [Hybrid.bounds.V, this]
theorem _root_.Readable.Direct.Still.run {α} {m : RV α} {Q r} (h : Still m Q) : Makes (m.run' r) Q :=
  fun n => (h r n).bind (f := fun y => pure y.1) fun _ _ _ q => .pure q.2
omit [Depth] in
theorem makes_declared [Fact Sane] (lines) (eight : K.cards = 8) (deep : 0 < K.host.layers) (once : K.slots = 2 ∧ K.spans = K.reach.spans) :
    Makes (bounds.V K) fun y => y.2.2 = Y → (∀ s ∈ (Y.map (·.2)).flatten, Fitted (s.rows ++ s.columns)) ∧ @Declared _ (K.depth lines) K Y y.1 y.2.1 := by
  refine Makes.require.bind fun _ k => Said.makes_streamChannels.bind ?_; rintro _ ⟨rfl, wide⟩
  let _ := K.outline (boundedOf "d0" 16 :: channelTail); let _ := K.depth lines; let _ := K.reach
  have : Classy ⟨8, 2, K.spans, false⟩ := ⟨⟨eight.symm, eight⟩, ⟨once.1.symm, one_lt_two.trans_eq once.1.symm⟩, ⟨rfl, LT.lt.trans_eq (by
    unfold KL.Spec.Reach.spans; cases KL.Spec.Reach.long <;> decide) once.2.symm⟩, rfl, rfl, wide.1, wide.2⟩
  refine Makes.bind (bounds_lines lines ▸ makes_bounds :) ?_; rintro _ ⟨rfl, b⟩
  refine (still_oracles' (by rw [show embeddingLines = cutLines (2 ^ 18) K.cards 11 from rfl, eight]; unfold Bare; decide +kernel) deep b).run.bind
    fun y ⟨_, fit, all⟩ => .pure ?_
  rintro rfl
  refine ⟨fun s m => (fit s (flatMap_def ▸ m)).1, ⟨rfl, rfl⟩, ?_, fit, all ⊥ ⊥⟩
  replace k := of_decide_eq_true k; clear * - k
  obtain ⟨_, _, _, _, _, _, _ | _, _⟩ := K <;> exact ⟨⟨k.1, k.2.1, by first | rfl | exact k.2.2.1⟩, k.2.2.2.1, congrArg (min (· - 1) 63 + 1) k.2.2.2.2.1⟩
def superKeys := ["x", "x_taps", "x_bias", "bc", "bc_taps", "bc_bias", "z", "z_scale", "step", "step_scale", "step_bias", "rate", "skip", "floor", "q", "k", "v", "o",
  "o_keep", "o_least", "router", "router_scale", "bonus", "expert_scale", "latent", "grade", "down", "routed_out", "shared_up", "shared_down",
  "shared_down_scale", "shared_down_keep", "shared_down_least", "up", "out", "out_keep", "out_least", "wide_out", "wide_out_keep", "wide_out_least"]
omit [Depth] in
theorem super_keys [Outline] [Hybrid.Bounds] {layer} : (superWeights layer).map (·.1) = superKeys := rfl
theorem ready [Fact Sane] [T : Said.Stating] {channels B r m u} (d : K.Declared Y channels B) (filed : Filed (Y.map (·.2)) oracles r m) (new : T.advice ∉ oracles)
    (two : T.doubled = doubled (K.laid Y).2.1) (fine : ∀ T ∈ (K.laid Y).2.1, T.Fine ∧ T.fits) (laid : K.Laid Y E u) (deep : K.host.layers = KL.Menu.layers) :
    @Said.Given _ _ (K.Backs Y E oracles) (K.outline channels) _ fun name => (r.weights.find? (·.name = name)).get! := by
  let _ := K.outline channels
  let _ := classBooks (Y.flatMap (·.2)) ⊥ ⊥
  obtain ⟨-, -, fit, booked, bytes, ends⟩ := d
  have w {name n g A} := weighs (E := E) (name := name) (n := n) (g := g) (A := A) (has := ⊥) (Format := ⊥) filed new two rfl fine fit
  let bits (i : ℕ) (family key : String) := (r.weights.find? (·.name = s!"{s!"layer{i}"}/{family}/{key}")).get!.bits
  refine ⟨laid.filing, fun i lt => ⟨bits i "ints", fun q m => String.empty_append.symm ▸ (w (booked.ints i (lt.trans_eq deep.symm) q m)).1⟩, 
    fun i lt => ⟨bits i "wide", fun q m => ?_⟩, fun i lt q m => ?_, ?_⟩
  · have := (w (booked.wide i (lt.trans_eq deep.symm) q m)).1
    rwa [(?_ : ∀ key ∈ (Said.wideWeights s!"layer{i}").map (·.1), wideKey key = "wide/" ++ key) _ (mem_map_of_mem m)] at this
    rw [show List.map _ _ = ["q", "k", "v", "first_k", "first_v", "o", "gate", "up", "down", "router", "routed_gate", "routed_up", "routed_down", "second_o",
      "second_down"] from rfl]; decide +kernel
  · obtain ⟨a, b⟩ := w (booked.super i (lt.trans_eq deep.symm) q m)
    rw [String.empty_append, ← b (Said.superBits q.1) ?_]; · exact a
    have := bytes i (lt.trans_eq deep.symm) (q.1, Said.superBits q.1 / 8); replace m : q.1 ∈ superKeys := mem_map_of_mem (f := (·.1)) m
    rw [@super_keys _ _ (_)] at this
    replace this := this (by generalize q.1 = key at m; revert key; decide +kernel)
    rw [Nat.mul_div_cancel' (by unfold Said.superBits; split_ifs <;> decide)] at this; simpa [toString, String.append_assoc] using this
  · simp only [forall_mem_cons, flatten_cons, flatten_nil, append_nil, cons_subset] at ends ⊢
    exact ⟨(w booked.embedding).2 _ ends.1 ▸ (w booked.embedding).1, (w booked.head).2 _ ends.2.1 ▸ (w booked.head).1, (w booked.unused).2 _ ends.2.2.1 ▸ (w booked.unused).1, nofun⟩
omit [Setting] [Depth]
theorem declares {lines} {b : KL.Spec.Batch} (cards : b.cards = 8) (deep : 0 < K.host.layers ∧ K.host.layers ≤ 64) (once : K.slots = 2 ∧ K.spans = K.reach.spans) : let _ := K.depth lines
    K.Sited Y E → fulfilled ⟨some K.cells⟩ → (KL.Menu.narrowing ⟨some K.cells⟩).isSome → (K.usual → affordable Depth.budgets (KL.Menu.families ⟨some K.cells⟩)) →
    K.Declares Y lines fun u => Tidy (p := HashCore.F128.p128) (neat E) u ∧ (lined ⟨some K.cells⟩ b).Format (tensors .weight E u) := by
  intro _ sited full read cheap _ ⟨eight, p, e, c⟩
  have laid u (w : wordsV = K.held Y u) := sited.laid ⟨e, c⟩ w
  have lays (h : @Direct.Lays _ (K.outline allChannels) Y) : (∀ T ∈ (K.laid Y).2.1, T.Fine ∧ T.fits) ∧ (K.laid Y).2.2.Holds 8 (2 ^ 25) K.share (8 * (K.laid Y).1.rows.sum) := by
    have is : @laidClass (K.outline allChannels) Setting.parameters Y = K.laid Y := by rw [e]; cases p; cases c; cases K; cases eight; rfl
    simp only [Direct.Lays, is] at h; refine ⟨h.1, ?_⟩; have := h.2.2
    rwa [show Setting.parameters.cards = 8 from e ▸ c, show Setting.parameters.share = K.share from e ▸ rfl] at this
  by_cases sane : Sane; swap
  · refine Makes.bind (bounds.V.mute K) fun y _ => Makes.require.bind fun _ _ => .bind (.bind (makes_layClass (M := K.outline allChannels)) fun _ q =>
      .pure (Q := fun _ => @Direct.Lays _ (K.outline allChannels) Y) q.2) fun _ q => Makes.bind (Muting.mapM (fun _ => declare.V.mute _ _) _) fun z _ => .pure
        ⟨(lays q).2, fun _ => @StatesTiled.mk _ (K.outline y.1) _ _ _ _ _ _ (@stated.V.mute _ (_) (_) _ (_) _ _ _) (fun _ m => ((lays q).1 _ (of_mem_zip m).2).1)
          (fun u w k => absurd ((laid u w).tidy.1 k.1).1.bits.sane sane) fun _ _ => (absurd · sane)⟩
  have := Fact.mk sane
  refine fun n => (gives_declared (makes_declared lines eight deep.1 once) n).mono fun ⟨channels, B, oracles, r⟩ m _ ⟨filed, q, d⟩ => ⟨(lays q).2, fun usual => ?_⟩
  let _ := K.outline channels; let _ := K.reach
  have trees : (oracles.zip (K.laid Y).2.1).map (·.2) = (K.laid Y).2.1 := map_snd_zip (by rw [show oracles.length = _ from filed.ids.2.1]; simp [Class.laid, laidClass])
  refine ⟨stated.V.mute _ _ _, fun _ m => ((lays q).1 _ (of_mem_zip m).2).1, fun u w k => trees.symm ▸ ((laid u w).tidy.1 k.1).1, fun u w _ => ?_⟩
  refine makes_fresh.bind fun advice _ => Makes.require.bind fun _ new => ?_
  replace new := of_decide_eq_true new; let T : Said.Stating := ⟨advice, doubled (K.laid Y).2.1⟩
  have same : K.host.layers = KL.Menu.layers ∧ K.reach = Said.reached ∧ Said.Usual K.cells K.spans := by
    obtain ⟨a, b, -, u⟩ := of_decide_eq_true usual; obtain ⟨-, ⟨f, g⟩, -⟩ := d
    obtain ⟨⟨⟩, _, _, _, _, _, _ | _, _⟩ := K <;> cases a <;> refine ⟨by show _ = min _ _ + 1; dsimp only at deep ⊢; omega, rfl, f, ⟨rfl, g⟩, rfl, ?_,
      fun l => once.2.trans (by unfold KL.Spec.Reach.spans; erw [l]; rfl), u⟩ <;> simp only [mem_cons, not_mem_nil, or_false] at b <;> rcases b with rfl | rfl <;> first | exact .inl rfl | exact .inr rfl
  have run {m : Said.GV Unit} {s x P} (h : Makes (m s x) P) : Makes ((m.run s).run x) P := h
  refine (run <| @Said.class_format _ K.cells _ _ _ T K.reach B _ _ ⟨ready d filed new rfl (lays q).1 (laid u w) same.1, ⟨K.terms, K.slots, K.spans, ?_, same.2.2⟩, same.2.1, d.1.2⟩
    full read (cheap usual) b cards fun θ θ' _ off ⟨u, a, b, d, tabs⟩ => ⟨u, a, b, d, fun q m => (off _ fun k : q.1 = advice => new (k ▸ (of_mem_zip m).1 :)).trans (tabs q m)⟩).bind
      fun y ⟨fine, all⟩ => .pure ⟨⟨fun q m => (fine.members q m).imp_right fun k r => (k.resolve_right (by simp [r])).kind,
        fun a m => ((Array.mem_append.1 m).elim (fine.rules a) (fine.identities a · |>.1)).sound, fine.order⟩, fun u w θ tabs => ?_⟩
  · obtain ⟨⟨rfl, -⟩, -⟩ := d; unfold Said.outlined; rw [← same.1, ← eight]; rfl
  rw [trees]
  replace all (k : Neat _ K.inner (K.sets Y) u) := all θ _ (fun _ _ _ => KL.Bridge.least_small (p := HashCore.F128.p128) rfl _) ((laid u w).words sane)
    (Said.kept_all (laid u w).filing.listed k.bits) ⟨u, laid u w, k, rfl, tabs⟩
  have holds θ : Obtains y.1.2.identities y.2 θ ↔ Said.Holds y.1.2 y.2 θ := ⟨fun h => ⟨h.1, fun a m => h.2 a (Array.mem_append_left _ m), fun a m => h.2 a (Array.mem_append_right _ m)⟩,
    fun h => ⟨h.1, fun a m => (Array.mem_append.1 m).elim (h.2 a) (h.3 a)⟩⟩
  simp only [holds, (laid u w).tidy, fine.advice]
  exact ⟨fun k o => ((all k).1 o).imp_left (⟨k, ·⟩), fun ⟨⟨k, a⟩, b⟩ => (all k).2 a b⟩
end Readable.Menu.Class
namespace Readable.Inputs
open KL KL.Klv KL.Bridge Direct
variable {x : Inputs} {C lines}
theorem once_declares {passes K N L S H d text Y} (k : x.ClassKeyed C lines passes K N L) (c : K.listing.blinded.ClassConstant N L S H d text)
    (s : @Menu.Class.Sited C.once Y (C.once.depth lines) (L.laid.getD 0 [])) :
    C.once.Declares Y lines (pairMeaning (K.listing.blinded.slim N).unfed L).Format := by
  have is : L.lineup = .menu (C.once.depth lines) ⟨some C.once.cells⟩ := by
    rw [k.layout.1, k.kind.2.1]; obtain ⟨_, _, _, _, _, _, _ | _ | _, _⟩ := C <;> rfl
  have some := c.some; obtain ⟨⟨snug, one, -⟩, sizes, -, -, roomy, -⟩ := c
  let _ := C.once.depth lines
  obtain rfl : KL.Menu.lined ⟨.some C.once.cells⟩ Ends.oneSlot = S := List.singleton_inj.1 (by rw [← one.models, Setup.models, is]; rfl)
  have e : (pairMeaning (K.listing.blinded.slim N).unfed L).Format = fun u => Tidy (neat (L.laid.getD 0 [])) u ∧
      (KL.Menu.lined ⟨.some C.once.cells⟩ Ends.oneSlot).Format (tensors .weight (L.laid.getD 0 []) u) := funext fun u => by
    rw [one.flat_is]; change Bridge.Whole _ _ _ = _
    simp only [Bridge.Whole, Bridge.Format, Branched, one.branch, one.read, snug.empty, one.word, Layout.tidy, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD]
    simp [sumT, and_comm]; exact fun _ => .rfl
  have read : (@KL.Menu.narrowing (C.once.depth lines) ⟨.some C.once.cells⟩).isSome := by
    obtain ⟨B, z⟩ : ∃ B, L.lineup.suits B := by
      revert sizes; cases K.listing.blinded.shared <;> intro z
      · exact ⟨_, (of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 z).1)).2.2.2.2.1⟩
      · exact ⟨_, (of_decide_eq_true (Even.need_nil.1 (show packedSizes _ L = [] from z))).2.2.2.2.2.1.1⟩
    rw [is] at z; revert z; unfold Menu.Class.depth; cases C.once.chunks <;> exact fun z => (of_decide_eq_true (Bool.and_eq_true_iff.1 z).2).2
  rw [e] at some ⊢
  refine @Menu.Class.declares _ _ _ _ _ rfl (k.sizes.1.imp_right And.left) ⟨rfl, by obtain ⟨_, _, _, _, _, _, _ | _ | _, _⟩ := C <;> rfl⟩ s (of_decide_eq_true (is ▸ roomy.1 :)).1 read fun usual => ?_
  obtain ⟨_, l⟩ := Option.isSome_iff_exists.1 read; obtain ⟨_, -, f⟩ := some; obtain ⟨-, W, -, h⟩ := KL.Menu.more_passes l f.1.2
  refine KL.Menu.afforded h (show @KL.Menu.Depth.budgets (C.once.depth lines) ≠ [] from ?_)
  unfold Menu.Class.depth; cases C.once.chunks <;> exact (of_decide_eq_true usual).2.2.1
end Readable.Inputs
