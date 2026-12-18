-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Constant channels, angles, distances and scores of the family wide. -/
import Direct.MenuWide
import Direct.MenuNorm
import Direct.MenuFarSums
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Readable.Direct.Broader
open KL KL.Spec KL.Ints Model Readable.Menu Nemotron Function KL.Broad
open KL.Menu (Depth)
open KL.Wide (keysApart)
attribute [local instance] KL.Broad.aimed
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (L : Starts)
abbrev angled : Axes := Menu.Broad.angles :: allSpans :: Model.pos :: axis "head2" 2 :: coordinate
/-- The family's site. -/
structure Sited (x : Site.V) : Prop extends Placed' B L x angled where
  (axles : x.toAxles = wideAxles) (some : x.last.isSome) (last : ∀ y, WideWording y → Lasts x y)
abbrev farAxes : Axes := [axis "spans_apart" allSpans.size, axis "keys_apart" 64]
/-- d marks how far a key lies behind a query. -/
structure Distant (d : Tensor.V) : Prop where
  axes : d.axes.removeAll [row, fold, Model.pos, Model.key] = farAxes
  is : ∀ y, Given B y → HasTiles B L y → let v := KL.Wide.apart Spec.Reach.spans
    Is y [(v, farAxes.take 1), (keysApart, farAxes.drop 1), (tileVar B, [row, fold]), (Spec.pos, [Model.pos]), (Axis.key, [Model.key])] d
      ((datum "wide/distance" [tileVar B, v] * (1 - datum "spare" [tileVar B]) * .tie ((var keysApart).add (var Axis.key)) (shift 32 Spec.pos)).val y.W)
variable {B L} {layer : String} {i : ℕ} {y : Site.V} {H : Known}
variable [Y : LayerNo layer i] (near : Depth.far = false) (long : Spec.Reach.spans = longest) (seats : KL.Menu.seats B)
  (k : ∀ x, H x → Given B x ∧ HasTiles B L x)
include near long seats k
instance : Stands angles [Menu.Broad.angles] 175 := stands
instance : Stands KL.Wide.partner [axis "partner" 2] 21 := stands
instance : Stands keysApart [axis "keys_apart" 64] 25 := stands
omit near long seats k in
theorem number?_atom {u : Atom.V} : Tensor.number?.V u = none := by
  obtain ⟨_, _, _ | _⟩ := u <;> rfl
omit near long k in
theorem makes_inSlot' {u : Atom.V} (r : u.reads = []) : Makes (inSlot.V u) fun b => (Tensor.reads.V b = [] ∧ Tensor.number?.V b = none) ∧
    (∀ w ∈ b.axes, w = span ∨ w ∈ u.axes ∧ w ≠ allSpans) ∧ ∀ θ φ, Has u θ φ → (span ∈ u.axes → span = allSpans) → Has b θ fun η => φ (update η allSpans (η span)) := by
  have b : Bare [allSpans] := Names.bare; have b' : Bare [span] := Names.bare
  unfold inSlot.V; split
  · refine .pure ⟨⟨by simp [Tensor.reads.V, Tensor.rename.V, TermOf.renamed.V, r], Option.eq_none_iff_forall_ne_some.2 fun _ e => ?_⟩, fun u m => ?_,
      fun θ φ k _ => (k.rename b b' (by simpa)).congr fun η _ => congrArg φ (funext fun w => ?_)⟩
    · obtain e | ⟨e, -⟩ := number?_some e <;> cases congrArg (·.terms.map (·.factors.length)) e
    · obtain ⟨w, j, rfl⟩ := (mem_rename b b').1 m; by_cases e : w = allSpans <;> simp [newName, e, beq_false_of_ne, j]
    · by_cases e : w = allSpans <;> simp [newName, e, beq_false_of_ne]
  rename_i ne; have ne' : span ≠ allSpans := fun e => ne (e ▸ rfl); have b₂ : Bare ([span] ++ [allSpans]) := List.forall_mem_append.2 ⟨b', b⟩
  refine (showsOn_mapOf b₂.sized).bind fun y ⟨o, _⟩ => ?_
  have s := o.shows b₂; rw [bare_eq b, bare_eq b'] at s
  refine .pure ⟨⟨public_summed (public_mul (public_atom o.1.2) (public_atom r) ⟨.inr number?_atom, .inr number?_atom⟩), Formless.no ?_ |>.2⟩, fun u m => ?_, fun θ φ k _ =>
    (((s.2 θ).mul k).summed (List.nodup_singleton _) b).congr fun η r => ?_⟩
  · obtain ⟨t, m, l⟩ : Formless (y * u) := .mul (.inr number?_atom) (.inr number?_atom) ⟨_, .head _, nofun⟩ rfl rfl ⟨_, .head _, nofun⟩
    exact ⟨_, List.mem_map_of_mem m, by simp only [TermOf.renamed.V, TermOf.spread.V, TermOf.confined.V, List.length_map, List.length_append]; omega⟩
  · simp only [mem_summed b, mem_mul, s.1, List.mem_append, List.mem_singleton] at m; tauto
  · have lt : η span < M.spans := r _ (zero_lt_one.trans S.spans.2); have := (seats_tiled seats).2.2.2; have := S.spans.1
    simp [sumOn, update_of_ne ne', lt, volume_allSpans seats, show η span < Spec.Reach.spans by omega]
/-- The picked table of angles. -/
theorem makes_turn (P : Placed' B L y angled) (e : y.toAxles = wideAxles) {pick : Atom.V} {a key} (m : (a, key) ∈ [(y.cos, "cos"), (y.sin, "sin")])
    (p : ShowsOn pick [Menu.Broad.angles] fun η => Readable.wordOf s!"{layer}/{"wide"}/{"pick"}" (index (Readable.bare [Menu.Broad.angles]) η)) :
    let Z := zone layer "block"; let K := furtherK (i + 1) "block"; let z := turnOf B (i + 1) ("words/" ++ key)
    Makes (inSlot.V a >>= fun b => pure (Tensor.summed.V (pick * b) [Menu.Broad.angles])) fun c => ∀ E A, Heading E A → Turning B E Z K y H c z ∧
      ∀ s, Single' s → (∀ x D, WideWording x → Is x D s ((wordOf (i + 1) "words/still").val x.W)) →
        Turning B E Z K y H (c + s) (z + wordOf (i + 1) "words/still" * KL.Sized.still B) := by
  intro Z K z
  obtain ⟨u, rfl, r, U⟩ : ∃ u : Atom.V, a = u ∧ u.reads = [] ∧ Shows u angled fun η => Readable.wordOf ("model/wide/" ++ key) (index angled η) := by
    have c := P.cos; have s := P.sin; rw [e] at c s
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m; obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := m; exacts [c, s]
  replace m : key ∈ ["cos", "sin"] := by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m ⊢; tauto
  have n : ∀ a ∈ [Menu.Broad.angles, Model.pos, axis "head2" 2] ++ coordinate, a ≠ allSpans ∧ a ≠ span ∧ stem a.name ≠ stem "listed_span" := fun a m =>
    have : a.name ≠ "span" ∧ a.name ≠ "all_spans" ∧ stem a.name ≠ stem "listed_span" := by revert a; decide +kernel
    ⟨by unfold allSpans; split <;> rintro rfl <;> simp [span, axis] at this, by rintro rfl; simp [span, axis] at this, this.2.2⟩
  let D : Dict := (KL.Wide.yA, [axis "head2" 2]) :: (Llama.cA, coordinate) :: Seats.dict B
  have V : Dict.Valid ((angles, [Menu.Broad.angles]) :: D) := Dict.valid _
  refine (makes_inSlot' seats r).bind fun b ⟨q, ax, h⟩ => .pure fun E A g => ?_
  have names : ∀ w ∈ (Tensor.summed.V (pick * b) [Menu.Broad.angles]).axes, stem w.name ≠ stem "listed_span" := fun w j => by
    obtain ⟨j, -⟩ := (mem_summed Names.bare).1 j
    rcases (mem_mul.1 j).imp_right (ax w) with j | rfl | ⟨j, o⟩
    · exact (n w (by rw [show (pick : Tensor.V).axes = _ from p.1.1.1.1] at j; exact List.mem_append_left _ (List.mem_singleton.1 j ▸ .head _))).2.2
    · show stem "span" ≠ _; decide +kernel
    · exact (n w (by rw [U.1] at j; simpa [o] using j)).2.2
  have reads : Tensor.reads.V (Tensor.summed.V (pick * b) [Menu.Broad.angles]) = [] :=
    public_summed (public_mul (public_atom p.1.2) q.1 ⟨.inr q.2, .inr number?_atom⟩)
  have is x (w : WideWording x) : Is x D (Tensor.summed.V (pick * b) [Menu.Broad.angles]) fun e => ∑ j ∈ Finset.range 2,
      x.W ⟨.weight, i + 1, "words/pick"⟩ [j] * x.W ⟨.weight, 0, "words/" ++ key⟩ [32 * e B.span + e Spec.pos, j, e KL.Wide.yA, e Llama.cA] := by
    refine (Is.sum angles (f := fun e => x.W ⟨.weight, i + 1, "words/pick"⟩ [e angles] *
      x.W ⟨.weight, 0, "words/" ++ key⟩ [32 * e B.span + e Spec.pos, e angles, e KL.Wide.yA, e Llama.cA]) (.mul (.shows (p.shows Names.bare) fun η e m => ?_)
      (.of (h _ _ (U.2 _) ?_) fun η e m => ?_)) V).congr fun _ e _ => by simp [vars_eq, Batch.span, Spec.pos]
    · have : e angles ≤ 1 := m.ok _
      refine .symm (((w.wideLayer (layer := layer) near).arrays ([2], ["pick"]) (by simp [wideLayer]) _ (.head _) [e angles] (by simp [InBox]; omega)).trans ?_)
      rw [m.get (.head _)]; exact congrArg _ (by simp [digits.V, swapped]; exact index_one.symm)
    · rw [U.1]; exact fun j => by_contra fun c => (n span (by simpa [c] using j)).2.1 rfl
    · have a : e angles ≤ 1 := m.ok _; have b : e KL.Wide.yA ≤ 1 := m.ok _; have c : e Llama.cA ≤ 63 := m.ok _; have d : e Spec.pos ≤ 31 := m.ok _
      have s : e B.span ≤ B.spans - 1 := m.ok _; have := (seats_tiled seats).2.2.2; have := S.spans
      rw [w.wideTurns near ‹_› _ (by simp [InBox, ← long]; omega)]
      refine congrArg _ ?_
      rw [angled, index, index, index, index, index_congr (ξ := η) fun a j => update_of_ne (n a (List.mem_append_right _ j)).1 .., update_self,
        update_of_ne (n _ (by simp)).1, update_of_ne (n _ (by simp)).1, update_of_ne (n _ (by simp)).1]
      rw [m.get (.head _), m.get (v := KL.Wide.yA) (.tail _ (.head _)), m.get (v := Llama.cA) (.tail _ (.tail _ (.head _))), m.get (v := B.span) (A := [span]) (by simp [D, Seats.dict]),
        m.get (v := Spec.pos) (A := [Model.pos]) (by simp [D, Seats.dict])]
      simp [digits.V, swapped, volume_allSpans seats, long, show Readable.volume coordinate = 64 by decide +kernel, Model.pos, axis]; ring
  have pull {x a f} (h : Is x D a f) : Eqs Z x (entriesOn B E) a f := (h.pull id fun η e m => ⟨m.range, m.ok, List.forall_mem_cons.2
    ⟨(g.refines η e (m.mono fun _ j => by simp [j])).same _ (.tail _ (.head _)), fun q j => m.same q (by simp at j ⊢; tauto)⟩⟩).on.1
  have no {v : Var} (h : v.name ∉ [6, 16, 170, 171, 173, 174]) {a} : K.masked v a = a := Masks.masked_none (by_contra fun c => h (Few.find c))
  have val x (t : HasTiles B L x) e (o : Ok e) : (K.sums z).val x.W e = ∑ j ∈ Finset.range 2, x.W ⟨.weight, i + 1, "words/pick"⟩ [j] *
      x.W ⟨.weight, 0, "words/" ++ key⟩ [32 * fromFirst B L e + e Spec.pos, j, e KL.Wide.yA, e Llama.cA] := by
    rw [show K.sums z = z by simp only [z, turnOf, Llama.angle, Spec.byPosition]; split <;> simp [no, Batch.own, Batch.reads, vars_eq]]; simp only [z, turnOf, Ex.val_sum]
    refine Finset.sum_congr rfl fun j lt => ?_
    rw [Ex.val_mul, Llama.angle, val_byPosition' t.2 (o.update (Nat.le_of_lt_succ (Finset.mem_range.1 lt))) seats (.inl rfl)
      (φ := fun s => x.W ⟨.weight, 0, "words/" ++ key⟩ [32 * s + e Spec.pos, j, e KL.Wide.yA, e Llama.cA])]
    · simp [Ints.weight, fromFirst, vars_eq, Batch.span, Batch.card, Batch.slot]
    · rintro _ (rfl | rfl) s <;> simp [Ints.weight, vars_eq, Batch.span, Batch.own, Spec.pos]
  have free : z.free ⊆ varsOf (tok B E.entries) := by
    rw [Dict.entries_eq, g.vars]; simp only [z, turnOf, Llama.angle, Spec.byPosition, Batch.reads]; split <;> frees [Free.token]
  refine ⟨⟨⟨(P.axes _ names).2.2 reads, free⟩, fun x c => (pull (P.byPosition (is x (k x c).1.1) V.tail (by simp [D]) names)).congr fun _ e m _ => ?_⟩, fun s one w => ?_⟩
  · rw [val x (k x c).2 e m.ok]; simp [vars_eq, Batch.span, Spec.pos]
  have names' : ∀ w ∈ (Tensor.summed.V (pick * b) [Menu.Broad.angles] + s).axes, stem w.name ≠ stem "listed_span" := fun w j =>
    names w ((mem_add.1 j).resolve_right (by simp [one.1]))
  have form : Tensor.form?.V s = none := Option.eq_none_iff_forall_ne_some.2 fun _ e => nomatch one.1.symm.trans (axes_of_form e)
  refine ⟨⟨(P.axes _ names').2.2 (public_add reads one.2.1 ⟨.inr ⟨form, one.2.2.1⟩, .inl form⟩), List.append_subset.2 ⟨free, ?_⟩⟩,
    fun x c => (pull (P.byPosition ((is x (k x c).1.1).add (w x D (k x c).1.1)) V.tail (by simp [D]) names')).congr fun _ e m _ => ?_⟩
  · simp only [KL.Sized.still, Spec.byPosition, Batch.reads]; split <;> frees [Free.token]
  · rw [Masks.sums_add, Ex.val_add, val x (k x c).2 e m.ok, Masks.sums_mul, sums_wordOf, Ex.val_mul,
      show K.sums (KL.Sized.still B) = KL.Sized.still B by simp only [KL.Sized.still, Spec.byPosition]; split <;> simp [no, Batch.own, Batch.reads],
      KL.Sized.still, val_byPosition' (k x c).2.2 m.ok seats (.inl rfl) (φ := fun _ => 1) fun _ _ _ => rfl, mul_one,
      (wordOf (i + 1) "words/still").val_free (e := update e B.span _) (e' := e) (by frees [])]
    simp [vars_eq, Batch.span, Spec.pos]
/-- Joined heads, less a word by distance. -/
theorem Does.scored (a : At y layer "block") {d} (f : Distant B L d) (products) : let Z := zone layer "block"; let partner := axis "partner" 2
    let far := d.axes.removeAll [row, fold, Model.pos, Model.key]
    Does (StateT.lift (Site.word.V y "join" (wideAxles.heads ++ [partner])) >>= fun u => StateT.lift (Site.word.V y "far" far) >>= fun w =>
      pure (Tensor.summed.V (u * Tensor.rename.V products [wideAxles.heads[2]!] [partner]) [partner] - Tensor.summed.V (d * w) far)) fun b l =>
      l = [] ∧ ∀ x, H x → Zoned Z x (tilesOn B wideAsks) products ((productsBy B (i + 1) wideAsks wideKeys).val x.W) →
        Zoned Z x (tilesOn B wideAsks) b (((furtherK (i + 1) "block").sums (scoreOf B (i + 1))).val x.W) := by
  intro Z partner far
  rw [show far = farAxes from f.axes]
  let v := KL.Wide.apart Spec.Reach.spans; let E : Dict := [(v, farAxes.take 1), (keysApart, farAxes.drop 1)]
  have : Stands v [axis "spans_apart" allSpans.size] 24 := ⟨rfl, by have := (seats_tiled seats).2.2.2; have := S.spans; simp [v, axis, volume_allSpans seats]; omega⟩
  have V : Dict.Valid ((KL.Wide.partner, [partner]) :: tilesOn B wideAsks) := Dict.valid _
  have V' : Dict.Valid (E ++ tilesOn B wideAsks) := Dict.valid ((v, [axis "spans_apart" allSpans.size]) :: (keysApart, [axis "keys_apart" 64]) :: tilesOn B wideAsks)
  have : Z.Marks [partner] := KindZone.marks _
  have mk : Z.Marks (wideAxles.heads ++ [partner]) := inferInstance
  have no {v : Var} (h : v.name ∉ [6, 16, 170, 171, 173, 174]) {a} : (furtherK (i + 1) "block").masked v a = a := Masks.masked_none (by_contra fun c => h (Few.find c))
  refine .made (makes_siteWords mk.sized.1 (by decide +kernel)) ?_; rintro _ ⟨u, rfl, U⟩
  refine .made (makes_siteWords (Bare.sized (A := farAxes) Names.bare) (by decide +kernel)) ?_; rintro _ ⟨w, rfl, W⟩
  refine .pure ⟨rfl, fun x c p => ?_⟩
  have words := (k x c).1.1.wideLayer (layer := layer) near
  rw [a.named, a.axles] at U W
  have join : Zoned Z x ((KL.Wide.partner, [partner]) :: tilesOn B wideAsks) u ((weight (i + 1) "words/join" (each [hA, KL.Wide.yA, KL.Wide.partner])).val x.W) :=
    .told U (words.arrays ([64, 2, 2], ["join"]) (by simp [wideLayer]) "join" (.head _)) (g := [Readable.bare [axis "one_query" 1, h0, axis "head1" 2], [axis "head2" 2], [partner]])
      (spells_each [(hA, Readable.bare [axis "one_query" 1, h0, axis "head1" 2]), (KL.Wide.yA, _), (KL.Wide.partner, _)] rfl (by simp)) ⟨rfl, fun _ r => index_asks r⟩ (Zone.lights fun u j => .inl (by
        simp [wideAxles, Dict.axes, Readable.bare, partner, axis, boundedOf] at j ⊢; tauto))
  have apart : Zoned Z x (E ++ tilesOn B wideAsks) w ((weight (i + 1) "words/far" (each [v, keysApart])).val x.W) :=
    .told W (words.arrays ([longest, 64], ["far"]) (by simp [wideLayer]) "far" (.head _)) (g := E.map (·.2)) (spells_each E rfl (by simp))
      ⟨by simp [E, axis, volume_allSpans seats, long], fun _ _ => rfl⟩ (fun _ _ _ j => (Unmasked.bounds (Bare.unmasked Names.bare) j).elim)
      (by have := (seats_tiled seats).2.2.2; have := S.spans; simp [← long]; omega)
  have moved : Zoned Z x ((KL.Wide.partner, [partner]) :: tilesOn B wideAsks) (Tensor.rename.V products [axis "head2" 2] [partner]) fun e =>
      (productsBy B (i + 1) wideAsks wideKeys).val x.W (update e KL.Wide.yA (e KL.Wide.partner)) := by
    have p' := p.mono (E := (KL.Wide.yA, [] ++ [axis "head2" 2]) :: (hA, Readable.bare [axis "one_query" 1, h0, axis "head1" 2]) :: scoreSeats B) (by simp)
    refine (p'.renameOne (w := partner) (Dict.valid ((KL.Wide.yA, [axis "head2" 2]) :: _)) Names.bare rfl fun j _ => KindZone.all [axis "head2" 2] (by decide +kernel) _ (.head _) j).pull _ (fun η e m => ?_) ?_
    · have n (v : Var) (h : v.name ≠ 20) : update e KL.Wide.yA (e KL.Wide.partner) v = e v := update_of_ne (by rintro rfl; exact h rfl) ..
      refine ⟨m.range, m.ok.update (m.ok KL.Wide.partner), List.forall_mem_cons.2 ⟨⟨(update_self ..).trans (m.get (.head _)), rfl⟩, fun q j => ?_⟩⟩
      rw [n]; · exact m.same q (by simp at j ⊢; tauto)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at j; rcases j with rfl | rfl | rfl | rfl | rfl | rfl <;> exact nofun
    · simp [Dict.axes]; tauto
  refine (((join.mul moved).over' _ V (.refl _) (KindZone.all _)).sub ((((f.is x (k x c).1 (k x c).2).on.mono (by simp [E, v])).mul apart).sums' E V' (.refl _)
    (KindZone.all farAxes))).congr fun η e m _ => ?_
  have none {vs : List Var} (h : ∀ v ∈ vs, v.name ∉ [6, 16, 170, 171, 173, 174]) {a} : (furtherK (i + 1) "block").sums (Ex.sums vs a) = Ex.sums vs ((furtherK (i + 1) "block").sums a) :=
    Masks.sums_sums fun v m => by_contra fun c => h v m (Few.find c)
  have t : (furtherK (i + 1) "block").sums (@Spec.triangle _ (KL.Sized.folded B) B) = @Spec.triangle _ (KL.Sized.folded B) B := rfl
  simp (disch := simp [Batch.span, Axis.keyspan, vars_eq]) only [scoreOf, Masks.sums_sub, Masks.sums_sum, no, none, t, Masks.sums_mul, Ex.val_sub, Ex.val_sum, Ex.val_mul, Spec.val_sums,
    Masks.sums_weight, Masks.sums_held, datum, Masks.sums_leaf, Masks.sums_tie, Masks.sums_ofNat, productsBy]
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => congrArg _ ?_) (congrArg (summed _ · e) (funext fun _ => by simp only [Ex.val_mul, Ex.val_sub]; rfl))
  simp only [summed, Ex.val_mul, Spec.val_sums, Finset.mul_sum, Spec.triangle, Dict.entries_eq, Dict.vars, List.map]
  split <;> simp [no, Finset.mul_sum, Ints.held, tok, Batch.token, Nemotron.earlier, update_apply, Batch.span, Batch.card, Batch.slot, Axis.keyspan, Axis.key, Axis.tile, Spec.pos, vars_eq, mul_assoc]
omit near long seats k in
theorem score_under : MaskedIn (furtherK (i + 1) "block") wideAsks (scoreOf B (i + 1)) := by
  intro v m; refine or_iff_not_imp_left.2 fun n => ?_
  have := Few.find n
  have e : ((var keysApart).add (var Axis.key)).vars = [keysApart, Axis.key] := rfl
  obtain ⟨top, name⟩ := v; revert m; unfold scoreOf Spec.triangle
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this; rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> split <;>
    (free_simp [datum, Nemotron.earlier, Dict.vars, List.map, Free.token, e]; simp [Batch.card, Batch.slot, Batch.span, Spec.pos, vars_eq, Axis.tile, Axis.keyspan, Axis.key, KL.Wide.apart])
end Readable.Direct.Broader
