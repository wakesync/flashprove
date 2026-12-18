-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The walk along a text. -/
import Direct.MenuMambaSteps
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Readable.Direct.Super
open KL.Super (upTo gaining logStep fading lighter Lower Doubling)
open KL.Super.MambaRules (coming carried age)
open KL.Super.Hybrid (head)
open Nemotron (tok cell Pieces)
variable [Setting] [Booked] [M : Outline] [Bd : Hybrid.Bounds] [Super.Hybrid.Shape] [S : Scene] [Classy S.B] [G : Geo] [C : Closed] {K : Masks} {Z : Zone} {H : Known}
  {w : String → Tensor.V} {i f : ℕ} {back : Behind.V} {m : Menu.View} [Kit K] [Zn Z] [Kinded Z m] {s : Part.V} {x : Both} {D : Dict} {c : Spec.Cell} {tabs : List Tab}
  {t : Grid.V} {a last : Tensor.V} {z : Spec.Ex}
theorem lowered_eq : lowered fading Hybrid.far = S.curve fading ∧ lowered lighter Hybrid.far = S.curve lighter := by
  rw [← G.far, Scene.curve, Scene.curve]; cases S.far <;> exact ⟨rfl, rfl⟩
theorem Tending.forIn {α g} {A : Berth K Z D t c g} {k : α → RV Unit} {L zs} (h : List.Forall₂ (fun y z => Tending A H (k y) [] { zero := [z] } {} fun _ _ => True) L zs) :
    Tending A H (forIn L PUnit.unit fun y _ => k y >>= fun _ => Pure.pure (ForInStep.yield PUnit.unit)) [] { zero := zs } {} fun _ _ => True := by
  induction h with
  | nil => exact Tending.pure fun _ _ _ => trivial
  | cons p _ ih => rw [List.forIn_cons]; have := Tending.step (k := fun _ => _) p ih; exact Does.assoc this
theorem lower {L : Lower} {y} (h : Powers Z x D t c f (S.curve L) y) (u : SitsOn Z x D t c) (e : L = fading ∨ L = lighter) : ∃ φ ψ,
    Zoned Z x D (Power.lower.V y L Hybrid.far).1 φ ∧ Zoned Z x D (Power.lower.V y L Hybrid.far).2 ψ ∧ ∀ e, φ e + ψ e = (S.out L c f).val x.W e ∧ (S.far = false → ψ e = 0) := by
  rw [← G.far]; unfold Power.lower.V Scene.out; unfold Scene.curve at h
  cases z : S.far <;> simp only [z, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false] at h ⊢
  · exact ⟨_, _, h.value, .ofNat, by simp⟩
  have p := u.pick (f := L.laid.stepAt f) (P := upTo (2 ^ L.laid.coarse)) (vs := y.steps.mapIdx fun i _ => L.short i) (v := L.short)
    (by have := h.steps.2; simpa [upTo, Doubling.octaveAt] using this) fun j le => by simp [h.steps.1, length_markers, Nat.lt_succ_of_le le]
  rw [← h.steps.1] at p
  exact ⟨_, _, ((h.byOctave _).1.mul h.within.1).add ((h.byOctave _).1.mul p), (h.byOctave _).1, fun e => ⟨by simp [Lower.out, add_assoc], nofun⟩⟩
theorem previous {φ} (F : Fitting K Z x) (b : Is x (G.keyed ++ atG []) last ((K.sums S.back).val x.W)) (h : Zoned Z x onHeads a φ)
    (e : ∀ e, φ (e ∘ G.σ) = (K.sums z).val x.W e) : Zoned Z x onHeads (Tensor.summed.V (last * Hybrid.earlier.V a) keys) ((K.sums (S.previous z)).val x.W) := by
  have p := ((b.on (Z := Z)).mono (E := G.keyed ++ onHeads) (by part_of)).mul (h.earlier (still _))
  rw [Scene.previous, ← G.vars]
  exact Zoned.sumsK G.keyed (p.congr (g := (K.sums (S.back * z)).val x.W) fun _ _ _ _ => by simp [e]) (Dict.valid _) (by rw [bare_eq Names.bare, G.axes]) (.free p.fair keys_free) F.fit
theorem own_vals {e} : vals (e ∘ G.σ) (S.own i).ixs = vals e (S.old i).ixs := (G.earlier [head] e (by simp)).symm
theorem own_table : (S.own i).table = (S.old i).table := rfl
theorem deep_earlier {e k} : (S.deep (S.own i) k).val x.W (e ∘ G.σ) = (S.deep (S.old i) k).val x.W e := by unfold Scene.deep; split <;> simp [own_vals, own_table]
theorem pick_earlier {e} {P : Pieces} {v} : (P.pick (S.own i) f v).val x.W (e ∘ G.σ) = (P.pick (S.old i) f v).val x.W e := by simp [Pieces.pick, own_vals, own_table]
theorem coming_earlier {e k} : (coming (S.own i) k).val x.W (e ∘ G.σ) = (coming (S.old i) k).val x.W e := pick_earlier
theorem walk_rule (T : AtHeads K Z s (S.own i)) (B : Behinds K H back) {a b c d e : Tensor.V} {now before : Spec.Ex} {first : ℤ}
    (fr : (∀ v, v ∈ now.free ↔ v ∈ tv [head]) ∧ before.free ⊆ Spec.varsOf (S.earlier [head])) {H' : Known} (k : ∀ x, T.Has x → H' x → (H x ∧ Fitting K Z x) ∧
      FormOn s.grid b ∧ (a.Fair ∧ b.Fair ∧ c.Fair) ∧ Zoned Z x onHeads (a + b + c) ((K.sums now).val x.W) ∧
      (∃ φ, Zoned Z x onHeads d φ ∧ ∀ e, φ (e ∘ G.σ) = (K.sums before).val x.W e) ∧ Zoned Z x onHeads e fun _ => first) :
    Tending T H' (Part.rule.V s (a + b + c - Tensor.summed.V (back.last * Hybrid.earlier.V d) keys - e * back.opening)) []
      { zero := [now - S.previous before - .num first * S.opening] } {} fun _ _ => True := by
  refine .rule rfl _ ⟨.sub Masks.head_sub, fun v => ?_⟩ fun x u q => ?_
  · rw [Free.sub, Free.sub, List.mem_append, List.mem_append, fr.1, Scene.previous, Free.sums, Free.mul, List.mem_append, among fr.2]; revert v; vars
  obtain ⟨p, form, ⟨k₁, k₂, k₄⟩, k₃, ⟨_, k₅, k₆⟩, k₇⟩ := k x u q
  have k₈ := previous p.2 (B.last x p.1) k₅ k₆; have k₉ := ((B.opening x p.1).on (Z := Z)).mono (E := onHeads) (by part_of)
  exact ⟨by lit_at η e u j; simp, (((((form.wears k₂).add_right k₁).add_left k₄).sub_left k₈.fair)).sub_left (k₇.mul k₉).fair⟩
theorem free_deep {k} : (S.deep c k).free ⊆ Spec.varsOf c.ixs := by unfold Scene.deep; split <;> vars
theorem free_out {L k} : (S.out L c k).free ⊆ Spec.varsOf c.ixs := by unfold Scene.out Lower.out; split <;> vars
theorem walk_free : let now l := ∀ v, v ∈ Spec.Ex.free l ↔ v ∈ tv [head]; let before l := Spec.Ex.free l ⊆ Spec.varsOf (S.earlier [head])
    (now (Super.MambaRules.beside S.m (S.now i ++ [S.sunk i])) ∧ before (Super.MambaRules.beside S.m (S.before i ++ [0, S.deep (S.old i) 0]))) ∧
    (now (Super.MambaRules.beside S.m (S.now i)) ∧ before (Super.MambaRules.beside S.m (S.before i))) ∧ now (S.sunk i) ∧ before (S.deep (S.old i) 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, free_deep⟩ <;>
    simp only [Super.MambaRules.beside, Scene.now, Scene.before, Scene.sunk, List.cons_append, List.nil_append, List.zipWith, Super.MambaRules.jumps, Ex.total, List.foldr] <;>
    frees [among free_deep, among free_out, tv, Super.MambaRules.total, age, Super.MambaRules.length, carried, coming, Doubling.under, Doubling.byOctave, Pieces.pick,
      Pieces.value, Scene.heads, Scene.own, Scene.old, Scene.steps, Scene.weighed, Scene.gains, Super.entry, Super.MambaRules.stateAt]
def walkRules (i : ℕ) : Rules := { zero := Super.MambaRules.jumps.entry (S.own i) 32 ++ ((upTo 3).entry (S.own i) 41 ++ (S.products i ++ S.walk i)) }
set_option hygiene false in
local macro "walk_at" : tactic => `(tactic| (
  obtain ⟨⟨⟨_, _, d₁, d₂, d₃⟩, _, _, w₁, w₂, w₃⟩, un, dz, a₀, a₁, a₂⟩ := facts x u ⟨k.1.1.1.2, k.1.1.2⟩
  have p := h x k.1.1.1.1; have hi := p.2.2.2.2.2; have jz := k.1.2.1; have jf : FormOn s.grid jump := k.1.2.2; have v : SitsOn Z x onHeads s.grid (S.own i) := u.2
  simp only [List.map, weighed.V, added.V, List.zipWith, List.foldl]
  refine ⟨⟨k.1.1.1.1, p.2.1⟩, by form_on, ⟨Zoned.fair (Z := Z) (x := x) (D := onHeads) (by lit), Zoned.fair (Z := Z) (x := x) (D := onHeads) (by lit),
    Zoned.fair (Z := Z) (x := x) (D := onHeads) (by lit)⟩, ?_, ⟨_, by lit, fun e => ?_⟩, by lit_at η e u j; simp; try ring⟩
  · lit_at η e u j
    have d₄ := d₃ e; have w₄ := w₃ e
    simp [Super.MambaRules.beside, Scene.now, Scene.sunk, Super.MambaRules.total, age, Super.MambaRules.length, Doubling.under, ← d₄.1, ← w₄.1, d₄.2, w₄.2]
    try ring
  · simp [Super.MambaRules.beside, Scene.before, carried, own_vals, own_table, deep_earlier, pick_earlier, coming]
    try ring))
set_option maxHeartbeats 1600000 in
theorem recurrence (T : AtHeads K Z s (S.own i)) (F : StateAt s) (b : Behinds K H back) {argument height high} (tab : K.tab (S.stepTab i) ∈ tabs ∧ K.tab (S.weightTab i) ∈ tabs)
    (h : ∀ x, H x → T.Has x ∧ Fitting K Z x ∧ Weighted K Z w x ∧ Zoned Z x onHeads argument ((K.sums S.argument).val x.W) ∧
      Zoned Z x onHeads height ((S.exponent i 0 + .num (2 ^ 22 * 44) : Spec.Ex).val x.W) ∧ Zoned Z x onHeads high (((S.gains i).plane 184).val x.W)) :
    Does (recurrence.V m w s back argument height high) fun y l => Spoken H l [cell i "mamba/steps/step_words", cell i "mamba/steps/weight_words"]
      (Told K ((S.stepTab i).own ++ ((S.weightTab i).own ++ walkRules i)) {}) tabs fun x => Zoned Z x onHeads y.1 ((K.sums (S.stride i 17)).val x.W) ∧
        Zoned Z x onHeads y.2.1 ((K.sums (S.stride i 25)).val x.W) ∧ Zoned Z x (onHeads [edgeD]) y.2.2 ((K.sums (S.edges i)).val x.W) := by
  unfold Hybrid.recurrence.V
  simp only [lowered_eq, below_eq, show jumps = Super.MambaRules.jumps from rfl]
  have ok L (e : L = fading ∨ L = lighter) : Fits (S.curve L).octaves ∧ 0 < (S.curve L).coarse ∧ (S.curve L).coarse + (S.curve L).read ≤ 22 := by
    unfold Scene.curve; rcases e with rfl | rfl <;> cases S.far <;> decide +kernel
  refine (headWords K Z (S.steps i) i "mamba/steps/step_words" (if S.far then 163 else 155) 1 rfl (by unfold Scene.curve; cases S.far <;> decide +kernel)).bind
    fun t l₀ ⟨L, N, wd, A⟩ => ?_
  refine Does.bind (Tending.curve (p := Part.part.V t "log") (S := A) (H := H) (z := S.argument) N.fielded.left.part (by decide +kernel)
    ⟨by vars, fun x _ k => (h x k).2.2.2.1⟩) fun y l₁ T₁ => ?_
  refine Does.bind (Tending.doubling (S := A) (H := fun x => H x ∧ Zoned Z x onHeads y ((logStep.out (S.steps i) 0).val x.W) ∧ y.axes ⊆ Grid.axes.V t.grid)
    (z := logStep.out (S.steps i) 0 + S.rate) (f := 78) ((N.fielded.right (by unfold Scene.curve; cases S.far <;> decide +kernel)).at (by decide +kernel)) (ok _ (.inl rfl))
    ⟨by vars, fun x _ k => ?_⟩) fun decay l₂ T₂ => ?_
  · have := k.2.1; have := (h x k.1).2.2.1.heads "rate" (by simp); lit_at η e u j; simp [Scene.rate]
  refine (headWords K Z (S.weighed i) i "mamba/steps/weight_words" (if S.far then 117 else 109) 1 rfl (by unfold Scene.curve; cases S.far <;> decide +kernel)).bind
    fun t' l₃ ⟨L', N', wd', A'⟩ => ?_
  let U x := Laid A x ∧ Powers Z x onHeads t.grid (S.steps i) 78 (S.curve fading) decay
  refine Does.bind (Tending.doubling (S := A') (H := fun x => H x ∧ U x) (z := (S.curve fading).argument (S.steps i) 78 - S.rate +
    (S.exponent i 0 + .num (2 ^ 22 * 44)) - S.deep (S.own i) 4) N'.fielded (ok _ (.inr rfl)) ⟨?_, fun x _ k => ?_⟩) fun weight l₄ T₄ => ?_
  · unfold Scene.deep; split <;> vars
  · have := k.2.2.argument.1; have := (h x k.1).2.2.1.heads "rate" (by simp); have := (h x k.1).2.2.2.2.1; have := (F.deep (h x k.1).1.2).2
    lit_at η e u j; simp [Scene.rate]
  let U' x := Laid A' x ∧ Powers Z x onHeads t'.grid (S.weighed i) 0 (S.curve lighter) weight
  refine Does.mono (Q := fun y l => Tends T (fun x => (H x ∧ U x) ∧ U' x) l [] (walkRules i) {} fun x => Zoned Z x onHeads y.1 ((K.sums (S.stride i 17)).val x.W) ∧
    Zoned Z x onHeads y.2.1 ((K.sums (S.stride i 25)).val x.W) ∧ Zoned Z x (onHeads [edgeD]) y.2.2 ((K.sums (S.edges i)).val x.W)) ?_ fun y l₅ T₅ => ?_; swap
  · rw [← List.append_assoc l₁, ← List.append_assoc l₀, ← List.append_assoc l₃]
    refine ((tended L (T₁.append T₂) wd (fun x k => ⟨(h x k).2.1.fit, fun _ => k⟩) (R := (S.stepTab i).own) (by alike [Scene.stepTab]) fun _ => ⟨_, tab.1, rfl, by simp⟩).append
      (fun _ => id) ((tended L' T₄ wd' (fun x k => ⟨(h x k.1).2.1.fit, fun _ => k⟩) (R := (S.weightTab i).own) (by alike [Scene.weightTab])
        fun _ => ⟨_, tab.2, rfl, by simp⟩).append (fun _ => id) ((Spoken.of T₅).mono (fun x k => ⟨(h x k.1.1).1, k⟩) .rfl fun _ => .rfl))).mono (fun _ => id) .rfl fun x => ?_
    simp only [told_append]; rfl
  refine Tending.pieces' (p := Part.part.V s "jump") (S := T) (R := { zero := (upTo 3).entry (S.own i) 41 ++ (S.products i ++ S.walk i) }) F.jump (by decide +kernel) fun jump => ?_
  refine Tending.pieces' (p := Part.part.V s "coming") (S := T) (R := { zero := S.products i ++ S.walk i }) F.coming (fits_upTo (by decide)) fun _ => ?_
  obtain ⟨same, moved, lost, e⟩ : ∃ a b c, markers (Part.part.V s "coming").grid (41 + (upTo 3).widest) (upTo 3).last = [a, b, c] := ⟨_, _, _, rfl⟩
  have wid := F.width
  have mk x (u : T.Has x) := And.intro (u.2.marker (P := upTo 3) (f := 41) (k := 0) (by simp [upTo]; omega) (by decide)) (And.intro
    (u.2.marker (P := upTo 3) (f := 41) (k := 1) (by simp [upTo]; omega) (by decide)) (u.2.marker (P := upTo 3) (f := 41) (k := 2) (by simp [upTo]; omega) (by decide)))
  have fm := form_markers (t := s.grid) (f := 41 + (upTo 3).widest) (k := (upTo 3).last) (by decide)
  erw [e] at mk fm ⊢
  obtain ⟨-, e1, e2, e3, e4, -, e5, e6, e7, e8, e9, e10, e11, -⟩ := by simpa only [List.forall_mem_cons] using F.field
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, G.bits.1, List.forall_mem_cons, List.getElem!_cons_zero, List.getElem!_cons_succ] at mk fm ⊢
  simp (disch := omega) only [Tensor.top.V, from_run, bits_run, List.length_map, List.length_range, Nat.reduceSub, Nat.reduceAdd, add_zero]
  obtain ⟨f₀, f₁, f₂, -⟩ := fm
  have tp := T.plain
  refine Tending.step (R := { zero := S.products i }) (R' := { zero := S.walk i }) (Tending.forIn (k := fun x : Tensor.V × Tensor.V => Grid.zeroProduct.V s.grid x.1 x.2) ?_) ?_
  · refine .cons (.product _ ⟨.mul, by vars⟩ fun x u k => ?_) (.cons (.product _ ⟨.mul, by vars⟩ fun x u k => ?_) (.cons (.product _ ⟨.mul, by vars⟩ fun x u k => ?_)
      (.cons (.product _ ⟨.mul, by vars⟩ fun x u k => ?_) (.cons (.product _ ⟨.mul, by vars⟩ fun x u k => ?_) (.cons (.product _ ⟨.mul, by vars⟩ fun x u k => ?_) .nil)))))
    · have u : SitsOn Z x onHeads s.grid (S.own i) := u.2
      exact ⟨_, _, .run u (by omega), u.marker (P := Super.MambaRules.jumps) (f := 32) (k := 0) (by simp [Super.MambaRules.jumps]; omega) (by decide), by simp⟩
    all_goals obtain ⟨a₀, a₁, a₂⟩ := mk x u; have := k.1.2.1; have : SitsOn Z x onHeads s.grid (S.own i) := u.2; exact ⟨_, _, by lit, by lit, by simp [coming]⟩
  have val x (u : T.Has x) : (∀ cut ≤ 25, Zoned Z x onHeads (Tensor.from.V (s.grid.run 85 39) cut + Tensor.from.V (s.grid.run 124 39) cut - 2 ^ (36 - cut))
      ((Super.MambaRules.total (S.own i) cut).val x.W) ∧ Zoned Z x onHeads (Tensor.from.V (s.grid.run 85 39) cut - 2 ^ (36 - cut) * same +
        Tensor.from.V (s.grid.run 124 39) (cut + 8) - 2 ^ (28 - cut) * (1 - same)) ((carried (S.own i) cut).val x.W)) := fun cut le => by
    obtain ⟨a₀, a₁, a₂⟩ := mk x u; have := u.2
    simp (disch := omega) only [from_run]
    constructor <;> lit_at η e u j
    · simp [Super.MambaRules.total]
    · simp [carried, coming, show 124 + (cut + 8) = 132 + cut by omega, show 39 - (cut + 8) = 31 - cut by omega]
  refine Tending.same (Tending.step (R := { zero := S.walk i }) (R' := {}) ?_ (.made b.number fun n hn => .made (makes_counting Names.bare) fun cnt hc => .pure fun x u k => ?_))
    .rfl (by alike []) .rfl
  swap
  · have H' := k.1.1.1.1; obtain ⟨a₀, a₁, a₂⟩ := mk x u; have := u.2
    have st cut (le : cut ≤ 25) := ((val x u cut le).1.sub (previous (h x H').2.1 (b.last x H') (val x u cut le).2 (z := carried (S.old i) cut)
      fun e => by simp [carried, coming_earlier, own_vals, own_table]))
    have fin : finer = S.fine := by rw [finer, Scene.fine, G.far]
    simp (disch := omega) only [from_run] at st
    refine ⟨?_, ?_, ?_⟩
    · exact (st (17 - finer) (by omega)).congr fun _ _ _ _ => by simp [Scene.stride, fin]
    · exact (st (25 - finer) (by omega)).congr fun _ _ _ _ => by simp [Scene.stride, fin]
    have := ((hn x H').on (Z := Z)).mono (E := onHeads [edgeD]) (by part_of); have := u.2.mono (E := onHeads [edgeD]) (by part_of)
    have : Is x (onHeads [edgeD]) cnt ((Spec.Ex.tie (var Super.Axis.edge) (num 1)).val x.W) := .shows hc fun η e m => by
      have : e Super.Axis.edge ≤ 1 := m.ok _
      rw [← m.get (v := Super.Axis.edge) (by simp)]; obtain z | z := Nat.le_one_iff_eq_zero_or_eq_one.1 this <;> simp [z]
    lit_at η e u j; simp [Scene.edges, age, Super.MambaRules.length]
  simp only [List.map, List.scanl_cons, List.scanl_nil, List.getElem!_cons_zero, List.getElem!_cons_succ]
  simp only [Nat.reduceAdd, show 41 + (10 + S.m + 1 + 1) = 53 + S.m by omega, show 53 + S.m + (10 + S.m + 1 + 1) = 65 + 2 * S.m by omega,
    show 65 + 2 * S.m + 3 = 68 + 2 * S.m by omega, show 68 + 2 * S.m + 2 = 70 + 2 * S.m by omega, show 70 + 2 * S.m + 3 = 73 + 2 * S.m by omega]
  have dp : FormOn s.grid (depth.V s) := by unfold depth.V; form_on
  have facts x (u : T.Has x) (k : U x ∧ U' x) := And.intro (And.intro (lower k.1.2 k.1.1.2.2 (.inl rfl)) (lower k.2.2 k.2.1.2.2 (.inr rfl)))
    (And.intro (k.2.2.byOctave fun x => if x.1 < 10 then 1 else 0).1 (And.intro (F.deep u.2).1 (mk x u)))
  rw [← G.far] at facts ⊢; rw [Scene.walk]
  cases z : S.far <;> simp only [z, if_true, if_false, Bool.false_eq_true, List.dropLast, List.drop] at facts ⊢
  · refine Tending.forIn (.cons (walk_rule T b walk_free.1 fun x u k => ?_) .nil)
    walk_at
  · refine Tending.forIn (.cons (walk_rule T b walk_free.2.1 fun x u k => ?_) (.cons (walk_rule T b walk_free.2.2 fun x u k => ?_) .nil)) <;> walk_at
end Readable.Direct.Mamba
