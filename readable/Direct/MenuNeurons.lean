-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The neurons of a kind of block, whose curves are words. -/
import Direct.ZoneNeurons
import Direct.MenuSite
import Direct.MenuKinds
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model Menu
open Ints (held codeFine)
variable [Setting] [M : Outline] {B : Batch} [S : Classy B] {K : Masks} {Z : Zone} {D E : Dict} {i : ℕ} {half : String} {N G A : Axes} {γ : Var} {m : Menu.View}
  {ixs : List Spec.Ix} {cuts : List Axes}
/-- The neurons N stand for the variables of E. -/
theorem Neural.site [Kinded Z m] [Z.Marks N] [U : Usual K] (V : (E ++ Seats.dict B).Valid) (p : E.axes = Readable.bare N)
    (four : ∃ a b, N = a :: b :: inGroup) (group : G ⊆ N ∧ (γ, Readable.bare G) ∈ E) (o : half ∈ ["", "routed_"]) (fresh : ∀ v ∈ E.vars, v.name ≠ 94)
    {l} [Names (Readable.bare N) l] (far : (("three" :: "form" :: "plane" :: "card" :: "slot" :: "span" :: "pos" :: l).map stem).Nodup := by decide +kernel) :
    Neural K Z (E ++ Seats.dict B) i half m.tokens N G γ (Nemotron.tok B E.vars) (Seats.groups B ++ E.map (·.2)) := by
  have : Name (axis "plane42" 43) "plane" := ⟨by decide +kernel, rfl, rfl⟩
  obtain ⟨a, b, e⟩ := four
  refine ⟨V, spells_with E rfl fun _ => id, ?_, fun C q => spans_kind E (p ▸ .rfl) q, Zone.Marks.sized (Z := Z), ⟨_, rfl⟩, ⟨a, b, _, _, e, rfl⟩,
    ⟨group.1, List.mem_append_left _ group.2, ?_⟩, ?_, Usual.exact K E, ?_, fun k n => U.stored i _ ?_⟩
  · rw [Inner.bare_with Z, List.flatten_append, ← p]; exact Seats.axes.append_right _
  · exact Free.tok ▸ List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) group.2)
  · rw [Inner.bare_with Z]; exact Names.nodup _ far
  · rw [U.closed, List.append_nil, Free.tok, Free.token]; exact List.forall_mem_append.2 ⟨by simp [Batch.card, Batch.slot, Batch.span, Spec.pos], fresh⟩
  · revert k half; decide +kernel
/-- The words of a half's curves. -/
def CurveWords (place family : String) (i : ℕ) (half : String) (groups : ℕ) (x : Both) : Prop :=
  x.Reads ⟨.weight, i, "words/" ++ (half ++ "silu")⟩ (.flat s!"{place}/{family}/{half ++ "silu"}" [groups, 3, 43]) ∧
  x.Reads ⟨.weight, i, "words/" ++ (half ++ "times")⟩ (.flat s!"{place}/{family}/{half ++ "times"}" [groups])
omit M S in
theorem SiteWords.curves {w place x n} (h : SiteWords w place i x) (a : ∃ l, ([n, 3, 43], l) ∈ w.arrays ∧ half ++ "silu" ∈ l)
    (b : ∃ l, ([n], l) ∈ w.arrays ∧ half ++ "times" ∈ l) : CurveWords place w.family i half n x :=
  let ⟨_, a, a'⟩ := a; let ⟨_, b, b'⟩ := b; ⟨h.arrays _ a _ a', h.arrays _ b _ b'⟩
variable [Booked] [Menu.Reach] {s : Site.V}
omit S in
/-- **The activation of a half.** -/
theorem Does.siteActivation (n : Neural K Z D i half s.m.tokens N G γ ixs cuts) (o : half ∈ ["", "routed_"]) {gate up} (y u : Spec.Ex)
    (vars : (y.free ⊆ varsOf ixs ∧ u.free ⊆ varsOf ixs) ∧ K.head (96 * y) = none) :
    Does (Site.activation.V s half gate up N G) fun h l => ((∀ v ∈ l, v.Inside) ∧ Bordered h (s.m.tokens ++ N)) ∧
      Tells (fun x => (Fit' K Z x D ∧ CurveWords s.layer s.toAxles.family i half (γ.top + 1) x) ∧ Zoned Z x D gate ((K.sums y).val x.W) ∧ Eqs Z x D up ((K.sums u).val x.W)) l
        (neuronNames i half) (Fires K i half γ ixs y u) [K.tab (neuronTab i half ixs (.on [γ]) y)]
        (NamedOn · ⟨.cell, i, half ++ "h"⟩ cuts (s.m.tokens ++ N) h) := by
  have g : Sized G := ⟨n.sized.1.1.sub fun _ m => List.mem_append_right _ (n.group.1 m), fun v m => n.sized.1.2 v (List.mem_append_right _ (n.group.1 m))⟩
  have g' : Sized (G ++ [three, axis "plane42" 43]) := have b : Bare [three, axis "plane42" 43] := by unfold Bare; decide
    ⟨fitted_append.2 ⟨g.1, b.sized.1⟩, List.forall_mem_append.2 ⟨g.2, b.sized.2⟩⟩
  have short (key) (m : key ∈ ["times", "silu"]) : ¬((half ++ key).endsWith "_eps" ∨ (half ++ key).endsWith "_target") := by
    clear * - o m; revert key half; decide +kernel
  unfold Site.activation.V
  refine .made (makes_siteWords g (short "times" (by simp))) ?_
  rintro _ ⟨τ, rfl, ht⟩
  refine (Does.activationOn n y u vars (makes_siteWords g' (short "silu" (by simp))) ht).bind fun r l ⟨a, b⟩ => .pure ?_
  rw [List.append_nil]
  refine ⟨a, b.mono (fun x k => ⟨⟨k.1.1, fun j le => ⟨?_, fun f lt p lp => ?_⟩⟩, k.2⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩
  · rw [String.append_assoc]; exact (k.1.2.2 [j] (by simpa [InBox] using Nat.lt_succ_of_le le)).trans (by simp [swapped, digits.V]; rfl)
  · rw [String.append_assoc]; simpa [swapped, digits.V] using k.1.2.1 [j, f, p] (by simpa [InBox, lt, lp] using Nat.lt_succ_of_le le)

/-! ## Both halves -/
omit M S [Menu.Reach]
variable {F : Dict} {x : Both} {A : Axes} {a : Tensor.V} {z : Spec.Ex}
/-- A matrix on the axes A, whose columns on are summed: they stand for the variables of F. -/
structure Columns (Z : Zone) (D F : Dict) (on : Axes) (name : String) (n : Nm) (ixs : List Spec.Ix) : Prop where
  booked : ∃ g A, Booked.on name n g A ∧ Spells (F ++ D) ixs g ∧ Z.Marks A ∧ Readable.bare A ⊆ (F ++ D).axes ∧ F.axes ⊆ Readable.bare A
  (valid : (F ++ D).Valid) (summed : (Readable.bare on).Perm F.axes)
theorem Does.columns {on name n} (L : Columns Z D F on name n ixs) : Does (Readable.weight.V name) fun w l => l = [.weight w] ∧ ∀ H tabs,
    Tells H [.weight w] [] (fun _ => True) tabs fun x => Zoned Z x (F ++ D) w ((Spec.Ex.leaf n ixs).val x.W) ∧ Dark Z x w F.axes :=
  let ⟨_, _, b, s, m, p, q⟩ := L.booked
  weight'.mono fun _ _ ⟨e, o, G, _, _, k⟩ => ⟨e, fun _ _ => .weightOn G (o ▸ b) m.sized.2 (k _ _ _ b) (.nil fun _ k =>
    ⟨k.2.on s (Zone.lights fun _ j => .inl (p j)), k.2.off.dark fun _ j => .inl (q j)⟩)⟩
/-- chosen is the choice χ among the live entries of v. -/
def Chooses (K : Masks) (Z : Zone) (D : Dict) (v : Var) (A : Axes) (chosen : Tensor.V) (χ : Spec.Ex) (x : Both) : Prop :=
  ∃ γ c, Gate Z v A γ ∧ Zoned Z x ((v, A) :: D) chosen c ∧ ∀ e, (K.masked v (K.sums χ)).val x.W e = γ e * c e
theorem Columns.site [Outline] [Inner Z m] [Z.Marks A] {on name n g} (b : Booked.on name n g (laidOn m A)) (s : Spells (F ++ D) ixs g)
    (big : (∃ a ∈ A, a.masks ≠ []) ∨ ∀ a ∈ A.head?, 1 < a.size) (V : (F ++ D).Valid) (p : Readable.bare A ⊆ (F ++ D).axes ∧ F.axes ⊆ Readable.bare A)
    (q : (Readable.bare on).Perm F.axes) : Columns Z D F on name n ixs := ⟨⟨g, _, b, s, marks_laidOn big, bare_laidOn (m := m) (A := A) ▸ p⟩, V, q⟩
omit [Booked] in
theorem Chooses.masked {v} (f : Fit' K Z x ((v, A) :: D)) (h : Zoned Z x ((v, A) :: D) a ((K.sums z).val x.W)) : Chooses K Z D v A a z x :=
  ⟨_, _, f.2 _ (.head _), h, fun _ => Masks.val_masked⟩
omit [Booked] in
/-- The mask stands in the rule. -/
theorem Chooses.gated {v y} (no : K.find v = none) (g : Gate Z v A ((K.sums y).val x.W)) (h : Zoned Z x ((v, A) :: D) a ((K.sums z).val x.W)) :
    Chooses K Z D v A a (y * z) x := ⟨_, _, g, h, fun _ => by rw [Masks.masked_none no]; rfl⟩
omit [Setting] [Booked] in
theorem routedTable_tab [Broad.Shape] (B i) : Broad.routedTable B i =
    neuronTab i "routed_" (Nemotron.tok B [Broad.chosen, Sized.group, Llama.member]) (.on [Sized.group]) (1 * Broad.onRouted B i "gate_sums") := rfl
omit [Setting] [Booked] in
theorem summed_pull {vs} (g f : Env → ℤ) (u : ∀ v ∈ vs, ∀ e i, g (Function.update e v i) = g e) (e) :
    Spec.summed vs (fun e => g e * f e) e = g e * Spec.summed vs f e := by
  induction vs generalizing e with
  | nil => rfl
  | cons v vs ih => simp only [Spec.summed, ih (List.forall_mem_cons.1 u).2, u v (.head _), Finset.mul_sum]
omit [Booked] in
theorem Fit'.along {η e} (f : Fit' K Z x F) (m : Match F η e) (up : Z.up) :
    (F.vars.map fun u => (K.masked u 1).val x.W e).prod = if Z.Along F.axes η then 1 else 0 := by
  induction F with
  | nil => exact (if_pos nofun).symm
  | cons q F ih =>
    rw [Dict.vars, List.map_cons, List.map_cons, List.prod_cons, f.2 q (.head _) up η e (m.mono (by simp))]
    exact (congrArg _ (ih (f.mono (by simp)) (m.mono (by simp)))).trans ((ite_zero_mul_ite_zero ..).trans (if_congr List.forall_mem_append.symm rfl rfl))
omit [Booked] in
/-- A sum over the chosen entries and over F. -/
theorem Zoned.picked {v on chosen χ b w} (p : Chooses K Z D v A chosen χ x) (h : Zoned Z x ((v, A) :: F ++ D) b ((K.sums z).val x.W)) {n}
    (k : Zoned Z x ((v, A) :: F ++ D) w ((Spec.Ex.leaf n ixs).val x.W) ∧ Dark Z x w (Dict.axes ((v, A) :: F))) (V : Dict.Valid ((v, A) :: F ++ D))
    (s : (Readable.bare on).Perm (Dict.axes ((v, A) :: F))) (f : Fit' K Z x F) (apart : ∀ u ∈ F.vars, u ∉ χ.free) :
    Zoned Z x D (Tensor.summed.V (chosen * b * w) on) ((K.sums (.sum v (χ * (z * .leaf n ixs).sums F.vars))).val x.W) := by
  obtain ⟨γ, c, g, p, e⟩ := p
  have q := (p.mono (E := (v, A) :: F ++ D) (by simp)).mul h
  have nd : (v :: F.vars).Nodup := (V.sub (List.sublist_append_left ((v, A) :: F) D)).vars
  refine (Zoned.sums (γ := fun e => γ e * (F.vars.map fun u => (K.masked u 1).val x.W e).prod) ((v, A) :: F) (q.mul k.1) V s (.right q.fair k.2)
    fun up η e m => ?_).congr fun _ _ _ _ => Finset.sum_congr rfl fun i _ => ?_
  · rw [g up η e (m.mono (by simp)), f.along (m.mono (List.subset_cons_self ..)) up, ite_zero_mul_ite_zero, one_mul]
    exact if_congr List.forall_mem_append.symm rfl rfl
  · rw [Masks.val_masked, Masks.sums_mul, Ex.val_mul, ← mul_assoc, ← Masks.val_masked, val_sums_sums nd.of_cons, ← summed_pull ((K.masked v (K.sums χ)).val x.W)]
    · congr 1; funext e'; simp only [e, Masks.sums_mul, Masks.sums_leaf, Ex.val_mul]; ring
    refine fun u j e i => Ex.val_free _ fun w m => Function.update_of_ne ?_ ..
    rintro rfl; revert m; unfold Masks.masked; cases K.find v
    · exact fun m => apart _ j (Masks.free_sums _ m)
    · exact fun m => (List.mem_cons.1 m).elim (fun e => nd.notMem (e ▸ j)) fun m => apart _ j (Masks.free_sums _ m)
variable [M : Outline] [Menu.Reach] {s : Site.V} {plain routed chosen : Tensor.V} {N' G' : Axes} {wixs : List Spec.Ix}
/-- **The dense neurons**, on the features z. -/
theorem Does.plainHalf (n : Neural K Z D i "" s.m.tokens N (N.take 2) γ ixs cuts) (ne : F ≠ [])
    (L : ∀ key ∈ ["gate", "up"], Columns Z D F (Menu.coded codeFine) s!"{s.layer}/{s.toAxles.family}/{key}" ⟨.weight, i, key⟩ wixs)
    (vars : ∀ v ∈ z.free ++ varsOf wixs, v ∉ F.vars → v ∈ varsOf ixs) : let line key := (z * Ints.weight i key wixs).sums F.vars
    Does (Site.halves.V s plain routed chosen N N' G').1 fun h l => ((∀ v ∈ l, v.Inside) ∧ Bordered h (s.m.tokens ++ N)) ∧
      Tells (fun x => (Fit' K Z x (F ++ D) ∧ CurveWords s.layer s.toAxles.family i "" (γ.top + 1) x) ∧ Zoned Z x (F ++ D) plain ((K.sums z).val x.W)) l
        (neuronNames i "") (Fires K i "" γ ixs (line "gate") (line "up")) [K.tab (neuronTab i "" ixs (.on [γ]) (line "gate"))]
        (NamedOn · ⟨.cell, i, "" ++ "h"⟩ cuts (s.m.tokens ++ N) h) := by
  intro line
  have sub key : (line key).free ⊆ varsOf ixs := fun v m => let m := Free.sums.1 m; vars v m.1 m.2
  have a := L "gate" (by simp); have b := L "up" (by simp)
  unfold Site.halves.V Site.weight.V
  refine .assoc (.assoc (.one (.columns a) fun g hg => .pure_bind (.pure_bind (.assoc (.assoc (.one (.columns b) fun u hu => .pure_bind (.pure_bind
    ((siteActivation n (by simp) (line "gate") (line "up") ⟨⟨sub _, sub _⟩, ?_⟩).mono fun h l ⟨p, q⟩ => ⟨⟨?_, p.2⟩, ?_⟩))))))))
  · cases F; exacts [absurd rfl ne, rfl]
  · exact List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, p.1⟩⟩
  have one {x w key} (L : Columns Z D F (Menu.coded codeFine) s!"{s.layer}/{s.toAxles.family}/{key}" ⟨.weight, i, key⟩ wixs) (f : Fit' K Z x (F ++ D))
      (h : Zoned Z x (F ++ D) plain ((K.sums z).val x.W)) (k : Zoned Z x (F ++ D) w ((Spec.Ex.leaf ⟨.weight, i, key⟩ wixs).val x.W) ∧ Dark Z x w F.axes) :
      Zoned Z x D (Tensor.summed.V (plain * w) (Menu.coded codeFine)) ((K.sums (line key)).val x.W) :=
    .sumsK F (z := z * Ints.weight i key wixs) (h.mul k.1) L.valid L.summed (.right h.fair k.2) (f.mono (by simp))
  exact ((hg _ _).append (fun _ => id) (fun _ => id) ((hu _ _).append (fun _ => id) (fun _ => id) (q.mono (fun x k =>
    ⟨⟨k.1.1.1.1.mono (by simp), k.1.1.1.2⟩, one a k.1.1.1.1 k.1.1.2 k.1.2, (one b k.1.1.1.1 k.1.1.2 k.2).1⟩) .rfl (fun _ _ => .rfl) fun _ => id))).mono
    (fun _ => id) .rfl (by simp) fun _ => id
/-- **The neurons of the chosen experts**, on the features z. -/
theorem Does.routedHalf [Fact Sane] {v χ} (n : Neural K Z D i "routed_" (kindView s.layer s.toAxles.family "experts").tokens N' G' γ ixs cuts)
    (L : ∀ key ∈ ["routed_gate", "routed_up"], Columns Z D ((v, A) :: F) (owner :: s.toAxles.experts ++ Menu.coded codeFine) s!"{s.layer}/{s.toAxles.family}/{key}" ⟨.weight, i, key⟩ wixs)
    (vars : ∀ u ∈ χ.free ++ (z.free ++ varsOf wixs), u ≠ v → u ∉ F.vars → u ∈ varsOf ixs) (apart : ∀ u ∈ F.vars, u ∉ χ.free)
    (st : K.stored ⟨.cell, i, "routed_gate_sums"⟩) :
    let line key := Spec.Ex.sum v (χ * (z * Ints.weight i key wixs).sums F.vars); let gate := held i "routed_gate_sums" ixs
    let T := (kindView s.layer s.toAxles.family "experts").tokens
    Does (Site.halves.V s plain routed chosen N N' G').2 fun h l => ((∀ v ∈ l, v.Inside) ∧ Bordered h (T ++ N')) ∧
      Tells (fun x => ((Fit' K Z x (F ++ D) ∧ CurveWords s.layer s.toAxles.family i "routed_" (γ.top + 1) x) ∧ Zoned Z x (F ++ D) routed ((K.sums z).val x.W)) ∧
          Chooses K Z D v A chosen χ x) l (⟨.cell, i, "routed_gate_sums"⟩ :: neuronNames i "routed_")
        (fun x => x.Zero (K.rule (gate - line "routed_gate")) ∧ Fires K i "routed_" γ ixs (1 * gate) (line "routed_up") x)
        [K.tab (neuronTab i "routed_" ixs (.on [γ]) (1 * gate))] (NamedOn · ⟨.cell, i, "routed_" ++ "h"⟩ cuts (T ++ N') h) := by
  intro line gate T
  have sub key : (line key).free ⊆ varsOf ixs := fun u m => let m := Free.inSum.1 m; (List.mem_append.1 m.1).elim
    (fun j => vars u (List.mem_append_left _ j) m.2 fun k => apart u k j) fun j => let j := Free.sums.1 j; vars u (List.mem_append_right _ j.1) m.2 j.2
  have a := L "routed_gate" (by simp); have b := L "routed_up" (by simp); have sA := n.spans _ .rfl
  unfold Site.halves.V Site.weight.V
  refine .made (P := (· = { s with m := kindView s.layer s.toAxles.family "experts" })) (makes_view.bind fun _ e => .pure (e.1 ▸ rfl)) ?_
  rintro _ rfl
  refine .assoc (.assoc (.one (.columns a) fun g hg => .pure_bind (.pure_bind (.one (.storedOn ⟨.cell, i, "routed_gate_sums"⟩ cuts n.sized.1.1) fun y hy =>
    .assoc (.assoc (.one (.columns b) fun u hu => .pure_bind (.pure_bind ((siteActivation (s := { s with m := _ }) n (by simp) (1 * gate) (line "routed_up")
      ⟨⟨.refl _, sub _⟩, rfl⟩).mono fun h l ⟨p, q⟩ => ⟨⟨?_, p.2⟩, ?_⟩))))))))
  · exact List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, p.1⟩⟩⟩
  have one {x w key} (k : Zoned Z x ((v, A) :: F ++ D) w ((Spec.Ex.leaf ⟨.weight, i, key⟩ wixs).val x.W) ∧ Dark Z x w (Dict.axes ((v, A) :: F)))
      (f : Fit' K Z x (F ++ D)) (h : Zoned Z x (F ++ D) routed ((K.sums z).val x.W)) (p : Chooses K Z D v A chosen χ x) :
      Zoned Z x D (Tensor.summed.V (chosen * routed * w) (owner :: s.toAxles.experts ++ Menu.coded codeFine)) ((K.sums (line key)).val x.W) :=
    .picked p (h.mono (List.subset_cons_self ..)) k a.valid a.summed (f.mono (by simp)) apart
  have laid : Covers cuts (Readable.bare (T ++ N')) :=
    ⟨n.laid.nodup_iff.2 n.far.of_cons.of_cons.of_cons, n.laid.subset, fun _ m _ => n.laid.symm.subset m⟩
  exact ((hg _ _).append (fun _ => id) (fun _ => id) (.keptK n.valid (line "routed_gate") n.spells hy laid sA ⟨st, n.exact, sub _⟩
    (fun x k => ⟨k.1.1.1.1.mono (by simp), (one k.2 k.1.1.1.1 k.1.1.2 k.1.2).1⟩) ((hu _ _).append (fun _ => id) (fun _ => id) (q.mono (fun x k =>
    ⟨⟨k.1.1.1.1.1.1.mono (by simp), k.1.1.1.1.1.2⟩, (k.1.2.on n.spells sA.1).congr fun _ _ _ _ => (one_mul _).symm,
      (one k.2 k.1.1.1.1.1.1 k.1.1.1.1.2 k.1.1.1.2).1⟩) .rfl (fun _ _ => .rfl) fun _ => id)))).mono (fun _ => id) .rfl
    (fun _ _ => by simp only [true_and]; rfl) fun _ => id
end Readable.Direct
