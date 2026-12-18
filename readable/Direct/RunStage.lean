-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Whole stages, for soundness. -/
import Direct.EndStage
import Direct.Lit
import Direct.Spot
import Direct.Large
import Direct.StageEnd
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open Stand List
attribute [local instance] strictWalk
variable [Setting] {X : Course} {Ω : Hashes} {H : List Hashed} {K : ℕ → Prop} {A B : Prop} {d d₁ : Descent.V} {w w₁ : All} {γ : Ghost} {β : Type}
  {ways : List TermV → V (List TermV)} [Fact (KeepsValue ways)]
/-! ## Behind root A -/
theorem Inside.mono (h : Inside γ w₁ d₁ A d w) (g : A → B) : Inside γ w₁ d₁ B d w := { h with firm := h.firm.mono g rfl }
theorem Inside.stands (h : Inside γ w₁ d₁ A d w) : StandsOn (Ground γ w₁ A) d w 0 ∧ ∀ B, Taking (Ground γ w₁ B) d :=
  have t B : Taking (Ground γ w₁ B) d := ⟨fun n q m => (h.serving n q m).takes, fun n q m => (h.serving n q m).tiles⟩
  ⟨⟨h.fine, t _, h.firm.mono id (zero_add _)⟩, t⟩
theorem near_same {d d' : Descent.V} (h : d.Near d') : d'.commitments = d.commitments ∧ d'.copies = d.copies := by
  obtain ⟨_, _, _, _, e⟩ := h; exact ⟨(congrArg (·.commitments) e :), (congrArg (·.copies) e :)⟩
theorem Inside.next (h : Inside γ w₁ d₁ A d w) {d' w'} (n : d.Near d') (s : StandsOn (Ground γ w₁ B) d' w' 0) : Inside γ w₁ d₁ B d' w' :=
  ⟨h.near.trans n, s.1, (near_same n).1 ▸ h.serving, s.2.2.mono id (zero_add _).symm⟩
/-- A new start, at which all that is fixed has its meaning γ'.μ. -/
theorem Inside.anew (h : Inside γ w₁ d₁ A d w) : ∃ γ' : Ghost, γ'.θ = γ.θ ∧ γ'.Fine w ∧ Inside γ' w d A d w ∧
    ∀ B d' w', Inside γ' w d B d' w' → Inside γ w₁ d₁ B d' w' := by
  obtain ⟨γ', l, f, a⟩ := h.firm; have e := l.same.1
  exact ⟨γ', e, f, ⟨.refl, h.fine, fun n q m => e ▸ (h.serving n q m).past l.low.past, γ', .refl, f, e ▸ a⟩, fun _ _ _ ⟨n, x, _, _, k, y, z⟩ =>
    ⟨h.near.trans n, x, (near_same n).1 ▸ h.serving, _, l.trans k, y, e ▸ z⟩⟩
/-- A step of O that leaves the claim's worth. -/
theorem Inside.liftO (h : Inside γ w₁ d₁ A d w) {m : OV β} {P : β → Oracles.V → State → Prop}
    (spec : ∀ μ, Spec m μ w.2.o w.2.s 0 0 fun b _ => P b) : Goes (StateT.lift (fromO m)) d w fun b d' w' => P b w'.2.o w'.2.s ∧ Inside γ w₁ d₁ A d' w' :=
  .lift (wp_mono (h.firm.step (G := fun _ => True) (r' := fun _ => d.owed) fun γ' _ f => wp_mono (f.spec (spec γ'.μ) (d.owed γ.θ))
    fun _ _ ⟨_, _, _, e, p, k⟩ => ⟨(e ▸ p : P _ _ _), _, by simpa using k⟩) fun _ _ q => ⟨q.1, { h with firm := q.2.mono And.left rfl }⟩)
/-- A step of P that gains nothing. -/
theorem Inside.liftP (h : Inside γ w₁ d₁ A d w) {m : V β} {P : β → State → Prop} (spec : w.2.s.Fine → wp m w.2.s fun b s => P b s ∧ Gains w.2.s s 0) :
    Goes (StateT.lift (fromP m)) d w fun b d' w' => P b w'.2.s ∧ Inside γ w₁ d₁ A d' w' :=
  .lift (wp_fromP (wp_mono (spec h.firm.state) fun _ _ q => ⟨q.1, { h with firm := h.firm.still q.2 }⟩))
theorem Inside.descend (h : Inside γ w₁ d₁ A d w) {rules wholes} (good : ∀ a ∈ rules, a.Sound) (good' : ∀ a ∈ wholes, a.1.Good) :
    Goes (descend.V rules wholes #[] ways) d w fun _ d' w' => d'.shared = [] ∧ Inside γ w₁ d₁ (A ∧ (∀ a ∈ rules, a.Zero γ.θ) ∧
      ∀ a ∈ wholes, ∀ η, InRange η → Small (2 ^ a.1.reach) (a.1.val γ.θ (a.1.axes.map η))) d' w' := by
  have ring {A B} (a : A → B) ys y (k : Tested wholes ys y) : Rings (Ground γ w₁ A) (Ground γ w₁ B) ys y := Ground.rings k fun x _ => a x
  by_cases all : (∀ a ∈ rules, a.Zero γ.θ) ∧ ∀ a ∈ wholes, ∀ η, InRange η → Small (2 ^ a.1.reach) (a.1.val γ.θ (a.1.axes.map η))
  · exact (goes_descend (Ground.floor nofun) good good' (ring id) (fun _ _ _ _ => Ground.joins fun a _ => a) h.stands.1).mono
      fun _ _ _ q => ⟨q.2.2, (h.next q.1 q.2.1).mono (⟨·, all⟩)⟩
  refine (goes_descend_fails (I' := Ground γ w₁ False) (θ := γ.θ) (Ground.floor id) (Ground.floor nofun) (Ground.floor id) good good' (fun _ _ k => ⟨ring id _ _ k, ring id _ _ k⟩)
    (fun _ => ⟨Ground.joins fun a _ => a, Ground.joins fun a _ => a, fun ne => Ground.joins fun _ => ne⟩) ((not_and_or.1 all).imp (by simp) fun big => ?_)
    (h.stands.2 _) (h.mono fun _ => trivial).stands.1).mono fun _ _ _ q => ⟨q.2.2, (h.next q.1 q.2.1).mono False.elim⟩
  exact ⟨by rintro rfl; exact big nofun, fun ys y k => Ground.rings k fun _ => big⟩
/-! ## Between stages -/
theorem refers_fill {t : Grid.V} {θ P} (G : t.Fair) (card : t.card.size = cardCount) (free : t.table.hashed = false) (e : θ t.table.id = t.fill P)
    (bits : ∀ η, InRange η → ∀ k < t.table.width, ∀ x, P η k x → Bit x) : t.table.Refers Ω θ := by
  rw [Table.V.Refers, free, if_neg nofun]
  refine ⟨funext fun l => ite_eq_left_iff.2 fun out => .symm ((congrFun e l).trans (dif_neg fun ⟨_, η, r, k, lt, is, _⟩ => out ?_)), fun j1 a j2 b i c n f lane g row x =>
    ⟨?_, fill_padded G e j1 a j2 b i c n (card ▸ f) lane g row x⟩⟩; swap
  · have h {A} (m : A ∈ t.groups) := index_lt r (group_pos G m)
    simp only [Grid.V.groups, mem_cons, forall_eq_or_imp, ← G.sizes.1, ← G.sizes.2.1, ← G.sizes.2.2, G.lanes] at h
    have a := r _ (sizes_pos G).1
    have b := digits_lt ((Nat.div_lt_iff_lt_mul (slots_pos G)).2 h.2.2.2.1) (row_lt (rows_fit G) (Nat.mod_lt (index (t.j2 ++ t.slots) η) (slots_pos G)) lt)
    simp only [is, Grid.V.spot, Slab.shape, Table.V.slab, forall₂_cons, Forall₂.nil, and_true, Grid.V.rows] at b ⊢; omega
  · show Bit (θ t.table.id _); rw [e, Grid.V.fill]; split
    · rename_i h; obtain ⟨η, r, k, lt, -, p⟩ := h.choose_spec; exact bits η r k lt _ p
    · exact .inl rfl
theorem wp_openOn {p Q} (h : (∀ i y, w.1.Has i y → p i) → Q () w) : wp (openOn.V p) w Q := by
  unfold openOn.V; exact wp_bind (wp_get (wp_fromP (wp_require fun k => h fun i _ ⟨_, m, _⟩ =>
    let ⟨_, _, e, _⟩ := lookup_eq_some_iff.1 m; all_eq_true.1 k i (by simp [Assoc.keys, e]))))
theorem owed_reads {θ θ'} (h : d.Fine) (e : ∀ t ∈ d.waiting ++ d.large, ∀ f ∈ t.factors, ∀ i ∈ f.1.reads, θ i = θ' i) : d.owed θ = d.owed θ' := by
  simp only [Descent.V.owed, owed_eq]
  rw [map_congr_left fun t m => congrFun ((forall_mem_append.2 ⟨h.waiting, h.large⟩ t m).val_reads (e t m)) 0]
/-- A table that is clean and has the reference's entries is the reference. -/
theorem agrees {t : Grid.V} {θ θ'} (G : t.Fair) (card : t.card.size = cardCount) (free : t.table.hashed = false) (ref : t.table.Refers Ω θ')
    (clipped : KL.clip (t.table.slab.shape cardCount) (θ t.table.id) = θ t.table.id) (pad : t.Padded θ) (z : t.rows ≠ 0)
    (e : ∀ η, InRange η → ∀ k < t.table.width, t.at θ η k = t.at θ' η k) : θ t.table.id = θ' t.table.id := by
  rw [Table.V.Refers, free, if_neg nofun] at ref; rw [← clipped, ← ref.1]
  refine KL.clip_congr ?_; rintro _ (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨f, _ | ⟨g, ⟨⟩⟩⟩⟩⟩⟩); rename_i n j1 i row lane
  obtain ⟨p, q, u, v⟩ := sizes_pos G; simp only [Table.V.slab] at a b c f
  have lt : row / t.rows < t.table.J2 := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero z)).2 
    (Nat.lt_of_le_pred (Nat.mul_pos v (Nat.pos_of_ne_zero z)) f)
  have box : n < t.card.size ∧ j1 < t.table.J1 ∧ i < t.table.A ∧ row / t.rows < t.table.J2 ∧ lane < 32 := by omega
  simpa only [Nat.div_add_mod] using columns_agree G box (pad _ box.2.1 _ lt _ box.2.2.1 _ box.1 _ box.2.2.2.2)
    (fun j1 a j2 b i c n e l f r x y => (ref.2 j1 a j2 b i c n (card ▸ e) l f r x).2 y) (fun η r _ _ _ => e η r) _ (Nat.mod_lt row (Nat.pos_of_ne_zero z))
theorem Course.Resting.start (h : X.Resting Ω H K A d w γ) {γ' : Ghost} (f : γ'.Fine w₁) (a : γ'.Holds w₁ (d.owed γ'.θ) → B) :
    Ground γ' w₁ B d.readings w₁ d.owed := by rw [Descent.V.readings, h.alone]; exact .start f a
theorem Low.Past.hashed {u v : Low} {μ μ' Ω'} (h : u.Past μ Ω μ' Ω' v) : ∀ x ∈ u.b.hashed, x ∈ v.b.hashed ∧ Ω'.bits x = Ω.bits x :=
  fun x m => (h.choose_spec.1.hashed x m).imp_right Hashes.bits_congr
theorem Low.Past.unsigned {u v : Low} {μ μ' Ω'} (h : u.Past μ Ω μ' Ω' v) : u.unsigned.Past μ Ω μ' Ω' v.unsigned :=
  h.imp fun _ => .imp_left fun l => { l with signs := nofun }
namespace Course.Rest
theorem mono (h : X.Rest Ω H K A d w) (g : X.One → A → B) : X.Rest Ω H K B d w := h.imp fun _ q => { q with holds := fun a b => g b (q.holds a b) }
theorem start (fine : X.γ.Fine X.w) (debt : X.γ.debt) (S : X.w.1.copies = [] ∧ X.w.1.syndromes = [] ∧ X.w.1.regionCopies = [] ∧ ∀ i, X.w.1.rowValues i = none)
    (refs : ∀ i, K i → i ≺ X.γ.base ∧ X.γ.θ i = X.Ref Ω i) (terms : d.Fine)
    (none : d.waiting = [] ∧ d.large = [] ∧ d.constants = [] ∧ d.copies = [] ∧ d.shared = [] ∧ ∀ n, d.commitments n = none) : X.Rest Ω [] K (X.γ.Holds X.w 0) d X.w :=
  have has i y : ¬X.w.1.Has i y := fun ⟨_, m, _⟩ => by simp [S.2.2.2] at m
  ⟨_, .refl, rfl, fine, ⟨by simp [S.2.1], fun i y m => (has i y m).elim, by simp [S.1], by simp [Stages.V.Riding, S.2.2.1], ⟨0, 0, 0, 0, []⟩, by simp [S.1], fun _ => debt⟩, nofun, refs, terms, none.2.2.2.2.1,
    by simp [none], by simp [none], fun i _ y m => (has i y m).elim, by simp [none], by simp [S.1], fun a _ => by simpa [Descent.V.owed, none] using a⟩
variable (h : X.Rest Ω H K A d w)
include h
theorem registerRows {n x} (k : K n) (s : Serves' (X.Ref Ω n) x X.γ.μ X.γ.Ω X.w.2) : Goes (registerRows.V n x) d w fun _ d' w' =>
    d'.commitments = d.commitments.insert n x ∧ X.Rest Ω H K A d' w' := by
  obtain ⟨γ, h⟩ := h; refine .modifyGet ⟨rfl, γ, { h with terms := { h.terms with }, serving := fun m q e => ?_ }⟩
  by_cases c : m = n
  · subst c; obtain rfl : x = q := by simpa using e
    exact ⟨k, s⟩
  · exact h.serving m q (by simpa [c] using e)
theorem narrowRiders : Goes (StateT.lift narrowRiders.V) d w fun _ d' w' => d' = d ∧ X.Rest Ω H K A d' w' :=
  .lift (wp_modifyGet ⟨rfl, h.imp fun _ q => { q with fine := { q.fine with }, between := { q.between with } }⟩)
theorem setPages {pages} {f : Stages.V → ℕ} : Goes (StateT.lift (modifyGet fun s : Stages.V => ((), { s with pages, lastMasks := f s }))) d w fun _ d' w' =>
    d' = d ∧ X.Rest Ω H K A d' w' :=
  .lift (wp_modifyGet ⟨rfl, h.imp fun _ q => { q with fine := { q.fine with }, between := { q.between with } }⟩)
variable (stable : ∀ Ω' : Hashes, (∀ x ∈ H, Ω'.bits x = Ω.bits x) → ∀ i, K i → X.Ref Ω' i = X.Ref Ω i)
include stable
theorem hashRegions {tables} (ok : ∀ t ∈ tables, t.Housable ∧ t.id ≺ X.γ.base) : Goes (StateT.lift (inRegions.V tables true)) d w fun out d₁ w₁ =>
    Goes (StateT.lift (StateT.lift (hashTables.V out false))) d₁ w₁ fun _ d' w' => d' = d ∧
    ∃ Ω' : Hashes, (∀ x ∈ H, Ω'.bits x = Ω.bits x) ∧ X.Rest Ω' (tables.map Table.asHashed.V ++ H) K A d' w' := by
  obtain ⟨γ, h⟩ := h
  refine .lift (wp_mono (wp_hashRegions (pre := []) (r := d.owed γ.θ) h.fine (.inl (h.base ▸ ok))) fun _ _ k => .lift (wp_mono k ?_))
  rintro _ _ ⟨Ω', _, b, _, rfl, s, roots, -, new, -⟩
  have old x (m : x ∈ H) := roots x (h.roots x m).1
  have same x m := (old x m).2.trans (h.roots x m).2; have ref := stable _ same
  exact ⟨rfl, _, same, _, h.later.trans s.later.low.past, h.base, s.fine, h.between.lodge h.fine s.later rfl,
    forall_mem_append.2 ⟨forall_mem_map.2 fun t m => ⟨new t m, rfl⟩, fun x m => ⟨(old x m).1, rfl⟩⟩, fun i k => ref i k ▸ h.refs i k,
    h.terms, h.alone, fun n q m => by rw [ref n (h.serving n q m).1]; exact h.serving n q m, h.reads, h.rows, h.shaped,
    fun one θ' a => h.copies one θ' fun i k => (a i k).trans (ref i k), fun a => h.holds (s.holds a).1⟩
/-- **A stage.** -/
theorem runStage (far : Distant) {closing due laid opens after stays} (C : X.Closes closing due stays)
    (plain : ∀ t ∈ laid, t.Housable ∧ t.id ≺ X.γ.base)
    (weights : ∀ n, (d.commitments n).isSome → stays n) (G : _ → Tabs F → Prop) (reads : ∀ b θ θ', (∀ i, i ≺ X.γ.base → θ i = θ' i) → G b θ → G b θ')
    (inner : ∀ γ w₁ d₁ A d w, Inside γ w₁ d₁ A d w → Goes after d w fun b => Inside γ w₁ d₁ (A ∧ G b γ.θ)) :
    Goes (runStage.V closing due laid opens after [] stays ways) d w fun b d' w' => d'.commitments = d.commitments ∧
      ∃ Ω' : Hashes, (∀ x ∈ H, Ω'.bits x = Ω.bits x) ∧ X.Rest Ω' (laid.map Table.asHashed.V ++ H) (stays ·) (A ∧ G b (X.Ref Ω') ∧
        ∀ η, InRange η → (∀ y ∈ closing, y.Lit (X.Ref Ω') false η) ∧ ∀ a ∈ due, a.val (X.Ref Ω') η = 0) d' w' := by
  obtain ⟨γ, h⟩ := h; have base := h.base
  have ref (Ω' : Hashes) (e : ∀ x, w.Held x → Ω'.bits x = (γ.roots w).bits x) : (∀ x ∈ H, Ω'.bits x = Ω.bits x) ∧ ∀ i, K i → X.Ref Ω' i = γ.θ i :=
    have k x m := (e x (h.roots x m).1).trans (h.roots x m).2; ⟨k, fun i m => (stable _ k i m).trans (h.refs i m).2.symm⟩
  unfold runStage.V
  refine .bind (.lift (wp_mono (wp_beginStage (r := 0) h.fine h.between X.Ref d.owed
    (base ▸ forall_mem_append.2 ⟨forall_mem_map.2 fun y m => let t := C.tables y m; ⟨t.2.2.2.1, t.2.2.2.2.1⟩, plain⟩)
    fun Ω' e => ⟨forall_mem_map.2 fun y m => ((C.tables y m).2.2.2.2.2.1 _).1, fun i lt y m => (ref _ e).2 i (h.rows i lt y m), fun θ k =>
      owed_reads h.terms fun t m f u i v => have := h.reads t m f u i v; (k i (h.refs i this).1).trans ((ref _ e).2 i this)⟩) ?_))
  rintro x w₁ ⟨γ₁, l₁, f₁, begun, -, b₁, last, -, -, seats, ⟨rooting, roots⟩, under, holds⟩
  set Ω₁ := γ₁.roots w₁
  obtain ⟨same, old⟩ := ref Ω₁ fun x m => (rooting x m).2
  have stay i (k : stays i) : γ₁.θ i = X.Ref Ω₁ i := let ⟨a, b⟩ := C.stays i k; let u := under i (base ▸ a)
    (u.2.1 (forall_mem_map.2 fun y m e => b (mem_map.2 ⟨y, m, e⟩))).trans u.1
  have serve n q (m : q ∈ d.commitments n) : stays n ∧ Serves' (X.Ref Ω₁ n) q X.γ.μ X.γ.Ω X.w.2 :=
    ⟨weights n (Option.isSome_of_mem m), stable _ same n (h.serving n q m).1 ▸ (h.serving n q m).2⟩
  refine (inner γ₁ w₁ d _ d w₁ ⟨.refl, h.terms, fun n q m => stay n (serve n q m).1 ▸ (serve n q m).2.past (h.later.trans l₁),
    h.start f₁ fun a => holds (by rwa [zero_add])⟩).then fun b d₂ w₂ I => ?_
  goes; rw [(near_same I.near).2, append_nil]
  have shaped := forall_mem_append.2 ⟨fun y m => (C.tables y m).1.shaped, h.shaped⟩
  refine (I.descend (forall_mem_append.2 ⟨forall_mem_flatMap.2 fun y m => forall_mem_map.2 fun _ u => ((shaped y m).on u).1, fun a m => (C.due a m).1.sound⟩)
    (forall_mem_flatMap.2 fun y m => (shaped y m).wholes)).mono fun _ d₃ w₃ ⟨alone, I⟩ => ?_
  goes; rename_i read
  refine (Goes.forM (fun _ d' w' => d₃ = d' ∧ Ground γ₁ w₁ _ _ w' d₃.owed) ⟨rfl, I.firm⟩ fun _ n _ _ _ _ k => ?_).mono ?_
  · obtain ⟨rfl, k⟩ := k; unfold closeRows.V; goes
    rcases m : d₃.commitments[n]? with _ | q | q | q <;>
      first | exact .fail | exact .lift (wp_mono ((I.serving n _ m).closes k) fun _ _ u => ⟨rfl, u⟩)
  rintro _ _ w₄ ⟨rfl, γ₄, l₄, f₄, a₄, -⟩
  obtain ⟨θ₄, r₄, b₄, -⟩ := l₄.same
  have own y (m : y ∈ closing) : γ₁.ref y.id = X.Ref Ω₁ y.id := (under _ (base ▸ (C.tables y m).2.2.2.2.1)).1
  refine .bind (.lift (wp_openOn fun rows => .bind (.lift (wp_mono (wp_endStage (K := (stays ·)) (r := owed γ₁.θ (d₃.waiting ++ d₃.large)) far f₄
    (begun.later f₁ l₄) (by simpa using last) (fun i y m => (of_decide_eq_true (rows i y m)).imp
      (fun k => ⟨k, by rw [b₄, b₁, base]; exact (C.stays i k).1⟩) fun k => (mem_append.1 k).imp mem_map.1 mem_flatMap.1) seats.free C.nodup
    fun y m => ⟨(C.tables y m).1, (C.tables y m).2.1, fun free => ?_⟩) ?_))))
  · simpa only [Table.V.Refers, Table.V.Columns, Slab.entry, Table.V.slab, r₄, own y m, show y.toGrid.table.hashed = _ from free, Bool.false_eq_true, if_false]
      using ((C.tables y m).2.2.2.2.2.1 Ω₁).1
  rintro zs w₅ ⟨γ₅, l₅, ⟨θ₅, r₅, b₅⟩, f₅, between, a₅, rows, regions, shapes, rights⟩
  have kept := l₄.rooting.trans (Ghost.rooting_low l₅ regions)
  have com := (near_same I.near).1; have l := (l₄.low.trans l₅).past; have b : γ₅.base = X.γ.base := by rw [b₅, b₄, b₁, base]
  have others y (m : y ∈ closing) i (k : i ∈ y.reads) (ne : i ≠ y.id) := ((C.tables y m).2.2.2.2.2.2 i k).resolve_left ne
  refine .bind (Walk.pure (Goes.pure ⟨com, Ω₁, same, γ₅, h.later.trans (l₁.trans l), b, f₅, between,
    forall_mem_append.2 ⟨forall_mem_map.2 fun t m => kept _ (roots t m), fun x m => kept x (rooting x (h.roots x m).1).1⟩,
    fun i k => ⟨b ▸ (C.stays i k).1, by rw [θ₅, θ₄, stay i k]⟩, { I.fine with }, alone, com ▸ serve, fun t m f u i v => ?_, b₅ ▸ rows,
    fun z m => let ⟨_, _, _, q⟩ := shapes z m; q.shaped, fun one θ e obeyed viewed => rights θ obeyed viewed fun y u free T η r lit p j lt => ?_,
    fun a one => ?_⟩))
  · exact (of_decide_eq_true (all_eq_true.1 (all_eq_true.1 (all_eq_true.1 read t m) f u) i v)).2
  · rw [C.forced one Ω₁ y u free _ η r lit (fun i k ne => (Function.update_of_ne ne ..).trans (e i (others y u i k ne))) p j lt, r₅, r₄,
      at_congr (fun _ _ => rfl) (own y u)]
  obtain ⟨⟨⟨clean, hashed, back⟩, g⟩, zero, small⟩ := a₄ (a₅ (by simpa [Descent.V.owed, θ₅, θ₄] using a))
  rw [forall_mem_append, forall_mem_flatMap] at zero; rw [forall_mem_flatMap] at small
  have obeyed y (m : y ∈ closing ++ d.copies) : y.Obeyed γ₁.θ := fun η r lit => ⟨fun a u => (((shaped y m).on u).2 _).1 (zero.1 y m _ (mem_map_of_mem u)) η r lit,
    fun a u => val_atom ▸ (small y m a u η r).mono (pow_le_pow_right₀ one_le_two (by simp only [Atom.V.bound, Bool.false_eq_true, if_false]; split <;> omega))⟩
  have lives y (m : y ∈ closing) := begun.toWithin.lives seats clean (mem_map_of_mem m) (C.tables y m).2.2.2.1
  have kept y (m : y ∈ closing) := (lives_grid (C.tables y m).1.grid (C.tables y m).2.2.1).1 (lives y m).1
  have here y (m : y ∈ closing) η (r : InRange η) : y.Lit γ₁.θ false η := fun lit => have o := obeyed y (mem_append_left _ m) η r lit
    ⟨((kept y m).2.2 η r lit).1, ((kept y m).2.2 η r lit).2, o.1, o.2⟩
  have agree y (m : y ∈ closing) : γ₁.θ y.id = γ₁.ref y.id := by
    cases free : y.hashed; swap; · exact hashed _ (mem_map_of_mem m) free
    obtain ⟨refers, dark⟩ := (C.tables y m).2.2.2.2.2.1 Ω₁
    refine (agrees (C.tables y m).1.grid (C.tables y m).2.2.1 free refers (lives y m).2.1 (kept y m).1 (lives y m).2.2.ne' fun η r => ?_).trans (own y m).symm
    by_cases lit : y.toGrid.live η
    · exact C.forced one _ y m free _ η r lit (fun i k ne => stay i (others y m i k ne)) fun ξ s => here y m ξ s.1
    · exact fun k lt => ((kept y m).2.1 η r lit k lt).trans (dark free η r lit k lt).symm
  have all i (lt : i ≺ X.γ.base) : γ₁.θ i = X.Ref Ω₁ i := by
    by_cases c : i ∈ ids closing
    · obtain ⟨y, m, rfl⟩ := mem_map.1 c; exact (agree y m).trans (own y m)
    · exact ((under i (base ▸ lt)).2.1 (forall_mem_map.2 fun y m e => c (mem_map.2 ⟨y, m, e⟩))).trans (under i (base ▸ lt)).1
  refine ⟨h.holds (zero_add (d.owed γ.θ) ▸ back (forall_mem_map.2 agree) fun k m c => ?_) one, reads _ _ _ all g, fun η r => ⟨fun y m =>
    (here y m η r).congr (C.tables y m).1 (C.tables y m).2.1 (fun i k => all i ?_) fun _ _ => rfl, fun a m =>
      ((C.due a m).1.val_reads fun i k => all i ((C.due a m).2 i k)).symm.trans (zero.2 a m η r)⟩⟩
  · exact h.copies one _ (fun i v => (all i (base ▸ (h.refs i v).1)).trans (stable _ same i v)) (fun z u => obeyed z (mem_append_right _ u))
      (fun R u => have u := seats.copies u; ⟨begun.toWithin.viewed u, clean.2 R u⟩) k m c
      (let ⟨t, u, e⟩ := mem_map.1 (seats.riders (mem_append_left _ (mem_map_of_mem m))); e ▸ clean.1 t u)
  · by_cases e : i = y.id; · exact e ▸ (C.tables y m).2.2.2.2.1
    exact (C.stays i (others y m i ((mem_cons.1 k).resolve_left e) e)).1
omit stable
/-- The end: what is left for the layers under S. -/
theorem ending (far : Distant) : Goes closeLarge.V d w fun _ d w => Goes (StateT.lift lastRiders.V) d w fun _ d w =>
    Goes (StateT.lift (endStages.V (pure ()))) d w fun _ d' w' => ∃ μ Ω', X.w.2.unsigned.Past X.γ.μ X.γ.Ω μ Ω' w'.2 ∧ w'.2.Fine μ Ω' ∧
      (Descent.empty.V d' → Stages.empty.V w'.1 → w'.2.Holds μ Ω' 0 → X.One → A) := by
  obtain ⟨γ, h⟩ := h
  have I : Inside γ w d (X.One → A) d w := ⟨.refl, h.terms, fun n q m => let ⟨k, s⟩ := h.serving n q m; (h.refs n k).2 ▸ s.past h.later,
    h.start h.fine h.holds⟩
  refine (goes_closeLarge (Ground.floor nofun) I.stands.1).mono fun _ d₁ w₁ ⟨_, _, _, γ₁, l, f, a, _⟩ => .lift (wp_bind (wp_get (wp_bind (wp_openOn fun rows => ?_))))
  have B : Between γ₁ w₁ := h.between.later' h.fine l fun i y m => .inr (by simpa using rows i y m)
  exact wp_mono (wp_ridersAlone (r := d₁.owed γ.θ) f far B) fun _ w₂ ⟨γ₂, l₂, f₂, B₂, _, _, _, k₂⟩ =>
    .lift (wp_mono (wp_endStages (r := d₁.owed γ.θ) f₂ far B₂) fun _ w₃ ⟨μ, Ω', l₃, f₃, k₃⟩ =>
      ⟨μ, Ω', (h.later.trans (l.low.past.trans l₂)).unsigned.trans l₃, f₃, fun e S x => a (by simpa using k₂ (k₃ S (by rwa [owed_empty e])))⟩)
end Course.Rest
end Readable.Direct
