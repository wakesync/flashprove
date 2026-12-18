-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Whole stages, for the honest prover. -/
import Direct.HonestFold
import Direct.HonestStageEnd
import Direct.HonestStageReduce
import Direct.HonestFloor
import Direct.RunStage
import Direct.HonestEndStage
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
attribute [local irreducible] Readable.prime
namespace Readable.Direct
open KL hiding State
open List
variable [Setting] (A : Aim) {β : Type} (a₀ : Spot') (g₀ : Aside)
abbrev Aim.Goes (m : FV β) (d : Descent.V) (w : All × Ledger) (Q : β → Descent.V → All × Ledger → Prop) : Prop := letI := A.walk; Direct.Goes m d w Q
abbrev Supplies' (T q a) := Supplies A T (takeRows.V q) ((Registered.kept.V q).elim (pure ()) Kept.close.V) a (Registered.tree.V q)
abbrev Supplied (a : Spot') (d : Descent.V) : Prop :=
  ∀ n : ℕ, ∀ q ∈ d.commitments[n]?, Supplies' A (a.θ · n) q a
/-- Behind (a, d₁), by steps of the descent. -/
structure Afoot (a : Spot') (g : Aside) (d₁ d : Descent.V) (w : All × Ledger) : Prop where
  (near : d₁.Near d) (fine : d.Fine) (supplied : Supplied A a d) (firm : Firm a False (a.owing g) d.readings w d.owed)
/-- Between stages, from (a₀, g₀) on. -/
structure Resting (d : Descent.V) (a : Spot') (g : Aside) : Prop where
  (on : a₀.On g₀ a g) (stands : a.Stands g fun h => d.owed (a.θ h)) (idle : a.Idle g) (fine : d.Fine) (shared : d.shared = [])
  (supplied : Supplied A a d) (low : ∀ n : ℕ, d.commitments[n]?.isSome → n ≺ g.base)
  reads : ∀ t ∈ d.waiting ++ d.large, ∀ f ∈ t.factors, ∀ i ∈ f.1.reads, i ≺ g.base
  copies : ∀ z ∈ d.copies, a.Keeps z
def Resty (d : Descent.V) (w : All × Ledger) : Prop := ∃ ν g, Resting A a₀ g₀ d ⟨w.1, w.2, ν⟩ g
variable {A a₀ g₀} {a a' : Spot'} {g g' : Aside} {d d₁ : Descent.V} {w : All × Ledger} {r : Hid → F}
  {ways : List TermV → V (List TermV)} [Fact (KeepsValue ways)]
theorem Aim.lift {m : SV β} {Q} (h : hp A m w.1 w.2 fun b s L => Q b d (s, L)) : A.Goes (StateT.lift m) d w Q := letI := A.walk; Goes.lift h
namespace Spot'
theorem On.since (k : a.On g a' g') : a.Since a'.o a'.s a'.L := fun h D μ u => ⟨k.grown.allows u, k.later h D μ u⟩
end Spot'
theorem Supplied.on (h : Supplied A a d) (k : a.On g a' g') (low : ∀ n : ℕ, d.commitments[n]?.isSome → n < a.s.count) : Supplied A a' d := fun n q m => by
  rw [funext (k.tables n (low n (Option.isSome_of_mem m)))]; exact (h n q m).later k.since
theorem Supplied.past {l} (h : Supplied A a d) (k : a.Past a' l) : Supplied A a' d := fun n q m => by
  rw [Spot'.θ, k.tables]; exact (h n q m).later k.after.allows
theorem Supplied.taking {l y} (h : Supplied A a d) : @Taking _ A.walk (Firm a l y) d :=
  letI := A.walk; ⟨fun n q m => (h n q m).takes, fun n q m => (h n q m).tiles⟩
theorem Afoot.stands (h : Afoot A a g d₁ d w) : @StandsOn _ A.walk (Firm a False (a.owing g)) d w 0 :=
  ⟨h.fine, h.supplied.taking, h.firm.congr fun _ _ => zero_add _⟩
theorem Afoot.next (h : Afoot A a g d₁ d w) {d' w'} (n : d.Near d') (s : @StandsOn _ A.walk (Firm a False (a.owing g)) d' w' 0) : Afoot A a g d₁ d' w' :=
  letI := A.walk; ⟨h.near.trans n, s.1, by rw [Supplied, (near_same n).1]; exact h.supplied, s.2.2.congr fun _ _ => (zero_add _).symm⟩
theorem Afoot.le (h : Afoot A a g d₁ d w) : a.L ≤ w.2 := let ⟨_, p, _⟩ := h.firm; p.after.le
/-- A new origin, and the way back. -/
theorem Afoot.anew (h : Afoot A a g d₁ d w) : ∃ ν, let b : Spot' := ⟨w.1, w.2, ν⟩; a.Past b False ∧ (∀ l, Firm b l (b.owing g) d.readings w d.owed) ∧
    Afoot A b g d d w ∧ ∀ d' w', Afoot A b g d d' w' → Afoot A a g d₁ d' w' := by
  let _ := A.walk; obtain ⟨ν, p, f⟩ := h.firm.here
  have e : a.owing g = Spot'.owing ⟨w.1, w.2, ν⟩ g := by unfold Spot'.owing; rw [p.i]
  rw [e] at f
  exact ⟨ν, p, f, ⟨Descent.V.Like.refl.near, h.fine, h.supplied.past p, f _⟩, fun _ _ q =>
    ⟨h.near.trans q.near, q.fine, by rw [Supplied, (near_same q.near).1]; exact h.supplied, by rw [e]; exact .back p q.firm⟩⟩
/-- Back to the stages. -/
theorem Firm.out {K R} (h : Firm a False (a.owing g) K w R) (s : a.Steady g) : ∃ ν, let b : Spot' := ⟨w.1, w.2, ν⟩
    a.Past b False ∧ a.On g b g ∧ a.Same b ∧ b.Stands g fun h => R (b.θ h) := by
  obtain ⟨ν, p, b, c, -⟩ := h; obtain ⟨u, v, x, y⟩ := s.past p b
  exact ⟨ν, p, v, x, u, by rw [y, Spot'.θ, p.tables]; exact c⟩
theorem last_on (k : a.On g a' g') (some : 0 < a.w.2.d.queries.size) (e : a'.w.2.d.queries.size = a.w.2.d.queries.size) :
    ∃ l, a'.w.last = { a.w.last with onCopies := l } := by
  have lt := Nat.sub_lt some one_pos; obtain ⟨l, u⟩ := k.queries _ _ (Array.getElem?_eq_getElem lt)
  exact ⟨l, by rw [All.last, All.last, e, getElem!_def, u, getElem!_pos a.w.2.d.queries _ lt]⟩
theorem Resting.step (h : Resting A a₀ g₀ d a g) (k : a.On g a' g') (s : a'.Stands g' fun h => d.owed (a.θ h)) (same : a.Same a')
    (rows : a'.w.1.rowValues = a.w.1.rowValues) : Resting A a₀ g₀ d a' g' :=
  have b := h.stands.1.base
  { h with
    on := h.on.trans k, idle := h.idle.on k same fun _ y m => .inr ⟨y, by rwa [Stages.V.Has, ← rows]⟩
    stands := by rwa [funext fun x => owed_reads h.fine fun t m f u i v => k.tables i ((h.reads t m f u i v).trans_le b) x]
    supplied := h.supplied.on k fun n m => (h.low n m).trans_le b, low := k.base ▸ h.low, reads := k.base ▸ h.reads
    copies z m := (h.copies z m).on k }
theorem hp_openOn {p Q L} {w : All} (h : (∀ i y, w.1.Has i y → p i) → Q () w L) : hp A (openOn.V p) w L Q := by
  let _ := A.judge; obtain ⟨_, _, _, _, _, _⟩ := w; unfold openOn.V; hp_step
  exact h fun i _ ⟨_, m, _⟩ => let ⟨_, _, e, _⟩ := lookup_eq_some_iff.1 m; all_eq_true.1 ‹_› i (mem_map.2 ⟨_, (Perm.of_eq e.symm).subset (mem_append_right _ (.head _)), rfl⟩)
theorem fill_clipped {t : Grid.V} {θ : Tabs F} {P} (G : t.Fair) (card : t.card.size = cardCount) (e : θ t.table.id = t.fill P) :
    clip (t.table.slab.shape cardCount) (θ t.table.id) = θ t.table.id :=
  funext fun l => ite_eq_left_iff.2 fun out => .symm ((congrFun e l).trans (dif_neg fun ⟨_, η, r, k, lt, is, _⟩ => out (by
    have h {A} (m : A ∈ t.groups) := index_lt r (group_pos G m)
    simp only [Grid.V.groups, mem_cons, forall_eq_or_imp, ← G.sizes.1, ← G.sizes.2.1, ← G.sizes.2.2, G.lanes] at h
    have a := r _ (sizes_pos G).1
    have b := digits_lt ((Nat.div_lt_iff_lt_mul (slots_pos G)).2 h.2.2.2.1) (row_lt (rows_fit G) (Nat.mod_lt (index (t.j2 ++ t.slots) η) (slots_pos G)) lt)
    simp only [is, Grid.V.spot, Slab.shape, Table.V.slab, forall₂_cons, Forall₂.nil, and_true, Grid.V.rows] at b ⊢; omega)))
theorem Afoot.descend (h : Afoot A a g d₁ d w) {rules wholes} (good : ∀ t ∈ rules, t.Sound ∧ ∀ x, a.L.path x → t.Zero (a.θ x)) (good' : ∀ t ∈ wholes,
    t.1.Good ∧ ∀ x, a.L.path x → ∀ η, InRange η → Small (2 ^ t.2) (t.1.val (a.θ x) (t.1.axes.map η))) :
    A.Goes (descend.V rules wholes #[] ways) d w fun _ d' w' => Afoot A a g d₁ d' w' ∧ w.2 ≤ w'.2 ∧ d'.shared = [] := by
  let _ := A.walk; obtain ⟨_, p, -, J, back⟩ := h.anew; rw [Spot'.θ, ← p.tables] at good good'
  exact (goes_descend Firm.floor (good · · |>.1) (good' · · |>.1) (fun ys y k => Firm.rings k fun x p t m => (good' t m).2 x (h.le.path p.1))
    (fun t m R z => Firm.joins fun x p => z _ ((good t m).2 x (h.le.path p.1))) J.stands).mono fun _ _ _ q =>
      ⟨back _ _ (J.next q.1 q.2.1), (J.next q.1 q.2.1).le, q.2.2⟩
theorem Afoot.close (h : Afoot A a g d₁ d w) {l : List ℕ} : A.Goes (l.forM closeRows.V) d w fun _ d' w' => d = d' ∧ Afoot A a g d₁ d w' ∧ w.2 ≤ w'.2 := by
  let _ := A.walk; obtain ⟨_, p, -, J, back⟩ := h.anew
  refine (Goes.forM (fun _ d' w' => d = d' ∧ Afoot A _ g d d w') ⟨rfl, J⟩ ?_).mono fun _ _ _ q => ⟨q.1, back _ _ q.2, q.2.le⟩
  rintro _ n _ _ w' - ⟨rfl, J⟩; unfold closeRows.V; goes
  rcases e : d.commitments[n]? with _ | q | q | q <;>
    first | exact .fail | exact .lift (A.walk.mono ((J.supplied n _ e).closes J.firm) fun _ _ u => ⟨rfl, { J with firm := u }⟩)
/-- What the prover has of a table that closes. -/
structure Closable (a : Spot') (base : Set ℕ) (y : Ruled.V) : Prop where
  (good : y.Good) (inPlace : y.InPlace) (card : y.toGrid.card.size = cardCount) (plain : y.toGrid.table.Housable) (low : ∀ i ∈ y.id :: y.reads, i ≺ base)
  met : ∀ h, a.L.path h → ((∃ P, a.θ h y.id = y.toGrid.fill P) ∧ y.toGrid.Dark (a.θ h)) ∧ ∀ η, InRange η → y.Lit (a.θ h) true η
theorem Closable.at {y base h θ} (c : Closable a base y) (p : a.L.path h) (e : ∀ i, i ≺ base → θ i = a.θ h i) :
    ((∃ P, θ y.id = y.toGrid.fill P) ∧ y.toGrid.Dark θ) ∧ ∀ η, InRange η → y.Lit θ true η := have u := e _ (c.low _ (.head _))
  ⟨(c.met h p).1.imp (u ▸ ·) fun d η => at_congr (fun _ _ => rfl) u ▸ d η,
  fun η r => ((c.met h p).2 η r).congr c.good c.inPlace (fun i m => (e i (c.low i m)).symm) fun _ _ => rfl⟩
theorem Closable.on {y} (c : Closable a g.base y) (k : a.On g a' g') (b : g.base ≼ a.s.count) : Closable a' g'.base y :=
  { c with low := k.base ▸ c.low, met h p := c.at (k.grown.le.path p) fun i lt => k.tables i (lt.trans_le b) h }
theorem Closable.fair {y} (c : Closable a g.base y) (b : g.base ≼ a.s.count) : a.Fair y.toGrid.table :=
  ⟨c.plain, (c.low _ (.head _)).trans_le b, fun h p => let ⟨⟨⟨_, e⟩, d⟩, u⟩ := c.met h p; ⟨fill_clipped c.good.grid c.card e,
    (lives_grid c.good.grid c.card).2 ⟨fill_padded c.good.grid e, d, fun η r l => ⟨(u η r l).1, (u η r l).2⟩⟩⟩⟩
theorem Resting.afoot (h : Resting A a₀ g₀ d a g) (k : a.On g a' g') (s : a'.Stands g' fun h => d.owed (a.θ h)) : Afoot A a' g' d d (a'.w, a'.L) :=
  have b := h.stands.1.base
  letI := A.walk; ⟨Descent.V.Like.refl.near, h.fine, h.supplied.on k fun n m => (h.low n m).trans_le b, by
    rw [← funext fun x => owed_reads h.fine fun t m f u i v => k.tables i ((h.reads t m f u i v).trans_le b) x] at s
    rw [Descent.V.readings, h.shared]; exact .start s.1.toBase s.2⟩
namespace Resty
variable (h : Resty A a₀ g₀ d w)
include h
theorem narrowRiders : A.Goes (StateT.lift narrowRiders.V) d w fun _ d' w' => Resty A a₀ g₀ d' w' ∧ w.2 ≤ w'.2 :=
  letI := A.walk; letI := A.judge; let ⟨ν, g, h⟩ := h
  A.lift (hp_modifyGet ⟨⟨ν, g, let ⟨k, s⟩ := h.stands.books (S := { w.1.1 with widest := 60 }) h.stands.1.plain (fun _ _ => id) ⟨rfl, rfl⟩; h.step k s .refl rfl⟩, le_rfl⟩)
theorem setPages {pages} {f : Stages.V → ℕ} : A.Goes (StateT.lift (modifyGet fun s : Stages.V => ((), { s with pages, lastMasks := f s }))) d w
    fun _ d' w' => Resty A a₀ g₀ d' w' ∧ d' = d ∧ w'.2 = w.2 :=
  letI := A.walk; letI := A.judge; let ⟨ν, g, h⟩ := h
  A.lift (hp_modifyGet ⟨⟨ν, g, let ⟨k, s⟩ := h.stands.books (S := { w.1.1 with pages, lastMasks := _ }) h.stands.1.plain (fun _ _ => id) ⟨rfl, rfl⟩; h.step k s .refl rfl⟩, rfl, rfl⟩)
theorem hashRegions {tables} (ok : ∀ t ∈ tables, t.Housable ∧ t.id ≺ g₀.base) : A.Goes (StateT.lift (inRegions.V tables true)) d w fun out d₁ w₁ =>
    A.Goes (StateT.lift (StateT.lift (hashTables.V out false))) d₁ w₁ fun _ d' w' => Resty A a₀ g₀ d' w' ∧ w.2 ≤ w'.2 := by
  let _ := A.walk; let _ := A.judge; obtain ⟨ν, g, h⟩ := h
  exact A.lift (hp_mono (hp_hashRegions (pre := []) h.stands (fun i y m => (h.idle.rows i y m).elim (·.trans_le h.stands.1.base)
    fun ⟨Y, u, e⟩ => e ▸ (h.idle.syndromes Y u).1.2.1) (fun t m => (h.on.base ▸ ok t m).2.trans_le h.stands.1.base) (.inl (h.on.base ▸ ok))) fun _ w₁ L₁ k => A.lift (w := (w₁, L₁)) (hp_mono k
      fun _ _ _ ⟨ν', g', _, ⟨k, s⟩, e, same⟩ => ⟨⟨ν', g', h.step k s same (congrArg (·.rowValues) e :)⟩, k.grown.le⟩))
theorem registerRows {n q} (low : n ≺ g₀.base) (b₀ : g₀.base ≼ a₀.s.count) (s : Supplies' A (a₀.θ · n) q a₀) :
    A.Goes (registerRows.V n q) d w fun _ d' w' => Resty A a₀ g₀ d' w' ∧ w.2 ≤ w'.2 := by
  let _ := A.walk; obtain ⟨ν, g, h⟩ := h
  refine .modifyGet ⟨⟨ν, g, { h with fine := { h.fine with }, supplied := fun m x e => ?_, low := fun m e => ?_ }⟩, le_rfl⟩ <;> by_cases c : m = n
  · subst c; obtain rfl : q = x := by simpa using e
    rw [funext (h.on.tables m (low.trans_le b₀))]; exact s.later h.on.since
  · exact h.supplied m x (by simpa [c] using e)
  · exact c ▸ h.on.base ▸ low
  · exact h.low m (by simpa [c] using e)
/-- **A stage.** -/
theorem runStage {closing due laid opens after stays} (b₀ : g₀.base ≼ a₀.s.count) (C : ∀ y ∈ closing, Closable a₀ g₀.base y) (once : (ids closing).Nodup)
    (D : ∀ t ∈ due, t.Fair ∧ (∀ i ∈ Tensor.reads.V t, i ≺ g₀.base) ∧ ∀ h, a₀.L.path h → t.Zero (a₀.θ h))
    (plain : ∀ t ∈ laid, t.Housable ∧ t.id ≺ g₀.base) (low : ∀ i, stays i → i ≺ g₀.base) {G : _ → Ledger → Prop}
    (mono : ∀ b L L', L ≤ L' → G b L → G b L') (inner : ∀ a g d₁ d w, a₀.On g₀ a g → Afoot A a g d₁ d w →
      A.Goes after d w fun b d' w' => Afoot A a g d₁ d' w' ∧ G b w'.2) :
    A.Goes (runStage.V closing due laid opens after [] stays ways) d w fun b d' w' => Resty A a₀ g₀ d' w' ∧ w.2 ≤ w'.2 ∧ G b w'.2 := by
  let _ := A.walk; let _ := A.judge; obtain ⟨ν, g, h⟩ := h; have b := h.stands.1.base
  unfold runStage.V
  refine .bind (A.lift (hp_mono (hp_beginStage h.stands h.idle (forall_mem_map.2 fun y m => ((C y m).on h.on b₀).fair b)
    (h.on.base ▸ forall_mem_append.2 ⟨forall_mem_map.2 fun y m => ⟨(C y m).plain, (C y m).low _ (.head _)⟩, plain⟩)) ?_))
  rintro x w₁ L₁ ⟨ν₁, g₁, k₁, s₁, begun, -, last, -, -, -, seats, -⟩
  have k := h.on.trans k₁; replace C y m := (C y m).on k b₀
  refine (inner _ _ _ _ _ k (h.afoot k₁ s₁)).then fun cs d₂ w₂ ⟨I, told⟩ => ?_
  have met y (m : y ∈ closing ++ d.copies) : y.Shaped ∧ ∀ x, L₁.path x → ∀ η, InRange η → y.toGrid.live η → y.Met (L₁.tables x) true η :=
    (mem_append.1 m).elim (fun m => ⟨(C y m).good.shaped, fun x p η r l => ⟨(((C y m).met x p).2 η r l).3, (((C y m).met x p).2 η r l).4⟩⟩) fun m =>
      have q := (h.copies y m).on k₁; ⟨q.1.choose_spec.choose_spec.choose_spec.shaped, fun x p => q.2 x p _ fun _ _ => rfl⟩
  goes; rw [(near_same I.near).2, append_nil]
  refine (I.descend (forall_mem_append.2 ⟨forall_mem_flatMap.2 fun y m => forall_mem_map.2 fun t u => ((met y m).1.on u).imp_right
      fun e x p => (e _).2 fun η r l => ((met y m).2 x p η r l).1 t u,
    fun t m => ⟨(D t m).1.sound, fun x p η r => ((D t m).1.val_reads fun i u => k.tables i (((D t m).2.1 i u).trans_le b₀) x).trans
      ((D t m).2.2 x (k.grown.le.path p) η r)⟩⟩) (forall_mem_flatMap.2 fun y m t u => ⟨(met y m).1.wholes t u, fun x p η r => if l : y.toGrid.live η
        then by simpa only [val_atom, if_true] using ((met y m).2 x p η r l).2 t u else ⟨0, by simp, by simp, by simpa using (met y m).1.dark t u _ η r l⟩⟩)).mono fun _ d₃ w₃ ⟨J, l₃, shared⟩ => ?_
  goes; rename_i read
  refine J.close.mono ?_
  rintro _ _ w₄ ⟨rfl, J, l₄⟩
  obtain ⟨ν₄, -, k₄, same, s₄⟩ := J.firm.out s₁.1
  refine Goes.bind (A.lift (hp_openOn fun rows => ?_))
  have E := hp_endStage (A := A) (l := d₃.constants) (r := fun h => owed (w₄.2.tables h) (d₃.waiting ++ d₃.large)) s₄ (begun.on k₄ same.1) (by simpa using last)
    (fun i y m => (of_decide_eq_true (rows i y m)).imp (fun u => (low i u).trans_eq k.base.symm) fun u => (mem_append.1 u).imp mem_map.1 mem_flatMap.1)
    seats.free once fun y m => ⟨(C y m).good, (C y m).inPlace, fun _ p θ e => (((C y m).on k₄ s₁.1.base).at p fun i lt => e i (lt.trans_le s₄.1.base)).2⟩
  refine Goes.bind (w := w₄) (A.lift (hp_mono E ?_))
  rintro zs w₅ L₅ ⟨ν₅, g₅, k₅, s₅, idle, kept⟩
  have com n (m : d₃.commitments[n]?.isSome) : n ≺ g₁.base := (h.low n (by rwa [← (near_same J.near).1])).trans_eq k₁.base.symm
  have reads t m f u i v : i ≺ g₁.base := (low i (of_decide_eq_true (all_eq_true.1 (all_eq_true.1 (all_eq_true.1 read t m) f u) i v)).2).trans_eq k.base.symm
  have F : Descent.V.Fine { d₃ with constants := [], copies := zs } := { J.fine with }
  have e x := (owed_reads F fun t m f u i v => k₅.tables i ((reads t m f u i v).trans_le s₄.1.base) x).trans (add_zero _)
  exact Goes.bind (Walk.pure (Goes.pure ⟨⟨ν₅, g₅, k.trans (k₄.trans k₅), by rw [funext e]; exact s₅, idle, F, shared,
    J.supplied.on (k₄.trans k₅) fun n m => (com n m).trans_le s₁.1.base, fun n m => (com n m).trans_eq k₅.base.symm,
    fun t m f u i v => (reads t m f u i v).trans_eq k₅.base.symm, kept⟩, (k₁.trans (k₄.trans k₅)).grown.le, mono _ _ _ (l₃.trans (l₄.trans k₅.grown.le)) told⟩))
theorem ending : A.Goes closeLarge.V d w fun _ d₁ w₁ => A.Goes (StateT.lift lastRiders.V) d₁ w₁ fun _ d₂ w₂ =>
    A.Goes (StateT.lift (endStages.V (pure ()))) d₂ w₂ fun _ d' w' => w.2 ≤ w'.2 ∧ ∃ ν g, let a : Spot' := ⟨w'.1, w'.2, ν⟩
      a₀.On g₀ a g ∧ (Descent.empty.V d' → Stages.empty.V w'.1.1 → a.Steady g ∧ a.Claim 0) := by
  let _ := A.walk; let _ := A.judge; obtain ⟨ν, g, h⟩ := h
  refine (goes_closeLarge Firm.floor (h.afoot (.refl h.stands.1.toBase) h.stands).stands).mono fun _ d₁ w₁ ⟨_, _, _, f⟩ => ?_
  obtain ⟨ν₁, -, k₁, same, s₁⟩ := f.out h.stands.1
  refine A.lift (hp_bind (hp_get (hp_bind (hp_openOn fun rows => ?_))))
  have idle := h.idle.on (a' := ⟨({ w₁.1.1 with rowValues := w.1.1.rowValues }, w₁.1.2), w₁.2, ν₁⟩) { k₁ with } same fun _ y m => .inr ⟨y, m⟩
  refine hp_mono (hp_ridersAlone s₁ { idle with rows i y m := .inr (by simpa using rows i y m), copies y m := { idle.copies y m with } }) ?_
  rintro _ w₂ L₂ ⟨_, _, k₂, s₂, idle⟩
  refine A.lift (w := (w₂, L₂)) (hp_mono (hp_endStages s₂ idle :) ?_)
  rintro _ _ _ ⟨ν₃, g₃, k₃, s₃⟩
  have k := k₁.trans (k₂.trans k₃)
  exact ⟨k.grown.le, ν₃, g₃, h.on.trans k, fun e S => ⟨(s₃ S).1.1, fun x D μ m v => by
    have := (s₃ S).1.2 x D μ m v; rw [(s₃ S).2] at this; simpa [owed_empty e] using this⟩⟩
end Resty
end Readable.Direct
