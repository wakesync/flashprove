-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Copies of terms and atoms have the values of their sources at the queried places. -/
import Direct.CopiesMove
noncomputable section
open scoped Classical
namespace Readable
open Direct List TermOf
local notation "𝔽" => Direct.F
theorem mem_of_lookup_zip {v w : Axis} : ∀ {A B : Axes}, (A.zip B).lookup v = some w → w ∈ B ∧ (sizes A = sizes B → v.size = w.size)
  | a :: A, b :: B, h => by
    rw [zip_cons_cons, lookup_cons] at h; split at h
    · cases h; exact ⟨.head _, fun e => eq_of_beq ‹v == a› ▸ (cons.inj e).1⟩
    · exact (mem_of_lookup_zip h).imp (.tail _) fun k e => k (cons.inj e).2
variable [Setting] {link a b : Atom.V} {t source u : Grid.V} {σ : List ℕ → List ℕ} {place its vs A B : Axes} {θ θ' : Tabs 𝔽} {η : Axis → ℕ}
  {x : TermV} {α β : Type}
theorem swapped_self (g : Goods [(a, vs)]) (n : source.table.id ∉ a.reads) : Swapped t source σ place (a, vs) (a, vs) :=
  ⟨g, fun _ _ _ => .rfl, fun θ θ' η h => congrFun ((Atom.V.good_iff.1 (g.atoms _ (.head _))).1.reads _ _ fun i m =>
    h.seen.off i (ne_of_mem_of_not_mem m n)) _⟩
theorem swapped_copy (g : Goods [(a, vs)]) (S : Places t source place) (sub : its ⊆ a.axes) {φ}
    (is : φ = fun v => ((a.axes.zip vs).lookup v).getD v) (e : (t.seat ++ its).map φ = t.seat ++ place) :
    Places t source its ∧ ∀ b, Copied t source σ its a b → Swapped t source σ place (a, vs) (b, b.axes.map φ) := by
  have f := (Atom.V.good_iff.1 (g.atoms _ (.head _))).1; obtain ⟨s, bare⟩ := g.vars _ (.head _)
  have size v : (φ v).size = v.size ∧ (v.masks = [] → (φ v).masks = []) := by
    subst is; dsimp only; cases k : (a.axes.zip vs).lookup v with
    | none => simp
    | some w => exact ⟨((mem_of_lookup_zip k).2 s.symm).symm, fun _ => bare w (mem_of_lookup_zip k).1⟩
  have sized A : sizes (A.map φ) = sizes A := by simp [sizes, size]
  have onto : a.axes.map φ = vs := is ▸ map_lookup_zip f.nodup (by simpa [sizes] using congrArg length s.symm) id
  rw [map_append] at e; obtain ⟨fix, rfl⟩ := append_inj e (length_map _)
  have fixed v (m : v ∈ t.seat) : φ v = v := map_inj_left.1 (fix.trans (map_id _).symm) v m
  refine ⟨⟨S.nodup.of_map _, sized _ ▸ S.sizes, fun v m => (f.axes v (sub m)).2, fun v m k => S.apart _ (mem_map_of_mem m) ((fixed v k).symm ▸ k)⟩,
    fun b c => ⟨goods_one c.good (sized _) (forall_mem_map.2 fun v m => (size v).2 ((Atom.V.good_iff.1 c.good).1.axes v m).2), fun v p q => ?_,
      fun θ θ' η h => ?_⟩⟩
  · simp only [← onto, mem_map, c.axes _] at q ⊢
    exact exists_congr fun w => and_congr_left fun k => ⟨fun o => o.elim (fun m => absurd (k ▸ (fixed w m).symm ▸ m) p) And.left,
      fun m => .inr ⟨m, fun z => q ⟨w, z, k⟩⟩⟩
  · have k : t.seat.map (η ∘ φ) = t.seat.map η := by rw [← map_map, fix]
    simpa only [← onto, map_map] using c.val θ θ' (η ∘ φ) ⟨fun v p => (size v).1 ▸ h.range _ ((size v).1 ▸ p), k ▸ h.seen, by rw [k, ← h.place, map_map], k ▸ h.live⟩

section
variable (t source σ)
def Memo (l : List ((Atom.V × Axes) × Atom.V)) : Prop := ∀ q ∈ l, q.1.1.Good ∧ Copied t source σ q.1.2 q.1.1 q.2
def Copies (m : CopyingV α) (Q : α → Prop) : Prop := ∀ l, Memo t source σ l → Makes (m l) fun r => Memo t source σ r.2 ∧ Q r.1
def Copier (copy : Axes → Atom.V → CopyingV Atom.V) : Prop :=
  ∀ place a, Places t source place → a.Good → Copies t source σ (copy place a) (Copied t source σ place a)
end
namespace Copies
variable {m : CopyingV α} {Q : α → Prop} {R : β → Prop}
theorem pure {y} (h : Q y) : Copies t source σ (pure y) Q := fun _ k => .pure ⟨k, h⟩
theorem bind {f : α → CopyingV β} (h : Copies t source σ m Q) (g : ∀ y, Q y → Copies t source σ (f y) R) : Copies t source σ (m >>= f) R :=
  fun l k => (h l k).bind fun y z => g y.1 z.2 y.2 z.1
theorem lift {m : V α} (h : Makes m Q) : Copies t source σ (StateT.lift m) Q := fun _ k => h.bind fun _ q => .pure ⟨k, q⟩
theorem need {p : Prop} {f : Unit → CopyingV β} (g : p → Copies t source σ (f ()) R) : Copies t source σ (StateT.lift (V.require p) >>= f) R :=
  (lift .require).bind fun _ => g
theorem mapM {f : α → CopyingV β} {S : α → β → Prop} {l : List α} (h : ∀ y ∈ l, Copies t source σ (f y) (S y)) :
    Copies t source σ (l.mapM f) (Forall₂ S l) := by
  induction l with
  | nil => exact pure .nil
  | cons y l ih => rw [mapM_cons]; exact (h y (.head _)).bind fun _ p => (ih fun z k => h z (.tail _ k)).bind fun _ q => pure (.cons p q)
end Copies
theorem bit_cut (c : Grid.cut.V u = Grid.cut.V source) (e : Grid.axes.V u = Grid.axes.V source) : u.bit = source.bit ∧ u.j1 = source.j1 ∧
    u.table.width = source.table.width := by
  simp only [Grid.cut.V, cons_append, nil_append, map_cons, cons.injEq] at c
  simp only [Grid.axes.V, Grid.place.V, cons_append, append_assoc, cons.injEq] at e
  obtain ⟨i, j, k, s, w, r, p1, p2, p3, p4, -⟩ := c
  obtain ⟨e1, e⟩ := append_inj e.2 p1; obtain ⟨e2, e⟩ := append_inj e p2; obtain ⟨e3, e⟩ := append_inj e p3; obtain ⟨e4, e⟩ := append_inj e p4
  have : u.Abreast = source.Abreast := by simp only [Grid.V.Abreast, *]
  exact ⟨by funext θ is p; simp only [Grid.V.bit, *], e1, w⟩
theorem sum_copied {xs ys} (h : Forall₂ (CopiedTerm t source σ place A B) xs ys) :
    (∀ y ∈ ys, y.Good) ∧ ∀ θ θ' η, Beside t source σ place θ θ' η → sumVal θ B ys η = sumVal θ' A xs η := by
  induction h with
  | nil => simp [sumVal]
  | cons p _ ih => exact ⟨forall_mem_cons.2 ⟨p.1, ih.1⟩, fun θ θ' η h => by rw [sumVal, sumVal, p.2 θ θ' η h, ih.2 θ θ' η h]⟩

variable (M : Moves link t source σ)
include M
omit M in
theorem shared_sub : Grid.shared.V t ⊆ Grid.place.V t := by unfold Grid.shared.V; split <;> simp +contextual [Grid.place.V, subset_def, or_imp]
theorem Moves.front : Readable.bare ((Grid.sized.V t).take t.seat.length) = t.seat := by
  rw [Readable.bare, map_take, ← Readable.bare, Grid.sized.V, bare_masked, Unmasked.bare fun v m => (M.bare v m).2, Grid.axes.V, append_assoc]
  exact take_left' rfl
omit M in
theorem copiedAxes_eq : copiedAxes.V t A place = (Grid.sized.V t).take t.seat.length ++
    A.filter ({ · with masks := [] } ∉ t.card :: Grid.shared.V t ++ place) := by
  rw [copiedAxes.V, add_comm]; exact congrArg _ (filter_congr fun v _ => by simp [within, Readable.bare])
theorem Moves.copiedAxes : Readable.bare (copiedAxes.V t A place) = t.seat ++ (Readable.bare A).filter (· ∉ t.card :: Grid.shared.V t ++ place) := by
  rw [copiedAxes_eq, bare_append, M.front, Readable.bare, Readable.bare, filter_map]; rfl
theorem Moves.instead : Instead t place (Readable.bare A) (Readable.bare (Readable.copiedAxes.V t A place)) := fun v => by
  have := @shared_sub _ t v
  simp only [M.copiedAxes, Grid.V.seat, mem_append, mem_cons, mem_filter, decide_eq_true_eq]; tauto
theorem Moves.dark (g : b.Good) (s : (Grid.sized.V t).take t.seat.length ⊆ Atom.sized.V b) (θ η) (r : InRange η) (n : ¬t.Awake (t.seat.map η)) :
    b.val θ (b.axes.map η) = 0 := dead_val g fun h => n ((M.alive η r).1.1 fun v k m c => have := M.masks.2 v k (ne_nil_of_mem c)
  h v (mem_filter.2 ⟨s this.2, decide_eq_true this.1⟩) m c)
theorem Moves.copyTerm {copy} (C : Copier t source σ copy) (S : Places t source place) (g : x.Good) (I : Instead t place A B)
    (free : ∀ v ∈ vars.V x, v ∈ t.card :: Grid.shared.V t ++ place → v ∈ A) :
    Copies t source σ (copyTerm.V link t source copy place x) (CopiedTerm t source σ place A B x) := by
  simp only [Readable.copyTerm.V]
  refine .need fun own => (Copies.mapM (S := Swapped t source σ place) fun (a, vs) m => ?_).bind fun gs h =>
    .pure (M.linked S g h I fun v k o => free v k ?_)
  swap
  · have one : Goods [(a, vs)] := g.sub (by simp) (by simpa)
    refine .need fun here => ?_
    split
    · refine .need fun e => ?_
      obtain ⟨p, q⟩ := swapped_copy (σ := σ) one S (fun v k => let ⟨_, _, k⟩ := mem_filterMap.1 k; (mem_of_lookup_zip k).1) rfl (of_decide_eq_true e)
      exact (C _ a p (g.atoms _ m)).bind fun b c => .pure (q b c)
    · exact .pure (swapped_self one fun r => by simp_all)
  · simp [meets] at own; simp only [Grid.V.seat, mem_cons, mem_append] at o ⊢; have := own v
    have := @mem_diff_of_mem _ _ _ v (Grid.place.V t) (Grid.shared.V t); unfold Grid.drawn.V at *; tauto
/-- At the table's own axes. -/
theorem Moves.bits (h : Beside t source σ (Grid.drawn.V source) θ θ' η) : (∀ p < source.table.width,
    t.bit θ ((Grid.axes.V t).map η) p = source.bit θ' ((Grid.axes.V source).map η) p) ∧ (t.table.J1 = source.table.J1 →
    flat.V t.j1 ((Grid.axes.V t).map η).tail = flat.V source.j1 ((Grid.axes.V source).map η).tail) := by
  refine ⟨h.seen.bits _ h.range rfl h.place, fun e => ?_⟩
  simpa only [Grid.axes.V, Grid.place.V, map_append, map_cons, cons_append, tail_cons, append_assoc, flat_map] using M.chunk e η h.range h.place
theorem Moves.own (n : (Grid.axes.V source).Nodup) : Instead t (Grid.drawn.V source) (Grid.axes.V source) (Grid.axes.V t) := fun v => by
  simp only [Grid.axes.V, append_assoc, cons_append, nodup_cons, nodup_append] at n
  have := fun a b => n.2.2.2 v a v b rfl
  have := @mem_diff_of_mem _ _ _ v (Grid.place.V source) (Grid.shared.V source); have := @diff_subset _ _ _ (Grid.place.V source) (Grid.shared.V source) v
  have := M.shared ▸ @shared_sub _ t v
  simp only [Grid.axes.V, Grid.V.seat, Grid.drawn.V, M.same, mem_append, mem_cons] at *; tauto
theorem Moves.onCopy (G : b.Good) (e : a.axes = Grid.axes.V source) (n : a.axes.Nodup) (s : b.axes = Grid.axes.V t ∧ b.masks = t.masks)
    (val : ∀ θ θ' η, Beside t source σ (Grid.drawn.V source) θ θ' η → Alive (Grid.sized.V source) η →
      b.kind.val θ b.axes (b.axes.map η) (sumVal θ b.axes b.parts η) = a.val θ' (a.axes.map η)) : Copied t source σ (Grid.drawn.V source) a b :=
  have z : Grid.sized.V t = Atom.sized.V b := by rw [Atom.sized.V, s.1, s.2]; rfl
  ⟨G, e ▸ s.1 ▸ M.own (e ▸ n), fun θ θ' η h => (live_val G (z ▸ (M.alive η h.range).1.2 h.live)).trans
    (val _ _ _ h ((M.alive η h.range).2.2 h.live)), M.dark G (z ▸ take_subset ..)⟩
theorem Moves.form {f : Form} (g : a.Good) (d : (f.const.den : 𝔽) ≠ 0 ∧ ∀ p, ((f.coef p).den : 𝔽) ≠ 0) (e : a.axes = Grid.axes.V source)
    (w : (f.coefs.map (·.1 + 1)).foldr max 0 ≤ source.table.width) (val : ∀ θ η, InRange η → Alive (Grid.sized.V source) η → a.val θ (a.axes.map η) =
      f.const + ∑ p ∈ Finset.range source.table.width, f.coef p * source.bit θ (a.axes.map η) p) :
    Copied t source σ (Grid.drawn.V source) a { a with
      id := t.table.id, name := t.table.name, axes := Grid.axes.V t, masks := t.masks, reads := [t.table.id], kind := .form t f, parts := [],
      tag := ⟨none, 0⟩ } := by
  have F := g.fine
  refine M.onCopy (Atom.V.good_iff.2 ⟨{ F with
    nodup := M.nodup, axes := M.bare, masks := M.masks.1, parts := nofun, kind := ⟨rfl, rfl, d⟩, tagged := nofun, untagged := fun _ => trivial
    reads := fun θ θ' h => funext fun is => by simp only [atom_val_eq, Kind.V.val, Grid.V.bit, h _ (.head _)] }, nofun, (Atom.V.good_iff.1 g).2.2⟩)
    e F.nodup ⟨rfl, rfl⟩ fun θ θ' η h l => ?_
  rw [val _ _ h.range l, Kind.V.val, e]
  refine congrArg _ (Finset.sum_subset_zero_on_sdiff (Finset.range_mono M.width) (fun p m => ?_) fun p m => by
    rw [(M.bits h).1 p (Finset.mem_range.1 m)]).symm
  cases k : f.coefs.lookup p with
  | none => simp [Form.coef, k]
  | some c =>
    obtain ⟨l, r, k, -⟩ := lookup_eq_some_iff.1 k
    have := le_max_of_le (l := f.coefs.map (·.1 + 1)) (x := p + 1) (by simp [k]) le_rfl
    simp at m this; omega
theorem Moves.named (g : a.Good) {parts stored name} (h : (∀ y ∈ parts, y.Good) ∧ ∀ θ θ' η, Beside t source σ place θ θ' η →
    ind (Alive (many ((Atom.sized.V a).filter ({ · with masks := [] } ∉ t.card :: Grid.shared.V t ++ place))) η) *
      sumVal θ (Readable.bare (Readable.copiedAxes.V t (Atom.sized.V a) place)) parts η = a.val θ' (a.axes.map η)) :
    Makes (Atom.numbered.V { Tensor.named.V ⟨[], parts⟩ name (Readable.copiedAxes.V t (Atom.sized.V a) place) stored with reach := a.reach })
      (Copied t source σ place a) := by
  have F := g.fine
  simp only [Tensor.named.V, Atom.laid.V]
  refine .mono (makes_numbered fun id tag p q n pos => ?_) fun b ⟨p, id, tag, e⟩ => ?_
  swap
  · have s : Atom.sized.V b = _ := Eq.trans (by rw [e]; exact masked_bare) (copiedAxes_eq (t := t) (A := Atom.sized.V a) (place := place))
    refine ⟨p, e ▸ F.bare ▸ M.instead, fun θ θ' η B => ?_, M.dark p (s ▸ subset_append_left ..)⟩
    rw [named_val p (.inl ⟨stored, by rw [e]⟩) B.range, s, many, filter_append, alive_append, ← h.2 θ θ' η B, e,
      and_iff_right (((M.alive η B.range).1.2 B.live).sub fun v m => take_subset _ _ (mem_filter.1 m).1)]; rfl
  refine Atom.V.good_iff.2 ⟨{
    nodup := n, axes := fun v m => ⟨pos v m, unmasked_bare v m⟩, onLimb := rfl, reach := F.reach
    masks := by
      rw [Atom.sized.V, masked_bare, copiedAxes_eq]; exact fitted_append.2 ⟨M.masks.1.sub (take_subset ..), F.masks.sub (filter_subset_self _)⟩
    parts := fun _ θ η _ => sum_val unmasked_bare (.inl ⟨_, rfl⟩), kind := trivial, untagged := fun e => absurd e p
    tagged := fun _ => q.trans (funext fun c => funext fun is => by simp only [Atom.V.core, atom_val_eq])
    reads := fun θ θ' e => funext fun is => ?_ }, h.1, nofun⟩
  · simp only [atom_val_eq, Kind.V.val, sumVal_eq]
    exact congrArg _ (congrArg _ (map_congr_left fun x m => congrFun ((h.1 x m).val_reads fun f k i z => e i (mem_eraseDups.2
      (mem_flatMap.2 ⟨x, m, mem_flatMap.2 ⟨f, k, z⟩⟩))) _))
theorem Moves.level (U : Unmasked (Grid.axes.V source)) {copy c} (C : Copier t source σ copy) :
    Copier t source σ (copyLevel.V link t source c copy) := fun place a S g => by
  obtain ⟨F, G, near⟩ := Atom.V.good_iff.1 g; have K := F.kind
  have same {u : Grid.V} (h : [Atom.sized.V a, Grid.sized.V u].all (· = Grid.sized.V source)) : (Atom.sized.V a = Grid.sized.V source ∧
      Grid.sized.V u = Grid.sized.V source) ∧ a.axes = Grid.axes.V source :=
    have h := by simpa using h
    ⟨h, by rw [← F.bare, h.1, Grid.sized.V, bare_masked, U.bare]⟩
  simp only [copyLevel.V, bind_assoc, pure_bind]
  cases k : a.kind <;> simp only [k] at K ⊢ <;> try exact .lift .fail
  · refine .lift (Makes.require.bind fun _ h => .pure ?_)
    obtain ⟨p, n, rfl, w⟩ := of_decide_eq_true h; obtain ⟨s, e⟩ := same n; obtain ⟨x, -, y⟩ := bit_cut p (K.1.symm.trans e)
    exact M.form g K.2.2 e w fun θ η _ l => by rw [live_val g (s.1 ▸ l), k, Kind.V.val, x, y]
  · refine .need fun j => .lift (Makes.require.bind fun _ h => .pure ?_)
    obtain ⟨p, n, rfl, w⟩ := of_decide_eq_true h; obtain ⟨s, e⟩ := same n; obtain ⟨x, y, -⟩ := bit_cut p (K.1.symm.trans e)
    obtain ⟨j, apart⟩ := of_decide_eq_true j; have own := M.own (e ▸ F.nodup)
    refine M.onCopy (Atom.V.good_iff.2 ⟨{ F with
      nodup := M.nodup, axes := M.bare, masks := M.masks.1, parts := nofun, kind := ⟨rfl, rfl, fun w z => ?_⟩
      tagged := fun n => (F.tagged n).trans (funext fun _ => by simp only [Atom.V.core, k]), untagged := fun n => by simpa only [k] using F.untagged n
      reads := fun θ θ' h => funext fun is => by simp only [atom_val_eq, Kind.V.val, Grid.V.bit, h _ (.head _)] }, nofun, near⟩)
      e F.nodup ⟨rfl, rfl⟩ fun θ θ' η h l => ?_; swap
    · rw [live_val g (s.1 ▸ l)]
      simp only [k, Kind.V.val, e, x, y]
      rw [ite_congr rfl (fun _ => rfl) fun n => (M.bits h).2 (j.resolve_left n)]
      exact congrArg _ (Finset.sum_congr rfl fun p m => by rw [(M.bits h).1 p ((Finset.mem_range.1 m).trans_le w)])
    have B := K.2.2 w z
    have off {i} v (m : v ∈ (w.const i).axes) : v ∉ Grid.drawn.V source := fun n => by
      rw [show a.beside = _ from z] at apart; exact (show ∀ v ∈ _, v ∉ w.axes by simpa [meets] using apart) v n (mem_fix'.1 (mem_fix'.1 m).1).1
    refine { B with within := fun v m => (own v).2 (.inr ⟨e ▸ B.within m, off v m⟩), const := fun θ η r l => ?_ }
    obtain ⟨r', seat, at'⟩ := M.moved r
    rw [← val_congr (η := Readable.moved σ source t η) fun v m => assign_zip_off (off v m), B.const θ _ r' (s.1 ▸ (M.alive _ r').2.2 (seat ▸ (M.alive η r).1.1 l))]
    simp only [flat_map', y]
    rw [ite_congr rfl (fun _ => rfl) fun n => (M.chunk (j.resolve_left n) _ r' at').symm.trans
      (index_congr fun v m => map_inj_left.1 seat v (by simp [Grid.V.seat, Grid.place.V, m]))]
  cases o : Option.filter _ _ with
  | some q =>
    refine .lift (Makes.require.bind fun _ h => .pure ?_)
    obtain ⟨p, n, rfl, w⟩ := of_decide_eq_true h; obtain ⟨s, e⟩ := same n
    replace o := (Option.filter_eq_some_iff.1 o).1; unfold Tensor.form?.V at o; split at o; swap; · cases o
    rename_i z'; obtain ⟨rfl, z⟩ := Tensor.V.mk.inj z'; obtain ⟨⟨rfl, i, rfl⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 o
    obtain ⟨x, -, y⟩ := bit_cut p i.symm
    rw [z] at G; have g' := (G _ (.head _)).atoms _ (.head _); have d := g'.fine.kind
    refine M.form g d.2.2 e w fun θ η r l => ?_
    have := live_val (θ := θ) (η := η) g' (by rw [Atom.sized.V, d.1, d.2.1]; exact (congrArg (Alive · η) s.2).mpr l)
    rw [d.1, ← i] at this
    rw [named_val g (.inl ⟨_, k⟩) r, ind_pos (s.1 ▸ l).many, z, sumVal_eq, map_singleton, sum_singleton,
      val_eq_sumOn (A := []) r nodup_nil (by simp +contextual [vars.V, mem_variablesOf, e])]
    simp [sumOn, prodVal_eq, this, Kind.V.val, ← x, ← y, e]
  | none =>
    refine Copies.bind (Q := Memo t source σ) (fun _ m => .pure ⟨m, m⟩) fun l m => ?_
    cases o : l.find? _ with
    | some q =>
      obtain ⟨x, y⟩ := m q (mem_of_find?_eq_some o); obtain ⟨i, j⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (find?_some o :)).2
      obtain rfl : q.1.2 = place := eq_of_beq j
      exact .pure ⟨y.1, (x.alike (θ := 0) g i).1 ▸ y.2, fun θ θ' η B => by rw [y.3 _ _ _ B, (x.alike (θ := θ') g i).1, (x.alike g i).2], y.4⟩
    | none =>
      refine .need fun h => ?_
      have I := M.instead (place := place) (A := Atom.sized.V a); rw [F.bare] at I
      have note b (c : Copied t source σ place a b) : Copies t source σ
          (StateT.modifyGet (fun s => (PUnit.unit, ((a, place), b) :: s)) >>= fun _ => pure b) (Copied t source σ place a) :=
        fun l m => .pure ⟨forall_mem_cons.2 ⟨⟨g, c⟩, m⟩, c⟩
      have less {η p} (h : Alive (many (Atom.sized.V a)) η) : Alive (many ((Atom.sized.V a).filter p)) η :=
        h.sub (filter_subset _ (filter_subset_self _))
      split
      · have one := goods_one g rfl fun v m => (F.axes v m).2
        have := M.linked (x := ⟨1, [(a, a.axes)]⟩) S one (.cons (swapped_self one (by simp_all)) .nil) I fun v m _ => by
          simpa [vars.V, mem_variablesOf] using m
        refine (Copies.lift (M.named g ⟨forall_mem_singleton.2 this.1, fun θ θ' η B => ?_⟩)).bind note
        rw [sumVal_eq, map_singleton, sum_singleton, this.2 _ _ _ B, val_eq_sumOn (A := []) B.range nodup_nil (by simp [vars.V, mem_variablesOf])]
        simpa [sumOn, prodVal_eq] using ind_mul fun n => dead_val g (mt less n)
      refine .need fun held => (Copies.mapM fun x m => M.copyTerm C S (G x m) I fun v _ j => by simpa using all_eq_true.1 h v j).bind fun parts p =>
        (Copies.lift (M.named g ⟨(sum_copied p).1, fun θ θ' η B => ?_⟩)).bind note
      rw [(sum_copied p).2 _ _ _ B, named_val g (.inl ⟨_, k⟩) B.range]
      refine congrArg (ind · * _) (propext ⟨fun l v i m j => by_contra fun off => ?_, less⟩)
      obtain ⟨i, big⟩ := mem_filter.1 i
      by_cases n : { v with masks := [] } ∈ t.card :: Grid.shared.V t ++ place; swap
      · exact off (l v (mem_filter.2 ⟨mem_filter.2 ⟨i, decide_eq_true n⟩, big⟩) m j)
      have := Marks.dead (θ := θ) (of_decide_eq_true (all_eq_true.1 held v (mem_filter.2 ⟨i, decide_eq_true
        (mem_append.2 ((mem_append.1 n).imp_left (cons_subset_cons _ shared_sub ·)))⟩)) j) (M.goods S) (of_decide_eq_true big) off
      have one := M.at S B B.range; simp [prodVal_eq, Grid.V.seat] at this one; exact zero_ne_one (this.symm.trans one)
theorem Moves.copier (U : Unmasked (Grid.axes.V source)) (c) : ∀ n, Copier t source σ (copyAtom.V link t source c n)
  | 0 => fun _ _ _ _ _ _ => .fail
  | n + 1 => M.level U (Moves.copier U c n)
end Readable
