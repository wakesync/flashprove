-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Held tables, the codes of q and k, and the constraints that join late. -/
import Chain.Region
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Model Bfloat Readable.Model Readable.Bfloat Readable.Chain Chain Function
open Far (queries keyCard keySlot farAt)
open Bf16 (Frame exactly warmth)
theorem index_zero {A : Axes} {η : Place} (h : ∀ v ∈ A, η v = 0) : index A η = 0 := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [index, h a (.head _), ih fun v m => h v (.tail _ m)]; rfl
theorem code_forms (P : Far.Setting) (floor : ℕ) : ∀ f ∈ P.code.mantissa :: P.code.raised :: if P.total then [Far.Total.level]
    else
    [Far.First.lacking, Far.First.exponent, Far.First.scale floor, Far.First.top], ∀ q ∈ f.ks, 0 + q.1 < P.code.width := by
  cases t : P.total <;> simp only [Far.Setting.code, t, if_true, Bool.false_eq_true, if_false, List.forall_mem_cons]
  · exact ⟨by decide, by decide, by decide, by decide, List.forall_mem_map.2 (by decide : ∀ i ∈ List.range 27,
      0 + (40 + i) < 75), by decide, nofun⟩
  · decide +kernel
variable [M : Readable.Far] [Setting] [Booked] [S : Lengthy] {i : ℕ} {x : Both} {C : Dy.Chain.Common.V} {name : String}
    {r : Dy.Chain.Region.V}
local notation "K" => M.setting
local notation "Z" => M.frame
variable {β : Type} {H R : Known} {D : Dict} {A : Axes} {g : List Axes} {names : List Nm} {B : β → Prop} {post : β → Known}
  {a : Tensor.V} {t : Grid.V}
theorem Has.fixZero {θ f} (h : Has a θ f) (p : Proper A) : Has (Tensor.fix.V a A 0) θ fun η => f fun v =>
    if v ∈ A then 0 else η v :=
  (h.fix p).congr fun η r => .trans (sumOn_congr r fun ξ s _ => if_congr
    ⟨fun e => index_inj s .zero p.volume_pos (e.trans (index_zero (by simp)).symm), index_zero⟩ rfl rfl) (sumOn_single p.1 0
        p.2.2)
theorem Equals.fixZero (E : Dict) {f} (h : Equals x (E ++ D) a f) (V : Dict.Valid (E ++ D)) (e : A = E.axes) :
    Equals x D (Tensor.fix.V a A 0) fun e => f fun v => if v ∈ E.map (·.1) then 0 else e v := by
  have U := V.sub (List.sublist_append_left ..); have n := V.vars; have k := V.nodup
  rw [List.map_append, List.nodup_append] at n; rw [Dict.axes, List.flatMap_append, List.nodup_append] at k
  have pos : ∀ v ∈ E.axes, 0 < v.size := List.forall_mem_flatMap.2 fun q m => pos_of_volume (by rw [U.size q m]; omega)
  refine e ▸ .of (h.has.fixZero ⟨U.nodup, U.bare, pos⟩) fun η e m => h.2 _ _ ⟨fun v p => ?_, fun v => ?_, fun q u =>
      ⟨?_, V.size q u⟩⟩
  · split; exacts [p, m.range v p]
  · split; exacts [Nat.zero_le _, m.ok v]
  obtain u | u := List.mem_append.1 u
  · exact (if_pos (List.mem_map_of_mem u)).trans (index_zero fun v w => if_pos (List.mem_flatMap_of_mem u w)).symm
  · exact (if_neg fun w => n.2.2 _ w _ (List.mem_map_of_mem u) rfl).trans ((m.same q u).1.trans
      (index_congr fun v w => (if_neg fun z => k.2.2 _ z _ (List.mem_flatMap_of_mem u w) rfl).symm))
theorem Fields.is {fields c} (f : Fields t fields true) (k : Sits x D t c) (key first n)
    (e : offset fields key = (first, n) ∧ first + n ≤ (fields.map (·.2)).sum := by decide) :
    Is x D (Grid.field.V t key) ((c.number first n).val x.W) := by rw [f.field, e.1]; exact .run k (f.width ▸ e.2)
/-- A step with one event. -/
theorem Yields.one {α} {m : RV α} {v : α → Event} {P : α → Prop} {j : α → XV β} (h : Does m fun y l => l = [v y] ∧ P y)
    (plain : ∀ y, (v y).Inside ∧ ∀ s, (v y).Alters s s) (go : ∀ y, P y → ∃ H' names' R', Yields H' (j y) B names' R' post ∧
      ∀ l z, Tells H' l names' R' [] z → Tells H (v y :: l) names R [] z) : Yields H (StateT.lift m >>= j) B names R post :=
  Declares.bind (.lift (h.mono fun y _ q => ⟨q, by simpa [q.1] using (plain y).2⟩)) fun y _ ⟨e, p⟩ =>
    let ⟨_, _, _, u, w⟩ := go y p
    e ▸ Declares.mono u fun _ _ q => ⟨q.1, List.forall_mem_cons.2 ⟨(plain y).1, q.2.1⟩, w _ _ q.2.2⟩
theorem Yields.zeroed {j : Unit → XV β} (V : D.Valid) (z : Spec.Ex) (s : ∀ x, H x → Is x D a (z.val x.W)) (go :
    Yields H (j ()) B names R post) :
    Yields H (StateT.lift (rule.V a (Tensor.sized.V a true) []) >>= j) B names (fun x => x.Zero z ∧ R x) post :=
  .one .rule (fun _ => ⟨trivial, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩) fun _ _ => ⟨_, _, _, go, fun _ _ => .rule V z s⟩
theorem Yields.held (c : Spec.Cell) {key along j2 slots lanes fields w} {j : Grid.V → XV β} (V : D.Valid) (p : Spells D c.ixs g)
    (perm : (card :: along ++ j2 ++ slots ++ lanes).Perm A) (laid : Covers g A) (b : Bare A) (width : (fields.map (·.2)).sum = w)
    (go : ∀ t, Fields t fields true → Laid t.toP A w → Yields (fun x => H x ∧ Sits x D t c) (j t) B names R post) :
    Yields H (Dy.Chain.held.V name key along j2 slots lanes fields >>= j) B (c.table :: names) (fun x => x.Bits (c, w) ∧
        R x) post :=
  .one (.table c.table g fun v m => b v (perm.subset (.tail _ m))) (fun _ => ⟨trivial, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩) fun t ⟨f,
      e⟩ =>
    have axes : (Grid.axes.V t).Perm A := by simpa [Grid.axes.V, Grid.place.V, e] using perm
    ⟨_, _, _, go t f ⟨axes, f.good.masks, f.width.trans width⟩, fun _ _ q => .table V p f.good
      ⟨laid.1, fun _ m => axes.symm.subset (laid.2.1 m), fun v m => laid.2.2 v (axes.subset m)⟩ (f.width.trans width)
      (q.mono (fun _ k => ⟨k.1, k.2.2⟩) .rfl (fun _ _ => .rfl) fun _ => id) fun _ => trivial⟩
theorem Yields.part {f} {j : Tensor.V → XV β} (G : t.Good) (w : ∀ q ∈ f.ks, 0 + q.1 < t.table.width)
    (go : ∀ a, (∀ x {D c}, Sits x D t c → Is x D a ((f.ex c 0).val x.W)) → Yields H (j a) B names R post) :
    Yields H ((StateT.lift (StateT.lift (stored.V name (formAt.V t 0 f) (Tensor.sized.V (formAt.V t 0 f) false))) >>= fun y :
        Atom.V =>
      Pure.pure (y : Tensor.V)) >>= j) B names R post := by
  rw [(has_formAt ⟨G.axes, G.masks⟩ (θ := 0)).1.sized]
  exact .assoc (.stored G.axes.2.1 fun y _ _ u => go y fun x _ _ k => (k.form w).of_has u)
def exponentOf (i : ℕ) (s : Bf16.Site) (least : ℤ) : Spec.Ex :=
  4 * s.form Bf16.Store.level + Far.First.exponent.ex (Far.codes i s) 0 - 127 + .num least
theorem Yields.codes {v s y key least floor} (e : s.entry = Bf16.turnedEntry)
    (h : Sited (channelDict v A) (tokGroups ++ [A, coordinates]) (card :: [] ++ tokens.tail ++ (A ++ coordinates)) false s y) :
    Yields (Spread · s.table.table (tokGroups ++ [A, coordinates]) y.table) (Dy.Chain.codes.V name key y A least floor)
      (Laid ·.1.toP (tokens ++ A ++ coordinates) code.width) [(Far.codes i s).table]
      (fun x => x.Bits (Far.codes i s, code.width) ∧ ∀ z ∈ (tying K i s 0 0).take (if isTotal then 2 else 1), x.Zero z)
      fun u x => Sits x (channelDict v A) u.1 (Far.codes i s) ∧ (isTotal = false → Is x (channelDict v A) u.2.1 ((exponentOf i s
          least).val x.W) ∧
        Is x ((v, A) :: tokDict) u.2.2 ((squareOf i s floor).val x.W)) := by
  have axes : (Grid.axes.V y.table).Perm (tokens ++ A ++ coordinates) := List.append_assoc .. ▸ h.axes
  have cell x k f (w : ∀ q ∈ f.ks, q.1 < 44) : Is x (channelDict v A) _ ((s.form f).val x.W) := Is.named (name := "cell") (a :=
      Site.form.V y f) <| by
    have := h.laid.table.2.2; rw [h.same.1, e] at this; rw [Bf16.Site.form, ← h.same.2.1]
    exact (Spread.sits k h.good h.spells).form fun q u =>
        by have := w q u; have : 44 ≤ Bf16.turnedEntry.width := (by decide); omega
  unfold Dy.Chain.codes.V
  refine .held _ h.valid h.spells (.of_eq (by simp [tokens])) ⟨h.covers.1, fun _ m => axes.subset (h.covers.2.1 m),
    fun v m => h.covers.2.2 v (axes.symm.subset m)⟩ (fun v m => h.good.axes.2.1 v (axes.symm.subset m)) (by simp) fun t f L => ?_
  have w := code_forms K floor; rw [← show t.table.width = (K).code.width from L.2.2] at w
  refine .one (.change (v := .coded t _) fun _ _ _ _ => id) (fun _ => ⟨trivial, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩) fun _ _ =>
    ⟨_, _, _, ?_, fun _ _ q => q.skip ⟨rfl, trivial, trivial, fun _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
  refine .part f.good (w _ (.head _)) fun _ p => .part f.good (w _ (.tail _ (.head _))) fun _ q => ?_
  rw [h.same.1, e]
  cases z : isTotal <;> simp only [tying, z, if_true, if_false, Bool.false_eq_true, List.forall_mem_cons, List.take] at w ⊢
  · refine .zeroed h.valid _ (fun x k => ((((p x k.2).mul (q x k.2)).sub (k.2.form w.2.2.1)).sub (cell x k.1 _
      (by decide))).congr fun _ _ _ => by
      simp only [Ex.val_sub, Ex.val_mul]; rfl) (.part f.good w.2.2.2.2.1 fun _ u => .part f.good w.2.2.2.2.2.1 fun _ o =>
        .mono (.pure L fun x k => ⟨k.2, fun _ => ⟨?_, ?_⟩⟩) .rfl (by simp))
    · exact ((((Is.ofNat.mul (cell x k.1 _ (by decide))).add (k.2.form w.2.2.2.1)).sub .ofNat).add .natCast).congr fun _ _ _ => by
        simp only [exponentOf, Ex.val_sub, Ex.val_mul, Ex.val_add]; rfl
    · have p : List.Perm (channelDict v A) ([(Bf16.pair, pairs), (Bf16.side, [side])] ++ (v, A) :: tokDict) :=
        (List.perm_middle (l₁ := [_, _])).symm
      exact (Is.sums _ (((u x k.2).mul (o x k.2)).mono p.subset) ⟨(p.map _).nodup_iff.1 h.valid.vars,
          (p.flatMap_right _).nodup_iff.1 h.valid.nodup,
        fun a m => h.valid.bare a ((p.flatMap_right _).mem_iff.2 m), fun a m => h.valid.size a (p.mem_iff.2 m)⟩ (.of_eq
            rfl)).congr fun _ _ _ => rfl
  · exact .zeroed h.valid _ (fun x k => (((p x k.2).mul (q x k.2)).sub (Is.ofNat.mul (cell x k.1 _ (by decide)))).congr fun _ _
      _ => by
      simp only [Ex.val_sub, Ex.val_mul]; rfl) (.zeroed h.valid _ (fun x k => ((k.2.form w.2.2.1).sub (cell x k.1 _
          (by decide))).congr
        fun _ _ _ => (Ex.val_sub ..).symm) (.mono (.pure L fun x k => ⟨k.2, nofun⟩) .rfl (by simp)))
theorem enters_code (w : t.table.width = code.width) :
    Enters t (code.rules.flatMap fun ρ => [.entry t (ρ.map (.map (formAt.V t 0) (formAt.V t 0)))]) (code.rules.flatMap fun ρ =>
        [ρ.ex · 0]) :=
  .flatMap fun ρ m => ⟨by simp, fun G => List.forall_mem_singleton.2 ⟨G, List.forall_mem_map.2 fun _ _ =>
    have {f} := (has_formAt ⟨G.axes, G.masks⟩ (θ := 0) (first := 0) (f := f)).1; ⟨this, this⟩⟩, fun x D c η e k u => by
    have s := (of_decide_eq_true (Far.code_small K ρ m)).1
    simp only [List.forall_mem_singleton, Event.At, Never.ex, Ex.val_total, List.map_map, ← cast_zero, Int.cast_list_sum]
    rw [← show t.table.width = (K).code.width from w] at s
    exact iff_of_eq (congrArg (Vanishes ∘ List.sum) (List.map_congr_left fun q n =>
        (congrArg₂ _ ((k.form (by simpa using (s q n).1)).2 η e u)
      ((k.form (by simpa using (s q n).2)).2 η e u)).trans (Int.cast_mul ..).symm))⟩
theorem Tells.rules {as : List Tensor.V} (G : ∀ x, H x → ∀ a ∈ as, a.Good) : Tells H (as.flatMap ([.rule ·])) []
    (fun x => ∀ a ∈ as, ∀ η, InRange η → Vanishes (a.val x.θ η)) [] fun _ => True := by
  induction as with
  | nil => exact (nil fun _ _ => trivial).mono (fun _ => id) .rfl (by simp) fun _ => id
  | cons a as ih => exact (cons (v := .rule a) trivial (G · · a (.head _)) (fun _ _ _ => and_iff_right trivial) (fun _ k _ _ => k)
      (ih fun x k b m => G x k b (.tail _ m))).mono (fun _ => id) .rfl (fun _ _ => by rw [List.forall_mem_cons]; rfl) fun _ => id
theorem clamps_none {l : Log} (h : ∀ v ∈ l, (∃ t p, v = .entry t p) ∨ ∃ a, v = .rule a) : Clamps l [] := by
  induction l with
  | nil => rfl
  | cons v l ih => obtain ⟨_, _, rfl⟩ | ⟨_, rfl⟩ := h v (.head _) <;> exact ih fun v m => h v (.tail _ m)
theorem proves_bound (h : r.Laid) : Proves (r.Is i) (Dy.Chain.Region.bound.V r) (fun _ => True) []
    (fun x => ∀ z ∈ (heldRules K Z slotted i).zero, x.Zero z) fun _ _ => True := by
  have each t := Does.forM (l := code.rules) fun ρ _ => (Does.zeroProducts (t := t) (l := ρ.map (.map (formAt.V t 0) (formAt.V t
      0)))).mono
    fun _ _ => And.left
  have last := Does.forM (l := r.bounds) fun a _ => (Does.rule (a := a) (latest := [])).mono fun _ _ => And.left
  have codes {l R} (u : Tells (r.Is i) l [] R [] fun _ => True) := (u.enters (enters_code h.1.k.2.2) (Dict.valid _) fun _ =>
      (·.k)).enters
    (enters_code h.1.q.2.2) (Dict.valid _) fun _ => (·.q)
  have rules := Tells.rules (H := r.Is i) fun _ k => k.bounds.1
  unfold Dy.Chain.Region.bound.V; simp only [List.forIn_cons, List.forIn_nil]
  refine Does.assoc (.assoc ((each _).bind fun _ _ a => .pure_bind (.assoc (.assoc ((each _).bind fun _ _ b =>
      .pure_bind (.pure_bind ?_)))))); subst a b
  cases z : isTotal
  · have f := h.2.1 z
    refine Does.zeroProduct.one fun _ _ => Does.zeroProduct.one fun _ _ => last.mono fun _ _ c => c ▸ ⟨trivial,
        clamps_none (by simp +contextual [or_imp]),
      (codes ((rules.entry (.product (z := fun c => let all := c.number 0 7 + c.number 7 7 + c.number 14 7 - 126; all * all)
          fun x D c k => ?_)
        (Dict.valid _) fun _ => (·.rows)).entry (.product (z := fun c => c.number 0 7 * c.number 7 7) fun x D c k =>
            ?_) (Dict.valid _)
        fun _ => (·.rows))).mono (fun _ => id) .rfl (fun x k => ?_) fun _ => id⟩
    · have := (((f.is k "plus" 0 7).add (f.is k "minus" 7 7)).add (f.is k "left" 14 7)).sub (.ofNat (k := 126))
      exact ⟨_, _, this, this, fun _ => by simp only [Ex.val_mul, Ex.val_sub, Ex.val_add]; rfl⟩
    · exact ⟨_, _, f.is k "plus" 0 7, f.is k "minus" 7 7, fun _ => rfl⟩
    · rw [k.bounds.2]; simp [heldRules, Rules.all, Far.Code.laid, Far.bounding, z, or_imp, forall_and, ← List.map_eq_flatMap]
  · refine last.mono fun _ _ c => c ▸ ⟨trivial, clamps_none (by simp +contextual [or_imp]), (codes rules).mono (fun _ =>
      id) .rfl (fun x k => ?_) fun _ => id⟩
    rw [k.bounds.2]; simp [heldRules, Rules.all, Far.Code.laid, Far.bounding, z, or_imp, forall_and, ← List.map_eq_flatMap]
end Readable.Direct.Dy
