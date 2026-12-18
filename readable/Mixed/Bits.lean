-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables of bits whose lanes are positions: one-hots and curves (KL.Bf16.Mix.Spliced, Laid). -/
import Mixed.Twins.Steps
import Mixed.ScanShape
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Finset Readable.Model Model Readable.Bfloat Bfloat Readable.Mixed Mixed
open Bf16.Mix (Spliced Laid Turn)
variable [Setting] {x : Both} {D : Dict} {t : Grid.V} {T : Spliced} {up down a first n : ℕ} {y : Tensor.V} {p : (ℕ → ℚ) → Tensor.V}
/-- Plane k + down of the table is plane k + up of the entry. -/
def Onto (x : Both) (D : Dict) (t : Grid.V) (T : Spliced) (up down : ℕ) : Prop :=
  t.Good ∧ ∀ η e, Match D η e → ∀ k a, a + down = k + up → k < t.table.width → t.at x.θ η k = T.bits x.W e a
abbrev Forms (x : Both) (D : Dict) (T : Spliced) (y : Tensor.V) (f : Spec.Lin) : Prop := Is x D y fun e => f.val (T.bits x.W e)
theorem Sits.onto_left (h : Sits x D t ⟨T.a, T.ixs⟩) (w : t.table.width = T.first + T.cut) : Onto x D t T 0 T.first :=
  ⟨h.1, fun η e m k a u lt => by rw [h.2 η e m k lt, Spliced.bits, if_pos (by omega), show T.first + a = k by omega]; rfl⟩
theorem Sits.onto_right (h : Sits x D t ⟨T.b, T.ixs⟩) : Onto x D t T T.cut 0 :=
  ⟨h.1, fun η e m k a u lt => by rw [h.2 η e m k lt, Spliced.bits, if_neg (by omega), show a - T.cut = k by omega]; rfl⟩
theorem Onto.run (h : Onto x D t T up down) (u : a + down = first + up) (w : first + n ≤ t.table.width) :
    Forms x D T (t.run first n) (.number a n) := .of (.run h.1 w) fun η e m => by
  simp only [Spec.Lin.val_number, spell]; push_cast
  exact sum_congr rfl fun k l => by rw [h.2 η e m _ (a + k) (by omega) (by have := mem_range.1 l; omega)]
/-- p gives the forms of a one-hot on n planes from a on. -/
def HotPlanes (x : Both) (D : Dict) (T : Spliced) (a n : ℕ) (p : (ℕ → ℚ) → Tensor.V) : Prop := ∀ f, (∀ j, Dyad (f j)) →
  Equals x D (p f) fun e => f 0 + ∑ k ∈ range n, (f (k + 1) - f 0) * T.bits x.W e (a + k)
theorem HotPlanes.pick (h : HotPlanes x D T a n p) (g : ℕ → ℤ) {f : ℕ → ℚ} (e : ∀ j, f j = (g j : ℚ) := by intro; simp) : Forms x D T (p f) (.pick a n g) :=
  ((h f fun j => e j ▸ .intCast _).congr fun _ _ _ => by simp [Spec.Lin.pick, Spec.Lin.val_weighed, e]).is
theorem HotPlanes.among (h : HotPlanes x D T a n p) (g) : Forms x D T (States.among.V p g) (Bf16.among a n g) := h.pick _ fun _ => by split <;> simp
theorem HotPlanes.state (h : HotPlanes x D T a n p) : Forms x D T (p (↑)) (Bf16.state a n) := h.pick _
theorem Is.two {k : ℕ} {z : ℤ} (e : z = k := by rfl) : Is x D (two.V z) fun _ => 2 ^ k := (Equals.two.congr fun _ _ _ => by simp [e]).is
theorem Forms.spelled {c : Laid} {o r f} (h : HotPlanes x D T c.piece c.count p) (u : Forms x D T o f) (v : Forms x D T r (.number c.r c.curve.places)) :
    Forms x D T (spelledLog.V c.curve o p r) (c.spelled f) :=
  ((((Is.two rfl).mul h.state).add v).add ((Is.two (k := 20)).mul u)).congr fun _ _ _ => by simp [Laid.spelled]; ring
theorem hot_of {key} (F : Grid.field.V t key = t.run first n) (z : 0 < n) (w : first + n ≤ t.table.width) (h : Onto x D t T up down)
    (u : a + down = first + up) : let l := Grid.planes.V t key
    HotPlanes x D T a n fun f => Grid.form.V t (fun k => if l.head! ≤ k ∧ k < l.head! + l.length then f (k + 1 - l.head!) - f 0 else 0) (f 0) := by
  obtain ⟨b, m, e⟩ : ∃ b m, Grid.planes.V t key = List.range' b m := ⟨_, _, rfl⟩
  have same k (lt : k < t.table.width) : b ≤ k ∧ k < b + m ↔ first ≤ k ∧ k < first + n := by
    have := congrArg (fun y => (Tensor.form?.V y).get!.2.coef k = 0) F
    simp only [Grid.field.V, e, Grid.V.run, Grid.number.V, form?_form, Option.get!_some, coef_form, if_pos lt] at this
    simp at this; omega
  have := (same first (by omega)).2 (by omega); have := (same b (by omega)).1 (by omega)
  obtain rfl : b = first := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (show 0 < m by omega)
  intro l f d; rw [show l.head! = b by simp [l, e, List.range'_succ], show l.length = 0 + m + 1 by simp [l, e]]
  have d' k : Dyad (f k - f 0) := sub_eq_add_neg (f k) _ ▸ (d k).add (Dyad.neg.2 (d 0))
  refine .of (.form h.1 ⟨d 0, fun k => by split; exacts [d' _, .zero]⟩) fun η e m => ?_
  obtain ⟨r, s⟩ := Nat.exists_eq_add_of_le w
  rw [sum_congr rfl fun k l => by rw [if_congr (same k (mem_range.1 l)) rfl rfl], s, sum_range_add, sum_range_add,
    sum_eq_zero fun k l => by simp [(mem_range.1 l).not_ge], sum_eq_zero (s := range r) fun k l => by simp, zero_add, add_zero, map_add, map_sum, Dya.rat_cast (d 0)]
  refine congrArg _ (sum_congr rfl fun k l => ?_)
  have l := mem_range.1 l
  rw [if_pos (by omega), map_mul, Dya.rat_cast (d' _), h.2 η e m _ (a + k) (by omega) (by omega), map_intCast, show b + k + 1 - b = k + 1 by omega]

variable [Booked] {α β : Type} {H R : Known} {C : β → Prop} {names : List Nm} {post : β → Known} (V : D.Valid)
namespace Yields
theorem lifted {γ} {m : RV γ} {k : γ → RV α} {j : α → XV β} (h : Yields H (StateT.lift m >>= fun y => StateT.lift (k y) >>= j) C names R post) :
    Yields H (StateT.lift (m >>= k) >>= j) C names R post := h
theorem lifted_pure {y} {j : α → XV β} (h : Yields H (j y) C names R post) : Yields H (StateT.lift (Pure.pure y) >>= j) C names R post := h
theorem event {m : RV Unit} {v : Event} {j : Unit → XV β} {names' R'} (h : Does m fun _ l => l = [v] ∧ True) (i : v.Inside ∧ ∀ s, v.Alters s s)
    (k : ∀ l post, Tells H l names R [] post → Tells H (v :: l) names' R' [] post) (g : Yields H (j ()) C names R post) :
    Yields H (StateT.lift m >>= j) C names' R' post :=
  Declares.bind (.lift (h.mono fun _ _ q => And.intro q.1 (by simpa [q.1] using i.2))) fun _ _ e => e ▸ Declares.mono g fun _ _ q =>
    ⟨q.1, List.forall_mem_cons.2 ⟨i.1, q.2.1⟩, k _ _ q.2.2⟩
include V
theorem rule {j : Unit → XV β} (z : Spec.Ex) (s : ∀ x, H x → Is x D y (z.val x.W)) (g : Yields H (j ()) C names R post) :
    Yields H (StateT.lift (rule.V y (Tensor.sized.V y true) []) >>= j) C names (fun x => x.Zero z ∧ R x) post :=
  event Does.rule ⟨trivial, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ (fun _ _ => .rule V z s) g
theorem entry {j : Unit → XV β} {ps} (r : Never) (G : t.Good)
    (s : ∀ x, H x → List.Forall₂ (fun p (q : Spec.Lin × Spec.Lin) => Forms x D T p.1 q.1 ∧ Forms x D T p.2 q.2) ps r) (g : Yields H (j ()) C names R post) :
    Yields H (StateT.lift (Grid.zeroProducts.V t ps) >>= j) C names (fun x => x.Zero (r.on T) ∧ R x) post :=
  event Does.zeroProducts ⟨trivial, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ (fun _ _ h => .cons (v := .entry t ps) trivial
    (fun x k => ⟨G, by
      have := s x k; clear * - this
      induction this with
      | nil => nofun
      | cons u _ ih => exact List.forall_mem_cons.2 ⟨⟨u.1.1, u.2.1⟩, ih⟩⟩)
    (fun x k _ => (and_iff_right trivial).trans (V.forall_iff fun η e m => by
      rw [Bf16.Mix.never_val, ← cast_zero, Event.At]; congr! 1
      have := s x k; clear * - this m
      induction this with
      | nil => simp [Never.val]
      | cons u _ ih => simp [Never.val, u.1.2 η e m, u.2.2 η e m] at ih ⊢; rw [ih])) (fun _ k _ _ => k) h) g
theorem statesOf {key} {j : _ → XV β} (F : Grid.field.V t key = t.run first n) (G : t.Good) (w : 0 < n ∧ first + n ≤ t.table.width)
    (u : a + down = first + up) (s : ∀ x, H x → Onto x D t T up down)
    (g : ∀ p : (ℕ → ℚ) → Tensor.V, (∀ f, (p f).axes = Grid.axes.V t) → (∀ x, H x → HotPlanes x D T a n p) → Yields H (j p) C names R post) :
    Yields H (StateT.lift (statesOf.V t key) >>= j) C names (fun x => x.Zero ((Bf16.hot a n).on T) ∧ R x) post :=
  have k x (h : H x) := hot_of F w.1 w.2 (s x h) u
  lifted (entry V _ G (fun x h => by
    have : Forms x D T _ (.weighed a n 1) := ((k x h).pick (min · 1) (f := (min · 1))).congr fun _ _ _ => by simp [Spec.Lin.pick, Spec.Lin.val_weighed]
    exact .cons ⟨this, (this.sub .ofNat).congr fun _ _ _ => by simp⟩ .nil) (lifted_pure (g _ (fun _ => rfl) k)))
omit V
/-- The fields of a curve lie from plane f on. -/
def _root_.Readable.Direct.Dy.laying (fields : List (String × ℕ)) (key : String) (places w : ℕ) : List Turn → ℕ → ℕ → Bool
  | [], _, _ => true
  | s :: l, i, f => offset fields (key ++ toString i) = (f, s.width) ∧ f + s.width ≤ w ∧ (s.read ≤ places ∧ s.cut ≤ s.width) ∧ laying fields key places w l (i + 1) (f + s.width)
include V
theorem curve (c : Laid) {key fields r f} {j : _ → XV β} (F : Fields t fields true) (e : y = t.run r c.curve.places)
    (w : laying fields key c.curve.places t.table.width c.curve.turns 0 f ∧ r + c.curve.places ≤ t.table.width)
    (u : c.first + down = f + up ∧ c.r + down = r + up) (s : ∀ x, H x → Onto x D t T up down ∧ HotPlanes x D T c.piece c.count p)
    (g : ∀ z, (∀ x, H x → Forms x D T z c.out) → Yields H (j z) C names R post) :
    Yields H (StateT.lift (curve.V c.curve t key p y) >>= j) C names (fun x => (∀ z ∈ c.rules, x.Zero (z.on T)) ∧ R x) post := by
  subst e; unfold curve.V Laid.rules; unfold Laid.out at g
  have start x (h : H x) : Forms x D T (p fun j => c.curve.first[j]!) (c.of c.curve.first) := (s x h).2.pick _
  obtain ⟨w, w'⟩ := w; obtain ⟨u, u'⟩ := u
  generalize (p fun j => c.curve.first[j]!) = q, c.of c.curve.first = Q, c.curve.turns = l, c.first = a, 0 = i at *
  induction l generalizing q Q a i f with
  | nil => exact (lifted_pure (g q start)).mono .rfl fun _ _ => by simp [Laid.steps]
  | cons z l ih =>
    obtain ⟨o, le, ⟨read, cut⟩, w⟩ := of_decide_eq_true w
    rw [List.zipIdx_cons, List.foldlM_cons]; dsimp only
    rw [show Grid.field.V t (toString key ++ toString i) = t.run f z.width by rw [F.field]; exact o ▸ rfl, from_run w', from_run le]
    refine .mono ?_ .rfl fun _ _ => and_assoc.symm.trans (and_congr_left' (List.forall_mem_cons (p := fun z : Never => Both.Zero _ (z.on T))).symm)
    refine lifted (lifted (rule V _ (fun x h => ?_) (lifted_pure ?_))); swap; refine ih _ _ _ _ g (fun x h => ?_) w (by omega); swap
    · exact (((s x h).1.run u le).sub (((start x h).mul ((s x h).1.run (a := c.r + (c.curve.places - z.read)) (by omega) (by omega))).add
        ((s x h).2.pick (fun j => z.coefs.getD j 0 * 2 ^ z.read + (2 * z.raised + 1) * 2 ^ (z.cut - 1))))).congr fun _ _ _ => by
        simp [Bf16.Mix.never_val, Never.val, Nat.sub_sub_self read]; ring
    · exact (((s x h).1.run (a := a + z.cut) (by omega) (by omega)).sub .intCast).congr fun _ _ _ => by simp
omit V
variable [M : Mixed] [Short]
/-- The table holds the cell c. -/
theorem bitTable {name kind features wait fields slots g} {j : _ → XV β} (c : Spec.Cell) (V : D.Valid) (p : Spells D c.ixs g)
    (laid : Covers g (tokens ++ features ++ slots)) (b : Bare (features ++ slots))
    (h : ∀ t, Fields t fields true → (Grid.axes.V t).Perm (tokens ++ features ++ slots) → Yields (fun x => H x ∧ Sits x D t c) (j t) C names R post) :
    Yields H (bitTable.V name kind features wait fields slots >>= j) C (c.table :: names)
      (fun x => x.Bits (c, (fields.map (·.2)).sum) ∧ R x) post := by
  refine .assoc (Declares.bind (.lift ((Does.table c.table g ?_).mono fun _ _ q => And.intro q (by simp [q.1, Event.Alters]))) ?_)
  · simpa [Bare, or_imp, forall_and, slot, span, Model.pos, axis] using b
  rintro t _ ⟨rfl, f, a⟩
  have perm : (Grid.axes.V t).Perm (tokens ++ features ++ slots) := by
    simp [Grid.axes.V, Grid.place.V, a, tokens, position_eq]; rw [← List.append_assoc]; exact List.perm_append_singleton ..
  refine Declares.mono (Yields.assoc (.closeAfter (h t f perm))) fun _ _ q => ⟨q.1, List.forall_mem_cons.2 ⟨trivial, q.2.1⟩,
    .table V p f.good ⟨laid.1, fun _ m => perm.symm.subset (laid.2.1 m), fun a m => laid.2.2 a (perm.subset m)⟩ f.width
      (q.2.2.mono (fun _ k => ⟨k.1, k.2.2⟩) .rfl (fun _ _ => .rfl) fun _ => id) fun _ => trivial⟩
end Yields
end Readable.Direct.Dy
