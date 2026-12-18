-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tensors that are 0 off the live entries of the axes C, as their rules are. -/
import Direct.Zone
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Finset Function
variable [Setting] (x : Both) (D : Dict) (C : Axes)
/-- a has masks of C only, and the values f where C is alive. -/
structure Lives (a : Tensor.V) (f : Env → ℤ) : Prop where
  (fair : a.Fair) (bears : ∀ v m, a.Bears v m → Bounds' C v m)
  val : ∀ η e, Match D η e → Alive C η → a.val x.θ η = f e
/-- Elsewhere both are 0. -/
structure Confined (a : Tensor.V) (f : Env → ℤ) : Prop extends Lives x D C a f where
  (off : ∀ η, InRange η → ¬Alive C η → a.val x.θ η = 0) (none : ∀ η e, Match D η e → ¬Alive C η → (f e : F) = 0)
variable {x D C} {E : Dict} {a b : Tensor.V} {f g : Env → ℤ} {y : Atom.V} {T B : Axes} {n : Nm} {gs : List Axes} {ixs : List Spec.Ix}
theorem Is.lives (h : Is x D a f) : Lives x D C a f := ⟨h.1.1, fun v m k => (h.1.plain v m k).elim, fun η e m _ => h.2 η e m⟩
theorem Lives.mul (h : Lives x D C a f) (k : Lives x D C b g) : Lives x D C (a * b) fun e => f e * g e :=
  have lit {a f} (h : Lives x D C a f) : HasOn (Alive C) a x.θ (a.val x.θ) :=
    ⟨h.fair, fun _ _ l => ⟨fun v m k => alive_iff.1 l v m (h.bears v m k), rfl⟩⟩
  have p := (lit h).mul (lit k)
  ⟨p.1, fun v m u => (bears_mul h.fair k.fair u).elim (h.bears v m) (k.bears v m), fun η e m l => by
    simp only [(p.2 η m.range l).2, h.val η e m l, k.val η e m l, Int.cast_mul]⟩
theorem Lives.marks (h : ShowsOn y B fun _ => 1) (s : B ⊆ C) : Lives x D C y fun _ => 1 :=
  ⟨(h.2 0).1, fun _ _ k => let ⟨w, i, u⟩ := h.1.1.bears.1 k; ⟨w, s i, u⟩, fun η _ m l => by
    simp [(h.2 _).2 η m.range, ind_pos (l.sub s)]⟩
namespace Confined
theorem all (h : Confined x D C a f) {η e} (m : Match D η e) : a.val x.θ η = f e := by
  by_cases l : Alive C η; exacts [h.val η e m l, (h.off η m.range l).trans (h.none η e m l).symm]
theorem left (h : Confined x D C a f) (k : Lives x D C b g) : Confined x D C (a * b) fun e => f e * g e :=
  ⟨h.1.mul k, fun η r d => mul_zero_of h.fair k.fair r (.inl (h.off η r d)), fun η e m d => by rw [Int.cast_mul, h.none η e m d, zero_mul]⟩
theorem right (k : Lives x D C b g) (h : Confined x D C a f) : Confined x D C (b * a) fun e => g e * f e :=
  ⟨k.mul h.1, fun η r d => mul_zero_of k.fair h.fair r (.inr (h.off η r d)), fun η e m d => by rw [Int.cast_mul, h.none η e m d, mul_zero]⟩
theorem congr (h : Confined x D C a f) (s : ∀ e, f e = g e) : Confined x D C a g := funext s ▸ h
theorem summed (h : Confined x D C a f) (p : B.Nodup ∧ Bare B) : Val (Tensor.summed.V a B) x.θ (sumOn B (a.val x.θ)) :=
  (Val.self h.fair).summed' p.1 p.2 fun η r v _ _ m k d => h.off η r fun l => d (alive_iff.1 l v m (h.bears v m k.1))
variable (E) (h : Confined x (E ++ D) C a f) (V : Dict.Valid (E ++ D))
include h V
theorem sum_at (p : B.Perm E.axes) : (B.Nodup ∧ Bare B) ∧ ∀ η e, Match D η e →
    (Tensor.summed.V a B).val x.θ η = Spec.summed (E.map (·.1)) f e := by
  have U := V.sub (List.sublist_append_left ..)
  have q : B.Nodup ∧ Bare B := ⟨p.nodup_iff.2 U.nodup, fun a m => U.bare a (p.subset m)⟩
  exact ⟨q, fun η e m => ((h.summed q).2 η m.range).trans ((sumOn_perm p).trans (m.sumOn V fun _ _ => h.all))⟩
/-- The sum over C has no masks. -/
theorem is (p : (Readable.bare C).Perm E.axes) : Is x D (Tensor.summed.V a C) (Spec.summed (E.map (·.1)) f) := by
  obtain ⟨q, k⟩ := h.sum_at E V p; rw [summed_bare]
  exact ⟨⟨(h.summed q).1, fun v m u => let ⟨u, w⟩ := (bears_summed q.2).1 u; let ⟨_, i, e, _⟩ := h.bears v m u; w (e ▸ mem_bare i)⟩, k⟩
/-- A sum over other axes. -/
theorem sums (p : B.Perm E.axes) (apart : ∀ v ∈ Readable.bare C, v ∉ B) : Confined x D C (Tensor.summed.V a B) (Spec.summed (E.map (·.1)) f) := by
  obtain ⟨q, k⟩ := h.sum_at E V p
  have off η (r : InRange η) (d : ¬Alive C η) : (Tensor.summed.V a B).val x.θ η = 0 := ((h.summed q).2 η r).trans
    ((sumOn_congr r fun ξ s u => h.off ξ s fun l => d ((alive_congr fun v m => u v (apart v m)).1 l)).trans sumOn_zero)
  exact ⟨⟨(h.summed q).1, fun v m u => h.bears v m ((bears_summed q.2).1 u).1, fun η e m _ => k η e m⟩, off,
    fun η e m d => (k η e m).symm.trans (off η m.range d)⟩
end Confined
/-- No mask lies on a single entry. -/
abbrev Broad' (C : Axes) : Prop := ∀ u ∈ C, 1 < u.size ∨ u.masks = []
theorem alive_behind (u : Unmasked T) (big : Broad' C) {η} : Alive (many (T ++ C)) η ↔ Alive C η :=
  (alive_many (List.forall_mem_append.2 ⟨fun v m => .inr (u v m), big⟩)).trans (alive_append.trans (and_iff_right u.alive))
theorem NamedOn.entire (h : NamedOn x n gs (T ++ C) y) (s : Spells D ixs gs) (u : Unmasked T) (big : Broad' C) :
    Confined x D C y ((Spec.Ex.leaf n ixs).val x.W) :=
  have all η e (m : Match D η e) : (y : Tensor.V).val x.θ η = (Spec.Ex.leaf n ixs).val x.W e := by
    rw [h.called η m.range, Ex.val_leaf, s η e m]
  have off η r d := h.off.2 η r (mt (alive_behind u big).1 d)
  ⟨⟨h.off.1, fun _ _ k => let ⟨w, i, e⟩ := h.bounded.bears.1 k
    ⟨w, (List.mem_append.1 i).resolve_left fun j => by simpa [u w j] using e.2, e⟩, fun η e m _ => all η e m⟩, off,
    fun η e m d => (all η e m).symm.trans (off η m.range d)⟩
theorem NamedOn.named (h : NamedOn x n gs T y) (u : Unmasked T) : Named x n gs y :=
  ⟨⟨h.off.1, fun _ _ k => u.bounds (h.bounded.bears.1 k)⟩, h.called⟩
variable [Booked] {H R post : Known} {l : Log} {names : List Nm} {tabs : List Tab}
theorem Tells.entire (V : D.Valid) (p : Spells D ixs gs) (st : Stores y (T ++ C) a) (laid : Covers gs (Readable.bare (T ++ C)))
    (u : Unmasked T) (big : Broad' C) (z : Spec.Ex) (s : ∀ x, H x → Confined x D C a (z.val x.W))
    (h : Tells (fun x => H x ∧ NamedOn x n gs (T ++ C) y) l names R tabs post) :
    Tells H (.kept y n gs :: l) (n :: names) (fun x => x.Zero (.leaf n ixs - z) ∧ R x) tabs post :=
  .cons (v := .kept y n gs) (show Covers gs y.axes from st.1.1.1 ▸ laid) (fun x k => (Off.stores (x := x) st (s x k).fair).1)
    (fun x k _ => (and_iff_left fun _ _ _ => trivial).trans (V.forall_iff fun η e m => by
      rw [(st.2 _ _ (.self (s x k).fair)).2 η m.range]; dsimp only
      rw [ind_mul fun d => (s x k).off η m.range (mt (alive_behind u big).2 d), (s x k).all m,
        ← p η e m, ← cast_zero, Ex.val_sub, Ex.val_leaf, Int.cast_sub, sub_eq_zero, eq_comm]))
    (fun x k _ c => ⟨k, c, st.1, .stores st (s x k).fair⟩) h nofun
end Readable.Direct
