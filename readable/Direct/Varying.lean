-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Forms whose coefficients vary along a table. -/
import Direct.Relation
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Finset Function
variable [Setting] [Booked] {a : Tensor.V} {t : Grid.V}
theorem val_fix_one {θ f v n} (h : Val a θ f) (p : Proper [v]) (lt : n < v.size) : Val (Tensor.fix.V a [v] n) θ fun η => f (update η v n) := by
  have u := p.2.1.unmasked
  refine (h.fix (u.bare.symm ▸ p) u.fitted).congr fun η _ => ?_
  simp [u.bare, u.alive, sumOn, index_one, lt]
theorem ind_congr' {p : Prop} {x y : F} (h : p → x = y) : ind p * x = ind p * y := by by_cases c : p <;> simp [*]
theorem exists_atom {A} {u : Atom.V} {P : Atom.V → Prop} (e : A = u.axes) (h : P u) : ∃ w : Atom.V, Tensor.V.mk A [⟨1, [(u, A)]⟩] = w ∧ P w :=
  ⟨u, e ▸ rfl, h⟩
/-- Form i has the coefficients at (i, plane). -/
theorem Does.varyingOn {form plane : Axis} (G : t.Fair) (p : Proper (form :: plane :: Grid.axes.V t)) (fair : a.Fair) {φ : Place → F}
    (h : ∀ θ η, InRange η → t.live η → a.val θ η = φ η) :
    Does (Grid.varying.V t a form plane) fun y log => (∃ keeps, log = [.chunks t keeps]) ∧ ∀ i, ∃ u : Atom.V, y i = u ∧ Bordered u (Grid.sized.V t) ∧
      (i < form.size → ∀ θ, Val u θ fun η => let coef j := φ (update (update η form i) plane j)
        ind (t.live η) * (coef 0 + ∑ j ∈ range (plane.size - 1), coef (j + 1) * t.at θ η j)) := by
  unfold Grid.varying.V; extract_lets C axes
  have bs : Readable.bare (Grid.sized.V t) = Grid.axes.V t := bare_masked.trans G.axes.2.1.unmasked.bare
  have cs : C ⊆ Grid.sized.V t := by
    unfold C; split; exacts [fun _ m => List.mem_of_mem_drop (List.mem_of_mem_take m), List.nil_subset _]
  have c : Readable.bare C = t.j1 ∨ C = [] := by
    unfold C; split; swap; · exact .inr rfl
    left; rw [List.extract_eq_take_drop, Readable.bare, List.map_take, List.map_drop, ← Readable.bare, bs]; simp [Grid.axes.V, Grid.place.V]
  generalize hB : Readable.bare C = B at c
  have pf : Proper [form] := p.of_sub (by simp) (by simp)
  have pp : Proper [plane] := p.of_sub (by simp) (by simp)
  have ba : Readable.bare axes = form :: B ++ [plane] := by
    rw [show axes = [form] ++ C ++ [plane] from rfl, bare_append, bare_append, pf.2.1.unmasked.bare, pp.2.1.unmasked.bare, hB]; rfl
  have c : B = t.j1 ∨ B = [] := c.imp_right fun e => by rw [← hB, e]; rfl
  have sub : B.Sublist (Grid.axes.V t) := by rcases c with c | c <;> simp [c, Grid.axes.V, Grid.place.V]
  have q : (form :: B ++ [plane]).Subperm (form :: plane :: Grid.axes.V t) :=
    ((List.perm_append_singleton plane B).cons form).subperm.trans ((sub.cons_cons _).cons_cons _).subperm
  have P : Proper (form :: B ++ [plane]) := ⟨q.elim fun _ y => y.1.nodup_iff.1 (p.1.sublist y.2), fun v m => p.2.1 v (q.subset m), fun v m => p.2.2 v (q.subset m)⟩
  have U : Proper B := ⟨G.axes.1.sublist sub, fun v m => G.axes.2.1 v (sub.subset m), fun v m => G.axes.2.2 v (sub.subset m)⟩
  have P' : Proper (Readable.bare axes) := ba ▸ P
  have fit : Fitted axes := fitted_append.2 ⟨fitted_append (A := [form]).2 ⟨pf.2.1.unmasked.fitted, G.masks.sub cs⟩, pp.2.1.unmasked.fitted⟩
  have n := p.1; simp only [List.nodup_cons, List.mem_cons, not_or] at n
  have off {η : Place} {i j} v (m : v ∈ Grid.axes.V t) : update (update η form i) plane j v = η v :=
    (update_of_ne (by rintro rfl; exact n.2.1 m) ..).trans (update_of_ne (by rintro rfl; exact n.1.2 m) ..)
  have live {η i j} (l : t.live η) : t.live (update (update η form i) plane j) := (alive_congr fun v m => off v (bs ▸ m)).2 l
  refine made makes_evaluable fun _ shown => require fun w => made (.pure (Q := (· = _)) rfl) ?_
  rintro _ rfl; refine made (.pure (Q := (· = _)) rfl) ?_
  rintro _ rfl; refine one (change (v := .chunks t _) fun _ _ _ _ => id) fun _ _ => made (.pure (Q := (· = _)) rfl) ?_
  rintro _ rfl
  refine made (fun _ => gives_tagged.mono fun _ _ _ ⟨id, _, _, e⟩ => Exists.intro id e) ?_
  rintro _ ⟨id, rfl⟩
  have s : a.axes ⊆ Readable.bare axes := fun v m => by simpa using List.all_eq_true.1 (of_decide_eq_true w).1 v m
  refine pure ⟨⟨_, rfl⟩, fun i => ?_⟩
  refine exists_atom rfl ⟨?_, fun hi θ => ?_⟩
  · exact ⟨⟨bs.symm, bs.symm ▸ G.axes⟩, rfl, by simp [Atom.V.Numbers]⟩
  have key η (r : InRange η) (l : t.live η) j (hj : j < plane.size) : clip (Readable.tops [form.size, Readable.volume C, plane.size]) (onFirst fun f => onFirst fun j => onFirst fun p =>
      onNone (overAll (sizes C) fun js => (if j = flat.V C js then 1 else 0) * clip (Readable.tops (sizes axes))
        (Tensor.array.V a axes).entry (f :: js ++ [p]))) [i, if Readable.volume C = 1 then 0 else index t.j1 η, j] = φ (update (update η form i) plane j) := by
    have z := (r.update hi).update hj; have := index_lt r U.volume_pos
    have vc : Readable.volume C = Readable.volume B := by rw [← hB, volume_bare]
    have J : (if Readable.volume C = 1 then 0 else index t.j1 η) = index B η := by
      rw [vc]; split; · omega
      rcases c with c | c <;> simp_all
    have e : i :: B.map η ++ [j] = (Readable.bare axes).map (update (update η form i) plane j) := by
      simp only [ba, List.cons_append, List.map_cons, List.map_append, update_self, update_of_ne n.1.1, List.map_nil]
      rw [List.map_congr_left fun v m => off v (sub.subset m)]
    rw [J, clip, if_pos (by simp [Readable.tops]; omega)]
    simp only [← flat_unmasked (A := C), ← sizes_bare (A := C), hB]
    refine (overAll_pick U r _).trans ?_
    rw [e, clip, ← sizes_bare, if_pos (in_sizes P'.2.2 z).1, array_val' (.self (θ := θ) fair) ⟨fit, fun v m => (P'.2.1 _ (mem_bare m)).1⟩
      (fun v m => (P'.2.2 _ (mem_bare m) :)) (fun v m _ => s m) shown z, ind_pos, one_mul, h θ _ z (live l)]
    exact alive_append.2 ⟨alive_append (A := [form]).2 ⟨pf.2.1.unmasked.alive, Alive.sub (live l) cs⟩, pp.2.1.unmasked.alive⟩
  have W θ : Val ⟨Readable.bare axes, a.terms⟩ θ (a.val θ) := .intro P' fair.within s fun _ => (Val.self fair).sum
  refine .atom G.axes rfl (fun z => ⟨G.axes.1, z, G.masks, rfl, le_rfl, (absurd rfl ·), fun θ θ' e => funext fun is => ?_, ⟨rfl, rfl, fun y e => ?_⟩,
    fun _ => rfl, nofun⟩) nofun (fun y m => ?_) fun η r => ?_
  · simp only [atom_val_eq, Kind.V.val, Grid.V.bit, e _ (.head _)]
  · obtain rfl : Tensor.named.V a "coefficients" axes false = y := by revert e; dsimp only; split <;> simp
    have k : (Tensor.named.V a "coefficients" axes false).const i = Tensor.fix.V (Tensor.fix.V ⟨Readable.bare axes, a.terms⟩ [form] i) [plane] 0 := by
      rw [Atom.V.const, show Atom.sized.V (Tensor.named.V a "coefficients" axes false) = axes from masked_bare, show axes.getLast! = plane by
        rw [List.getLast!_eq_getLast?_getD, show axes = (form :: C) ++ [plane] from rfl, List.getLast?_concat]; rfl]; rfl
    refine ⟨fun v m => (P'.2.1 v m).1, (by rw [show Atom.V.axes _ = _ from ba]; nofun), fun v m => ?_, (W θ).1.free, fun θ η r l => ?_⟩
    · rw [k, mem_fix pp.2.1, mem_fix pf.2.1, ba] at m; exact sub.subset (by have := m.1.2; have := m.2; simp_all)
    · have pos := pp.2.2 _ (.head _)
      rw [k, (val_fix_one (val_fix_one (W θ) pf hi) pp pos).2 η r, flat_map']
      refine .trans (congrArg _ (update_comm (Ne.symm n.1.1) ..)) ((h θ _ ((r.update hi).update pos) (live l)).trans ?_)
      exact (key η r l 0 pos).symm
  · obtain rfl : y = Tensor.named.V a "coefficients" axes false := by revert m; dsimp only; split <;> simp
    exact (fair_atom.1 ((Val.self (θ := θ) fair).named P' fit fun _ m _ => s m).1).1
  refine (congrArg (ind · * _) (propext (opened_true trivial))).trans (ind_congr' fun l => ?_)
  have J : flat.V t.j1 ((Grid.axes.V t).map η).tail = index t.j1 η := by simp [Grid.axes.V, Grid.place.V, flat_map]
  simp only [Kind.V.val, J]
  refine congrArg₂ (· + ·) (key η r l 0 (pp.2.2 _ (.head _))) (sum_congr rfl fun j hj => congrArg (· * _) ?_)
  rw [add_comm j 1]; exact key η r l (1 + j) (by have : j < plane.size - 1 := mem_range.1 hj; omega)
theorem Does.varying {form plane : Axis} (G : t.Good) (p : Proper (form :: plane :: Grid.axes.V t)) {φ} (h : ∀ θ, Has a θ φ) :
    Does (Grid.varying.V t a form plane) fun y log => (∃ keeps, log = [.chunks t keeps]) ∧ ∀ i < form.size, ∀ θ, Has (y i) θ fun η =>
      let coef j := φ (update (update η form i) plane j); coef 0 + ∑ j ∈ range (plane.size - 1), coef (j + 1) * t.at θ η j :=
  (varyingOn G.fair p (h 0).1.1 fun θ η r _ => (h θ).2 η r).mono fun _ _ q => q.imp_right fun q i lt θ =>
    let ⟨_, e, b, v⟩ := q i; e ▸ b.has (unmasked_masked G.masks) (v lt θ) fun _ => id
end Readable.Direct
