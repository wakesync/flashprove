-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules in parts (KL.Menu.Parts) are the rules on shorter axes, with one mask for parts and groups. -/
import Direct.MenuSyntax
import Direct.MenuViewRules
import KL.MenuIntsSizes
namespace KL.Spec
open Function
variable {s : Var → Var} {K : Masks} {a : Ex} {v : Var} {R : Rules} {t : Tab}
def Masks.to (K : Masks) (s : Var → Var) : Masks := ⟨K.axes.map fun q => (s q.1, q.2), K.switch.to s, K.stored⟩
theorem Ix.to_id : ∀ x : Ix, x.to id = x | .on _ => by simp [Ix.to] | .num _ => rfl
theorem Ex.to_id : a.to id = a := by induction a <;> simp_all [Ex.to, Aff.to, funext Ix.to_id]
theorem Rules.to_id : R.to id = R := by simp [Rules.to, Cell.to, funext Ix.to_id, funext fun a => Ex.to_id (a := a)]
theorem Tab.to_id : t.to id = t := by simp [Tab.to, Cell.to, funext Ix.to_id, Rules.to_id]
theorem Rules.claims_to : (R.to s).claims = R.claims.map fun c => (c.1.to s, c.2) := by
  simp [Rules.claims, Rules.to, List.map_flatMap, List.flatMap_map, comp_def]; rfl
/-- Other sizes under the same names. -/
structure Resizes (s : Var → Var) : Prop where
  (inj : Injective s) (name : ∀ v, (s v).name = v.name) (plane : ∀ n, s ⟨n, 94⟩ = ⟨n, 94⟩)
namespace Resizes
variable (h : Resizes s)
include h
theorem free : (a.to s).free = a.free.map s := by
  induction a with
  | leaf n l => induction l with | nil => rfl | cons x l ih => cases x <;> simp_all [Ex.to, Ix.to, Ex.free]
  | _ => simp_all [Ex.to, Ex.free, Aff.to, Aff.vars, List.filter_map, comp_def, h.inj.eq_iff]
theorem find : (K.to s).find (s v) = (K.find v).map fun q => (s q.1, q.2) := by simp [Masks.find, Masks.to, comp_def, h.name]
theorem masked : (K.masked v a).to s = (K.to s).masked (s v) (a.to s) := by unfold Masks.masked; rw [h.find]; cases K.find v <;> rfl
theorem sums : (K.sums a).to s = (K.to s).sums (a.to s) := by induction a <;> simp_all [Ex.to, Masks.sums, h.masked]
theorem live {vs} : (K.live vs a).to s = (K.to s).live (vs.map s) (a.to s) := by
  unfold Masks.live; rw [List.dedup_map_of_injective h.inj]; refine congrArg (Ex.mul _) ?_
  induction vs.dedup <;> simp_all [h.masked]
omit h in
theorem head : ((K.to s).head (a.to s)).isSome = (K.head a).isSome := by
  rcases a with _ | _ | _ | _ | ⟨a, b⟩ | _ <;> (try cases a <;> cases b) <;> first | rfl | (simp only [Ex.to, Masks.head, Masks.to]; split <;> simp [*])
theorem rule : (K.rule a).to s = (K.to s).rule (a.to s) := by
  cases a <;> try exact h.live.trans (by rw [← h.free, h.sums]; rfl)
  simp only [Ex.to, Masks.rule, head, h.free, List.map_subset_iff _ h.inj]
  split <;> simp only [Ex.to_add, h.live, h.sums, ← h.free]
theorem rules : (K.rules R).to s = (K.to s).rules (R.to s) := by simp [Masks.rules, Rules.to, h.rule]
theorem plane' (c : Cell) (k) : ((c.to s).plane k).free = (c.plane k).free.map s := h.free (a := c.plane k)
theorem zeros : (K.zeros t).map (.to s) = (K.to s).zeros (t.to s) := by
  simp only [Masks.zeros, Tab.to, h.plane', List.map_cons, List.filterMap_map, List.map_filterMap, comp_def, h.find, Option.map_map, Ex.to_sub, Ex.to_mul,
    Ex.to, Ix.to, h.plane, List.map_nil]; rfl
theorem tab : (K.tab t).to s = (K.to s).tab (t.to s) := by
  have : (K.dead t.cell t.width).map (.to s) = (K.to s).dead (t.cell.to s) t.width := by
    simp only [Masks.dead, List.map_map, comp_def, Ex.to_sub, h.live, h.plane']; rfl
  simp only [Masks.tab, Tab.to, ← h.rules, ← this]; congr 1
  exact (Rules.mk.injEq ..).mpr ⟨List.map_append, List.map_append, List.map_append⟩
theorem comp {r} (g : Resizes r) : Resizes (r ∘ s) := ⟨g.inj.comp h.inj, fun v => (g.name _).trans (h.name v), fun n => by simp [h.plane, g.plane]⟩
end Resizes
/-- Swaps two sizes of the axis with this name. -/
def resize (name a b : ℕ) (v : Var) : Var := if v.name = name then if v.top = a then ⟨b, name⟩ else if v.top = b then ⟨a, name⟩ else v else v
theorem resizes {name a b} (h : name ≠ 94 := by decide) : Resizes (resize name a b) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ => by unfold resize; grind, fun _ => by unfold resize; grind, fun _ => if_neg h.symm⟩
end KL.Spec
namespace Readable.Direct
open KL hiding Parts
open KL.Spec Finset Function
open KL.Menu (Parts)
open KL.Menu.Parts (part group)
/-- The mask of neurons in parts is 1 where part and group are live. -/
def partsView (P : Parts) (W : Spec.World) : Spec.World := fun n l => if P.split n ∧ P.mask ≠ "" then
  if W (P.parts n.layer).name [l.headD 0 / 64] = 1 ∧ W (P.groups n.layer).name [l.headD 0 % 64] = 1 then 1 else 0 else W (P.name n) l
variable {P : Parts} {σ τ : Var → Var} {e e' : Env} {W : Spec.World} {has : ℕ → Bool} {i : ℕ} {R : Rules}
structure Flatly (P : Parts) (e e' : Env) : Prop where
  (flat : e' P.flat = 64 * e part + e group ∧ e part < 4 ∧ e group < 64) (rest : ∀ u, u ≠ P.flat ∧ u ≠ part ∧ u ≠ group → e' u = e u)
theorem Flatly.lift (he : Ok e) : ∃ e', Ok e' ∧ Flatly P e e' := have a : e part ≤ 3 := he _; have b : e group ≤ 63 := he _
  ⟨_, he.update (v := P.flat) (i := 64 * e part + e group) (show _ ≤ 255 by omega), ⟨update_self .., by omega⟩, fun _ h => update_of_ne h.1 ..⟩
theorem Flatly.lower (he : Ok e') : ∃ e, Ok e ∧ Flatly P e e' := have a : e' P.flat ≤ 255 := he _
  ⟨_, (he.update (v := part) (i := e' P.flat / 64) (show _ ≤ 3 by omega)).update (v := group) (i := e' P.flat % 64) (show _ ≤ 63 by omega),
    by rw [update_self, update_of_ne (by decide), update_self]; omega, fun _ h => by simp [h]⟩
/-- σ shortens as P does, and τ follows. -/
structure Shortens (P : Parts) (σ τ : Var → Var) : Prop where
  (ok : P.ok) (plain : ∀ u, P.plain u ∨ u = P.flat → σ u = u) (less : ∀ q ∈ P.less, σ q.1 = q.2)
  (inj : Injective τ) (fixed : τ P.flat = P.flat ∧ τ part = part ∧ τ group = group)
def Halving (P : Parts) (has : ℕ → Bool) (W : Spec.World) : Prop := ∀ i, has i → P.mask ≠ "" ∧
  (∀ j < 4, W (P.parts i).name [j] ∈ [0, 1]) ∧ ∀ j < 64, W (P.groups i).name [j] ∈ [0, 1]
namespace Shortens
variable (h : Shortens P σ τ)
include h
theorem other {u} (c : P.plain u ∨ ∃ r ∈ P.less, r.1 = u) : u ≠ P.flat ∧ σ u = P.short u ∧ τ (σ u) ≠ P.flat ∧ τ (σ u) ≠ part ∧ τ (σ u) ≠ group := by
  rw [← h.fixed.2.1, ← h.fixed.2.2]; nth_rw 2 [← h.fixed.1]; simp only [h.inj.ne_iff]
  obtain p | ⟨r, m, rfl⟩ := c
  · have := of_decide_eq_true p; rw [h.plain u (.inl p), Parts.to_plain fun q m => (this.2 q m).1]; exact ⟨this.1.1, rfl, this.1⟩
  · have := of_decide_eq_true h.ok r m; rw [h.less r m, Parts.to_less h.ok m]
    exact ⟨this.2.1.1, rfl, fun z => this.1.2 (congrArg (·.top) z), this.2.1.2⟩
variable (b : Flatly P e e')
include b
theorem aff {x : Aff} (c : ∀ v ∈ x.vars, P.plain v) : (Aff.to τ x).val e = (Aff.to (τ ∘ σ) x).val e' := by
  simp only [Aff.val, Aff.to, List.map_map]; congr 2; refine List.map_congr_left fun q m => ?_
  have p := c _ (List.mem_map_of_mem m); have := b.rest _ (h.other (.inl p)).2.2; simp_all [h.plain _ (.inl p)]
theorem still : ∀ {x}, P.still x → ((P.ix x).to τ).val e = (x.to (τ ∘ σ)).val e'
  | .num _, _ => rfl
  | .on vs, c => by
    have p := List.all_eq_true.1 c
    rw [show P.ix (.on vs) = .on vs by
      unfold Parts.ix; split; swap; · rfl
      rename_i v x; cases x; have := of_decide_eq_true (p v (.head _)); rw [if_neg this.1.1, Parts.to_plain fun q m => (this.2 q m).1]]
    rw [Ix.to, Ix.to, List.map_congr_left (f := τ) (g := τ ∘ σ) fun v m => congrArg τ (h.plain v (.inl (p v m))).symm]
    refine Aff.congr _ fun v m => ?_
    obtain ⟨u, k, rfl⟩ := List.mem_map.1 (radix_vars' _ ▸ m); exact (b.rest _ (h.other (.inl (p u k))).2.2).symm
theorem moving {v} (c : v = P.flat ∨ ∃ r ∈ P.less, r.1 = v) : ((P.ix (.on [v])).to τ).val e = ((Ix.on [v]).to (τ ∘ σ)).val e' := by
  obtain rfl | c := c
  · simp only [Parts.ix, if_true, Ix.to, List.map, comp, h.plain _ (.inr rfl), h.fixed, Ix.val_one, b.flat.1]; simp [Ix.val, group]
  · have := h.other (.inr c); simp [Parts.ix, Ix.to, this.1, ← this.2.1, b.rest _ this.2.2]
theorem along {f} (g : ∀ v, f v → v = P.flat ∨ ∃ r ∈ P.less, r.1 = v) : ∀ {k l}, P.along f k l → ∀ x ∈ l, ((P.ix x).to τ).val e = (x.to (τ ∘ σ)).val e'
  | 0, .on [v] :: _, c => have c := of_decide_eq_true c
    List.forall_mem_cons.2 ⟨h.moving b (g v c.1), fun x m => h.still b (List.all_eq_true.1 c.2 x m)⟩
  | _ + 1, _ :: _, c => by rw [Parts.along] at c; have c := of_decide_eq_true c; exact List.forall_mem_cons.2 ⟨h.still b c.1, along g c.2⟩
  | 0, .on [] :: _, c | 0, .on (_ :: _ :: _) :: _, c | 0, .num _ :: _, c | 0, [], c | _ + 1, [], c => nomatch c
theorem indices {n ixs} (s : ¬P.split n) (c : P.fit has i (.leaf n ixs)) : vals e ((ixs.map P.ix).map (.to τ)) = vals e' (ixs.map (.to (τ ∘ σ))) := by
  simp only [vals, List.map_map]; refine List.map_congr_left ?_
  unfold Parts.fit at c; rw [if_neg s] at c
  obtain x | ⟨q, x⟩ := (P.spot n).eq_none_or_eq_some <;> rw [x] at c
  · exact fun x m => h.still b (List.all_eq_true.1 c x m)
  · refine h.along b (fun v u => ?_) c
    split_ifs at u; exacts [.inl (of_decide_eq_true u).1, .inr ((of_decide_eq_true u).imp fun _ => .imp_right And.left)]
omit b
variable (S : Halving P has W)
include S
theorem val : ∀ (a : Spec.Ex) {e e'}, P.fit has i a → Flatly P e e' → ((P.ex a).to τ).val W e = (a.to (τ ∘ σ)).val (partsView P W) e'
  | .num _, _, _, _, _ => rfl
  | .tie x y, _, _, c, b => by
    have p := List.forall_mem_append.1 (List.all_eq_true.1 c); simp only [Parts.ex, Ex.to, Ex.val, h.aff b p.1, h.aff b p.2]
  | .add x y, _, _, c, b | .mul x y, _, _, c, b => by
    simp only [Parts.ex, Ex.to, Ex.val, val x (of_decide_eq_true c).1 b, val y (of_decide_eq_true c).2 b]
  | .leaf n ixs, e, e', c, b => by
    rw [Parts.ex]; split_ifs with s; swap
    · rw [Ex.to, Ex.to, Ex.val_leaf, Ex.val_leaf, h.indices b s c, partsView, if_neg (s ·.1)]
    unfold Parts.fit at c; rw [if_pos s] at c
    obtain ⟨⟨rfl, a⟩, g⟩ := of_decide_eq_true c
    split at g; swap; · cases g
    obtain rfl := of_decide_eq_true g
    obtain ⟨x, y, z⟩ := b.flat; obtain ⟨m, p, q⟩ := S _ a; replace p := p _ y; replace q := q _ z
    have u : ((P.parts n.layer).on.to τ).val W e = W (P.parts n.layer).name [e part] := by simp [KL.Menu.Mask.on, Ex.to, Ix.to, Parts.parts, h.fixed]
    have w : ((P.groups n.layer).on.to τ).val W e = W (P.groups n.layer).name [e group] := by simp [KL.Menu.Mask.on, Ex.to, Ix.to, Parts.groups, h.fixed]
    rw [Ex.to_mul, Ex.val_mul, u, w, Ex.to, Ex.val_leaf, partsView, if_pos ⟨s, m⟩]
    simp only [List.map, Ix.to, comp, h.plain _ (.inr rfl), h.fixed, vals_cons, Ix.val_one, List.headD_cons, x,
      show (64 * e part + e group) / 64 = e part by omega, show (64 * e part + e group) % 64 = e group by omega]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at p q; rcases p with p | p <;> rcases q with q | q <;> simp [p, q]
  | .sum v a, e, e', c', b => by
    obtain ⟨c, rfl | p⟩ := of_decide_eq_true c'
    · simp only [Parts.ex, if_true, Ex.to, Ex.val, comp, h.plain _ (.inr rfl), h.fixed]
      rw [show P.flat.top + 1 = 4 * 64 from rfl, sum_range_mul]
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => val a c ⟨?_, fun u p => by simpa [p] using b.rest u p⟩
      simpa [update_of_ne (show part ≠ group by decide)] using And.intro (mem_range.1 hx) (mem_range.1 hy)
    have o := h.other (p.imp_right fun ⟨r, m, z, _⟩ => ⟨r, m, z⟩)
    rw [Parts.ex, if_neg o.1, ← o.2.1]
    refine sum_congr rfl fun j _ => val a c ⟨by simpa [o.2.2.1.symm, o.2.2.2.1.symm, o.2.2.2.2.symm] using b.flat, fun u x => ?_⟩
    by_cases y : u = τ (σ v) <;> simp [y, b.rest u x]
theorem at' (w : P.whole R) (c : ∀ a ∈ R.claims, ∃ i, P.fit has i a.1) (b : Flatly P e e') : ((P.rules R).to τ).At W e ↔ (R.to (τ ∘ σ)).At (partsView P W) e' := by
  have : (P.rules R).claims = R.claims.map fun a => (P.ex a.1, a.2) := by
    simp only [Parts.whole, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_map] at w
    simp only [Rules.claims, Parts.rules, List.map_append, List.map_map, List.map_flatMap, List.flatMap_map, comp_def]
    congr 2
    exacts [List.flatMap_congr fun q m => by simp only [Cell.plane, Parts.ex, if_neg (w.1 q m)]; rfl, List.map_congr_left fun q m => by rw [Parts.ex, if_neg (w.2 q m)]]
  simp only [Rules.at_claims, Rules.claims_to, this, List.forall_mem_map]
  exact forall₂_congr fun a m => let ⟨_, f⟩ := c a m; by rw [h.val S _ f b]
theorem hold (c : P.takes has R) : ((P.rules R).to τ).Hold W ↔ (R.to (τ ∘ σ)).Hold (partsView P W) :=
  have c := of_decide_eq_true c; have k {e e'} := h.at' (e := e) (e' := e') S c.1 fun a m => ⟨_, (of_decide_eq_true (List.all_eq_true.1 c.2 a m)).1⟩
  ⟨fun y _ o => let ⟨e, p, b⟩ := Flatly.lower o; (k b).1 (y e p), fun y _ o => let ⟨e, p, b⟩ := Flatly.lift o; (k b).2 (y e p)⟩
theorem closed {a : Spec.Ex} (r : Resizes (τ ∘ σ)) (c : P.fit has 0 a ∧ (a.free ++ (P.ex a).free).all P.plain) (o : Ok e) :
    ((P.ex a).to τ).val W e = (a.to (τ ∘ σ)).val (partsView P W) e := by
  obtain ⟨e', -, b⟩ := Flatly.lift (P := P) o; rw [h.val S a c.1 b]
  refine Ex.val_free _ fun v m => ?_
  obtain ⟨u, k, rfl⟩ := List.mem_map.1 (r.free ▸ m); exact b.rest _ (h.other (.inl (List.all_eq_true.1 c.2 u (List.mem_append_left _ k)))).2.2
end Shortens
end Readable.Direct
