-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Masks that are factors once more change nothing. -/
import Direct.TensorNames
noncomputable section
open scoped Classical
namespace Readable
open List Direct TermOf
variable [Setting] {t u : TermV} {fs gs : List FactorV} {θ : Tabs Direct.F} {η : Axis → ℕ} {m : Mask} {A : Axes}
theorem gates_dead (h : Goods fs) (k : m ∈ gates.V fs) : m.Fits 1 ∧ ∀ θ η, InRange η → ¬m.On 0 → prodVal θ fs η = 0 := by
  obtain ⟨f, a, k⟩ := mem_flatMap.1 k; obtain ⟨q, b, k⟩ := mem_flatMap.1 k
  split at k; swap; · cases k
  rename_i c; have p := (Good.pos h _ (mem_variablesOf.2 ⟨f, a, (of_mem_zip b).1⟩)).1; have fit := h.fits f a q b m k
  refine ⟨fit.mono p, fun θ η r off => h.dead a b k (c.imp_right ?_) fun on => off (fit.lower (r _ p) zero_le on)⟩
  cases f.1.kind <;> simp [Kind.V.Whole]
/-- u is t with further public factors on its variables, which are 1 where t isn't 0. -/
def Again (t u : TermV) : Prop := ∃ gs, u = ⟨t.coef, t.factors ++ gs⟩ ∧ Goods gs ∧ (∀ f ∈ gs, f.2 ⊆ vars.V t ∧ f.1.reads = [] ∧
  ∃ e, f.1.kind = .known e) ∧ ∀ θ η, InRange η → prodVal θ t.factors η ≠ 0 → prodVal θ gs η = 1
namespace Again
theorem refl : Again t t := ⟨[], by simp, goods_iff.2 nofun, nofun, fun _ _ _ _ => prodVal_eq⟩
variable (h : Again t u)
include h
theorem coef : u.coef = t.coef := by obtain ⟨_, rfl, -⟩ := h; rfl
theorem good (g : t.Good) : u.Good := by obtain ⟨_, rfl, k, -⟩ := h; exact g.append k
theorem vars {v} : v ∈ vars.V u ↔ v ∈ vars.V t := by
  obtain ⟨_, rfl, -, k, -⟩ := h
  exact ⟨fun c => let ⟨f, a, b⟩ := mem_varsV.1 c; (mem_append.1 a).elim (mem_varsV.2 ⟨f, ·, b⟩) fun a => (k f a).1 b,
    fun c => let ⟨f, a, b⟩ := mem_varsV.1 c; mem_varsV.2 ⟨f, mem_append_left _ a, b⟩⟩
theorem prod (r : InRange η) : prodVal θ u.factors η = prodVal θ t.factors η := by
  obtain ⟨_, rfl, -, -, k⟩ := h; rw [prodVal_append]
  by_cases z : prodVal θ t.factors η = 0; exacts [by simp [z], by rw [k θ η r z, mul_one]]
theorem val (r : InRange η) : u.val θ A η = t.val θ A η := by
  rw [val_eq_sumOn (A := (TermOf.vars.V t).removeAll A) r (nodup_others.filter _) fun v _ => by rw [mem_remove, h.vars], val_eq, h.coef]
  exact sumOn_congr r fun ξ i _ => by rw [h.prod i]
theorem shown (k : AllShown t.factors) : AllShown u.factors := by
  obtain ⟨_, rfl, -, a, -⟩ := h; exact forall_mem_append.2 ⟨k, fun f m => .inl (a f m).2.2⟩
theorem secrets : secrets.V u = secrets.V t := by
  obtain ⟨l, rfl, -, a, -⟩ := h
  rw [TermOf.secrets.V, filter_append, (filter_eq_nil_iff (l := l)).2 fun f m => by simp [Atom.secret.V, (a f m).2.1], append_nil]; rfl
theorem trans {s} (g : Again u s) : Again t s := by
  obtain ⟨l, rfl, a, b, c⟩ := g; have p θ η := h.prod (θ := θ) (η := η); have v := @h.vars; obtain ⟨k, rfl, x, y, z⟩ := h
  exact ⟨k ++ l, by simp, goods_append.2 ⟨x, a⟩, forall_mem_append.2 ⟨y, fun f m => (b f m).imp_left fun s _ i => v.1 (s i)⟩,
    fun θ η r n => by rw [prodVal_append, z θ η r n, c θ η r (p θ η r ▸ n), mul_one]⟩
end Again
theorem Direct.Makes.classOnly {α} {x : Direct.V α} {Q} (h : Makes x Q) : Makes (V.classOnly x) Q := by
  unfold V.classOnly; split; exacts [h, .fail]
theorem makes_again (h : t.Good) {name} : Makes (again.V t name) (Again t) := by
  unfold again.V; split; · exact .pure .refl
  refine .classOnly (makes_choicesOf.bind fun l _ => Makes.require.bind fun _ k => .pure ⟨_, rfl, ?_⟩)
  generalize e : flatMap _ _ = gs
  have each f (c : f ∈ gs) : Goods [f] ∧ (f.2 ⊆ vars.V t ∧ f.1.reads = [] ∧ ∃ e, f.1.kind = .known e) ∧
      ∀ θ η, InRange η → prodVal θ t.factors η ≠ 0 → f.1.val θ (f.2.map η) = 1 := by
    obtain ⟨⟨⟨m, v⟩, n⟩, a, y⟩ := mem_flatMap.1 (e ▸ c); clear c; obtain rfl := eq_of_mem_replicate y
    have a := (of_mem_zip a).1; obtain ⟨f, b, q, c, d, x⟩ := mem_masksOf.1 a
    have s : v.toList ⊆ vars.V t := by
      obtain ⟨-, ⟨⟩⟩ | ⟨-, -, ⟨⟩⟩ := x; exacts [by simpa using mem_varsV.2 ⟨f, b, (of_mem_zip c).1⟩, nil_subset _]
    have bare : Unmasked (masked v.toList []) := unmasked_masked nofun
    refine ⟨goods_iff.2 (forall_mem_singleton.2 ⟨Atom.V.good_iff.2 ⟨⟨by cases v <;> simp, fun w i => h.pos w (s i), bare.fitted, rfl, le_rfl,
      (absurd rfl ·), fun _ _ _ => funext fun _ => by simp [atom_val_eq, Kind.V.val], (absurd rfl ·), (absurd rfl ·), fun _ => ⟨by simp, by simp; omega,
      by simp, funext fun _ => ?_⟩⟩, nofun, nofun⟩, rfl, fun w i => (h.pos w (s i)).2⟩), ⟨s, rfl, _, rfl⟩, fun θ η r z => (bare_val (by exact bare)).trans (by_contra fun off => z ?_)⟩
    · simp only [fixedEntry]; rw [if_neg (by omega), if_neg (by omega)]; simp [Mask.entry.V]
    obtain ⟨l, ⟨⟩⟩ | ⟨-, -, ⟨⟩⟩ := x; · exact h.goods.dead b c d (.inl l) off
    exact (gates_dead h.goods (by simpa using all_eq_true.1 (of_decide_eq_true k).2 _ a)).2 θ η r off
  exact ⟨goods_iff.2 fun f c => goods_iff.1 (each f c).1 f (.head _), fun f c => (each f c).2.1,
    fun θ η r z => prodVal_eq.trans (prod_eq_one (forall_mem_map.2 fun f c => (each f c).2.2 θ η r z))⟩
theorem makes_switched (h : t.Good) : Makes (switched.V t A) (Again t) := by
  unfold switched.V; split; · exact .pure .refl
  refine .classOnly ?_
  have sub : ∀ g ∈ (grouped.V t.factors A).filter (Atom.secret.V ·.head!.1), g ⊆ t.factors := fun g m => mem_grouped (mem_filter.1 m).1
  generalize filter _ _ = parts at sub ⊢
  suffices ∀ u, Again t u → Makes (parts.foldlM _ u) (Again t) from this t .refl
  induction parts with
  | nil => exact fun _ => .pure
  | cons part parts ih =>
    refine fun u a => Makes.bind ?_ (ih fun g m => sub g (.tail _ m))
    dsimp only; cases e : find? _ _; · exact .pure a
    rename_i v; have g := a.good h
    have m := mem_filter.1 (mem_filter.1 (mem_of_find?_eq_some e)).1
    have inside : v ∈ vars.V u := let ⟨f, x, y⟩ := mem_variablesOf.1 m.1; a.vars.2 (mem_varsV.2 ⟨f, sub _ (.head _) x, y⟩)
    have p := g.pos v inside
    simp only [switchedBy.V, Option.elim, pure_bind, mapM_pure]
    refine Makes.require.bind fun _ k => .pure (a.trans ⟨_, rfl, ?_⟩)
    generalize e : sortBy _ _ = l
    have gate s (c : s ∈ l) : ∃ m ∈ gates.V u.factors, m.switch = some s := mem_filterMap.1 (of_decide_eq_true k (mem_sortBy.1 (e ▸ c)))
    have same s c := (gate s c).imp fun m y => have x := gates_dead g.goods y.1; And.intro x (x.1.2 s y.2 0 one_pos)
    refine ⟨goods_iff.2 (forall_mem_map.2 fun s c => ⟨good_ones p.1 (forall_mem_singleton.2 ?_), rfl, forall_mem_singleton.2 p.2⟩),
      forall_mem_map.2 fun s _ => ⟨by simpa, rfl, _, rfl⟩, fun θ η r z => prodVal_eq.trans (prod_eq_one ?_)⟩
    · obtain ⟨m, x, y⟩ := same s c; have := x.1.value one_pos
      refine ⟨⟨if m.On 0 then v.size else 0, fun i l => ?_⟩, by rintro _ ⟨⟩; simp [maskValue]⟩
      refine .trans ?_ ((y.symm.trans this).trans ?_); · simp [maskValue]
      replace l : i < v.size := l; by_cases m.On 0 <;> simp [*]
    · simp only [map_map, forall_mem_map]; intro s c; obtain ⟨m, x, y⟩ := same s c
      refine ones_val.trans (ind_pos fun _ => forall_mem_singleton.2 ?_)
      simpa [Mask.On, maskValue] using y.symm.trans (by_contra fun off => z (x.2 θ η r off))
end Readable
