-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The row values of a stage with houses, and what they mean. -/
import Mixed.Claims
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] [Unclassed] {H : Type} {x : Stage.V} {l : Lodging.V} {n : ℕ} {w : All} {s : State} {σ : H → Sides} {D : H → Wide F} {θ : H → Tabs F}
  {μ μ' : H → Meanings} {t : Placed.V} {v : ℕ → ℕ → F}
local notation "c" => cardCount
variable (x l σ D θ μ w) in
/-- The tables are those of D, the tenants are lodged, and row values read them. -/
structure ReadsIn : Prop where
  (tables : ∀ h, ∀ t ∈ x.layout.tables, θ h t.id = x.layout.switch (D h) (θ h) t.id) (lodges : ∀ h, ∀ X ∈ l.houses, X.Lodges (σ h) (θ h))
  (shaped : Stages.V.Shaped w.1) (rows : ∀ i z, w.1.Has i z → Odd z.z.key ∧ w.2.s.Fixed z.z.key ∧ ∀ h, μ h z.z.key = z.read (θ h))
theorem clip_box {n₀ n₁ n₂ n₃} (p : 0 < n₀ ∧ 0 < n₁ ∧ 0 < n₂ ∧ 0 < n₃) (f : Values) (i) :
    clip [n₀ - 1, n₁ - 1, n₂ - 1, n₃ - 1] f i = if InBox i [n₀, n₁, n₂, n₃] then f i else 0 := by
  refine if_congr (List.forall₂_map_right_iff (f := (· - 1)) (u := [_, _, _, _]) |>.trans ⟨fun u => ?_, .imp fun _ _ => Nat.le_sub_one_of_lt⟩) rfl rfl
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ := u
  exact .cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) .nil)))
variable (x l σ D μ s) in
/-- The row values of number k + 1. -/
def Mean (p : Line) : Prop := ∀ k, ∀ z ∈ p.zs[k]?, (Odd z.z.key ∧ s.Fixed z.z.key) ∧ ∃ J R', let R := Table.rows.V p.t.toTable
  z.z.shape = [c, p.t.toTable.J1, J, R'] ∧ (J = p.t.toTable.J2 ∧ R' = R ∨ J = 1 ∧ R' = p.t.toTable.J2 * R) ∧ ∀ h, Boxed (μ h) z.z fun i =>
    let r := R' * i.getD 2 0 + i.getD 3 0
    x.layout.values (D h) p.t.slab z.weight (i.getD 0 0) (i.getD 1 0) (r / R) (r % R) + p.share x l (σ h) (D h) (k + 1) (i.getD 0 0) (i.getD 1 0) (r % R)
variable (x l σ D μ s) in
def TookIn (t : Placed.V) (y : List RowValues.V × List Claims) : Prop := ∀ z k, let p : Line := ⟨t, z, y.1, y.2, k⟩
  p.Ok l ∧ Mean x l s σ D μ p ∧ ∀ h, p.share x l (σ h) (D h) 0 = 0
theorem TookIn.keeps {y s'} (h : TookIn x l s σ D μ t y) (k : ∀ i, Keeps (μ i) s (μ' i) s') (i : H) : TookIn x l s' σ D μ' t y := fun z j =>
  (h z j).imp_right (.imp_left fun u _ a m => let ⟨b, J, R, d, e, f⟩ := u _ a m
    ⟨b.imp_right fun b => (k i _ b).1, J, R, d, e, fun i p => (congrFun (k i _ b.2).2 p).trans (f i p)⟩)
/-- New odd keys have got their meanings. -/
structure Given (μ : H → Meanings) (s : State) (μ' : H → Meanings) (s' : State) (δ : Meanings → F) : Prop where
  (gains : Gains s s' δ) (keeps : ∀ h k, s.Fixed k ∨ Even k → μ' h k = μ h k)
  zero : ∀ h ν, (∀ k, Odd k → s'.Fixed k → ν k = μ' h k) → δ ν = 0
variable [Judge] (h : Lodges l x n) (ok : x.layout.Ok) (cards : x.layout.cards = c)
include h ok cards
theorem wp_takeOne (m : t ∈ x.tables) (R : ReadsIn x l w σ D θ μ) (fine : w.2.s.Fine) (even : ∀ k ∈ w.2.s.pending, Even k) :
    wp (takeRowValues.V t.toTable >>= fun own => (l.house t).elim (pure (own, [])) fun X => House.takeClaims.V X (1 + own.length) >>= fun y =>
      pure (own ++ y.1, y.2)) w fun y w' => ∃ v s δ μ', w' = All.withO ({ w.1 with rowValues := v }, w.2) w.2.o s ∧ Given μ w.2.s μ' s δ ∧ TookIn x l s σ D μ' t y ∧
        ∀ id z, w'.1.Has id z → w.1.Has id z ∧ t.toTable.id ≠ id ∧ ∀ X ∈ l.house t, ∀ y ∈ X.tenants, y.id ≠ id := by
  have mem : t.slab ∈ x.layout.tables := List.mem_map_of_mem m
  obtain ⟨-, -, -, p1, -, p2, pr⟩ := ok.each _ mem
  have take := wp_takeRows (w := w) (P := fun z => w.1.Has z.table.id z) (fun i z u => have := (R.shaped i z u).1; ⟨this, this ▸ u⟩)
    (g := Placed.V.toTable) (ts := [t]) (List.forall_mem_singleton.2 p2)
  rw [List.mapM_cons, List.mapM_nil] at take
  have e : takeRowValues.V t.toTable = (takeRowValues.V t.toTable >>= fun a => pure [] >>= fun b => pure (a :: b)) >>= fun a => pure a.head! := by simp
  rw [e, bind_assoc]
  refine wp_then take ?_
  rintro _ _ ⟨⟨v, rfl⟩, _ | @⟨_, own, _, _, taken, ⟨⟩⟩, left⟩
  rw [pure_bind, show [own].head! = own from rfl]
  replace left id z u : _ ∧ ∀ s ∈ [t], s.toTable.id ≠ id := (left id z u).imp_right fun k s a e => k s a (e ▸ .head _)
  have pc := cards ▸ ok.cards_pos
  have mean z (a : z ∈ own) : (Odd z.z.key ∧ w.2.s.Fixed z.z.key) ∧ ∃ J R', let R := Table.rows.V t.toTable
      z.z.shape = [c, t.toTable.J1, J, R'] ∧ (J = t.toTable.J2 ∧ R' = R ∨ J = 1 ∧ R' = t.toTable.J2 * R) ∧ ∀ h, Boxed (μ h) z.z fun i =>
        let r := R' * i.getD 2 0 + i.getD 3 0; x.layout.values (D h) t.slab z.weight (i.getD 0 0) (i.getD 1 0) (r / R) (r % R) := by
    obtain ⟨cover, has⟩ := taken z a; obtain ⟨-, -, shape⟩ := R.shaped _ _ has; obtain ⟨odd, fixed, means⟩ := R.rows _ _ has
    obtain ⟨id, J1, A, long⟩ : Over z t.slab := cover
    refine ⟨⟨odd, fixed⟩, _, _, shape.trans (congrArg ([_, ·, _, _]) J1), long, fun k i => ?_⟩
    have := Nat.mul_pos p2 pr
    rw [means, RowValues.V.read, show z.table.slab.read c z.weight (θ k) = z.table.slab.read c z.weight (x.layout.switch (D k) (θ k)) by
      unfold Slab.read Slab.entry; rw [id, ← R.tables k _ mem], ← cards, ok.read_switch mem id J1 A (by rcases long with u | u <;> simp [u]), cards, shape]
    exact clip_box ⟨pc, J1 ▸ p1, by rcases long with u | u <;> simp [u, p2], by rcases long with u | u <;> simp [u, pr, this]⟩ ..
  cases e : l.house t
  · exact wp_pure ⟨v, _, 0, μ, rfl, ⟨.refl fine, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => ⟨fun _ u => by simp [e] at u,
      fun k z a => by simpa only [Line.share, e, Option.elim, Pi.zero_apply, add_zero] using mean z (List.mem_of_getElem? a),
      fun _ => by funext _ _ _; simp only [Line.share, e]; rfl⟩, fun i z m => ⟨(left i z m).1, (left i z m).2 t (.head _), nofun⟩⟩
  rename_i X
  obtain ⟨B, same⟩ := h.table ok m e
  refine wp_then (wp_takeClaims B fine even fun i z m => R.shaped i z (left i z m).1) ?_
  rintro ⟨shared, cs⟩ _ ⟨v', s, δ, rfl, gains, left', numbered, claims, ⟨once, keys⟩, each, zero⟩
  let S k n (i : List ℕ) := if InBox i [c, X.toTable.J1, X.toTable.J2, X.rows] then
    X.shared (σ k) x.layout (D k) t.slab cs n (i.getD 0 0) (i.getD 1 0) (i.getD 3 0) else 0
  let ν k key := if key ∈ shared.map (·.z.key) then S k (1 + own.length + (shared.map (·.z.key)).idxOf key) else μ k key
  have old k key (a : w.2.s.Fixed key ∨ Even key) : ν k key = μ k key :=
    if_neg fun m => a.elim (keys _ m).2.1 (Nat.not_even_iff_odd.2 (keys _ m).1)
  have new k i (z : RowValues.V) (a : z ∈ shared[i]?) : ν k z.z.key = S k (1 + own.length + i) := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 a
    rw [show ν k _ = _ from if_pos (List.mem_map_of_mem (List.getElem_mem lt)), ← List.getElem_map (fun z : RowValues.V => z.z.key) (h := by simpa using lt), once.idxOf_getElem]
  refine wp_pure ⟨v', s, δ, ν, rfl, ⟨gains, old, fun k ρ is => zero ρ fun p a q b z d i => ?_⟩, fun _ _ => ⟨?_, fun k z a => ?_, fun k => ?_⟩,
    fun i z m => ⟨(left i z (left' i z m).1).1, (left i z (left' i z m).1).2 t (.head _), by rintro _ ⟨⟩; exact (left' i z m).2⟩⟩
  · obtain ⟨has, slab, shape⟩ := claims p a q b; replace has := (left _ _ has).1
    obtain ⟨odd, fixed, means⟩ := R.rows _ _ has; have key := keys _ (List.mem_map_of_mem (List.mem_of_getElem? d))
    have its := (List.of_mem_zip a).1; obtain ⟨q1, -, q2, qr⟩ := B.pos its
    obtain ⟨-, _, num⟩ := id numbered
    rw [is _ odd (gains.keeps _ fixed), old _ _ (.inl fixed), means, is _ key.1 key.2.2, new k _ z d, Nat.add_sub_cancel' ((num p a).2 q b).1.1,
      RowValues.V.read, slab, Slab.read, shape]
    refine (clip_box ⟨pc, q1, q2, qr⟩ ..).trans (if_ctx_congr .rfl (fun u => ?_) fun _ => rfl)
    obtain _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, _ | _⟩⟩⟩⟩ := u
    have row := u₃.trans_le ((B.rows_le its).trans B.slots_le)
    refine Eq.trans ?_ ((if_pos (.cons u₀ (.cons (B.page_lt its u₁ u₂) (.cons (one_pos.trans_eq B.sizes.1.symm) (.cons row .nil))))).trans
      (shared_at B numbered a b u₁ u₂)).symm
    refine sum_congr rfl fun j u => sum_congr rfl fun lane u' => congrArg _ ((B.entry_lodged (R.lodges k X (house_mem e).1) its u₀ u₁ (mem_range.1 u) u₂ u₃
      (mem_range.1 u')).trans (if_congr .rfl ?_ rfl))
    refine Eq.trans ?_ (ok.entry_switch (θ := θ k) ⟨mem, (B.page_lt its u₁ u₂).trans_eq (congrArg (·.J1) same.symm), p2,
      (B.place_lt its (mem_range.1 u)).trans_eq (congrArg (·.A) same.symm)⟩ (cards ▸ u₀) (row.trans_eq (congrArg Table.rows.V same.symm)) (mem_range.1 u'))
    simp only [Slab.entry]; rw [← R.tables k _ mem, ← same]; rfl
  · intro Y u; cases e.symm.trans u
    refine ⟨numbered.1, fun cl a q b => ?_⟩
    obtain ⟨len, _, num⟩ := numbered
    obtain ⟨p, u, rfl⟩ := List.mem_map.1 (List.map_snd_zip len.le ▸ a)
    have := ((num p u).2 q b).1.2; simp only [List.length_append] at this ⊢; omega
  · by_cases lt : k < own.length
    · rw [List.getElem?_append_left lt] at a
      obtain ⟨b, J, R', d, f, g⟩ := mean z (List.mem_of_getElem? a)
      exact ⟨b.imp_right (gains.keeps _), J, R', d, f, fun j i => by
        simp only [Line.share, e, Option.elim, shared_low numbered (show k + 1 < 1 + own.length by omega), add_zero, old _ _ (.inl b.2)]; exact g j i⟩
    rw [List.getElem?_append_right (not_lt.1 lt)] at a
    have key := keys _ (List.mem_map_of_mem (List.mem_of_getElem? a)); obtain ⟨none, shape⟩ := each z (List.mem_of_getElem? a)
    refine ⟨⟨key.1, key.2.2⟩, _, _, same ▸ shape, .inl ⟨rfl, rfl⟩, fun j i => ?_⟩
    rw [new j _ z a, shape, show 1 + own.length + (k - own.length) = k + 1 by omega]
    refine if_ctx_congr .rfl (fun u => ?_) fun _ => rfl
    obtain _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨u₃, _ | _⟩⟩⟩⟩ := u
    simp [Line.share, e, Layout.values, none, Nat.mod_eq_of_lt (u₃.trans_eq (congrArg Table.rows.V same.symm))]
  · funext _ _ _; simp only [Line.share, e, Option.elim, shared_low numbered (show 0 < 1 + own.length by omega)]; rfl
/-- **All tables' row values.** -/
theorem wp_takeAllIn [Nonempty H] (R : ReadsIn x l w σ D θ μ) (fine : w.2.s.Fine) (even : ∀ k ∈ w.2.s.pending, Even k) :
    wp (x.tables.mapM fun t => takeRowValues.V t.toTable >>= fun own => (l.house t).elim (pure (own, [])) fun X => House.takeClaims.V X (1 + own.length) >>= fun y =>
      pure (own ++ y.1, y.2)) w fun ys w' => ∃ v s δ μ', w' = All.withO ({ w.1 with rowValues := v }, w.2) w.2.o s ∧ Given μ w.2.s μ' s δ ∧
        List.Forall₂ (TookIn x l s σ D μ') x.tables ys ∧ ∀ id z, w'.1.Has id z → w.1.Has id z ∧ (∀ t ∈ x.tables, t.toTable.id ≠ id) ∧ ¬l.Has id := by
  refine wp_mono (wp_mapM (fun done ys w' => ∃ v s δ μ', w' = All.withO ({ w.1 with rowValues := v }, w.2) w.2.o s ∧ Given μ w.2.s μ' s δ ∧
    List.Forall₂ (TookIn x l s σ D μ') done ys ∧ ∀ id z, w'.1.Has id z → w.1.Has id z ∧ ∀ t ∈ done, t.toTable.id ≠ id ∧ ∀ X ∈ l.house t, ∀ y ∈ X.tenants, y.id ≠ id)
    ⟨_, _, 0, μ, rfl, ⟨.refl fine, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, .nil, fun _ _ m => ⟨m, nofun⟩⟩ ?_) ?_
  · rintro done t _ ys _ e ⟨v, s, δ, ν, rfl, g, took, left⟩
    refine wp_mono (wp_takeOne (μ := ν) h ok cards (by simp [e]) ⟨R.tables, R.lodges, fun i z m => R.shaped i z (left i z m).1, fun i z m =>
      let ⟨a, b, d⟩ := R.rows i z (left i z m).1; ⟨a, g.gains.keeps _ b, fun k => (g.keeps k _ (.inl b)).trans (d k)⟩⟩ g.gains.fine (g.gains.pending ▸ even)) ?_
    rintro y _ ⟨v', s', δ', ν', rfl, g', took', left'⟩
    exact ⟨v', s', _, ν', rfl, ⟨g.gains.trans g'.gains, fun k i a => (g'.keeps k i (a.imp_left (g.gains.keeps i))).trans (g.keeps k i a), fun k ρ is => by
      rw [Pi.add_apply, g'.zero k ρ is, g.zero k ρ fun i a b => (is i a (g'.gains.keeps i b)).trans (g'.keeps k i (.inl b)), add_zero]⟩,
      List.rel_append (took.imp fun _ _ u => u.keeps (fun k i a => ⟨g'.gains.keeps i a, g'.keeps k i (.inl a)⟩) (Classical.arbitrary H)) (.cons took' .nil),
      fun i z m => (left i z (left' i z m).1).imp_right fun u => List.forall_mem_append.2 ⟨u, List.forall_mem_singleton.2 (left' i z m).2⟩⟩
  rintro ys _ ⟨v, s, δ, ν, rfl, g, took, left⟩
  refine ⟨v, s, δ, ν, rfl, g, took, fun i z m => (left i z m).imp_right fun u => ⟨fun t a => (u t a).1, fun ⟨y, a, e⟩ => ?_⟩⟩
  obtain ⟨X, b, d⟩ := List.mem_flatMap.1 a; obtain ⟨t, f, k⟩ := h.housed ok b
  exact (u t f).2 X k y d e
end Readable.Direct
