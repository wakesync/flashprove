-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The steps of a stage, with or without houses, for the honest prover. -/
import Floats.HonestAdvised
import Mixed.Either
import Mixed.HonestBegin
import Mixed.HonestReduce
import Mixed.HonestRootC
import Mixed.HonestFold
import Mixed.HonestQuery
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct.Ho
open List Sumcheck
variable [Setting] [Unclassed] {A : Aim} {a b : Spot'} {g : Aside} {σ : Hid → Sides} {s : Floats.V} {l : Lodging.V} {d : Descent.V} {r : Hid → F} {x : Stage.V}
/-- Without bits, nothing is lodged. -/
def Bare (l : Lodging.V) : Prop := l.bits = none ∧ l.houses = [] ∧ l.owed = [] ∧ l.veiled = none ∧ l.onU = []
theorem bare (k : a.Keyed σ l) (st : a.Steady g) (e : l.bits = none) : Bare l := by
  obtain ⟨h, p⟩ := st.sure.some
  have u := k.keys h _ (fun i => if Odd i then a.ν h i else a.L.mind.meanings h i) ⟨{ a.L.allows p with
    secret i z m := by rw [if_neg (Nat.not_odd_iff_even.2 (st.sure.written i z m).1)]; rfl }, fun i o _ => if_pos o⟩
  obtain ⟨x, y, z⟩ := u.unhoused e; exact ⟨e, x, y, z, (z ▸ u.veiled :)⟩
theorem Bare.keyed (h : Bare l) : b.Keyed σ l := by
  obtain ⟨e, u, v, y, z⟩ := h
  exact ⟨by simp [e], by simp [Lodging.V.Spelled, e], by simp [e], fun _ _ _ _ => ⟨fun _ => ⟨u, v, y⟩, by simp [e], (absurd v ·), by simp [z], y ▸ z⟩, by simp [y]⟩
theorem Bare.all (h : Bare l) : l.all = [] ∧ ∀ i, ¬l.Has i := by simp [Lodging.V.Has, Lodging.V.all, h.2.1]
theorem Bare.housing (h : Bare l) (w : a.Within g x) (last : x.plain = none) : a.Housing g σ l x :=
  ⟨⟨by simp [h.2.1], by simp [h.all.1], last, by simp [h.2.1]⟩, w, h.keyed, by simp [h.2.1]⟩
/-- The form of an honest step, with or without houses. -/
def Either (A : Aim) {β} (m : Ho.LV β) (s : Floats.V) (l : Lodging.V) (d : Descent.V) (a : Spot') (g : Aside) (r' : β → Hid → F)
    (facts : β → Lodging.V → Spot' → Aside → Prop) : Prop :=
  hp A m ((s, l), d, a.w) a.L fun y p L => ∃ ν g' l', let b : Spot' := ⟨p.2.2, L, ν⟩; p.1 = (s, l') ∧ p.2.1 = d ∧ a.On g b g' ∧ b.Stands g' (r' y) ∧ facts y l' b g'
theorem either_of {β} {y : SV β} {v r'} {facts : β → Lodging.V → Spot' → Aside → Prop}
    (u : l.bits = none → ∃ P, Treads A y a g r' P ∧ ∀ y b g', a.On g b g' → P y b g' → facts y l b g')
    (k : l.bits.isSome → ∃ Q, TreadsIn A v l d a g r' Q ∧ ∀ y l b g', a.On g b g' → Q y l b g' → facts y l b g') : Either A (either y v) s l d a g r' facts := by
  let _ := A.judge; refine hp_either (fun e => ?_) fun e => ?_
  · obtain ⟨_, u, v⟩ := u e; refine hp_mono u ?_
    rintro _ _ _ ⟨ν, g', p, q, z⟩; exact ⟨ν, g', l, rfl, rfl, p, q, v _ _ _ p z⟩
  obtain ⟨_, u, v⟩ := k e; refine hp_mono u ?_
  rintro _ _ _ ⟨ν, g', c, p, q, z⟩; exact ⟨ν, g', _, rfl, c, p, q, v _ _ _ _ p z⟩
theorem hp_begin {tables laid} (st : a.Stands g r) (idle : a.Idle g) (lodged : a.Lodged g σ l) (right : ∀ t ∈ tables, a.Right t ∧ t.id ≺ g.base)
    (once : (tables.map (·.id)).Nodup) (plain : ∀ t ∈ laid, t.paged = none ∧ t.id < a.s.count)
    (vacant : l.bits.isSome → ∀ t ∈ tables, ∀ τ ∈ l.tenancies.lookup t.id, ∀ h, a.L.path h → (σ h).at τ.bit τ.side = false → τ.Idles t (a.θ h)) :
    hp A (either (beginStage.V tables laid false) (Housed.begin.V tables laid)) ((s, l), d, a.w) a.L fun x p L => ∃ ν g' new N, let b : Spot' := ⟨p.2.2, L, ν⟩
      p.1 = (s, { l with houses := new ++ l.houses }) ∧ p.2.1 = d ∧ a.On (g.grow N) b g' ∧ b.Stands g' r ∧ b.BegunIn g' σ p.1.2 x ∧
      (∀ X ∈ new, ∀ y ∈ X.tenants, y.toTable ∈ tables) ∧ ∀ t ∈ x.tables, t.toTable ∈ tables ∨ t.toTable.hashed ∨ ∃ X ∈ new, X.toTable = t.toTable := by
  let _ := A.judge
  refine hp_either (fun e => hp_mono (hp_beginBare st idle (right · · |>.1) plain) ?_) fun e =>
    hp_mono (hp_housedBegin st idle lodged e right once plain (vacant e)) ?_
  swap; · rintro _ _ _ ⟨ν, g', new, N, p, q, _, k, u, v, _, _, _, _, y, z, _⟩; exact ⟨ν, g', new, N, by rw [p], q, k, u, v, y, z⟩
  rintro x w L ⟨ν, g', k, u, begun, -, last, -, -, -, all, -⟩; have B := bare lodged.keyed st.1 e
  refine ⟨ν, g', [], ∅, rfl, rfl, { k with base := k.base.trans (Set.union_empty _).symm }, u, (Spot'.begunIn_iff B.keyed B.2.1).2 ⟨begun, by simpa using last⟩,
    nofun, fun t m => ?_⟩
  have := all ▸ mem_map_of_mem (f := Placed.V.toTable) m
  simp only [mem_append, mem_map] at this
  obtain c | ⟨y, c, e⟩ | c := this
  exacts [.inl c, .inr (.inl (let o := (idle.copies y c).of; let ⟨_, _, u, _⟩ := o.pieces; e ▸ u ▸ o.whole.2.1)), .inr (.inl (idle.syndromes _ c).2.2)]
theorem hp_reduce {beside} (st : a.Stands g fun h => r h + valueAll beside (a.L.mind.beside · · h)) (h : a.BegunIn g σ l x)
    (known : ∀ n < beside.length, ∀ i, a.L.Settled (a.L.mind.beside n i)) : Either A (either (beginRootC.V beside) (Housed.beginRootC.V beside)) s l d a g
    (fun y h => r h + owedAll beside (a.L.mind.beside · · h) y.2) fun y l' b g' => l' = { l with owed := [], onU := [], veiled := none } ∧
      (∃ k, Moved beside k y.2) ∧ a.Same b ∧ b.θ = a.θ ∧ b.BegunIn g' σ l' x := by
  refine either_of (fun e => ⟨_, hp_beginBeside st known, fun _ _ _ k ⟨m, same, _, θ⟩ => ⟨?_, m, same, θ, h.on k same⟩⟩) fun e =>
    ⟨_, hp_housedBeginRootC st h.keyed e known, fun _ _ _ _ k ⟨c, same, _, m, keyed, θ⟩ => ⟨c, m, same, θ, c ▸ { h.on k same with keyed := c ▸ keyed }⟩⟩
  obtain ⟨-, -, u, v, y⟩ := bare h.keyed st.1 e; cases l; simp_all
theorem hp_open {p Q L} {w : All} (h : (∀ i y, w.1.Has i y → p i ∨ w.1.onU = none ∧ l.Has i) → Q () ((s, l), d, w) L) :
    hp A (either (openOn.V p) (Housed.openOn.V p)) ((s, l), d, w) L Q := letI := A.judge; hp_wp (wp_open h)
theorem hp_root {sheet} (st : a.Stands g r) (h : a.BegunIn g σ l x) (settled : l.owed = [] ∧ l.veiled = none) :
    Either A (either (Stage.rootC.V x sheet []) (Housed.rootC.V x sheet)) s l d a g (fun _ => r) fun y l' b g' => (∃ u owed, l' = { l with s := u, owed }) ∧
      b.RootedIn g' σ l' x y ∧ ∀ id z, b.w.1.Has id z → a.w.1.Has id z ∨ (∃ t ∈ x.tables, t.toTable.id = id) ∨ l.Has id := by
  refine either_of (fun e => ?_) fun e => ⟨_, hp_housedRootC st h e settled, fun _ _ _ _ _ ⟨⟨u, c⟩, z⟩ => ⟨⟨u, _, c⟩, z⟩⟩
  have B := bare h.keyed st.1 e
  exact ⟨_, hp_rootMore st ((Spot'.begunIn_iff h.keyed B.2.1).1 h).1, fun _ _ _ _ ⟨⟨z, has⟩, _⟩ => ⟨⟨l.s, l.owed, rfl⟩, ⟨B.housing z.toWithin h.plain,
    ⟨z.closed, settled.2⟩, by simp [settled.1, B.all.1], fun v => z.grams.imp fun _ _ j => let ⟨G, c, p, q, u, k⟩ := (grams_bare z.toWithin.bare).1 j
      (grams_none B.2.1).2 ⟨G, c, p, q, u, gramOf_one ▸ k v⟩, z.chained⟩,
    fun i y m => (has i y m).imp_right .inl⟩⟩
theorem hp_fold {y hurried} (st : a.Stands g r) (h : a.RootedIn g σ l x y) (rows : a.w.1.Open (x.OpensIn l g.base)) :
    Either A (either (Stage.fold.V x y hurried) (Housed.fold.V x y hurried)) s l d a g
      (fun f h => r h + hurriedOn x.layout x.tables f.2 hurried (f.1.of x.layout (a.X x h))) fun f l' b g' =>
      (∃ onU veiled, l' = { l with onU, veiled }) ∧ b.RolledIn g' σ l' x f.1 ∧ ∀ q ∈ x.tables.zip f.2, q.2.early.shape = [q.1.slab.A] := by
  refine either_of (fun e => ?_) fun e => ⟨_, hp_housedFold st h e rows, fun _ _ _ _ _ ⟨c, z, _, k⟩ => ⟨c, z, k⟩⟩
  have B := bare h.keyed st.1 e
  refine ⟨_, hp_foldHurried st ⟨h.toWithin, h.closed.1, ?_, h.chained⟩ fun i y m => (rows i y m).imp_right (.inl <| ·.resolve_right (B.all.2 i)),
    fun _ _ _ _ ⟨z, _, k⟩ => ⟨⟨l.onU, l.veiled, rfl⟩, ⟨B.housing z.toWithin h.plain, z, h.owed⟩, k⟩⟩
  have none := h.toWithin.bare; have all := h.grams; generalize x.tables = ts, y.grams = gs at all
  induction ts generalizing gs with
  | nil => cases all default; exact .nil
  | cons t ts ih =>
    obtain _ | ⟨G, gs⟩ := gs; · cases all default
    have one v := (grams_none B.2.1).1 (forall₂_cons.1 (all v)).1; obtain ⟨G, rfl, p, q, u, -⟩ := one default
    exact .cons ((grams_bare none).2 ⟨G, rfl, p, q, u, fun v => let ⟨_, c, _, _, _, k⟩ := one v; gramOf_one ▸ singleton_injective c ▸ k⟩)
      (ih _ fun v => (forall₂_cons.1 (all v)).2)
theorem hp_query {f} (st : a.Stands g r) (h : a.RolledIn g σ l x f) (terms : d.Fine) (supplied : Supplied A a d) :
    Either A (either (Stage.query.V x f) (Housed.query.V x f)) s l d a g (fun _ => r) fun ks l' b g' => l.After l' ∧ b.Idle g' ∧ b.Lodged g' σ l' ∧
      ks = l'.returned b.w.1 ∧ ∀ k ∈ ks, ∀ t ∈ k.source, t ∈ x.tables.map (·.toTable) ∧ (∀ X ∈ l.houses, X.id ≠ t.id) ∨ t ∈ l.all.map (·.toTable) := by
  let _ := A.judge
  refine hp_either (fun e => hp_mono (hp_queryBare st h.rolled) ?_) fun e => hp_mono (hp_housedQuery st h e terms supplied) ?_
  · rintro ks w L ⟨ν, g', k, u, idle, before, -, is, -⟩; have B := bare h.keyed st.1 e
    refine ⟨ν, g', l, rfl, rfl, k, u, .refl _, idle, ⟨B.keyed, by simp [B.2.1], by simp [B.2.1], by simp [B.all.1]⟩, (is h.plain).trans (returned_none B.2.1 _).symm,
      fun y m t its => .inl ⟨?_, by simp [B.2.1]⟩⟩
    exact h.rolled.fold.2.1 ▸ before ▸ (idle.copies y (mem_of_mem_filter (is h.plain ▸ m))).of.source_mem its
  rintro ks ⟨l', _, w⟩ L ⟨ν, g', _, c, rfl, k, u, idle, lodged, -, -, is, -, sources⟩
  refine ⟨ν, g', l', rfl, rfl, k, u, ?_, idle, lodged, is, sources⟩
  obtain rfl | rfl := c; exacts [⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, .inr rfl⟩]
end Readable.Direct.Ho
