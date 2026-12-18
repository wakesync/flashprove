-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The steps of a stage, with or without houses, for soundness. -/
import Floats.AdvisedParts
import Mixed.Resting
import Mixed.Begin
import Mixed.Reduce
import Mixed.RootC
import Mixed.Fold
import Mixed.Query
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Ho
open Stand List Sumcheck
variable [Setting] [Unclassed] {σ : Sides} {γ γ' : Ghost} {s : Floats.V} {l : Lodging.V} {d : Descent.V} {w w' : All} {r : F} {x : Stage.V}
theorem unhoused {μ μ' u u' z z'} (h : l.Keys σ μ u z) (e : l.bits = none) : l.Keys σ μ' u' z' := by
  obtain ⟨a, b, c⟩ := h.unhoused e; have v := h.veiled; rw [c] at v
  exact ⟨h.unhoused, by simp [e], (absurd b ·), by simp [show l.onU = [] from v], c ▸ v⟩
theorem blank {μ u z} (h : l.Keys σ μ u z) (e : l.bits = none) : { l with owed := [], onU := [], veiled := none } = l ∧ l.all = [] ∧ ∀ i, ¬l.Has i := by
  obtain ⟨a, b, c⟩ := h.unhoused e; have v := h.veiled; rw [c] at v
  have : l.all = [] := by simp [Lodging.V.all, a]
  exact ⟨by cases l; simp_all, this, by simp [Lodging.V.Has, this]⟩
theorem housing (keys : l.Keys σ γ.μ w.1.before.u w.2.s) (e : l.bits = none) (last : x.plain = none) : Housing σ l x γ w := by
  have a := (keys.unhoused e).1; have b := (blank keys e).2.1
  exact ⟨⟨by simp [a], by simp [b], last, by simp [a]⟩, keys, by simp [a], by simp [a]⟩
theorem lodged_none (keys : l.Keys σ γ.μ w.1.before.u w.2.s) (e : l.bits = none) : LodgedIn σ l γ w :=
  ⟨keys, by simp [(keys.unhoused e).1], by simp [(keys.unhoused e).1], by simp [(blank keys e).2.1]⟩
theorem grams_none {D Is t Gs} (e : l.houses = []) : Grams σ l x t D Is Gs ↔ ∃ G, Gs = [G] ∧ Is G t.slab.rows (x.layout.gram D t.slab) := by
  simp only [Grams, e, find?_nil, Option.elim]
  exact ⟨fun ⟨G, _, a, b, c⟩ => ⟨G, c ▸ a, b⟩, fun ⟨G, a, b⟩ => ⟨G, _, a, b, rfl⟩⟩
theorem grams_bare {t} {P : _ → SecretV → Prop} {Gs} (e : x.regions = []) : Forall₂ P (x.groups t) Gs ↔ ∃ G, Gs = [G] ∧ P [t.slab] G := by
  rw [groups_bare e]; exact ⟨fun | .cons k .nil => ⟨_, rfl, k⟩, fun ⟨_, a, k⟩ => a ▸ .cons k .nil⟩
theorem gramOf_one {L : Layout} {X t} : L.gramOf X [t] = L.gram X t := funext₂ fun _ _ => add_zero _
theorem housing_later (h : Housing σ l x γ w) (k : γ.Later w γ' w') : Housing σ l x γ' w' := { h with
  apart := h.apart.imp_right fun a y m => (a y m).imp_left (·.trans_le k.low.count)
  keys := k.riders.1 ▸ h.keys.keeps k.low.keeps, lodges := k.same.1 ▸ h.lodges
  refers X m u := let ⟨a, b⟩ := h.refers X m u; ⟨k.same.2.1 ▸ a, fun y m => let ⟨c, e, f⟩ := b y m
    ⟨k.same.2.2.1 ▸ c, k.same.2.1 ▸ k.low.refers e fun v => by split at f; exacts [f.2.2, absurd (f ▸ v) nofun],
      by split at f; exacts [(if_pos ‹_›).mpr ⟨f.1, f.2.1, (k.low.hashed _ f.2.2).1⟩, (if_neg ‹_›).mpr f]⟩⟩ }
theorem rolledIn_later {f} (h : RolledIn σ l x γ w f) (fine : γ.Fine w) (k : γ.Later w γ' w') (onU : w'.1.onU = w.1.onU)
    (rows : w'.1.Open {id | id ≺ γ'.base ∨ id = x.Y.id ∧ x.plain = none}) : RolledIn σ l x γ' w' f := by
  obtain ⟨before, a, b, c, e, j, y, m, stage⟩ := h.rolled.fold
  have u := fine.onU; rw [m] at u; obtain ⟨_, _, u⟩ := u
  have same : (γ'.inner l).ref = (γ.inner l).ref := by simp only [Ghost.inner, k.same.1, k.same.2.1]
  refine ⟨housing_later h.toHousing k, ⟨(h.rolled.toWithin.later (γ' := γ'.inner l) { fine with onU := by have := fine.onU; revert this; cases w.1.onU; exacts [id, .imp fun _ => .imp fun _ u => { u with }] } k.low ⟨k.same.1, same, k.same.2.2.1⟩).1,
    ⟨k.riders.1.trans before, a, b, c, e, j, y, onU ▸ m, k.riders.2.2.2 ▸ stage⟩, rows, ?_⟩, h.owed⟩
  have := h.rolled.pays; rw [same]; simp only [Ghost.inner] at this ⊢
  rw [k.same.2.2.2, k.low.keeps.at (before ▸ u.u.2.1)]; exact this

theorem wp_begin {tables laid} (fine : γ.Fine w) (h : Between γ w) (lodged : LodgedIn σ l γ w) (ref : Hashes → Tabs F) (owed : Tabs F → F)
    (plain : (∀ t ∈ tables, t.Plain ∧ t.id ≺ γ.base) ∧ (tables.map (·.id)).Nodup ∧ ∀ t ∈ laid, t.paged = none)
    (refs : ∀ Ω : Hashes, (∀ h ∈ w.2.b.hashed, Ω.bits h = γ.Ω.bits h) → (∀ t ∈ tables, t.Refers Ω (ref Ω)) ∧
      ∀ id, id ≺ γ.base → ∀ y, w.1.Has id y → ref Ω id = γ.θ id) :
    wp (either (beginStage.V tables laid false) (Housed.begin.V tables laid)) ((s, l), d, w) fun x p => ∃ γ' new, let w' := p.2.2
      p.1 = (s, { l with houses := new ++ l.houses }) ∧ p.2.1 = d ∧ w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧ γ'.Fine w' ∧ BegunIn σ p.1.2 x γ' w' ∧
      γ.base ⊆ γ'.base ∧ w'.2.d.queries.size = w.2.d.queries.size ∧ (∀ X ∈ new, ∀ y ∈ X.tenants, y.toTable ∈ tables) ∧
      (∀ t ∈ x.tables, t.toTable ∈ tables ∨ t.toTable.hashed ∨ ∃ X ∈ new, X.toTable = t.toTable) ∧
      (∀ t ∈ laid, (l.Lets t.id → ∀ u ∈ tables, u.id = t.id → u.coded ≠ []) → Table.asHashed.V t ∈ w'.2.b.hashed) ∧
      (∀ id, id ≺ γ.base → γ'.ref id = ref γ'.Ω id ∧ ((∀ t ∈ tables, t.id ≠ id) → γ'.θ id = γ'.ref id)) ∧
      (γ'.Holds w' (r + owed γ'.θ) →
        (∀ t ∈ tables ++ (w.1.copies.map (·.pieces) ++ l.all.map (·.toTable)), t.Clean γ'.θ ∧ ∀ i, Bit (γ'.θ t.id i)) ∧
        (∀ t ∈ tables, t.hashed → (l.Lets t.id → t.coded ≠ []) → γ'.θ t.id = γ'.ref t.id) ∧
        ((∀ t ∈ tables, ∀ y, w.1.Has t.id y → γ'.θ t.id = γ'.ref t.id) → owed γ'.θ = owed γ.θ →
          (∀ y ∈ l.returned w.1, y.IsBy w.last γ'.θ γ.ref) → γ.Holds w (r + owed γ.θ))) := by
  refine wp_either (fun e => wp_mono (wp_beginLoose (r := r) fine h ref owed ⟨plain.1, plain.2.2⟩ refs) ?_)
    fun e => wp_mono (wp_housedBegin (r := r) fine h lodged e ref owed plain refs) ?_
  · rintro x w' ⟨γ', a, f, begun, -, base, last, -, size, all, roots, under, back⟩
    have none := (lodged.keys.unhoused e).1
    refine ⟨γ', [], rfl, rfl, a, f, (begunIn_iff (unhoused lodged.keys e) none).2 ⟨begun, by simpa using last⟩, base.ge, size, nofun, fun t m => ?_,
      fun t m _ => roots t m, fun i m => (under i m).imp_right And.left, fun k => ?_⟩
    · have := all ▸ mem_map_of_mem (f := Placed.V.toTable) m
      simp only [mem_append, mem_map] at this
      obtain a | ⟨y, a, e⟩ | a := this
      exacts [.inl a, .inr (.inl (let ⟨_, o, _⟩ := h.copies y a; let ⟨_, _, u, _⟩ := o.pieces; e ▸ u ▸ o.whole.2.1)), .inr (.inl (h.syndromes _ a).2.1)]
    obtain ⟨clean, agree, back⟩ := back k
    refine ⟨fun t m => ?_, fun t m u _ => agree t m u, fun a b is => back a b fun y m u => let ⟨_, o, _, _, _, q, _⟩ := h.copies y m
      (q ▸ o : y.Of w.last.toFolded.tables _ _).isBy.1 (is y (returned_none none _ ▸ mem_filter.2 ⟨m, u⟩))⟩
    obtain ⟨u, k, rfl⟩ := mem_map.1 (show t ∈ x.tables.map (·.toTable) by rw [all]; simp only [(blank lodged.keys e).2.1, mem_append, map_nil, not_mem_nil] at *; tauto)
    exact ⟨clean.1 u k, begun.toWithin.bits f k (clean.1 u k)⟩
  rintro x ⟨_, _, w'⟩ ⟨γ', new, rfl, rfl, a, f, begun, -, base, -, size, made, all, -, roots, under, back⟩
  have lets {i} {P : Prop} (k : l.Lets i → P) : l.tenancies.lookup i = none ∨ P := (Option.eq_none_or_eq_some _).imp_right fun ⟨_, u⟩ => k ⟨e, by rw [u]; rfl⟩
  exact ⟨γ', new, rfl, rfl, a, f, begun, base.1, size, fun X m => (made X m).2, all, fun t m k => roots t m (lets k), fun i m => (under i m).imp_right And.left,
    fun k => (back k).imp (append_assoc .. ▸ ·) (.imp_left fun u t m v k => u t m v (lets k).symm)⟩
theorem wp_reduce {beside} (fine : γ.Fine w) (h : BegunIn σ l x γ w) (Y) :
    wp (either (beginRootC.V beside) (Housed.beginRootC.V beside)) ((s, l), d, w) fun y p => ∃ γ', p.1 = (s, { l with owed := [], onU := [], veiled := none }) ∧
      p.2.1 = d ∧ γ.Step w (r + valueAll beside Y) γ' p.2.2 (r + owedAll beside Y y.2) ∧ (∃ k, Moved beside k y.2) ∧ BegunIn σ p.1.2 x γ' p.2.2 := by
  refine wp_either (fun e => wp_mono (wp_beginBeside (r := r) fine Y) fun _ _ ⟨m, γ', k, _⟩ => ⟨γ', by rw [(blank h.keys e).1], rfl, k, m, h.later fine k.later⟩)
    fun e => wp_mono (wp_housedBeginRootC (r := r) fine h.keys e Y) ?_
  rintro y ⟨_, _, w'⟩ ⟨γ', rfl, rfl, k, -, m, keys⟩
  have b := h.later fine k.later
  exact ⟨γ', rfl, rfl, k, m, { b with keys }⟩
theorem wp_open [Judge] {p Q} (h : (∀ i y, w.1.Has i y → p i ∨ w.1.onU = none ∧ l.Has i) → Q () ((s, l), d, w)) :
    wp (either (openOn.V p) (Housed.openOn.V p)) ((s, l), d, w) Q :=
  wp_either (fun _ => by
    unfold openOn.V; exact wp_bind (wp_get (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_require fun k => h fun i _ ⟨_, m, _⟩ =>
      let ⟨_, _, e, _⟩ := lookup_eq_some_iff.1 m; .inl (all_eq_true.1 k i (by simp [Assoc.keys, e])))))))))) fun _ => wp_housedOpenOn h
theorem wp_openBoth [Judge] {p Q} (h : (∀ i y, w.1.Has i y → p i) → Q () ((s, l), d, w)) :
    wp (either (openOn.V p) (StateT.lift (StateT.lift (openOn.V p)))) ((s, l), d, w) Q :=
  have k {Q} (h : (∀ i y, w.1.Has i y → p i) → Q () w) : wp (openOn.V p) w Q := by
    unfold openOn.V; exact wp_bind (wp_get (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_require fun k => h fun i _ ⟨_, m, _⟩ =>
      let ⟨_, _, e, _⟩ := lookup_eq_some_iff.1 m; all_eq_true.1 k i (by simp [Assoc.keys, e]))))))))
  wp_either (fun _ => k h) fun _ => wp_lift (wp_lift (k h))
theorem wp_root {sheet} (fine : γ.Fine w) (h : BegunIn σ l x γ w) (settled : l.owed = [] ∧ l.veiled = none) (rows : w.1.Open (x.OpensIn l γ.base)) :
    wp (either (Stage.rootC.V x sheet []) (Housed.rootC.V x sheet)) ((s, l), d, w) fun y p => ∃ γ' u owed, let w' := p.2.2
      p.1 = (s, { l with s := u, owed }) ∧ p.2.1 = d ∧ w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧ (γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base) ∧ γ'.Fine w' ∧
      (γ'.Holds w' r → γ.Holds w r) ∧ RootedIn σ p.1.2 x γ' w' y ∧ w'.1.Open (x.OpensIn l γ'.base) := by
  refine wp_either (fun e => ?_) fun e => wp_mono (wp_housedRootC (r := r) fine h e settled) ?_
  · have none := (h.keys.unhoused e).1; have no := (blank h.keys e).2
    refine wp_mono (wp_rootMore (r := r) fine ((begunIn_iff h.keys none).1 h).1 fun i y m => (rows i y m).imp_right (.inl <| ·.resolve_right (no.2 i))) ?_
    rintro y w' ⟨-, γ', a, b, f, k, z, -, has⟩
    exact ⟨γ', l.s, l.owed, rfl, rfl, a, b, f, k, ⟨housing (unhoused h.keys e) e h.plain, (inner_none none).symm ▸ z.toWithin, ⟨z.closed, settled.2⟩, z.chain,
      by simp [settled.1, no.1], z.grams.imp fun _ _ u => (grams_none none).2 (by simpa only [gramOf_one] using (grams_bare z.toWithin.bare).1 u),
      z.chained, fun a b _ => z.pays a b⟩,
      fun i z m => (has i z m).elim (fun m => (rows i z m).imp_left (b.2.2 ▸ ·)) (.inr <| .inl ·)⟩
  rintro y ⟨_, _, w'⟩ ⟨γ', u, rfl, rfl, a, b, f, k, z, has⟩
  exact ⟨γ', u, _, rfl, rfl, a, b, f, k, z, fun i z m => (has i z m).elim (fun m => (rows i z m).imp_left (b.2.2 ▸ ·)) .inr⟩
theorem wp_fold {y hurried} (fine : γ.Fine w) (far : Distant) (h : RootedIn σ l x γ w y) (rows : w.1.Open (x.OpensIn l γ.base)) :
    wp (either (Stage.fold.V x y hurried) (Housed.fold.V x y hurried)) ((s, l), d, w) fun f p => ∃ γ' onU veiled, let w' := p.2.2
      p.1 = (s, { l with onU, veiled }) ∧ p.2.1 = d ∧ γ.Turn w r γ' w' (r + hurriedOn x.layout x.tables f.2 hurried (x.layout.row (f.1.u.at γ'.μ))) ∧
      RolledIn σ p.1.2 x γ' w' f.1 ∧ ∀ q ∈ x.tables.zip f.2, q.2.early.shape = [q.1.slab.A] := by
  refine wp_either (fun e => ?_) fun e => wp_mono (wp_housedFold (r := r) fine far h e rows) ?_
  · have none := (h.keys.unhoused e).1; have no := (blank h.keys e).2
    refine wp_mono (wp_foldHurried (r := r) fine far ⟨inner_none (γ := γ) none ▸ h.within, h.closed.1, h.chain, h.grams.imp fun _ _ u =>
      (grams_bare h.within.bare).2 (by simpa only [gramOf_one] using (grams_none none).1 u), h.chained,
      fun a b => h.pays a b (by simp [none])⟩ fun i y m => (rows i y m).imp_right (.inl <| ·.resolve_right (no.2 i))) ?_
    exact fun f w' ⟨γ', t, z, _, shape⟩ => ⟨γ', l.onU, l.veiled, rfl, rfl, t, ⟨housing (unhoused h.keys e) e h.plain, (inner_none none).symm ▸ z, h.owed⟩, shape⟩
  rintro f ⟨_, _, w'⟩ ⟨γ', onU, veiled, rfl, rfl, t, z, -, shape⟩
  exact ⟨γ', onU, veiled, rfl, rfl, t, z, shape⟩
theorem wp_query {f} (fine : γ.Fine w) (h : RolledIn σ l x γ w f) (terms : d.Fine) (served : Provided γ d w) :
    wp (either (Stage.query.V x f) (Housed.query.V x f)) ((s, l), d, w) fun ks p => ∃ γ', let w' := p.2.2
      p.1.1 = s ∧ l.After p.1.2 ∧ p.2.1 = d ∧ w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧ (γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base) ∧ γ'.Fine w' ∧
      (γ'.Holds w' r → l.Spelled σ γ.θ → γ.Holds w r) ∧ Between γ' w' ∧ LodgedIn σ p.1.2 γ' w' ∧ ks = p.1.2.returned w'.1 ∧ w'.1.rowValues = w.1.rowValues ∧
      ∀ k ∈ ks, ∀ t ∈ k.source, t ∈ x.tables.map (·.toTable) ∧ (∀ X ∈ l.houses, X.id ≠ t.id) ∨ t ∈ l.all.map (·.toTable) := by
  refine wp_either (fun e => ?_) fun e => wp_mono (wp_housedQuery (r := r) fine h e terms served) ?_
  · have none := (h.keys.unhoused e).1; have z : RolledUp x f γ w := inner_none (γ := γ) none ▸ h.rolled
    refine wp_mono (wp_queryBare (r := r) fine z) fun ks w' ⟨γ', t, B, before, _, is, _, rows⟩ => ⟨γ', rfl, .refl _, rfl, t.low, t.same, t.fine,
      fun k _ => t.holds k, B, lodged_none (unhoused h.keys e) e, (is h.plain).trans (returned_none none _).symm, rows, fun k m u its => .inl ⟨?_, by simp [none]⟩⟩
    exact z.fold.2.1 ▸ before ▸ (B.copies k (mem_of_mem_filter (is h.plain ▸ m))).2.1.source_mem its
  rintro ks ⟨l', _, w'⟩ ⟨γ', _, e', rfl, a, b, c, k, B, lodged, -, -, is, rows, sources⟩
  refine ⟨γ', rfl, ?_, rfl, a, b, c, k, B, lodged, is, rows, sources⟩
  obtain rfl | rfl := e'; exacts [⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, .inr rfl⟩]
end Readable.Direct.Ho
