-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 7 of a stage with houses, for the honest prover. -/
import Mixed.HonestBits
import Mixed.HonestCopied
import Mixed.CopyHouse
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Stand
variable [Setting] [Unclassed] {A : Aim} {a a' : Spot'} {g g' : Aside} {σ : Hid → Sides} {l : Lodging.V} {d : Descent.V} {r : Hid → F} {x : Stage.V}
local notation "c" => cardCount
/-- Behind the queries, the copies of houses and tenants are right. -/
theorem Spot'.Stands.copiedIn {f q₀ all₀ q all s houses} (h : a.RolledIn g σ l x f) (st : a.Stands g r) (bits : l.bits.isSome)
    (old : ∀ k ∈ all₀, a.s.count ≤ k.whole.id) (k : AfterQueries a.w.2.d a.s f x.A.g false q all s)
    (each : ∀ C ∈ houses, ∃ X ∈ l.houses, ∃ z ∈ all, X.Copied C q z) (once : (houses.map (·.id)).Nodup)
    (ids : (houses.flatMap (·.copies)).map (·.whole.id) = (houses.flatMap (·.tenants)).map (·.id))
    (apart : ((houses.flatMap (·.tenants)).map (·.id)).Nodup ∧ ∀ y ∈ houses.flatMap (·.tenants), a.s.count ≤ y.id ∧ y.id < s.count ∧
      ∀ z ∈ all, z.whole.id ≠ y.id) :
    let a' : Spot' := ⟨({ a.w.1 with copies := all, syndromes := [x.Y] }, a.w.2.b, a.w.2.d.with q, a.w.2.i, a.o, s),
      ((a.L.think (Mind.copies q₀ all₀)).think (Mind.tenantCopies q houses)).think (Mind.copies q all), a.ν⟩
    a.Till g a' g r ∧ a'.Idle g ∧ a'.Lodged g σ { l with houses } := by
  intro a'
  obtain ⟨_, _, fine⟩ := st.1.sure.shape
  have rows : a.w.1.Open (· < a.s.count) := fun id y m => (h.rolled.rows id y m).elim (·.trans_le st.1.base) (·.1 ▸ h.Y.1.2.1)
  have new (k : Copy.V) (m : k ∈ houses.flatMap (·.copies)) : a.s.count ≤ k.whole.id ∧ k.whole.id < s.count ∧ ∀ z ∈ all, z.whole.id ≠ k.whole.id := by
    obtain ⟨y, u, e⟩ := List.mem_map.1 (ids ▸ List.mem_map_of_mem m :); exact e ▸ apart.2 y u
  have t₁ := st.newTables (f := Mind.copies q₀ all₀) (.refl fine.state.1) (fun _ m => Function.update_of_ne (by rintro rfl; simp at m) ..)
    (fun id lt => copies_other fun y m => (lt.trans_le (old y m)).ne') (copies_settled st.1.tables) rows
  let a₁ := a.below a.o a.s (a.L.think (Mind.copies q₀ all₀))
  have get id : (Mind.tenantCopies q houses a₁.L.mind).get "table" id = fun h =>
      (((houses.flatMap (·.copies)).find? (·.whole.id = id)).map (·.copiedBy q (a₁.θ h))).getD (a₁.θ h id) := by
    simp only [Mind.tenantCopies, Mind.tablesOf, Function.update_self]; rfl
  have t₂ := t₁.trans (t₁.2.newTables (f := Mind.tenantCopies q houses) (.refl fine.state.1) (fun _ m => Function.update_of_ne (by rintro rfl; simp at m) ..)
    (fun id lt => by rw [get, List.find?_eq_none.2 fun y m => by simpa using (lt.trans_le (new y m).1).ne']; rfl)
    (fun h h' e => funext fun id => by
      have : a₁.θ h = a₁.θ h' := t₁.2.1.tables h h' e
      exact (congrFun (get id) h).trans (this ▸ (congrFun (get id) h').symm)) rows)
  obtain ⟨within, X⟩ := h.rolled.toWithin.on t₂.1 rfl
  obtain ⟨t₃, idle⟩ := Spot'.Stands.queried ⟨within, h.rolled.fold, h.rolled.rows, fun v D μ p => X ▸ h.rolled.u v D μ (t₂.1.grown.allows p)⟩ t₂.2 k
  rw [← st.1.bare.2.1] at t₃ idle
  have t : a.Till g a' g r := t₂.trans t₃
  have last : a'.w.last = q := by simp [All.last, a']
  have ok : q.Ok := let ⟨_, _, _, _, _, o, _⟩ := k; o.2.1.1.1 q (by simp)
  have own (k : Copy.V) (m : k ∈ houses.flatMap (·.copies)) v : a'.θ v k.whole.id = k.copiedBy q (a₁.θ v) := by
    obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨k, m, decide_eq_true rfl⟩ :
      ((houses.flatMap (·.copies)).find? (·.whole.id = k.whole.id)).isSome)
    obtain rfl := List.inj_on_of_nodup_map (ids ▸ apart.1) (List.mem_of_find?_eq_some e) m (by simpa using List.find?_some e)
    exact (congrFun (copies_other (new z m).2.2) v).trans ((congrFun (get _) v).trans (by rw [e]; rfl))
  have keyed := h.keyed.on t.1 rfl
  refine ⟨t, idle, { keyed with keys := fun v D μ m => { keyed.keys v D μ m with unhoused := fun e => by simp [show l.bits = none from e] at bits } },
    fun C m => ?_, once, apart.1, fun y m => ⟨st.1.base.lacks (apart.2 y m).1, List.forall_mem_append.2 ⟨List.forall_mem_map.2 (apart.2 y m).2.2,
      List.forall_mem_singleton.2 (h.Y.1.2.1.trans_le (apart.2 y m).1).ne⟩⟩⟩
  obtain ⟨X, mX, z, mz, v⟩ := each C m
  have low : X.id < a.s.count := let ⟨u, b, e⟩ := List.mem_map.1 (h.houses X mX).2.1; (congrArg (·.id) e).ge.trans_lt (h.tables u b).2.1
  have housed := (h.housed X mX).on low t.1; have w := idle.copies z mz
  have sub k (u : k ∈ C.copies) := List.mem_flatMap.2 ⟨C, m, u⟩
  have is k (u : k ∈ C.copies) p : k.IsBy q (a'.θ p) (a'.θ p) := by
    obtain ⟨y, b, _, -, _, -, -, e⟩ := v.mem u
    refine isBy_congr (e.isBy v.built.1 b ok.g (own k (sub k u) p)) rfl fun d' n => ?_
    cases List.mem_singleton.1 (e.queried ▸ n)
    have := ((h.housed X mX).1 y b).2.1; exact (t.1.tables _ this p).trans (t₁.1.tables _ this p).symm
  have pair y (u : y ∈ C.tenants) : ∃ k ∈ C.copies, k.whole = y.toTable := by
    obtain ⟨_, -, -, all, len⟩ := v.each; obtain ⟨⟨k, _⟩, n, rfl⟩ := List.mem_map.1 (List.map_snd_zip len.ge ▸ u :)
    obtain ⟨_, -, e⟩ := partner all n; exact ⟨k, (List.of_mem_zip n).1, e.tenant.1.symm⟩
  have clipped y (u : y ∈ C.tenants) p : clip (y.toTable.slab.shape c) (a'.θ p y.id) = a'.θ p y.id := by
    obtain ⟨k, n, e⟩ := pair y u; rw [Tenant.V.id, ← e, own k (sub k n)]; exact clip_clip ..
  refine ⟨⟨fun y u => ⟨(v.built.2.each y u).1, (apart.2 y (List.mem_flatMap.2 ⟨C, m, u⟩)).2.1, fun p path => ⟨clipped y u p, ?_⟩⟩, fun p path => ?_⟩,
    X, z, mz, last ▸ v, housed, fun k u p _ => last ▸ is k u p⟩
  · obtain ⟨k, n, e⟩ := pair y u; obtain ⟨y', b, _, -, _, -, -, e'⟩ := v.mem n
    exact e ▸ e'.clean v.built.1 b ok.g (is k n p) e'.loose.2 ((housed.1 y' b).2.2 p path).2
  · refine copy_housed v (by have := w.of; rwa [← w.last, last] at this) ok.g (ok.lies.ok.cards_pos.trans_eq ok.lies.cards) (housed.2 p path).1 (housed.2 p path).2
      (last ▸ w.is p) (by have := (w.right.2.2 p path).1; rwa [v.rider.2.1] at this) (is · · p) fun y u => ⟨fun e => ?_, clipped y u p⟩
    exact (apart.2 y (List.mem_flatMap.2 ⟨C, m, u⟩)).2.2 z mz (by rw [v.rider.1]; exact e.symm)
attribute [local irreducible] Housed.closeBits.V openFolded.V Readable.prime
theorem hp_closingBits {β Q} {v : β} (st : a.Stands g r) (idle : a.Idle g) (lodged : a.Lodged g σ l) (supplied : ∀ q ∈ l.bits, ∀ y ∈ d.commitments[q.1]?,
      Supplies' A (a.θ · q.1) y a) (pos : 0 < c) (empty : l.owed = [] → l.houses = [])
    (next : ∀ l' o s L, let b := a.below o s L; l' = l ∨ l' = { l with bits := none, sides := [] } → a.Till g b g r → b.Idle g → b.Lodged g σ l' →
      Q v (l', d, b.w) L) : hp A openFolded.V (a.o, a.s) a.L fun _ p L =>
      hp A (Housed.closeBits.V >>= fun _ => pure v) (l, d, a.w.1, a.w.2.b, a.w.2.d, a.w.2.i, p) L Q := by
  let _ := A.judge
  refine serves_openFolded.use st.1.sure fun _ o s L went _ => ?_
  have t : a.Till g (a.below o s L) g r := st.went went (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
  have step := hp_closeBits (A := A) (d := d) t.2 (lodged.keyed.on t.1 rfl) (fun n y z m => by
    rw [funext (t.1.tables _ (lodged.keyed.low n y))]; exact (supplied _ y z m).later t.1.since) pos
  refine hp_bind (hp_mono step ?_)
  rintro _ ⟨l', _, _⟩ L' ⟨e, rfl, o', s', rfl, t'⟩
  have k : a.Till g (a.below o' s' L') g r := t.trans t'
  replace lodged := lodged.on idle k.1 .refl
  refine hp_pure (next _ _ _ _ (e.imp_right And.left) k (idle.on k.1 .refl fun _ y m => .inr ⟨y, m⟩) ?_)
  obtain rfl | ⟨rfl, none⟩ := e; · exact lodged
  refine { lodged with keyed := { lodged.keyed with read := nofun, spelled := fun _ _ => nofun, low := nofun, keys := fun v D μ m => ?_ } }
  have k := lodged.keyed.keys v D μ m
  exact { k with b := nofun, unhoused := fun _ => ⟨empty none, none, Option.eq_none_iff_forall_not_mem.2 fun y u => by
    have := k.veiled; rw [show l.veiled = _ from u] at this; exact this.1 none⟩ }
theorem hp_housedQuery {f} (st : a.Stands g r) (h : a.RolledIn g σ l x f) (bits : l.bits.isSome) (terms : d.Fine) (supplied : Supplied A a d) :
    hp A (Housed.query.V x f) (l, d, a.w) a.L fun copies p L => ∃ ν g' houses, let b : Spot' := ⟨p.2.2, L, ν⟩
      (p.1 = { l with houses } ∨ p.1 = { l with houses, bits := none, sides := [] }) ∧ p.2.1 = d ∧ a.On g b g' ∧ b.Stands g' r ∧ b.Idle g' ∧
      b.Lodged g' σ p.1 ∧ b.w.1.before = f ∧ b.w.2.d.queries.size = a.w.2.d.queries.size + 1 ∧ copies = p.1.returned b.w.1 ∧
      b.w.1.rowValues = a.w.1.rowValues ∧ ∀ k ∈ copies, ∀ t ∈ k.source,
        t ∈ x.tables.map (·.toTable) ∧ (∀ X ∈ l.houses, X.id ≠ t.id) ∨ t ∈ l.all.map (·.toTable) := by
  let _ := A.judge
  obtain ⟨before, tables, lies, -, -, -, z, onU, -⟩ := h.rolled.fold
  unfold Housed.query.V
  refine hp_bind (hp_lift (hp_lift (st.opens serves_openColumns fun _ o s L t₁ => ?_)))
  obtain ⟨within, X⟩ := h.toWithin.on t₁.1 rfl
  have h₁ : (a.below o s L).RolledIn g σ l x f := ⟨⟨{ h.toLodges with apart := h.apart.imp_right fun u y m => (u y m).imp_left (·.trans_le t₁.1.count) }, within,
    h.keyed.on t₁.1 rfl, fun X m => (h.housed X m).on (let ⟨u, b, e⟩ := List.mem_map.1 (h.houses X m).2.1
      (congrArg (·.id) e).ge.trans_lt (h.tables u b).2.1) t₁.1⟩,
    ⟨within, h.rolled.fold, h.rolled.rows, fun v D μ p => X ▸ h.rolled.u v D μ (t₁.1.grown.allows p)⟩, h.owed⟩
  obtain ⟨_, _, veils⟩ : ∃ L' H, (a.below o s L).Veils g z f L' H := by have := t₁.2.1.onU; rwa [show (a.below o s L).w.1 = a.w.1 from rfl, onU, before] at this
  hp_use hp_queryColumns t₁.2.1.d lies ⟨Nat.even_iff.1 veils.u.1, veils.u.2.1⟩
  rintro all _ _ ⟨q, s', rfl, after, rfl⟩
  refine hp_bind (hp_of (wp_copyHouses t₁.2.1.d h₁.toLodges tables after) ?_)
  rintro out _ ⟨more, n, rfl, le, after', R⟩
  obtain ⟨n₀, _, _, rfl, le₀, -, new, -⟩ := after
  have distinct := (List.pairwise_map.2 (new.apart.imp ne_of_lt) : (all.map (·.whole.id)).Nodup)
  have each C (m : C ∈ out.unzip.1.flatten) : ∃ X ∈ l.houses, ∃ z ∈ out.unzip.2, X.Copied C (q.more more) z :=
    let ⟨y, u, _, _, X, v, e⟩ := R.house m; ⟨X, v, y.2, by rw [List.unzip_snd]; exact List.mem_map_of_mem u, e⟩
  obtain ⟨t₂, idle, lodged⟩ := Spot'.Stands.copiedIn (q₀ := q) h₁ t₁.2 bits (fun k m => (new.each k m).2.1) after' each (R.once distinct) R.tenants.symm
    ⟨R.tenants ▸ R.fresh.1.imp ne_of_lt, fun y m => by
      obtain ⟨k, u, e⟩ := List.mem_map.1 (R.tenants ▸ List.mem_map_of_mem m :); have := R.fresh.2 k u; rw [e] at this
      refine ⟨le₀.trans this.1, this.2, fun z v => (LT.lt.trans_le ?_ this.1).ne⟩
      rw [List.unzip_snd] at v; obtain ⟨p, u', rfl⟩ := List.mem_map.1 v
      obtain ⟨k, u, e⟩ := List.mem_map.1 (R.ids ▸ List.mem_map_of_mem (f := fun r : List House.V × Copy.V => r.2.whole.id) u' :)
      exact e.ge.trans_lt (new.each k u).2.2.1⟩
  unfold queriesOf.V; hp_step
  rw [show (Array.push _ (q.more more))[_]! = q.more more by simp]
  refine hp_closingBits t₂.2 idle lodged (fun n y => ?_) (lies.ok.cards_pos.trans_eq lies.cards) (fun none => List.eq_nil_iff_forall_not_mem.2 fun C m => ?_)
    fun l' o₄ s₄ L₄ e t₃ idle lodged => ⟨_, g, _, e, rfl, ((t₁.trans t₂).trans t₃).1, t₃.2, idle, lodged, before, Array.size_push _, ?_, rfl,
      fun k m t u => tables ▸ R.sources (new.each · · |>.1) (List.mem_of_mem_filter m) u⟩
  · rw [funext ((t₁.trans t₂).1.tables _ (h.keyed.low n y))]; exact fun z m => (supplied _ z m).later (t₁.trans t₂).1.since
  · obtain ⟨X, u, _, -, v⟩ := each C m; obtain ⟨y, e⟩ := List.exists_mem_of_ne_nil _ v.built.1.some
    have : y ∈ l.all := List.mem_flatMap.2 ⟨X, u, e⟩
    rw [List.map_eq_nil_iff.1 (h.owed.symm.trans none)] at this; cases this
  · obtain rfl | rfl := e <;> exact congrArg (List.filter _) (R.returned distinct)
end Readable.Direct
