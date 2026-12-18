-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Root C of a stage with houses, for the honest prover. -/
import Mixed.HonestLater
import Mixed.RootC
import Direct.HonestRootC
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL hiding State
open Finset Stand Spot'
attribute [local irreducible] prime
variable [Setting] [Unclassed] {A : Aim} {a a' : Spot'} {g g' : Aside} {σ : Hid → Sides} {l : Lodging.V} {d : Descent.V} {r : Hid → F} {x z₀ : Stage.V}
local notation "c" => cardCount
theorem Spot'.Within.obeys (h : a.Within g x) {v} (p : a.L.path v) {t} (m : t ∈ x.tables) : x.layout.Columns (a.X x v) t.slab fun y =>
    (∀ row < t.slab.rows, Bit (y row)) ∧ Obeys t.toTable.rules t.toTable.slots t.toTable.width t.toTable.zeros t.slab.rows y := fun j1 h1 j2 h2 i hi card hc lane hl =>
  have e row (hr : row < t.slab.rows) : x.layout.part (a.X x v) t.slab card j1 i j2 row lane = _ :=
    (h.laid.2.1.part_laid ⟨List.mem_map_of_mem m, h1, h2, hi⟩).trans (if_pos hr)
  have plain := (h.tables t m).1
  (((h.tables t m).2.2 v p).2 j1 h1 j2 h2 i hi card (h.laid.2.2.1 ▸ hc) lane hl).imp (fun b row hr => (congrArg Bit (e row hr)).mpr (b row hr))
    (.congr (slots_fit plain) plain.zeros.1 e)
theorem hp_ownGram (st : a.Stands g r) (h : a.Within g x) {t} (m : t ∈ x.tables) :
    hp A (liftO (.lift (entryConstraints.V t.toTable (Table.rows.V t.toTable) (Table.chunks.V t.toTable : ℤ)))) a.w a.L fun G w L => ∃ ν, UnderC x g r a ⟨w, L, ν⟩ ∧
      Odd G.key ∧ w.2.s.Fixed G.key ∧ G.shape = [t.slab.rows, t.slab.rows] ∧ ∀ v, Boxed (ν v) G fun l => x.layout.gram (a.X x v) t.slab (l.getD 0 0) (l.getD 1 0) := by
  let _ := A.judge
  obtain ⟨_, _, f⟩ := st.1.sure.shape
  have plain := (h.tables t m).1
  refine hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_of (entryConstraints_gains _ _ _ f.state.1 (fun k m => Nat.even_iff.1 (f.pending k m).1) plain.zeros.1
    grants_true fun _ => grants_true) ?_)))))
  rintro G s ⟨⟨shape, -, odd, new, fixed, definite⟩, k, k', -, -, gain⟩
  let ν v := Function.update (a.ν v) G.key fun l => if InBox l G.shape then x.layout.gram (a.X x v) t.slab (l.getD 0 0) (l.getD 1 0) else 0
  refine ⟨ν, ⟨st.gains gain (fun v key u => Function.update_of_ne (by rintro rfl; exact new u) ..) fun v D μ p _ ok => ?_, rfl, rfl, rfl, fun _ _ => .inl⟩,
    Nat.odd_iff.2 odd, fixed, shape, fun v l => by simp only [ν, Function.update_self]⟩
  obtain ⟨-, lay, cards, -⟩ := h.laid
  have on := (keeps_columns (fun _ a _ b _ d _ e _ f => (h.obeys ok.1 m _ a _ b _ d _ e _ f).1) (slots_fit plain) plain.zeros.1 (cards ▸ definite)
    (cards ▸ few_entries h.laid.1 lay m plain)).2 fun _ a _ b _ d _ e _ f => (h.obeys ok.1 m _ a _ b _ d _ e _ f).2
  obtain ⟨u, w⟩ := weighed_iff.1 (on.congr (G' := (μ G.key [·, ·])) (slots_fit plain) plain.zeros.1 fun i a j b => by
    rw [p.2 _ (Nat.odd_iff.2 odd) fixed]; simp only [ν, Function.update_self, shape]; exact if_pos (.cons a (.cons b .nil)))
  rw [sum_eq_zero fun i n => mul_eq_zero_of_right _ (u i (mem_range.1 n)), zero_add]
  refine (add_eq_left.2 (sum_eq_zero fun i n => mul_eq_zero_of_right _ ?_)).symm
  rw [← w i (mem_range.1 n), cards]; congr 1; simp [Table.chunks.V, Placed.V.slab, Table.V.slab]
/-- The fingerprint speaks of the tables of z. -/
structure Spot'.BegunFor (a : Spot') (g : Aside) (z x : Stage.V) : Prop extends a.Within g x where
  print : ∀ f ∈ x.fingerprint, (f.Formed a.w.2.b.hashed False ∧ f.Roomy ∧ ∀ θ, f.Codes θ (f.shown θ)) ∧ ∀ y ∈ f.tables, (∃ t ∈ z.tables, t.toTable.id = y.toTable.id) ∧
    ∀ h, a.L.path h → y.slab.Bits c (f.shown (a.θ h)) ∧ y.Agrees (g.Ω h) (f.shown (a.θ h))
theorem UnderC.same (k : UnderC z₀ g r a a') : a'.θ = a.θ := by unfold Spot'.θ Ledger.tables; rw [k.tables]
theorem UnderC.begunFor (k : UnderC z₀ g r a a') (h : a.BegunFor g z₀ x) : a'.BegunFor g z₀ x ∧ a'.X x = a.X x :=
  have u := h.toWithin.on k.till.1 (k.i ▸ rfl)
  ⟨⟨u.1, fun f m => let ⟨p, q⟩ := h.print f m; ⟨p.imp_left (·.mono fun t n => (k.till.1.hashed default t n).1), fun y n =>
    (q y n).imp_right fun v e z => k.same ▸ v e (k.till.1.grown.le.path z)⟩⟩, u.2⟩
theorem UnderC.wider (k : UnderC x g r a a') (sub : ∀ t ∈ x.tables, ∃ u ∈ z₀.tables, u.toTable.id = t.toTable.id) : UnderC z₀ g r a a' :=
  { k with rows id y m := (k.rows id y m).imp_right fun ⟨t, u, e⟩ => e ▸ sub t u }
theorem hp_rootBare {sheet} (st : a.Stands g r) (h : a.BegunFor g z₀ x) (sub : ∀ t ∈ x.tables, ∃ u ∈ z₀.tables, u.toTable.id = t.toTable.id) :
    hp A (Stage.rootC.V x sheet []) a.w a.L fun y w L => ∃ ν, let b : Spot' := ⟨w, L, ν⟩; UnderC z₀ g r a b ∧ b.w.1.onU = none ∧
      List.Forall₂ (fun t z => Odd z.key ∧ b.s.Fixed z.key ∧ z.shape = [c, t.slab.J1, t.slab.J2, t.slab.rows] ∧ ∀ h, Boxed (b.ν h) z fun l =>
        x.layout.values (a.X x h) t.slab (Mind.chained x y) (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0)) x.tables y.chained := by
  let _ := A.judge
  have fromP {β} {m : V β} {w : All} {L Q} (h : wpg m w.2.s L fun b s => Q b (w.withO w.2.o s)) : wpg (liftO (.lift m)) w L Q :=
    hp_lift (hp_lift (hp_lift (hp_lift (hp_lift h))))
  unfold Stage.rootC.V
  refine hp_bind (hp_get (hp_bind (fromP (hp_wp (wp_require fun closed => hp_bind (fromP (hp_pure (hp_bind (hp_get (hp_bind ?_))))))))))
  replace closed : a.w.1.onU = none := by simpa using closed
  refine (UnderC.refl (x := z₀) st).serves serves_addPool fun _ o₁ s₁ L₁ k₁ _ _ => ?_
  have st₁ := k₁.till.2
  refine hp_bind (hp_lift (hp_mono (serves_layRootC (fun _ _ t _ => st₁.1.tables.map (· t.toTable.id)) _ st₁.1.sure st₁.1.b.1) ?_))
  rintro f₂ _ L₂ ⟨b, _, o₂, s₂, rfl, goes, ⟨rfl, hashed, -, -, rel₂⟩, pass⟩
  have k₂ : UnderC z₀ g r a ⟨_, L₂, a.ν⟩ := k₁.trans ⟨st₁.goes goes (fun _ _ _ => rfl) (fun t m => .inl (hashed ▸ m)) fun h D μ p v => pass h D μ p.1 v trivial,
    rfl, rfl, goes.after.registers _ (by decide), fun _ _ => .inl⟩
  refine hp_bind (hp_get ?_)
  extract_lets rest
  have start := UnderC.refl (x := z₀) k₂.till.2
  suffices ∀ w L ν, UnderC z₀ g r ⟨(a.w.1, b, a.w.2.d, a.w.2.i, o₂, s₂), L₂, a.ν⟩ ⟨w, L, ν⟩ → wpg (rest ()) w L _ by
    refine hp_ite (fun _ => hp_bind (hp_get (hp_bind (fromP (hp_pure (hp_bind ?_)))))) fun _ => this _ _ _ start
    exact start.serves serves_addSpare fun _ _ _ _ k _ _ => this _ _ _ k
  intro w₃ L₃ ν₃ k₃
  refine hp_bind (hp_pure ?_)
  set a₃ : Spot' := ⟨w₃, L₃, ν₃⟩
  obtain ⟨h₃, X₃⟩ := (k₂.trans k₃).begunFor h
  have settled : a₃.L.Settled (a₃.X x) := k₃.till.2.1.tables.map x.layout.laid
  have k₄ : UnderC z₀ g r a₃ ⟨a₃.w, a₃.L.think (Mind.chainSums x), a₃.ν⟩ := ⟨k₃.till.2.think (fun n m => (Mind.get_set_ne (by rintro rfl; simp at m)).trans
    (Mind.get_set_ne (by rintro rfl; simp at m))) (.inl ((congrFun ((Mind.get_set_ne (by decide)).trans Mind.get_set) 5).trans (Function.update_of_ne (by decide) ..))),
    rfl, rfl, (Mind.get_set_ne (by decide)).trans (Mind.get_set_ne (by decide)), fun _ _ => .inl⟩
  refine hp_bind (fromP (hp_ghost (hp_bind ?_)))
  rw [show Sheet.addChain.V sheet x.tables = Sheet.addSums.V sheet [16 * 12 / c, 12]
    (8 * 10 * 32 * c * (x.tables.map fun t => Table.places.V t.toTable * Table.rows.V t.toTable).sum) from rfl]
  refine k₄.serves (serves_addSums ?_ fun v p l _ => ?_) ?_
  · exact Mind.next_say ▸ (settled.mono k₄.till.1.grown.le).map fun y (l : List ℕ) => (x.chain.sifting c).Z x.layout y (192 / c * l[0]! + l[1]!) l[2]!
  · erw [Mind.next_say]
    have := Sifting.Z_small h₃.chain.fits h₃.chain.bits (entries_iff.2 (List.forall_mem_map.2 fun t m _ a _ b _ d _ e _ f =>
      (h₃.toWithin.obeys p m _ a _ b _ d _ e _ f).1)) (192 / c * l[0]! + l[1]!) l[2]!
    rwa [h₃.laid.2.2.1, show x.layout.tables = x.tables.map (·.slab) from rfl, List.map_map] at this
  rintro Z o₅ s₅ L₅ k₅ e₅ ⟨-, -, -, -, picks, -, shape, has⟩
  refine hp_bind (k₅.serves serves_commit fun _ o₆ s₆ L₆ k₆ e₆ _ => ?_)
  refine hp_then (P := fun f w L => L = L₆ ∧ ∃ s, w = (a₃.below o₆ s L₆).w ∧ UnderC z₀ g r a₃ (a₃.below o₆ s L₆) ∧ ∀ y ∈ f, y.Held L₆ ∧ y.Fixed s ∧
    ∃ z ∈ x.fingerprint, y.tables = z.tables ∧ ∀ l, z.Formed l False → y.Formed l False) (hp_optionMapM (fun _ => ⟨rfl, _, rfl, k₆, fun _ m => by cases m⟩) fun y e => ?_) ?_
  · subst e; generalize x.fingerprint = z at rel₂
    cases rel₂; rename_i z rel
    refine fromP (hp_of (wp_printPoint (fineP k₆.till.2.1.sure) 0 0 0 b) fun y' s ⟨gain, e, fixed, _⟩ => ⟨rfl, s, rfl,
      k₆.trans ⟨k₆.till.2.gains gain (fun _ _ _ => rfl) fun _ _ _ _ _ _ => (add_zero _).symm, rfl, rfl, rfl, fun _ _ => .inl⟩, fun _ m => ?_⟩)
    cases m
    have := (k₃.trans k₆).held rel.2
    exact ⟨by rw [e]; exact { this with room := { this.room with } }, fixed, z, rfl, by rw [e, rel.1],
      fun l f => by rw [e, rel.1]; exact { f with sized := { f.sized with } }⟩
  rintro f₇ _ _ ⟨rfl, s₇, rfl, k₇, ready⟩
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_mono (hp_chainTest rfl h.chain picks.linear (settled.mono k₇.till.1.grown.le) ?_
    (fun v D μ p card u l u' k u'' => (has.after e₆ v D μ p _ (shape ▸ .cons u (.cons u' (.cons u'' .nil)))).trans (congrFun₂ Mind.next_say ..)) k₇.till.2.1.sure) ?_)))))
  · unfold Mind.stacked
    rw [show _ = _ from (after_trans e₅ e₆).registers "stage" (by decide)]
    erw [Mind.get_set_ne (name := "next") (by decide), Mind.get_set, Function.update_self]; rfl
  rintro ⟨zs, onSums⟩ ⟨o₈, s₈⟩ L₈ ⟨u, w₈, new, named⟩
  choose ν off on using fun v => (named v (a₃.ν v)).2
  have each {P} (n : List.Forall₂ P x.tables zs) z (m : z ∈ zs) : ∃ t, P t z := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact ⟨_, n.get (n.length_eq ▸ hi) hi⟩
  have k₈ : UnderC z₀ g r _ ⟨_, L₈, ν⟩ := ⟨k₇.till.2.went w₈ (fun v key m => off v key fun n => by
      obtain ⟨z, n', rfl⟩ := List.mem_map.1 n; obtain ⟨_, _, _, le, _⟩ := each new z n'; exact m.1.not_ge le)
    fun v D μ p _ _ => congrArg _ ((named v μ).1 (List.forall₂_iff_get.2 ⟨new.length_eq, fun i n n' =>
      (p.2 _ (new.get n n').2.1 (new.get n n').2.2.2).trans ((on v).get n n')⟩)), rfl, rfl, w₈.after.registers _ (by decide), fun _ _ => .inl⟩
  have h₈ := ((k₇.trans k₈).begunFor h₃).1
  refine hp_then (hp_keepClaims (x := z₀) k₈.till.2 fun y m => by
    obtain ⟨held, fixed, z, n, e, formed⟩ := ready y m
    have := h₈.print z n; unfold Fingerprint.V.Roomy Fingerprint.V.Codes Fingerprint.V.shown at this ⊢; rw [← e] at this
    exact ⟨this.1.imp_left (formed _), k₈.held held, fixed.imp_left (.imp (w₈.after.fixed _) (.imp (w₈.after.fixed _) (w₈.after.fixed _))), this.2⟩) ?_
  rintro _ w₉ L₉ ⟨ν₉, k₉⟩
  refine hp_then (hp_mapM (fun l ls w L => ∃ ν', UnderC z₀ g r ⟨w₉, L₉, ν₉⟩ ⟨w, L, ν'⟩ ∧ List.Forall₂ (fun t l => ∃ G : SecretV, l = [G] ∧ Odd G.key ∧ w.2.s.Fixed G.key ∧
    G.shape = [t.slab.rows, t.slab.rows] ∧ ∀ v, Boxed (ν' v) G fun l => x.layout.gram (a₃.X x v) t.slab (l.getD 0 0) (l.getD 1 0)) l ls) ⟨_, .refl k₉.till.2, .nil⟩ ?_) ?_
  · rintro l t _ ls ⟨S, w⟩ L e ⟨ν', k, all⟩
    obtain ⟨h', X'⟩ := (((k₇.trans k₈).trans k₉).trans k).begunFor h₃
    rw [region_none h.toWithin.bare]
    exact hp_then (hp_ownGram k.till.2 h'.toWithin (by simp [e])) fun G _ _ ⟨_, k', new⟩ => hp_pure ⟨_, k.trans (k'.wider sub), List.rel_append
      (all.imp fun _ _ ⟨G, a, o, b, d, e⟩ => ⟨G, a, o, (k'.boxed b e).1, d, (k'.boxed b e).2⟩) (.cons ⟨G, rfl, X' ▸ new⟩ .nil)⟩
  rintro grams w L ⟨ν', k, grams⟩
  have late := ((k₇.trans k₈).trans k₉).trans k
  have all := (k₂.trans k₃).trans late
  obtain ⟨h', X'⟩ := late.begunFor h₃
  refine hp_pure ⟨ν', all, all.onU.trans closed, X₃ ▸ List.forall₂_iff_get.2 ⟨new.length_eq, fun i n n' => ?_⟩⟩
  obtain ⟨shape, odd, -, fixed⟩ := new.get n n'
  exact ((k₉.trans k).boxed fixed fun v l => by rw [shape]; exact congrFun ((on v).get n n') l).elim (⟨odd, ·, shape, ·⟩)
theorem Spot'.Within.stripped (h : a.Within g x) (last : x.plain = none) : a.Within g x.bare := by
  have plain t m := (h.tables t m).1; obtain ⟨L, sizes⟩ := bare_layout plain
  refine { h with
    laid := ⟨?_, L ▸ h.laid.2⟩, tables := List.forall_mem_map.2 fun t m => ?_, sums := L ▸ h.sums, chain := L ▸ h.chain, last := by simp [Stage.V.bare, last]
    lodged := ⟨lodged_bare h.bare (by rw [Stage.V.bare, List.map_map]; exact h.lodged.1.apart.of_append_left), h.lodged.2⟩ }
  · have := h.laid.1
    simp only [wellLaid.V, decide_eq_true_eq, List.all_eq_true] at this ⊢
    refine ⟨this.1, this.2.1, this.2.2.1, sizes ▸ this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, List.forall_mem_map.2 fun t m => ?_, ?_⟩
    · rw [(bare_rows (plain t m)).1]; exact this.2.2.2.2.2.2.1 t m
    · rw [Stage.V.bare, List.map_map]; exact this.2.2.2.2.2.2.2
  · obtain ⟨rows, -, p⟩ := bare_rows (plain t m); obtain ⟨-, lt, right⟩ := h.tables t m
    have slab : t.bare.toTable.slab = t.toTable.slab := by simp only [Table.V.slab, rows]; rfl
    refine ⟨p, lt, fun v u => ⟨slab ▸ (right v u).1, fun _ b _ d _ e _ f _ k => ?_⟩⟩
    rw [slab, rows]
    exact ⟨((right v u).2 _ b _ d _ e _ f _ k).1, fun i p q => (p.not_ge ((mul_one _).symm.trans_le q)).elim, fun _ _ => nofun, fun _ _ => nofun⟩
omit [Setting] [Unclassed] in
theorem lookup_zip {β} {l : List ℕ} {m : List β} (h : l.Nodup) (e : l.length = m.length) : List.Forall₂ (fun k v => (l.zip m).lookup k = some v) l m := by
  induction l generalizing m with
  | nil => cases m; exacts [.nil, nomatch e]
  | cons a l ih =>
    obtain _ | ⟨b, m⟩ := m; · cases e
    obtain ⟨n, h⟩ := List.nodup_cons.1 h
    exact .cons (by simp) (List.forall₂_iff_zip.2 ((List.forall₂_iff_zip.1 (ih h (by simpa using e))).imp_right fun u k v p => by
      have : k ≠ a := fun z => n (z ▸ (List.of_mem_zip p).1)
      rw [List.zip_cons_cons, List.lookup_cons, beq_false_of_ne this]; exact u p))
/-- A house and its tenants. -/
theorem hp_house (st : a.Stands g r) (h : a.Within g x) {t} (m : t ∈ x.tables) {X : House.V} (B : X.Built) (is : t.toTable = X.toTable) (housed : a.Housed σ X)
    {S : SecretV} (own : S.entry = id ∧ Odd S.key ∧ a.s.Fixed S.key)
    (sides : ∀ v, ∀ y ∈ X.tenants, a.ν v S.key [y.toTenancy.bit, y.toTenancy.other] = (σ v).val y.toTenancy.bit y.toTenancy.other) :
    hp A (liftO (.lift (House.entryConstraints.V X S))) a.w a.L fun Gs w L => ∃ ν G more, Gs = G :: more ∧ UnderC z₀ g r a ⟨w, L, ν⟩ ∧
      let Is (G : SecretV) (v : Hid → ℕ → ℕ → F) := Odd G.key ∧ w.2.s.Fixed G.key ∧ G.shape = [X.rows, X.rows] ∧ ∀ h, ν h G.key = boxed X.rows (v h)
      Is G (fun h => x.layout.gram (a.X x h) t.slab) ∧ List.Forall₂ (fun y G => Is G fun h => X.gram (σ h) x.layout (a.X x h) t.slab y) X.tenants more := by
  let _ := A.judge
  obtain ⟨_, _, f⟩ := st.1.sure.shape
  obtain ⟨laid, ok, cards, -⟩ := h.laid
  have few := few_entries laid ok m (h.tables t m).1
  have J2 : 0 < t.slab.J2 := (ok.each _ (List.mem_map_of_mem m)).2.2.2.2.2.1
  have same v card p (b : p < t.slab.J1) q (d : q < t.slab.A) lane row (e : row < t.slab.rows) : t.slab.entry (a.θ v) card p q 0 row lane =
    x.layout.part (a.X x v) t.slab card p q 0 row lane := ((ok.part_laid ⟨List.mem_map_of_mem m, b, J2, d⟩).trans (if_pos e)).symm
  have bits v (u : a.L.path v) card (k : card < c) p b q d lane e := (h.obeys u m p b 0 J2 q d card (cards ▸ k) lane e).1
  have zero v (u : a.L.path v) := (B.gathers_iff (housed.2 v u).1 (cards ▸ ok.cards_pos) (by rw [House.V.id, ← is]; exact ((h.tables t m).2.2 v u).1)).1 (housed.2 v u).2
  simp only [← is] at zero
  have rows : t.slab.rows = X.rows := congrArg Table.rows.V is
  have trace v (u : a.L.path v) : X.trace (σ v) x.layout (a.X x v) t.slab = 0 := (trace_iff B is cards few (bits v u)).2 fun _ k _ b _ d _ e _ n off =>
    (same v _ _ (is ▸ b :) _ (is ▸ d :) _ _ (rows ▸ e)).symm.trans (zero v u _ k _ (is ▸ b) _ (is ▸ d) _ e _ n fun ⟨y, p, q, lt⟩ => off ⟨y, p, q, lt.trans_le (B.reach_le p).1⟩)
  have obeys v (u : a.L.path v) y (n : y ∈ X.tenants) card (k : card < c) j1 (h1 : j1 < y.toTable.J1) i (hi : i < y.toTable.A) j2 (h2 : j2 < y.toTable.J2) lane (hl : lane < 32) :
      Obeys y.toTable.rules y.toTable.slots y.toTable.width y.toTable.zeros (X.reach y) (X.virtual (σ v) (x.layout.part (a.X x v) t.slab · · · 0 · ·) y card j1 i j2 · lane) := by
    have o := (((housed.1 y n).2.2 v u).2 j1 h1 j2 h2 i hi card k lane hl).2.congr (B.used n).2 (B.each y n).1.zeros.1 fun row lt =>
      (entry_virtual B is (housed.2 v u).1 (fun _ _ _ b _ d _ _ _ => same v _ _ b _ d _ _) n k h1 hi h2 lt hl).symm
    refine { o with unused := fun row lt le => if e : row < y.rows then o.unused row e le else ?_ }
    unfold House.V.virtual; split <;> rename_i here; swap; · exact if_neg le.not_gt
    have p := B.page_lt n h1 h2; have q := B.place_lt n hi; replace lt := lt.trans_le (B.reach_le n).2
    refine (same v _ _ (is ▸ p :) _ (is ▸ q :) _ _ (rows ▸ lt)).symm.trans (zero v u _ k _ (is ▸ p) _ (is ▸ q) _ lt _ hl fun ⟨y', n', k', lt'⟩ => e ?_)
    by_contra ne
    exact @List.Pairwise.forall _ _ _ ⟨fun _ _ h k => h k.symm⟩ B.alone _ n _ n' (by rintro rfl; exact ne lt') ⟨⟨here, _, h1, _, hi, _, h2, rfl, rfl⟩, k'⟩
  rw [grams_eq]
  refine hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_of (P := fun Gs s => ∃ G more δ, Gs = G :: more ∧ Gains a.s s δ ∧
    (G :: more).Pairwise (·.key ≠ ·.key) ∧ (∀ G' ∈ G :: more, NewGram a.s s X.rows G') ∧ more.length = X.tenants.length ∧
    ∀ v μ, a.L.path v → μ S.key = a.ν v S.key → μ G.key = boxed X.rows (x.layout.gram (a.X x v) t.slab) →
      List.Forall₂ (fun y G => μ G.key = boxed X.rows (X.gram (σ v) x.layout (a.X x v) t.slab y)) X.tenants more → δ μ = 0) ?_ ?_)))))
  · refine wp_bind (wp_coins_all fun k u o _ _ => wp_then (wp_newSecret (f.state.1.at u o)) fun G s₁ ⟨g₁, shape, whole, odd, low, high⟩ =>
      wp_then (wp_claim g₁.fine (by rw [whole]; exact ⟨fun _ _ => by simp [mul_add, sum_add_distrib], fun _ _ => by simp [mul_sum, mul_left_comm]⟩)) ?_)
    rintro _ s₂ ⟨g₂, fixed⟩
    have g₀ := g₁.at.trans g₂
    refine wp_then (wp_mapM (fun done more s => ∃ δ, Gains s₂ s δ ∧ more.Pairwise (·.key ≠ ·.key) ∧ (∀ G' ∈ more, NewGram s₂ s X.rows G') ∧ more.length = done.length ∧
      ∀ v μ, a.L.path v → μ S.key = a.ν v S.key → List.Forall₂ (fun y G => μ G.key = boxed X.rows (X.gram (σ v) x.layout (a.X x v) t.slab y)) done more →
        δ μ = k.val 0 * (done.map (X.less (σ v) x.layout (a.X x v) t.slab)).sum) ⟨0, .refl g₀.fine, .nil, nofun, rfl, by simp⟩ ?_) ?_
    · rintro done y rest more s₃ e ⟨δ, g₃, apart, new, len, val⟩
      have n : y ∈ X.tenants := by simp [e]
      refine wp_mono (wp_tenant (k.val 0) g₃.fine (fun i p => Nat.even_iff.1 (f.pending i ((g₀.trans g₃).pending ▸ p)).1) (B.each y n).1.zeros.1 own.1
        grants_true fun _ => grants_true) ?_
      rintro G' s₄ ⟨⟨⟨odd', new', fixed', shape'⟩, definite⟩, p, q, -, -, g₄⟩
      refine ⟨_, g₃.trans g₄, List.pairwise_append.2 ⟨apart, by simp, fun z i _ j e => by cases List.mem_singleton.1 j; exact new' (e ▸ (new z i).2.2.1)⟩, List.forall_mem_append.2
        ⟨fun z i => (new z i).imp_right (.imp_right (.imp_left (g₄.keeps _))), List.forall_mem_singleton.2 ⟨odd', mt (g₃.keeps _) new', fixed', shape'⟩⟩,
        by simp [len], fun v μ u side all => ?_⟩
      have old := List.forall₂_take done.length all; have one := List.forall₂_drop done.length all
      rw [List.take_left' rfl, List.take_left' len] at old; rw [List.drop_left' rfl, List.drop_left' len] at one
      replace one : μ G'.key = _ := (List.forall₂_cons.1 one).1
      have le := (B.reach_le n).2
      have ruled : X.Ruled y _ := (ruled_iff B is cards few (bits v u) n definite).2 (obeys v u y n)
      obtain ⟨z₁, z₂⟩ := weighed_iff.1 (ruled.congr (G' := (μ G'.key [·, ·])) ((B.used n).2.trans (B.reach_le n).1) (B.each y n).1.zeros.1
        fun i a j b => by rw [one]; exact boxed_at (a.trans_le le) (b.trans_le le))
      rw [Pi.add_apply, val v μ u side old, sum_eq_zero fun i n => mul_eq_zero_of_right _ (z₁ i (mem_range.1 n)),
        sum_eq_zero fun i n => mul_eq_zero_of_right _ (z₂ i (mem_range.1 n)), side, sides v y n, one,
        sum_congr rfl fun i n => boxed_at ((mem_range.1 n).trans_le le) ((mem_range.1 n).trans_le le)]
      simp [House.V.less, mul_add]
    rintro more s₃ ⟨δ, g₃, apart, new, len, val⟩
    refine wp_pure ⟨G, more, _, rfl, g₀.trans g₃, List.pairwise_cons.2 ⟨fun z i e => (new z i).2.1 (e ▸ fixed), apart⟩, List.forall_mem_cons.2
      ⟨⟨odd, fun m => m.1.not_ge low, g₃.keeps _ fixed, shape⟩, fun z i => (new z i).imp_right (.imp_left (mt (g₀.keeps _)))⟩, len, fun v μ u side one all => ?_⟩
    simp only [Pi.add_apply, SecretV.at, whole, id, pow_one, one, ← mul_sum, val v μ u side all, zero_add, ← mul_add,
      sum_congr rfl fun i (n : i ∈ range X.rows) => boxed_at (v := x.layout.gram (a.X x v) t.slab) (mem_range.1 n) (mem_range.1 n)]
    exact mul_eq_zero_of_right _ (trace v u)
  rintro _ s ⟨G, more, δ, rfl, gain, apart, new, len, val⟩
  let means (v) : List Values := boxed X.rows (x.layout.gram (a.X x v) t.slab) :: X.tenants.map fun y => boxed X.rows (X.gram (σ v) x.layout (a.X x v) t.slab y)
  let ν v key := (((G :: more).map (·.key)).zip (means v)).lookup key |>.getD (a.ν v key)
  have read v : List.Forall₂ (fun G m => ν v G.key = m) (G :: more) (means v) := by
    have := lookup_zip (List.pairwise_map.2 apart) (show ((G :: more).map (·.key)).length = (means v).length by simp [means, len])
    exact (List.forall₂_map_left_iff.1 this).imp fun _ _ e => by simp only [ν, e]; rfl
  have old v key (p : a.s.Fixed key) : ν v key = a.ν v key := by
    simp only [ν]; rw [List.lookup_eq_none_iff.2 fun q m => ?_]; · rfl
    obtain ⟨z, n, e⟩ := List.mem_map.1 (List.of_mem_zip m).1
    simpa using fun k : key = q.1 => (new z n).2.1 (e ▸ k ▸ p)
  have each v : List.Forall₂ (fun y G => ν v G.key = boxed X.rows (X.gram (σ v) x.layout (a.X x v) t.slab y)) X.tenants more :=
    (List.forall₂_map_right_iff.1 (List.forall₂_cons.1 (read v)).2).flip
  have at' {v D μ} (p : Spot'.Means ⟨(a.below a.o s a.L).w, a.L, ν⟩ v D μ) G' (n : G' ∈ G :: more) := p.2 _ (Nat.odd_iff.2 (new G' n).1) (new G' n).2.2.1
  refine ⟨ν, G, more, rfl, ⟨st.gains gain old fun v D μ p p' ok => ?_, rfl, rfl, rfl, fun _ _ => .inl⟩,
    ⟨Nat.odd_iff.2 (new G (.head _)).1, (new G (.head _)).2.2.1, (new G (.head _)).2.2.2, fun v => (List.forall₂_cons.1 (read v)).1⟩,
    List.forall₂_iff_get.2 ⟨len.symm, fun i p q => let n := new _ (.tail _ (List.get_mem more ⟨i, q⟩)); ⟨Nat.odd_iff.2 n.1, n.2.2.1, n.2.2.2, fun v => (each v).get p q⟩⟩⟩
  rw [val v μ ok.1 (p'.2 _ own.2.1 own.2.2) ((at' p G (.head _)).trans (List.forall₂_cons.1 (read v)).1)
    (List.forall₂_iff_get.2 ⟨len.symm, fun i b d => (at' p _ (.tail _ (List.get_mem more ⟨i, d⟩))).trans ((each v).get b d)⟩), add_zero]
theorem hp_housedRootC {sheet} (st : a.Stands g r) (h : a.BegunIn g σ l x) (bits : l.bits.isSome) (settled : l.owed = [] ∧ l.veiled = none) :
    TreadsIn A (Housed.rootC.V x sheet) l d a g (fun _ => r) fun y l' b g' => (∃ s, l' = { l with s, owed := l.all.map (·.toTenancy.bit) }) ∧
      b.RootedIn g' σ l' x y ∧ ∀ id z, b.w.1.Has id z → a.w.1.Has id z ∨ (∃ t ∈ x.tables, t.toTable.id = id) ∨ l.Has id := by
  let _ := A.judge
  have plain t m := (h.tables t m).1; obtain ⟨L, -⟩ := bare_layout plain
  let z₀ : Stage.V := { x with tables := x.tables ++ l.all.map (⟨·.toTable, 0⟩) }
  have ids id : (∃ t ∈ z₀.tables, t.toTable.id = id) ↔ (∃ t ∈ x.tables, t.toTable.id = id) ∨ l.Has id := by
    simp only [z₀, List.mem_append, or_and_right, exists_or, List.mem_map, exists_exists_and_eq_and]; rfl
  have fromP {β} {m : V β} {w : All} {L Q} (h : wpg m w.2.s L fun b s => Q b (w.withO w.2.o s)) : wpg (liftO (.lift m)) w L Q :=
    hp_lift (hp_lift (hp_lift (hp_lift (hp_lift h))))
  unfold TreadsIn Housed.rootC.V
  refine hp_bind (hp_lift (hp_lift (hp_mono (hp_rootBare (x := x.bare) (z₀ := z₀) st ⟨h.toWithin.stripped h.plain, fun f m => (h.print f m).imp_right fun u y n =>
    (u y n).imp_left (ids _).2⟩ (List.forall_mem_map.2 fun t m => (ids _).2 (.inl ⟨t, m, rfl⟩))) ?_)))
  rintro y w₁ L₁ ⟨ν₁, k₁, closed, chained⟩
  have X : a.X x.bare = a.X x := by unfold Spot'.X Mind.laid; rw [L]
  rw [L, X] at chained
  let owed := l.all.map (·.toTenancy.bit)
  refine hp_bind (hp_get ?_)
  rw [show List.flatMap _ l.houses = owed from (List.map_flatMap ..).symm]
  obtain ⟨_, _, f⟩ := k₁.till.2.1.sure.shape
  refine hp_bind (hp_lift (hp_lift (fromP (hp_of (wp_newSecret f.state.1) ?_))))
  rintro S s₂ ⟨gain, shape, whole, odd, low, high⟩
  let v h : Values := fun i => if InBox i S.shape then if owed.min?.get! ≤ i.getD 0 0 then (σ h).val (i.getD 0 0) (i.getD 1 0) else 0 else 0
  let a₂ : Spot' := ⟨w₁.withO w₁.2.o s₂, L₁, fun h => Function.update (ν₁ h) S.key (v h)⟩
  have k₂ : UnderC z₀ g r ⟨w₁, L₁, ν₁⟩ a₂ := ⟨k₁.till.2.gains gain (fun _ _ m => Function.update_of_ne (by rintro rfl; exact m.1.not_ge low) ..)
    fun _ _ _ _ _ _ => (add_zero _).symm, rfl, rfl, rfl, fun _ _ => .inl⟩
  have fixed : s₂.Fixed S.key := ⟨high, fun m => (f.pending _ (gain.pending ▸ m)).2.not_ge low⟩
  let l' : Lodging.V := { l with s := S, owed }
  let Is (b : Spot') (h : Hid) (G : SecretV) (n : ℕ) (v : ℕ → ℕ → F) := Odd G.key ∧ b.s.Fixed G.key ∧ G.shape = [n, n] ∧ Boxed (b.ν h) G fun i => v (i.getD 0 0) (i.getD 1 0)
  have on {b : Spot'} (k : UnderC z₀ g r a b) := h.toWithin.on k.till.1 (k.i ▸ rfl)
  have housed {b : Spot'} (k : UnderC z₀ g r a b) X (m : X ∈ l.houses) : b.Housed σ X :=
    ⟨fun y n => ((h.housed X m).1 y n).on k.till.1, fun v p => k.same ▸ (h.housed X m).2 v (k.till.1.grown.le.path p)⟩
  refine hp_bind (hp_modifyGet (hp_then (hp_mapM (fun ts ls p L => p.1 = l' ∧ p.2.1 = d ∧ ∃ ν, UnderC z₀ g r a₂ ⟨p.2.2, L, ν⟩ ∧
    ∀ h, List.Forall₂ (fun t => Grams (σ h) l x t (a.X x h) (Is ⟨p.2.2, L, ν⟩ h)) ts ls) ⟨rfl, rfl, _, .refl k₂.till.2, fun _ => .nil⟩ ?_) ?_))
  · rintro ts t _ ls ⟨_, _, u⟩ L e ⟨rfl, rfl, ν, k, all⟩
    have m : t ∈ x.tables := by simp [e]
    have till := (k₁.trans k₂).trans k; obtain ⟨within, X'⟩ := on till
    have next {u' L' ν' Gs} (k' : UnderC z₀ g r ⟨u, L, ν⟩ ⟨u', L', ν'⟩) (new : ∀ h, Grams (σ h) l x t (a.X x h) (Is ⟨u', L', ν'⟩ h) Gs) := And.intro (k.trans k')
      fun h => List.rel_append ((all h).imp fun _ _ q => q.mono (Is' := Is ⟨u', L', ν'⟩ h) fun _ _ _ b => ⟨b.1, k'.till.1.fixed _ b.2.1, b.2.2.1,
        fun i => (congrFun (k'.till.1.odd h _ b.2.1) i).trans (b.2.2.2 i)⟩) (.cons (new h) .nil)
    refine hp_bind (hp_bind (hp_get (hp_pure ?_)))
    cases found : l.houses.find? (·.toTable.id = t.toTable.id) with
    | none =>
      refine hp_bind (hp_lift (hp_lift (hp_mono (hp_ownGram k.till.2 within m) fun G u' L' ⟨ν', k', new⟩ => hp_pure ⟨rfl, rfl, ν', next
        (k'.wider fun t m => (ids _).2 (.inl ⟨t, m, rfl⟩)) fun h => ⟨G, [], rfl, ⟨new.1, new.2.1, new.2.2.1, X' ▸ new.2.2.2 h⟩, by rw [found]; rfl⟩⟩)))
    | some X =>
      obtain ⟨mem, is⟩ := h.toLodges.isHouse (of_decide_eq_true h.laid.1).2.2.2.2.2.2.2 m found
      refine hp_bind (hp_get (hp_lift (hp_lift (hp_mono (hp_house (σ := σ) (z₀ := z₀) k.till.2 within m (h.houses X mem).1 is (housed till X mem)
        ⟨whole, Nat.odd_iff.2 odd, k.till.1.fixed _ fixed⟩ fun e y n => ?_) ?_))))
      · have b : y.toTenancy.bit ∈ owed := List.mem_map_of_mem (List.mem_flatMap.2 ⟨X, mem, n⟩)
        rw [k.till.1.odd e _ fixed]; simp only [a₂, Function.update_self, v, shape]
        rw [if_pos (.cons (Nat.lt_succ_of_le (le_foldl_max b 0)) (.cons (by unfold Tenancy.other; omega) .nil))]
        exact if_pos (min_le b)
      rintro _ u' L' ⟨ν', G, more, rfl, k', new, news⟩
      have rows : t.slab.rows = X.rows := congrArg Table.rows.V is
      rw [X'] at new news
      refine ⟨rfl, rfl, ν', next k' fun h => ⟨G, more, rfl, ⟨new.1, new.2.1, rows ▸ new.2.2.1, fun i => by rw [new.2.2.1]; exact congrFun (new.2.2.2 h) i⟩, ?_⟩⟩
      rw [found]; exact news.imp fun _ _ q => ⟨q.1, q.2.1, rows ▸ q.2.2.1, fun i => by rw [q.2.2.1]; exact congrFun (q.2.2.2 h) i⟩
  rintro grams ⟨_, _, w₃⟩ L₃ ⟨rfl, rfl, ν₃, k₃, grams⟩
  have k := (k₁.trans k₂).trans k₃; obtain ⟨within, X'⟩ := on k; have o := k.till.1
  refine hp_pure ⟨ν₃, g, rfl, o, k.till.2, ⟨S, rfl⟩, ⟨⟨{ h.toLodges with apart := h.apart.imp_right fun a y m => (a y m).imp_left (·.trans_le o.count) }, within,
    ⟨k.same ▸ h.keyed.read, fun e p => k.same ▸ h.keyed.spelled e (o.grown.le.path p), fun q m => (h.keyed.low q m).trans_le o.count, fun e D μ p => ?_,
      fun e => by simp [show l'.veiled = none from settled.2] at e⟩, housed k⟩, ⟨(k₂.trans k₃).onU.trans closed, settled.2⟩, rfl, X' ▸ grams, X' ▸ ?_⟩,
    fun id z m => (k.rows id z m).imp_right (ids id).1⟩
  · have keys := (h.keyed.keys e D μ (o.means p)).keeps (μ' := μ) fun key m => ⟨o.fixed key m, rfl⟩
    have none : l'.onU = [] := by have := keys.veiled; rwa [settled.2] at this
    have own := k₃.till.1.fixed _ fixed
    refine ⟨fun e => by simp [show l.bits = .none from e] at bits, keys.b, fun _ => ⟨⟨Nat.odd_iff.2 odd, own, whole, shape⟩, fun i => ?_⟩,
      fun v m => (by rw [none] at m; cases m), by rw [show l'.veiled = .none from settled.2]; exact none⟩
    rw [p.2 _ (Nat.odd_iff.2 odd) own, k₃.till.1.odd e _ fixed]; exact congrFun (Function.update_self S.key (v e) (ν₁ e)) i
  · rw [Stage.V.bare, List.forall₂_map_left_iff] at chained
    exact List.forall₂_iff_zip.2 ((List.forall₂_iff_zip.1 chained).imp_right fun a t z m => by
      have := a m; rw [(bare_rows (plain t (List.of_mem_zip m).1)).2.1] at this
      exact ((k₂.trans k₃).boxed this.2.1 this.2.2.2).elim (⟨this.1, ·, this.2.2.1, ·⟩))
end Readable.Direct
