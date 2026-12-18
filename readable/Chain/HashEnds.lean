-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The roots of the ends. -/
import Chain.Waiting
import Prover.Ends
import Protocol.Chain.Run
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open KL hiding State Ghost Mind Hid
open Direct Stand List
twin hashEnds
variable [Setting] [Unclassed] [Far] {G : Third.V} {f : Floats.V} {d : Descent.V} {n : ℕ} {x : Tiling} {values : Tabs Direct.F → Chain.Spot → Gf}
def Lot.Has (lot : Lot) (y : Table.V) : Prop := 32 ∣ units * lot.pages * page ∧ ∃ id, y = pairsTable id "Y" (units * lot.pages * page / 32)
theorem wp_hashEnds {γ : Ghost} {w r} (fine : γ.Fine w) (rows : γ.Rowed n w) (le : n ≤ w.2.s.count) :
    wp (hashEnds.V x values) (G, f, d, w) fun Y p => ∃ γ' w' pieces, p = ({ G with pieces }, f, d, w') ∧ γ.Grows n w γ' w' ∧ γ'.Fine w' ∧
      Forall₂ Lot.Has x.lots Y ∧ (∀ y ∈ Y, γ'.Roots w' y) ∧ (γ'.Holds w' r → γ.Holds w r) := by
  let I (all waiting : List Table.V) (m : ℕ) (p : Third.V × Floats.V × Descent.V × All) := ∃ γ' w' pieces, p = ({ G with pieces }, f, d, w') ∧ γ.Grows n w γ' w' ∧
    γ'.Fine w' ∧ (γ'.base ≼ m ∧ n ≤ m ∧ m ≤ w'.2.s.count) ∧ (∀ y ∈ all, γ'.Roots w' y ∨ y ∈ waiting) ∧ (γ'.Holds w' r → γ.Holds w r) ∧
    (waiting.map (·.id)).Nodup ∧ ∀ t ∈ waiting, t.coded = [] ∧ n ≤ t.id ∧ t.id < m ∧ γ'.base ∌ t.id
  have root {all waiting m p} (h : I all waiting m p) : wp (waitingRoot.V [] waiting) p fun _ q => I all [] m q ∧ p.2.2.2.2.s.count ≤ q.2.2.2.2.s.count := by
    obtain ⟨_, _, _, rfl, k, u, b, old, back, apart, new⟩ := h
    exact wp_mono (wp_waitingRoot u (k.rowed rows) apart fun t m => let ⟨p, q, v, z⟩ := new t m; ⟨p, q, v.trans_le b.2.2, z⟩)
      fun _ _ ⟨_, _, e, k', u', roots, base, back'⟩ => ⟨⟨_, _, _, e, k.trans k', u', ⟨base ▸ fun _ m => m.elim (b.1 _) fun m => let ⟨t, u, e⟩ := mem_map.1 m; e ▸ (new t u).2.2.1, b.2.1,
        b.2.2.trans k'.low.count⟩, fun y m => .inl ((old y m).elim k'.roots (roots y)), back ∘ back', .nil, nofun⟩, e ▸ k'.low.count⟩
  have add {all waiting m p id A} (h : I all waiting m p) (a : m ≤ id) (b : id < p.2.2.2.2.s.count) :
      I (all ++ [pairsTable id "Y" A]) (waiting ++ [pairsTable id "Y" A]) (id + 1) p := by
    obtain ⟨_, _, _, rfl, k, u, z, old, back, apart, new⟩ := h
    refine ⟨_, _, _, rfl, k, u, ⟨z.1.trans (by omega), by omega, b⟩, forall_mem_append.2 ⟨fun y m => (old y m).imp_right (mem_append_left _), by simp⟩, back,
      ?_, forall_mem_append.2 ⟨fun t m => let ⟨p, q, v, z⟩ := new t m; ⟨p, q, by omega, z⟩, forall_mem_singleton.2 ⟨rfl, z.2.1.trans a, id.lt_succ_self, z.1.lacks a⟩⟩⟩
    simpa [nodup_append, apart] using! fun t m => ((new t m).2.2.1.trans_le a).ne
  delta hashEnds.V
  refine wp_bind (wp_forIn (fun l b p => Forall₂ Lot.Has l b.1 ∧ ∃ m, I b.1 b.2 m p)
    ⟨.nil, _, _, _, _, rfl, .refl, fine, ⟨fine.base, le, le_rfl⟩, nofun, id, .nil, nofun⟩ ?_ fun _ _ ⟨a, _, h⟩ => wp_then (root h)
      fun _ _ ⟨⟨_, _, _, e, k, u, _, old, back, _⟩, _⟩ => wp_pure ⟨_, _, _, e, k, u, a, fun y m => (old y m).resolve_right nofun, back⟩)
  rintro l lot _ ⟨all, waiting⟩ _ - ⟨a, m, γ', w', ps, rfl, k, u, b, old, back, rest⟩
  wp_step
  refine wp_piece fun id lt dvd => ?_
  have s := add_zero r ▸ u.gains (u.low.o.state.1.more (lt.trans id.le_succ)) r
  have h : I all waiting m (_, f, d, _) := ⟨_, _, ps, rfl, k.trans (s.later.grows fun _ _ => .inl), s.fine, ⟨b.1, b.2.1, b.2.2.trans s.later.low.count⟩,
    old, fun z => back (s.holds z).1, rest⟩
  replace a := rel_append a (.cons ⟨dvd, id, rfl⟩ .nil)
  wp_steps
  exact wp_ite (fun _ => wp_then (root h) fun _ _ g => wp_pure ⟨a, _, add g.1 (b.2.2.trans lt) g.2⟩) fun _ => wp_pure ⟨a, _, add h (b.2.2.trans lt) id.lt_succ_self⟩

attribute [-instance] Readable.Direct.decoded
variable {X : Aim} {a : Spot'} {g : Aside} {r : Hid → Direct.F}
/-- The piece has the lot's values. -/
def Lot.Lies (lot : Lot) (y : Table.V) (θ : Tabs Direct.F) (W : Chain.Spot → Gf) : Prop := ∀ card < cardCount, ∀ unit < units, ∀ i < lot.pages, ∀ p < page,
  (Table.asHashed.V y).pair θ card (page * (lot.pages * unit + i) + p) = lot.of W card unit i p
def Lot.bits (lot : Lot) (y : Table.V) (W : Chain.Spot → Gf) : Values :=
  pieceBits y fun card p => lot.of W card (p / page / lot.pages) (p / page % lot.pages) (p % page)
theorem Lot.Has.lies {lot : Lot} {y θ W} (h : lot.Has y) (e : θ y.id = lot.bits y W) : lot.Lies y θ W := fun card hc unit u i v p z => by
  obtain ⟨dvd, id, rfl⟩ := h
  rw [pair_piece (id := id) e hc (by rw [Nat.mul_div_cancel' dvd]; exact digits_lt (digits_lt u v) z)]; simp [two_digits z, two_digits v]
attribute [local irreducible] waitingRoot.V
theorem hp_hashEnds (st : a.Stands g r) (le : n ≤ a.s.count) (rows : a.w.1.Open (· < a.s.count))
    (reads : ∀ θ θ' : Tabs Direct.F, (∀ i < a.s.count, θ' i = θ i) → values θ' = values θ) :
    hp X (hashEnds.V x values) (G, f, d, a.w) a.L fun Y p L => ∃ g' w pieces, let b : Spot' := ⟨w, L, a.ν⟩
      p = ({ G with pieces }, f, d, w) ∧ a.On g b { g' with base := g.base } ∧ a.Grows n g b g' ∧ b.Stands g' r ∧ w.1 = a.w.1 ∧
      Forall₂ (fun lot y => lot.Has y ∧ b.Roots g' y ∧ ∀ h, b.θ h y.id = lot.bits y (values (a.θ h))) x.lots Y := by
  let _ := X.judge
  let R (b : Spot') (g') (waiting : List Table.V) (lot : Lot) (y : Table.V) := lot.Has y ∧ (b.Roots g' y ∨ y ∈ waiting) ∧ ∀ h, b.θ h y.id = lot.bits y (values (a.θ h))
  let I (l all) (waiting more : List Table.V) (p : Third.V × Floats.V × Descent.V × All) (L) := ∃ g' w pieces, let b : Spot' := ⟨w, L, a.ν⟩
    p = ({ G with pieces }, f, d, w) ∧ a.On g b { g' with base := g.base } ∧ a.Grows n g b g' ∧ b.Stands g' r ∧ w.1 = a.w.1 ∧
    Forall₂ (R b g' (waiting ++ more)) l all ∧ ∀ t ∈ waiting ++ more, t.coded = [] ∧ n ≤ t.id ∧ b.Right t
  have lies {b b' : Spot'} {g₁ g₂ g' waiting lot y} (k : b.On g₁ b' g₂) (u : R b g' waiting lot y) (v : ∀ t ∈ waiting, t.coded = [] ∧ n ≤ t.id ∧ b.Right t) h :=
    (k.tables _ (u.2.1.elim (·.2.1) (v y · |>.2.2)).2.1 h).trans (u.2.2 h)
  have root {l all waiting more p L} (h : I l all waiting more p L) : hp X (waitingRoot.V [] waiting) p L fun _ => I l all more [] := by
    obtain ⟨_, _, _, rfl, on, k, u, e, old, new⟩ := h
    refine hp_mono (hp_waitingRoot (tables := []) u (le.trans on.count) fun t m => new t (mem_append_left _ m)) ?_
    rintro _ _ _ ⟨_, _, rfl, on', -, k', u', e', roots⟩
    exact ⟨_, _, _, rfl, by exact on.trans { on' with base := rfl }, k.trans k', u', e'.trans e, old.imp fun _ y v => ⟨v.1, v.2.1.elim (.inl ∘ k'.roots)
      fun m => (mem_append.1 m).imp (roots y) (mem_append_left _), lies on' v new⟩,
      fun t m => (new t (mem_append_right _ (append_nil more ▸ m))).imp_right (.imp_right (·.on on'))⟩
  delta hashEnds.V
  refine hp_bind (hp_forIn (fun l b => I l b.1 b.2 []) ⟨g, _, _, rfl, st.till.1, .refl st.1 le, st, rfl, .nil, nofun⟩ ?_ fun _ _ _ h => hp_then (root h)
    fun _ _ _ ⟨_, _, _, e, on, k, u, v, old, _⟩ => hp_pure ⟨_, _, _, e, on, k, u, v, old.imp fun _ _ => .imp_right (.imp_left (·.resolve_right nofun))⟩)
  rintro l lot _ ⟨all, waiting⟩ _ L - ⟨g', w, ps, rfl, on, k, u, e, old, new⟩
  hp_step
  refine hp_wp (wp_piece fun id lt dvd => ?_)
  obtain ⟨⟨on', u'⟩, right, -⟩ := u.piece (name := "Y") (A := units * lot.pages * page / 32) ((fineP u.1.sure).more (lt.trans id.le_succ)) ⟨lt, id.lt_succ_self⟩
    (fun i y m => (rows i y (e ▸ m)).trans_le on.count) (u.1.tables.map fun θ card p => lot.of (values θ) card (p / page / lot.pages) (p / page % lot.pages) (p % page))
  rw [append_nil] at old new
  have h : I (l ++ [lot]) (all ++ [_]) waiting [_] (_, f, d, _) _ := ⟨_, _, ps, rfl, on.trans { on' with base := rfl },
    k.trans (on'.grows u.1 (le.trans on.count) .refl rfl fun _ _ => .inl), u', e, rel_append (old.imp fun _ _ v => ⟨v.1, v.2.1.imp
      (fun z => ⟨z.1, z.2.1.on on', z.2.2⟩) (mem_append_left _), lies on' v new⟩) (.cons ⟨⟨dvd, id, rfl⟩, by simp, fun h =>
        (piece_table ..).trans (congrArg (lot.bits _) (reads _ _ (on.tables · · h)))⟩ .nil),
    forall_mem_append.2 ⟨fun t m => (new t m).imp_right (.imp_right (·.on on')), forall_mem_singleton.2 ⟨rfl, (le.trans on.count).trans lt, right⟩⟩⟩
  hp_step
  exact hp_ite (fun _ => hp_then (root h) fun _ _ _ z => hp_pure z) fun _ => hp_pure (by simpa only [I, append_nil] using! h)
end Readable.Chain
