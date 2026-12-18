-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The pool, and roots whose pieces wait. -/
import Chain.NewPiece
import Floats.StageTwins
import Third.Last
import Third.HonestMove
import Floats.Leafy
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open KL hiding State Ghost Mind Hid
open Finset Direct Stand
twin beginThird waitingRoot
variable [Setting] [Unclassed] {G : Third.V} {f : Floats.V} {d : Descent.V} {tables pieces : List Table.V} {n masks work id A : ℕ} {name : String}
local notation "c" => Setting.parameters.cards
abbrev Third.V.with (G : Third.V) (pieces : List Table.V) : Third.V := { G with pieces := G.pieces ++ pieces }
structure Third.V.New (G : Third.V) (masks : ℕ) (s s' : State) : Prop where
  (gains : Gains s s' 0) (pooled : G.Pooled) (blank : G.parked = (0, 0) ∧ G.used = 0 ∧ G.masks = masks)
  (id : s.count ≤ G.poolTable.id ∧ G.poolTable.id < s'.count) (small : masks ≤ 2 ^ 18 ∧ G.poolTable.id < 2 ^ 24)
theorem Third.V.New.fine {s s'} (h : G.New masks s s') : G.Fine ∧ ∀ ρ, G.worth ρ = 0 := by
  simpa [Fine, worth, h.blank.1] using show Thd.Lin (0 : Thd.Values → Gf) from Thd.Lin.zero
theorem wp_begin [Judge] {s : State} {L Q} (fine : s.Fine) (h : ∀ G s', G.New masks s s' → wpg (V.ghost (·.piece G.poolTable fun h card p =>
    h.pair (lateKey G.poolTable.id (32 * G.poolTable.A * card + p)))) s' L fun _ => Q G) : wpg (beginThird.V masks work) s L Q := by
  delta beginThird.V
  refine hp_bind (hp_of (wp_newSecret fine) fun x s₁ ⟨g, _, _, _, low, high⟩ => hp_bind (hp_pure (hp_bind (hp_wp (wp_piece fun id le dvd =>
    hp_bind (hp_pure (hp_bind (hp_wp (wp_require fun u => hp_then (h ⟨_, _, _, _, _, _, _⟩ _ ?_) fun _ _ _ => hp_pure)))))))))
  obtain ⟨u, v⟩ := of_decide_eq_true u
  exact ⟨g.then (g.fine.more (by omega)), ⟨_, _, rfl, by rw [Nat.mul_div_cancel' dvd, Nat.mul_div_cancel' u]⟩, ⟨rfl, rfl, rfl⟩,
    ⟨show _ ≤ id by omega, id.lt_succ_self⟩, v⟩
theorem wp_beginThird {s : State} (fine : s.Fine) : wp (beginThird.V masks work) s (·.New masks s) :=
  wp_wpg fun _ => wp_begin fine fun _ _ u => hp_wp (wp_ghost ⟨rfl, u⟩)
theorem wp_waitingRoot {γ : Ghost} {w r} (fine : γ.Fine w) (rows : γ.Rowed n w) (apart : ((tables ++ pieces).map (·.id)).Nodup)
    (new : ∀ t ∈ tables ++ pieces, t.coded = [] ∧ n ≤ t.id ∧ t.id < w.2.s.count ∧ γ.base ∌ t.id) :
    wp (waitingRoot.V tables pieces) (G, f, d, w) fun _ p => ∃ γ' w', p = (G.with pieces, f, d, w') ∧ γ.Grows n w γ' w' ∧ γ'.Fine w' ∧
      (∀ t ∈ tables ++ pieces, γ'.Roots w' t) ∧ γ'.base = γ.base ∪ {i | i ∈ (tables ++ pieces).map (·.id)} ∧ (γ'.Holds w' r → γ.Holds w r) :=
  wp_bind (wp_lift (wp_lift (wp_lift (wp_mono (wp_hashNew fine rows apart new) fun _ _ ⟨_, a, b, _, e⟩ => wp_modifyGet ⟨_, _, rfl, a, b, e⟩))))

attribute [-instance] Readable.Direct.decoded
variable {X : Aim} {a : Spot'} {g : Aside} {r : Hid → Direct.F}
theorem hp_waitingRoot (st : a.Stands g r) (le : n ≤ a.s.count) (new : ∀ t ∈ tables ++ pieces, t.coded = [] ∧ n ≤ t.id ∧ a.Right t) :
    hp X (waitingRoot.V tables pieces) (G, f, d, a.w) a.L fun _ p L => ∃ Ω w, let b : Spot' := ⟨w, L, a.ν⟩
      let g' : Aside := { g with Ω, base := g.base ∪ {i | i ∈ (tables ++ pieces).map (·.id)} }
      p = (G.with pieces, f, d, w) ∧ a.On g b { g with Ω } ∧ a.o.After a.s a.L b.o b.s L ∧ a.Grows n g b g' ∧ b.Stands g' r ∧ w.1 = a.w.1 ∧
      ∀ t ∈ tables ++ pieces, b.Roots g' t := let _ := X.judge
  hp_bind (hp_lift (hp_lift (hp_lift (hp_mono (st.hashNew le new) fun _ _ _ ⟨_, e⟩ => hp_modifyGet ⟨_, _, rfl, e⟩))))
theorem hp_beginThird (st : a.Stands g r) (rows : a.w.1.Open (· < a.s.count)) : hp X (beginThird.V masks work) a.s a.L fun G s L =>
    let b := a.below a.o s L; G.New masks a.s s ∧ a.Till g b g r ∧ b.Right G.poolTable ∧ (a.L.SpentUnder a.s.count → G.Stocked L) ∧
      ∀ h, G.ρ (b.θ h) = G.pairs h := by
  let _ := X.judge
  refine wp_begin (fineP st.1.sure) fun G s u => hp_ghost ?_
  obtain ⟨id, A, e, m⟩ := u.pooled; have new := u.id; have small := u.small; rw [← u.blank.2.2] at small
  unfold Third.V.ρ Third.V.pairs Third.V.Stocked Third.V.first; rw [e] at new small ⊢
  obtain ⟨k, right, is⟩ := st.piece (v := fun h card p => h.pair (lateKey id (32 * A * card + p))) u.gains new rows fun h h' s => by
    simp only [Hid.pair, Hid.long, Hid.wide, s.longs]
  refine ⟨u, k, right, fun z => ⟨by unfold lateKey; omega, fun _ _ _ p => by have := z _ p; unfold lateKey at this; omega⟩,
    fun h => funext fun l => ?_⟩
  by_cases p : InBox l [G.masks]; swap; · exact (if_neg p).trans (if_neg p).symm
  obtain _ | @⟨i, _, _, _, lt, ⟨⟩⟩ := p
  have : (Table.asHashed.V (pairsTable id "pool" A)).pairs = 32 * A := by simp [hashed_piece, Hashed.pairs, Hashed.slices]
  rw [Hashed.pool, if_pos (.cons lt .nil), if_pos (.cons lt .nil), this]; rw [m, mul_comm] at lt
  exact (is h _ (Nat.div_lt_of_lt_mul lt) _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_right lt.pos))).trans (congrArg (h.pair <| lateKey id ·) (Nat.div_add_mod ..))
end Readable.Chain
