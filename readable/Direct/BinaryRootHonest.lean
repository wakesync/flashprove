-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of binary roots. -/
import Direct.BinaryRoot
import Direct.HonestKit
import Direct.HonestOffer
import KL.BinTail
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL hiding State
open KL.RulesKit KL.Bin Finset
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L L' L'' : Ledger} {x : BinaryRoot.V}
local notation "c" => Setting.parameters.cards
/-- The ledger alone has moved on. -/
def RootStill (o : Oracles.V) (s : State) (L L' : Ledger) : Prop := o.Sure s L' ∧ o.After s L o s L' ∧ o.Frame L o s L' ∧ o.Light s L o s L'
theorem RootStill.trans (a : RootStill o s L L') (b : RootStill o s L' L'') : RootStill o s L L'' :=
  ⟨b.1, after_trans a.2.1 b.2.1, frame_trans a.2.1 b.2.1 a.2.2.1 b.2.2.1, light_trans a.2.2.2 b.2.2.2⟩
def Ledger.KnowsRoot (L : Ledger) (x : BinaryRoot.V) : Prop := ∃ w ∈ L.words x.oracle.id,
  (x.oracle.id ≠ indexWord ∧ x.oracle.n = w.n ∧ x.oracle.rows = w.rows) ∧ (w.rows = 64 ∧ w.narrow ∧ w.length = c * x.length ∧ w.uniform = (0, 0)) ∧
  L.mind.rows x.oracle.id = w.value ∧ L.Settled w.value ∧
  ∀ h, L.path h → ∀ j < x.points.shape[0]!, ∀ r < 64, x.answers [64 * j + r] = rowE (w.value h) w.length r (ext x.points.entry [j])
theorem Ledger.KnowsRoot.grown (k : L.KnowsRoot x) (g : L.Grown L') :
    L'.KnowsRoot x ∧ ∀ h, L'.mind.elements h x.oracle.id = L.mind.elements h x.oracle.id := by
  obtain ⟨w, m, a, b, rows, settled, said⟩ := k
  have e := g.old _ (.inl (Option.isSome_of_mem m))
  exact ⟨⟨w, g.le.words _ _ m, a, b, e.trans rows, settled.mono g.le, fun h p => said h (g.le.path p)⟩, fun h => by unfold Mind.elements; rw [e]⟩
theorem Ledger.KnowsRoot.settled (k : L.KnowsRoot x) : L.Settled (L.mind.elements · x.oracle.id) := fun h h' e => by
  obtain ⟨w, -, -, -, rows, settled, -⟩ := k
  unfold Mind.elements; simp only [rows, settled h h' e]
theorem word_low {a : E} (h : a ∈ Ef.ofBHom.range) : Bin.word ((a.c0.toNat : ℕ) : F).val = a := by
  obtain ⟨b, rfl⟩ := h
  rw [val_word]; exact congrArg Ef.ofB (by simp [HashCore.Bf.ofNat, HashCore.Bf.toNat]; rfl)
theorem spell_low_word (f : ℕ → F) : Ef.ofB (spell 64 f).c0 = spell 64 f := by
  obtain ⟨b, e⟩ : spell 64 f ∈ Ef.ofBHom.range := Subring.sum_mem _ fun j m => Subring.mul_mem _ (intCast_mem _ _) <| by
    rw [unitE, Nat.div_eq_of_lt (mem_range.1 m), pow_zero, one_mul]; exact Subring.pow_mem _ (RingHom.mem_range_self ..) _
  rw [← e]; rfl
theorem root_answers {w : Rows} {h z j r} (narrow : w.narrow) (rows : w.rows = 64) (skip : w.skip = 0) (hj : j < w.points) (hr : r < 64) :
    ext (w.answers h z) [64 * j + r] = rowE (w.value h) w.length r (ext z [j]) := by
  rw [Rows.answers, if_pos narrow, rows, if_neg (by decide), skip, ← List.singleton_append, ext_store (.cons (by omega) .nil), if_neg (by decide), List.headD_cons,
    show (64 * j + r) / 64 = j by omega, show (64 * j + r) % 64 = r by omega]; rfl

theorem hp_commitRoot {tables lengths} (sure : o.Sure s L) (nodup : tables.Nodup) (bits : ∀ t ∈ tables, L.Settled (L.mind.get "table" t.id))
    (rows : ∀ j, L.Settled (L.mind.operand j 0)) : hp A (commitRoot.V tables lengths) s L fun x s' L' => s' = s.at none false ∧ RootStill o s L L' ∧
      x.tables = tables ∧ x.folded = [] ∧ (∃ tails, x.toRootLayout.Fits tails tables lengths) ∧ L'.KnowsRoot x ∧ ∀ h, ∀ card < c,
      (∀ t ∈ tables, ∀ j1 < t.J1, ∀ a < t.A, ∀ k < t.J2 * t.rows / 2, x.wordsIn (L'.mind.elements h x.oracle.id) t card j1 a k = L.mind.tableWord h t card j1 a k) ∧
      ∀ j q n, x.toRootLayout.islands[j]? = some q → lengths[j]? = some n → ∀ i < n,
        rowIn (L'.mind.elements h x.oracle.id) q card i = ext (L.mind.operand j 0 h) [card, i] := by
  let _ := A.judge
  refine hp_bind (hp_wp (wp_choice fun l => ?_))
  rcases l with _ | ⟨n, _ | ⟨t, _ | ⟨m, _ | _⟩⟩⟩ <;> try exact hp_wp wp_fail
  refine hp_bind (hp_pure (hp_bind (hp_pure (hp_bind (hp_wp (wp_require fun h => hp_bind (hp_ghost ?_)))))))
  obtain ⟨-, layout, narrow, -, -, four, -⟩ := of_decide_eq_true h
  have fits := RootLayout.Fits.of layout
  have lays := fits.lays (layOut_blocks ..) narrow nodup
  clear h layout
  generalize roundUp .. = tails at fits lays ⊢
  generalize layOut tails _ tables lengths = Y at fits lays ⊢
  let q := (Y, tails, tables, lengths)
  have one : RootStill o s L (L.think (·.rootRows q)) := sure_keeps sure fun _ ne _ => Mind.get_set_ne ne
  refine hp_bind (hp_commit sure.calm.going fun y hy _ new => ?_)
  set w := Ledger.oracle (L.think (·.rootRows q)) ⟨c * Y.length, c * tails, 0, m, (0, 0)⟩ y.id n 64 true
  have load (h l) : w.load h l = ((L.mind.rootMessage h q (l[0]! % c) (64 * (l[0]! / c) + l[1]!)).toNat : ℕ) := by
    simp only [w, Ledger.oracle, narrowed, Ledger.think, Mind.rootRows, Mind.next_say, val_word, if_true]
    exact congrArg _ (Nat.mod_eq_of_lt (HashCore.Bf.v_lt _))
  have settled : L.Settled w.load := fun h h' e => funext fun l => by
    rw [load, load, show L.mind.rootMessage h q _ = L.mind.rootMessage h' q _ from congrArg₂ (Offer.pick · _) e.leaves (funext fun N => ?_)]
    simp +contextual only [RootLayout.Lays, Mind.tableWord, rows _ h h' e, fun t m => bits t m h h' e, q]
  have two := one.trans (sure_keep (w := w) one.1 new (settled.mono (Ledger.le_think _)).but)
  have mem : w ∈ ((L.think (·.rootRows q)).keep w).words y.id := Function.update_self ..
  refine hp_bind (hp_wp (wp_toss (hp_bind (hp_wp (wp_bind (wp_strings_all fun _ _ => wp_made fun z shape _ _ _ => ?_))))))
  refine hp_bind (hp_bind (hp_answers two.1.calm.going mem ⟨rfl, rfl⟩ (fun r => .inr r.zero_le) fun a _ => hp_some fun g p => hp_pure (hp_pure ?_)))
  have three := two.trans (sure_said two.1 ⟨g, p⟩)
  have held := (three.1.rows _ _ mem).1
  refine ⟨rfl, three, rfl, rfl, ⟨_, fits⟩, ⟨w, mem, ⟨fun e => absurd (e ▸ new.1) (by decide), congrArg (·.n) hy, congrArg (·.rows) hy⟩, ⟨rfl, rfl, rfl, rfl⟩, held,
    .rows mem (settled.mono three.2.1.le) (by decide : 0 < 64), fun h p j hj r hr => ?_⟩, fun h card hc => ?_⟩
  · replace hj : j < m := by simp [shape, Made.shape] at hj; omega
    exact (congrArg (ext · _) p.2.symm).trans (root_answers rfl rfl rfl hj hr)
  obtain ⟨u, v⟩ := Offer.pick_spec (σ := h.leaves) (view := fun N l => (N l.head!).toNat) (lays (L.mind.tableWord h · card · · · |>.c0) fun j i => ext (L.mind.operand j 0 h) [card, i])
    (fun a => Mind.elements _ h y.id card (a / 64) (a % 64)) fun a low high => by
      have e : c * tails ≤ c * (a / 64) := Nat.mul_le_mul_left _ (by omega)
      have e' : c * (a / 64 + 1) ≤ c * Y.length := Nat.mul_le_mul_left _ (by omega)
      rw [Mind.elements, held, Rows.value, clip, if_pos (.cons (show _ ≤ c * Y.length - 1 by rw [mul_add] at e'; omega) (.cons (show _ ≤ 63 by omega) .nil)),
        if_neg fun u => absurd u.1 (show ¬ c * (a / 64) + card < c * tails by omega), load]
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hc,
        add_zero, Nat.div_add_mod]
      exact word_low (a := .ofB _) ⟨_, rfl⟩
  exact ⟨fun t m j1 a b d k e => (u t m j1 a b d k e).trans (spell_low_word _), fun j q n a b => v ((q, n), j)
    (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_zip_eq_some.2 ⟨a, b⟩))⟩

theorem hp_openRoot {terms} (sure : o.Sure s L) (knows : L.KnowsRoot x) (ok : Weighed x terms) {fold : OutcomeE.V} (six : fold.point.length = 6) :
    hp A (openRoot.V x terms fold) s L fun y s' L' => s' = s.at none false ∧ RootStill o s L L' ∧ RowLinear x.length y.2 ∧ ∀ h, L'.path h →
      let g card i := Lines.fold fold.point (L.mind.elements h x.oracle.id card i) 0
      y.1 + rowValue (x.length, y.2) g = fold.factor * ∑ card ∈ range c, ∑ i ∈ range x.length, Lines.fold fold.point (x.weight terms card i) 0 * g card i := by
  let _ := A.judge
  obtain ⟨w, mem, ⟨own, fit⟩, ⟨rows, narrow, len, whole⟩, held, -, said⟩ := knows
  have coins {name n s Q} (h : ∀ k, Q k s) : wp (coinsE.V name n) s Q := wp_bind (wp_strings_all fun _ _ => wp_bind (wp_made fun _ _ _ _ _ => wp_pure (h _)))
  simp only [openRoot.V, workForPositions.V, pure_bind]
  generalize 2 ^ (x.oracle.n / x.opened).log2 = cell
  refine hp_bind (hp_wp (wp_bind (wp_require fun _ => wp_work fun _ _ => hp_bind (hp_wp (wp_strings_all fun u _ => hp_bind (hp_wp (wp_made fun M shape hM _ cells => ?_)))))))
  refine hp_bind (hp_query sure.calm.going own mem fit (fun r => .inr (whole ▸ r.zero_le)) fun t y ht _ => hp_some fun g p => hp_wp ?_)
  refine wp_bind (wp_toss (wp_bind (coins fun eta => wp_bind (coins fun eta' => wp_pure ⟨rfl, sure_said sure ⟨g, p⟩, by dsimp only; exact (ok.folded six _).linear, fun h p => ?_⟩))))
  let g card i := Lines.fold fold.point (L.mind.elements h x.oracle.id card i) 0
  have pos := (of_decide_eq_true cells).1
  obtain rfl : t = x.opened := by simp [shape, placing, Made.shape] at ht; omega
  have row (f : ℕ → E) (v) (e : ∀ r < 64, f r = rowE (w.value h) w.length r v) : Lines.fold fold.point f 0 - enc (interleaved g) (c * x.length) v = 0 := by
    rw [Lines.fold_congr _ (rows := 1) (by rwa [six]) 0 one_pos, sub_eq_zero, len]
    refine (fold_enc ..).trans (enc_congr (fun j _ => ?_) v)
    simp only [interleaved, g]; unfold Mind.elements; rw [held, Nat.div_add_mod]
  have hy := p.2
  rw [show M.entry = (Made.cells _ _ cell).val _ u from hM] at hy ⊢
  refine (ok.opening six cells u eta eta' (ext x.points.entry [·]) (wordsOf y.entry [·, ·]) (fun j r => x.answers [64 * j + r]) g).trans ?_
  rw [sum_eq_zero (s := range x.opened) fun q m => ?_, sum_eq_zero (s := range x.points.shape[0]!) fun j m => by
    rw [row _ _ (said h p.1 j (mem_range.1 m)), mul_zero], add_zero, add_zero]
  rw [mem_range] at m
  rw [row _ _ fun r hr => ?_, mul_zero]
  have := cellPlace_lt cells u m
  rw [← hy]; dsimp only
  rw [wordsOf, V.columns, clip, if_pos (by simp; omega), List.headD_cons, placeOf_cells cells m, Rows.word, if_pos narrow, lowOf, clip, if_pos (by simp; omega), if_neg (by omega)]
  obtain ⟨b, e⟩ := point_word (cellPlace x.oracle.n cell u q)
  rw [List.headD_cons, e]
  refine word_low ?_; unfold rowE enc
  refine Subring.sum_mem _ fun j _ => Subring.mul_mem _ ?_ ?_
  exacts [⟨_, rfl⟩, (basis_word j b).imp fun _ => Eq.symm]
end Readable.Direct
