-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Weights on a sheet, and the bits of whole numbers, for the honest prover. -/
import Direct.HonestRoom
import Direct.SheetBits
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL Finset
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {sheet : Sheet} {x : SecretV} {v : Hid → Values} {y : SheetState.V}
local notation "c" => cardCount
/-- Words.claim, Words.close, Kept.claim and Kept.close follow from their Exact lemmas by this. -/
theorem Exact.serves {β} {m : StateT Oracles.V V β} {taken : [Decoding] → _} {left : [Decoding] → _} {facts} (h : ∀ [Judge], Exact m o s @taken @left facts)
    (same : ∀ b o' s', facts b o' s' → o' = { o with words := o'.words, rowClaims := o'.rowClaims, closing := o'.closing } ∧ s'.pending = s.pending) :
    Serves A m o s L (fun _ => taken) (fun b _ => left b) fun b o' s' L' => L' = L ∧ o.Light s L o' s' L' ∧ facts b o' s' :=
  serves_of fun sure => Exact.hp h sure fun b o' s' u step => by
    obtain ⟨e, pending⟩ := same b o' s' u; obtain ⟨D, μ, f⟩ := sure.shape
    generalize o'.words = w at e; generalize o'.rowClaims = r at e; generalize o'.closing = k at e; subst e
    have fixed k a := ((step μ f).1.keeps k a).1
    obtain ⟨a, b, d, e⟩ := sure_state sure (fun _ g => (stable g (step _ g).2.1.state.1 pending (count_le g fixed) fun _ _ _ => rfl).1) fixed
      fun _ a m => ⟨a, pending ▸ m.2⟩
    exact ⟨⟨{ a with fine := fun _ _ _ p => ⟨(step _ (sure.fine _ _ _ p).1).2.1, { (a.fine _ _ _ p).2 with }⟩ },
      { b with allows := fun _ _ _ p => ⟨p, (step _ (sure.fine _ _ _ p).1).1⟩ }, d, fun _ _ _ p _ r => ((step _ (sure.fine _ _ _ p).1).2.2 r).2⟩, rfl, e, u⟩
/-- The sheet's masks are given up, and its entries are settled. -/
theorem hp_weights (h : o.Sure s L) : let y := o.sheets[sheet.number]!
    hp A (Sheet.weights.V sheet) (o, s) L fun W p L' => y ∈ o.sheets[sheet.number]? ∧ L' = L.bar (Ledger.under y.keys) ∧ p.1.Sure p.2 L' ∧ o.After s L p.1 p.2 L' ∧
      (y.held ≤ o.bounds sheet.number → o.Frame L p.1 p.2 L') ∧ p.2.pending = s.pending ∧ W.shape = [c, y.size] ∧ s.Fixed y.all.key ∧
      L'.Settled (L.mind.secret y.all.key) ∧ (!y.last → L'.Known y.oracle) ∧
      p.1 = { o with sheets := o.sheets.modify sheet.number ({ · with dealt := [] }), pool := o.pool.filter (·.sheet.number ≠ sheet.number)
                     spare := o.spare.filter (·.sheet.number ≠ sheet.number) } ∧ ∀ h (D : Decoding) μ, L'.Allows h D μ → ∀ r, o.Holds μ s r →
        p.1.Holds μ p.2 (r + ∑ card ∈ range c, ∑ i ∈ range y.size, W [card, i] * μ y.all.key [card, i]) := by
  intro y; let _ := A.judge; obtain ⟨D, μ, f⟩ := h.shape
  refine hp_bar (Ledger.under y.keys) (hp_wp (exact_weights.use f ?_))
  rintro W _ s' - ⟨shape, fixed, lt, ⟨pending, none⟩, rfl⟩ step
  have m : y ∈ o.sheets[sheet.number]? := by simp [y, lt]
  let o₁ := { o with pool := o.pool.filter (·.sheet.number ≠ sheet.number), spare := o.spare.filter (·.sheet.number ≠ sheet.number) }
  have e : o₁.pools = o.pools.filter (·.sheet.number ≠ sheet.number) := by simp only [o₁, Oracles.V.pools, List.filter_append, Option.toList_filter]
  have sub : o₁.pools.Sublist o.pools := e ▸ List.filter_sublist
  have free : ∀ i ∈ o₁.sources, i ≠ sheet.number := List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun p u => by
    rw [e] at u; simpa using (List.mem_filter.1 u).2, List.forall_mem_map.2 (by simpa using none)⟩
  have h₁ : o₁.Sure s L := { h with pools := ⟨h.pools.1.sublist (sub.map _), fun p u => h.pools.2 p (sub.subset u)⟩
                                    fine := fun _ _ _ p => let ⟨a, b⟩ := h.fine _ _ _ p; ⟨{ a with pools := fun p u => a.pools p (sub.subset u) }, { b with }⟩ }
  obtain ⟨b1, b2, b3, b4, b5⟩ := sure_bar h₁ m fixed free
  have old {g D μ} p := h.fine g D μ (b2.allows g D μ p).1
  have a := (b1.sheets _ y m).2; have now := ((step μ f).1.keeps _ fixed).1
  obtain ⟨d1, d2, -, d3⟩ := sure_modify (f := ({ · with dealt := [] })) (o' := { o₁ with sheets := o.sheets.modify sheet.number ({ · with dealt := [] }) }) (s' := s') b1 (grown_refl b1) m rfl
    ⟨fun _ => id, b1.pools.1, rfl, rfl, fun _ _ => rfl⟩ ⟨fun _ => id, fun z u => ⟨z, u, rfl⟩⟩ (fun _ => .inl)
    (fun _ _ _ p => have r := ready_on (old p).1 (old p).2 fun _ a u => ⟨a, pending ▸ u.2⟩
      ⟨(step _ (old p).1).2.1, { ready_modify (f := ({ · with dealt := [] })) r m (r.answered.1 y (Array.mem_of_getElem? m)) nofun with }, { (step _ (old p).1).1 with }⟩)
    rfl (fun _ _ _ => ⟨rfl, rfl⟩) ⟨(h.sheets _ y m).1, ⟨a.key, b4.but, (absurd now ·), fun _ => (a.fixed fixed).imp_right (.imp_right (.imp_right
      fun u w n => (u w n).imp_right fun u => by
        by_cases last : y.last = true; · exact (if_pos last).mpr ((if_pos last).mp u)
        exact (if_neg last).mpr (h.calm.settle ((if_neg last).mp (((h.sheets _ y m).2.fixed fixed).2.2.2 w n).2)).but))⟩, rfl, le_rfl⟩
    (fun p u => (absurd · (free p u))) (fun _ a _ u => ⟨a, pending ▸ u.2⟩) (fun _ _ => rfl) rfl
  exact ⟨m, rfl, d1, { after_trans b2 d2 with allows := fun _ _ _ p => ⟨(b2.allows _ _ _ p).1, (step _ (old p).1).1⟩ },
    fun le => (frame_trans b2 d2 (b3 le) (d3 rfl fun _ _ _ _ => id) :), pending, shape, fixed, b4, b5, rfl,
    fun _ _ _ p r u => ((step _ (old p).1).2.2 r).2 (by simpa using u)⟩
/-- A sheet's holders change with the numbers that wait for their bits. -/
theorem went_held {n bounded} (g : ℕ → ℕ) (h : o.Sure s L) (m : y ∈ o.sheets[n]?) (others : ∀ i ≠ n, bounded.countP (·.sheet.number = i) = o.bounds i)
    (held : g y.held + o.bounds n = y.held + bounded.countP (·.sheet.number = n))
    (each : ∀ z ∈ bounded, z ∈ o.bounded ∨ (z.sheet.number = n ∧ z.numbers.shape.head? = some c ∧ ∃ v, L.Settled v ∧ L.Has z.numbers v) ∧ z.bits = none ∧
      (z.numbers.Linear ∧ Even z.numbers.key ∧ z.numbers.key < 2 * s.count ∧ 2 ^ z.width < prime) ∧ ∀ h (D : Decoding) μ, L.Allows h D μ → z.Holds μ) :
    Went o s L { o with sheets := o.sheets.modify n fun y => { y with held := g y.held }, bounded } s L 0 0 := by
  obtain ⟨le, a⟩ := h.sheets n y m; have m' := Array.mem_of_getElem? m
  obtain ⟨d1, d2, -, d3⟩ := sure_modify (f := fun y => { y with held := g y.held }) (o' := { o with sheets := o.sheets.modify n fun y => { y with held := g y.held }, bounded }) h (grown_refl h) m rfl
    ⟨fun _ => id, h.pools.1, rfl, rfl, others⟩ ⟨fun _ => id, fun z u => ⟨z, u, rfl⟩⟩ (fun z u => (each z u).imp_right (·.1))
    (fun _ _ _ p => let ⟨f, r⟩ := h.fine _ _ _ p
      ⟨{ fine_held f g with bounded := fun z u => (each z u).elim (f.bounded z) fun ⟨_, e, ⟨a, b, d, k⟩, _⟩ => ⟨a, b, d, k, e ▸ nofun⟩ },
       { ready_modify (f := fun y => { y with held := g y.held }) r m (r.answered.1 y m') (r.dealt y m') with
          bounded := fun z u => (each z u).elim (r.bounded z) fun ⟨_, e, _, k⟩ => ⟨k _ _ _ p, e ▸ nofun⟩ },
       later_modify .refl fun _ _ => rfl⟩)
    rfl (fun _ _ _ => ⟨rfl, rfl⟩) ⟨show List.countP _ bounded ≤ g y.held by omega, { a with }, rfl, le_rfl⟩ (fun _ _ _ _ => id) (fun _ _ _ => id) (fun _ _ => rfl) rfl
  exact ⟨d1, d2, d3 held fun _ _ _ _ => id, fun _ _ _ p _ _ u => ⟨u.1, u.2.1, u.2.2, fun z w _ => ((d1.fine _ _ _ p).2.bounded z w).1⟩⟩
theorem serves_bound {width} (linear : x.Linear) (even : Even x.key) (named : x.key < 2 * s.count) (has : L.Has x v) (settled : L.Settled v)
    (small : ∀ h, L.path h → ∀ l, InBox l x.shape → ∃ n : ℤ, -2 ^ (width - 1) ≤ n ∧ n < 2 ^ width - 2 ^ (width - 1) ∧ v h l = n) :
    Serves A (bound.V sheet x width) o s L 0 0 fun _ o' s' L' => L' = L ∧ s' = s ∧ o' = { o with sheets := o'.sheets, bounded := o'.bounded } := serves_of fun h => by
  let _ := A.judge; refine hp_wp ?_
  unfold bound.V underPrime.V; wp_steps; rename_i a b; refine wp_change ?_; wp_step
  obtain ⟨lt, head⟩ := of_decide_eq_true b
  refine ⟨went_held (· + 1) h (Array.getElem?_eq_getElem lt) (fun i ne => by simp [Oracles.V.bounds, ne.symm]) (by simp [Oracles.V.bounds]; omega)
    (List.forall_mem_append.2 ⟨fun _ => .inl, List.forall_mem_singleton.2 (.inr ⟨⟨rfl, head, v, settled, has⟩, rfl, ⟨linear, even, named, ?_⟩,
      fun g D μ p l u => has g D μ p l u ▸ small g p.path l u⟩)⟩), rfl, rfl, rfl⟩
  exact (Nat.pow_le_pow_right two_pos (of_decide_eq_true a)).trans_lt (by decide)
theorem serves_layBits : Serves A (layBits.V sheet) o s L 0 0 fun _ o' s' L' =>
    s' = s ∧ Gentle o s L o' s' L' ∧ o' = { o with sheets := o'.sheets, bounded := o'.bounded } := serves_of fun h => by
  let _ := A.judge; unfold layBits.V
  hp_use hp_mapM (fun done all p (L' : Ledger) => p.2 = s ∧ p.1 = { o with sheets := p.1.sheets } ∧ Went o s L p.1 s L' 0 0 ∧ Gentle o s L p.1 s L' ∧
    all.map Bounded.V.sheet = done.map Bounded.V.sheet ∧ ∀ z' ∈ all, ∃ z ∈ o.bounded, ∃ bits, z' = { z with bits } ∧ ∀ b ∈ bits, b.Picks ∧
      (Even b.key ∧ b.Stops (z.numbers.shape.tail ++ [z.width])) ∧
      ∀ h (D : Decoding) μ, L'.Allows h D μ → ∀ l, InBox l z.numbers.shape → ∀ k < z.width,
        b.at μ 1 (l ++ [k]) = if (z.numbers.at μ 1 l + 2 ^ (z.width - 1)).val.testBit k then 1 else 0) ⟨rfl, rfl, .refl h, .refl, rfl, nofun⟩ ?_
  · rintro done z rest all ⟨o', _⟩ L' e ⟨rfl, same, went, gentle, sheets, each⟩
    have m : z ∈ o.bounded := by simp [e]
    have m' : z ∈ o'.bounded := by rw [show o' = _ from same]; exact m
    obtain ⟨D, μ, f⟩ := h.shape; obtain ⟨-, head, v, settled, has⟩ := went.sure.bounded z m'
    have shape : c :: (z.numbers.shape.tail ++ [z.width]) = z.numbers.shape ++ [z.width] := by rw [← List.cons_append, List.cons_head?_tail head]
    have old (b) (u : b ∈ z.bits) := And.intro ((f.bounded z m).2.2.2.2 b u).1 (And.intro ((f.bounded z m).2.2.2.2 b u).2
      fun g (D : Decoding) μ p => ((went.sure.fine g D μ p).2.bounded z m').2 b u)
    refine hp_ite (fun _ => hp_pure ⟨rfl, same, went, gentle, by simp [sheets], List.forall_mem_append.2 ⟨each,
      List.forall_mem_singleton.2 ⟨z, m, _, rfl, old⟩⟩⟩) fun _ => hp_bind (hp_getDM (fun _ => hp_add_fill went.sure (fun _ => rfl) (fun l u => ?_) fun x o'' w g e picks even _ _ e' got => hp_pure (hp_pure
      ⟨rfl, by rw [e, show o' = _ from same], went.trans w, gentle.trans g, by simp [sheets], List.forall_mem_append.2 ⟨fun z' u => ?_,
        List.forall_mem_singleton.2 ⟨z, m, _, rfl, forall_eq'.2 ⟨picks, ⟨even, e'.2⟩, fun g D μ p l u k lt => ?_⟩ |> fun t b v => t b (Option.some.inj v)⟩⟩⟩)) fun b u => hp_pure
      ⟨rfl, same, went, gentle, by simp [sheets], List.forall_mem_append.2 ⟨each, List.forall_mem_singleton.2 ⟨z, m, _, rfl, by rintro _ ⟨⟩; exact old b u⟩⟩⟩)
    · rw [shape] at u
      have : InBox l.dropLast z.numbers.shape := by simpa [List.dropLast_eq_take, u.length_eq] using List.forall₂_take z.numbers.shape.length u
      exact ((has.settled settled this).map fun a => if (a + 2 ^ (z.width - 1)).val.testBit l.getLast! then (1 : F) else 0).but
    · obtain ⟨z, a, b, d, e⟩ := each z' u
      exact ⟨z, a, b, d, fun y t => (e y t).imp_right (.imp_right fun j _ _ _ p => j _ _ _ (w.after.allows _ _ _ p).1)⟩
    · have q := (w.after.allows _ _ _ p).1
      rw [got g D μ p _ (e'.1 ▸ shape ▸ List.rel_append u (.cons lt .nil)), has g D μ q l u]; simp [has.of q.path u]
  rintro all ⟨o', s⟩ L' ⟨rfl, same, went, gentle, sheets, each⟩; hp_step
  dsimp only at same; generalize o'.sheets = t at same; subst same
  have bounds i : all.countP (·.sheet.number = i) = o.bounds i := by
    have := congrArg (List.countP fun x : Sheet => x.number = i) sheets; rwa [List.countP_map, List.countP_map] at this
  have sure : Oracles.V.Sure { o with sheets := t, bounded := all } s L' := { went.sure with
    fine := fun _ _ _ p => by
      obtain ⟨f, r⟩ := went.sure.fine _ _ _ p
      refine ⟨{ f with bounded := fun z' u => ?_ }, { r with bounded := fun z' u => ?_ }⟩ <;> obtain ⟨z, m, b, rfl, d⟩ := each z' u
      · obtain ⟨a1, a2, a3, a4, -⟩ := f.bounded z m; exact ⟨a1, a2, a3, a4, fun y t => (d y t).imp_right (·.1)⟩
      · exact ⟨(r.bounded z m).1, fun y t => (d y t).2.2 _ _ _ p⟩
    sheets := fun i y m => (went.sure.sheets i y m).imp_left (bounds i).trans_le
    bounded := fun z' u => by obtain ⟨z, m, b, rfl, -⟩ := each z' u; exact went.sure.bounded z m }
  exact ⟨⟨sure, { went.after with allows := fun _ _ _ p => (went.after.allows _ _ _ p).imp_right ({ · with }) },
    fun i y m y' m' => (went.frame i y m y' m').imp_right (.imp_left (·.trans (congrArg _ (bounds i).symm))), fun _ _ _ p q r u =>
      let ⟨a, b⟩ := went.holds _ _ _ p q r u; ⟨a, b.1, b.2, fun z w _ => ((sure.fine _ _ _ p).2.bounded z w).1⟩⟩, rfl, { gentle with }, rfl⟩
theorem sum_testBit (n w : ℕ) : ∑ b ∈ range w, (2 : F) ^ b * (if n.testBit b then 1 else 0) = (n % 2 ^ w : ℕ) := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih => rw [Nat.mod_pow_succ, sum_range_succ, ih, ← Nat.toNat_testBit]; cases n.testBit w <;> simp
theorem bitGap_zero [Decoding] {μ z b l} (f : o.Fine μ s) (r : o.Ready μ s) (m : z ∈ o.bounded) (u : b ∈ z.bits) (inside : InBox l z.numbers.shape) (j) :
    bitGap μ z b l j = 0 := by
  obtain ⟨holds, bits⟩ := r.bounded z m; replace bits := bits b u l inside
  cases j with
  | some k => exact ite_eq_right_iff.2 fun lt => by rw [bits k lt]; split <;> simp
  | none =>
    obtain ⟨n, lo, hi, e⟩ := holds l inside
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + 2 ^ (z.width - 1) by omega)
    have lt : N < 2 ^ z.width := by zify; omega
    have : z.numbers.at μ 1 l + 2 ^ (z.width - 1) = (N : F) := by rw [e]; exact_mod_cast congrArg (Int.cast : ℤ → F) hN
    rw [bitGap, sum_congr rfl fun k lt => by rw [bits k (mem_range.1 lt)], sum_testBit, this,
      ZMod.val_cast_of_lt (lt.trans (f.bounded z m).2.2.2.1), Nat.mod_eq_of_lt lt, sub_self]
theorem serves_testBits : Serves A testBits.V o s L 0 0 fun _ o' s' L' =>
    L' = L ∧ Gentle o s L o' s' L' ∧ o' = { o with sheets := o'.sheets, bounded := o'.bounded } := serves_of fun h => by
  let _ := A.judge; refine hp_wp ?_; unfold testBits.V
  wp_use wp_for (fun done p => p.1 = { o with sheets := p.1.sheets } ∧ p.2.pending = s.pending ∧ ∀ rest, o.bounded = done ++ rest →
    Went o s L { p.1 with bounded := done.filter (·.bits.isNone) ++ rest } p.2 L 0 0) ⟨rfl, rfl, by rintro _ rfl; exact .refl h⟩ ?_
  · rintro done z rest ⟨o', t⟩ e ⟨same, pending, went⟩
    replace went := went _ e
    have last {rest'} (e' : o.bounded = done ++ [z] ++ rest') : rest' = rest := by simpa [e, eq_comm] using e'
    cases u : z.bits with
    | none => exact wp_pure ⟨rfl, same, pending, fun _ e' => by simpa [last e', List.filter_append, u] using went⟩
    | some bits =>
    have m : z ∈ done.filter (·.bits.isNone) ++ z :: rest := by simp
    obtain ⟨D, μ, fine⟩ := went.sure.shape; obtain ⟨numbers, -, -, -, picks⟩ := fine.bounded z m
    simp only [Option.toList, List.forIn_cons, List.forIn_nil]
    rcases shape : z.numbers.shape with _ | ⟨n, _ | ⟨left, _ | ⟨k, _ | _⟩⟩⟩ <;> try exact wp_bind (wp_bind (wp_bind (wp_lift wp_fail)))
    wp_use wp_fixed fine.state.1; rintro _ _ ⟨a, -⟩; wp_use wp_fixed a.fine; rintro _ t' ⟨b, -⟩; wp_step
    refine wp_coins_all fun g _ _ _ _ => ?_; wp_step; refine wp_coins_all fun g' _ _ _ _ => ?_; wp_step
    refine wp_coins_all fun onBit _ _ _ _ => wp_bitClaims b.fine (by linear) numbers (picks _ u).1 (fun y y' e => ?_) fun s' d => wp_bind (wp_change ?_)
    · refine sum_congr rfl fun _ _ => sum_congr rfl fun _ a => sum_congr rfl fun _ b => congrArg _ (sum_congr rfl fun _ d => congrArg _ ?_)
      exact (picks _ u).2.2 _ _ (by simpa [shape] using ⟨mem_range.1 a, mem_range.1 b, mem_range.1 d⟩) y y' e
    wp_step
    have G := (a.trans b).trans d.at.at.at; have w := went_gains went.sure G
    have at' := Array.getElem?_eq_getElem (w.sure.bounded z m).1; have le := (w.sure.sheets _ _ at').1
    refine ⟨rfl, by rw [show o' = _ from same], G.pending.trans pending, fun _ e' => (went.trans { w with holds := fun j D μ p q r i => w.holds j D μ p q r ?_ }).trans
      (went_held (· - 1) w.sure at' (fun i ne => ?_) ?_ fun z' i => .inl ?_)⟩
    · obtain ⟨f, ready⟩ := went.sure.fine _ _ _ p
      have zero j : ∑ card ∈ range n, ∑ l ∈ range left, ∑ d ∈ range k, g (left * card + l) * g' d * bitGap μ z bits [card, l, d] j = 0 :=
        sum_eq_zero fun _ a => sum_eq_zero fun _ b => sum_eq_zero fun _ d => by
          rw [bitGap_zero f ready m u (shape ▸ .cons (mem_range.1 a) (.cons (mem_range.1 b) (.cons (mem_range.1 d) .nil))), mul_zero]
      simpa [zero] using i
    · simp [Oracles.V.bounds, last e', u, ne.symm]
    · simp [Oracles.V.bounds, last e', u] at le ⊢; omega
    · simp [last e', u] at i ⊢; tauto
  rintro _ ⟨o', s'⟩ ⟨same, pending, went⟩; wp_step
  dsimp only at same; generalize o'.sheets = t at same; subst same
  replace went := went [] (by simp); rw [List.append_nil] at went
  exact ⟨went, rfl, ⟨fun _ => .imp_right fun ⟨k, i, e, u⟩ => ⟨k, i, e, u.imp_left (Nat.mul_le_mul_left 2 went.after.count).trans⟩, pending ▸ fun _ => id, rfl⟩, rfl⟩
end Readable.Direct
