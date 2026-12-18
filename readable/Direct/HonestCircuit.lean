-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover passes the delegation. -/
import Direct.CircuitEnds
import Direct.BooksHonest
import Direct.HonestOpening
import Direct.HonestReduce
import Direct.RerunHonest
import Direct.HonestOffer
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.IndexEnd
open KL Finset Direct
variable [Setting] {A : Aim} {o o' o'' : Oracles.V} {s s' s'' : Direct.State} {L L' L'' : Ledger} {d d' : Meanings → F} {β : Type}
local notation "c" => Setting.parameters.cards
/-- The claim has come from (o, s, L), and d is owed to it. -/
structure Came (o : Oracles.V) (s : Direct.State) (L : Ledger) (o' : Oracles.V) (s' : Direct.State) (L' : Ledger) (d : Meanings → F) : Prop where
  (sure : o'.Sure s' L') (after : o.After s L o' s' L')
  holds : ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → ∀ r, o.Holds μ s r → o'.Holds μ s' (r + d μ)
theorem Came.on (a : Came o s L o' s' L' d) (sure : o''.Sure s'' L'') (after : o'.After s' L' o'' s'' L'')
    (g : ∀ h (D : Decoding) μ, L''.Allows h D μ → L''.valid h → ∀ r, o'.Holds μ s' (r + d μ) → o''.Holds μ s'' (r + d' μ)) : Came o s L o'' s'' L'' d' :=
  ⟨sure, after_trans a.after after, fun h D μ p q r e => g h D μ p q r (a.holds h D μ (after.allows h D μ p).1 (after.le.good h ⟨p.path, q⟩).2 r e)⟩
theorem Came.went (a : Came o s L o' s' L' d) (w : Went o' s' L' o'' s'' L'' 0 0) : Came o s L o'' s'' L'' d := a.on w.sure w.after (w.same (t := fun _ => d)).holds
theorem Came.step {m : OV β} {facts Q} (a : Came o s L o' s' L' d) (b : Serves A m o' s' L' 0 0 facts)
    (g : ∀ y o'' s'' L'', Came o s L o'' s'' L'' d → o'.After s' L' o'' s'' L'' → Q y (o'', s'') L'') : hp A m (o', s') L' Q :=
  b.use a.sure fun _ _ _ _ w _ => g _ _ _ _ (a.went w) w.after
theorem Came.refl (h : o.Sure s L) : Came o s L o s L 0 := ⟨h, after_refl.1, by simp⟩
theorem Told.after {x} (h : Told L x) (a : o.After s L o' s' L') : Told L' x := h.imp_right (.imp fun _ u => ⟨u.1.mono a.le, u.2.after a⟩)
theorem hp_toOutputs (sure : o.Sure s L) : hp A toOutputs.V (o, s) L fun b p L' => Came o s L p.1 p.2 L' (beside b.1 b.2.1 b.2.2) ∧
    ∃ x y m n, b.2 = ([x, y], [m, n]) ∧ (Told L' x ∧ x.shape = [c, m]) ∧ (Told L' y ∧ y.shape = [c, n]) ∧ b.1 [0, m + n] = -p.2.known ∧ b.1.shape = [c, m + n + 1] := by
  let _ := A.judge; unfold toOutputs.V; hp_step
  refine hp_elim (fun _ => by hp_step) fun pool _ => hp_bind ((Came.refl sure).step serves_newSheet fun values _ _ _ t _ =>
    hp_bind (t.step serves_reducePlain fun _ _ _ _ t _ => hp_bind (t.step serves_shareFolds fun _ o₁ s₁ L₁ t _ => ?_)))
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, List.map, List.zip_cons_cons, List.zip_nil_left]
  refine hp_then (hp_weights t.sure) fun u ⟨o₂, s₂⟩ L₂ ⟨mu, eu, r₂, a₂, _, _, hu, fu, su, _, _, gu⟩ =>
    hp_then (hp_weights r₂) fun v ⟨o₃, s₃⟩ L₃ ⟨mv, ev, r₃, a₃, _, _, hv, fv, sv, _, _, gv⟩ => hp_wp ?_
  refine wp_bind (wp_lift (wp_absorb fun known _ is => wp_bind (wp_lift (wp_noTermsLeft fun _ => wp_bind (wp_state_of fun x mx _ =>
    wp_bind (wp_state_of fun y my _ => ?_))))))
  wp_steps; rename_i out size h
  obtain ⟨_, a, ex, -⟩ := (after_trans a₂ a₃).sheets _ _ mu
  obtain ⟨_, b, ey, -⟩ := a₃.sheets _ _ mv
  cases mx.symm.trans a; cases my.symm.trans b
  obtain ⟨_, _, fine⟩ := r₃.shape
  have ax := (fine.sheets.1 x (Array.mem_of_getElem? mx)).all; have ay := (fine.sheets.1 y (Array.mem_of_getElem? my)).all
  rw [← ex] at fu su gu; rw [← ey] at fv sv gv
  rw [← show u.shape[1]! = o₁.sheets[values.number]!.size by simp [hu]] at gu
  rw [← show v.shape[1]! = o₂.sheets[pool.sheet.number]!.size by simp [hv]] at gv
  obtain ⟨e, f⟩ := outputs_eq (x := { x.all with shape := [c, u.shape[1]!] }) (y := { y.all with shape := [c, v.shape[1]!] }) (out := out)
    (u := u) (v := v) (known := known []) fine.state.2.1 ⟨ax.1, rfl⟩ ⟨ay.1, rfl⟩
    fun card a i b => (h [card, i] (.cons a (.cons (Nat.lt_succ_of_le b) .nil))).trans (by simp [-ite_mul])
  have told {i : ℕ} {z : SheetState.V} (m : o₃.sheets[i]? = some z) (e : z.all.entry = id) (f : s₃.Fixed z.all.key)
      (g : L₃.Settled (L₃.mind.secret z.all.key)) shape : Told L₃ { z.all with shape } :=
    ⟨show Lin z.all.entry from e ▸ Lin.id, _, g, fun h D μ p l _ => by simpa [SecretV.at, e] using p.secret _ l (((r₃.sheets i z m).2.fixed f).1 l)⟩
  subst eu ev
  exact ⟨t.on r₃ (after_trans a₂ a₃) fun h D μ p _ r w => (f μ).symm.subst (motive := (o₃.Holds μ s₃ <| r + ·))
      (by simpa [add_assoc] using gv h D μ p _ (gu h D μ (a₃.allows h D μ p).1 _ w)), _, _, _, _, rfl,
    ⟨told mx ax.1 ((after_trans a₂ a₃).fixed _ fu) (su.mono a₃.le) _, rfl⟩, ⟨told my ay.1 (a₃.fixed _ fv) sv _, rfl⟩, is ▸ e, size⟩
theorem wires_settled {X inputs out} : L.Settled (wiresOf X inputs out) := fun _ _ e => congrArg (Offer.pick · _ _) e.leaves
theorem hp_commitWires {X wires inputs masks Q} {out : LeafV} (t : Came o s L o' s' L' d) (g : ∀ W o'' s'' L'', Came o s L o'' s'' L'' d → o'.After s' L' o'' s'' L'' →
    W.Linear → W.shape = [c, wires] → L''.Has W (wiresOf X (inputs.map (·.entry)) out) → Q W (o'', s'') L'') :
    hp A (commitWires.V X wires inputs out masks) (o', s') L' Q := by
  let _ := A.judge; unfold commitWires.V
  refine hp_bind (t.step serves_newSheet fun _ _ _ _ t a₀ => ?_)
  dsimp only
  let v := wiresOf X (inputs.map (·.entry)) out
  refine hp_add_fill (v := v) (f := fun W m => m.fill W v) t.sure (fun _ => rfl) (fun l _ => Ledger.Settled.but fun h h' e => congrFun (wires_settled h h' e) l)
    fun W _ w _ _ picks _ _ _ shape has => ?_
  exact (hp_bind ((t.went w).step serves_addFolds fun _ _ _ _ t a₁ => hp_bind (t.step serves_addPool
    fun _ _ _ _ t a₂ => hp_bind (t.step serves_commit fun _ _ _ _ t a₃ => hp_bind (t.step serves_openFolded fun _ _ _ _ t a₄ =>
    hp_bind (t.step serves_resumeFolds fun _ _ _ _ t a₅ => have a := after_trans a₁ (after_trans a₂ (after_trans a₃ (after_trans a₄ a₅)))
      hp_pure (g _ _ _ _ t (after_trans a₀ (after_trans w.after a)) picks.linear shape.1 (has.after a))))))))
/-- **The delegation is complete, and hides.** -/
theorem _root_.Readable.Direct.hp_delegate {x : IndexState.V} {file words} (sure : o.Sure s L) (laid : ∀ h (D : Decoding) μ, L.Allows h D μ → x.Laid o)
    (held : ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ q ∈ words, HasWords o q.2 q.1 := by nofun) :
    hp A (delegate.V file words) (x, o, s) L fun _ p L' => p.1 = x ∧ x.deferred = #[] ∧ Came o s L p.2.1 p.2.2 L' 0 := by
  let _ := A.judge; unfold delegate.V; hp_step; rename_i l
  obtain _ | ⟨unit, _ | ⟨n16, _ | ⟨n2, _ | ⟨n1, _ | ⟨nx, _ | _⟩⟩⟩⟩⟩ := l <;> hp_step
  rename_i sizes empty
  simp only [decide_eq_true_eq, Array.isEmpty_iff] at sizes empty
  refine hp_mono (hp_toOutputs sure) ?_
  rintro ⟨out, _⟩ ⟨o₁, s₁⟩ L₁ ⟨t, a, b, m, n, rfl, ha, hb, known, size⟩
  dsimp only at known size t
  simp only [V.define, LiftSem.lift, id, lift_lift, List.mapM_pure, pure_bind]
  hp_step; rename_i fit
  obtain ⟨_, _, ⟨fine, pos, -⟩, -⟩ := t.sure.shape
  refine hp_of (wp_handOver (more := wordInputs (2 ^ unit * nx) words) fine) fun input s₂ ⟨g, law⟩ => ?_
  have w := went_gains t.sure g
  replace t := t.on (d' := fun μ => beside out [a, b] [m, n] μ - out [0, m + n]) w.sure w.after fun h D μ p q r e => by
    simpa using w.holds h D μ p q (r + (beside out [a, b] [m, n] μ - out [0, m + n])) (by simpa [known, add_assoc] using e)
  have some := held _ _ _ (L.allows sure.some.choose_spec)
  replace held {o' s' L' d} (t : Came o s L o' s' L' d) h (D : Decoding) μ p q u := (held h D μ (t.after.allows h D μ p).1 q u).later (t.after.allows h D μ p).2.stack
  hp_step
  refine hp_wp (wp_optionMapM (fun _ => ?_) fun ⟨w, k⟩ e => ?_); swap
  · replace e := (Option.filter_eq_some_iff.1 e).1
    wp_step; refine wp_polynomialIn (some _ e).2.1 fun Φ along => ?_; wp_step; hp_step
    refine hp_commitWires t fun W o₃ s₃ L₃ t l _ _ _ => hp_bind (hp_wp (wp_keepInIndex fun first kept shut => hp_bind (hp_lift ((serves_alongLine along (by simp [ha.2, hb.2])
      (List.forall_mem_cons.2 ⟨ha.1.after l, List.forall_mem_singleton.2 (hb.1.after l)⟩) (held t · · · · _ e)).use t.sure fun _ _ _ _ w _ => hp_bind (hp_lift
        ((Exact.serves (exact_close rfl) fun _ _ _ ⟨a, b⟩ => ⟨b ▸ rfl, a ▸ rfl⟩).use w.sure fun _ _ _ _ w' _ => hp_pure ⟨rfl, empty.1, (t.on w.sure w.after fun h D μ p q r e => ?_).went w'⟩))))))
    exact w.holds h D μ p q r (by rwa [beside_old ha.2 hb.2 pos size])
  simp only [Option.isSome_none, Bool.false_eq_true, if_false, Nat.sub_zero, Option.elim_none]
  hp_step
  refine hp_commitWires t fun W o₃ s₃ L₃ t l linear shape has => hp_bind (hp_wp (wp_keepInIndex fun first kept shut => ?_))
  hp_step
  refine hp_wp (wp_point_all fun tau _ _ len _ => ?_)
  hp_step
  refine hp_wp (wp_coins_all fun gamma u v _ _ => ?_)
  replace fit := of_decide_eq_true fit
  let X := circuitOf file unit n16 n2 n1 nx [m, n].sum
  have wires : X.wires = _ := wires_eq ..
  have le : X.wires ≤ X.cells := wires ▸ le_log2 _
  obtain ⟨_, _, f₃⟩ := t.sure.shape
  replace t := t.went (went_gains t.sure ((Gains.refl f₃.state.1).to_at u v))
  replace laid h (D : Decoding) μ p := (laid h D μ (t.after.allows h D μ p).1).later (t.after.allows h D μ p).2.stack
  obtain ⟨k, index, _, rows, holds, agrees, is⟩ := rows_known t.sure laid shut _ first
  obtain ⟨⟨_, at0, sized, -⟩, digits⟩ := holds.addresses agrees kept
  obtain ⟨_, path⟩ := t.sure.some
  rw [← wires] at shape len
  obtain ⟨_, _, f₃⟩ := t.sure.shape
  hp_sure wp_batchInWords (file := file) (last := [m, n].sum) f₃ (fun q u => (some q u).1) len
  intro _ _ q; have w₄ := q.went t.sure (held t); obtain ⟨⟨rowClaims, closing, rfl⟩, -⟩ := q
  refine hp_pure (hp_lift ?_)
  refine (Books.serves (o₀ := { o₃ with rowClaims, closing }) ⟨k.1, k.2, k.3, k.4, k.5, k.6⟩ index is fun B => wires ▸ wires_owed B 0 (laid _ _ _ (L₃.allows path)).1 (by omega) fit len ⟨⟨linear, _, wires_settled, has⟩, shape⟩
    ⟨ha.1.after l, ha.2⟩ ⟨hb.1.after l, hb.2⟩ (by rwa [gates_eq, wires, ← k.length]) fun t e => by rw [wires]; cases e.symm.trans at0; exact sized).use
    w₄.sure fun _ _ _ _ w _ => ⟨rfl, empty.1, t.on w.sure (after_trans w₄.after w.after) fun h D μ p q r e => w.holds h D μ p q r
      (add_zero (r + _) ▸ w₄.holds h D μ (w.after.allows h D μ p).1 (w.after.le.good h ⟨p.path, q⟩).2 _ ?_)⟩
  have right : X.Right (wiring X) _ Setting.parameters.direct out (W.boxed μ) :=
    (Offer.pick_spec (σ := h.leaves) (view := id) (Circuit.exists_right le law)).congr (fun _ => Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) pos))
      fun _ a _ b => (boxed_at shape a b).trans (has h D μ (w.after.allows h D μ p).1 _ (by rw [shape]; exact .cons a (.cons b .nil)))
  rw [← right_owes (m := m) (n := n) right law ⟨rfl, pos⟩ le rfl fit rfl rfl] at e
  rw [← wires, sum_congr rfl fun _ a => sum_congr rfl fun _ b => by
    rw [sub_eq_zero.1 ((defect_add ..).symm.trans ((defect_zero rfl).1 right _ (mem_range.1 a) _ (mem_range.1 b)))]]
  erw [Pi.zero_apply, zero_add, add_assoc, sub_add_cancel]; exact e
end Readable.IndexEnd
