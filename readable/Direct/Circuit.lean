-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Soundness of the delegation. -/
import Direct.CircuitEnds
import Direct.Opening
import Direct.ReduceAll
import Direct.BooksSound
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct
variable [Setting] {μ μ' : Meanings} {o o' : Oracles.V} {s s' : Direct.State} {r r' : F} {β : Type}
local notation "c" => Setting.parameters.cards
/-- The claim has come from (μ, o, s) with the rider r. -/
def Trail (μ : Meanings) (o : Oracles.V) (s : Direct.State) (r : F) (μ' : Meanings) (o' : Oracles.V) (s' : Direct.State) (r' : F) : Prop :=
  o.Later μ s μ' o' s' ∧ o'.Fine μ' s' ∧ (o'.Holds μ' s' r' → o.Holds μ s r)
theorem Trail.step {m : OV β} {left facts Q} (h : Trail μ o s r μ' o' s' r') (a : Spec m μ' o' s' 0 left facts)
    (g : ∀ b μ'' o'' s'', Trail μ o s r μ'' o'' s'' (r' + left b μ'') → o'.Later μ' s' μ'' o'' s'' → facts b μ'' o'' s'' → Q b (o'', s'')) :
    wp m (o', s') Q := a.use r' h.2.1 fun b _ _ _ l f d e => g b _ _ _ ⟨later_trans h.1 l, f, fun u => h.2.2 (by simpa using (e u).1)⟩ l d
def Stands (s : Direct.State) (x : SecretV) (n : ℕ) : Prop := (x.Linear ∧ s.Fixed x.key) ∧ x.shape = [c, n]
theorem spec_toOutputs : Spec toOutputs.V μ o s 0 (fun b => beside b.1 b.2.1 b.2.2) fun b _ _ s' =>
    ∃ x y m n, b.2 = ([x, y], [m, n]) ∧ Stands s' x m ∧ Stands s' y n ∧ b.1 [0, m + n] = -s'.known ∧ b.1.shape = [c, m + n + 1] := fun r fine => by
  unfold toOutputs.V; wp_step
  refine wp_elim (fun _ => by wp_step) fun pool _ => wp_bind (Trail.step (r := r + 0) ⟨later_refl, fine, id⟩ spec_newSheet fun values _ _ _ t _ _ =>
    wp_bind (t.step spec_reducePlain fun _ _ _ _ t _ _ => wp_bind (t.step spec_shareFolds fun _ μ₁ o₁ s₁ t _ _ => ?_)))
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, List.map, List.zip_cons_cons, List.zip_nil_left]
  refine wp_bind (t.step (exact_weights.spec _) ?_)
  rintro u _ o₂ s₂ t l₂ ⟨rfl, hu, fu, lu, -⟩
  refine wp_bind (t.step (exact_weights.spec _) ?_)
  rintro v _ o₃ s₃ t l₃ ⟨rfl, hv, fv, lv, -⟩
  refine wp_bind (wp_lift (wp_absorb fun known _ is => wp_bind (wp_lift (wp_noTermsLeft fun _ => wp_bind (wp_state_of fun x mx _ =>
    wp_bind (wp_state_of fun y my _ => ?_))))))
  wp_steps; rename_i out size h
  obtain ⟨_, a, ex, -⟩ := (later_trans l₂ l₃).sheets _ _ (Array.getElem?_eq_getElem lu)
  obtain ⟨_, b, ey, -⟩ := l₃.sheets _ _ (Array.getElem?_eq_getElem lv)
  cases mx.symm.trans a; cases my.symm.trans b
  have ax := (t.2.1.sheets.1 x (Array.mem_of_getElem? mx)).all; have ay := (t.2.1.sheets.1 y (Array.mem_of_getElem? my)).all
  rw [show key o₁ values = x.all.key by simp [key, lu, ex]] at fu t; rw [show key o₂ pool.sheet = y.all.key by simp [key, lv, ey]] at fv t
  rw [← show u.shape[1]! = o₁.sheets[values.number]!.size by simp [hu], ← show v.shape[1]! = o₂.sheets[pool.sheet.number]!.size by simp [hv]] at t
  obtain ⟨e, f⟩ := outputs_eq (x := { x.all with shape := [c, u.shape[1]!] }) (y := { y.all with shape := [c, v.shape[1]!] }) (out := out)
    (u := u) (v := v) (known := known []) fine.state.2.1 ⟨ax.1, rfl⟩ ⟨ay.1, rfl⟩
    fun card a i b => (h [card, i] (.cons a (.cons (Nat.lt_succ_of_le b) .nil))).trans (by simp [-ite_mul])
  exact ⟨_, t.1, t.2.1, ⟨_, _, _, _, rfl, ⟨⟨ax.1 ▸ Lin.id, ((later_trans l₂ l₃).keeps _ fu).1⟩, rfl⟩, ⟨⟨ay.1 ▸ Lin.id, (l₃.keeps _ fv).1⟩, rfl⟩, is ▸ e, size⟩,
    fun g => ⟨t.2.2 (by simpa [← add_assoc] using (f _).subst (motive := (o₃.Holds _ s₃ <| r + ·)) g), trivial⟩⟩
theorem spec_commitWires {X wires inputs out masks} : Spec (commitWires.V X wires inputs out masks) μ o s 0 0 fun W _ _ s' => Stands s' W wires := fun r fine => by
  unfold commitWires.V
  refine wp_bind (Trail.step (r := r + 0) ⟨later_refl, fine, id⟩ spec_newSheet fun sheet _ _ _ t _ ⟨_, _, y, m, _⟩ =>
    wp_bind (t.step spec_add fun W _ _ _ t l₁ ⟨_, _, picks, _, _, same, shape, _⟩ => wp_bind (wp_lift (wp_ghost (wp_bind
    (t.step spec_addFolds fun _ _ _ _ t l₂ _ => wp_bind (t.step spec_addPool fun _ _ _ _ t l₃ _ => wp_bind (t.step spec_commit
    fun _ _ _ _ t _ fixed => wp_bind (t.step spec_openFolded fun _ _ _ _ t l₅ _ => wp_bind (t.step spec_resumeFolds fun _ _ _ _ t l₆ _ =>
    wp_pure ⟨_, t.1, t.2.1, ⟨⟨picks.linear, ((later_trans l₅ l₆).keeps _ ?_).1⟩, shape⟩, fun u => ⟨t.2.2 (by simpa using u), trivial⟩⟩))))))))))
  obtain ⟨z, u, e, -⟩ := (later_trans l₁ (later_trans l₂ l₃)).sheets _ _ m
  simpa [same, key, getElem!_def, Option.mem_def.1 m, Option.mem_def.1 u, e] using fixed.2
/-- **The delegation is sound.** -/
theorem _root_.Readable.Direct.wp_delegate {x : IndexState.V} {file words} (fine : o.Fine μ s) (laid : x.Laid o) (r : F)
    (held : ∀ q ∈ words, HasWords o q.2 q.1 := by nofun) : wp (delegate.V file words) (x, o, s) fun _ p => ∃ μ', o.Later μ s μ' p.2.1 p.2.2 ∧ p.2.1.Fine μ' p.2.2 ∧ p.1 = x ∧
      (p.2.1.Holds μ' p.2.2 r → o.Holds μ s (r + x.owed μ) ∧ x.Debts μ) := by
  unfold delegate.V; wp_steps; rename_i l
  obtain _ | ⟨unit, _ | ⟨n16, _ | ⟨n2, _ | ⟨n1, _ | ⟨nx, _ | _⟩⟩⟩⟩⟩ := l <;> wp_steps
  rename_i sizes empty
  simp only [decide_eq_true_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none] at sizes empty
  refine Trail.step (r := r) ⟨later_refl, fine, id⟩ spec_toOutputs ?_
  rintro ⟨out, _⟩ μ₁ o₁ s₁ t - ⟨a, b, m, n, rfl, ha, hb, known, size⟩
  dsimp only at known size t
  simp only [V.define, LiftSem.lift, id, lift_lift, List.mapM_pure, pure_bind]
  wp_steps; rename_i fit
  refine wp_mono (wp_handOver (more := wordInputs (2 ^ unit * nx) words) t.2.1.state.1) fun input s₂ ⟨g, law⟩ => ?_
  replace t : Trail μ o s r μ₁ o₁ s₂ (r + (beside out [a, b] [m, n] μ₁ - out [0, m + n])) :=
    ⟨later_trans t.1 (fine_gains t.2.1 g).2, (fine_gains t.2.1 g).1, fun u => t.2.2 (by simpa [known, add_assoc] using (holds_gains t.2.1 g).1 u)⟩
  have debts μ : x.Debts μ ∧ x.owed μ = 0 := by simp [IndexState.V.Debts, IndexState.V.owed, empty]
  wp_step
  refine wp_optionMapM (fun _ => ?_) fun ⟨w, k⟩ e => ?_; swap
  · replace held : HasWords o k w := held _ (Option.filter_eq_some_iff.1 e).1
    wp_step; refine wp_polynomialIn held.2.1 fun Φ along => ?_; wp_step
    refine t.step spec_commitWires fun W μ₃ o₃ s₃ t l hW => wp_bind (wp_keepInIndex fun first kept shut => ?_)
    have ka := l.keeps _ (g.keeps _ ha.1.2); have kb := l.keeps _ (g.keeps _ hb.1.2)
    refine wp_bind (wp_lift ((spec_alongLine along (by simpa using ⟨⟨ha.1.1, ka.1⟩, hb.1.1, kb.1⟩) (held.later t.1.stack)).use r t.2.1 fun _ _ _ _ l₄ f₄ _ b₄ =>
      wp_bind (wp_lift ((spec_close rfl).use r f₄ fun _ μ' _ _ l₅ f₅ _ b₅ => wp_pure ⟨μ', later_trans t.1 (later_trans l₄ l₅), f₅, rfl, fun u => ⟨?_, (debts _).1⟩⟩))))
    have := (b₄ (b₅ (by simpa using u)).1).1
    rw [beside_old ha.2 hb.2 fine.state.2.1 size, beside_congr (fun _ _ _ _ => rfl) ka.2 kb.2] at this
    simpa [debts] using t.2.2 (by simpa using this)
  simp only [Option.isSome_none, Bool.false_eq_true, if_false, Nat.sub_zero, Option.elim_none]
  wp_step
  refine t.step spec_commitWires fun W μ₃ o₃ s₃ t l hW => wp_bind (wp_keepInIndex fun first kept shut => ?_)
  replace fit := of_decide_eq_true fit
  let X := circuitOf file unit n16 n2 n1 nx [m, n].sum
  have wires : X.wires = _ := wires_eq ..
  have le : X.wires ≤ X.cells := wires ▸ le_log2 _
  have ka := l.keeps _ (g.keeps _ ha.1.2); have kb := l.keeps _ (g.keeps _ hb.1.2)
  let d := defect X (inputOf ((input :: wordInputs (2 ^ unit * nx) words).map (·.entry))) out (W.boxed μ₃)
  refine wp_bind (wp_lift (wp_lift (wp_point_eq (m := c * X.cells) ?_ (fun (_ : Unit) i => if i % X.cells < X.wires then d (i / X.cells) (i % X.cells) else 0)
    fun tau _ _ len _ luck => wp_bind (wp_lift (wp_lift (wp_batch_one
      (fun _ : Unit => s₃.worth μ₃ + o₃.worth μ₃ + (r + (beside (W.boxed μ₃) [a, b] [m, n] μ₃ - W.boxed μ₃ [0, [m, n].sum])))
      (fun _ => -∑ card ∈ range c, ∑ j ∈ range X.wires, eqAtV tau (X.cells * card + j) * d card j) fun gamma u v _ _ luck' =>
      ?_))))))
  · rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ (le_log2 _)
  obtain ⟨k, indexes⟩ := indexed (laid.later t.1.stack) shut _ first
  obtain ⟨_, rows, holds, agrees, good⟩ := exists_rows indexes
  obtain ⟨⟨_, at0, sized, -⟩, digits⟩ := holds.addresses agrees kept
  have at' := (Gains.refl t.2.1.state.1).to_at u v
  rw [← wires] at hW len
  wp_use wp_batchInWords (file := file) (last := [m, n].sum) (fine_gains t.2.1 at').1 (fun q u => (held q u).1) len
  rintro _ _ ⟨⟨rowClaims, closing, rfl⟩, q⟩; obtain ⟨l₄, f₄, b₄⟩ := q _ (fine_gains t.2.1 at').1
  refine wp_pure (wp_lift ?_)
  refine (Books.spec (o₀ := { o₃ with rowClaims, closing }) ⟨k.1, k.2, k.3, k.4, k.5, k.6⟩ good fun B => wires ▸ wires_owed B 0 laid.1 (by omega) fit len hW ⟨⟨ha.1.1, ka.1⟩, ha.2⟩ ⟨⟨hb.1.1, kb.1⟩, hb.2⟩
    (by rwa [gates_eq, wires, ← k.length]) fun t e => by rw [wires]; cases e.symm.trans at0; exact sized).use r f₄
    fun _ μ' _ _ l' f _ back => ⟨μ', later_trans t.1 (later_trans (fine_gains t.2.1 at').2 (later_trans l₄ l')), f, rfl, fun u => ?_⟩
  refine ⟨?_, (debts _).1⟩
  obtain ⟨e, owes⟩ := (holds_gains t.2.1 at').1 ((b₄ (fun q u => (held q u).later t.1.stack) _).1 (back (by simpa using u)).1)
  obtain ⟨p, q⟩ := luck' (fun _ => by
    simp only [Pi.zero_apply, ← wires] at e; simp only [d, List.map_cons, defect_add, mul_sub, sum_sub_distrib]; linear_combination e) ()
  have right := (defect_zero (X := X) rfl).2 fun card u j v => by
    have := luck (fun _ => ?_) () _ (Run.below u (v.trans_le le))
    · rwa [(Run.div_add (v.trans_le le)).1, (Run.div_add (v.trans_le le)).2, if_pos v] at this
    refine (sum_range_mul ..).trans ((sum_congr rfl fun _ _ => (sum_congr rfl fun j m => ?_).trans (sum_below le _)).trans (neg_eq_zero.1 q))
    simp only [Run.div_add (mem_range.1 m), mul_ite, mul_zero]
  erw [right_owes (m := m) (n := n) right law ⟨rfl, fine.state.2.1⟩ le rfl fit ka.2 kb.2] at p
  simpa [debts] using t.2.2 ⟨by simpa using p, owes⟩
end Readable.IndexEnd
