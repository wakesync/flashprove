-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tie and the test of folds, for the honest prover. -/
import Direct.HonestStackFold
import Direct.HonestOracle
import Direct.SheetWords
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {A : Aim} {o o' o'' : Oracles.V} {s s' s'' : State} {L L' L'' : Ledger} {sheet : Sheet} {i : ℕ} {z : Stack.V}
local notation "c" => cardCount
variable {x : Oracle.V} {blocks : List Block.V} {w : SecretV}
theorem Rows.answers_at {v : Rows} (wide : v.narrow = false) (h y) {p row} (a : p < v.points) (b : row < v.rows) :
    v.answers h y [p, row] = pastF (v.value h [·, row]) v.skip v.length (y [p]) := by
  rw [Rows.answers, wide, if_neg nofun, encoded_at a b, CodesKit.pastF_cut]; rfl
/-- The copy has the entries of x. -/
def Ledger.Copies (L : Ledger) (x : Oracle.V) : Prop := ∃ v ∈ L.words KL.copy, (v.rows = x.rows ∧ v.length = x.code.randomness + x.code.length ∧
  v.skip = x.code.padStart ∧ v.points = 2 ∧ v.narrow = false ∧ v.uniform = (0, 0)) ∧ L.Settled v.value ∧ x.code.padStart ≤ x.code.randomness ∧
  ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ i < x.code.length, ∀ row < x.rows, v.value h [x.code.randomness + i, row] = x.value [x.code.randomness + i, row]
theorem Ledger.Copies.after (h : L.Copies x) (a : o.After s L o' s' L') : L'.Copies x :=
  let ⟨v, m, b, d, e, f⟩ := h; ⟨v, a.le.words _ v m, b, d.mono a.le, e, fun g D μ u => f g D μ (a.allows g D μ u).1⟩
def Ledger.Ties (L : Ledger) (t : Tie.V) (x : Oracle.V) : Prop := ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ p < 2, ∀ row < x.rows, t.gap μ x p row = 0
theorem serves_tie (copy : L.Copies x) (only : ∀ z ∈ o.stack, 0 < z.oracle.code.randomness → z.oracle = x) : Serves A (tie.V x) o s L 0 0 fun t o' s' L' =>
    o' = { o with words := o'.words, openWords := o'.openWords, tie := t } ∧ s.pending ⊆ s'.pending ∧ L'.Ties t x := serves_took fun sure => by
  let _ := A.judge
  unfold tie.V; hp_step; rename_i ok
  simp only [decide_eq_true_eq, Option.isNone_iff_eq_none, Array.all_eq_true_iff_forall_mem, List.isEmpty_iff] at ok
  have w₀ := Took.of (sure_keeps (f := (·.pads x)) sure fun _ _ n => Function.update_of_ne n ..)
  obtain ⟨v, m, ⟨rows, len, skip, two, wide, whole⟩, settled, pad, same⟩ := copy.after w₀.after
  have op j h l : (L.think (·.pads x)).mind.operand j 0 h l = v.value h [x.code.padStart + l[2]!, c * l[1]! + l[0]!] := by
    rw [← (sure.rows _ v m).1]; simp [Ledger.think, Mind.operand, Mind.pads, Mind.operands, Nat.unpaired]
  refine hp_mono ((serves_commitWords fun j _ l _ => by
    simp only [op]; exact fun _ _ e => congrFun (settled _ _ e) _).took w₀.sure) fun all ⟨o₁, s₁⟩ L₁ ⟨w₁, e, gentle, sizes, keys⟩ => ?_
  refine hp_listCases (fun _ => hp_lift (hp_wp wp_fail)) fun pads _ e₁ => hp_listCases (fun e₂ => ?_) fun _ _ _ => hp_lift (hp_wp wp_fail)
  subst e₁ e₂
  obtain ⟨ev, fx, le, wrote, val⟩ := keys 0 pads rfl; simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq] at sizes
  refine hp_bind (hp_lift (hp_bind (hp_hide fun _ => hp_wp (wp_bind (wp_newWork (wp_bind (wp_fresh fun n more => wp_bind (wp_strings_all fun _ _ =>
    wp_bind (wp_made fun z _ _ _ _ => wp_pure ?_)))))))))
  refine (hp_bind (hp_lift (hp_answers w₁.sure.calm.going (w₁.after.le.words _ v m) ⟨by simp [Rows.shape, wide, two, rows], wide.symm⟩
      (fun _ => .inr (by simp [whole])) fun y _ => hp_some fun g p => hp_bind (hp_modifyGet (hp_pure ?_)))))
  obtain ⟨D₀, μ₀, fine⟩ := w₁.sure.shape
  have w₂ := Took.of (sure_said w₁.sure ⟨g, p⟩); have w₃ := Took.gains w₂.sure ((fine.state.1.more (Nat.le_succ_of_le more)).to_at none false)
  have all := ((w₀.trans w₁).trans w₂).trans w₃
  have pos := fine.state.2.1; dsimp only at e ⊢
  generalize ht : Tie.V.mk .. = t
  have ties : Ledger.Ties (L₁.said (v.answers · z) y) t x := fun h D μ u p hp row lt => by
    have u₁ := (w₂.after.allows h D μ u).1
    have q : row / c < pads.places := sizes.1.1 ▸ Nat.div_lt_div_of_lt_of_dvd ok.1 lt
    subst ht
    rw [Tie.V.gap, ← show v.answers h z = y.entry from u.path.2, Rows.answers_at wide _ _ (two ▸ hp) (rows ▸ lt), pastF, len, skip, Nat.sub_add_comm pad,
      sum_range_add, sub_eq_zero, sizes.1.2]
    refine congrArg₂ _ (sum_congr rfl fun e a => ?_) (sum_congr rfl fun e a => ?_)
    · rw [u₁.secret _ _ (wrote _), val h _ (Nat.mod_lt _ pos) _ (q.trans_le le) _ (sizes.1.2 ▸ mem_range.1 a), if_pos q, op, mul_comm]; simp [Nat.div_add_mod]
    · rw [← add_assoc, Nat.add_sub_cancel' pad, same h D μ (w₁.after.allows h D μ u₁).1 _ (mem_range.1 a) _ lt, mul_comm]
  have st : o₁.stack = o.stack := congrArg (·.stack) e
  refine ⟨⟨{ all.sure with
      fine := fun h D μ u => let ⟨f, r⟩ := all.sure.fine h D μ u; ⟨{ f with stack := ⟨fun z m => (f.stack.1 z m).imp_left fun g =>
        { g with tied := (u.plain · |>.elim) }, by rintro _ ⟨⟩; exact ht ▸ ⟨ev, w₃.after.fixed _ fx⟩⟩ }, { r with }⟩
      words := List.forall_mem_append.2 ⟨fun a b => all.sure.words a (List.mem_append_left _ b), List.forall_mem_singleton.2 (ht ▸ wrote)⟩ },
    { all.after with allows := fun h D μ u => (all.after.allows h D μ u).imp_right fun l => { l with tie := by simp [ok.2.1] } }, all.frame,
    fun h D μ u a r g => ?_⟩, by rw [e], gentle.pending, ties⟩
  obtain ⟨a, b⟩ := all.holds h D μ u a r (by simpa using g)
  refine ⟨a, { b with stack := fun z m => (b.stack z m).imp_right (.imp_right fun _ _ row lt => ⟨u.good .., fun pos => ?_⟩) }⟩
  rintro _ ⟨⟩ p hp; cases only z (st ▸ m) pos; exact ties h D μ u p hp row lt
/-- Positions, three coins and the test. -/
theorem hp_tested {Q D₀ a b d} (sure : o.Sure s L) (known : L.Known x) (fine : @Oracle.V.Fine _ D₀ x) (linear : w.Linear)
    (held : ∀ b ∈ blocks, b.first + b.count ≤ x.rows) (right : ∀ h (D : Decoding) μ, L.Allows h D μ → x.Answered ∧ x.Folds blocks 2 (w.at μ))
    (go : ∀ s' L', Took o o s s' L L' (fun _ _ => 0) → s'.pending = s.pending → Q () s' L') :
    hp A (Oracle.open.V x) s L fun columns s L => hp A (V.coins x.code.t a) s L fun a s L => hp A (V.coins 2 b) s L fun b s L =>
      hp A (V.coins 2 d) s L fun rho s L => hp A (Oracle.test.V x columns blocks w a b rho) s L Q := by
  let _ := A.judge
  refine hp_mono (hp_open sure known fine) fun y s₁ L₁ ⟨g, u, shown⟩ => hp_wp (wp_coins_all fun _ _ _ _ _ => hp_wp (wp_coins_all fun _ _ _ _ _ =>
    hp_wp (wp_coins_all fun rho a b size _ => ?_)))
  obtain ⟨_, p⟩ := u.1.some
  refine hp_of (wp_test_zero (g.fine.at a b) (@Oracle.V.Fine.code _ D₀ _ fine).2.1 ⟨_, shown _ _ _ (Ledger.allows _ p)⟩ linear held) ?_
  rintro _ s₂ ⟨δ, g', zero⟩
  have g := g.trans g'.at
  exact go _ _ (((Took.of u).trans (.gains u.1 g)).congr fun h D μ v _ => have r := right h D μ (u.2.1.allows h D μ v).1
    by simp [zero μ r.1 (shown h D μ v) (size ▸ r.2)]) g.pending
theorem hp_batchIn {t : Tie.V} (sure : o.Sure s L) (linear : w.Linear) (held : ∀ b ∈ blocks, b.first + b.count ≤ x.rows) :
    hp A (Tie.batchIn.V t x blocks w) (o, s) L fun _ p L' => L' = L ∧ p.1 = { o with words := p.1.words } ∧ p.2.pending = s.pending ∧
      ∃ δ : Meanings → F, Took o p.1 s p.2 L L (fun _ => δ) ∧
        ∀ [Decoding] μ, x.Folds blocks 2 (w.at μ) → (∀ p < 2, ∀ row < x.rows, t.gap μ x p row = 0) → δ μ = 0 := by
  let _ := A.judge
  obtain ⟨D, μ, fine⟩ := sure.shape
  unfold Tie.batchIn.V
  refine hp_bind (hp_lift (hp_wp (wp_coins_all fun k u v _ _ => ?_))); hp_step
  rename_i fit R _ hR W _ hW
  refine hp_of (wp_addKnown (fine.state.1.at u v)) fun _ s₁ g₁ => ?_
  have w₁ := Took.gains sure g₁.at
  refine hp_then ((Exact.serves (exact_claimWords (fun _ => by rfl) (by nofun) (by rfl)) fun _ _ _ q => ⟨by rw [show _ = _ from q.2.2], q.1 ▸ rfl⟩).took w₁.sure) ?_
  rintro _ ⟨o₂, _⟩ _ ⟨w₂, rfl, -, e, -, e₂⟩; dsimp only at w₂ e e₂; subst e
  refine hp_bind (hp_lift (hp_of (wp_claim g₁.fine (by unfold SecretV.Linear at linear; linear)) fun _ s₃ ⟨g₃, _⟩ => ?_))
  have w₃ := Took.gains w₂.sure g₃
  refine hp_mono ((Exact.serves exact_closeWords fun _ _ _ q => ⟨by rw [show _ = _ from q.2], q.1 ▸ rfl⟩).took w₃.sure) ?_
  rintro _ ⟨o₄, _⟩ _ ⟨w₄, rfl, -, e, e₄⟩; dsimp only at w₄ e e₄ ⊢; subst e
  refine ⟨rfl, by rw [e₄, e₂], g₃.pending.trans g₁.pending, fun μ => ∑ z ∈ range 2, k z * tieTerm μ t x blocks (w.at μ) z,
    (((w₁.trans w₂).trans w₃).trans w₄).congr fun _ _ μ _ _ => ?_, fun μ folds gaps => sum_eq_zero fun p m => ?_⟩
  · rw [← tieTerm_sum held (of_decide_eq_true fit) (fun row m => hR [row] (.cons m .nil)) fun e m => hW [e] (.cons m .nil)]; simp; ring
  · rw [tieTerm_gap p fun i lt => folds 0 two_pos _ (Nat.add_lt_add_left lt _), ← fold_rows held,
      sum_eq_zero fun row n => by rw [gaps p (mem_range.1 m) row (mem_range.1 n), mul_zero], neg_zero, mul_zero]
theorem serves_testStack : Serves A (testStack.V i) o s L 0 0 fun _ o' s' _ =>
    o' = { o with words := o'.words, stack := o'.stack } ∧ s'.pending = s.pending := serves_took fun sure => by
  let _ := A.judge
  unfold testStack.V; hp_step
  cases laid : o.stack[i]!.laid with
  | none => exact hp_pure (hp_pure ⟨.refl sure, rfl, rfl⟩)
  | some q =>
  simp only [Option.toList, List.forIn_cons, List.forIn_nil]
  hp_step
  obtain ⟨cover, rows, share, ending, fresh⟩ := of_decide_eq_true ‹_›
  obtain ⟨D₀, μ₀, fine⟩ := sure.shape
  have held := inside_of_rows rows; have mem := stack_mem held; have zf := (fine.stack.1 _ mem).1
  obtain ⟨xf, two, whole, dvd, -⟩ := zf.oracle rows
  obtain ⟨picks, -, shape, a, picks', shape', folded⟩ := zf.laid q laid
  have linear : q.1.Linear := folded ▸ foldedRows_linear picks picks'
  obtain ⟨b₀, m₀, -⟩ := covered cover (Nat.pos_of_ne_zero rows)
  obtain ⟨g, on⟩ := Option.isSome_iff_exists.1 (zf.blocks.2 (List.ne_nil_of_mem m₀)).2
  rw [Option.isNone_iff_eq_none] at share
  have right h (D : Decoding) μ u := And.intro ((sure.fine h D μ u).2.answered.2.2.2 _ mem) (((sure.fine h D μ u).2.stack _ mem).2 q laid)
  have w₁ := Took.put (z := { o.stack[i]! with blocks := [], laid := none, onFold := none, tested := true }) held sure rfl (fun _ _ => ending) (fun _ => id)
    fun _ _ _ u f r => ⟨{ f with blocks := ⟨nofun, fun h => absurd rfl h⟩, tied := fun _ _ _ _ => nofun, laid := nofun, shared := by simp [share]
                                 live := (u.plain · |>.elim) }, ⟨r.1, nofun⟩, fun t => ⟨t.1, by simp [share], nofun⟩⟩
  refine hp_changeStack (hp_bind (hp_lift (hp_of (wp_claim fine.state.1 (by obtain ⟨ι, e⟩ := picks; simp only [e]; linear)) fun _ s₁ ⟨g₁, _⟩ => ?_)))
  have w₂ := (w₁.trans (.gains w₁.sure g₁)).congr (δ' := fun _ _ => 0) fun h D μ u _ => by
    have e := laid_worth (g := g) (y := q.2.at μ) whole fun f m card lt j lt' => by
      rw [← (right h D μ u).2 f m _ (Nat.add_lt_add_left (by have := Nat.mul_div_le o.stack[i]!.oracle.code.length c; nlinarith) _), folded]
      exact (foldedRows_entry (interleaved := false) shape shape' dvd lt lt').symm
    simp only [Stack.V.worth, on, Option.get!_some, Option.elim] at e ⊢
    rw [e]; exact (by intros; ring : ∀ a b : F, 0 = 0 + b - (a + b) + a) _ _
  refine hp_bind (hp_lift (hp_mono (hp_tested w₂.sure (sure.opening.2 _ mem rows) xf linear zf.blocks.1 right ?_) fun _ _ _ h =>
    hp_bind (hp_lift (hp_mono h fun _ _ _ h => hp_bind (hp_lift (hp_mono h fun _ _ _ h => hp_bind (hp_lift (hp_mono h fun _ _ _ h => hp_bind (hp_lift h)))))))))
  intro s₂ L₂ w₃ pending
  have none := And.intro ((w₂.trans w₃).congr (δ' := 0) (by simp)) (pending.trans g₁.pending)
  refine hp_ite (fun pos => ?_) fun no => hp_pure (hp_pure (hp_pure ⟨none.1, rfl, none.2⟩))
  hp_step
  obtain tie | ⟨t, tie⟩ := o.tie.eq_none_or_eq_some <;> rw [show (o.put i _).tie = _ from tie]
  · exact hp_pure (hp_pure (hp_pure (hp_pure ⟨none.1, rfl, none.2⟩)))
  simp only [List.forIn_cons, List.forIn_nil]
  hp_use hp_batchIn w₃.sure linear zf.blocks.1
  rintro _ ⟨o₄, s₄⟩ _ ⟨rfl, e, p₄, δ, w₄, zero⟩; hp_step
  exact ⟨(none.1.trans w₄).congr fun h D μ u owes => by
    simp [zero μ (right h D μ (w₃.after.allows h D μ u).1).2 fun p m row lt => ((owes.stack _ mem).2.2 fresh row lt).2 pos _ tie p m], by rw [show o₄ = _ from e]; rfl, p₄.trans none.2⟩
end Readable.Direct
