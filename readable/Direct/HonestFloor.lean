-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The pages under the descent, with the honest prover. -/
import Direct.HonestGround
import Direct.HonestMove
import Direct.HonestRing
import Direct.FloorMove
import Direct.IndexStage
import Direct.Ground
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting] {A : Aim} {a : Spot'} {light : Prop} {y : Owing} {K : Readings} {w : All × Ledger} {r : Rider} {β : Type}
theorem Makes.sure [Judge] {m : V β} {Q s} (h : Makes m Q) (fine : s.Fine) : wp m s fun b s' => Gains s s' 0 ∧ Q b := fun g k u => by
  have := h _ s k rfl
  change Judge.holds g (m k s); generalize m k s = t at this
  induction this with
  | leaf p => obtain ⟨_, _, le, q, rfl⟩ := p; exact u _ _ ⟨fine.more le, q⟩
  | fail => exact Judge.fail
  | any _ ih => exact Judge.any ih
  | given _ ih => exact Judge.given ih
namespace Firm
theorem rows {t p q} (h : Firm a light y K w r) :
    A.walk.go (rowValues.V t p q) w fun z w' => Firm a light y ((z, t.slab.read cardCount (p · * q ·)) :: K) w' r := by
  let _ := A.judge
  obtain ⟨ν, past, b, c, n⟩ := h; obtain ⟨⟨S, B, d, i, o, s⟩, L⟩ := w; obtain ⟨_, _, fine⟩ := b.sure.shape
  unfold rowValues.V Table.newRowValues.V keep.V; change hp A _ _ _ _
  hp_sure wp_newSecret fine.state.1
  rintro z s' ⟨g, shape, whole, odd, new, fixed⟩
  replace new (m : s.Fixed z.key) := m.1.not_ge new
  replace fixed : s'.Fixed z.key := ⟨fixed, fun m => Nat.not_even_iff.2 odd (fine.pending _ (g.pending ▸ m)).1⟩
  hp_step
  let x : RowValues.V := ⟨t, z, (p · * q ·), false⟩
  refine (fun (S' : Stages.V) (e : S' = { S with rowValues := S'.rowValues }) (has : ∀ id y, S'.Has id y ↔ S.Has id y ∨ id = t.id ∧ y = x) =>
    show Firm a light y ((x.z, x.read) :: K) ((S', B, d, i, o, s'), L) r from ?_) _ rfl fun id y => ?_
  swap; · change (∃ l ∈ (S.rowValues.alter t.id _)[id]?, _) ↔ (∃ l ∈ S.rowValues[id]?, _) ∨ _
          rw [Assoc.get?_alter]; split <;> rename_i e; · subst e; cases S.rowValues[t.id]? <;> simp [x]
          simp [e]
  obtain ⟨u, v, f, l⟩ := sure_gains b.sure g; obtain ⟨p', b'⟩ := b.below (light := light) u v f fun _ => l
  let ν' h := Function.update (ν h) z.key (x.read (L.tables h))
  have keep h k (m : s.Fixed k) : ν' h k = ν h k := Function.update_of_ne (by rintro rfl; exact new m) ..
  obtain ⟨h, -⟩ := b.sure.some
  have one id y (m : S.Has id y) : z.key ≠ y.z.key := fun e => new (e ▸ ((b.rows _ _ m).2.1 h).z.2.2.1)
  have step : Spot'.Past ⟨_, L, ν⟩ ⟨(S', B, d, i, o, s'), L, ν'⟩ light := { p' with S := e, rows := fun _ _ m => (has ..).2 (.inl m), odd := keep }
  refine ⟨ν', past.trans step, { b' with rows := fun id y m => ?_ }, fun h D μ m t => ?_,
    List.forall_mem_cons.2 ⟨⟨_, x, (has ..).2 (.inr ⟨rfl, rfl⟩), rfl⟩, fun q m => let ⟨i, x, u, v⟩ := n q m; ⟨i, x, step.rows _ _ u, v⟩⟩⟩
  · obtain m | ⟨rfl, rfl⟩ := (has ..).1 m
    · exact ⟨(b.rows _ _ m).1, fun h => { (b'.rows id y m).2.1 h with means := (keep h _ ((b.rows id y m).2.1 h).z.2.2.1).trans ((b.rows id y m).2.1 h).means },
        fun _ _ n e => ((has ..).1 n).elim ((b.rows _ _ m).2.2 _ _ · e) fun n => (one _ _ m (n.2 ▸ e.symm :)).elim⟩
    · exact ⟨rfl, fun _ => ⟨⟨whole, odd, fixed, shape⟩, Function.update_self ..⟩, fun _ _ n e => ((has ..).1 n).elim (one _ _ · e |>.elim) (·.2.symm)⟩
  · exact (holds_gains (b.sure.fine h D μ m.1).1 g).2 ((add_zero (_ : F)).symm ▸ c h D μ (step.means m) t)
theorem claim {z m f} (mem : (z, m) ∈ K) (lin : IsLinearMap F f) (h : Firm a light y K w fun θ => r θ + f (m θ)) :
    A.walk.go (fromP (V.claim z f 1)) w fun _ w' => Firm a light y K w' r := by
  let _ := A.judge; have ⟨_, _, _, _, n⟩ := h; obtain ⟨_, x, has, ⟨⟩⟩ := n _ mem
  refine h.onP fun _ p b s => ?_
  obtain ⟨g, -⟩ := b.sure.some; have fine := (b.rows _ _ has).2.1
  refine hp_of (wp_claim s (by rwa [(fine g).z.1])) fun _ _ u => ⟨rfl, _, u.1, r, fun g D μ m _ => ?_, id⟩
  rw [SecretV.at, (fine g).z.1, m.2 _ (Nat.odd_iff.2 (fine g).z.2.1) u.2, ← p.tables, ← (fine g).means]; simp
theorem defer {x : TermV} (good : x.Good) (h : Firm a light y K w fun θ => r θ + x.val θ [] 0) :
    A.walk.go (fromD (deferTerm.V x)) w fun _ w' => Firm a light y K w' r := by
  let _ := A.judge
  obtain ⟨ν, past, b, c, n⟩ := h; obtain ⟨⟨S, B, d, i, o, s⟩, L⟩ := w; obtain ⟨_, _, fine⟩ := b.sure.shape
  refine hp_lift (hp_lift (hp_of (wp_deferTerm good b.d.1 fine.state.1) ?_))
  rintro _ _ ⟨d', s', δ, rfl, ok, q, e, g, tot⟩
  obtain ⟨u, v, f, l⟩ := sure_gains b.sure g; obtain ⟨p', b'⟩ := b.below (light := light) u v f fun _ => l
  refine ⟨ν, past.trans { p' with d := ⟨q, e⟩ }, { b' with d := ⟨ok, q ▸ b'.d.2⟩ }, fun z D μ m t => (holds_gains (b.sure.fine z D μ m.1).1 g).2 ?_, n⟩
  convert c z D μ (p'.means m) t using 1
  simp only [QueryState.V.owed, Low.d, q]; linear_combination tot (a.L.tables z)
theorem floor : @Floor _ A.walk (Firm a light y) False := letI := A.judge; @Floor.mk _ A.walk _ _
  (fun m h => h.idle fun _ f => hp_of (m.sure f) fun _ _ q => ⟨rfl, q⟩)
  (fun h => h.onP fun _ _ _ f => hp_of (wp_addKnown f) fun _ _ g => ⟨rfl, _, g, _, fun _ _ _ _ _ => rfl, id⟩)
  rows claim (.imp fun _ q => ⟨q.1, q.2.1, q.2.2.1, nofun⟩) defer
  (fun h => A.walk.mono (h.idle (P := fun _ => True) fun _ f => hp_foretell fun _ => ⟨rfl, .refl f, trivial⟩) fun _ _ q => ⟨q.2, nofun⟩)
  (fun h => A.walk.mono (h.idle (P := fun _ => True) fun _ f => hp_wp fun _ _ a => a _ _ ⟨rfl, (Gains.refl f).to_at .., trivial⟩) fun _ _ q => q.2)
  (fun _ h => A.walk.mono (h.idle (P := fun _ => True) fun _ f => hp_wp (wp_eqCoins_all fun _ _ _ => ⟨rfl, (Gains.refl f).to_at .., trivial⟩))
    fun _ _ q => ⟨q.2, nofun⟩)
  fun _ _ plain h => A.walk.mono h.operands fun _ _ q => q.1.serves (serves_move fun g g' e n _ i _ l _ => congrFun ((q.2 n i).2 g g' e) l)
    fun _ _ _ _ _ _ _ f => ⟨fun _ => f.2.1.light, _, fun _ _ _ _ _ _ => by
      simp only [(q.2 _ _).1, ← totals_eq, ← rests_eq f.2.2.2]; exact add_right_comm .., fun k => ⟨_, f.2.2.2.leaves, nofun, k⟩⟩
theorem rings {wholes ys u} (t : Tested wholes ys u) (small : ∀ g, a.L.good g → ∀ z ∈ wholes, ∀ η, InRange η →
    Small (2 ^ z.2) (z.1.val (a.L.tables g) (z.1.axes.map η))) : @Rings _ A.walk (Firm a light y) (Firm a light y) ys u := fun _ _ _ h =>
  A.walk.mono h.operands fun _ w q => have e g : w.2.mind.wholes g = (u · (a.L.tables g) [·, ·, ·, ·]) := by delta Mind.wholes; simp only [(q.2 _ _).1]
    q.1.serves (serves_ringTest (q.2 0 · |>.2) fun g m => e g ▸ (t.each (P := fun n _ => Small (2 ^ n)) fun _ _ => ⟨0, by simp, by simp, by simp⟩).2
      (small g (let ⟨_, p, _⟩ := q.1; p.after.le.good g m))) fun _ _ _ _ _ _ _ f =>
      ⟨fun _ => f.2, _, fun g _ _ _ _ _ => by rw [e, ← ringTerm_eq]; exact (add_zero _).symm, fun k => ⟨f.1, k⟩⟩
/-- A step of O that leaves the claim. -/
theorem pass {m : OV β} {facts} (h : Firm a light y K w r) (step : Serves A m w.1.2.o w.1.2.s w.2 0 0 facts)
    (l : light → ∀ x o s L, facts x o s L → w.1.2.o.Light w.1.2.s w.2 o s L) :
    A.walk.go (fromO m) w fun x w' => facts x w'.1.2.o w'.1.2.s w'.2 ∧ Firm a light y K w' r :=
  h.serves step fun _ _ _ _ _ _ _ f => ⟨(l · _ _ _ _ f), r, fun _ _ _ _ _ _ => rfl, fun k => ⟨f, k⟩⟩
end Firm
/-- Any later state, also behind stages. -/
def Spot'.Since (a : Spot') (o : Oracles.V) (s : State) (L : Ledger) : Prop :=
  ∀ h (D : Decoding) μ, L.Allows h D μ → a.L.Allows h D μ ∧ a.o.Later μ a.s μ o s
theorem Firm.since (h : Firm a light y K w r) : a.Since w.1.2.o w.1.2.s w.2 := let ⟨_, p, _⟩ := h; p.after.allows
variable (A) in
/-- From a on, take claims rows of the tensors T, and close changes no claim. -/
structure Supplies (T : Hid → Values) (take : ℕ → ArrV → ArrV → Option ArrV → OV Unit) (close : OV Unit) (a : Spot')
    (tree : Option Readable.Tree := none) : Prop where
  take : ∀ o s L, a.Since o s L → ∀ part (u v : ArrV) n m {l}, u.shape = [cardCount, n] → v.shape = [m] → Serves A (take part u v l) o s L
    (fun h _ => ∑ card ∈ range cardCount, ∑ i ∈ range n, ∑ j ∈ range m, u [card, i] * v [j] * limbed l (T h) part (m * (n * card + i) + j)) 0 fun _ => o.Light s L
  close : ∀ o s L, a.Since o s L → Serves A close o s L 0 0 fun _ => o.Light s L
  tile : ∀ t ∈ tree, ∀ o s L, a.Since o s L → ∀ (θ : Hid → Tabs F) n x, (θ · n) = T → ClaimOn n x →
    Serves A (Tree.claim.V t x) o s L (fun h _ => x.val (θ h) [] 0) 0 fun _ => o.Light s L
namespace Supplies
variable {T take close tree}
theorem later {b : Spot'} (h : Supplies A T take close a tree) (l : a.Since b.o b.s b.L) : Supplies A T take close b tree :=
  have k o s L (g : b.Since o s L) : a.Since o s L := fun x D μ u => let ⟨p, q⟩ := g x D μ u; (l x D μ p).imp_right (later_trans · q)
  ⟨fun _ _ _ g => h.take _ _ _ (k _ _ _ g), fun _ _ _ g => h.close _ _ _ (k _ _ _ g), fun t m _ _ _ g => h.tile t m _ _ _ (k _ _ _ g)⟩
theorem takes {number} (h : Supplies A (a.L.tables · number) take close a tree) : @Takes _ A.walk (Firm a light y) number take :=
  fun _ _ _ _ _ _ r _ _ u v g => g.serves (h.take _ _ _ g.since _ _ _ _ _ u v) fun _ _ _ _ _ _ _ l =>
    ⟨fun _ => l, r, fun _ _ _ _ _ _ => add_zero _, id⟩
theorem tiles {n} (h : Supplies A (a.L.tables · n) take close a tree) : ∀ t ∈ tree, @TakesTiled _ A.walk (Firm a light y) n (Tree.claim.V t) :=
  fun t m _ _ r _ u g => g.serves (h.tile t m _ _ _ g.since _ _ _ rfl u) fun _ _ _ _ _ _ _ l => ⟨fun _ => l, r, fun _ _ _ _ _ _ => add_zero _, id⟩
theorem closes (h : Supplies A T take close a tree) (g : Firm a light y K w r) : A.walk.go (fromO close) w fun _ w' => Firm a light y K w' r :=
  A.walk.mono (g.pass (h.close _ _ _ g.since) fun _ _ _ _ _ => id) fun _ _ => And.right
end Supplies

/-! ## Start and end -/
variable {i : IndexState.V} {o : Oracles.V} {s : State} {L : Ledger} {spare least : ℕ} {d : Descent.V} {ν}
theorem hp_toDelegation {m : FV β} {Q} (h : @Goes A.walk _ m (Descent.start.V least) (All.start spare i o s, L) fun x d w =>
    Descent.empty.V d → w.1.Empty → Q x w.1.2.2.2 w.2) : hp A (toDelegation.V m least spare) (i, o, s) L Q := by
  let _ := A.judge; unfold toDelegation.V runToEnd.V
  iterate 3 refine hp_bind (hp_run ?_)
  refine hp_then h fun y ⟨_, _, _, _, _, _⟩ _ k => ?_
  repeat first | refine hp_bind ?_ | refine hp_pure ?_ | refine hp_lift ?_ | refine hp_wp (wp_require fun _ => ?_)
  exact k ‹_› ⟨‹_›, ‹_›, ‹_›⟩
theorem Spot'.claim_empty (e : a.w.Empty) : a.Claim y ↔ ∀ h (D : Decoding) μ, a.Means h D μ → a.L.valid h → a.o.Holds μ a.s (y h D μ) := by
  simp only [Spot'.Claim, QueryState.V.owed_empty e.2.2, add_zero]
theorem base_start (h : o.Sure s L) (t : L.Settled L.tables) : Spot'.Base ⟨.start spare i o s, L, ν⟩ := ⟨h, t, queries_start, nofun⟩
theorem Firm.exit (h : @StandsOn _ A.walk (Firm a light y) d w 0) (e : Descent.empty.V d) :
    ∃ ν, let b : Spot' := ⟨w.1, w.2, ν⟩; a.Past b light ∧ b.Base ∧ b.Claim y :=
  h.2.2.imp fun _ q => ⟨q.1, q.2.1, by simpa only [owed_empty e, Pi.zero_apply, add_zero] using q.2.2.1⟩
/-- The tables change, but not those with open row values. -/
theorem Spot'.Base.think {f} (h : a.Base) (same : ∀ name ∈ ["secret", "written", "rows"], (f a.L.mind).get name = a.L.mind.get name)
    (t : a.L.Settled (a.L.think f).tables) (old : ∀ id x, a.w.1.Has id x → ∀ g, x.read ((a.L.think f).tables g) = x.read (a.L.tables g)) :
    let b : Spot' := ⟨a.w, a.L.think f, a.ν⟩; b.Base ∧ a.Since b.o b.s b.L ∧ (a.Claim y → b.Claim y) :=
  have ⟨u, g, _⟩ := sure_think h.sure same
  ⟨⟨u, t.mono g.le, h.d, fun id x m => (h.rows id x m).imp_right <| .imp_left fun k z => { k z with means := (k z).means.trans (old id x m z).symm }⟩,
    fun _ _ _ m => ⟨g.allows m, later_refl⟩, fun c z D μ m => c z D μ ⟨g.allows m.1, m.2⟩⟩
end Readable.Direct
