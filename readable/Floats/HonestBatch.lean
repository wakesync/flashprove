-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch in bf16, for the honest prover. -/
import Floats.Batch
import Floats.HonestRun
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL hiding State
variable [Setting] {A : Aim} {L : Ledger} {o : Oracles.V}
theorem Supplies.congr {T T' take close a} (h : Supplies A T take close a) (e : ∀ x, a.L.path x → ∀ l, limbed l (T' x) = limbed l (T x)) :
    Supplies A T' take close a := by
  let _ := A.judge
  refine ⟨fun o s L p part u v n m l a b sure => hp_mono (h.take o s L p part u v n m a b sure) ?_, h.close, nofun⟩
  rintro _ _ _ ⟨a, b, c, d, k⟩
  exact ⟨a, b, c, d, fun x D μ y => by simpa only [e x (p x D μ (b.allows x D μ y).1).1.path] using k x D μ y⟩
namespace Dy
open Spec List Bfloat Readable.Bfloat
variable [M : Bfloat] {Q : Readable.Seating.V} {own : String → Own} {b : Branch} {met held G T}
omit M in
theorem goes_run' {β} {m : YV β} {x y d w Q} (h : hp A m (x, y, d, w) L fun b p L => Q b p.2.2.1 (p.2.2.2, L)) :
    @Goes A.walk _ ((m.run' x).run' y) d (w, L) Q := letI := A.judge
  (hp_state (Q := fun b p L => Q b p.1 (p.2, L))).1 (hp_run' (hp_run' h))
/-- **The prover's tables exist.** -/
theorem Billed.fulfils {kept S r n marks plans σ} (B : Billed kept S r n b met held G T marks plans) (heard : Relays Q G T)
    (one : b.Format (Bfloat.weightsIn (σ wts))) {a} (some : Rolled Q (σ 14) a) (s : ServesIf held b (Bfloat.weightsIn (σ wts)) (guardIn (σ guardWts)) (Rolled Q (σ 14))) :
    ∃ θ, Fulfils Q (kept, plans, S) σ θ := by
  obtain ⟨θ', e⟩ := Shelves.exists_hold B.stock.1 fun q => Bfloat.stocked (σ wts) (σ guardWts) (q.2, q.1)
  have hold : kept.Hold _ _ (bitsOnly θ') := fun q m => by rw [← e q m]; rfl
  obtain ⟨_, -, k⟩ := B.renders hold tame_up (fun _ _ => rfl) one
  obtain ⟨Θ, tame, off, filled, meets, short, told⟩ := k.honest _ _ some
    (s.imp fun _ x => ⟨x.1, x.2.1, fun a y => (x.2.2 a y).imp_left (.imp_right (Bridge.hold_append · fun _ _ => ⟨nofun, nofun, nofun⟩))⟩)
  have R := B.ready hold; have each := (B.staged 0 True).1.each
  have neat y (m : y ∈ closings plans) := let ⟨x, c, u⟩ := mem_flatMap.1 m; let ⟨_, _, z⟩ := each x c
    Ruled.V.Full.neat ⟨filled y m, (meets x c).closing y u⟩ (R.plated.tables y m).1 ((z.closing y u).1 ▸ R.cards) tame
  let θ i := if i ∈ ids (closings plans) then tabsP Θ i else bitsOnly θ' i
  have low i (h : i < largest (kept.map (·.1)) + 1) : i ∉ ids (closings plans) := fun m =>
    let ⟨y, c, e⟩ := mem_map.1 m; h.not_ge (e ▸ (R.plated.tables y c).2.1)
  replace hold : kept.Hold _ _ θ := fun q m => (if_neg (low _ (Nat.lt_succ_of_le (Ring.le_largest (mem_map_of_mem m))))).trans (hold q m)
  have is : up S.named θ = Θ := funext fun i => by
    by_cases m : i ∈ ids (closings plans); swap; · exact (up_congr (if_neg m)).trans (off i m).symm
    exact (up_congr (if_pos m)).trans (let ⟨y, c, e⟩ := mem_map.1 m; e ▸ up_down (R.off (R.plated.tables y c).2.1) (neat y c).2)
  replace R := B.ready hold
  refine ⟨θ, hold, ⟨fun i l e => ?_, fun y m => neat_congr (neat y m).1 (if_pos (mem_map_of_mem m)), is ▸ meets, (R.one one).2, (R.one one).1,
    is ▸ short, R.whole⟩, fun o m own a f s => ?_⟩
  · simp only [θ]; split; · exact (tame i l e).imp (fun e => by simp [tabsP, e]) fun e => by simp [tabsP, e]
    unfold bitsOnly; split; exacts [.inl rfl, .inr (by simp_all)]
  obtain ⟨g, k⟩ := heard o own (B.good o m) f; obtain ⟨x, c, u⟩ := mem_flatMap.1 m; obtain ⟨_, _, z⟩ := each x c
  refine ((k Θ a).2 (told a s o m)).congr g (forall_mem_map.2 fun p v j k => ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl
  obtain k | k := mem_append.1 (z.due _ (mem_append_right _ (mem_flatMap.2 ⟨o, u, mem_map_of_mem v⟩)) (toP_tensorReads ▸ k))
  exacts [is ▸ R.whole j k, let ⟨y, c, _, e⟩ := R.hashed z k; (if_pos (e ▸ mem_map_of_mem c)).symm]
theorem completes_body [Unclassed] (C : Computes b met held {} G T function.V) (heard : Relays Q G T) (fit : Bfloat.Fit ∧ guardFits)
    (cards : M.cards = cardCount) (format : ∀ w, b.Format w → whole.Format w) (lines : whole.ends.lines = volume Model.embeddingLines) (fresh : L.own = {})
    (laid : ∀ q ∈ Bfloat.stock, q.1 ≠ [] ∧ 0 < o.stack[q.2.stack]!.limbs ∧ ∀ h (D : Decoding) μ, L.Allows h D μ → (if q.2.stack = 0 then
      limbsIn q.2 q.1 M.cards run (h.leaves wts) else limbsIn q.2 q.1 8 (2 ^ 20) (h.leaves guardWts)) = stackLimbs o.stack[q.2.stack]! q.2 q.1)
    (filled : ∀ h, L.path h → (b.Format (Bfloat.weightsIn (h.leaves wts)) ∧ ∃ x, Rolled Q (h.leaves 14) x) ∧
      ServesIf held b (Bfloat.weightsIn (h.leaves wts)) (guardIn (h.leaves guardWts)) (Rolled Q (h.leaves 14)))
    (aim : Caters A Q own L) : Completes A (body.V Q own) (own "verdict") o L := by
  intro least spare widest lastMasks i s O _; let _ := A.judge
  refine goes_run' ?_; unfold Bfloat.stages.V; dsimp only [LiftSem.lift, id]; hp_step
  refine hp_of (M := YV) (wp_declared (w := (_, (All.start spare i o s).2)) C fit cards format lines) fun kept _ h => ?_
  refine hp_bind (hp_of h ?_)
  rintro ⟨marks, plans⟩ _ ⟨S, r, n, rfl, le, B⟩; hp_step
  replace B := B (of_decide_eq_true ‹_›)
  refine hp_of (M := YV) (wp_register (w := All.more (_, (All.start spare i o s).2) _ n)) ?_; rintro _ _ ⟨c, rfl, filed⟩
  obtain ⟨R₀, since⟩ := O.rest (A := A) (least := least) (spare := spare) (widest := widest) (lastMasks := lastMasks) le
    (f := Mind.tablesBy (Fulfils Q (kept, plans, S))) (fun _ e => Function.update_of_ne e ..)
    fun _ _ u => funext fun _ => by simp [Ledger.tables, Ledger.think, Mind.tablesBy, u.leaves]
  set a₀ : Spot' := ⟨_, L.think (Mind.tablesBy (Fulfils Q (kept, plans, S))), 0⟩
  have full h (p : L.path h) : Fulfils Q (kept, plans, S) h.leaves (a₀.θ h) := let ⟨⟨x, _, y⟩, z⟩ := filled h p; Offer.pick_spec (B.fulfils heard x y z)
  obtain ⟨θ, hold⟩ : ∃ θ, Shelves.Hold kept 0 0 θ := Shelves.exists_hold B.stock.1 fun q => bitsOnly (fun _ => Bfloat.stocked 0 0 (q.2, q.1)) 0
  let X : Bill := { Shelves.bill kept plans S n θ (b.Format (Bfloat.weightsIn 0)) with stack := o.stack.map fun z => (z.oracle, z.width, z.limbs) }
  have R : X.Ready := { B.ready hold with }
  obtain ⟨staged, roots⟩ := B.staged θ X.One
  have weights j (k : (c j).isSome) : j ∈ X.weights := let ⟨x, e⟩ := Option.isSome_iff_exists.1 k; mem_map.2 ((filed j x e).imp fun _ => .imp_right (·.1))
  have rest : Poised A (· < n) S.named ⟨[], [], [], [], [], [], ()⟩ { Descent.start.V least with commitments := c } a₀ ⟨{i | i < n}, 0, 0⟩ := by
    refine ⟨?_, R₀.idle, ⟨forall_mem_nil _, forall_mem_nil _, forall_mem_nil _⟩, rfl, { R₀.fine with }, rfl, fun j x e => ?_,
      fun j k => (Ring.le_largest (weights j k)).trans_lt R.low.1, forall_mem_nil _, fun j lt => ⟨lt, lt, fun _ _ _ _ e => ?_,
      fun g p => (full g p).2.1.bits j⟩, fun k m => (fresh ▸ m : ({} : Lates).spent k).elim, forall_mem_nil _⟩
    · simp only [Pi.zero_apply, add_zero]; exact R₀.stands
    · obtain ⟨q, m, rfl, rfl⟩ := filed j x e; obtain ⟨x, y, z⟩ := laid _ (B.stock.2 q m)
      exact (supplies_cutOff x y fun g D μ u => z g D μ (since g D μ u)).congr fun g p l => by rw [(full g p).1 q m, limbed_bits, ← cards]; rfl
    · exact congrArg (fun σ => Offer.pick σ Offer.joined (Fulfils Q (kept, plans, S) σ) j) e
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_mono (rest.hashTables fun t m => let ⟨z, a, _, e⟩ := B.marks t m
    (congrArg (·.id) e).symm.trans_lt (R.low.2.1 z a)) fun _ w L₁ ⟨ν, g, on, _, h⟩ => ?_))))
  refine hp_then (Bill.Stride.loop (τ := a₀.θ) (L₀ := a₀.L) R ⟨⟨B.sited, rfl, B.kinds, fun z p => (full z p).2.1⟩, aim, fun z p u m => (full z p).2.2 u m own⟩
    (.start h weights (Bill.Since.far ⟨le_rfl, fun _ _ _ => rfl, le_rfl, fun _ _ _ => (⟨·, rfl⟩)⟩ on.far) ⟨B.between.later on.count, on.count, by simp [B.none], ⟨[], rfl, nofun⟩,
      fun _ => .inl, Subset.refl _, fun _ => .inl⟩ B.none) staged (Subset.refl _) fun x m => ⟨roots x m, fun z k f => (heard z own (B.good z (mem_flatMap.2 ⟨x, m, k⟩)) f).1⟩) ?_
  rintro cs ⟨p, y, d, w⟩ L₂ ⟨le, h, sent⟩; obtain ⟨ν, g, h, u⟩ := h.poised
  unfold endBatch.V
  refine hp_bind (hp_lift (hp_get (hp_bind (hp_lift (hp_lift (hp_then h.ending fun _ _ _ k => hp_then k fun _ _ _ k => hp_then k ?_))))))
  rintro _ ⟨d', w'⟩ L₃ ⟨ν, g, far, k⟩; have le' := far.grown.le; hp_step
  obtain ⟨a, b⟩ := of_decide_eq_true ‹_›
  exact ⟨fun z p x v => pleased (sent.imp fun _ _ => .mono le') (fun z p => aim z (on.grown.le.good z ((le.trans le').good z p))) p v (isPerm_iff.1 a) b,
    fun z D μ p => ((u.far far).kept z D μ p).imp_left (since z D μ), ν, g, fun x y => (k y).imp_right (· x)⟩
end Readable.Direct.Dy
