-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch with all kinds, for the honest prover. After Floats/HonestBatch. -/
import Floats.HonestBatch
import Mixed.Batch
import Mixed.HonestRun
import Mixed.Vacated
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Mixed
open KL hiding State
open Spec List Direct Dy Dy.Bfloat Dy.Mixed Model
open Readable.Bfloat hiding weightsIn stock
variable [Setting] [Unclassed] [M : Mixed] {A : Aim} {L : Direct.Ledger} {o : Oracles.V} {own' : String → Own}
theorem wp_bits [Judge] {oracle part n sides d} {w : All} (low : ∀ k ∈ w.2.s.pending, k < 2 * w.2.s.count) :
    wp (giveBits.V oracle part n sides) (⟨[], [], [], none, default, default, false, [], [], none⟩, d, w) fun _ p => ∃ b k,
      p = (⟨sides, [], [], some (oracle, part), b, default, false, [], [], none⟩, d, w.more w.2.d.links k) ∧ w.2.s.count ≤ k ∧
      cardCount ∣ n ∧ b.Own p.2.2.2.s [n] := by
  unfold giveBits.V; wp_steps; rename_i dvd
  refine wp_bind (wp_fresh fun k le => wp_pure (wp_modifyGet ⟨_, k + 1, rfl, le.trans (Nat.le_succ _), of_decide_eq_true dvd, ⟨k, rfl⟩,
    ⟨show 2 * k + 1 < 2 * (k + 1) by omega, fun m => (low _ m).not_ge ((Nat.mul_le_mul_left 2 le).trans (Nat.le_succ _))⟩, rfl, rfl⟩))
omit M in
theorem rest_at {i s n f least spare widest lastMasks} (ν) (O : Direct.Opens i o s L) (le : s.count ≤ n) (e : ∀ k ≠ "table", (f L.mind).get k = L.mind.get k)
    (t : L.Settled (L.think f).tables) : let a : Spot' := ⟨({ Stages.start.V spare with widest, lastMasks }, (All.start spare i o { s with count := n }).2), L.think f, ν⟩
    Resting A a ⟨{i | i < n}, 0, 0⟩ (Descent.start.V least) a ⟨{i | i < n}, 0, 0⟩ ∧ ∀ h D μ, a.L.Allows h D μ → L.Allows h D μ := by
  intro a; obtain ⟨_, _, u⟩ := O.sure.shape; have gains := u.state.1.more le
  obtain ⟨base, since, claim⟩ := Spot'.Base.think (a := ⟨a.w, L, ν⟩) (f := f) (y := 0) { base_start (spare := spare) (i := i) (ν := ν) (sure_gains O.sure gains).1
    fun _ _ _ => funext fun _ => by simp [Ledger.tables, O.blank.1] with } (fun k m => e k (by rintro rfl; simp at m)) t nofun
  have no q (m : q ∈ i.signs) : False := by simp [O.signs] at m
  have steady : a.Steady ⟨{i | i < n}, 0, 0⟩ := ⟨base, ⟨⟨⟨nofun, nofun, nofun, nofun, .nil⟩, nofun, fun _ => nofun, nofun, nofun, nofun, .nil, fun _ => .inl rfl⟩,
    fun _ _ _ _ _ => ⟨by simp [a, All.start, Binary.start.V, Binary.V.worthAt, Binary.V.worth, termsWorth, Binary.V.onBits], by simp [a, All.start, Binary.start.V, Binary.V.Bits]⟩⟩, nofun,
    ⟨{ O.fine with signs q m := (no q m).elim }, fun h D μ u => (O.holds h D μ (since h D μ u).1).2⟩, fun q m => (no q m).elim,
    fun _ => id, ⟨.nil, nofun⟩, fun _ _ _ => by simp [a, Ledger.think, e, O.blank.2], rfl⟩
  refine ⟨⟨.refl base, ⟨steady, ?_⟩, ⟨by simp [a, Stages.start.V], fun _ _ ⟨_, m, _⟩ => (nomatch m), by simp [a, Stages.start.V],
    by simp [a, Stages.start.V, Stages.V.Riding], nofun⟩, ⟨nofun, nofun, nofun, nofun, rfl⟩, rfl, fun _ _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m)⟩, fun h D μ u => (since h D μ u).1⟩
  convert claim fun h D μ u _ => (holds_gains (O.sure.fine h D μ u.1).1 gains).2 ?_ using 4
  · simp [a, All.start, Low.i, Spot'.owing, owed_empty (d := Descent.start.V least) rfl, IndexState.V.owed, O.fine.early O.signs]
  · simpa [QueryState.V.owed_empty (show QueryState.empty.V a.w.2.d from (All.empty_start (spare := spare) (i := i) (o := o) (s := s)).2.2)] using (O.holds h D μ u.1).1
omit M in
theorem goes_run' {β} {m : Ho.YV β} {x y d w Q} (h : hp A m (x, y, d, w) L fun b p L => Q b p.2.2.1 (p.2.2.2, L)) :
    @Goes A.walk _ ((m.run' x).run' y) d (w, L) Q := letI := A.judge
  (hp_state (Q := fun b p L => Q b p.1 (p.2, L))).1 (hp_run' (hp_run' h))
section
variable [Blends] {Q : Readable.Seating.V} {b : Branch} {met held G T}
/-- **The prover's tables exist.** -/
theorem fulfils {kept S r n marks plans σ} (B : Mixed.Billed kept S r n b met held G T marks plans) (heard : Relays Q G T)
    (one : mix.Format (weightsIn (σ wts))) {a} (some : Rolled Q (σ 14) a) (s : ServesIf held b (weightsIn (σ wts)) (guardIn (σ guardWts)) (Rolled Q (σ 14))) :
    ∃ θ, Ho.Fulfils Q (kept, plans, S) σ θ := by
  obtain ⟨θ', e⟩ := Shelves.exists_hold B.stock.1 fun q => Bfloat.stocked (σ wts) (σ guardWts) (q.2, q.1)
  have hold : kept.Hold _ _ (bitsOnly θ') := fun q m => by rw [← e q m]; rfl
  obtain ⟨_, -, k⟩ := B.renders hold tame_up (fun _ _ => rfl) one
  obtain ⟨Θ, tame, off, filled, meets, short, told, homes⟩ := k.honest _ _ some s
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
  refine ⟨θ, .symm ⟨is ▸ homes, hold, ⟨fun i l e => ?_, fun y m => neat_congr (neat y m).1 (if_pos (mem_map_of_mem m)), is ▸ meets, (R.one one).2, (R.one one).1,
    is ▸ short, R.whole⟩, fun o m own a f s => ?_⟩⟩
  · simp only [θ]; split; · exact (tame i l e).imp (fun e => by simp [tabsP, e]) fun e => by simp [tabsP, e]
    unfold bitsOnly; split; exacts [.inl rfl, .inr (by simp_all)]
  obtain ⟨g, k⟩ := heard o own (B.good o m) f; obtain ⟨x, c, u⟩ := mem_flatMap.1 m; obtain ⟨_, _, z⟩ := each x c
  refine ((k Θ a).2 (told a s o m)).congr g (forall_mem_map.2 fun p v j k => ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl
  obtain k | k := mem_append.1 (z.due _ (mem_append_right _ (mem_flatMap.2 ⟨o, u, mem_map_of_mem v⟩)) (toP_tensorReads ▸ k))
  exacts [is ▸ R.whole j k, let ⟨y, c, _, e⟩ := R.hashed z k; (if_pos (e ▸ mem_map_of_mem c)).symm]
end
set_option maxHeartbeats 400000 in
theorem completes_body (s : Suited) (cards : cardCount = 8) (fresh : L.own = {})
    (laid : ∀ q ∈ stock, q.1 ≠ [] ∧ 0 < o.stack[q.2.stack]!.limbs ∧ ∀ h (D : Decoding) μ, L.Allows h D μ → (if q.2.stack = 0 then
      limbsIn q.2 q.1 M.cards Bfloat.run (h.leaves wts) else limbsIn q.2 q.1 8 (2 ^ 20) (h.leaves guardWts)) = stackLimbs o.stack[q.2.stack]! q.2 q.1)
    (filled : ∀ h, L.path h → (blend.Format (weightsIn (h.leaves wts)) ∧ ∃ x, Rolled alone.V (h.leaves 14) x) ∧ ServesIf (Roll.Beyond blend.late blend.more)
      blend.late.toBranch (weightsIn (h.leaves wts)) (guardIn (h.leaves guardWts)) (Rolled alone.V (h.leaves 14)))
    (aim : Caters A alone.V own' L) : Completes A (body.V alone.V own') (own' "verdict") o L := by
  have K := s.blends; simp only [s.mix] at filled; have cards' := K.cards.trans cards.symm
  intro least spare widest lastMasks i s₀ O _; let _ := A.judge
  obtain ⟨_, _, f⟩ := O.sure.shape
  refine goes_run' ?_; unfold Ho.stages.V; dsimp only [Dy.LiftSem.lift, id]; hp_step
  refine hp_of (M := Ho.YV) (Dy.Mixed.wp_declared (w := (_, (All.start spare i o s₀).2))) ?_
  rintro kept _ ⟨r₀, n₀, rfl, le₀, filed, any⟩; change Shelves at kept
  refine hp_bind (hp_of (M := Ho.YV) (wp_opening (Q := fun _ p => ∃ oracle part m z k, Bits kept oracle part m ∧ n₀ ≤ k ∧ cardCount ∣ m ∧
    z.Own p.2.2.2.2.s [m] ∧ p = (_, (_, ⟨sides, [], [], .some (oracle, part), z, default, false, [], [], none⟩), _, All.more _ _ k)) s.fit.1 filed
    fun oracle part m bits => wp_mono (wp_bits fun k u => (f.pending k u).2.trans_le (Nat.mul_le_mul_left 2 le₀))
      fun _ _ ⟨z, k, e, a, b, c⟩ => ⟨_, _, _, z, k, bits, a, b, c, by rw [e]⟩) ?_)
  rintro _ _ ⟨oracle, part, m, z, n₁, bits, le₁, dvd, own, rfl⟩
  refine hp_bind (hp_of (M := Ho.YV) (wp_function (computes s.fit s.even (blend_late.1 ▸ s.data) s.all) s.fit cards' s.lines (filed.later le₁) any) ?_)
  rintro ⟨marks, plans⟩ _ ⟨S, r, n, rfl, le, B⟩; hp_step
  replace B := B (of_decide_eq_true ‹_›)
  refine hp_of (M := Ho.YV) (Dy.Mixed.wp_register (w := All.more (_, (All.start spare i o s₀).2) _ n)) ?_; rintro _ _ ⟨c, rfl, filed, every⟩
  let t := Mind.tablesBy (Ho.Fulfils alone.V (kept, plans, S))
  let σ h := Sides.read (.some (oracle, part)) ((L.think t).tables h)
  let ν h := Function.update (0 : Meanings) z.key fun i => if InBox i [m] then (σ h).val (i.getD 0 0) 0 else 0
  obtain ⟨R₀, since⟩ := rest_at ν O (A := A) (least := least) (spare := spare) (widest := widest) (lastMasks := lastMasks) (le₀.trans (le₁.trans le))
    (f := t) (fun _ e => Function.update_of_ne e ..)
    fun _ _ u => funext fun _ => by simp [Ledger.tables, Ledger.think, t, Mind.tablesBy, u.leaves]
  set a₀ : Spot' := ⟨_, L.think t, ν⟩
  have full h (p : L.path h) : Ho.Fulfils alone.V (kept, plans, S) h.leaves (a₀.θ h) :=
    let ⟨⟨x, _, y⟩, z⟩ := filled h p; Offer.pick_spec (fulfils B heard_alone x y z)
  obtain ⟨θ, hold⟩ : ∃ θ, Shelves.Hold kept 0 0 θ := Shelves.exists_hold B.stock.1 fun q => bitsOnly (fun _ => Bfloat.stocked 0 0 (q.2, q.1)) 0
  let X : Bill := { kept.bill plans S n θ (mix.Format (weightsIn 0)) with stack := o.stack.map fun y : Stack.V => (y.oracle, y.width, y.limbs) }
  have R : X.Ready := { B.ready hold with }
  obtain ⟨staged, roots⟩ := B.staged θ X.One
  have weights j (k : (c j).isSome) : j ∈ X.weights := let ⟨x, e⟩ := Option.isSome_iff_exists.1 k; mem_map.2 ((filed j x e).imp fun _ => .imp_right (·.1))
  have rest : Poised A (· < n) S.named ⟨[], [], [], [], [], [], ()⟩ { Descent.start.V least with commitments := c } a₀ ⟨{i | i < n}, 0, 0⟩ := by
    refine ⟨?_, R₀.idle, ⟨forall_mem_nil _, forall_mem_nil _, forall_mem_nil _⟩, rfl, { R₀.fine with }, rfl, fun j x e => ?_,
      fun j k => (Ring.le_largest (weights j k)).trans_lt R.low.1, forall_mem_nil _, fun j lt => ⟨lt, lt, fun _ _ _ _ e => ?_,
      fun g p => (full g p).1.2.1.bits j⟩, fun k m => (fresh ▸ m : ({} : Lates).spent k).elim, forall_mem_nil _⟩
    · simp only [Pi.zero_apply, add_zero]; exact R₀.stands
    · obtain ⟨q, m, rfl, rfl⟩ := filed j x e; obtain ⟨x, y, z⟩ := laid _ (B.stock.2 q m)
      exact (supplies_cutOff x y fun g D μ u => z g D μ (since g D μ u)).congr fun g p l => by rw [(full g p).1.1 q m, limbed_bits, ← cards']; rfl
    · exact congrArg (fun σ => Offer.pick σ Offer.joined (Ho.Fulfils alone.V (kept, plans, S) σ) j) e
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_mono (rest.hashTables fun t m => let ⟨z, a, _, e⟩ := B.marks t m
    (congrArg (·.id) e).symm.trans_lt (R.low.2.1 z a)) fun _ w L₁ ⟨ν₁, g, on, same, h⟩ => ?_))))
  have fixed : a₀.s.Fixed z.key := ⟨own.2.1.1.trans_le (Nat.mul_le_mul_left 2 le), own.2.1.2⟩
  have keyed : a₀.Keyed σ ⟨sides, [], [], some (oracle, part), z, default, false, [], [], none⟩ := by
    refine ⟨fun _ _ => rfl, fun h p => ?_, ?_, fun h D μ u => ⟨fun e => (nomatch e), fun _ => ⟨m, dvd, ⟨own.1, fixed, own.2.2⟩, fun i => ?_⟩,
      (absurd rfl ·), forall_mem_nil _, rfl⟩, fun e => nomatch e⟩
    · rintro _ ⟨⟩ j lt; exact bits.spells s.fit s.even B.stock.2 (full h p).1.1 (filled h p).1.1 j (by simpa [own.2.2.2] using lt)
    · rintro _ ⟨⟩; obtain ⟨q, k, rfl, -⟩ := bits; exact (Ring.le_largest (mem_map_of_mem k)).trans_lt R.low.1
    · rw [u.2 _ own.1 fixed, own.2.2.2]; simp only [a₀, ν, Function.update_self]
  refine hp_then (Ho.Stride.loop (τ := a₀.θ) (L₀ := a₀.L) (σ := σ) (sides := sides) R
    ⟨⟨B.sited, rfl, B.kinds, fun z p => (full z p).1.2.1⟩, aim, fun z p u m => (full z p).1.2.2 u m own'⟩
    (vacant (θ := θ) (p := X.One) (n := n) (plans := plans) bits s B.stock.2 (fun x m => (R.plated.sites x m).1) fun z p => ⟨(full z p).1.1, (filled z p).1.1, (full z p).2⟩)
    (.start h weights (Bill.Since.far ⟨le_rfl, fun _ _ _ => rfl, le_rfl, fun _ _ _ => (⟨·, rfl⟩)⟩ on.far) ⟨B.between.later on.count, on.count, by simp [B.none], ⟨[], rfl, nofun⟩,
      fun _ => .inl, Subset.refl _, fun _ => .inl⟩ B.none
      ⟨⟨keyed.on on (congrArg _ same), forall_mem_nil _, .nil, .nil, forall_mem_nil _⟩, fun _ k => (nomatch k.2), fun _ => rfl⟩) staged (Subset.refl _)
    fun x m => ⟨roots x m, fun z k f => (heard_alone z own' (B.good z (mem_flatMap.2 ⟨x, m, k⟩)) f).1⟩) ?_
  rintro cs ⟨p, ⟨y, l⟩, d, w⟩ L₂ ⟨le, h, sent⟩; obtain ⟨ν, g, h, abode, u⟩ := h.poised
  unfold endBatch.V
  have last := Ho.hp_ending h abode.lodged abode.unlet; dsimp only at last
  refine hp_bind (hp_lift (hp_get (hp_bind (hp_lift (hp_lift ?_)))))
  refine hp_then last ?_; intro _ _ _ k; refine hp_then k ?_; clear k; intro _ _ _ k; refine hp_then k ?_; clear k
  rintro _ ⟨d', w'⟩ L₃ ⟨ν, g, far, k⟩; have le' := far.grown.le; hp_step
  obtain ⟨a, b⟩ := of_decide_eq_true ‹_›
  exact ⟨fun z p x v => pleased (sent.imp fun _ _ => .mono le') (fun z p => aim z (on.grown.le.good z ((le.trans le').good z p))) p v (isPerm_iff.1 a) b,
    fun z D μ p => ((u.far far).kept z D μ p).imp_left (since z D μ), ν, g, fun x y => (k y).imp_right (· x)⟩
end Readable.Mixed
