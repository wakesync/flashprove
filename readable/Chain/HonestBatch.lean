-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover completes the stages of a batch of long requests in bf16. -/
import Chain.Batch
import Chain.Stride
import Chain.Fills
import Chain.Aimed
import Floats.HonestBatch
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct.Dy.Account
open List Bfloat Readable.Chain Chain
variable [Setting] [Unclassed] [M : Far] [Lengthy] {A : Aim} {X : Account} {Q : Readable.Seating.V} {own : String → Own} {τ : Hid → Tabs Direct.F} {L₀ L : Ledger}
  {steps : List Step.V} {first : List Table.V} {u v : Hid → Direct.F} {c : Course.V} {p : Whole} {rooted loose held : List ℕ} {s : Floats.V}
/-- With no second entries to come, steps lead on from here. -/
theorem Stride.here (h : X.Stride A Q own τ L₀ first u v c s p L) : ∃ ν g lo, let a : Spot' := ⟨p.2.2.2, L, ν⟩
    Poised A lo X.named s p.2.2.1 a g (u + v) ∧ X.Knows A Q own τ L₀ first c lo a ∧ (p.2.1 = { s with riders := p.2.1.riders } ∧ L.Lasting p.2.1.riders u) ∧
    (p.1.1.copies = [] ∧ p.1.2.tables = [] → ∀ b g s z d first u v, a.Far b → Poised A lo X.named s d b g (u + v) → d.commitments = p.2.2.1.commitments →
      z = { s with riders := z.riders } ∧ b.L.Lasting z.riders u → X.Knows A Q own τ L₀ first c lo b → X.Stride A Q own τ L₀ first u v c s (p.1, z, d, b.w) b.L) := by
  obtain ⟨_, _, _, _⟩ := p; obtain ⟨a, g, n, lo, ⟨⟨⟩, rfl, le⟩, riders, h, weights, K, book, -⟩ := h
  obtain ⟨on, h⟩ := h.tables (f := id) le (fun _ _ => rfl) (fun _ _ => rfl) h.stands.1.tables
  exact ⟨_, g, lo, h, K.far on.far, riders, fun e b g _ _ _ _ _ _ k h o r K => ⟨b, g, _, lo, ⟨rfl, rfl, le_rfl⟩, r, h, o ▸ weights, K,
    book.later k.count k.queries, .start e.symm⟩⟩
variable (R : X.Ready) (f : Framed) (P : X.Stocked A own τ L₀ steps)
include R f P
/-- **The prime's stage and the run.** -/
theorem Stride.chain (h : X.Stride A Q own τ L₀ [] 0 0 c p.2.1 p L) (none : p.1.1.copies = [] ∧ p.1.2.tables = [])
    (reads : (c.carried.map (·.1)).flatMap Region.reads.V ⊆ c.stays) : let rs := regions c.carried
    (∀ z, L₀.path z → let P := pairsIn rs (tabsP (up X.named (τ z))); P.Tame ∧ P.Even ∧ P.Tabled) →
    hp A (chain.V (Course.all.V c c.stays) rs (folds c.carried).all) p.2 L fun y q L' => (∀ z ∈ rs, z.Fine) ∧ (∃ t, y.1.2.1.Fine t) ∧
      (∀ h D μ, L'.Allows h D μ → L'.valid h → y.1.2.1.Holds μ) ∧
      ∃ s u, X.Stride A Q own τ L₀ y.1.1 u (joining y.1.2.2 rs.zipIdx <| τ ·) c s (p.1, q) L' := by
  intro rs pairs; let _ := A.judge; have Q₀ := R.ready 0 []
  obtain ⟨ν, g, lo, h, K, -, next⟩ := h.here; obtain ⟨⟨S, r⟩, s, d, w⟩ := p; set a : Spot' := ⟨w, L, ν⟩; rw [add_zero] at h
  obtain ⟨each, fine, bits, on⟩ := folds_on (fun e j => (K.entered e j).1.1) reads
  have lt i (j : i ∈ c.stays) : i < X.lo := let ⟨y, k, e⟩ := mem_map.1 (K.stays j); e ▸ Q₀.low.2.1 y k
  have table i (j : i ∈ Course.all.V c c.stays) : lo i ∧ X.first ≤ i ∧ ∀ z, L.path z → onlyBits (a.θ z) i = a.θ z i ∧ ∀ l, Direct.Bit (a.θ z i l) := by
    obtain j | j := mem_append.1 j
    · obtain ⟨y, k, rfl⟩ := mem_map.1 (K.stays j)
      exact ⟨K.low _ (lt _ j), (R.plated.tables y k).2.1, fun z q => let n := K.since.neat Q₀ P.base q k; ⟨only_bits n.2.2 n.1, n.2.2⟩⟩
    obtain ⟨_, k, rfl⟩ := mem_map.1 j; obtain ⟨e, i, -, rfl⟩ := mem_keys.1 k; obtain ⟨⟨E, l, -⟩, n, -⟩ := K.entered e i
    exact ⟨l, Q₀.low.1.trans E.late.2.2.2, fun z q => have b := right_bits n (h.low _ l).2 q; ⟨only_bits b (n.2.2 z q).1, b⟩⟩
  have down z q i j := have t := table i (mem_append_left _ j); down_up (Q₀.off t.2.1) (t.2.2 z q).2
  unfold chain.V; refine hp_bind ?_; iterate 7 refine hp_lift ?_
  refine hp_wp (wp_tiling f fun Z tiles => show hp A _ (s, d, a.w) a.L _ from ?_)
  refine hp_then (hp_primeStage f Q₀.cards.symm tiles on h (fun i j => (table i j).imp_right fun t z q => (t.2 z q).1) ?_) ?_
  · rw [zipIdx_map, forall_mem_map]; intro e j; have i := fst_mem_of_mem_zipIdx j; obtain ⟨⟨E, -⟩, -, n⟩ := K.entered _ i
    refine n.imp fun _ => .imp_right (.imp_right fun n z q => (n z q).imp_right fun n => ?_)
    beta_reduce at n ⊢; erw [summed_at j]; rwa [E.summed (fun l o => down z q l ((each _ i).1 o)) fun l o => have t := table l ((mem_cons.1 o).elim (· ▸ mem_append_right _
      (mem_map_of_mem (each _ i).2)) (mem_append_left _ <| (each _ i).1 ·)); (up_bits (Q₀.off t.2.1) (t.2.2 z q).2).trans (up_bits unweighed (t.2.2 z q).2).symm] at n
  rintro x ⟨_, d₁, w₁⟩ L₁ ⟨ν₁, g₁, s₁, l, u, rfl, com, k, h₁, lasting, len, cells, right⟩; dsimp only at *
  have now z := bits _ _ fun i j => (K.far k).since.tables i (lt i j) z
  have was z := bits _ _ fun i j => K.since.tables i (lt i j) z
  refine hp_then (Chain.hp_run (a := ⟨w₁, L₁, ν₁⟩) f Q₀.cards.symm tiles h₁.stands h₁.idle h₁.spent (by simpa [rs] using len) bits (fun i j => (h₁.low i (K.low i (lt i j))).2) cells
    (fun z D μ q => by rw [pairsIn_congr (now z), ← pairsIn_congr (was z)]; exact right z D μ q) fun z q => ?_) ?_
  · replace q := k.grown.le.path q
    rw [pairsIn_congr (now z), ← pairsIn_congr (was z), pairsIn_congr (bits _ _ fun i j => (down z q i j).symm.trans
      (tabsP_congr (up_congr (K.since.tables i (lt i j) z))))]; exact pairs z (K.since.le.path q)
  rintro y ⟨_, _, w₂⟩ L₂ ⟨ν₂, g₂, ⟨rfl, rfl⟩, grows, st, spent, roots, ends, holds⟩; have k₂ := grows.far le_rfl
  refine hp_pure ⟨fine, ⟨_, ends⟩, holds, s₁, u, next none ⟨w₂, L₂, ν₂⟩ g₂ _ _ _ _ _ _ (k.trans k₂) (h₁.grows grows le_rfl (by
    convert st using 2 with z; rw [add_assoc, joining_congr fun q j => now z _ (fst_mem_of_mem_zipIdx j)]; rfl) spent)
    com ⟨rfl, lasting.grown k₂.grown⟩ { K.far (k.trans k₂) with
      first t j := have y := roots t j; ⟨⟨(K.far k).since.count.trans y.2.2.1, y.2.1⟩, y.1.2.1, y.2.2.2⟩ }⟩
variable (fit : Tellers Q own) (few : ∀ i ∈ held, i < X.lo)
include fit few
theorem Stride.loop {l later} (h : X.Stride A Q own τ L₀ [] 0 v c p.2.1 p L) (T : X.Steps rooted loose (l ++ later)) (sub : l ⊆ steps) :
    hp A (l.foldlM (Step.run.V Q own held []) c) p L fun c' p' L' => c'.carried.map (kin ·.1) = c.carried.map (kin ·.1) ++ (pairing l).map (kin ·.2.1) ∧
      X.Stride A Q own τ L₀ [] 0 v c' p'.2.1 p' L' := by
  let _ := A.judge
  induction l generalizing rooted loose c p L with
  | nil => exact hp_pure ⟨by simp, h⟩
  | cons x l ih =>
    rw [foldlM_cons]
    exact hp_then (h.run R f fit P few T.1.1 T.1.2 (sub (.head _))) fun _ _ _ ⟨_, a, h⟩ => hp_mono (ih h T.2 (subset_of_cons_subset sub))
      fun _ _ _ => .imp_left fun b => by rw [b, a, append_assoc, ← map_append, ← filterMap_append]; rfl
variable {W : OnPairs.V} (T : ∀ x ∈ steps, (∃ a b, X.Staged x.own a b x.toPlan) ∧ X.Fit x)
include T
theorem Stride.joined {x : Step.V × _} (h : X.Stride A Q own τ L₀ first u (fun z => joining W (inP x.2) (τ z) + v z) c s p L) (m : x.1 ∈ steps)
    (fine : ∀ q ∈ x.2, q.1.toP.Fine) : hp A (Dy.Chain.joined.V Q own held W first c x) p L fun c' p' L' =>
      L.Grown L' ∧ X.Stride A Q own τ L₀ [] 0 v c' p'.2.1 p' L' := by
  let _ := A.judge; let _ := A.walk; obtain ⟨ν, g, lo, h, K, riders, next⟩ := h.here; obtain ⟨⟨S, r⟩, z, d, w⟩ := p; set a : Spot' := ⟨w, L, ν⟩
  have lt i (j : i ∈ c.stays) : i < X.lo := let ⟨y, k, e⟩ := mem_map.1 (K.stays j); e ▸ (R.ready 0 []).low.2.1 y k
  refine hp_bind (hp_wp (wp_ready fun none reads => hp_bind (hp_lift (hp_lift (hp_bind (hp_lift (hp_get (hp_bind (hp_walks (goes_joinLayers f Firm.floor
    moves_firm (forall_mem_map.2 fine) (I := Firm a False (a.owing (g.plus (u + v)))) (r := 0) ⟨h.fine, ⟨fun n q m => (h.supplied n q m).takes,
      fun n q m => (h.supplied n q m).tiles⟩, ν, .refl,
      h.stands.1.toBase, fun y D μ m t => ?_, by simp [Descent.V.readings, show d.shared = [] from h.shared]⟩) ?_)))))))))
  · have : joining W (inP x.2) (τ y) = joining W _ (a.θ y) := joining_congr (forall_mem_map.2 fun q j => bits_congr (fine q j)
      fun i n => (K.since.tables i (lt i (reads (mem_flatMap_of_mem (mem_map_of_mem j) n))) y).symm)
    convert h.stands.2 y D μ m t using 2; simp only [Spot'.owing, Aside.plus, Pi.add_apply, this]; simp only [joining, Pi.zero_apply, Spot'.θ]; ring
  rintro _ d' w' L' ⟨near, st, alone⟩; have com := (near_same near).1
  obtain ⟨ν', level, I⟩ := Amidst.afoot h.stands.1 ⟨near, st.1, by rw [Supplied, com]; exact h.supplied, st.2.2.congr fun _ _ => (zero_add _).symm⟩
  refine hp_bind (hp_get (hp_bind ?_)); iterate 6 refine hp_lift ?_
  refine hp_wp (wp_require fun e => hp_lift (hp_openOn fun rows => ?_)); simp only [all_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨_, _, U⟩, F⟩ := T _ m; have k := level.1.far
  exact hp_mono ((next none.2 _ _ _ _ _ _ _ _ k (h.descended level I com alone (fun t i y j _ n => K.low _ (lt _ (e t i y j n))) fun i y j =>
    (of_decide_eq_true (rows i y j)).imp (fun n => (h.low i (K.low i (lt i n))).1) has_of) com (riders.imp_right (·.grown k.grown)) (K.far k)).run
      R f fit P few U F m) fun _ _ _ q => ⟨k.grown.trans q.1, q.2.2⟩
theorem Stride.closes {l : List (Step.V × _)} {L' : Ledger} (h : X.Stride A Q own τ L₀ [] 0 (joining W (inP (l.flatMap (·.2))) <| τ ·) c p.2.1 p L) (le : L'.Grown L)
    (m : ∀ x ∈ l, x.1 ∈ steps) (fine : ∀ q ∈ l.flatMap (·.2), q.1.toP.Fine) : hp A (l.foldlM (Dy.Chain.joined.V Q own held W []) c) p L fun c' p' L =>
      L'.Grown L ∧ X.Stride A Q own τ L₀ [] 0 0 c' p'.2.1 p' L := by
  let _ := A.judge
  induction l generalizing c p L with
  | nil => exact hp_pure ⟨le, h⟩
  | cons x l ih =>
    rw [foldlM_cons]; simp only [flatMap_cons, forall_mem_append, forall_mem_cons, joining, map_append, sum_append] at h m fine
    exact hp_then (h.joined R f P fit few T m.1 fine.1) fun _ _ _ q => ih q.2 (le.trans q.1) m.2 fine.2
end Direct.Dy.Account
namespace Chain
open KL Direct Roll Bfloat List Direct.Dy Dy.Account
variable [M : Far] [Setting] [Unclassed] [Lengthy] {Q : Seating.V}
theorem completes_body (fit : Bfloat.Fit ∧ guardFits) (shown : M.unshown = []) (cards : M.cards = cardCount)
    (seat : Q.names = [Model.card] ∧ Q.apart = [] ∧ Q.parts = parts ∧ Q.rows = Model.axis "part" parts :: Model.position)
    {A : Aim} {L : Direct.Ledger} {o : Oracles.V} (fresh : L.own = {})
    (laid : ∀ q ∈ Bfloat.stock, q.1 ≠ [] ∧ 0 < o.stack[q.2.stack]!.limbs ∧ ∀ h (D : Decoding) μ, L.Allows h D μ → (if q.2.stack = 0 then
      limbsIn q.2 q.1 M.cards Bfloat.run (h.leaves wts) else limbsIn q.2 q.1 8 (2 ^ 20) (h.leaves guardWts)) = stackLimbs o.stack[q.2.stack]! q.2 q.1)
    (filled : ∀ h, L.path h → (far.Format (Bfloat.weightsIn (h.leaves wts)) ∧ ∃ x, Rolled Q (h.leaves 14) x) ∧ ServesIf (Beyond far.late far.more)
      far.late.toBranch (Bfloat.weightsIn (h.leaves wts)) (guardIn (h.leaves guardWts)) (Rolled Q (h.leaves 14)))
    (aim : Chain.Aimed Q (ownOf Q) A L) : Completes A (body.V Q (ownOf Q)) (ownOf Q "verdict") o L := by
  intro least spare widest lastMasks i s O _; let _ := A.judge
  refine goes_run' ?_; unfold Dy.Chain.stages.V wideStart.V
  refine hp_bind ?_; iterate 8 refine hp_lift ?_
  refine hp_wp (wp_require fun e => hp_bind (hp_lift (hp_lift (hp_lift (hp_bind (hp_lift (hp_modifyGet (hp_modifyGet ?_))))))))
  obtain ⟨-, -, -, -, -, e₁, e₂, e₃, e₄, -, e₅, asks⟩ := of_decide_eq_true e; have f := framed ⟨e₁, e₂, e₃, e₄⟩ e₅
  refine hp_bind (hp_of (wp_opened (evaluates f fit shown) fit cards (W := far.near) rfl (fun _ => id) far_lines) fun kept _ h =>
    hp_bind (hp_of h fun _ _ h => hp_bind (hp_of h ?_)))
  rintro ⟨marks, steps, late⟩ _ ⟨S, r, n, rfl, le, B⟩
  refine hp_bind (hp_get (hp_bind ?_)); iterate 8 refine hp_lift ?_
  refine hp_wp (wp_require fun k => hp_bind ?_); iterate 8 refine hp_lift ?_
  replace B := B (of_decide_eq_true k); have tells := tellers B.sizes ⟨seat.1, seat.2.1, seat.2.2.1⟩ asks
  refine hp_ghost (hp_bind (hp_of wp_register ?_)); rintro _ _ ⟨c, rfl, filed⟩
  obtain ⟨R₀, since⟩ := O.rest (A := A) (least := least) (spare := spare) (widest := 384) (lastMasks := lastMasks) le
    (f := Mind.tablesBy (Fills Q (kept, steps ++ late, S))) (fun _ e => Function.update_of_ne e ..)
    fun _ _ u => funext fun _ => by simp [Ledger.tables, Ledger.think, Mind.tablesBy, u.leaves]
  set a : Spot' := ⟨_, L.think (Mind.tablesBy (Fills Q (kept, steps ++ late, S))), 0⟩
  let a₀ : Spot' := ⟨(a.w.1, { a.w.2.b with closings := 3 }, a.w.2.2), a.L, 0⟩
  have full h (p : L.path h) : Fills Q (kept, steps ++ late, S) h.leaves (a₀.θ h) := let ⟨⟨x, _, y⟩, z⟩ := filled h p; Offer.pick_spec (B.fills x y z)
  obtain ⟨θ, hold⟩ : ∃ θ, Shelves.Hold kept 0 0 θ := Shelves.exists_hold B.stock.1 fun q => bitsOnly (fun _ => Bfloat.stocked 0 0 (q.2, q.1)) 0
  let X : Account := { Shelves.account kept S n (steps ++ late) θ (far.Format (Bfloat.weightsIn 0)) with
    stack := o.stack.map fun z => (z.oracle, z.width, z.limbs) }
  have R : X.Ready := have R := B.ready hold; { R with ready u l := { R.ready u l with } }
  have staged : X.Steps _ _ _ := (B.staged θ X.One).stacked; have Q₀ := R.ready 0 []
  have weights j (k : (c j).isSome) : j ∈ X.weights := let ⟨x, e⟩ := Option.isSome_iff_exists.1 k; mem_map.2 ((filed j x e).imp fun _ => .imp_right (·.1))
  have rest : Poised A (· < n) S.named ⟨[], [], [], [], [], [], ()⟩ { Descent.start.V least with commitments := c } a₀ ⟨{i | i < n}, 0, 0⟩ (0 + 0) := by
    refine ⟨?_, { R₀.idle with copies := forall_mem_nil _ }, ⟨forall_mem_nil _, forall_mem_nil _, forall_mem_nil _⟩, rfl, { R₀.fine with }, rfl, fun j x e => ?_,
      fun j k => (Ring.le_largest (mem_append_left _ (weights j k))).trans_lt Q₀.low.1, forall_mem_nil _, fun j lt => ⟨lt, lt, fun _ _ _ _ e => ?_,
      fun g p => (full g p).filled.bits j⟩, fun k m => (fresh ▸ m : ({} : Lates).spent k).elim, forall_mem_nil _⟩
    · simp only [Pi.zero_apply, add_zero]; have t := R₀.stands.1
      exact ⟨{ t with b := ⟨{ t.b.1 with }, t.b.2⟩ }, R₀.stands.2⟩
    · obtain ⟨q, m, rfl, rfl⟩ := filed j x e; obtain ⟨x, y, z⟩ := laid _ (B.stock.2 q m)
      exact (supplies_cutOff (a := a₀) x y fun g D μ u => z g D μ (since g D μ u)).congr fun g p l => by rw [(full g p).1 q m, limbed_bits, ← cards]; rfl
    · exact congrArg (fun σ => Offer.pick σ Offer.joined (Fills Q (kept, steps ++ late, S) σ) j) e
  have bare : closings (plansOf (steps ++ late)) = closings ((steps ++ late).map Dy.Chain.Step.bare.V) := by simp only [Dy.closings, flatMap_map]; rfl
  have P : X.Stocked A (ownOf Q) a₀.θ a₀.L (steps ++ late) := ⟨⟨fun y m => let ⟨_, u, v⟩ := B.sited y m; let ⟨_, u, e⟩ := mem_map.1 u
      ⟨_, mem_map_of_mem u, by cases e; exact v⟩, bare, B.kinds, fun z p => have t := (full z p).filled; { t with
        neat := bare ▸ t.neat, met := forall_mem_map.2 fun x m => { t.met _ (mem_map_of_mem m) with due := forall_mem_nil _ } }⟩,
    matched_of (fun k m => ownOf_eq.2 k (by revert k; simp [Outline.terms, Ends.Terms.keys, asks])) fun z p y t => (aim z p y t).2,
    fun z p => ⟨(full z p).implied, forall_mem_map.1 (full z p).filled.met⟩,
    fun x m u k z p y t => (full z p.1).said u (mem_flatMap_of_mem (mem_map_of_mem m) k) _ (aim z p y t).1⟩
  have few : ∀ j ∈ late.flatMap (·.toPlan.closing.map (·.toGrid.table.id)), j < X.lo := forall_mem_flatMap.2 fun x m => forall_mem_map.2 fun y k =>
    Q₀.low.2.1 y (mem_flatMap_of_mem (mem_map_of_mem (mem_append_right _ m)) k)
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_mono (rest.hashTables fun t m => let ⟨z, a, _, e⟩ := B.marks t m
    (congrArg (·.id) e).symm.trans_lt (Q₀.low.2.1 z a)) fun _ w L₁ ⟨ν, g, on, _, h⟩ => ?_))))
  refine hp_then (Stride.loop R f P tells few ⟨_, g, _, _, ⟨rfl, rfl, le_rfl⟩, ⟨rfl, Ledger.lasting_nil⟩, h, weights, Knows.far ⟨⟨le_rfl, fun _ _ _ => rfl, le_rfl,
    fun _ _ _ => (⟨·, rfl⟩)⟩,
    kept_start, forall_mem_nil _, forall_mem_nil _, forall_mem_nil _, fun _ => id, nil_subset _, nil_subset _⟩ on.far, ⟨B.between.later on.count, on.count,
      by simp [B.none], ⟨[], rfl, nofun⟩, fun _ => .inl, Subset.refl _, fun _ => .inl⟩, .start B.none⟩ staged (subset_append_left ..)) ?_
  rintro c ⟨p, _, _, _, _, _, _, _, _⟩ L₂ ⟨kins, h⟩
  refine hp_bind (hp_wp (wp_ready fun none reads => hp_bind ?_)); iterate 8 refine hp_lift ?_
  refine hp_wp (wp_require fun len => hp_bind (hp_lift (hp_mono (h.chain R f P none.2 reads fun z q => by
    have := (full z q).pairs; rwa [pairsAt, pairing, filterMap_append, show filterMap _ late = _ from B.pairs.1, append_nil, ← pairs_kin kins] at this :) ?_)))
  rintro ⟨⟨tables, ends, W⟩, sheet⟩ q L₃ ⟨fine, ⟨_, ending⟩, holds, _, _, h⟩
  dsimp only at *; cases e : late.zip _ with | nil => exact fun _ _ => trivial | cons x others => ?_
  obtain ⟨rfl, parts⟩ := zip_parts (of_decide_eq_true len) e; rw [(chunks_all ..).1] at parts
  replace fine : ∀ z ∈ x.2 ++ others.flatMap (·.2), z.1.toP.Fine := fun z j => fine _ (mem_map_of_mem (fst_mem_of_mem_zipIdx (parts ▸ j :)))
  rw [forall_mem_append] at fine; rw [zipIdx_map, parts] at h; simp only [joining, map_append, sum_append] at h
  refine hp_then (h.joined R f P tells few staged.each (by simp) fine.1) ?_
  rintro c ⟨_, _, _, _⟩ L₄ ⟨le₄, h⟩; obtain ⟨_, _, _, h, K, riders, next⟩ := h.here
  refine hp_bind (hp_wp (wp_ready fun none _ => hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_mono h.stands.letGo ?_)))))))
  rintro _ _ _ ⟨rfl, _, rfl, k, st⟩
  refine hp_then ((next none.2 _ _ _ _ _ _ _ _ k.far (h.step k st .refl rfl) rfl riders (K.far k.far)).closes R f P tells few staged.each le₄
    (fun _ m => mem_append_right _ (.tail _ (mem_map_of_mem m))) fine.2) ?_
  rintro c ⟨_, _, _, _⟩ L₅ ⟨le₅, h⟩; obtain ⟨_, _, _, h, K, -⟩ := h.here; rw [add_zero] at h; unfold finishing.V
  refine hp_bind (hp_lift (hp_bind (hp_lift (hp_lift (hp_mono h.narrowRiders ?_))))); rintro _ ⟨_, _⟩ _ ⟨rfl, rfl, -, h⟩
  refine hp_bind (hp_lift (hp_mono (h.endingWith ending.testing fun z D μ u v => holds z D μ (le₅.allows u) (le₅.le.good z ⟨u.path, v⟩).2) fun _ _ _ k =>
    hp_bind (hp_get (hp_bind (hp_lift (hp_mono k fun _ _ _ k => hp_lift (hp_mono k ?_)))))))
  rintro _ ⟨d', w'⟩ L₆ ⟨ν, g, on, k⟩; iterate 8 refine hp_lift ?_
  refine hp_of (wp_all K.told.formed) ?_; rintro _ _ ⟨rfl, rfl, two, -⟩
  exact ⟨(K.told.pleased (Chain.Serving.mono P.aim K.since.le) two).mono on.grown.le,
    fun z D μ p => ((K.since.far (b := ⟨w', L₆, ν⟩) { on with }).kept z D μ p).imp_left (since z D μ), ν, g, fun x y => (k y).imp_right (· x)⟩
end Readable.Chain
