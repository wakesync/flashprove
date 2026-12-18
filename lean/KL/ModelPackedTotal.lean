-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelPackedTotal.lean: a body that is total under any layout makes such a branch. -/
import KL.ModelPacked
import KL.ModelTotal
import KL.SpecPackedTotal
namespace KL.Ends.Model
open Finset Function Spec
section
variable (S : Model) (H : Body.Honest) (L : Starts) (w g : Tensors) (texts : List (List ℕ × List ℕ))
abbrev lone (c s f : ℕ) := S.alone (extent S.toBatch L c s f)
abbrev textAt (c s f : ℕ) := texts.getD (S.spans * (S.cards * s + c) + f) ([], [])
/-- The verdict at a number is that of the run in which it lies. -/
noncomputable def said (i : ℕ) : ℕ := let c := i / S.spans % S.cards; let s := i / S.spans / S.cards; let f := S.toBatch.first L c s (i % S.spans)
  ((S.lone L c s f).honest H).verdict w g (S.textAt texts c s f)
def ideal (r : Request) (key : String) (i : ℕ) (l : List ℕ) : ℤ :=
  let x := if key ∈ tableKeys then S.table w g (fun _ _ => r) key i l.tail (l.headD 0) else S.store w (S.logits w) g (fun _ _ => r) key i l; if |x| ≤ 2 ^ 126 then x else 0
/-- Each row has the values of its run. -/
def strewn (key : String) (i : ℕ) (l : List ℕ) : ℤ := let d := if key ∈ tableKeys then 1 else 0; let c := l.getD d 0; let t := l.getD (d + 2) 0
  let s := (if key ∈ ["score", "noise", "margins", "noise#stored", "race/counts", "race/races", "race/degrees", "race/final", "race/heats", "race/depths"] then S.first i else 0) + l.getD (d + 1) 0; let f := S.toBatch.first L c s (t / 32)
  (S.lone L c s f).ideal w g ((S.lone L c s f).served (S.textAt texts c s f)) key i (if key = "safeguard/words" then l else l.set (d + 2) (t - 32 * f))
def view (W : World) (c s f j : ℕ) (mine : Bool) : World := fun n l => if n.kind = .cell ∧ n.key ∈ tableKeys ++ storeKeys then
  (S.lone L c s f).ideal W.weights W.guard ((S.lone L c s f).served (S.textAt texts c s f)) n.key n.layer l else if n.kind = .own ∧ !mine then 0 else S.moved W c s f j n l
theorem ideal_le (r key i l) : |S.ideal w g r key i l| ≤ 2 ^ 126 := by unfold ideal; dsimp only; split_ifs <;> first | assumption | simp
end
variable {S : Model} {H : Body.Honest} {most : ℕ} {L : Starts} {W : World} {texts : List (List ℕ × List ℕ)} {c s f j u : ℕ} {e : Env}
theorem ideal_at {w g r key i i' p x y x' y' t l} (h : key ≠ "safeguard/words" ∧ (key ∈ ["safeguard/sums", "safeguard/limits", "safeguard/logit"] → i = i')) : (key ∈ tableKeys → S.ideal w g r key i (p :: x :: y :: t :: l) = S.ideal w g r key i' (p :: x' :: y' :: t :: l)) ∧
    (key ∉ tableKeys → S.ideal w g r key i (x :: y :: t :: l) = S.ideal w g r key i' (x' :: y' :: t :: l)) := by
  refine ⟨fun m => ?_, fun m => by simp [ideal, m, store, bentAt]⟩
  have : S.table w g (fun _ _ => r) key i (x :: y :: t :: l) = S.table w g (fun _ _ => r) key i' (x' :: y' :: t :: l) := by
    by_cases k : key ∈ ["safeguard/sums", "safeguard/limits", "safeguard/logit"]; · rw [h.2 k]; unfold table excessOf polledAt watchedAt probedAt; simp [early, racing, bentAt, common, commonKeys, Model.endedOf, h.1]
    simp only [List.mem_cons, not_or] at k; unfold table excessOf polledAt watchedAt probedAt; simp [early, racing, bentAt, common, commonKeys, Model.endedOf, h.1, k]
  simp only [ideal, m, if_true, List.tail_cons, List.headD_cons, this]
structure Spread (S : Model) (H : Body.Honest) (most : ℕ) (L : Starts) (W : World) (texts : List (List ℕ × List ℕ)) : Prop extends Shared S L W where
  apart : S.apart
  fits : S.fits H most
  packs : S.body.Packs S.toBatch
  limited : S.Limited
  total : S.body.PacksTotal H S.toBatch
  reach : S.Reaches H most ∧ (S.gauged → S.bears (32 * S.toBatch.longest))
  valid : S.Valid H W.weights
  shaped : S.Shaped W.guard
  based : Based (S.body.data S.toBatch ++ S.layout L) W
  body : (S.body.rules S.toBatch).Hold W
  cells : ∀ key ∈ tableKeys ++ storeKeys, ∀ i l, W (cell key i) l = S.strewn L W.weights W.guard texts key i l
theorem spread_embedded {w g} (ok : (S.alone 1).ok) (h : S.Valid H w) (c s t d) : ∃ x, S.strewn L w g texts "embedded" 0 [c, s, t, d] = S.looked w x d :=
  ⟨_, by simp [strewn, ideal, tableKeys, store]; exact if_pos ((Format.looked ok h.2 ..).trans (by have := ok.2.2.2.2.1.2.2.1; omega))⟩
theorem Shared.silent (A : Shared S L W) (h : ∀ e, Ok e → (S.mine j).val W e = 0 ∧ (S.picked j (.sum (S.spanAt 64) S.numbered)).val W e = 0) {key ixs a wrap} (w : wrap = id ∨ wrap = .sum S.row) (e) (o : Ok e) : prime ∣ (S.told j key ixs a wrap).val W e := by
  rw [Model.told, if_pos A.packed]
  refine zero_dvd (sum_eq_zero fun _ m => sum_eq_zero fun _ m' => ?_)
  have o := (o.update (Nat.le_of_lt_succ (mem_range.1 m))).update (Nat.le_of_lt_succ (mem_range.1 m'))
  rw [Ex.val_sub, Ex.val_mul, (h _ o).2, zero_mul, sub_zero]; rcases w with rfl | rfl
  exacts [mul_eq_zero_of_left (h _ o).1 _, sum_eq_zero fun _ m => mul_eq_zero_of_left (h _ (o.update (Nat.le_of_lt_succ (mem_range.1 m)))).1 _]
theorem Shared.untold (A : Shared S L W) (h : ∀ e, Ok e → (S.mine j).val W e = 0 ∧ (S.picked j (.sum (S.spanAt 64) S.numbered)).val W e = 0) : ∀ a ∈ S.telling j, ∀ e, Ok e → prime ∣ a.val W e := by
  have z := @A.silent _ _ _ _ h
  refine List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨z (.inr rfl), List.forall_mem_cons.2 ⟨z (.inr rfl), ?_⟩⟩, by split_ifs; exacts [nofun, List.forall_mem_singleton.2 (z (.inl rfl))]⟩
  iterate 4 refine List.forall_mem_cons.2 ⟨z (.inl rfl), ?_⟩
  exact List.forall_mem_singleton.2 (by unfold dealt; split_ifs <;> exact z (.inl rfl))
theorem head_tells (ok : S.ok) (h : (S.headRules j).Hold W) (e) (o : Ok e) : ∀ a ∈ (S.turnRules j).zero.drop 6, prime ∣ a.val W e := by
  unfold headRules at h; split_ifs at h with hot; · exact fun a m => ((bent_iff.1 h).1 e o).zero _ (List.mem_of_mem_drop m)
  exact (List.forall_mem_append (l₁ := (S.counted j).drop 2)).2 ⟨fun a m => (h.of_all (.tail _ (.tail _ (.head _))) e o).zero _ (.tail _ (List.mem_of_mem_drop m)),
    List.forall_mem_singleton.2 (dealt_of hot (ok.raced hot).2.1 (h.of_all (by simp)) e o)⟩
namespace Spread
variable (A : Spread S H most L W texts)
include A
theorem small (c s t d) : |W embedded [c, s, t, d]| ≤ S.body.most := let ⟨_, h⟩ := spread_embedded A.ok A.valid c s t d; ((A.cells "embedded" (by decide) ..).trans h).symm ▸ Format.looked A.ok A.valid.2 ..
theorem seen (hc : c < S.cards) (hj : j < S.turns ∧ S.first j ≤ s ∧ s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots) (hu : u < S.spans) (h : S.toBatch.first L c s u = f) (mine) : let V := S.view L texts W c s f j mine
    Run S L W V c s f (extent S.toBatch L c s f) j ∧ Filled (S.lone L c s f) H most V fun _ _ => (S.lone L c s f).served (S.textAt texts c s f) := by
  intro V
  obtain ⟨-, room, run⟩ := A.run hu h
  have M : Sees S W _ c s f (extent S.toBatch L c s f) j := sees A.apart A.data.1
  have at' {t} (ht : t < 32 * extent S.toBatch L c s f) := (run ((32 * f + t) / 32) (by omega)).2 (by omega)
  have own (key) (m : key ∈ tableKeys ++ storeKeys) (i l) : V (cell key i) l = _ := if_pos ⟨rfl, m⟩
  have B : Run S L W V c s f (extent S.toBatch L c s f) j := by
    refine ⟨A.toShared, ⟨fun n l => ?_, M.fixed, fun key m i x y t l ht => funext fun p => ?_, fun key m i x y t l ht => funext fun p => ?_, fun l => funext fun p => ?_, fun i x y t l ht => ?_, fun key m x y t l ht => ?_,
      fun n m x y t d => .trans ?_ (M.handed n m x y t d), fun i x y t => .trans (by simp [V, view, tableKeys, storeKeys]) (M.capped i x y t), fun i x y t l ht => ?_⟩, hc, hj, room, run⟩
    · simp only [V, view]; split_ifs; exacts [(mul_le_mul_of_nonneg_left (ideal_le ..) two_pos.le).trans_lt (by decide), by decide, M.small ..]
    · have k : key ∈ tableKeys ∧ key ∉ ["score", "noise", "margins", "noise#stored", "race/counts", "race/races", "race/degrees", "race/final", "race/heats", "race/depths"] ∧ key ≠ "safeguard/words" := by clear * - m; revert key; decide
      simp only [planes, own _ (List.mem_append_left _ k.1), A.cells _ (List.mem_append_left _ k.1), strewn, k]; simp [at' ht]; exact (ideal_at ⟨k.2.2, fun _ => rfl⟩).1 k.1
    · have k : key ∈ tableKeys ∧ key ∈ ["score", "noise", "margins", "noise#stored", "race/counts", "race/races", "race/degrees", "race/final", "race/heats", "race/depths"] ∧ key ≠ "safeguard/words" ∧ key ∉ ["safeguard/sums", "safeguard/limits", "safeguard/logit"] := by clear * - m; revert key; decide
      simp only [planes, own _ (List.mem_append_left _ k.1), A.cells _ (List.mem_append_left _ k.1), strewn, k]; simp [at' ht, hj.2.1]; exact (ideal_at ⟨k.2.2.1, (absurd · k.2.2.2)⟩).1 k.1
    · simp [planes, own, A.cells, strewn, ideal, tableKeys, commonKeys, table, early, common]
    · rw [own _ (by decide), A.cells _ (by decide)]; simp [strewn, tableKeys, at' ht, hj.2.1]; exact (ideal_at (p := 0) (by simp)).2 (by decide)
    · have k : key ∈ storeKeys ∧ key ∉ tableKeys ∧ key ∉ ["score", "noise", "margins", "noise#stored", "race/counts", "race/races", "race/degrees", "race/final", "race/heats", "race/depths"] ∧ key ≠ "safeguard/words" := by clear * - m; revert key; decide
      simp only [own _ (List.mem_append_right _ k.1), A.cells _ (List.mem_append_right _ k.1), strewn, k]; simp [at' ht]; exact (ideal_at (p := 0) ⟨k.2.2.2, fun _ => rfl⟩).2 k.2.1
    · have := A.apart n m; simp [rowTables] at this; simp [V, view, tableKeys, storeKeys, this]
    · rw [own _ (by decide), A.cells _ (by decide)]; simp [strewn, tableKeys, at' ht, hj.2.1]; exact (ideal_at (p := 0) (by simp)).2 (by decide)
  refine ⟨B, B.fine, A.fits, B.base A.packs A.limited A.based A.valid.2 A.body fun _ _ _ _ => A.small .., fun x t a ht => A.total.short _ x t A.valid.1 a.1 (ht.trans_le (Nat.mul_le_mul_left 32 room.1.2)), ⟨A.reach.1, fun G => (A.reach.2 G).mono (Nat.mul_le_mul_left 32 room.1.2)⟩, A.valid, A.shaped, B.based,
    ⟨fun key m i l => funext fun p => (own _ (List.mem_append_left _ m) ..).trans ?_, fun key m i l k => (own _ (List.mem_append_right _ m) ..).trans ?_⟩, fun _ _ => by unfold served; split; exacts [.inl ‹_›, .inr rfl]⟩
  · simp only [ideal, m, if_true]; exact if_pos (by have := (table_bits (S.lone L c s f) W.weights W.guard (fun _ _ => (S.lone L c s f).served (S.textAt texts c s f)) key i l _).le p.lt_succ_self; simp only [List.tail_cons, List.headD_cons, abs_le]; omega)
  · simp only [ideal, show key ∉ tableKeys by clear * - m; revert key; decide, if_false]; exact if_pos k
/-- A rule holds if it comes back from every run. -/
theorem back {R : Rules} {z : ℕ → Var} (he : Ok e) (hj : j < S.turns ∧ S.first j ≤ s ∧ s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots) (hz : z j = S.slot ∧ e S.slot = s ∨ z j = S.its j ∧ S.first j + e (S.its j) = s)
    (h : ∀ {V f k r}, Run S L W V (e S.card) s f k j → Filled (S.alone k) H most V r → MineBy (S.alone k) V r → ∀ e' x, Ok e' → Ok x → (∀ v, S.Live (z j) v → S.lift (e S.card) s f k j x v = e' v) → R.At W e') : R.At W e := by
  have := A.sizes; have := he S.card; have := he S.row
  obtain ⟨B, F⟩ := A.seen (c := e S.card) (u := e S.row / 32) (by simp only at *; omega) hj (by simp only at *; omega) rfl false
  obtain ⟨x, p, -, q⟩ := B.lies (z := z j) he ⟨rfl, by rcases hz with z | z <;> simp [z.1, lift] <;> omega, rfl⟩ (by rcases hz with z | z <;> simp [z.1])
  exact h B F (fun _ _ _ => .inl (by simp [view])) e x he p q
theorem capping (q : S.question ≠ 0) (i) (hi : i < S.body.probes) (e) (he : Ok e) : prime ∣ (S.capping i).val W e := by
  have := A.sizes; have := he S.card; have := he S.slot; have := he S.toBatch.span; have := he pos
  simp only [Batch.span, pos] at *
  obtain ⟨j, hj⟩ := turn_of A.ok.2.2.2.1.2.2 (S := S) (s := e S.slot) (by omega)
  obtain ⟨B, F⟩ := A.seen (c := e S.card) (u := e S.toBatch.span) (by omega) hj (by simp only [Batch.span]; omega) rfl false
  have r := (B.run (e S.toBatch.span) (by simp only [Batch.span]; omega)).1 rfl
  generalize S.toBatch.first L _ _ _ = f at *
  have o := (ok_zero.update (v := (S.lone L (e S.card) (e S.slot) f).span) (i := e S.toBatch.span - f) (by simp only [Batch.span] at *; omega)).update (he pos)
  replace o := o.update (v := S.which) (he S.which)
  have p := B.spot o; have d := (dvd_sub_right ((F.probeRules q hi _ o).zero _ (.tail _ (.head _)))).1 (B.capping i o)
  rw [show 32 * f + _ = (radix [S.toBatch.span, pos]).val e by simp [Batch.span, pos] at *; omega] at p d
  have k (x) (o : Ok x) := ((A.packs.forces L W (fun t d => W embedded [x S.toBatch.card, x S.toBatch.slot, t, d]) x _ A.admits o A.based A.valid.2.1 A.body le_rfl (fun _ _ _ _ => ⟨rfl, A.small ..⟩)
    (by have := o S.toBatch.span; have := o pos; simp [Batch.span, pos] at *; omega)).2 0 (Nat.zero_le _) i hi).2.2.1
  have a := k _ (he.update (v := S.which) (Nat.zero_le _)); have b := k _ (p.1.update (v := S.which) (Nat.zero_le _))
  simp [Model.capping, caps_val, Batch.token, Batch.card, Batch.slot, Batch.span, pos, Model.spot, Ix.val_on, Nat.mul_add_div, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, show e ⟨31, 3⟩ < 32 by omega] at a b d ⊢
  simpa [a, b] using d
theorem limiting (i) (hi : i < S.gatherings) (e) (he : Ok e) : prime ∣ (S.limiting i).val W e := by
  have := A.sizes; have := he S.card; have := he S.slot; have := he S.toBatch.span; have := he pos
  simp only [Batch.span, pos] at *
  obtain ⟨j, hj⟩ := turn_of A.ok.2.2.2.1.2.2 (S := S) (s := e S.slot) (by omega)
  obtain ⟨B, F⟩ := A.seen (c := e S.card) (u := e S.toBatch.span) (by omega) hj (by simp only [Batch.span]; omega) rfl false
  have r := (B.run (e S.toBatch.span) (by simp only [Batch.span]; omega)).1 rfl
  generalize S.toBatch.first L _ _ _ = f at *
  have o := (ok_zero.update (v := (S.lone L (e S.card) (e S.slot) f).span) (i := e S.toBatch.span - f) (by simp only [Batch.span] at *; omega)).update (he pos)
  have p := B.spot o; have d := (dvd_sub_right ((F.limitRules.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 hi))) _ o).zero _ (.head _))).1 (B.limiting i o)
  rw [show 32 * f + _ = (radix [S.toBatch.span, pos]).val e by simp [Batch.span, pos] at *; omega] at p d
  have k (x) (o : Ok x) (j) (hj : j < S.ticks) := ((A.limited (Nat.ne_zero_of_lt hj)).1.2 L W (fun t d => W embedded [x S.toBatch.card, x S.toBatch.slot, t, d]) x _ A.admits o A.based A.valid.2.1 A.body le_rfl (fun _ _ _ _ => ⟨rfl, A.small ..⟩)
    (by have := o S.toBatch.span; have := o pos; simp [Batch.span, pos] at *; omega) j (hj.trans_le ticks_le)).1
  have v := p.2
  simp only [Batch.token, vals_cons, vals_nil, Ix.val_one, Ix.val_on [_, _], List.cons.injEq, and_true] at v
  have a := val_joined hi (k _ p.1); have b := val_joined hi (k _ he)
  simp only [v] at a
  simp only [Model.limiting, Ex.val_sub, Ex.val_add, gathered_val, p.2, add_left_cancel (b.trans a.symm)] at d ⊢
  simp only [Batch.token, vals_cons, vals_nil, Ix.val_one, Ix.val_on [_, _]]; exact d
theorem rules (told : ∀ j < S.turns, ∀ a ∈ S.telling j, ∀ e, Ok e → prime ∣ a.val W e) (G : S.question ≠ 0 → S.unveilRule.Hold W) : S.rules.Hold W := by
  have a0 : 0 < S.atOnce := A.ok.2.2.2.1.2.2
  have slot {e} (he : Ok e) := turn_of a0 (s := e S.slot) (by have := A.sizes; have := he S.slot; simp only at *; omega)
  have turn {e j} (hj : j < S.turns) (he : Ok e) : j < S.turns ∧ S.first j ≤ S.first j + e (S.its j) ∧ _ ∧ S.first (j + 1) ≤ S.slots :=
    ⟨hj, Nat.le_add_right .., (turn_lt A.sizes.2.1 a0 hj he).1, first_le hj⟩
  have z (k) : 0 < (S.alone k).turns := Nat.div_pos (by simp only; omega) a0
  refine .all ?_
  simp only [List.forall_mem_cons, List.cons_append, List.forall_mem_append, List.forall_mem_map, List.mem_range]
  refine ⟨A.body, fun e he => let ⟨_, h⟩ := slot he; A.back (z := fun _ => S.slot) he h (.inl ⟨rfl, rfl⟩) fun B F _ => (B.tokenRules (Y := True)).2 trivial F.tokenRules,
    fun j hj e he => A.back (z := S.its) he (turn hj he) (.inr ⟨rfl, rfl⟩) fun B F M => (B.turnRules (z _)).1.2 (told j hj) (F.turnRules M (z _)).1, ?_⟩
  split_ifs with q; · nofun
  simp only [List.forall_mem_cons, List.forall_mem_map, List.mem_range]
  exact ⟨fun e he => let ⟨_, h⟩ := slot he; A.back (z := fun _ => S.slot) he h (.inl ⟨rfl, rfl⟩) fun B F _ => (B.guardRules (Y := True) q).2 ⟨A.capping q, A.limiting⟩ (F.guardRules q), G q,
    fun j hj e he => A.back (z := S.its) he (turn hj he) (.inr ⟨rfl, rfl⟩) fun B F M => ((B.turnRules (z _)).2 q).2 (told j hj) ((F.turnRules M (z _)).2 q)⟩
theorem client (hc : c < S.cards) (hf : f < S.spans) {r : Request} (e : r = request (S.textAt texts c s f).1 (S.textAt texts c s f).2) (v : r.Valid S.toTerms ∧ r.ScoredBy (r.gaps (S.sampler W.weights)))
    (h : let u := f + (r.length + S.question - 1) / 32; u < S.spans ∧ S.toBatch.first L c s u = f) (O : Owns S.toTerms W (r.ownAt S.toTerms S.spans (S.spans * (S.cards * s + c) + f))) (j) (hj : j < S.turns) :
    ∀ a ∈ S.telling j, ∀ e, Ok e → prime ∣ a.val W e := by
  have N (i) : W ⟨.own, 0, "number"⟩ [i] = if i = S.spans * (S.cards * s + c) + f then 1 else 0 :=
    eq_of_small (by simpa [Request.own, Request.ownAt] using O "number" (by unfold Terms.keys; split <;> simp) [i]) (A.data.1 ..) (by split_ifs <;> simp)
  have a0 : 0 < S.atOnce := A.ok.2.2.2.1.2.2
  by_cases g : S.first j ≤ s ∧ s < S.first (j + 1)
  swap; · exact A.untold fun e o => by have := turn_lt A.sizes.2.1 a0 hj o; simp only [A.mine o hc hf hj N]; split_ifs <;> omega
  obtain ⟨B, F⟩ := A.seen hc ⟨hj, g.1, g.2, first_le hj⟩ h.1 h.2 true
  have := (B.run _ h.1).1 h.2; have := B.room; have := A.sizes
  obtain ⟨⟨p0, p1, p2, p3, p4, -, p6⟩, sc⟩ := v
  have fit (n) (h : r.length + S.question ≤ n) : r.Valid { S.toTerms with rows := n } := ⟨p0, p1, p2, p3, ⟨p4.1, fun n m => (p4.2 n m).trans (A.toShared.prompt m le_rfl)⟩, h.trans (Nat.le_add_right ..), p6⟩
  rw [served, ← e, if_pos (fit _ (by omega))] at F
  have z : 0 < (S.lone L c s f).turns := Nat.div_pos (by simp only; omega) a0
  have T := F.turnRules (fun x hx y => by
    by_cases k : S.cards * y + x = S.cards * 0 + c
    exacts [.inr ⟨⟨fit _ (by omega), sc⟩, k ▸ owns_moved (j := j) (fit _ (by omega)) ⟨hf, O⟩⟩, .inl (by simpa [view, moved, if_neg (show _ ≠ c by simpa using k)])]) z
  intro a m
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  have t := B.telling ⟨N, fun _ => rfl⟩ z
  refine (t.get (t.length_eq ▸ hi) hi).2 (fun key m n t l out => ?_) fun x o => ?_
  · have := O key m (t :: l); have z (t) (k : r.length ≤ t) : r.token t = 0 := List.getD_eq_default _ _ k
    have := z (t - 32 * f); have := z (t - 32 * f + 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
    rwa [show Request.ownAt .. = 0 by simp [Request.ownAt, Request.own, n, Nat.mod_eq_of_lt hf]; intro; split_ifs <;> omega, sub_zero] at *
  · refine (List.mem_append.1 (List.get_mem ((S.lone L c s f).telling 0) _)).elim (head_tells F.ok T.1 x o _) fun m => ?_
    split_ifs at m with q; exacts [(nomatch m), (T.2 q x o).zero _ (List.mem_of_mem_drop (i := 2) m)]
theorem verdict (q : S.question ≠ 0) (hc : c < S.cards) (hs : s < S.slots) (hu : u < S.spans) :
    ∑ b ∈ range S.flags, 2 ^ b * planes W (cell "safeguard/verdict") [c, s, 32 * u, b] S.verdictBits = S.said H L W.weights W.guard texts (S.spans * (S.cards * s + c) + u) := by
  obtain ⟨j, hj⟩ := turn_of A.ok.2.2.2.1.2.2 (S := S) hs
  obtain ⟨B, F⟩ := A.seen hc hj hu rfl false
  have r := (B.run u hu).1 rfl
  simp only [said, Nat.mul_add_div (Nat.zero_lt_of_lt hu), Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hc, add_zero]
  refine .trans (sum_congr rfl fun b _ => ?_) (F.verdict q hc one_pos rfl)
  generalize S.toBatch.first L c s u = f at *
  rw [show 32 * u = 32 * f + 32 * (u - f) by omega, ← B.tables _ (by decide) _ c 0 _ _ (by omega), F.laid.1 _ (by decide), F.laid.1 _ (by decide)]; simp [table]
end Spread
theorem packsTotal (ok : S.shares) (F : S.fits H most) (P : S.body.Packs S.toBatch) (T : S.body.PacksTotal H S.toBatch) (reach : S.Reaches H most ∧ (S.gauged → S.bears (32 * S.toBatch.longest)) := by exact ⟨nofun, nofun⟩)
    (lim : S.Limited := by exact fun z => absurd (ite_self _) z) : S.branch.PacksTotal (S.honest H) (S.said H) S.toBatch S.toTerms (2 ^ S.flags) := by
  refine ⟨fun w h => h.2, fun w h => ((T.once w h.1).append (once_fills (S := S.alone 1) ok.1 F h) F.2.2.2.2).mono (fun _ a => a.1) fun W a D q =>
    append_hold (a.1 (based_append D).1 q) (a.2 (based_append D).2 q), fun L w g texts ad h sh pl => ?_, fun _ _ _ _ _ => verdict_lt (S := S.alone _) ..⟩
  refine ((T.batch L w (fun c s t d => S.strewn L w g texts "embedded" 0 [c, s, t, d]) ad h.1 fun c s t d => let ⟨_, k⟩ := spread_embedded ok.1 h c s t d; k.symm ▸ Format.looked ok.1 h.2 ..).append
    (fills_keys _ (S.strewn L w g texts)) F.2.2.2.1).mono (fun _ a => a.1) fun W ⟨b, l⟩ D hw hg own ask O => ?_
  subst hw hg
  have b := b (ok.split ad D).2 rfl fun _ _ _ _ _ _ _ _ => l "embedded" (by decide) _ _ (ideal_le ..)
  have A : Spread S H most L W texts := ⟨(ok.split ad D).1, ok.2.2.2.2, F, P, lim, T, reach, h, sh, (ok.split ad D).2, b.1, fun key m i x => l key m i x (ideal_le ..)⟩
  have no {key} (m : key ∈ S.keys) (k : ∀ l, own key l = 0) (l) : W ⟨.own, 0, key⟩ l = 0 := eq_of_small (k l ▸ O key m l) (D.1 ..) (by simp)
  have num (k : ∀ l, own "number" l = 0) (j) (_ : j < S.turns) := A.untold (j := j) fun e _ => by simp [mine, picked, atRow, Ex.sums, no (show "number" ∈ S.keys by unfold Terms.keys; split <;> simp) k]
  have rd (k : ∀ l, own "reveal" l = 0) (q : S.question ≠ 0) : S.unveilRule.Hold W := fun e _ => at_iff.2 ⟨by simp [A.packed, atRow, Ex.sums, no (show "reveal" ∈ S.keys by simp [Terms.keys, q]) k], nofun⟩
  refine ⟨?_, b.2⟩
  rcases ask with rfl | ⟨n, text, m, cl, rfl⟩ | ⟨n, hn, rfl⟩
  · exact A.rules (num fun _ => rfl) (rd fun _ => rfl)
  · replace cl := cl.imp_left (·.more (n := S.rows) (min_le_left ..))
    obtain ⟨hn, k⟩ := pl n text m cl.1
    obtain ⟨c, hc, s, -, f, hf, rfl⟩ := placed ok.2.1 hn
    simp only [Batch.holds, Nat.mul_add_div (Nat.zero_lt_of_lt hf), Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hf, Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hc, add_zero] at k
    exact A.rules (A.client hc hf (by simp only [textAt, List.getD_eq_getElem?_getD, Option.mem_def.1 m, Option.getD_some]) cl k O) (rd (by simp [Request.ownAt, Request.own]))
  obtain ⟨c, hc, s, hs, u, hu, rfl⟩ := placed ok.2.1 hn
  refine A.rules (num (by simp [unveilOwn])) fun q e he => at_iff.2 ⟨fun a m => ?_, nofun⟩
  rw [A.unveil he hc hu hs (fun i => eq_of_small (by simpa [unveilOwn] using O "reveal" (by simp [Terms.keys, q]) [i]) (D.1 ..) (by split_ifs <;> simp)) a m, A.verdict q hc hs hu]
  exact dvd_sub_comm.1 (O "verdict" (by simp [Terms.keys, q]) [])
end KL.Ends.Model
