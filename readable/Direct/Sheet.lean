-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Sheet. The move is in Direct/Move. -/
import Direct.SheetSettle
import Direct.SheetWords
import Direct.SheetBits
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
theorem key_eq {y} (m : o.sheets[sheet.number]? = some y) : o.sheets[sheet.number]! = y := by simp [getElem!_def, m]
theorem spec_newSheet {name grain masked} : Spec (newSheet.V name grain masked) μ o s 0 0 fun x μ' o' s' => μ' = μ ∧ Quiet o o' ∧
    ∃ y ∈ o'.sheets[x.number]?, y.size = 0 ∧ y.grain = grain ∧ y.maskedWeights = masked :=
  (exact_newSheet.spec μ).mono fun _ _ _ _ _ _ ⟨a, b, y, d, e, f, g, _⟩ => ⟨a, d ▸ .refl, y, by simp [d, b], e, f, g⟩
theorem spec_add {shape} : Spec (Sheet.add.V sheet shape) μ o s 0 0 fun x μ' o' s' => μ' = μ ∧ Quiet o o' ∧ x.Picks ∧ Even x.key ∧ x.key < 2 * s'.count ∧
    x.key = key o sheet ∧ x.shape = c :: shape ∧ ∃ first, x = area o.sheets[sheet.number]!.all first shape ∧
      (o.sheets[sheet.number]!.size = 0 → first = 0) :=
  (exact_add.spec μ).mono fun _ _ _ _ _ _ ⟨a, b, d, e, f, _, g, y, m, first, _, i, j, k⟩ =>
    ⟨a, k ▸ .refl, d, e, b ▸ f, by rw [key, key_eq m, j]; rfl, g, first, key_eq m ▸ j, key_eq m ▸ i⟩
theorem spec_add_stops {shape} : Spec (Sheet.add.V sheet shape) μ o s 0 0 fun x μ' o' s' => x.Stops shape ∧ μ' = μ ∧ Quiet o o' ∧ x.Picks ∧
    Even x.key ∧ x.key < 2 * s'.count ∧ x.key = key o sheet ∧ x.shape = c :: shape :=
  (exact_add.spec μ).mono fun _ _ _ _ h _ ⟨a, b, d, e, f, _, g, y, m, _, _, _, j, k⟩ => let v := (h.sheets.1 y (Array.mem_of_getElem? m)).all
    ⟨j ▸ area_stops ⟨v.1, v.2.1⟩ _ _, a, k ▸ .refl, d, e, b ▸ f, by rw [key, key_eq m, j]; rfl, g⟩
theorem spec_addShared {n masks} : Spec (Sheet.addShared.V sheet n masks) μ o s 0 0 fun x _ o' _ => Quiet o o' ∧ x.entry = id ∧ Even x.key ∧ x.shape = [n] :=
  (exact_addShared.spec μ).mono fun _ _ _ _ _ _ ⟨_, a, b, d, _, _, e, _⟩ => ⟨e ▸ .refl, a, b, d⟩
theorem spec_hold : Spec (Sheet.hold.V sheet) μ o s 0 0 fun _ μ' o' s' => μ' = μ ∧ s' = s ∧ Quiet o o' :=
  ((@exact_held _ o s sheet _ (· + 1)).spec μ).mono fun _ _ _ _ _ _ ⟨a, b, d⟩ => ⟨a, b, d ▸ .refl⟩
theorem spec_release : Spec (Sheet.release.V sheet) μ o s 0 0 fun _ μ' o' s' => μ' = μ ∧ s' = s ∧ Quiet o o' :=
  ((@exact_held _ o s sheet _ (· - 1)).spec μ).mono fun _ _ _ _ _ _ ⟨a, b, d⟩ => ⟨a, b, d ▸ .refl⟩
theorem commit_spec : Spec (Sheet.commit.V sheet) μ o s 0 0 fun _ _ o' s' => ∃ y ∈ o.sheets[sheet.number]?, (∀ k ∈ keys y, s'.Fixed k) ∧
    (∀ k, k ∈ s'.pending ↔ k ∈ s.pending ∧ k ∉ keys y) ∧ ∃ x columns, y.size ≤ x.rows * columns ∧ y.grain ∣ columns ∧
      o' = { settled y.all.key o with sheets := o.sheets.modify sheet.number ({ · with oracle := x, columns, size := x.rows * columns })
                                      openSheets := o.openSheets ++ [sheet] } := by
  intro r h; unfold Sheet.commit.V; refine wp_bind (wp_state_of fun y m _ => ?_)
  wp_use wp_chooseCode h.state.1; rintro ⟨code, rows⟩ t ⟨g, two, points, length, -⟩; wp_steps; rename_i room
  wp_use wp_commitOracle g.fine; rintro x t' ⟨g', fine, rfl, rfl⟩; wp_step; refine wp_change ?_
  have G := g.trans g'; obtain ⟨h', later⟩ := fine_gains h G; have u := h'.sheets.1 y (Array.mem_of_getElem? m)
  wp_use wp_settle h' m (fun _ => ⟨rfl, rfl, rfl⟩) rfl; rintro _ ⟨_, s'⟩ ⟨rfl, pending, now, -, on⟩; wp_step
  have early : y.last = false := Bool.eq_false_iff.2 fun e => (u.last e).2 (now _ (.head _)).1
  obtain ⟨μ', meant, old⟩ := meant_exists (μ := μ) (y := { y with oracle := x, columns := x.code.length / c, size := x.rows * (x.code.length / c) })
    (keys_nodup h m :) fun q v => (u.dealt q v).2.1
  dsimp only at length two
  have columns := (congrArg (· / c) length).trans (Nat.mul_div_cancel_left _ h.state.2.1)
  obtain ⟨-, a, b, d⟩ := on μ μ' h' old meant (by simpa [SheetState.V.answered, early] using fine) (by dsimp only; omega) (by simp [early, Nat.mul_div_cancel' (Dvd.intro _ length.symm)])
  refine ⟨μ', later_trans later (later_trans a (later_of .refl)), { b with sheets := ⟨b.sheets.1, List.forall_mem_append.2 ⟨b.sheets.2,
    List.forall_mem_singleton.2 ⟨_, modified m _, (now _ (.head _)).2, by simp [early], points⟩⟩⟩ },
    ⟨y, m, (now · · |>.2), G.pending ▸ pending, x, _, (of_decide_eq_true room).2, ?_, rfl⟩, fun ⟨e, owes⟩ => ⟨?_, trivial⟩⟩
  · rw [columns]; simpa using Dvd.dvd.mul_left (Nat.dvd_lcm_left ..) _
  · obtain ⟨i, j⟩ := d (Iff.mp owes_of owes); simpa using (holds_gains (r := r + 0) h G).1 ⟨by rw [← j]; exact e, i⟩
theorem commitLast_spec : Spec (Sheet.commitLast.V sheet) μ o s 0 0 fun _ _ o' s' => ∃ y ∈ o.sheets[sheet.number]?, (∀ k ∈ keys y, s'.Fixed k) ∧
    ∃ x answers, o' = { settled y.all.key o with sheets := o.sheets.modify sheet.number ({ · with oracle := x, answers, last := true }) } := by
  intro r h; unfold Sheet.commitLast.V; refine wp_bind (wp_lift (wp_choice fun l => ?_))
  rcases l with _ | ⟨bits, _ | ⟨t, _ | _⟩⟩ <;> try exact wp_lift wp_fail
  wp_steps; refine wp_state_of fun y m _ => ?_; wp_steps
  wp_use wp_commitWord; rintro q _ ⟨⟨_, _, rfl⟩, fine⟩; wp_step; refine wp_sendSealed fun answers shape => wp_bind (wp_change ?_)
  have G := (Gains.refl h.state.1).to_at none ‹_›; obtain ⟨h', later⟩ := fine_gains h G; have u := h'.sheets.1 y (Array.mem_of_getElem? m)
  refine wp_mono (wp_settle h' m (fun _ => ⟨rfl, rfl, rfl⟩) rfl) ?_; rintro _ ⟨_, s'⟩ ⟨rfl, -, now, -, on⟩
  have pos := h.state.2.1
  generalize hz : SheetState.V.mk .. = z at on
  obtain ⟨μ', e⟩ := meant_exists (μ := μ) (y := z) (by subst hz; exact (keys_nodup h m :)) (by subst hz; exact fun q v => (u.dealt q v).2.1)
  subst hz
  obtain ⟨-, a, b, d⟩ := on μ μ' h' e.2 e.1 (fine _ shape) (by positivity) ⟨rfl, by rw [mul_add, mul_comm]; exact Nat.le_add_right .., rfl⟩
  exact ⟨μ', later_trans later a, b, ⟨y, m, (now · · |>.2), _, _, rfl⟩, fun ⟨e, owes⟩ => ⟨⟨(d owes).2 ▸ e, (owes_gains h G).1 (d owes).1⟩, trivial⟩⟩
theorem spec_commit : Spec (Sheet.commit.V sheet) μ o s 0 0 fun _ _ o' s' => Quiet o o' ∧ s'.Fixed (key o sheet) :=
  commit_spec.mono fun _ _ _ _ _ _ ⟨y, m, a, _, _, _, _, _, e⟩ => ⟨e ▸ .refl, by rw [key, key_eq m]; exact a _ (.head _)⟩
theorem spec_commitLast : Spec (Sheet.commitLast.V sheet) μ o s 0 0 fun _ _ o' s' => Quiet o o' ∧ s'.Fixed (key o sheet) :=
  commitLast_spec.mono fun _ _ _ _ _ _ ⟨y, m, a, _, _, e⟩ => ⟨e ▸ .refl, by rw [key, key_eq m]; exact a _ (.head _)⟩
theorem spec_weights : Spec (Sheet.weights.V sheet) μ o s 0
    (fun W _ => ∑ card ∈ range c, ∑ i ∈ range o.sheets[sheet.number]!.size, W [card, i] * μ (key o sheet) [card, i])
    fun W μ' o' s' => μ' = μ ∧ W.shape = [c, o.sheets[sheet.number]!.size] ∧ s'.Fixed (key o sheet) ∧
      o' = { o with sheets := o.sheets.modify sheet.number ({ · with dealt := [] }), pool := o'.pool, spare := o'.spare } :=
  fun r h => (exact_weights.spec μ).use r h fun _ _ _ _ l f ⟨a, b, d, _, _, e⟩ g => ⟨_, l, f, ⟨a, b, (l.keeps _ d).1, by rw [e]⟩, a ▸ g⟩
theorem spec_addPool {n} : Spec (Sheet.addPool.V sheet n) μ o s 0 0 fun _ _ o' _ => Quiet o o' :=
  (exact_addPool.spec μ).mono fun _ _ _ _ _ _ ⟨_, _, _, e, _⟩ => e ▸ .refl
theorem spec_addSpare {n} : Spec (Sheet.addSpare.V sheet n) μ o s 0 0 fun _ _ o' _ => Quiet o o' :=
  (exact_addSpare.spec μ).mono fun _ _ _ _ _ _ ⟨_, _, _, e, _⟩ => e ▸ .refl
theorem settled_new {k} (h : o.Fine μ s) (new : 2 * s.count ≤ k) : settled k o = o := by
  have none {α} {l : List α} {f : α → ℕ} (a : ∀ x ∈ l, f x < 2 * s.count) : l.partition (f · = k) = ([], l) := by
    simpa using fun x m => by have := a x m; omega
  rw [settled, none h.named.1, List.map_congr_left (g := id) fun z m => by rw [settledStack, none (h.named.2 z (by simpa using m))]; simp]; simp
theorem wp_refill {β n Q} {b : Prop} [Decidable b] {m : StateT Oracles.V V β} (r) (h : o.Fine μ s) (last : ∀ μ' o' s', o.Later μ s μ' o' s' →
    o'.Fine μ' s' → (Quiet o o' ∧ o'.promised = o.promised ∧ o'.valued = o.valued ∧ o'.stack = o.stack ∧
      ∀ i < o.sheets.size, o'.sheets[i]? = o.sheets[i]?) → (o'.Holds μ' s' r → o.Holds μ s r) → wp m (o', s') Q) :
    wp (if b then do
      let x ← newSheet.V "masks" 1 0; let p ← StateT.lift (pure Setting.parameters); Sheet.addPool.V x (n + p.pool); Sheet.commit.V x; m
      else m) (o, s) Q := by
  refine wp_ite (fun _ => wp_bind ((exact_newSheet.spec μ).use r h ?_)) fun _ => last μ o s later_refl h ⟨.refl, rfl, rfl, rfl, fun _ _ => rfl⟩ id
  rintro x _ _ _ l₁ h₁ ⟨rfl, number, y, rfl, -, -, -, new, -⟩ g₁; wp_step
  refine (exact_addPool.spec _).use r h₁ ?_; rintro _ _ _ _ l₂ h₂ ⟨rfl, f, z, rfl, all⟩ g₂
  refine wp_bind (commit_spec.use r h₂ ?_); rintro _ μ' _ _ l₃ h₃ ⟨y', m, -, -, _, _, -, -, rfl⟩ g₃
  obtain rfl : f y = y' := by simpa [number, Array.getElem_modify] using m
  have := settled_new h (all y ▸ new)
  refine last μ' _ _ (later_trans l₁ (later_trans l₂ l₃)) h₃ ⟨.refl, congrArg (·.promised) this, congrArg (·.valued) this, congrArg (·.stack) this,
    fun i m => by simp [number, Array.getElem?_modify, Array.getElem?_push, m.ne, m.ne']⟩ fun e => ?_
  simpa using (g₁ (g₂ (g₃ (by simpa using e)).1).1).1
theorem spec_masks {shape} : Spec (masks.V shape) μ o s 0 0 fun x _ o' s' => Quiet o o' ∧ o'.promised = o.promised ∧ o'.valued = o.valued ∧
    o'.stack = o.stack ∧ (∀ i < o.sheets.size, o'.sheets[i]? = o.sheets[i]?) ∧ x.Picks ∧ Even x.key ∧ x.shape = shape ∧ s'.Fixed x.key := by
  intro r h; unfold masks.V; wp_steps
  have take {μ' o' s' x Q} {f : _ → Oracles.V} (h : Oracles.V.Fine μ' o' s') (m : x ∈ o'.pool.toList ++ o'.spare.toList) (g : ∀ s'' y, Gains s' s'' 0 →
      y.Picks ∧ Even y.key ∧ y.shape = shape ∧ s''.Fixed y.key → Q y (f o', s'')) : wp (do
        StateT.lift (V.fixed x.masks); StateT.modifyGet fun s => (PUnit.unit, f s); pure (Secret.part.V x.masks x.used shape)) (o', s') Q := by
    wp_use wp_fixed h.state.1; rintro _ _ ⟨a, b⟩; wp_step
    obtain ⟨d, e, i⟩ := h.pools x m; obtain ⟨n, i⟩ := List.length_eq_one_iff.1 i
    exact g _ _ a ⟨d.part .., e, by simp [Secret.part.V, Secret.view.V, i], b⟩
  refine wp_elim (fun _ => wp_elim (fun _ => ?_) fun x m => take h (by simp [(Option.filter_eq_some_iff.1 m).1]) fun s' y g u => ?_) fun _ _ => ?_
  rotate_left
  · obtain ⟨a, b⟩ := fine_gains h g; have m := (Option.filter_eq_some_iff.1 m).1
    exact ⟨μ, later_trans b (later_of .refl), { a with pools := by simpa [m, or_imp, forall_and] using a.pools },
      ⟨.refl, rfl, rfl, rfl, fun _ _ => rfl, u⟩, fun e => ⟨by simpa using (holds_gains h g).1 ⟨e.1, Iff.mp owes_of e.2⟩, trivial⟩⟩
  all_goals
    wp_steps
    refine wp_refill r h ?_
    · intro μ' o' s' l h' same back; wp_step
      refine wp_elim (fun _ => wp_lift wp_fail) fun x m => take h' (by simp [(Option.filter_eq_some_iff.1 m).1]) fun s' y g u => ?_
      obtain ⟨a, b⟩ := fine_gains h' g; have m := (Option.filter_eq_some_iff.1 m).1
      exact ⟨μ', later_trans l (later_trans b (later_of .refl)), { a with pools := by simpa [m, or_imp, forall_and] using a.pools },
        ⟨same.1, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2, u⟩, fun e => ⟨by simpa using back (by simpa using (holds_gains h' g).1 ⟨e.1, Iff.mp owes_of e.2⟩), trivial⟩⟩
theorem spec_commitWords {name arrays} : Spec (commitWords.V name arrays) μ o s 0 0 fun all _ o' s' => o'.tie = o.tie ∧ o'.stack = o.stack ∧
    all.map (fun w => (w.places, w.width)) = arrays ∧ ∀ w ∈ all, Even w.key ∧ s'.Fixed w.key ∧ w.places ≤ w.rows * w.run :=
  commitWords_spec.mono fun _ _ _ _ _ _ ⟨a, _, b⟩ => ⟨by rw [a], by rw [a], b⟩
theorem spec_claimWords {w : Words} {onPlace onWord : ArrV} {onCard : Option ArrV} (places : onPlace.shape.length = 2 → onPlace.shape[0]! = c)
    (cards : ∀ a ∈ onCard, a.shape = [c]) (words : onWord.shape.length = 1) : Spec (Words.claim.V w onPlace onCard onWord) μ o s
    (∑ card ∈ range c, ∑ p ∈ range onPlace.shape.getLast!, ∑ j ∈ range w.width,
      onPlace ([card].take (onPlace.shape.length - 1) ++ [p]) * onCard.elim 1 (· [card]) * onWord [j] * μ w.key [card, p, j])
    0 fun _ μ' o' _ => μ' = μ ∧ o' = { o with words := o'.words } :=
  ((@exact_claimWords _ o s w _ _ _ _ places cards words).spec μ).mono fun _ _ _ _ _ _ ⟨a, _, _, b⟩ => ⟨a, b⟩
theorem spec_closeWords {w} : Spec (Words.close.V w) μ o s 0 0 fun _ μ' o' s' => μ' = μ ∧ s' = s ∧ o' = { o with words := o'.words } :=
  exact_closeWords.spec μ
/-- Once x is fixed, Holds says that its entries are bounded (Owes.bounded). -/
theorem spec_bound {x : SecretV} {width} (linear : x.Linear) (even : Even x.key) (named : x.key < 2 * s.count) :
    Spec (bound.V sheet x width) μ o s 0 0 fun _ μ' o' s' => μ' = μ ∧ s' = s ∧ o'.bounded = o.bounded ++ [⟨sheet, x, width, none⟩] :=
  fun _ h => exact_bound linear even named h fun o' l f e => ⟨μ, l, f, ⟨rfl, rfl, by rw [e]⟩, fun g => by
    rw [e] at g; exact ⟨⟨g.1, g.2.1, g.2.2, fun z m => g.2.3 z (List.mem_append_left _ m)⟩, trivial⟩⟩
theorem spec_layBits : Spec (layBits.V sheet) μ o s 0 0 fun _ μ' o' _ => μ' = μ ∧ o'.ending = o.ending :=
  (exact_layBits.spec μ).mono fun _ _ _ _ _ _ ⟨a, _, b⟩ => ⟨a, by rw [b]⟩
theorem spec_testBits : Spec testBits.V μ o s 0 0 fun _ μ' o' _ => μ' = μ ∧ o'.ending = o.ending :=
  testBits_spec.mono fun _ _ _ _ _ _ ⟨a, _, b⟩ => ⟨a, by rw [b]⟩
end Readable.Direct
