-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ClassParted.lean: a classifier with a word of its own can be filled. Each half of the slots takes its cells from its own model's filling. -/
import KL.ClassWorkedBack
namespace KL.Behind
open Finset Function Spec Ends Model Bridge Says
variable (S : Model)
def rowKeys : List String := ["safeguard/earlier", "safeguard/clear", "safeguard/answer", "safeguard/verdict"]
def turnKeys : List String := ["score", "noise", "noise#stored", "margins"]
def idleKeys : List String := ["head/clear/table", "head/clear/slope", "head/clear/lever"]
/-- The cells that follow the all-clear word. -/
def split (n : Nm) : Bool := n.kind = .cell ∧ n.key ∈ rowKeys ++ turnKeys ++ idleKeys
/-- Such a cell is read in a turn of this half, or at the slot, if that is known to lie in this half. -/
def reach (late free : Bool) (n : Nm) (at' : Option Ix) : Bool := ¬split n ∨ n.key ∈ turnKeys ∧ decide (half S ≤ S.first n.layer) = late ∨ n.key ∈ rowKeys ∧ free ∧ at' = some (.on [S.slot])
def sided (late : Bool) : Bool → Ex → Bool
  | _, .num _ | _, .tie .. => true
  | free, .leaf n l => reach S late free n l[2]?
  | free, .add a b | free, .mul a b => sided late free a && sided late free b
  | free, .sum v a@(.mul (.tie p q) b) => if v = S.slot ∧ q = var S.slot ∧ ∃ j < S.turns, p = shift (S.first j) (S.its j) ∧ decide (half S ≤ S.first j) = late then sided late true b else sided late (free ∧ v ≠ S.slot) a
  | free, .sum v a => sided late (free ∧ v ≠ S.slot) a
def within (late free : Bool) (R : Rules) : Bool := R.zero.all (sided S late free) ∧ R.bits.all (fun q => reach S late free q.1.table q.1.ixs[1]?) ∧ R.within.all (¬split ·.1)
/-- **The check.** -/
def halved (promised : Rules) : Bool := S.differs ≠ 0 → (∀ R ∈ promised :: S.body.rules S.toBatch :: S.tokenRules :: S.markRules :: S.patternRules :: S.limitRules :: (List.range S.body.probes).map S.probeRules, R.only (¬split ·)) ∧ (∀ q ∈ S.branch.data, ¬split q.1) ∧
  (∀ late : Bool, within S late true (side S late).verdictRules) ∧ ∀ j < S.turns, let late := half S ≤ S.first j; within S late false ((side S late).headRules j) ∧ within S late false (S.headGuard j)
/-- U is W in this half. -/
structure Agree (late : Bool) (U W : World) : Prop where
  off : ∀ n, ¬split n → U n = W n
  turn : ∀ n, n.key ∈ turnKeys → decide (half S ≤ S.first n.layer) = late → U n = W n
  row : ∀ n l, n.key ∈ rowKeys → decide (half S ≤ l.getD 2 0) = late → U n l = W n l
variable {S} {late : Bool} {U W : World} {e : Env}
theorem Agree.reach (A : Agree S late U W) {free n a l} (h : reach S late free n a) (k : free → decide (half S ≤ e S.slot) = late) (v : ∀ x ∈ a, l.getD 2 0 = x.val e) : U n l = W n l := by
  rcases of_decide_eq_true h with u | u | ⟨u, f, rfl⟩; exacts [congrFun (A.off n u) l, congrFun (A.turn n u.1 u.2) l, A.row n l u (by rw [v _ rfl, Ix.val_one]; exact k f)]
theorem Agree.val (A : Agree S late U W) (ok : S.ok) (mid : ∃ j < S.turns, S.first j = half S) (free a) : ∀ e, sided S late free a → Ok e → (free → decide (half S ≤ e S.slot) = late) → a.val U e = a.val W e := by
  have plain {free : Bool} {v a} (ih : ∀ e, sided S late (decide (free ∧ v ≠ S.slot)) a → Ok e → (decide (free ∧ v ≠ S.slot) → decide (half S ≤ e S.slot) = late) → a.val U e = a.val W e) e
      (h : sided S late (decide (free ∧ v ≠ S.slot)) a) (o : Ok e) (k : free → decide (half S ≤ e S.slot) = late) : (Ex.sum v a).val U e = (Ex.sum v a).val W e :=
    sum_congr rfl fun i m => ih _ h (o.update (Nat.le_of_lt_succ (mem_range.1 m))) fun z => have z := of_decide_eq_true z; by rw [update_of_ne z.2.symm]; exact k z.1
  fun_induction sided S late free a with
  | case1 | case2 => exact fun _ _ _ _ => rfl
  | case3 free n l => exact fun e h _ k => A.reach h k fun x m => by simp only [vals, List.getD_eq_getElem?_getD, List.getElem?_map, Option.mem_def.1 m]; rfl
  | case4 _ a b i j => exact fun e h o k => have h := Bool.and_eq_true_iff.1 h; congrArg₂ (· + ·) (i e h.1 o k) (j e h.2 o k)
  | case5 _ a b i j => exact fun e h o k => have h := Bool.and_eq_true_iff.1 h; congrArg₂ (· * ·) (i e h.1 o k) (j e h.2 o k)
  | case6 free v p q b y ih =>
    obtain ⟨rfl, rfl, j, hj, rfl, z⟩ := y
    refine fun e h o _ => sum_congr rfl fun i m => ?_
    have o' := o.update (v := S.slot) (Nat.le_of_lt_succ (mem_range.1 m))
    show Ex.val U (_ * _) _ = Ex.val W (_ * _) _; rw [Ex.val_mul, Ex.val_mul, Ex.val_tie, Ex.val_tie]; split_ifs with u; swap; · simp
    have lt := (turn_lt ok.1.2.2.1 ok.2.2.2.1.2.2 hj o).1; replace u : S.first j + e (S.its j) = i := by simpa using u
    rw [ih _ h o' fun _ => by rw [update_self, ← z]; exact decide_eq_decide.2 (late_iff ok mid hj (u ▸ Nat.le_add_right ..) (u ▸ lt))]
  | case7 free v p q b y ih => exact plain ih
  | case8 free v a _ ih => exact plain ih
theorem Agree.at (A : Agree S late U W) (ok : S.ok) (mid : ∃ j < S.turns, S.first j = half S) {free R} (c : within S late free R) (o : Ok e) (k : free → decide (half S ≤ e S.slot) = late) (h : R.At W e) : R.At U e := by
  simp only [within, decide_eq_true_eq, List.all_eq_true] at c
  exact ⟨fun a m => A.val ok mid _ a e (c.1 a m) o k ▸ h.zero a m, fun q m i hi => by
    rw [Cell.bits, A.reach (c.2.1 q m) k fun x y => by simp only [vals, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map, Option.mem_def.1 y]; rfl]; exact h.bits q m i hi,
    fun q m => A.off _ (c.2.2 q m) ▸ h.within q m⟩
/-- The other cells don't follow it. -/
theorem laid_facing {c w g R} (r : S.ranked) (r' : (S.facing c).ranked) {key} (k : ¬split (cell key)) (i l) : (key ∈ tableKeys → (S.facing c).table w g R key i l = S.table w g R key i l) ∧
    (key ∈ storeKeys → (S.facing c).store w (S.logits w) g R key i l = S.store w (S.logits w) g R key i l) := by
  have n : (S.facing c).nextAt = S.nextAt := by funext Λ g x t; simp only [nextAt, Model.answer, r, r', true_or, if_true]; rfl
  simp only [split, rowKeys, turnKeys, idleKeys, true_and, decide_eq_true_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at k
  have st : (S.facing c).stateAt = S.stateAt := by funext g r p t; induction t with | zero => rfl | succ t ih => simp only [stateAt, ih]; rfl
  constructor <;> intro m <;> simp only [st, Model.table, store, Model.early, common, shared, numberAt, racing, trackAt, raceAt, bentAt, n, k, List.mem_cons, List.not_mem_nil, or_false, if_false]; swap; · rfl
  iterate 6 refine if_ctx_congr .rfl (fun _ => rfl) fun _ => ?_
  refine congrArg bit (if_ctx_congr .rfl (fun _ => rfl) fun _ => if_ctx_congr .rfl (fun _ => rfl) fun _ => absurd m ?_)
  simp only [tableKeys, commonKeys, List.mem_cons, List.not_mem_nil, or_false, not_or] at *; tauto
variable {H : Body.Honest} {most : ℕ}
/-- The honest verdict at number i, by its half's model. -/
noncomputable def byHalf (S : Model) (H : Body.Honest) (w g : Tensors) (t : Texts) (i : ℕ) : ℕ := ((side S (S.cards * half S ≤ i)).honest H).verdict w g (t.getD i ([], []))
theorem parted_fills (ok : S.ok) (F : S.fits H most) (forced : S.body.ForcedOn S.toBatch S.Lined) (T : S.body.TotalOn H S.toBatch S.Lined) (far : S.Reaches H most ∧ (S.gauged → S.bears S.rows)) (lim : S.Limited)
    (k : parts S) (z : S.differs ≠ 0) (two : S.slots = 2 * half S) (mid : ∃ j < S.turns, S.first j = half S) (c : halved S (H.promised S.toBatch)) {w g} (h : S.Valid H w) (sh : S.Shaped g) (texts : Texts) :
    Fills (·.kind = .cell) fun W => Spec.Based S.branch.data W → W.weights = w → W.guard = g → ∀ own, ((∃ i, ∃ text ∈ texts[i]?, S.claim w text.1 text.2 ∧ own = (request text.1 text.2).own S.toTerms i) ∨
      ∃ i < S.cards * S.slots, own = unveilOwn i (byHalf S H w g texts i)) → Owns S.toTerms W own → (parted S).Hold W ∧ (H.promised S.toBatch).Hold W := by
  let R c s := S.served (texts.getD (S.cards * s + c) ([], []))
  obtain ⟨plain, data, rows, turns⟩ := of_decide_eq_true c z; simp only [List.forall_mem_cons, List.forall_mem_map, List.mem_range] at plain
  obtain ⟨V, small, fill⟩ := filling ok F forced T far lim h sh texts
  obtain ⟨V', small', fill'⟩ := fills_laid (S.facing S.expects) w g R; replace fill' := fill' V' fun _ _ => rfl
  refine ⟨fun n l => if split n ∧ (n.key ∈ turnKeys ∧ half S ≤ S.first n.layer ∨ n.key ∈ rowKeys ∧ half S ≤ l.getD 2 0) then V' n l else V n l, fun n l => by dsimp only; split; exacts [small' .., small ..], ?_⟩
  rintro W a D rfl rfl own ask O
  let U (late : Bool) : World := fun n => if split n then (if late then V' n else V n) else W n
  have off late n (y : ¬split n) : U late n = W n := if_neg y
  have cells {n} (y : split n) : n.kind = .cell := (of_decide_eq_true y).1
  have apart key (m : key ∈ turnKeys) : key ∉ rowKeys := by revert key; decide
  have A late : Agree S late W (U late) := ⟨fun n y => (off _ n y).symm, fun n m e => by
      by_cases y : split n; swap; · exact (off _ n y).symm
      funext l; rw [a n (cells y)]; subst e; by_cases u : half S ≤ S.first n.layer <;> simp [U, y, m, apart _ m, u], fun n l m e => by
      by_cases y : split n; swap; · rw [off _ n y]
      rw [a n (cells y)]; subst e; by_cases u : half S ≤ l.getD 2 0 <;> simp [U, y, m, mt (apart _) (not_not.2 m), u, -List.getD_eq_getElem?_getD]⟩
  have w late : (U late).weights = W.weights ∧ (U late).guard = W.guard := ⟨funext₂ fun i k => off late ⟨.weight, i, k⟩ (by simp [split]), funext₂ fun i k => off late ⟨.guard, i, k⟩ (by simp [split])⟩
  have B late : Spec.Based S.branch.data (U late) := ⟨fun n l => by simp only [U]; split_ifs; exacts [small' .., small .., D.1 ..], fun q m l y => (congrFun (off _ _ (data q m)) l).trans (D.2 q m l y)⟩
  obtain ⟨A₁, body, more⟩ := fill (U false) (fun n y => by
    by_cases u : split n; exacts [if_pos u, (off _ n u).trans ((a n y).trans (funext fun _ => if_neg (u ·.1)))]) (B _) (w _).1 (w _).2
  have back {X : Rules} (o : X.only (¬split ·)) (y : X.Hold (U false)) : X.Hold W := y.alike (fun n m => (off _ n (of_decide_eq_true m)).symm) o
  have r := side_ranked (k z).1 (p := True); simp only [side, if_true] at r
  have A₂ : Filled (S.facing S.expects) H most (U true) R := by
    have ok' := side_ok ok k (p := True); simp only [side, if_true] at ok'
    have e : (U true).weights = (U false).weights ∧ (U true).guard = (U false).guard := ⟨(w _).1.trans (w _).1.symm, (w _).2.trans (w _).2.symm⟩
    refine ⟨ok', F, fun t _ x _ y => .of ok' forced lim (B _) ((w true).1.symm ▸ h.2 :) ((back plain.2.1 body).alike (fun n m => off _ n (of_decide_eq_true m)) plain.2.1) t x y, e.1 ▸ A₁.short, far, ((w true).1.symm ▸ h :), ((w true).2.symm ▸ sh :), (based_append (B _)).2, ?_, A₁.served⟩
    rw [(w _).1, (w _).2]; have L := A₁.laid; rw [(w _).1, (w _).2] at L
    refine ⟨fun key m i l => ?_, fun key m i l => ?_⟩ <;> by_cases y : split (cell key i)
    · rw [← fill'.1 key m i l]; funext _; simp only [planes, U, y, if_true]
    · rw [(laid_facing (k z).1.1 r y i l).1 m, ← L.1 key m i l]; funext _; simp only [planes, off _ _ y]
    · simpa only [U, y, if_true] using fill'.2 key m i l
    · have := L.2 key m i l; rw [off _ _ y] at this ⊢; erw [(laid_facing (k z).1.1 r y i l).2 m]; exact this
  have Y (p : Prop) [Decidable p] : Filled (side S p) H most (U p) R := by by_cases u : p; exacts [by simpa only [side, u, if_true, decide_true] using A₂, by simpa only [side, u, if_false, decide_false] using A₁]
  have q := (ranked_is (k z).1.1).2.1
  have O' late : Owns S.toTerms (U late) own := fun key m l => off late ⟨.own, 0, key⟩ (by simp [split]) ▸ O key m l
  have M (p : Prop) [Decidable p] : MineBy (side S p) (U p) R := fun c hc s => by
    have num : "number" ∈ S.keys := by simp [Terms.keys, q]
    rcases ask with ⟨n, text, m, cl, rfl⟩ | ⟨n, -, rfl⟩; swap; · exact .inl (by simpa [unveilOwn] using O' p _ num _)
    by_cases u : S.cards * s + c = n; swap; · exact .inl (by simpa [Request.own, u] using O' p _ num [S.cards * s + c])
    have v := cl.1.more (n := S.rows) (min_le_left ..)
    refine .inr ?_; simp only [R, u, List.getD_eq_getElem?_getD, Option.mem_def.1 m, Option.getD_some, Model.served, if_pos v, (w _).1]; exact ⟨⟨v, cl.2⟩, u ▸ O' p⟩
  have G : S.guardRules.Hold (U false) := A₁.guardRules q
  refine ⟨.all ?_, back plain.1 more⟩
  simp only [List.forall_mem_cons, List.cons_append, List.forall_mem_append, List.forall_mem_map, List.mem_range]
  refine ⟨back plain.2.1 body, back plain.2.2.1 A₁.tokenRules, fun j hj e o => (A _).at ok mid (turns j hj).1 o nofun (((Y _).turnRules (M _) hj).1 e o), .all ?_, fun e o => ?_,
    fun j hj e o => (A _).at ok mid (turns j hj).2 o nofun (((Y _).turnRules (M _) hj).2 q e o)⟩
  · have G := Watches.of (s := 0) G
    simp only [List.forall_mem_cons, List.forall_mem_map, List.mem_range]
    refine ⟨back plain.2.2.2.1 G.marks, back plain.2.2.2.2.1 G.patterns, fun e o => (answering_at ⟨(k z).1, (k z).2.1⟩ two ok.1.2.2.1 o).2 ?_, back plain.2.2.2.2.2.1 G.limits, fun i hi => back (plain.2.2.2.2.2.2 i hi) (G.probes i hi)⟩
    exact (A _).at ok mid (by simpa only [side, decide_eq_true_eq] using rows (half S ≤ e S.slot)) o (fun _ => rfl) ((Watches.of ((Y _).guardRules q)).answer e o rfl)
  obtain ⟨hc, hs, -⟩ := A₁.common.sizes o
  refine at_iff.2 ⟨List.forall_mem_singleton.2 (dvd_sum fun c hc' => dvd_sum fun s hs' => ?_), nofun⟩
  simp only [size_eq hc, size_eq hs, mem_range] at hc' hs'
  simp only [ok.2.2.2.2.2.1.2.1, Bool.false_eq_true, if_false]
  have rd := O "reveal" (by simp [Terms.keys, q]) [S.cards * s + c]
  rcases ask with ⟨n, text, m, cl, rfl⟩ | ⟨n, -, rfl⟩; · exact Dvd.dvd.mul_right (by simpa [Ix.val_on, size_eq hc, Request.own] using rd) _
  by_cases u : S.cards * s + c = n; swap; · exact Dvd.dvd.mul_right (by simpa [Ix.val_on, size_eq hc, unveilOwn, u] using rd) _
  have v := dvd_sub_comm.1 (O "verdict" (by simp [Terms.keys, q]) [])
  have e : S.cards * half S ≤ n ↔ half S ≤ s := by rw [← u, mul_comm, ← Nat.le_div_iff_mul_le ok.1.1, Nat.mul_add_div ok.1.1, Nat.div_eq_of_lt hc', add_zero]
  have y := (Y (half S ≤ s)).verdict q hc' hs' rfl
  rw [(w _).1, (w _).2] at y
  replace y := (sum_congr rfl fun b _ => congrArg (2 ^ b * ·) ((A (half S ≤ s)).row (cell "safeguard/verdict") [S.verdictBits, c, s, 0, b] (by decide) rfl)).trans y
  replace y : ∑ b ∈ range S.flags, 2 ^ b * planes W (cell "safeguard/verdict") [c, s, 0, b] S.verdictBits = (byHalf S H W.weights W.guard texts n : ℤ) := y.trans (by simp only [byHalf, e, u])
  exact Dvd.dvd.mul_left (by simp only [unveilOwn, ← y] at v; simpa [List.map_map, comp_def, sum_map_range] using v) _
/-- **Integer functions** fill the loose terms, also with a word of the classifier's own. -/
theorem twofold_total {p n} {M : Modes p} {X : Data} (hp : S.prompted = some n) (ok : S.ok) (F : S.fits H most) (forced : S.body.ForcedOn S.toBatch S.Lined) (T : S.body.TotalOn H S.toBatch S.Lined) (far : S.Reaches H most ∧ (S.gauged → S.bears S.rows)) (lim : S.Limited)
    (k : parts S) (two : S.slots = 2 * half S) (mid : ∃ j < S.turns, S.first j = half S) (c : halved (slack S) (H.promised S.toBatch))
    {b : Branch} (e : (b.onceData, b.once, b.rules) = (S.branch.onceData, S.branch.once, S.rules)) (given : ∀ W, Spec.Based (b.data ++ X) W → Spec.Based S.branch.data W) (plain : ∀ m r, M.own m r = r.own S.toTerms) :
    Fulfils ({ twofold S b with claim := (slack S).claim }, (slack S).honest H) M (fun _ => X) (fun _ t => ∀ x ∈ t, (request x.1 x.2).Valid (loose S)) (fun _ => byHalf (slack S) H) S.toTerms (S.cards * S.slots) (2 ^ S.flags) := by
  have h := slack_total hp ok F forced T far lim e given plain
  by_cases z : S.differs = 0
  · rw [show twofold S b = b by simp only [twofold, if_pos z], show byHalf (slack S) H = _ from funext₂ fun _ _ => funext₂ fun _ _ => by rw [byHalf, side_plain (S := slack S) z]]; exact h
  refine ⟨h.once, fun m w g texts a d _ _ => ?_, fun _ _ _ _ _ => verdict_lt ..⟩
  simp only [twofold, if_neg z, plain]; clear h e plain
  have e : S = { S with prompted := some n } := by rw [← hp]
  revert ok F forced T far lim given k two mid c z a d; rw [e]; intro ok F forced T far lim k two mid c given z a d
  have same : parted { S with prompted := some n } = parted { S with prompted := some 0 } := by unfold parted; congr 2
  rw [same]; exact (parted_fills (S := slack S) ok F forced T far lim k z two mid c a d texts).imp fun W u D => u (given W D)
theorem twofold_worked_total {p n} {M : Modes p} {X : Data} (ag : S.Agrees) (hp : S.prompted = some n) (ok : S.ok) (F : S.fits H most) (forced : S.worked.body.ForcedOn S.toBatch S.Lined) (T : S.worked.body.TotalOn H S.toBatch S.Lined)
    (far : S.worked.Reaches H most ∧ (S.gauged → S.bears S.rows)) (lim : S.worked.Limited) (k : parts S) (two : S.slots = 2 * half S) (mid : ∃ j < S.turns, S.first j = half S) (c : halved (slack S.worked) (H.promised S.toBatch))
    {b : Branch} (e : (b.onceData, b.once, b.rules) = (S.branch.onceData, S.branch.once, S.rules)) (given : ∀ W, Spec.Based (b.data ++ X) W → Spec.Based S.branch.data W) (plain : ∀ m r, M.own m r = r.own S.toTerms) :
    Fulfils ({ twofold S b with claim := (slack S).claim }, (slack S).worked.honest H) M (fun _ => X) (fun _ t => ∀ x ∈ t, (request x.1 x.2).Valid (loose S)) (fun _ => byHalf (slack S).worked H) S.toTerms (S.cards * S.slots) (2 ^ S.flags) := by
  have y := twofold_total (S := S.worked) hp ok F forced T far lim k two mid c (e.trans (by rw [ag.branch]; rfl)) (show ∀ W, Spec.Based (b.data ++ X) W → Spec.Based S.worked.branch.data W by rw [ag.branch]; exact given) plain
  have sw : (slack S).worked = slack S.worked := (fun X => (rfl : (slack S).doing X = slack (S.doing X))) _
  have cl : (slack S.worked).claim = (slack S).claim := sw ▸ Agrees.claim (S := slack S) ag
  rw [sw]
  have across {r r' c c' h E places said Z n v} (a : r = r') (d : c = c') (y : Fulfils ({ b with rules := r, claim := c }, h) M E places said Z n v) : Fulfils ({ b with rules := r', claim := c' }, h) M E places said Z n v := a ▸ d ▸ y
  exact across (twofold_worked (S := S) b b rfl) cl y
theorem byHalf_first (w g t) : ∀ i < S.cards * half S, byHalf S H w g t i = (S.honest H).verdict w g (t.getD i ([], [])) := fun i h => by simp only [byHalf, side, if_neg h.not_ge]
end KL.Behind
