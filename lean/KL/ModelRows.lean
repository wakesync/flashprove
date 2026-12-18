-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelRows.lean: the rules force each row's tokens, sums and marks. -/
import KL.ModelKit
import KL.SpecFed
namespace KL.Ends.Model
open Finset Function Spec
variable {S : Model} {W : World} {e : Env} {c s t j : ℕ}

/-- A world of the batch, and a slot in it. -/
structure Seat (S : Model) (W : World) (c s : ℕ) : Prop where
  (ok : S.ok) (data : Based S.data W) (card : c < S.cards) (slot : s < S.slots)
structure Marked (S : Model) (W : World) (c s : ℕ) : Prop extends Seat S W c s where
  marking : S.question ≠ 0 → S.markRules.Hold W ∧ S.patternRules.Hold W
structure Fed (S : Model) (W : World) (c s : ℕ) : Prop where
  ok : S.ok
  data : Based S.data W
  format : S.Format W.weights
  tokenRules : S.tokenRules.Hold W
  card : c < S.cards
  slot : s < S.slots
/-- The body has its function's values there. -/
structure Base (S : Model) (W : World) (c s : ℕ) : Prop extends Fed S W c s where
  forces : ∀ (u : ℕ → ℕ → ℤ) e n, (∀ t, S.Lined W.weights (u t)) → Ok e → e S.card = c → e S.slot = s → n ≤ S.rows → (∀ t < n, ∀ d ≤ S.body.channel.top, W embedded [c, s, t, d] = u t d ∧ |u t d| ≤ (S.body.most : ℤ)) →
    let t := (radix [S.toBatch.span, pos]).val e; let M := S.body; t < n → (∀ d ≤ M.inputs.top, W M.outName [c, s, t, d] = M.out W.weights u t d ∧ |M.out W.weights u t d| ≤ 2 ^ 15 + 7) ∧
      ∀ d ≤ M.channel.top, ∀ i < M.probes, W (M.probedName i) [c, s, t, d] = M.probed W.weights u i t d ∧ |M.probed W.weights u i t d| ≤ 2 ^ 15 + 7 ∧
        (M.cappedEx S.toBatch i).val W e = M.capped W.weights u i t ∧ 0 ≤ M.capped W.weights u i t ∧ M.capped W.weights u i t < 2 ^ 7
  limits : S.ticks ≤ 256 ∧ ∀ (u : ℕ → ℕ → ℤ) e n, Ok e → e S.card = c → e S.slot = s → n ≤ S.rows → (∀ t < n, ∀ d ≤ S.body.channel.top, W embedded [c, s, t, d] = u t d ∧ |u t d| ≤ (S.body.most : ℤ)) →
    let t := (radix [S.toBatch.span, pos]).val e; t < n → ∀ k < S.ticks, (S.limits.marks S.toBatch k).val W e = S.limits.held W.weights u k t ∧ 0 ≤ S.limits.held W.weights u k t ∧ S.limits.held W.weights u k t < 2 ^ 107
/-- The safeguard's rules; those on the answer only at slot s. -/
structure Watches (S : Model) (W : World) (s : ℕ) : Prop where
  (marks : S.markRules.Hold W) (patterns : S.patternRules.Hold W) (limits : S.limitRules.Hold W) (probes : ∀ i < S.body.probes, (S.probeRules i).Hold W)
  verdict : (lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess + power S.verdictBits)).Hold W
  answer : ∀ e, Ok e → e S.slot = s → S.verdictRules.At W e
theorem Watches.of (H : S.guardRules.Hold W) : Watches S W s := have V : S.verdictRules.Hold W := H.of_all (.tail _ (.tail _ (.head _)))
  ⟨H.of_all (.head _), H.of_all (.tail _ (.head _)), H.of_all (.tail _ (.tail _ (.tail _ (.head _)))), fun _ hi => H.of_all (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 hi)))))),
    V.of_all (List.mem_of_getElem? (i := 4) rfl), fun e o _ => V e o⟩
structure Watched (S : Model) (W : World) (c s : ℕ) : Prop extends Base S W c s where
  guard : S.question ≠ 0 → Watches S W s
/-- With the head's turn on this slot. -/
structure Slot (S : Model) (W : World) (c s : ℕ) : Prop extends Watched S W c s where
  hold : ∀ {j}, j < S.turns → S.first j ≤ s → s < S.first (j + 1) → (S.headRules j).Hold W ∧ (S.question ≠ 0 → (S.headGuard j).Hold W)
theorem based_append {D D' : Data} (h : Based (D ++ D') W) : Based D W ∧ Based D' W :=
  ⟨⟨h.1, fun q m => h.2 q (List.mem_append_left _ m)⟩, h.1, fun q m => h.2 q (List.mem_append_right _ m)⟩
theorem ticks_le : S.ticks ≤ S.limits.ticks := by unfold ticks; split <;> simp
theorem reached_is {k} (h : k < S.gatherings) : S.reached k = k ∧ k < S.reached (k + 1) ∧ S.reached (k + 1) ≤ S.ticks := by unfold reached gatherings at *; split_ifs <;> omega
theorem reached_all : S.reached S.gatherings = S.ticks ∧ S.reached 0 = 0 := ⟨if_neg (lt_irrefl _), by unfold reached gatherings; split <;> omega⟩
theorem val_joined {k} {f : ℕ → ℤ} (h : k < S.gatherings) (p : ∀ j < S.ticks, (S.limits.marks S.toBatch j).val W e = f j) :
    ∑ j ∈ range (S.reached k), f j + (Ex.total ((List.range' k (S.reached (k + 1) - k)).map (S.limits.marks S.toBatch))).val W e = ∑ j ∈ range (S.reached (k + 1)), f j := by
  obtain ⟨a, b, c⟩ := reached_is h
  rw [a, Ex.val_total, List.map_map, List.map_congr_left (f := _ ∘ _) (g := f) fun j m => by exact p j (by have := List.mem_range'_1.1 m; omega), ← sum_range_add_sum_Ico f b.le, ← List.sum_toFinset _ List.nodup_range']
  congr 2; ext; simp; omega
theorem Limited.few (h : S.Limited) : S.ticks ≤ 256 := (S.ticks.eq_zero_or_pos).elim (· ▸ Nat.zero_le _) fun z => ticks_le.trans (h z.ne').1.1
theorem Base.of (ok : S.ok) (h : S.body.ForcedOn S.toBatch S.Lined) (lim : S.Limited) (D : Based S.branch.data W) (F : S.Format W.weights) (body : (S.body.rules S.toBatch).Hold W) (T : S.tokenRules.Hold W) (hc : c < S.cards) (hs : s < S.slots) :
    Base S W c s := ⟨⟨ok, (based_append D).2, F, T, hc, hs⟩, fun u e n f he a b k g => by subst a b; exact h.forces W u e n f he (based_append D).1 F.1 body (ok.2.1 ▸ k) g, lim.few, fun u e n he a b k g ht j hj => by
      subst a b; have flat := ok.2.2.2.2.2.1.2.1; have l := lim (Nat.ne_zero_of_lt hj)
      simpa only [Batch.start, Batch.first, flat, Bool.false_eq_true, if_false, mul_zero, zero_add, Nat.sub_zero] using
        l.1.2 _ W u e n (l.2 flat) he (by simpa [Batch.layout, flat] using (based_append D).1) F.1 body (ok.2.1 ▸ k) g ht j (hj.trans_le ticks_le)⟩
theorem Seat.rows (A : Seat S W c s) : 0 < S.rows ∧ S.rows ≤ 2 ^ 20 := by obtain ⟨⟨-, -, -, _, _⟩, _, -⟩ := A.ok; omega
theorem Seat.lt (A : Seat S W c s) (h : Here S c s t e) : t < S.rows := by have := h.ok S.row; have := A.rows; rw [h.row] at *; simp only at *; omega
theorem Seat.here (A : Seat S W c s) (ht : t < S.rows) : ∃ e, Here S c s t e ∧ (radix [S.toBatch.span, pos]).val e = t := by
  obtain ⟨e, h⟩ := Model.here A.card A.slot ht
  have := A.ok.2.1
  exact ⟨_, (h.set (v := S.toBatch.span) (i := t / 32) (by simp [Batch.span]; omega) (by simp [Batch.span])).set (v := pos) (i := t % 32) (by simp [pos]; omega) (by simp [pos]),
    by simp [Batch.span, pos]; omega⟩
theorem Seat.place (A : Seat S W c s) (h : Ok e) : (radix [S.toBatch.span, pos]).val e < S.rows := by
  have := radix_lt h [S.toBatch.span, pos]; have := A.ok.2.1; have := A.rows; simp [Batch.span, pos, -val_radix_cons] at *; omega
theorem Fed.seat (A : Fed S W c s) : Seat S W c s := ⟨A.ok, A.data, A.card, A.slot⟩
theorem Fed.rows (A : Fed S W c s) : 0 < S.rows ∧ S.rows ≤ 2 ^ 20 := A.seat.rows
theorem Fed.lt (A : Fed S W c s) (h : Here S c s t e) : t < S.rows := A.seat.lt h
theorem Fed.here (A : Fed S W c s) (ht : t < S.rows) : ∃ e, Here S c s t e ∧ (radix [S.toBatch.span, pos]).val e = t := A.seat.here ht
theorem Fed.place (A : Fed S W c s) (h : Ok e) : (radix [S.toBatch.span, pos]).val e < S.rows := A.seat.place h
theorem Watched.marked (A : Watched S W c s) : Marked S W c s := ⟨A.seat, fun q => ⟨(A.guard q).marks, (A.guard q).patterns⟩⟩
def fed (x : ℕ → ℕ) (t : ℕ) : List ℕ := (List.range (t + 1)).map x
theorem fed_at {x i} (h : i < t + 1) : (fed x t).getD i 0 = x i := by simp [fed, h]
theorem fed_eq {x} {l : List ℕ} (ht : t < l.length) (h : ∀ i ≤ t, x i = l.getD i 0) : fed x t = l.take (t + 1) :=
  List.ext_getElem (by simp [fed]; omega) fun i h1 h2 => by simp [fed] at h1 h2 ⊢; rw [h i h1]; simp [h2.2]
/-- The slot's tokens and next tokens, and what the body and the head make of them. -/
structure Rows (S : Model) (W : World) (c s : ℕ) (x y : ℕ → ℕ) : Prop where
  lt : ∀ t < S.rows, x t < S.lines ∧ y t < S.lines
  token : ∀ {t e}, Here S c s t e → S.token.val W e = x t ∧ S.next.val W e = y t ∧ ∀ a, Reads W a → (S.atToken a).val W e = (a (.num (x t))).val W e
  raw : ∀ {t e}, Here S c s t e → ((S.raw S.ownLine).val W e = S.rawSum W.weights (fed x t) (y t) ∧ (S.atNext S.lost).val W e = S.loss W.weights (y t)) ∧ (∀ v : Ix, (∀ i, v.val (update e S.input i) = v.val e) →
    (S.raw (S.headLine v)).val W e = S.rawSum W.weights (fed x t) (v.val e)) ∧ ∀ v < S.lines, |S.cap W.weights * S.rawSum W.weights (fed x t) v| ≤ 2 ^ 48 ∧ |S.headSum W.weights (fed x t) v| ≤ 2 ^ 62
  probe : ∀ {t t' e}, Here S c s t' e → (radix [S.toBatch.span, pos]).val e = t → ∀ i < S.body.probes, let u := S.embed W.weights (fed x t)
    (∀ d < S.channels, W (S.body.probedName i) [c, s, t, d] = S.body.probed W.weights u i t d ∧ |S.body.probed W.weights u i t d| ≤ 32775) ∧
    (S.body.cappedEx S.toBatch i).val W e = S.body.capped W.weights u i t ∧ 0 ≤ S.body.capped W.weights u i t ∧ S.body.capped W.weights u i t < 2 ^ 7
  held : S.ticks ≤ 256 ∧ ∀ {t t' e}, Here S c s t' e → (radix [S.toBatch.span, pos]).val e = t → ∀ k < S.ticks, let v := S.limits.held W.weights (S.embed W.weights (fed x t)) k t
    (S.limits.marks S.toBatch k).val W e = v ∧ 0 ≤ v ∧ v < 2 ^ 107
structure Spelt (S : Model) (W : World) (c s : ℕ) (x y : ℕ → ℕ) : Prop where
  lt : ∀ t < S.rows, x t < S.lines ∧ y t < S.lines
  token : ∀ {t e}, Here S c s t e → S.token.val W e = x t ∧ S.next.val W e = y t ∧ ∀ a, Reads W a → (S.atToken a).val W e = (a (.num (x t))).val W e
theorem Rows.spelt {x y} (R : Rows S W c s x y) : Spelt S W c s x y := ⟨R.lt, R.token⟩
theorem Fed.lines (A : Fed S W c s) : ∃ x y : ℕ → ℕ, (∀ t < S.rows, x t < S.lines) ∧ (∀ t < S.rows, y t < S.lines) ∧
    (∀ t < S.rows, ∀ e, Here S c s t e → S.token.val W e = x t ∧ ∀ a, Reads W a → (S.atToken a).val W e = (a (.num (x t))).val W e) ∧
    (∀ t < S.rows, ∀ e, Here S c s t e → S.next.val W e = y t ∧ ∀ a, Reads W a → (S.atNext a).val W e = (a (.num (y t))).val W e) ∧
    ∀ t < S.rows, (∀ d < S.channels, W embedded [c, s, t, d] = W.weights 0 "embedding/lines" [x t, d]) ∧ ∀ d < S.inputs, W (cell "own_line") [c, s, t, d] = W.weights 0 "head/lines" [y t, d] := by
  have T := A.tokenRules
  have hx (t) (ht : t < S.rows) := let ⟨_, h, _⟩ := A.here ht; hot A.ok.cuts.1 A.data (T.of_all (R := S.hotRules _ "token0" "token1" "token2" "token3") (by simp)) h
  have hy (t) (ht : t < S.rows) := let ⟨_, h, _⟩ := A.here ht; hot A.ok.cuts.2 A.data (T.of_all (R := S.hotRules _ "next0" "next1" "next2" "next3") (by simp)) h
  choose! x x0 x1 using hx
  choose! y y0 y1 using hy
  replace x1 := fun t ht e h => (x1 t ht e h).imp_right (· W fun _ => rfl)
  replace y1 := fun t ht e h => (y1 t ht e h).imp_right (· W fun _ => rfl)
  have line (t) (ht : t < S.rows) : (∀ d < S.channels, W embedded [c, s, t, d] = W.weights 0 "embedding/lines" [x t, d]) ∧ ∀ d < S.inputs, W (cell "own_line") [c, s, t, d] = W.weights 0 "head/lines" [y t, d] := by
    obtain ⟨e, h, -⟩ := A.here ht
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    on_goal 1 => replace h := h.set (v := S.channel) (i := d) (by simp; omega)
    on_goal 2 => replace h := h.set (v := S.input) (i := d) (by simp; omega)
    all_goals
      have := all_at.1 (T _ h.ok) _ (.tail _ (.tail _ (.head _)))
      simp only [at_iff, List.forall_mem_cons, Ex.val_sub] at this
      rw [(x1 t ht _ h).2 _ (by intro K e i j k l; simp), (y1 t ht _ h).2 _ (by intro K e i j k l; simp)] at this
      simp only [Ex.val_leaf, vals_cons, Ix.val_one, h.card, h.slot, h.row, update_self, Ix.val_num, vals_nil] at this
    exacts [both_small this.1.1 (A.data.1 ..) (A.data.1 ..), both_small this.1.2.1 (A.data.1 ..) (A.data.1 ..)]
  exact ⟨x, y, x0, y0, x1, y1, line⟩
theorem bend_eq (w x) : S.bend w x = (1 - S.cap w) * x + S.cap w * Bent.value (S.cap w * x) := by unfold bend cap; split_ifs <;> simp
theorem Bend.own_at {b : Bend} {a} : (b.own a).At W e ↔ Bent.Point (b.t.bits W e) (a.val W e) := by
  simp only [own, at_iff, List.forall_mem_append, List.forall_mem_cons (l := List.map _ _), List.forall_mem_map, List.forall_mem_singleton, ones, Ex.val_mul, Ex.val_sub, Ex.val_add, Cell.val_form, Cell.val_number, Bent.Point, ← weigh_ones]; rfl
theorem Bend.value_val {b : Bend} {a} (D : Based S.data W) (h : (b.rules a).At W e) (k : |a.val W e| ≤ 2 ^ 48) : b.value.val W e = Bent.value (a.val W e) := by
  obtain ⟨x, z, u, -, v, p, q⟩ := (own_at.1 (h.of_all (.head _))).forced
  have r := (h.of_all (.tail _ (.head _))).zero
  rw [abs_le] at u k
  rw [← near_eq z, ← v, ← eq_of_small (y := Bent.pick ..) (by simpa [Bent.pick] using r _ (.head _)) (D.1 ..) (p.trans (by norm_num)), ← eq_of_small (y := Bent.lever _) (by simpa using r _ (.tail _ (.head _))) (D.1 ..) (q.trans (by norm_num))]
  simp [value, Bent.pick]
theorem bowed_val {b : Bend} {a a' : Ex} {x y} (D : Based S.data W) (k : |S.cap W.weights * x| ≤ 2 ^ 48) (h : S.bent → (b.rules a').At W e) (v : a'.val W e = capWord.val W e * x)
    (u : a.val W e = (1 - S.cap W.weights) * (S.gain W.weights * x) - y) : (S.bowed b a).val W e = S.gain W.weights * S.bend W.weights x - y := by
  unfold bowed bend cap at *; split_ifs at * with g; swap; · simpa using u
  rw [Ex.val_add, Ex.val_mul, val_gaining, b.value_val D (h g) (v ▸ k), v, u]; show _ + W.weights 0 "model/capped" [0] * (_ * Bent.value (W.weights 0 "model/capped" [0] * x)) = _; ring
theorem flat_val (a : Ex) : (S.flat a).val W e = (1 - S.cap W.weights) * a.val W e := by unfold flat cap; split <;> simp [World.weights]
section
variable {x y} (R : Rows S W c s x y) (D : Based S.data W) (h : Here S c s t e)
include R D h
theorem Rows.chosen (H : S.bent → (S.rowBend S.ownBend S.ownLine).At W e) (ht : t < S.rows) : S.chosen.val W e = S.headSum W.weights (fed x t) (y t) := by
  rw [Model.chosen, Ex.val_sub, (R.raw h).1.2, bowed_val (y := 0) D ((R.raw h).2.2 _ (R.lt t ht).2).1 (fun g => (H g).of_all (.head _)) (congrArg _ (R.raw h).1.1) (by rw [flat_val, val_gaining, (R.raw h).1.1, sub_zero]), sub_zero]; rfl
theorem Rows.flat {v : Ix} (k : ∀ i, v.val (update e S.input i) = v.val e) (hv : v.val e < S.lines) :
    (S.logit v).val W e = (1 - S.cap W.weights) * (S.gain W.weights * S.rawSum W.weights (fed x t) (v.val e)) - S.loss W.weights (v.val e) := by
  rw [logit, Ex.val_sub, lost_val D hv, flat_val, val_gaining, (R.raw h).2.1 v k]
theorem Rows.clear {v} (H : S.bent → (S.rowBend S.clearBend (S.headLine (.num v))).At W e) (hv : v < S.lines) : (S.bowed S.clearBend (S.logit (.num v))).val W e = S.headSum W.weights (fed x t) v :=
  bowed_val D ((R.raw h).2.2 _ hv).1 (fun g => (H g).of_all (.head _)) (congrArg _ ((R.raw h).2.1 (.num v) fun _ => rfl)) (R.flat D h (v := .num v) (fun _ => rfl) hv)
omit h in
theorem Rows.word (h : Here S c s t (update e S.slot s)) (hs : s < S.slots) (g : S.first j + e (S.its j) = s) (hv : e S.word < S.lines) : (S.capped j).val W e = capWord.val W e * S.rawSum W.weights (fed x t) (e S.word) ∧
    ((S.bent → ((S.turnBend j).rules (S.capped j)).At W e) → (S.bowed (S.turnBend j) (S.picked j (S.logit (.on [S.word])))).val W e = S.headSum W.weights (fed x t) (e S.word)) := by
  have a : (S.capped j).val W e = _ := (picked_any (g ▸ hs)).trans (g.symm ▸ congrArg (capWord.val W e * ·) (((R.raw h).2.1 (.on [S.word]) (by simp)).trans (by simp : _ = S.rawSum W.weights (fed x t) (e S.word))))
  exact ⟨a, fun H => bowed_val D ((R.raw h).2.2 _ hv).1 H a (by rw [picked_any (g ▸ hs), g, R.flat D h (by simp) (by simpa)]; simp)⟩
end
theorem Base.tokens (A : Base S W c s) : ∃ x y, Rows S W c s x y := by
  obtain ⟨x, y, x0, y0, x1, y1, line⟩ := A.lines
  obtain ⟨-, r0, ⟨-, -, -, l1, d1, d2⟩, ⟨-, w1, -⟩, ⟨m0, m1, -, m2, m3, -⟩, -⟩ := A.ok
  have d0 : 0 < S.channels := Nat.succ_pos _
  have fed' {t t' e} (h : Here S c s t' e) (g : (radix [S.toBatch.span, pos]).val e = t) : ∀ i < t + 1, ∀ d ≤ S.body.channel.top, W embedded [c, s, i, d] = S.embed W.weights (fed x t) i d ∧ |S.embed W.weights (fed x t) i d| ≤ (S.body.most : ℤ) := fun i hi d hd => by
      have : i < S.rows := by have := A.place h.ok; omega
      have b := (A.format.2 _ (x0 i this)).2.1 d (Nat.lt_succ_of_le hd)
      rw [embed, fed_at hi, looked, if_pos ⟨x0 i this, Nat.lt_succ_of_le hd⟩]
      exact ⟨(line i this).1 d (Nat.lt_succ_of_le hd), abs_le.2 ⟨by omega, by omega⟩⟩
  have body {t t' e} (h : Here S c s t' e) (g : (radix [S.toBatch.span, pos]).val e = t) := A.forces (S.embed W.weights (fed x t)) e (t + 1) (fun _ => ⟨_, rfl⟩) h.ok h.card h.slot (by have := A.place h.ok; omega) (fed' h g) (by omega)
  refine ⟨x, y, fun t h => ⟨x0 t h, y0 t h⟩, fun h => ⟨(x1 _ (A.lt h) _ h).1, (y1 _ (A.lt h) _ h).1, (x1 _ (A.lt h) _ h).2⟩, fun {t e} h => ?_, fun {t _ e} h g i hi => ?_, A.limits.1, fun {t _ e} h g => by simpa only [g] using A.limits.2 (S.embed W.weights (fed x t)) e (t + 1) h.ok h.card h.slot (by have := A.place h.ok; omega) (fed' h g) (by omega)⟩
  · have ht := A.lt h
    obtain ⟨e', h', g⟩ := A.here ht
    have o := body h' g
    simp only [g] at o
    have len : (fed x t).length - 1 = t := by simp [fed]
    refine ⟨⟨sum_congr rfl fun d hd => ?_, ?_⟩, fun v k => sum_congr rfl fun d hd => ?_, fun v hv => ?_⟩
    · simp [len, h.card, h.slot, h.row, (o.1 d (Nat.le_of_lt_succ (mem_range.1 hd))).1, (line t ht).2 d (mem_range.1 hd)]
    · rw [(y1 t ht _ h).2 _ (by intro K e i j k l; unfold lost; split_ifs <;> simp), lost_val (v := .num (y t)) A.data (y0 t ht)]; rfl
    · simp [len, k, h.card, h.slot, h.row, (o.1 d (Nat.le_of_lt_succ (mem_range.1 hd))).1, World.weights]
    have f := A.format.2 v hv
    have b1 := abs_sum_le fun d (hd : d < S.inputs) => abs_mul_le (o.1 d (Nat.le_of_lt_succ hd)).2 (B := 2 ^ 16) (y := W.weights 0 "head/lines" [v, d]) (by have := f.2.2 d hd; rw [abs_le]; omega)
    have g := f.2.2 0 (Nat.succ_pos _)
    replace b1 : |S.rawSum W.weights (fed x t) v| ≤ 2 ^ 48 := by rw [rawSum, len]; omega
    refine ⟨(abs_mul_le (A := 1) (by rw [abs_le]; omega) b1).trans_eq (one_mul _), ?_⟩
    replace b1 := abs_mul_le (x := S.gain W.weights) (A := 127) (y := S.bend W.weights (S.rawSum W.weights (fed x t) v)) (B := 2 ^ 48) (by rw [abs_le]; omega) (by
      rw [bend_eq]; rcases (show S.cap W.weights = 0 ∨ S.cap W.weights = 1 by omega) with u | u <;> simp only [u, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add]; exacts [b1, (Bent.value_le _).trans (by norm_num)])
    have p := two_pow_le (show S.width - 1 ≤ 61 by omega); have := two_pow_pos (S.width - 1)
    have b2 : |S.loss W.weights v| ≤ 2 ^ 61 := by
      unfold loss lacking; split_ifs with _ _ g <;> rw [abs_le] <;> try omega
      rcases (show W.weights 0 "head/unused" [v] = 0 ∨ W.weights 0 "head/unused" [v] = 1 by have := f.1.1 g; omega) with q | q <;> rw [q] <;> omega
    rw [headSum, abs_le] at *; omega
  · have o := body h g
    simp only [g] at o
    exact ⟨fun d hd => let q := o.2 d (Nat.le_of_lt_succ hd) i hi; ⟨q.1, q.2.1.trans (by norm_num)⟩, (o.2 0 (Nat.zero_le _) i hi).2.2⟩

/-! ## The safeguard's words and marks -/
theorem words_bits (small : ∀ n l, 2 * |W n l| < prime) (H : S.markRules.Hold W) {i d} (hi : i ≤ S.body.probes + S.spare) (hd : d < S.channels) (hj : j < S.many) : let l := [i, S.channels * j + d]
    W.guard 0 "safeguard/words" l = spell (planes W (cell "safeguard/words") l) 0 16 - 32896 ∧ |W.guard 0 "safeguard/words" l| ≤ 2 ^ 16 := by
  have := lay_at.1 (all_at.1 (H _ (((ok_zero.update (v := S.line) (i := i) (by simp; omega)).update (v := S.channel) (i := d) (by simp; omega)).update (v := S.which) (Nat.le_sub_one_of_lt hj))) _ (.head _))
  simp [Ix.val_on, size_eq hd] at this
  have b := this.2.spell 0 16; intro l
  rw [eq_of_small (x := W.guard 0 "safeguard/words" l) (y := spell (planes W (cell "safeguard/words") l) 0 16 - 32896) (this.1.neg_right.trans (dvd_of_eq (by unfold World.guard; ring))) (small ..) (by rw [abs_le]; unfold l; omega), abs_le]; unfold l; omega
theorem word_bits (small : ∀ n l, 2 * |W n l| < prime) (H : S.markRules.Hold W) {i d} (hi : i ≤ S.body.probes + S.spare) (hd : d < S.channels) :
    W.guard 0 "safeguard/words" [i, d] = spell (planes W (cell "safeguard/words") [i, d]) 0 16 - 32896 ∧ |W.guard 0 "safeguard/words" [i, d]| ≤ 2 ^ 16 := by simpa only [mul_zero, zero_add] using words_bits small H hi hd (Nat.succ_pos _)
theorem figureEx_val (k) : (S.figureEx k).val W e = S.figure W.guard k := by simp [figureEx, figure, List.range_succ, sum_range_succ, World.guard]; ring
theorem numberEx_val (k) : (S.numberEx k).val W e = S.number W.guard k := figureEx_val _
theorem figures_val {k} (D : Based S.data W) (x : S.testable) (he : Ok e) (h : 5 * (k + S.many) ≤ S.channels) (m : k ∈ [0, S.many, 2 * S.many + S.question] := by simp) : (S.figures k).val W e = S.figure W.guard (k + e S.which) := by
  have := which_lt (S := S) he; unfold figures; split_ifs with z; · rw [show e S.which = 0 by omega]; exact figureEx_val _
  refine sum_congr rfl fun i n => congrArg₂ (· * ·) ?_ ?_ <;> have n : i < 5 := mem_range.1 n
  · interval_cases i <;> simp [List.range_succ]
  refine sum_one (v := S.channel) (d := 5 * (k + e S.which) + i) (g := fun j => W ⟨.guard, 0, "safeguard/words"⟩ [S.body.probes + S.spare, j]) (by simp only; omega) fun j u => ?_
  have := D.data (_, _, _) (List.mem_append_right _ (List.mem_append_right _ (by rw [crossing, firsts, if_neg z]; exact List.mem_append_left _ (List.mem_map_of_mem m)))) [5 * e S.which + i, j] (.cons (show _ ≤ 5 * S.many - 1 by omega) (.cons u .nil))
  simp [Ix.val_on] at this ⊢; simp only [this]; split_ifs <;> first | rfl | omega
theorem figure_le (small : ∀ n l, 2 * |W n l| < prime) (H : S.markRules.Hold W) {k} (h : 5 * (k + 1) ≤ S.channels) : |S.figure W.guard k| ≤ 2 ^ 83 :=
  (abs_sum_le fun i hi => abs_mul_le (A := 2 ^ 64) ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (by omega))) (word_bits small H le_rfl (by omega)).2).trans (by norm_num)
@[simp] theorem shelf_zero : S.shelf 0 = 0 := by simp [shelf]
theorem shelf_one (h : S.many = 1) (k) : S.shelf k = k := by rw [shelf, Nat.succ.inj h]; rfl
theorem shelf_prompt (k) : S.shelf (3 + S.question + k) = 3 * S.many + S.question + k := by unfold shelf many; split_ifs <;> omega
theorem shelf_ask {k} (h : k ≤ S.question) : S.shelf (2 + k) = 2 * S.many + k := by unfold shelf many; split_ifs <;> omega
theorem shelf_lt {k} (h : k < S.question + 2) : S.shelf k < 2 * S.many + S.question := by unfold shelf many; rcases k with _ | _ | k <;> split_ifs <;> omega
theorem number_le (small : ∀ n l, 2 * |W n l| < prime) (H : S.markRules.Hold W) {k} (h : 5 * (k + 1) ≤ S.channels) (z : S.shelf k = k := by exact Model.shelf_zero) : |S.number W.guard k| ≤ 2 ^ 83 := figure_le small H (z.symm ▸ h)
theorem biasing_val {a u} (D : Based S.data W) (x : S.testable) (he : Ok e) : (S.biasing a u).val W e = a.val W e + S.bias W.guard (e S.which) * u.val W e := by
  unfold biasing bias; split; swap; · rename_i n; rw [if_neg fun z => n ⟨_, which_lt he, z⟩]; simp
  obtain ⟨j, a, b⟩ := ‹∃ _, _›; have := (x.2 j a).2.2.1 b; simp [among_val he, figures_val D x he (k := 2 * S.many + S.question) (by omega)]
theorem bias_le (small : ∀ n l, 2 * |W n l| < prime) (H : S.markRules.Hold W) (x : S.testable) (h : j < S.many) : |S.bias W.guard j| ≤ 2 ^ 83 := by
  unfold bias; split; exacts [figure_le small H (by have := (x.2 j h).2.2.1 ‹_›; omega), by simp]
theorem fed_take {x k} (h : k ≤ t) : (fed x t).take (t + 1 - k) = fed x (t - k) := by rw [fed, fed, ← List.map_take, List.take_range]; congr 2; omega
section
variable (S) (g : Tensors) (T : String → ℕ → List ℕ → ℕ → ℤ) (c s)
/-- The level in the sums' table, with the bias. -/
def probedAt (j t : ℕ) : ℤ := spell (T "safeguard/sums" (S.body.probes - 1) [c, s, t, j]) 0 (S.levelBits + 1) - 2 ^ S.levelBits + S.bias g j
def watchedAt (pool : ℕ) (F : ℕ → ℤ) : ℤ := ∑ t ∈ range S.rows, T "safeguard/marks" 0 [c, s, t, if pool = 0 then S.question else min (pool - 1) 1] 0 * if pool ≤ 1 ∨ 1 ≤ t then F (t - min (pool - 1) 1) else 0
def polledAt (b : ℕ) : ℤ := let x := S.probeAt b
  if b < S.many then if x.pool = 3 then led x.compared (∑ t ∈ range S.rows, T "safeguard/marks" 0 [c, s, t, 0] 0 * · t) (S.probedAt c s g T b) (S.figure g b) else S.watchedAt c s T x.pool (T "safeguard/hits" 0 [c, s, ·, b] S.hitBits) - S.figure g (S.many + b)
  else if S.polls b then ∑ t ∈ range S.rows, T "safeguard/judged" 0 [c, s, t, 1] 0 * (let a := T "safeguard/logit" (b - S.upper) [c, s, t] 96; if (S.test.bounds.getD (b - S.upper) default).1 then 1 - a else a) - 1 else 0
end
abbrev tabled (W : World) (key : String) (i : ℕ) := planes W (cell key i)
theorem probing_val (D : Based S.data W) (x : S.testable) (p e') (h : Close p e e') : (S.probing p).val W e' = S.probedAt (e S.card) (e S.slot) W.guard (tabled W) (e S.which) (e' (S.row p)) ∧ (S.figures 0).val W e' = S.figure W.guard (e S.which) := by
  have := x.1.2.2.1; simp [probing, biasing_val D x h.1.1, probedAt, figures_val D x h.1.1 (k := 0) (by omega), h.2 S.card (by simp), h.2 S.slot (by simp), h.2 S.which (by simp)]
theorem watched_val (ok : S.ok) (D : Based S.data W) (q : S.question ≠ 0) (he : Ok e) {k a F} (h : ∀ p e', Close p e e' → Ex.val W (a p) e' = F (e' (S.row p))) : (S.overRows (S.watched k a)).val W e = S.watchedAt (e S.card) (e S.slot) (tabled W) k F := by
  rw [overRows_flat ok, Ex.val_sum, size_eq (show 0 < S.rows by have := ok.1.2.2.2.1; have := ok.2.1; omega)]
  refine sum_congr rfl fun t m => ?_; have o := he.update (v := S.row 42) (Nat.le_sub_one_of_lt (mem_range.1 m)); have a := h 42 _ ⟨⟨o, by omega⟩, fun v n => update_of_ne (by rintro rfl; simp at n) ..⟩
  unfold watched; rcases k with _ | _ | n; iterate 2 simp [closing, q, a]
  rw [if_neg nofun, if_neg (by omega), Ex.val_mul, back_val D ok (.inl rfl) (by simp) (by simpa using m), h 41 _ ⟨⟨o.update (v := S.row 41) ((Nat.sub_le ..).trans (o (S.row 42))), by omega⟩, fun v n => by rw [update_of_ne, update_of_ne] <;> (rintro rfl; simp at n)⟩]; simp
theorem polled_val (ok : S.ok) (D : Based S.data W) (q : S.question ≠ 0) (he : Ok e) : S.polled.val W e = S.polledAt (e S.card) (e S.slot) W.guard (tabled W) (e S.flag) := by
  have x := (ok.2.2.2.2.2.2 q).2.2.2.1.2; have := x.1.2.2.1; have r : 0 < S.rows := by have := ok.1.2.2.2.1; have := ok.2.1; omega
  have up : S.many < S.upper ∧ S.flags = S.upper + S.test.bounds.length + 1 := ⟨by unfold upper; omega, rfl⟩
  rw [polled, polledAt, Ex.val_add, Ex.val_total, List.map_map, sum_map_range]; split
  · rw [sum_eq_zero fun i _ => by simp; omega, add_zero]; have o := he.update (v := S.which) (Nat.le_sub_one_of_lt ‹_›)
    refine (sum_one (v := S.which) (g := fun j => Ex.val W _ (update e S.which j)) (Nat.le_sub_one_of_lt ‹_›) fun j _ => by simp; rfl).trans ?_
    rw [byKind_val o, update_self, pooling]; split
    · rw [byKind_val o, update_self, show S.averaging _ = _ by simp [averaging, *]; rfl]
      refine (led_val o (fun a F h => ?_) (probing_val D x)).trans (by simp; rfl)
      rw [overRows_flat ok, Ex.val_sum, size_eq r]
      exact sum_congr rfl fun t m => by rw [Ex.val_mul, h _ _ ⟨⟨o.update (Nat.le_sub_one_of_lt (mem_range.1 m)), by omega⟩, fun v n => update_of_ne (by rintro rfl; simp at n) ..⟩]; simp
    rw [Ex.val_sub, figures_val D x o (by omega), watched_val ok D q o (F := (tabled W "safeguard/hits" 0 [e S.card, e S.slot, ·, e S.flag] S.hitBits)) fun p u h => by simp [h.2 S.card (by simp), h.2 S.slot (by simp), h.2 S.which (by simp)]]; simp
  rw [Ex.val_sum, sum_eq_zero fun i m => by simp at m ⊢; unfold many at *; omega, zero_add]; split; swap; · exact sum_eq_zero fun i m => by simp at m ⊢; omega
  rw [sum_eq_single_of_mem (e S.flag - S.upper) (mem_range.2 (by omega)) fun i _ _ => by simp; omega]
  have : S.upper + (e S.flag - S.upper) = e S.flag := by omega
  simp only [comp, overRows_flat ok, met]; split <;> simp [size_eq r, this]
theorem passes_iff {g c n l} {level : List ℕ → ℤ} {f : ℕ → ℤ} (h : ∀ k < min n l.length, f (l.length - 1 - k) = level (l.take (l.length - k)) + S.bias g j) :
    0 ≤ led c (∑ k ∈ range (min n l.length), · (l.length - 1 - k)) f (S.figure g j) ↔ S.Passes g j c n (level ·) l := by
  unfold Passes led; dsimp only; split <;> rw [sum_congr rfl fun k m => by rw [h k (mem_range.1 m)]] <;> [skip; split] <;> norm_cast
theorem Marked.figure (A : Marked S W c s) (q : S.question ≠ 0) {k} (h : k < 2 * S.many + S.question) : |S.figure W.guard k| ≤ 2 ^ 83 :=
  figure_le A.data.1 (A.marking q).1 (by have := (A.ok.2.2.2.2.2.2 q).2.2.2.1.2.1.2.2.1; omega)
theorem Marked.number (A : Marked S W c s) (q : S.question ≠ 0) {k} (h : k < S.question + 2) : |S.number W.guard k| ≤ 2 ^ 83 := A.figure q (shelf_lt h)
/-- The mark at the question's end fixes all marks. -/
theorem marks_fixed {m : ℕ → ℕ → ℤ} {q n R : ℕ} (hq : 0 < q) (hn : n + q ≤ R) (b : ∀ t < R, Bits (m t) (q + 2))
    (h : ∀ t < R, ∀ i < q, m t (i + 1) + (if i = 0 then m t 0 else 0) = if 1 ≤ t then m (t - 1) i else if i = 0 then 1 else 0) (last : m (n + q - 1) q = 1) :
    ∀ t < R, (m t 0 = if t < n then 1 else 0) ∧ ∀ i < q, m t (i + 1) = if t = n + i then 1 else 0 := by
  have down (k) (hk : k < q) : m (n + (q - 1 - k)) (q - k) = 1 := by
    induction k with
    | zero => convert last using 2 <;> omega
    | succ k ih =>
      have := h (n + (q - 1 - k)) (by omega) (q - (k + 1)) (by omega)
      rw [if_neg (by omega), if_pos (by omega), show q - (k + 1) + 1 = q - k by omega, ih (by omega)] at this
      rw [show n + (q - 1 - (k + 1)) = n + (q - 1 - k) - 1 by omega]; omega
  have one : m n 1 = 1 := by convert down (q - 1) (by omega) <;> omega
  have r (t) (ht : t < R) : m t 1 + m t 0 = if 1 ≤ t then m (t - 1) 0 else 1 := by simpa using h t ht 0 hq
  have b0 (t) (ht : t < R) := (b t ht).le (k := 0) (by omega)
  have b1 (t) (ht : t < R) := (b t ht).le (k := 1) (by omega)
  have before (k) (hk : k < n) : m (n - 1 - k) 0 = 1 := by
    induction k with
    | zero => have := r n (by omega); have := b0 n (by omega); have := b0 (n - 1) (by omega); rw [if_pos (by omega)] at *; simp only [Nat.sub_zero]; omega
    | succ k ih =>
      have := r (n - 1 - k) (by omega); have := b1 (n - 1 - k) (by omega); have := b0 (n - 1 - k - 1) (by omega); have := ih (by omega)
      rw [if_pos (by omega)] at *; rw [← Nat.sub_sub]; omega
  have later (k) (hk : n + k < R) : m (n + k) 0 = 0 := by
    induction k with
    | zero => have := r n hk; have := b0 n hk; have := b0 (n - 1) (by omega); simp only [add_zero]; split_ifs at * <;> omega
    | succ k ih => have g := r _ hk; have := b0 _ hk; have := b1 _ hk; have := ih (by omega); rw [if_pos (by omega), show n + (k + 1) - 1 = n + k by omega] at g; omega
  have text (t) (ht : t < R) : m t 0 = if t < n then 1 else 0 := by
    split_ifs
    · convert before (n - 1 - t) (by omega); omega
    · convert later (t - n) (by omega); omega
  refine fun t ht => ⟨text t ht, fun i hi => ?_⟩
  induction i generalizing t with
  | zero => have := r t ht; have := text t ht; have := text (t - 1) (by omega); simp only [zero_add, add_zero]; split_ifs at * <;> omega
  | succ i ih => have := h t ht _ hi; have := ih (t - 1) (by omega) (by omega); split_ifs at * <;> omega
abbrev marks (W : World) (c s t k : ℕ) : ℤ := W (cell "safeguard/marks") [0, c, s, t, k]
theorem byRule_val {f} (h : e S.stepRule < S.question) : (S.byRule f).val W e = (f (e S.stepRule)).val W e := by
  simp [byRule, List.map_map, comp_def, sum_map_range, h]
theorem Marked.markBits (A : Marked S W c s) (q : S.question ≠ 0) (t) (ht : t < S.rows) : Bits (marks W c s t) (S.question + 2) := fun k hk => by
  obtain ⟨e, h, -⟩ := A.here ht
  have := (at_iff.1 (all_at.1 ((A.marking q).1 _ (h.set (v := S.step) (i := k) (by simp; omega)).ok) _ (.tail _ (.head _)))).2 _ (.head _) 0 one_pos
  simpa [planes, h.card, h.slot, h.row] using this
theorem Marked.marks (A : Marked S W c s) (q : S.question ≠ 0) {n} (hn : n + S.question ≤ S.rows) (last : marks W c s (n + S.question - 1) S.question = 1) :
    ∀ t < S.rows, (marks W c s t 0 = if t < n then 1 else 0) ∧ ∀ i < S.question, marks W c s t (i + 1) = if t = n + i then 1 else 0 := by
  refine marks_fixed (by omega) hn (A.markBits q) (fun t ht i hi => ?_) last
  obtain ⟨e, h, -⟩ := A.here ht
  have g := h.set (v := S.stepRule) (i := i) (by simp; omega)
  have := (at_iff.1 (all_at.1 ((A.marking q).1 _ g.ok) _ (.tail _ (.head _)))).1 _ (.head _)
  simp only [Ex.val_sub, Ex.val_add] at this
  rw [back_val A.data A.ok (.inl rfl) (by simp) (by rwa [g.row]), byRule_val (by simpa), byRule_val (by simpa)] at this
  simp [planes, h.card, h.slot, h.row, byPosition_flat A.ok] at this
  have := (A.markBits q t ht).le (k := 0) (by omega); have := (A.markBits q t ht).le (k := i + 1) (by omega); have := (A.markBits q (t - 1) (by omega)).le (k := i) (by omega)
  unfold Model.marks at *
  have := zero_of_le ‹prime ∣ _› (by split_ifs <;> omega) (by split_ifs <;> omega)
  split_ifs at * <;> omega
end KL.Ends.Model
