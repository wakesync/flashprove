-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarTop.lean: the far function's rules force the claim and the verdict. -/
import KL.FarTurn
import KL.FarRows
import KL.Bf16Top
import KL.Picks
set_option exponentiation.threshold 900
namespace KL.Far
namespace Whole
open Finset Function Spec Ends Nemotron Dy Bf16
open Model (Here fed Spelt Marked SeenBy lay_at at_iff planes)
variable {X : Whole} {W V L : World} {e e' : Env} {c s t j f k : ℕ} {x y : ℕ → ℕ} {P : Plan} {ρ : ℕ → ℕ → ℕ → ℚ}
/-- The row that this line of turn j is. -/
abbrev moved (X : Whole) (j : ℕ) (e : Env) : Env := update (update e X.S.slot ((j * X.piece + e X.line) / X.B.rows)) X.S.row ((j * X.piece + e X.line) % X.B.rows)
theorem Run.moved (A : Run X P W V f k) (hj : j < X.turns) (o : X.Turn f k j e e') : let t := e (X.lone k).row; Here X.S (X.cardAt f t) (X.slotAt f t) (t % X.B.rows) (X.moved j e') ∧ X.Link f k 40 0 e (X.moved j e') := by
  obtain ⟨s, t, -, -⟩ := A.inPiece o.ok' hj
  have p := A.place (A.lt o.ok 40); have u : j * X.piece + e' X.line = X.placeOf f (e (X.lone k).row) := by rw [← o.turn, o.line, Nat.div_add_mod']
  have g : Here X.S (X.cardAt f (e (X.lone k).row)) (X.slotAt f (e (X.lone k).row)) (e (X.lone k).row % X.B.rows) (X.moved j e') := ⟨(o.ok'.update (v := X.S.slot) (Nat.le_sub_one_of_lt s)).update (v := X.S.row) (Nat.le_sub_one_of_lt t), by simpa using o.card, by simpa [u] using p.1, (update_self ..).trans (by rw [u, p.2.1])⟩
  refine ⟨g, o.ok, g.ok, fun v s => ?_, g.card, g.slot, g.row⟩
  rw [← o.still v s]; simp [Still] at s; rw [Whole.moved, update_other (by simp; omega), update_other (by simp; omega)]
structure Seated (X : Whole) (P : Plan) (W L : World) : Prop extends Fed X P W L where
  (rules : X.rules.Hold W) (exact : X.Says W L)
theorem Seated.of (A : Laid X P W) (F : X.Format W.weights) (H : X.rules.Hold W) (b : Beside X.late.longData W L) (E : X.Says W L) : Seated X P W L :=
  ⟨⟨A, F, b, ⟨H.of_all (.head _), H.of_all (.tail _ (.head _))⟩, E.spelled, E.looked⟩, H, E⟩
theorem guard (H : X.rules.Hold W) (q : X.question ≠ 0) : X.markRules.Hold W ∧ X.patternRules.Hold W ∧ X.verdictRule.Hold W ∧ X.namedRule.Hold W ∧ (Rules.all X.signRules).Hold W ∧ X.unveilRule.Hold W ∧ ∀ j < X.turns, (X.turnGuard j).Hold W := by
  have g {R} (m : R ∈ _) : Rules.Hold R W := H.of_all (List.mem_append_right _ (by rw [if_neg q]; exact m))
  exact ⟨g (.head _), g (.tail _ (.head _)), g (List.mem_of_getElem? (i := 2) rfl), g (List.mem_of_getElem? (i := 3) rfl), g (List.mem_of_getElem? (i := 4) rfl), g (List.mem_of_getElem? (i := 5) rfl),
    fun j m => g (by iterate 6 apply List.mem_cons_of_mem
                     exact List.mem_map_of_mem (List.mem_range.2 m))⟩
/-- The body gives the rows of a request's text. -/
theorem Fed.seen (A : Fed X P W L) (body : X.Bodied W L) (h : Here X.S c s t e) {u n} (hu : u = X.B.part P c s * X.B.rows + t) (hn : X.B.Holds P (X.B.request P c s) n) (lt : u < n)
    (em : ∀ r ≤ u, ∀ d < X.Z.width, L ⟨.long, 0, "embedded"⟩ (X.B.at' (X.B.request P c s) r ++ [d]) / 2 ^ 133 = X.near.looked W.weights (x r) d) (i) (hi : i ≤ X.Z.layers) :
    (X.atRow i).val L e = X.seen W.weights (fed x u) i (e X.Z.d) := by
  have ht : t < 32 * X.B.spans := row_lt h A.seats.rows_pos
  have o := (h.ok.update (v := X.B.span) (i := t / 32) (by simp; omega)).update (v := pos) (i := t % 32) (by simp; omega)
  have r : Nemotron.row X.B.toBatch (update (update e X.B.span (t / 32)) pos (t % 32)) = t := by simp [Nemotron.row, Nat.div_add_mod]
  have spot : e X.B.card = c ∧ e X.B.slot = s := ⟨h.card, h.slot⟩
  have := body P (fun j => X.near.looked W.weights ((fed x u).getD j 0)) _ (u + 1) A.admits o
    (A.data.mono fun q m => (List.mem_append.1 m).elim (fun m => List.mem_append_left _ (List.mem_append_left _ m)) fun m => List.mem_append_right _ (List.mem_append_left _ m))
    (by simp only [update_other (u := X.B.card) (v := pos) (by simp), update_other (u := X.B.card) (v := X.B.span) (by simp), update_other (u := X.B.slot) (v := pos) (by simp), update_other (u := X.B.slot) (v := X.B.span) (by simp), spot]; exact fun r m => hn r (by omega)) (fun j hj d hd => by simpa [spot, Model.fed_at hj, -List.getD_eq_getElem?_getD] using em j (by omega) d hd)
    (by rw [r]; simp [spot, hu]) i hi
  simp only [atRow, sums_cons, sums_nil, val_sum, val_mul, val_whole, Ex.val_tie, row_eq]
  rw [sum_eq_single_of_mem (t / 32) (by simp; omega) fun a _ m => sum_eq_zero fun b n => by rw [if_neg (by simp [Nemotron.row, h.row] at n ⊢; omega)]; simp,
    sum_eq_single_of_mem (t % 32) (by simp; omega) fun b n m => by rw [if_neg (by simp [Nemotron.row, h.row] at n ⊢; omega)]; simp, this, r]
  simp [h.row, Whole.seen, spot, ← hu, A.ok.2.1.2.2.1, show ∀ x t, (fed x t).length = t + 1 by simp [fed], -List.getD_eq_getElem?_getD]
namespace Seated
variable (A : Seated X P W L)
include A
theorem turn (hj : j < X.turns) : (X.turnRules j).Hold W := A.rules.of_all (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 hj))))))
theorem picked {a} (hj : j < X.turns) (he : Ok e) : (X.pickedDy j a).val L e = a.val L (X.moved j e) := congrArg (fun z : ℤ => (z : ℚ) / 2 ^ a.point) ((A.inPiece he hj).2.2.2 ..)
variable (R : Read X W L c s x y ρ) (hj : j < X.turns) (he : Ok e) (h : Here X.S c s t (X.moved j e)) (hb : ∀ v < X.S.lines, |Bf16.line X.Z.width (ρ t X.Z.layers) (numbers W.weights 0 "head/lines") [v]| ≤ 2 ^ 270)
include R hj he h hb
/-- No noisy logit passes the ceiling. -/
theorem under : X.logitsOf W.weights (ρ t X.Z.layers) (e X.S.word) + ((X.noise j).number 0 15).val W e ≤ spell ((X.ceiling j).bit W e) 0 384 - 2 ^ 383 := by
  have T := A.turn hj
  have M := (A.exact.turn j hj).2.1
  have lt (e) (o : Ok e) : e X.S.word < X.S.lines := Nat.lt_of_le_sub_one ((Nat.zero_le _).trans_lt (R.lt t (row_lt h A.seats.rows_pos)).1) (o _)
  have nz {e} (o : Ok e) := ((T e o).bitsOf (.tail _ (.head _))).spell 0 15
  have used {e} (he : Ok e) (h : Here X.S c s t (X.moved j e)) (u : numbers W.weights 0 "head/unused" [e X.S.word] = 0) :
      X.logitsOf W.weights (ρ t X.Z.layers) (e X.S.word) + ((X.noise j).number 0 15).val W e ≤ spell ((X.ceiling j).bit W e) 0 384 - 2 ^ 383 := by
    have n : ((X.noise j).number 0 15).val L e = ((X.noise j).number 0 15).val W e := by simp [A.tables]
    have z : ((Bf16.Whole.unused (.on [X.S.word])).val L e : ℚ) = 0 := by simpa [u] using (A.lines (lt e he) A.ok.width.1).2.2
    have s : (X.turnSum j).val L e = _ := (A.picked hj he).trans (A.headSum R h (l := X.near.lineOf "head/lines" (.on [X.S.word])) (lt e he) (by simp [show X.near.Z = X.Z from rfl]))
    have c : (X.bounds j).val L e = ((spell ((X.ceiling j).bit W e) 0 384 - 2 ^ 383 - ((X.noise j).number 0 15).val W e : ℤ) : ℚ) / 2 ^ 10 := by
      simp only [Whole.bounds, val_sub, val_mul, Dy.val_two, val_whole, Dy.val_one, n, z]
      rw [Words.value_is he (by simp [ceiling]) A.beside (Nat.succ_pos _) ⟨longs.1, longs.2.2.2.2⟩]
      simp only [show (X.ceiling j).n = 12 from rfl, zpow_neg, zpow_ofNat, Nat.reduceMul, Nat.reduceSub]; push_cast; ring
    replace M := M e he
    rw [← le_sub_iff_add_le]; unfold Margin at M; simp only [logitsOf, u]
    rw [marginSum, val_sub, c, s] at M
    exact Int.ceil_le.2 (by push_cast at M ⊢; linarith)
  rcases A.format.unused.2 _ (lt e he) with u | ⟨u, -⟩; · exact used he h u
  have o := he.update (v := X.S.word) (Nat.zero_le _)
  have p := used o (by have := h.set (v := X.S.word) (Nat.zero_le _); rwa [moved, update_other (by simp), update_comm (a := X.S.word) (by simp), update_comm (a := X.S.word) (by simp)]) (by simpa using A.format.unused.1)
  have a := abs_le.1 (hb _ (lt _ o)); have b := abs_le.1 (hb _ (lt _ he)); have := nz o; have := nz he
  rw [show (X.ceiling j).bit W _ = (X.ceiling j).bit W e by funext k; simp [Words.bit, ceiling]] at p
  have : -2 ^ 280 ≤ X.logitsOf W.weights (ρ t X.Z.layers) (update e X.S.word 0 X.S.word) := by
    rw [update_self] at *; simp only [logitsOf, A.format.unused.1]; exact Int.le_ceil_iff.2 (by push_cast; linarith [a.1])
  have : X.logitsOf W.weights (ρ t X.Z.layers) (e X.S.word) ≤ -2 ^ 281 := by
    simp only [logitsOf, u]; exact Int.ceil_le.2 (by push_cast; linarith [b.2])
  simp only [Cell.val_number] at *; omega
/-- Where a row counts at its gap, the ceiling is the next token's noisy logit plus that gap. -/
theorem margin (tight : (X.sign j 0).val W e = 1 ∨ X.question ≠ 0 ∧ (X.allClear j).val W e = 1) :
    X.logitsOf W.weights (ρ t X.Z.layers) (e X.S.word) + ((X.noise j).number 0 15).val W e ≤ X.logitsOf W.weights (ρ t X.Z.layers) (y t) + (X.ownNoise j + X.nearBy j).val W e := by
  have T := A.turn hj
  have z := zeros ((A.exact.turn j hj).2.2 e he) _ (.head _)
  have p := A.under R hj he h hb; have k := (A.chosen R h A.exact).2
  rw [val_mul, mul_eq_zero, or_iff_right] at z
  · simp only [val_sub, val_mul, Dy.val_two, val_whole, A.picked hj he] at z
    rw [Words.value_is he (by simp [ceiling]) A.beside (Nat.succ_pos _) ⟨longs.1, longs.2.2.2.2⟩,
      Words.value_is h.ok (by simp [Bf16.Whole.logitWords]) A.beside (show 17 < (X.near.logitWords "ends/chosen").n from (by omega : 17 < 28)) ⟨longs.1, longs.2.2.2.1⟩] at z
    simp only [show (X.ceiling j).n = 12 from rfl, show (X.near.logitWords "ends/chosen").n = 28 from rfl, zpow_neg, zpow_ofNat, Nat.reduceMul, Nat.reduceSub, Ex.val_add, Cell.val_number, Model.bits_eq, A.tables] at z
    rw [← k, Ex.val_add]
    refine p.trans_eq (Int.cast_injective (α := ℚ) ?_)
    simp only [Cell.val_number, Model.bits_eq]; push_cast at z ⊢; linarith
  have b := ((T e he).bitsOf (.head _)).le (k := 24) (by omega)
  rw [val_whole, Int.cast_eq_zero, Ex.val_add]
  by_cases q : X.question = 0
  · simpa [q, A.tables] using (tight.resolve_right fun u => u.1 q).trans_ne one_ne_zero
  have G := guard A.rules q
  rw [if_neg q]; rw [(A.inPiece he hj).2.2.2, ← Whole.moved] at tight ⊢
  generalize X.moved j e = z at h tight ⊢
  have m := (((G.1.of_all (.tail _ (.head _))) _ (h.ok.update (v := X.S.step) (Nat.le_succ _))).bitsOf (.head _)).le one_pos
  simp [h.card, h.slot, h.row] at m
  have a := (lay_at.1 ((G.2.2.2.2.1.of_all (.tail _ (.tail _ (.tail _ (.head _))))) _ h.ok)).2 100 (by omega)
  simp only [Model.closing, if_neg (show X.S.question ≠ 0 from q), Ex.val_mul, Ex.val_sub, Ex.val_one, Cell.val_plane, Model.bits_eq, A.tables, vals_cons, vals_nil, Ix.val_one, Ix.val_num, h.card, h.slot, h.row, Nat.add_zero] at tight a b ⊢
  rcases a with a | a <;> rw [a] at tight ⊢ <;> omega
end Seated
/-- The long slot keeps the rules on marks, patterns, tokens and scores. -/
theorem Run.scoring (A : Run X P W V f k) (H : X.rules.Hold W) (N : ∀ i, W ⟨.own, 0, "number"⟩ [i] = if i = X.holder f then 1 else 0) : let T := X.lone k
    Rules.Hold ⟨T.scoring 0 (T.noiseValue 0 - X.tied k), [(T.score 0, 55 + T.high), (T.noise 0, 15)], []⟩ V ∧ (X.question ≠ 0 → (T.turnGuard 0 100).Hold V) := by
  have tot : X.totalRules.Hold W := H.of_all (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  have of {l l' : List Ex} {e e'} (h : l.map (·.val V e) = l'.map (·.val W e')) (g : ∀ a ∈ l', prime ∣ a.val W e') : ∀ a ∈ l, prime ∣ a.val V e :=
    (List.forall_mem_map (P := (prime ∣ ·))).1 (h ▸ List.forall_mem_map.2 g)
  refine ⟨fun e he => ?_, fun q e he => ?_⟩ <;> obtain ⟨j, hj, e', o⟩ := A.liftTurn he
  swap; · exact ⟨of (A.turn hj o).2 ((guard H q).2.2.2.2.2.2 j hj e' o.ok').zero, nofun, nofun⟩
  have t : (X.turnRules j).At W e' := H.of_all (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 hj)))))) e' o.ok'
  have a := of (A.turn hj o).1 t.zero; have b := of (A.shares N he).symm (tot e he).zero
  refine at_iff.2 ⟨?_, List.forall_mem_cons.2 ⟨fun i (hi : i < 55) => ?_, List.forall_mem_singleton.2 ((A.scores o).2.2.1 ▸ t.bitsOf (.tail _ (.head _)))⟩⟩
  · simp only [show (X.lone k).scoring 0 _ = [_, _, _, _, _, _, _, _, _, _] from rfl, List.take, List.drop, List.cons_append, List.nil_append, List.forall_mem_cons] at a b ⊢
    exact ⟨a.1, a.2.1, a.2.2.1, b.1, b.2.1, a.2.2.2⟩
  obtain ⟨g, -⟩ := A.moved hj o
  generalize X.moved j e' = z at g
  have p := (tot _ g.ok).bitsOf (.head _); have s := t.bitsOf (.head _)
  simp only [Model.bits_eq, vals_cons, vals_nil, Ix.val_one, g.card, g.slot, g.row, o.card, o.line, ← o.turn] at p s ⊢
  rw [A.score _ _ _ (A.lt he 40) i hi, scored]; split_ifs <;> first | exact s _ (by omega) | exact p _ (by omega)
theorem Run.tied (A : Run X P W V f k) (H : X.rules.Hold W) (he : Ok e) : let T := X.lone k; e T.word < T.vocabulary → ∃ u, (X.tied k).val V e = (T.ownNoise 0).val V e + u ∧ (0 ≤ u ∧ u ≤ 1) ∧
    (T.ranked ∧ e T.word < T.clear → (T.closing * (1 - T.beaten 40 100)).val V e = 1 → u = 1) := by
  intro T hv; unfold Whole.tied ranking; dsimp only; split_ifs with z; swap; · exact ⟨0, (add_zero _).symm, by omega, fun a => absurd a.1 z⟩
  have q := (Model.ranked_is z).2.1; have G := guard H q; obtain ⟨x, o⟩ := A.lift he
  refine ⟨_, Ex.val_add .., ?_, fun a b => by rw [Ex.val_mul, b, Model.under_val A.fine hv, if_pos a.2, mul_one]⟩
  have m := ((G.1.of_all (.tail _ (.head _))) _ (o.ok'.update (v := X.S.step) (Nat.le_succ _))).bitsOf (.head _) 0 one_pos
  have a := (lay_at.1 ((G.2.2.2.2.1.of_all (.tail _ (.tail _ (.tail _ (.head _))))) _ o.ok')).2 100 (by omega)
  rw [Ex.val_mul, A.allClear e x o, Model.under_val A.fine hv]
  simp [Model.closing, show X.S.question ≠ 0 from q] at m a ⊢; rcases m with m | m <;> rcases a with a | a <;> simp [m, a]; split <;> simp
theorem bar_le (ok : (X.lone k).ok) (q : X.question ≠ 0) (small : ∀ n l, 2 * |V n l| < prime) (H : (X.lone k).markRules.Hold V) : |X.bar V.guard| ≤ 2 ^ 84 := by
  have o := ok.2.2.2.2.2.2 q
  have a := abs_le.1 (Model.number_le small H (k := 0) (le_trans (by omega) o.2.2.2.2.2.2)); have b := abs_le.1 (Model.bias_le small H o.2.2.2.1.2 (Nat.succ_pos _))
  rw [bar, show X.S.number = (X.lone k).number from rfl, show X.S.bias = (X.lone k).bias from rfl, abs_le]; omega
open Classical in
theorem flag_eq (w g r b) : (if (X.lone k).FlagOf g (X.logits w) (fun l => X.Passes g (X.level w g l)) (fun _ => False) r b then (1 : ℤ) else 0) = if X.Flag w g r b then 1 else 0 := by
  congr 1; simp only [(X.lone k).flagOf_one ⟨rfl, rfl⟩, Flag, and_false, exists_false]; rfl
theorem ok.fixed (ok : X.ok) (flat : X.packed = false) {n} (hn : n < X.requests) {W} (D : Based X.late.data W) : Run X default W (X.view W (n * X.B.parts)) (n * X.B.parts) X.B.parts ∧ X.holder (n * X.B.parts) = n ∧
    X.B.Holds default (n * X.B.parts) (X.B.parts * X.B.rows) := by
  have A : Laid X default W := ⟨ok, Seats.ok.fixed flat _, by simpa [late, flat] using D⟩
  have p := A.seats.2.2.2.2.1; have all := ok.2.2.2.1.2.1; rw [if_neg (by simp [flat])] at all
  have room : n * X.B.parts + X.B.parts ≤ X.B.count := by rw [all, ← add_one_mul]; exact Nat.mul_le_mul_right _ hn
  have run (m) : X.B.owner default m = n * X.B.parts ↔ n * X.B.parts ≤ m ∧ m < n * X.B.parts + X.B.parts := by
    rw [Seats.owner, if_neg (show ¬X.B.packed from Bool.eq_false_iff.1 flat), Nat.mul_left_inj p.ne', Nat.div_eq_iff p]; omega
  refine ⟨⟨A, A.sees _ _, ⟨⟨p, le_rfl⟩, room⟩, fun m _ => run m⟩, by rw [holder, if_neg (by simp [flat]), Nat.mul_div_cancel _ p], fun t ht => ?_⟩
  have : t / X.B.rows < X.B.parts := Nat.div_lt_of_lt_mul (mul_comm X.B.parts _ ▸ ht)
  exact ⟨by omega, (run _).2 ⟨Nat.le_add_right .., by omega⟩, by rw [Seats.alive, if_neg (show ¬X.B.packed from Bool.eq_false_iff.1 flat)]; exact Nat.mod_lt _ A.seats.rows_pos⟩
/-- The long slot's tokens are those of the slots, whose rows are those of the text. -/
theorem Run.read (U : Run X P W V f k) (A : Fed X P W L) (body : X.Bodied W L) (all : X.B.Holds P f (k * X.B.rows)) : ∃ x y, Spelt (X.lone k) V 0 0 x y ∧ ∀ t < k * X.B.rows, ∃ x' y' ρ,
    Read X W L (X.cardAt f t) (X.slotAt f t) x' y' ρ ∧ y' (t % X.B.rows) = y t ∧ ρ (t % X.B.rows) = X.seen W.weights (fed x t) := by
  obtain ⟨x', y', R⟩ := A.tokens
  obtain ⟨x, y, S, -⟩ := Bf16.spelt U.fine.cuts U.based (U.down U.hots.1 A.hot.1) (U.down U.hots.2 A.hot.2) one_pos one_pos (Nat.mul_pos (by omega) (Nat.mul_pos U.room.1.1 A.seats.2.2.2.1))
  have xy (t) (ht : t < k * X.B.rows) : x' (X.cardAt f t) (X.slotAt f t) (t % X.B.rows) = x t ∧ y' (X.cardAt f t) (X.slotAt f t) (t % X.B.rows) = y t := by
    obtain ⟨e, h⟩ := Model.here (S := X.lone k) one_pos one_pos (ht.trans_eq sizes.2.2.2.symm)
    obtain ⟨e', o⟩ := U.lift h.ok; obtain ⟨a, b, c⟩ := o.at0; obtain ⟨⟨c0, s0, -⟩, -⟩ := U.seat ht
    have g := (R _ c0 _ s0).1.token ⟨o.ok', h.row ▸ a, h.row ▸ b, h.row ▸ c⟩
    exact ⟨Int.ofNat.inj (g.1.symm.trans ((U.spelt.1 e e' o).symm.trans (S.token h).1)), Int.ofNat.inj (g.2.1.symm.trans ((U.spelt.2 e e' o).symm.trans (S.token h).2.1))⟩
  refine ⟨x, y, S, fun t ht => ?_⟩
  obtain ⟨⟨c0, s0, -⟩, -, r, p⟩ := U.seat ht
  refine ⟨_, _, fun u => X.seen W.weights (fed x (t / X.B.rows * X.B.rows + u)), ⟨(R _ c0 _ s0).1, (R _ c0 _ s0).2.1, fun {u e} h => ?_⟩, (xy t ht).2, by simp only [Nat.div_add_mod']⟩
  have l := (U.row ⟨c0, s0, row_lt h A.seats.rows_pos⟩ r).1
  refine A.seen body h (by rw [p]) (r.symm ▸ all) (p ▸ l) fun v m d hd => ?_
  have m := m.trans_lt (p ▸ l); obtain ⟨⟨c1, s1, t1⟩, -⟩ := U.seat m
  rw [r, ← (xy v m).1]; exact ((R _ c1 _ s1).2.2 _ t1 d hd).trans (if_pos ((R _ c1 _ s1).1.lt _ t1).1).symm
theorem tabs_one {D F} : ∀ t ∈ X.late.tabs, t.One D F := codedTabs_one
theorem plates_wide : ∀ t ∈ X.late.plates, t.Wide := fun t m => (plates_one t m).wide
/-- Some world of long tensors has what the exact rules say. -/
def Met (X : Whole) (W : World) : Prop := ∃ L, Beside X.late.longData W L ∧ X.Says W L
theorem forced_of (ok : X.ok) (flat : X.packed = false) : (∀ W n prompt reply, n < X.requests → (request prompt reply).Valid X.ends.toTerms → Spec.Owns X.ends.toTerms W ((request prompt reply).own X.ends.toTerms n) →
      Based X.late.data W → X.Format W.weights → X.rules.Hold W → X.Met W → X.claim W.weights prompt reply) ∧
    ∀ W W' n prompt reply verdict, n < X.requests → verdict < 2 ^ X.ends.flags → (request prompt reply).Valid X.ends.toTerms → Spec.Owns X.ends.toTerms W ((request prompt reply).own X.ends.toTerms n) →
      Spec.Owns X.ends.toTerms W' (unveilOwn n verdict) → (∀ n, n.kind ≠ .own → W' n = W n) → Based X.late.data W → Based X.late.data W' → X.Format W.weights → X.rules.Hold W → X.rules.Hold W' → X.Met W → X.IsRight W.weights W.guard prompt reply verdict := by
  refine ⟨fun W n prompt reply hn v O D F H ⟨L, b, E⟩ => ?_,
    fun W W' n prompt reply verdict hn hv v O O' same D D' F H H' ⟨L, b, E⟩ q => ?_⟩
  all_goals
    obtain ⟨U, own, all⟩ := ok.fixed flat hn D
    have A := Seated.of U.toLaid F H b E
    have N (i) : W ⟨.own, 0, "number"⟩ [i] = if i = X.holder (n * X.B.parts) then 1 else 0 :=
      eq_of_small (by simpa [Request.own, own] using O "number" (by unfold Terms.keys; split <;> simp) [i]) (D.1 ..) (by split_ifs <;> simp)
    generalize n * X.B.parts = f at U own all N; generalize X.view W f = V at U
    obtain ⟨x, y, R, rows⟩ := U.read A.toFed E.body all
    have M : Marked (X.lone X.B.parts) V 0 0 := ⟨⟨U.fine, U.based, one_pos, one_pos⟩, fun q => ⟨U.down U.markRules (guard H q).1, U.down U.patternRules (guard H q).2.1⟩⟩
    have e : (X.lone X.B.parts).toTerms = X.ends.toTerms := by have : 32 * (X.B.parts * X.B.spans) = X.ends.rows := sizes.2.2.2.trans ok.2.2.2.1.1
                                                               simp only [this]
    have g : V.weights = W.weights ∧ V.guard = W.guard := ⟨funext₃ fun i key l => (U.fixed i key l).1, funext₃ fun i key l => (U.fixed i key l).2⟩
    have C := M.ranks R (e ▸ v) (Λ := X.logits W.weights) (j := 0) (fun key m l => by
        by_cases z : key = "number"
        · subst z; rw [U.own.1, N, if_pos rfl]; simp [Request.own]
        · rw [U.own.2 _ z]; simpa [Request.own, z] using O key (e ▸ m) l) lone_turn.2.1.le (by simp only [lone_turn]; omega) (U.scoring H N).2 (fun _ _ h _ => U.tied H h.ok) (rested rfl (U.scoring H N).1) fun t e _ h _ _ tight => by
      obtain ⟨j, hj, e', o⟩ := U.liftTurn h.ok
      obtain ⟨x', y', ρ, R', a, b⟩ := rows t (h.row ▸ U.lt h.ok 40)
      obtain ⟨⟨s1, -, s3, s4⟩, s5, s6, -⟩ := U.scores o
      have := A.margin R' hj o.ok' (h.row ▸ (U.moved hj o).1) (b ▸ fun _ => F.head ok _) (tight.imp (s5 0 (by omega)).symm.trans (.imp_right fun u => by
        rw [← U.picked hj o U.allClear, Run.lonePicked h.ok, u]))
      rwa [Ex.val_add, Ex.val_add, s1, s3, s4, add_zero, Cell.val_number, s6, show e (X.lone X.B.parts).word = e' X.S.word from (o.still _ (by simp [Still])).symm, logits, ← b, ← a]
  · exact ⟨v.more (le_min le_rfl (by have := ok.2.2.2.1.2.2; change 32 * X.spans ≤ 32 * Batch.longest _; rw [Batch.longest_flat rfl]; change _ ≤ 32 * if 48 < X.spans then X.spans else min X.spans 32; split_ifs <;> omega)), C.1⟩
  have G := guard H q
  have N' (i) : W' ⟨.own, 0, "reveal"⟩ [i] = if i = X.holder f then 1 else 0 := eq_of_small (by simpa [unveilOwn, own] using O' "reveal" (by simp [Terms.keys, show X.ends.question ≠ 0 from q]) [i]) (D'.1 ..) (by split_ifs <;> simp)
  have z := ((guard H' q).2.2.2.2.2.1 _ ok_zero).zero _ (.head _)
  replace z := z.trans (dvd_of_eq (List.cons.inj (U.unveil (ok.fixed flat hn D').1.toLaid same N' ok_zero)).1)
  refine Model.verdict_eq ok.1 q hv (z.add (O' "verdict" (by simp [Terms.keys, show X.ends.question ≠ 0 from q]) [])) fun b hb => ?_
  have row {t} (ht : t < (X.lone X.B.parts).rows) := And.intro (rows t (ht.trans_eq sizes.2.2.2)) (And.intro (U.seat (ht.trans_eq sizes.2.2.2)).1 fun key m => U.tables key m 0 0 0 t [] (ht.trans_eq sizes.2.2.2))
  refine (M.verdict R q (e ▸ v) (C.2 q) (caps := 0) (Hit := fun l => X.Passes W.guard (X.level W.weights W.guard l)) (Cap := fun _ => False) (U.down (U.verdict q) G.2.2.1) (fun h => ⟨?_, by simp [Model.alarmAt]⟩) (fun h => ⟨(R.lt _ h).2, ?_⟩) hb).trans (by rw [g.2]; exact flag_eq ..)
  all_goals
    obtain ⟨⟨x', y', ρ, R', a, b⟩, ⟨c0, s0, t0⟩, tab⟩ := row h
    obtain ⟨e, h⟩ := Model.here (S := X.S) c0 s0 t0
    rw [tab _ (by simp [Model.rowTables])]
  · rw [A.hit R' h E G.2.2.2.2.1 q (fun i hi d hd => by simpa [g, U.words] using (Model.word_bits U.based.1 (M.marking q).1 (i := i) (d := d) hi (hd.trans_eq (Nat.sub_add_cancel ok.width.1).symm)).1) (g.2 ▸ bar_le U.fine q U.based.1 (M.marking q).1), b]; rfl
  · rw [A.answer R' h E G.2.2.2.2.1 q (A.sooner R' h G.2.2.2.1), a, b]; rfl
/-- **The far function pays its debts.** -/
theorem forced (ok : X.ok) (flat : X.packed = false) : X.late.Forced X.ends.toTerms X.requests (2 ^ X.ends.flags) := have h := forced_of ok flat
  ⟨fun W D H s => ⟨s, W, D, rfl, H⟩, fun _ F => F.1, tabs_one, plates_wide, fun W n prompt reply hn v O D F H ⟨L, b, E⟩ => h.1 W n prompt reply hn v O D F H ⟨L, b, said_of ok b E⟩,
    fun W W' n prompt reply verdict hn hv v O O' same D D' F H H' ⟨L, b, E⟩ => h.2 W W' n prompt reply verdict hn hv v O O' same D D' F H H' ⟨L, b, said_of ok b E⟩⟩
theorem bounded (ok : X.ok) (flat : X.packed = false) : ∀ q ∈ X.late.bounds, q.Holds X.late.data := fun q m W D => ranged ok.2.1 default (Seats.ok.fixed flat _) q m W (D.mono fun q m => by
  simp only [late, flat, data, layout, Bool.false_eq_true, if_false, List.mem_append] at m ⊢; tauto)
theorem lawful (ok : X.ok) (flat : X.packed = false) (D) (all : ∀ W, Based D W → Based X.late.data W) : let b := X.late; (∀ t ∈ b.plates, t.WideOn D b.longData) ∧ ∀ q ∈ b.bounds, q.Holds D :=
  ⟨fun t m => (plates_wide t m).on, fun q m W a => bounded ok flat q m W (all _ a)⟩
/-- The large maps. -/
def maps (K : Setting) (turns : ℕ) : List Maps.Pick := let m := volume (tops (linked K 0)); let n := volume (tops (linked K 10)); let first := if K.total then 261 else 26; let none := (shifted K).top; let both (a : ℕ) := a / n + a % n
  [1, 2].map (fun lag => ⟨⟨.data, lag, "ends/back"⟩, turns - 1, turns - 1, (· - lag)⟩) ++ ⟨⟨.data, 0, "link/shift"⟩, m * n - 1, none, fun a => if first ≤ both a ∧ both a < first + none then both a - first else none⟩ ::
    if K.total then [⟨⟨.data, 0, "link/whole"⟩, m * n - 1, 259, (both · - 276)⟩] else []
theorem maps_data (K turns) : ∀ q ∈ maps K turns, q.name.kind = .data := by simp [maps, or_imp, forall_and]
def large : List String := ["ends/back", "link/shift", "link/whole"]
theorem covers (ok : X.ok) : Maps.Covers large (maps X.K X.Z.turns) X.late.data := by
  have r : X.S.held = X.Z.turns := ok.2.1.2.2.1.symm
  intro q m c
  simp only [late, data, layout, Far.bodyData, seatData, linkData, Bf16.rotation, Model.data, show X.S.crossing = [] from crossing_nil, r, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
    List.mem_ite_nil_left, List.mem_ite_nil_right, List.not_mem_nil, or_false] at m
  casesm* _ ∨ _, _ ∧ _, ∃ _, _ <;> subst_vars <;> first | (simp [large] at c; done) | (refine ⟨_, .head _, ?_, ?_, fun _ _ => ?_⟩; (· simp); all_goals rfl) | (refine ⟨_, .tail _ (.head _), ?_, ?_, fun _ _ => ?_⟩; (· simp); all_goals rfl) |
    (refine ⟨_, .tail _ (.tail _ (.head _)), ?_, ?_, fun _ _ => ?_⟩; (· simp); all_goals rfl) | (refine ⟨_, .tail _ (.tail _ (.tail _ (List.mem_ite_nil_right.2 ⟨‹_›, .head _⟩))), ?_, ?_, fun _ _ => ?_⟩; (· simp); all_goals rfl)
end Whole
end KL.Far
