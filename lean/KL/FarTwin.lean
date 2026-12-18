-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarTwin.lean: the rules of the far ends, side by side with those of one long slot. -/
import KL.FarMove
import KL.ModelPacked
namespace KL.Far.Whole
open Finset Function Spec Ends
open Model (planes rowTables sum_one at_iff all_at lay)
variable {X : Whole} {P : Plan} {W V : World} {e e' : Env} {f k j : ℕ} {a b : Ex}
local notation "T" => lone X k
local notation:50 a " ≋ " b:51 => Same X W V f k 40 0 a b
theorem lone_eq : (T).lines = X.S.lines ∧ (T).flags = X.S.flags ∧ (T).channel = X.S.channel ∧ (T).word = X.S.word ∧ (T).flag = X.S.flag ∧ (T).cut = X.S.cut ∧ (T).byCard = X.S.byCard ∧ (T).question = X.S.question ∧
    (T).pattern = X.S.pattern ∧ (T).step = X.S.step ∧ (T).stepRule = X.S.stepRule ∧ (T).vocabulary = X.S.vocabulary ∧ (T).high = 0 ∧ (T).longest = X.ends.longest ∧ (T).verdictBits = X.ends.verdictBits ∧ (T).body = X.S.body ∧ (T).spare = X.S.spare ∧ (T).line = X.S.line ∧ (T).many = 1 ∧ (T).shelf = X.S.shelf :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem ends_eq : X.ends.question = X.S.question ∧ X.ends.owners = X.S.owners ∧ X.ends.blocks = X.S.blocks ∧ X.ends.entries = X.S.entries ∧ X.ends.patterns = X.S.patterns ∧ X.ends.vocabulary = X.S.vocabulary ∧
    X.ends.body = X.S.body ∧ X.ends.spare = X.S.spare := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem lone_turn : (T).turns = 1 ∧ (T).first 0 = 0 ∧ (T).first (0 + 1) = 1 := by simp [Model.first, Model.turns, Model.cutAt, Model.cuts, Model.fewer, ends]
theorem Link.at0 {p} (o : X.Link f k p 0 e e') : e' X.S.card = X.cardAt f (e ((T).row p)) ∧ e' X.S.slot = X.slotAt f (e ((T).row p)) ∧ e' X.S.row = e ((T).row p) % X.B.rows := ⟨o.card, o.slot, o.row⟩
/-- What the long slot's client isn't told of the noise. -/
abbrev tied (X : Whole) (k : ℕ) : Ex := let S := X.lone k; X.ranking (S.ownNoise 0) (S.closing * (1 - S.beaten 40 100) * S.under)
/-- Row 40 of the long slot is this line of turn j. -/
structure Turn (X : Whole) (f k j : ℕ) (e e' : Env) : Prop where
  (ok : Ok e) (ok' : Ok e') (still : ∀ v, Still v → e' v = e v)
  (card : e' X.S.card = X.cardAt f (e (X.lone k).row)) (turn : X.placeOf f (e (X.lone k).row) / X.piece = j) (line : e' X.line = X.placeOf f (e (X.lone k).row) % X.piece)
def Twin (X : Whole) (W V : World) (f k : ℕ) (R' R : Rules) : Prop := ∀ e e', X.Link f k 40 0 e e' → (R'.At V e ↔ R.At W e')
theorem Twin.all {l l' : List Rules} (h : List.Forall₂ (Twin X W V f k) l' l) : Twin X W V f k (.all l') (.all l) := fun e e' o => by
  simp only [all_at]; induction h with
  | nil => simp
  | cons a _ ih => simp only [List.forall_mem_cons, a e e' o, ih]
theorem Twin.unshut {a b R} (h : Twin X W V f k (.all [a, b]) R) : Twin X W V f k (.all [a, b, {}]) R := fun e e' o => by rw [← h e e' o]; simp [all_at, at_iff]
theorem Twin.keeps {y y' t t'} (h : List.Forall₂ (X.Same W V f k 40 0) y' y) (h' : List.Forall₂ (fun q' q : Cell × ℕ => ∀ e e', X.Link f k 40 0 e e' → q'.1.bits V e = q.1.bits W e' ∧ q'.2 = q.2) t' t) :
    Twin X W V f k ⟨y', t', []⟩ ⟨y, t, []⟩ := fun e e' o => by
  simp only [at_iff]
  refine and_congr ?_ ?_
  · induction h with
    | nil => simp
    | cons a _ ih => simp only [List.forall_mem_cons, a e e' o, ih]
  · induction h' with
    | nil => simp
    | cons a _ ih => simp only [List.forall_mem_cons, a e e' o, ih]
theorem Twin.lays {t t' : Cell} {n} (h : a ≋ b) (h' : ∀ e e', X.Link f k 40 0 e e' → t'.bits V e = t.bits W e') : Twin X W V f k (lay t' n a) (lay t n b) :=
  .keeps (.cons (Same.sub (fun e e' o => by simp only [Cell.val_number, h' e e' o]) h) .nil) (.cons (fun e e' o => ⟨h' e e' o, rfl⟩) .nil)
set_option hygiene false in
macro "alike" : tactic => `(tactic| (intro e e' o; (first | obtain ⟨c, s, r⟩ := o.at0 | (have c := o.card; have s := o.slot; have r := o.row; try simp only [zero_add, Nat.reduceEqDiff, if_false, Nat.reduceAdd] at c s r)); simp [c, s, r, ends_eq, o.still, Still, A.lt o.ok, A.tables, A.words, A.steps, A.fixed, rowTables, lone_eq,
  Model.spelled, Model.picking, Model.counting, Model.digitOn, Model.numberEx, Model.figureEx, show e (Model.which (X.lone k)) = 0 from Nat.le_zero.1 (o.ok _), Model.closing, Model.sixth, Model.enough, show X.ends.marked = X.S.marked from rfl, Model.asked, Model.byRule, Model.val_ite, Ix.val_on, -ite_mul, -mul_ite, List.map_map, comp_def, A.counts, *]))
namespace Run
variable (A : Run X P W V f k)
include A
theorem counts {v : Var} (hv : v ∈ Model.state :: Model.digits X.S.byCard ++ Model.digits X.S.cut) (i) (hi : i ≤ v.top) : V (Model.datum "ends/range" v.top) [i] = W (Model.datum "ends/range" v.top) [i] :=
  (Model.range_at (S := T) A.based hv hi).trans (Model.range_at A.known hv hi).symm
theorem lift (he : Ok e) : ∃ e', X.Link f k 40 0 e e' := by
  obtain ⟨⟨a, b, c⟩, -⟩ := A.seat (A.lt he 40)
  refine ⟨_, he, ((he.update (v := X.card 0) (Nat.le_sub_one_of_lt a)).update (v := X.slot 0) (Nat.le_sub_one_of_lt b)).update (v := X.row 0) (Nat.le_sub_one_of_lt c), fun v s => ?_, by simp, by simp, by simp⟩
  simp [Still] at s
  rw [Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega)]
theorem drop (he : Ok e') (r : X.B.request P (e' X.S.card) (e' X.S.slot) = f) : ∃ e, X.Link f k 40 0 e e' := by
  obtain ⟨a, b, c, d⟩ := A.row (A.spot he 0) r
  refine ⟨update e' (T).row _, he.update (Nat.le_sub_one_of_lt (a.trans_eq sizes.2.2.2.symm)), he, fun v s => ?_, by rwa [update_self], by rwa [update_self], by rwa [update_self]⟩
  simp [Still] at s
  rw [Nemotron.update_other (by simp; omega)]
theorem down {R' R} (h : Twin X W V f k R' R) (H : R.Hold W) : R'.Hold V := fun e he => let ⟨e', o⟩ := A.lift he; (h e e' o).2 (H e' o.ok')
theorem counting {v : Var} (h : a ≋ b) (hv : v ∈ Model.state :: Model.digits X.S.byCard ++ Model.digits X.S.cut := by simp [lone_eq, ends_eq]) (s : Still v := by simp [Still]) : Model.counting v a ≋ Model.counting v b :=
  Same.sum (.mul (fun e e' o => by simpa [o.still v s] using A.counts hv _ (o.ok v)) h) s
theorem digitOn {key v} (h : key ∈ rowTables := by simp [rowTables]) (hv : Still v := by simp [Still]) : (T).digitOn key v ≋ X.S.digitOn key v := fun e e' o => by
  obtain ⟨c, s, r⟩ := o.at0
  unfold Model.digitOn; split_ifs; · rfl
  simp [A.tables _ h, A.lt o.ok, o.still v hv, c, s, r]
theorem digit {key v} (h : key ∈ rowTables := by simp [rowTables]) (hv : Still v := by simp [Still]) : Twin X W V f k ((T).digitRules key v) (X.S.digitRules key v) := by
  unfold Model.digitRules; split_ifs with z; · exact .keeps .nil .nil
  refine .keeps (.cons (Same.sub (Same.sum (A.digitOn h hv) hv) fun _ _ _ => rfl) .nil) (.cons (fun e e' o => ⟨?_, rfl⟩) .nil)
  obtain ⟨c, s, r⟩ := o.at0
  simp [A.tables _ h, A.lt o.ok, o.still v hv, c, s, r]
theorem hots : Twin X W V f k ((T).hotRules (T).byCard "token0" "token1" "token2" "token3") (X.S.hotRules X.S.byCard "token0" "token1" "token2" "token3") ∧
    Twin X W V f k ((T).hotRules (T).cut "next0" "next1" "next2" "next3") (X.S.hotRules X.S.cut "next0" "next1" "next2" "next3") :=
  ⟨.all (.cons A.digit (.cons A.digit (.cons A.digit (.cons A.digit .nil)))), .all (.cons A.digit (.cons A.digit (.cons A.digit (.cons A.digit .nil))))⟩
theorem spelt : ((T).token ≋ X.S.token) ∧ (T).next ≋ X.S.next := have n (x) : Ex.num x ≋ .num x := fun _ _ _ => rfl
  ⟨.add (.add (.add (.mul (n _) (A.counting A.digitOn)) (.mul (n _) (A.counting A.digitOn))) (.mul (n _) (A.counting A.digitOn))) (A.counting A.digitOn),
    .add (.add (.add (.mul (n _) (A.counting A.digitOn)) (.mul (n _) (A.counting A.digitOn))) (.mul (n _) (A.counting A.digitOn))) (A.counting A.digitOn)⟩
theorem markRules : Twin X W V f k (T).markRules X.markRules := by
  have one : (T).byPosition 40 (fun l => .tie (radix l) (num 0)) ≋ .tie (var X.S.row) (num 0) * X.starts := fun e e' o => by
    obtain ⟨⟨a, b, -⟩, -, -, p⟩ := A.seat (A.lt o.ok 40)
    obtain ⟨c, s, r⟩ := o.at0
    have := Nat.div_add_mod (e (T).row) X.B.rows
    rw [Model.byPosition_flat A.fine]; simp [datum, c, s, r, (A.pairs ⟨a, b⟩ ⟨a, b⟩).2.2, p, -Nat.div_eq_zero_iff]
    by_cases z : e (T).row / X.B.rows = 0 <;> simp [z] at this ⊢
    · rw [this]
    · rintro g; simp [g] at z
  exact .unshut (.all (.cons (.lays (by alike) (by alike)) (.cons (.keeps (.cons (.sub (.sub (by alike) (A.back (by alike))) (.mul one (by alike))) .nil) (.cons (by alike) .nil)) .nil)))
theorem patternRules : Twin X W V f k (T).patternRules X.patternRules := by
  unfold Model.patternRules Whole.patternRules; rw [show (T).patterns = X.S.patterns from rfl]; dsimp only; split; · exact .keeps .nil (.cons (by alike) .nil)
  exact .all (.cons (.lays (.add (.sub (A.back (by alike)) (A.back (by alike))) (by alike)) (by alike)) (.cons (.lays (.add (by alike) fun _ _ _ => rfl) (by alike)) (.cons (.keeps (.cons (by alike) (.cons (by alike)
    (.cons (.sub (A.counting (by alike)) (.mul (by alike) (A.back (by alike)))) .nil))) (.cons (by alike) (.cons (by alike) .nil))) .nil)))
theorem allClear : (T).closing * (1 - (T).beaten 40 100) ≋ X.cleared := by alike
theorem named : Twin X W V f k (.all [lay ((T).rowCell "safeguard/named" 40) (Nat.clog 2 X.S.vocabulary) (.num (X.S.vocabulary - 1) - (T).next), (T).tieRules X.ends.ranked]) X.namedRule := by
  refine .all (.cons (.lays (.sub (fun _ _ _ => rfl) A.spelt.2) (by alike)) (.cons ?_ .nil)); unfold Model.tieRules; dsimp only; split_ifs; swap; · exact .keeps .nil .nil
  exact .all (.cons (.lays (.add (.sub (fun _ _ _ => rfl) A.spelt.2) fun _ _ _ => rfl) (by alike)) (.cons (.keeps (.cons (.mul A.allClear (.sub A.spelt.2 fun _ _ _ => rfl)) .nil) .nil) .nil))
theorem ended (i) : X.Same W V f k 42 70 ((T).ended i 42) (X.ended i 70) := by
  unfold Model.ended Whole.ended; rw [show (T).anchored = X.ends.anchored from rfl]; split_ifs; exacts [.mul (by alike) (A.back (by alike)), .mul (by alike) (A.back (by alike)), fun _ _ _ => rfl]
theorem watched (q : X.S.question ≠ 0) : X.Same W V f k 42 70 ((T).watched (T).pool (fun p => ((T).rowCell "safeguard/hits" p).plane 100) 42) (X.watched (fun n => (X.cellAt "safeguard/hits" n).plane 100) 70) := by
  unfold Model.watched Whole.watched; rw [show (T).pool = X.S.pool from rfl]; split_ifs; exacts [by alike, by alike, .mul (by alike) (A.back (by alike))]
theorem matched (i) {a b : ℕ → Ex} (h : X.Same W V f k 42 70 (a 42) (b 70)) : (T).matched i a ≋ X.matched i b := by
  unfold Model.matched Whole.matched; rw [show (T).patterns = X.S.patterns from rfl]; split; · exact fun _ _ _ => rfl
  exact .sum (.mul (fun e e' o => by simp [Aff.val, var, lone_eq, o.still, Still]) (.sub (A.whole (.add (.mul h (by alike)) (A.ended i))) (by alike)))
theorem verdict (q : X.S.question ≠ 0) : Twin X W V f k (lay ((T).rowCell "safeguard/verdict" 40 [.on [(T).flag]]) ((T).verdictBits + 1) ((T).excess 100 100 0 + Model.power (T).verdictBits)) X.verdictRule :=
  .lays (.add (.add (.add (.add (.add (.add (.mul (by alike) (.sub (A.whole (A.watched q)) (by alike))) (.mul (by alike) (.sub (A.whole (by alike)) (by alike))))
    (.mul (by alike) (.sub (fun e e' o => by simp [Model.overRows_flat A.fine, Model.alarm]) (by alike))))
    (A.matched 0 (.sub (by alike) (A.back (by alike)))))
    (A.matched 1 (A.back (by alike)))) (.mul (by alike) (.sub (A.whole (by alike)) (by alike)))) (by alike)) (by alike)
theorem place {t} (ht : t < k * X.B.rows) : X.placeOf f t / X.B.rows = X.slotAt f t ∧ X.placeOf f t % X.B.rows = t % X.B.rows ∧ X.placeOf f t / X.piece < X.turns := by
  obtain ⟨⟨-, s, r⟩, -⟩ := A.seat ht
  refine ⟨by rw [placeOf, mul_comm, Nat.mul_add_div A.seats.rows_pos, Nat.div_eq_of_lt r]; rfl, by rw [placeOf, mul_comm, Nat.mul_add_mod, Nat.mod_mod], Nat.div_lt_div_of_lt_of_dvd (A.ok.2.2.2.2.2.mul_left _) ?_⟩
  have := Nat.mul_le_mul_right X.B.rows (show _ + 1 ≤ _ from s); rw [add_mul] at this; unfold placeOf; omega
theorem liftTurn (he : Ok e) : ∃ j < X.turns, ∃ e', X.Turn f k j e e' := by
  obtain ⟨⟨a, -⟩, -⟩ := A.seat (A.lt he 40)
  refine ⟨_, (A.place (A.lt he 40)).2.2, _, he, (he.update (v := X.S.card) (Nat.le_sub_one_of_lt a)).update (v := X.line) (Nat.le_sub_one_of_lt (Nat.mod_lt (X.placeOf f (e (T).row)) A.ok.2.2.2.2.1)), fun v s => ?_, by simp, rfl, by simp⟩
  simp [Still] at s
  rw [Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega)]
theorem dropTurn (hj : j < X.turns) (he : Ok e') (r : X.B.request P (e' X.S.card) ((j * X.piece + e' X.line) / X.B.rows) = f) : ∃ e, X.Turn f k j e e' := by
  obtain ⟨s, t, l, -⟩ := A.inPiece he hj
  obtain ⟨a, b, c, d⟩ := A.row ⟨(A.spot he 0).1, s, t⟩ r
  generalize X.B.part P _ _ * X.B.rows + _ = u at a b c d
  have p : X.placeOf f u = X.piece * j + e' X.line := by rw [placeOf, ← c, ← d, Nat.div_add_mod', mul_comm]
  refine ⟨update e' (T).row u, he.update (Nat.le_sub_one_of_lt (a.trans_eq sizes.2.2.2.symm)), he, fun v s => ?_, by rwa [update_self],
    by rw [update_self, p, Nat.mul_add_div A.ok.2.2.2.2.1, Nat.div_eq_of_lt l]; rfl, by rw [update_self, p, Nat.mul_add_mod, Nat.mod_eq_of_lt l]⟩
  simp [Still] at s
  rw [Nemotron.update_other (by simp; omega)]
section
variable (hj : j < X.turns) (o : X.Turn f k j e e')
include hj o
theorem onTurn : ∃ x, X.Link f k 40 0 e x ∧ X.Turn f k j e x ∧ (∀ v, v.name ∉ [1, 40] → x v = e' v) ∧ ∀ W' (a : Ex), (X.picked j a).val W' e' = a.val W' x := by
  obtain ⟨s, t, -, -⟩ := A.inPiece o.ok' hj
  have p := A.place (A.lt o.ok 40); have u : j * X.piece + e' X.line = X.placeOf f (e (T).row) := by rw [← o.turn, o.line, Nat.div_add_mod']
  have k := (o.ok'.update (v := X.S.slot) (Nat.le_sub_one_of_lt s)).update (v := X.S.row) (Nat.le_sub_one_of_lt t)
  have still (v) (s : Still v) : update (update e' X.S.slot ((j * X.piece + e' X.line) / X.B.rows)) X.S.row ((j * X.piece + e' X.line) % X.B.rows) v = e v := by
    rw [← o.still v s]; simp [Still] at s; rw [Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega)]
  exact ⟨_, ⟨o.ok, k, still, by simpa using o.card, by simpa [u] using p.1, (update_self ..).trans (by rw [u, p.2.1])⟩, ⟨o.ok, k, still, by simpa using o.card, o.turn, by simpa using o.line⟩,
    fun v m => by simp at m; rw [Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega)], (A.inPiece o.ok' hj).2.2.2⟩
omit hj in
theorem scores : (((T).near 0).val V e = (X.nearBy j).val W e' ∧ ((T).room 0).val V e = (X.room j).val W e' ∧ ((T).ownNoise 0).val V e = (X.ownNoise j).val W e' ∧ ((T).rest 0).val V e = 0) ∧
    (∀ i < 3, ((T).sign 0 i).val V e = (X.sign j i).val W e') ∧ ((T).noise 0).bits V e = (X.noise j).bits W e' ∧ ((T).noiseValue 0).val V e = (X.noiseValue j).val W e' := by
  have s := A.score (e (T).card) (e ((T).its 0)) _ (A.lt o.ok 40); have n := A.noise (e (T).card) (e ((T).its 0)) _ (e X.S.word) (A.lt o.ok 40)
  simp only [scored, o.turn, ← o.line, ← o.card] at s n
  simp only [Cell.val_number, Cell.val_plane, Model.bits_eq, vals_cons, vals_nil, Ix.val_one, lone_eq, o.still X.S.word (by simp [Still]), Ex.val_leaf, n, and_self, and_true, spell_zero]
  exact ⟨⟨spell_congr fun i h => by rw [s _ (by omega), if_pos (by omega)], spell_congr fun i h => by rw [s _ (by omega), if_pos (by omega)], spell_congr fun i h => by
    rw [s _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 1; omega⟩, fun i h => by rw [s _ (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega⟩
omit A hj o in
theorem lonePicked (he : Ok e) (a : Ex) : ((T).picked 0 a).val V e = a.val V e := by
  have := he ((T).its 0); have := he (T).slot
  rw [Model.picked_val ⟨he, rfl, rfl, rfl⟩ (by simp only at *; omega) (by simp only [lone_turn] at *; omega)]
theorem picked (h : a ≋ b) : ((T).picked 0 a).val V e = (X.picked j b).val W e' := let ⟨x, l, _, _, p⟩ := A.onTurn hj o; by rw [lonePicked o.ok, p, h e x l]
omit hj o in
theorem loneTold (he : Ok e) (key ixs wrap) : ((T).told 0 key ixs a wrap).val V e = W ⟨.own, 0, "number"⟩ [X.holder f] * (wrap a - Model.own key ixs).val V e := by
  have z : ((T).its 0).top = 0 := by simp only [lone_turn]
  have c : e (T).card = 0 := Nat.le_zero.1 (he _); have s : e ((T).its 0) = 0 := Nat.le_zero.1 ((he _).trans_eq z)
  rw [Model.told_flat A.fine, Ex.val_sum, show (T).card.top + 1 = 1 from rfl, range_one, sum_singleton, update_eq_self_iff.2 c.symm, Ex.val_sum, z, zero_add, range_one, sum_singleton, update_eq_self_iff.2 s.symm,
    Ex.val_mul, lonePicked he, Ex.val_leaf, A.own.1, if_pos (by simp [c, Nat.le_zero.1 (he (T).slot)])]
theorem told {key} (x : List Var) (hx : x = [] ∨ x = [X.S.word]) (hk : key ≠ "number") (h : ∀ e e', X.Link f k 40 0 e e' → X.Turn f k j e e' → a.val V e = b.val W e') :
    ((T).told 0 key (.on [(T).row] :: x.map (.on [·])) a).val V e = (X.told j key (x.map (.on [·])) b).val W e' := by
  obtain ⟨y, l, t, -, p⟩ := A.onTurn hj o
  obtain ⟨c, s, r⟩ := l.at0; obtain ⟨-, -, q, u⟩ := A.seat (A.lt o.ok 40); obtain ⟨lt, held⟩ := A.chunk l.ok'
  have pl := A.seats.part_lt A.admits (A.spot l.ok' 0).1 (A.spot l.ok' 0).2.1
  have k := (l.ok'.update (v := X.client) (Nat.le_sub_one_of_lt lt)).update (v := X.part) (Nat.le_sub_one_of_lt pl)
  have still (v) (s : Still v) : update (update y X.client (X.holder (X.B.request P (y X.S.card) (y X.S.slot)))) X.part (X.B.part P (y X.S.card) (y X.S.slot)) v = e v := by
    rw [← l.still v s]; simp [Still] at s; rw [Nemotron.update_other (by simp; omega), Nemotron.update_other (by simp; omega)]
  rw [Whole.told, p, held, Ex.val_sub, ← h e _ ⟨o.ok, k, still, by simpa using c, by simpa using s, by simpa using l.row⟩ ⟨o.ok, k, still, by simpa using c, o.turn, by simpa using t.line⟩, c, s, q, A.loneTold o.ok, Ex.val_sub, Ex.val_leaf, Ex.val_leaf, A.own.2 _ hk]
  have := Nat.div_add_mod (e (T).row) X.B.rows
  rcases hx with rfl | rfl <;> simp [u, r, Model.size_eq A.seats.rows_pos, sizes (k := 0), this, l.still, Still]
end
end Run
end KL.Far.Whole
