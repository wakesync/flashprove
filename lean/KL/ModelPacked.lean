-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelPacked.lean: a body's debts under any layout give those of its branch. -/
import KL.ModelAlone
namespace KL.Ends.Model
open Finset Function Spec
variable {S : Model} {L : Starts} {W V : World} {e : Env} {c s f k j : ℕ} {a b : Ex}
local notation "T" => alone S k
local notation "up" => lift S c s f k j
local notation:50 a " ≋ " b:51 => Same S W V c s f k j a b
theorem alone_eq : (T).lines = S.lines ∧ (T).channels = S.channels ∧ (T).flags = S.flags ∧ (T).capBits = S.capBits ∧ (T).channel = S.channel ∧ (T).word = S.word ∧ (T).flag = S.flag ∧ (T).inputs = S.inputs ∧ (T).input = S.input ∧ (T).cut = S.cut ∧ (T).tall = S.tall ∧ (T).inPiece = S.inPiece ∧ (T).many = S.many ∧ (T).which = S.which ∧ (T).shelf = S.shelf ∧ (T).probeAt = S.probeAt ∧ (T).upper = S.upper ∧ (T).lowest = S.lowest :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
set_option hygiene false in
macro "same" : tactic => `(tactic| (intro e o; simp [lift, A.near o, A.tables, A.scores, A.words, A.noise, A.counts, field, A.stores, A.fixed, rowTables, alone_eq, embedded,
  spelled, picking, counting, digitOn, lost, logit, chosen, gaining, flat, bowed, A.straight, numberEx, figureEx, closing, sixth, enough, asked, byRule, val_ite, Ix.val_on, -ite_mul, -mul_ite, List.map_map, comp_def, *]))
macro "live" : tactic => `(tactic| simp [Only, Live, behind, onCard, Cell.plane, Ex.sums, Aff.vars, var, num, shift, radix, Batch.reads, Batch.card, Batch.slot, -ite_mul, -mul_ite, spelled, picking, counting, digitOn, lost, logit, gaining, flat, bowed, Bend.value,
  chosen, numberEx, figureEx, Model.figures, Model.byKind, polled, pooling, met, closing, sixth, enough, asked, byRule, Model.back, Model.byPosition, Model.atRow, Model.together, overRows, matched, ended, excess, Model.led, Model.windowed, Model.probing, biasing, Model.watched, sooner, untied, Model.picked, margin, field, below, ownHeat, ownMember, trailing, Model.dropping, *])
@[simp] theorem only_under {P} (h : P S.word) : Only S.under P := by simp [under, less, allOf, Only, Ex.sums, Aff.vars, var, num, radix, h]
theorem same_under : (T).under ≋ S.under := fun e o => by simp [under, less, allOf, Ex.sums, radix, Aff.val, var, num, lift, alone_eq, comp_def]
@[simp] theorem only_alarm {P p i} (h : Only (.leaf embedded (S.rowCell "" p [.num 0]).ixs) P) : Only (S.alarm p i) P := by
  cases i; · trivial
  refine ⟨only_caps h, ?_⟩; simp [Only] at h; unfold acting; split_ifs <;> live <;> split_ifs <;> live
theorem dealt_of (hot : S.heats ≠ 0) (m0 : 0 < S.members) (h : Rules.Hold { zero := S.entering j } W) (e) (o : Ok e) : prime ∣ (S.dealt j).val W e := by
  have u := o S.entrant
  have p := (o.update (v := S.heat) (min_le_right (e S.entrant) _)).update (v := S.fellow) (min_le_right (e S.entrant - S.heats) _)
  rw [dealt, if_neg hot, Only.val (P := fun v => v.name ≠ 67 ∧ v.name ≠ 68) (by unfold toldOf told mine; clear * -; live) (e' := update (update (update e S.heat _) S.fellow _) S.entrant (e S.entrant)) fun v m => by
    simp only [update_apply]; split_ifs <;> simp_all]
  exact (entering_field hot m0 p).1 (h _ p).zero _ (by simp at u ⊢; omega)
section
variable (S W V c s f k j) (X Y : Prop) (z : Var)
/-- From the shared slot to the lone one, and back to the run's places. -/
def Twin (P Q : Env → Prop) : Prop := (Y → (∀ e, Ok e → Q e) → ∀ e, Ok e → P e) ∧ (X → (∀ e, Ok e → P e) → ∀ e' e, Ok e' → Ok e → (∀ v, S.Live z v → up e v = e' v) → Q e')
abbrev Pairs (a b : Ex) := Twin S c s f k j X Y z (prime ∣ a.val V ·) (prime ∣ b.val W ·)
abbrev Twins (R' R : Rules) := Twin S c s f k j X Y z (R'.At V) (R.At W)
end
variable {X Y : Prop} {z : Var}
theorem Twin.list {α β} {P : α → Env → Prop} {Q : β → Env → Prop} {l l'} (h : List.Forall₂ (fun a b => Twin S c s f k j X Y z (P a) (Q b)) l l') : Twin S c s f k j X Y z (∀ a ∈ l, P a ·) (∀ b ∈ l', Q b ·) := by
  refine ⟨fun y H e o a m => ?_, fun x H e' e o' o g a m => ?_⟩ <;> obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  exacts [(h.get hi (h.length_eq ▸ hi)).1 y (fun e o => H e o _ (List.get_mem ..)) e o, (h.get (h.length_eq ▸ hi) hi).2 x (fun e o => H e o _ (List.get_mem ..)) e' e o' o g]
theorem all_of {l l' : List Rules} (h : List.Forall₂ (Twins S W V c s f k j X Y z) l' l) : Twins S W V c s f k j X Y z (.all l') (.all l) := by simpa only [Twin, all_at] using Twin.list h
/-- The rules that reach beyond a run. -/
def telling (S : Model) (j : ℕ) : List Ex := (S.turnRules j).zero.drop 6 ++ if S.question = 0 then [] else (S.turnGuard j).zero.drop 2
def Told (S : Model) (W V : World) (f k : ℕ) (a b : Ex) : Prop := let P := ∀ e, Ok e → prime ∣ b.val W e; let Q := ∀ e, Ok e → prime ∣ a.val V e
  (P → Q) ∧ ((∀ key ∈ S.keys, key ∉ ["number", "G", "K"] → ∀ t l, t < 32 * f ∨ 32 * (f + k) ≤ t → prime ∣ W ⟨.own, 0, key⟩ (t :: l)) → Q → P)
namespace Run
variable (A : Run S L W V c s f k j)
include A
theorem zero (h : a ≋ b) (o : Only b (S.Live z) := by live) : Pairs S W V c s f k j X Y z a b := ⟨fun _ H e p => (H _ (A.lift_ok p)).trans (dvd_of_eq (h e p).symm), fun _ H _ e _ p g => (H e p).trans (dvd_of_eq ((h e p).trans (o.val g)))⟩
theorem keeps {y y' t t'} (h : List.Forall₂ (Pairs S W V c s f k j X Y z) y' y) (h' : List.Forall₂ (fun q' q : Cell × ℕ => ∀ e, Ok e → q'.1.bits V e = q.1.bits W (up e) ∧ q'.2 = q.2) t' t)
    (o : ∀ q ∈ t, ∀ n, Only (q.1.plane n) (S.Live z) := by live) : Twins S W V c s f k j X Y z ⟨y', t', []⟩ ⟨y, t, []⟩ := by
  have b : Twin S c s f k j X Y z _ _ := Twin.list (P := fun (q : Cell × ℕ) e => Bits (q.1.bits V e) q.2) (Q := fun (q : Cell × ℕ) e => Bits (q.1.bits W e) q.2) ((List.forall₂_and_left ..).2 ⟨o, h'.flip⟩ |>.flip.imp fun q' q g =>
    ⟨fun _ H e p => by simpa only [g.2 e p] using H _ (A.lift_ok p), fun _ H e' e _ p w => by simpa only [g.2 e p, show q.1.bits W (up e) = q.1.bits W e' from funext fun n => (g.1 n).val w] using H e p⟩)
  have a := Twin.list h
  simp only [Twin, at_iff] at *
  exact ⟨fun y H e p => ⟨a.1 y (fun e p => (H e p).1) e p, b.1 y (fun e p => (H e p).2) e p⟩, fun x H e' e p' p g => ⟨a.2 x (fun e p => (H e p).1) e' e p' p g, b.2 x (fun e p => (H e p).2) e' e p' p g⟩⟩
theorem lays {t t' : Cell} {n} (h : a ≋ b) (h' : ∀ e, Ok e → t'.bits V e = t.bits W (up e) := by same) (o : Only b (S.Live z) ∧ ∀ n, Only (t.plane n) (S.Live z) := by live) : Twins S W V c s f k j X Y z (lay t' n a) (lay t n b) :=
  A.keeps (.cons (A.zero (Same.sub (fun e o => by simp only [Cell.val_number, h' e o]) h) (by simp [o])) .nil) (.cons (fun e o => ⟨h' e o, rfl⟩) .nil) (by simpa using o.2)
theorem digit {key v} (h : key ∈ rowTables := by simp [rowTables]) (hv : v.name ∉ [0, 1, 43, 40, 41, 42] := by simp) : Twins S W V c s f k j X Y S.slot ((T).digitRules key v) (S.digitRules key v) := by
  unfold digitRules; split_ifs with z; · exact ⟨fun _ _ _ _ => ⟨nofun, nofun, nofun⟩, fun _ _ _ _ _ _ _ => ⟨nofun, nofun, nofun⟩⟩
  have (e : Env) (o : Ok e) : ((T).rowCell key 40 [.on [v]]).bits V e = (S.rowCell key 40 [.on [v]]).bits W (up e) := by simp [A.tables _ h, A.near o, show up e v = e v from if_neg hv]; simp [lift]
  exact A.keeps (.cons (A.zero (Same.sub (Same.sum (fun e o => by simp only [digitOn, z, if_false]; exact congrFun (this e o) 0) hv) fun _ _ => rfl)) .nil) (.cons (fun e o => ⟨this e o, rfl⟩) .nil) (by simp at hv; live)
theorem tokenRules : Twins S W V c s f k j X Y S.slot (T).tokenRules S.tokenRules :=
  all_of (.cons (all_of (.cons A.digit (.cons A.digit (.cons A.digit (.cons A.digit .nil))))) (.cons (all_of (.cons A.digit (.cons A.digit (.cons A.digit (.cons A.digit .nil)))))
    (.cons (A.keeps (.cons (A.zero (by same)) (.cons (A.zero (by same)) .nil)) .nil) .nil)))
theorem capsAt (i t x y z) (h : t < 32 * k) : capsAt T V [x, y, t, z] i = capsAt S W [c, s, 32 * f + t, z] i := by cases i <;> simp [Model.capsAt, A.tables, rowTables, alone_eq, h]
theorem capping (i) (o : Ok e) : prime ∣ ((T).capping i).val V e - (S.capping i).val W (update (S.spot c s (32 * f + (radix [(T).span, pos]).val e)) S.which (e S.which)) := by
  have p : (radix [(T).span, pos]).val e < 32 * k := by have := o (T).span; have := o pos; have := A.room; simp [Batch.span, pos] at *; omega
  refine (Int.dvd_self_sub_bmod (x := (S.body.cappedEx S.toBatch i).val W (S.spot c s (32 * f + (radix [(T).span, pos]).val e))) (m := prime.toNat)).trans (dvd_of_eq ?_)
  have z := (A.spot o).2; have y : update (S.spot c s (32 * f + (radix [(T).span, pos]).val e)) S.which 0 = _ := update_eq_self_iff.2 (by simp [Model.spot, Batch.span, pos])
  simp only [Model.capping, Ex.val_sub, Ex.val_add, caps_val, vals_append, show ∀ u n, vals (update u S.which n) S.toBatch.token = vals u S.toBatch.token by simp [Batch.token, Batch.card, Batch.slot, Batch.span, pos, Ix.val_on], z]
  have u : (radix [(T).span, pos]).val (update e S.which 0) = (radix [(T).span, pos]).val e := by simp [Batch.span, pos]
  simp [y, u, alone_eq, Batch.token, Ix.val_on [_, _], A.capsAt _ _ _ _ _ p, A.capped, -val_radix_cons]
theorem gatheredAt (i t x y) (h : t < 32 * k) : gatheredAt V [x, y, t] i = gatheredAt W [c, s, 32 * f + t] i := by cases i <;> simp [Model.gatheredAt, A.tables, rowTables, h]
theorem limiting (i) (o : Ok e) : prime ∣ ((T).limiting i).val V e - (S.limiting i).val W (S.spot c s (32 * f + (radix [(T).span, pos]).val e)) := by
  have p : (radix [(T).span, pos]).val e < 32 * k := by have := o (T).span; have := o pos; have := A.room; simp [Batch.span, pos] at *; omega
  have all (l : List ℕ) : prime ∣ (Ex.total (l.map (S.limits.marks S.toBatch))).val W (S.spot c s (32 * f + (radix [(T).span, pos]).val e)) - (Ex.total (l.map ((T).limits.marks (T).toBatch))).val V e := by
    rw [Ex.val_total, Ex.val_total, List.map_map, List.map_map]
    induction l with | nil => exact dvd_zero _ | cons j l ih => ?_
    refine ((Int.dvd_self_sub_bmod (x := (S.limits.marks S.toBatch j).val W (S.spot c s (32 * f + (radix [(T).span, pos]).val e))) (m := prime.toNat)).add ih).trans (dvd_of_eq ?_)
    simp [Batch.token, Ix.val_on [_, _], A.capped, -val_radix_cons]; ring
  refine (all (List.range' i (S.reached (i + 1) - i))).trans (dvd_of_eq ?_)
  simp only [Model.limiting, Ex.val_sub, Ex.val_add, gathered_val, (A.spot o).2, show (T).reached = S.reached from rfl]
  simp [Batch.token, Ix.val_on [_, _], A.gatheredAt _ _ _ _ p, -val_radix_cons, -Ex.val_total]
theorem alarm (n) : (T).alarm 42 n ≋ S.alarm 42 n := by
  cases n; · exact fun _ _ => rfl
  refine .add (fun e o => by simp [caps_val, A.capsAt, A.near o, lift]) ?_
  unfold acting; rw [show (T).ticks = S.ticks from rfl]; split; · exact fun _ _ => rfl
  refine .mul (fun e o => ?_) (by same)
  rw [byPosition_flat A.fine, A.byPosition (A.lift_ok o) (F := fun t => if S.start.isSome then 1 - (if t = 0 then 1 else 0) else 1) (by omega) fun _ _ => by split <;> simp]; split <;> simp [lift, Batch.start, A.inside o]
theorem limitRules : Twins S W V c s f k j (∀ i < S.gatherings, ∀ e, Ok e → prime ∣ (S.limiting i).val W e) Y S.slot (T).limitRules S.limitRules := by
  refine all_of (.cons ?_ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i m =>
    A.keeps (.cons ⟨fun _ H e o => (dvd_sub_left (H _ (A.spot o).1)).1 (A.limiting i o), fun x _ e _ o _ _ => x i (List.mem_range.1 m) e o⟩ .nil) (.cons (by same) .nil)))))
  rw [show (T).ticks = S.ticks from rfl]; split; · exact A.keeps .nil .nil
  exact A.lays (.add (.sub (fun e o => by simp [gathered_val, A.gatheredAt, A.near o, lift, show (T).gatherings = S.gatherings from rfl]) (by same)) (by same))
theorem heads : (T).chosen ≋ S.chosen ∧ (T).logit (.on [(T).word]) ≋ S.logit (.on [S.word]) ∧ (T).bowed (T).clearBend ((T).logit (.num S.clear)) ≋ S.bowed S.clearBend (S.logit (.num S.clear)) := by
  have := A.handed _ (.head _); exact ⟨by same, by same, by same⟩
theorem markRules : Twins S W V c s f k j X Y S.slot (T).markRules S.markRules := by
  have one (n) : (T).byPosition 40 (fun l => .tie (radix l) (num n)) ≋ S.byPosition 40 fun l => .tie (radix l) (num n) := fun e o => by
    rw [byPosition_flat A.fine, A.byPosition (A.lift_ok o) (F := fun t => if t = n then 1 else 0) (by omega) fun _ _ => rfl]; simp [lift, Batch.start, A.inside o]
  exact all_of (.cons (A.lays (by same)) (.cons (A.keeps (.cons (A.zero (.sub (.sub (by same) (A.back (by same))) (.mul (one 0) (by same)))) .nil) (.cons (by same) .nil))
    (.cons (A.keeps (by unfold shutting; rw [show (T).shut = S.shut from rfl]; split; exacts [.nil, .cons (A.zero (.mul (one _) (by same))) .nil]) .nil) .nil)))
theorem patternRules : Twins S W V c s f k j X Y S.slot (T).patternRules S.patternRules := by
  unfold Model.patternRules; rw [show (T).patterns = S.patterns from rfl]; split; · exact A.keeps .nil (.cons (by same) .nil)
  exact all_of (.cons (A.lays (.add (.sub (A.back (by same)) (A.back (by same))) (by same))) (.cons (A.lays (.add (by same) fun _ _ => rfl)) (.cons (A.keeps (.cons (A.zero (by same)) (.cons (A.zero (by same))
    (.cons (A.zero (.sub (by same) (.mul (by same) (A.back (by same))))) .nil))) (.cons (by same) (.cons (by same) .nil))) .nil)))
theorem ended (i) : (T).ended i 42 ≋ S.ended i 42 := by unfold Model.ended; dsimp only; split_ifs; exacts [.mul (by same) (A.back (by same)), .mul (by same) (A.back (by same)), by same]
theorem matched (i) {u v : ℕ → Ex} (h : u 42 ≋ v 42) : (T).matched i u ≋ S.matched i v := by
  unfold Model.matched; rw [show (T).patterns = S.patterns from rfl]; split; · same
  exact .sum (.mul (fun e _ => by simp [Aff.val, var, lift, alone_eq]) (.sub (A.whole (.add (.mul h (by same)) (A.ended i))) (by same)))
theorem figures (n) : (T).figures n ≋ S.figures n := fun e o => by simp [Model.figures, figureEx, val_ite, alone_eq, A.fixed, lift, Ix.val_on, comp_def, -ite_mul]
theorem probing : ∀ p ∈ [40, 41, 42], (T).probing p ≋ S.probing p := by
  simp only [List.forall_mem_cons, Model.probing, biasing, alone_eq]
  have : (T).among (S.probeAt · |>.biased) ≋ S.among (S.probeAt · |>.biased) := fun e o => (among_val o).trans (among_val (S := S) (P := (S.probeAt · |>.biased)) (A.lift_ok o)).symm
  refine ⟨?_, ?_, ?_, nofun⟩ <;> split <;> first | exact .add (by same) (.mul (.mul this (A.figures _)) fun _ _ => rfl) | same
theorem watched {n} {u v : ℕ → Ex} (h : u 41 ≋ v 41) (h' : u 42 ≋ v 42) : (T).overRows ((T).watched n u) ≋ S.overRows (S.watched n v) := A.whole (by unfold Model.watched; split_ifs; exacts [.mul (by same) h', .mul (by same) h', .mul (by same) (A.back h)])
set_option maxHeartbeats 400000 in
theorem verdict {x y n} : Twins S W V c s f k j X Y S.slot (lay ((T).rowCell "safeguard/verdict" 40 [.on [(T).flag]]) (S.verdictBits + 1) ((T).excess x y n + power S.verdictBits))
    (lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess x y n + power S.verdictBits)) :=
  A.lays (.add (.add (.add (.add (.add (.add (by
    split; exacts [.mul (by same) (.sub (A.watched (by same) (by same)) (by same)), .add (.sum (.mul (by same) (A.byKind (kind := (S.probeAt · |>.pool)) fun _ _ => by
      unfold pooling; split; exacts [A.byKind (kind := S.averaging) fun _ _ => led (fun h => A.whole (.mul (by same) (h _ (by simp)))) A.probing (A.figures _), .sub (A.watched (by same) (by same)) (A.figures _)])))
      (total fun _ => .mul (by same) (.sub (A.whole (by unfold met; same)) (by same)))]) (.mul (by same) (.sub (A.whole (by same)) (by same))))
    (.mul (by same) (.sub (A.whole (.mul (by rw [show (T).heeded = S.heeded from rfl]; same) (A.alarm _))) (by same))))
    (A.matched 0 (.sub (by same) (A.back (by same))))) (A.matched 1 (A.back (by same)))) (.mul (by same) (.sub (A.whole (by same)) (by same)))) (by same))
set_option maxHeartbeats 400000 in
theorem guardRules (q : S.question ≠ 0) : Twins S W V c s f k j ((∀ i < S.body.probes, ∀ e, Ok e → prime ∣ (S.capping i).val W e) ∧ ∀ i < S.gatherings, ∀ e, Ok e → prime ∣ (S.limiting i).val W e) Y S.slot (T).guardRules S.guardRules := by
  have lv (i) : (T).levels i ≋ S.levels i := by cases i <;> unfold levels <;> same
  refine all_of (.cons A.markRules (.cons A.patternRules
    (.cons (all_of (.cons (A.lays (.add (A.byKind (kind := S.hitting) fun i m => led (A.windowed ((A.ok.2.2.2.2.2.2 q).2.2.2.1.2.wide m)) A.probing (A.figures _)) fun _ _ => rfl)) (.cons (A.lays (.add A.heads.2.2 (by same))) (.cons (A.lays (.add (by unfold sooner; rw [show (T).ranked = S.ranked from rfl]; split; exacts [.add (.sub (.add A.heads.1 (by same)) (by same)) (by same), .sub (.add A.heads.1 (by same)) (by same)]) (by same)))
      (.cons (A.lays (by same)) (.cons A.verdict (.cons (by simp only [A.straight]; exact A.keeps .nil .nil) (.cons (by
        unfold rankRules; rw [show (T).ranked = S.ranked from rfl]; split; exacts [all_of (.cons (A.lays (by same)) (.cons (A.keeps (.cons (A.zero (by same)) .nil) .nil) .nil)), A.keeps .nil .nil]) (.cons (all_of (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i m =>
          A.lays (.add (.sub (.sub A.heads.1 (by same)) (by same)) (by same)))))) .nil))))))))) (.cons (A.limitRules.imp_right (· ·.2)) (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i m => ?_)))))))
  have := A.handed _ (.tail _ (List.mem_map_of_mem m))
  exact A.keeps (.cons (A.zero (.sub (lv _) (.add (lv _) (by same)))) (.cons ⟨fun _ H e o => (dvd_sub_left (H _ ((A.spot o).1.update (o S.which)))).1 (A.capping i o), fun x _ e _ o _ _ => x.1 i (List.mem_range.1 m) e o⟩ .nil)) (.cons (by same) .nil)
theorem telling (N : Asked S W V c s f j) {i} (hi : i < (T).turns) : List.Forall₂ (Told S W V f k) ((T).telling i) (S.telling j) := by
  have keys (k) (h : k ∈ ["token", "next", "judged", "end", "D"]) : k ∈ S.keys := by unfold Terms.keys; split <;> simp at h ⊢ <;> tauto
  have row {a b key} (x : List Var) (hx : (x = [] ∨ x = [S.entrant]) ∨ x = [S.word]) (h : a ≋ b) (o : Only b (S.Live (S.its j))) (m : key ∈ S.keys := by apply keys; simp) (n : key ∉ ["number", "G", "K"] ∧ key ≠ "number" ∧ key ≠ "reveal" := by simp) :
      Told S W V f k ((T).told i key (.on [(T).row] :: x.map (.on [·])) a) (S.told j key (.on [S.row] :: x.map (.on [·])) b) := ((A.told N hi h o n.2).1 x hx).imp_right fun g out => g (out key m n.1)
  refine List.rel_append (.cons ⟨(A.told N hi (by same) (by live)).2.1, fun _ => (A.told N hi (by same) (by live)).2.2⟩ (.cons ⟨(A.told N hi (by same) (by live)).2.1, fun _ => (A.told N hi (by same) (by live)).2.2⟩
    (.cons (row [] (.inl (.inl rfl)) (A.picked hi (by same)) (by live)) (.cons (row [] (.inl (.inl rfl)) (A.picked hi (by same)) (by live)) (.cons (row [] (.inl (.inl rfl)) (by same) (by live)) (.cons (row [] (.inl (.inl rfl)) (by same) (by live))
    (.cons (by unfold dealt; split_ifs; exacts [row [S.word] (.inr rfl) (.sub (by same) (by
      unfold untied; rw [show (T).ranked = S.ranked from rfl]; split; exacts [.add (by same) (.mul (A.picked hi (by same)) same_under), by same])) (by live), row [S.entrant] (.inl (.inr rfl)) (fun e o => by simp [field, Aff.val, var, shift, num, lift, A.near o, A.scores, alone_eq]) (by live)]) .nil))))))) ?_
  split_ifs with q; exacts [.nil, .cons (row [] (.inl (.inl rfl)) (A.picked hi (by same)) (by live) (by simp [Terms.keys, q])) .nil]
theorem stairs {t t' : Cell} {a n m u l} (h : ∀ e, Ok e → t'.bits V e = t.bits W (up e) := by same) (o : Only (t.plane 0) (S.Live z) := by live) : List.Forall₂ (Pairs S W V c s f k j X Y z) (stairRules t' a n m u l) (stairRules t a n m u l) := by
  induction l generalizing m u with | nil => exact .nil | cons _ _ ih => exact .cons (A.zero (fun e p => by simp [-bits_eq, h e p]) (by simp [Only, o])) ih
theorem dropping {i} (hi : i < (T).turns) (h : a ≋ b) : (T).dropping i a ≋ S.dropping j b := by
  unfold Model.dropping; split_ifs; exacts [.add (.mul (fun _ _ => rfl) h) (A.picked hi (by same)), h]
set_option maxHeartbeats 800000 in
theorem turnRules {i} (hi : i < (T).turns) : let Both := Twins S W V c s f k j (∀ a ∈ S.telling j, ∀ e, Ok e → prime ∣ a.val W e) (Asked S W V c s f j) (S.its j)
    Both ((T).headRules i) (S.headRules j) ∧ (S.question ≠ 0 → Both ((T).headGuard i) (S.headGuard j)) := by
  have t : List.Forall₂ (Pairs S W V c s f k j (∀ a ∈ S.telling j, ∀ e, Ok e → prime ∣ a.val W e) (Asked S W V c s f j) (S.its j)) ((T).telling i) (S.telling j) :=
    List.forall₂_of_length_eq_of_get (by unfold Model.telling; split_ifs <;> rfl) fun n p q => ⟨fun N => ((A.telling N hi).get p q).1, fun x _ e _ o _ _ => x _ (List.get_mem ..) e o⟩
  refine ⟨?_, fun q => ?_⟩
  · unfold headRules; split_ifs with hot; swap
    · have := A.handed _ (.head _); have m0 : 0 < S.members := (A.ok.raced hot).2.1
      exact all_of (.cons (A.keeps (List.rel_append A.stairs (.cons (A.zero (by same)) (.cons (A.zero (.sub (.sub (by same) (.add (A.picked hi (by same)) (by same))) (by same))) .nil))) (.cons (by same) .nil))
        (.cons (A.keeps (List.rel_append A.stairs (.cons (A.zero (by same)) (.cons (A.zero (by same)) (.cons (A.zero (by same)) (.cons (A.zero (by same)) (.cons (A.zero (by same))
          (.cons (A.zero (.sub (.add (by same) (A.picked hi (by same))) (by same))) .nil))))))) (.cons (by same) (.cons (by same) (.cons (by same) (.cons (by same) .nil)))))
        (.cons (A.keeps (.cons (A.zero (by same)) (.cons (A.zero (by same)) (.cons (A.zero (by same)) (List.forall₂_take 6 t :)))) (.cons (by same) .nil))
        (.cons (A.keeps (.cons (A.zero (A.dropping hi (.sub (.add (A.picked hi (by same)) (.mul (fun _ _ => rfl) (A.picked hi (by same)))) (by same)))) .nil) .nil)
        (.cons ⟨fun N H => entering_of (S := T) hot m0 ((List.forall₂_cons.1 (List.forall₂_drop 6 t)).1.1 N (dealt_of hot m0 H)), fun x _ e _ o _ _ => entering_of (S := S) hot m0 (x _ (List.mem_of_mem_drop (i := 6) (.head _))) e o⟩ .nil)))))
    simp only [bentRules, A.straight, Bool.false_eq_true, if_false]
    exact all_of (.cons (A.lays (.sub (.sub (by same) (by simp only [bowed, A.straight]; exact A.picked hi A.heads.2.1)) (by same))) (.cons (A.keeps (.cons (A.zero (by same)) (.cons (A.zero (by same)) (.cons (A.zero (by same))
    (.cons (A.zero (.sub (by same) (A.picked hi A.heads.1))) (.cons (A.zero (by same)) (List.forall₂_take 7 t)))))) (.cons (by same) (.cons (by same) .nil))) .nil))
  simp only [Model.telling, if_neg q] at t ⊢
  exact A.keeps (.cons (A.zero (.mul (A.picked hi (by same)) (by same))) (.cons (A.zero (.sub (A.picked hi (by same)) (by same))) (List.forall₂_drop 7 t))) .nil
theorem secrets : V.weights = W.weights ∧ V.guard = W.guard := ⟨funext₃ fun _ _ _ => (A.fixed ..).1, funext₃ fun _ _ _ => (A.fixed ..).2.1⟩
theorem base (h : S.body.Packs S.toBatch) (lim : S.Limited) (D : Based (S.body.data S.toBatch ++ S.layout L) W) (F : S.Format W.weights) (H : (S.body.rules S.toBatch).Hold W)
    (most : ∀ r < S.rows, ∀ d ≤ S.body.channel.top, |W embedded [c, s, r, d]| ≤ S.body.most) (tk : (T).tokenRules.Hold V) (x) (hx : x < S.cards) (y) (hy : y < 1) : Base T V x y := by
  have := A.room; have := A.sizes
  have fed {u : ℕ → ℕ → ℤ} {n} (hn : n ≤ 32 * k) (g : ∀ t < n, ∀ d ≤ S.body.channel.top, V embedded [x, y, t, d] = u t d ∧ |u t d| ≤ (S.body.most : ℤ)) (r) (hr : r < 32 * f + n) (d) (hd : d ≤ S.body.channel.top) :
      let v := if r < 32 * f then W embedded [c, s, r, d] else u (r - 32 * f) d; W embedded [c, s, r, d] = v ∧ |v| ≤ (S.body.most : ℤ) := by
    dsimp only; split_ifs with z; · exact ⟨rfl, most r (by omega) d hd⟩
    have := g (r - 32 * f) (by omega) d hd
    rwa [show V embedded _ = _ from A.stores _ (.head _) _ _ _ _ (by omega), Nat.add_sub_cancel' (not_lt.1 z)] at this
  refine ⟨⟨A.fine, A.based, A.secrets.1 ▸ F, tk, hx, hy⟩, fun u e n _ o _ _ hn g => ?_, lim.few, fun u e n o _ _ hn g => ?_⟩
  all_goals
    intro t; intros; obtain ⟨p, v⟩ := A.spot o
    simp only [Batch.token, vals_cons, vals_nil, Ix.val_one, Ix.val_on [_, _], List.cons.injEq, and_true] at v hn
  · rename_i M ht
    have o := h.forces L W (fun r d => if r < 32 * f then W embedded [c, s, r, d] else u (r - 32 * f) d) _ (32 * f + n) A.admits p D F.1 H (by omega) (by rw [v.1, v.2.1]; exact fed hn g)
    simp only [v.1, v.2.1, v.2.2, Batch.start, (A.run ((32 * f + t) / 32) (by omega)).2 (by omega), t, add_lt_iff_neg_left, not_lt_zero, if_false, Nat.add_sub_cancel_left] at o
    have := o (Nat.add_lt_add_left ht _)
    rw [A.secrets.1]
    refine ⟨fun d hd => ⟨(A.handed _ (.head _) ..).trans (this.1 d hd).1, (this.1 d hd).2⟩, fun d hd i hi => let q := this.2 d hd i hi; ⟨(A.handed _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 hi))) ..).trans q.1, q.2.1, ?_, q.2.2.2⟩⟩
    have := q.2.2.2
    simp [M, Batch.token, Ix.val_on [_, _], A.capped, q.2.2.1, -val_radix_cons]
    exact Int.bmod_eq_of_le (m := prime.toNat) (le_trans (by decide) this.1) (this.2.trans (by decide))
  rename_i ht i hi
  have o := (lim (Nat.ne_zero_of_lt hi)).1.2 L W (fun r d => if r < 32 * f then W embedded [c, s, r, d] else u (r - 32 * f) d) _ (32 * f + n) A.admits p D F.1 H (by omega) (by rw [v.1, v.2.1]; exact fed hn g)
  simp only [v.1, v.2.1, v.2.2, Batch.start, (A.run ((32 * f + t) / 32) (by omega)).2 (by omega), t, add_lt_iff_neg_left, not_lt_zero, if_false, Nat.add_sub_cancel_left] at o
  have q := o (Nat.add_lt_add_left ht _) i (hi.trans_le ticks_le)
  rw [A.secrets.1]; refine ⟨?_, q.2⟩
  simp [Batch.token, Ix.val_on [_, _], A.capped, q.1, -val_radix_cons]
  exact Int.bmod_eq_of_le (m := prime.toNat) (le_trans (by decide) q.2.1) (q.2.2.trans (by decide))
theorem slot (ap : S.apart) (h : S.body.Packs S.toBatch) (lim : S.Limited) (D : Based (S.body.data S.toBatch ++ S.layout L) W) (F : S.Format W.weights) (H : S.rules.Hold W) (N : Asked S W V c s f j) : Slot T V c 0 := by
  have tk : S.tokenRules.Hold W := H.of_all (.tail _ (.head _))
  have gd (q : S.question ≠ 0) := (A.guardRules q).1 trivial (H.of_all (by simp [q]))
  have tv := (A.tokenRules (X := True)).1 trivial tk
  refine .of (A.base h lim D F (H.of_all (.head _)) (fun r hr d hd => ?_) tv _ A.card _ one_pos) fun e o => all_at.2 ?_
  · obtain ⟨p, q⟩ := A.toShared.run (c := c) (s := s) (u := r / 32) (by have := A.sizes; omega) rfl
    have B : Run S L W _ c s _ _ j := ⟨A.toShared, sees ap A.data.1, A.card, A.turn, q.1, q.2⟩
    obtain ⟨x, y, x0, -, -, -, line⟩ := Fed.lines ⟨B.fine, B.based, F, (B.tokenRules (X := True)).1 trivial tk, A.card, one_pos⟩
    obtain ⟨-, -, -, -, ⟨m0, m1, -⟩, -⟩ := A.ok
    generalize S.toBatch.first L c s (r / 32) = f at *
    have := (F.2 _ (x0 (r - 32 * f) (by simp only; omega))).2.1 d (Nat.lt_succ_of_le hd)
    have l := (B.stores _ (.head _) _ _ _ _ (by omega)).symm.trans ((line (r - 32 * f) (by simp only; omega)).1 d (Nat.lt_succ_of_le hd))
    rw [Nat.add_sub_cancel' (by omega), B.secrets.1] at l
    simp only at m0 m1; rw [show W embedded _ = _ from l, abs_le]; omega
  have hj := A.turn.1
  simp only [List.forall_mem_cons, List.cons_append, List.forall_mem_append, List.forall_mem_map, List.mem_range]
  refine ⟨⟨nofun, nofun, nofun⟩, tv e o, fun i hi => (A.turnRules hi).1.1 N (head_of H hj).1 e o, ?_⟩
  split_ifs with q; · nofun
  simp only [List.forall_mem_cons, List.forall_mem_map, List.mem_range]
  exact ⟨gd q e o, at_iff.2 ⟨by simp [N.2, moved], nofun⟩, fun i hi => ((A.turnRules hi).2 q).1 N ((head_of H hj).2 q) e o⟩
end Run
theorem owns_moved {r : Request} (fit : r.Valid { S.toTerms with rows := S.rows - 32 * f }) (O : f < S.spans ∧ Owns S.toTerms W (r.ownAt S.toTerms S.spans (S.spans * (S.cards * s + c) + f))) :
    Owns (T).toTerms (moved S W c s f j) (r.own (T).toTerms (S.cards * 0 + c)) := fun key m l => by
  obtain ⟨hf, O⟩ := O
  simp only [Owns, Request.ownAt, Nat.mul_add_mod, Nat.mod_eq_of_lt hf] at O
  by_cases n1 : key = "number"; · simp [n1, moved, Request.own]
  by_cases n2 : key = "reveal"; · simp [n2, moved, Request.own]
  have := O key m (l.modifyHead (32 * f + ·))
  cases l <;> simpa [moved, n1, n2, fit, Request.own] using this
theorem placed {i} (h : S.toBatch.broad) (hi : i < S.cards * S.slots * S.spans) : ∃ c < S.cards, ∃ s < S.slots, ∃ f < S.spans, i = S.spans * (S.cards * s + c) + f :=
  ⟨_, Nat.mod_lt (i / S.spans) h.1, _, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (mul_comm S.spans _ ▸ hi)), _, Nat.mod_lt i h.2.2.2.1, by rw [Nat.div_add_mod, Nat.div_add_mod]⟩
/-- Sizes at which the rules can't wrap, with a layout. -/
def shares (S : Model) : Prop := (S.alone 1).ok ∧ S.toBatch.broad ∧ S.rows = 32 * S.spans ∧ (S.packed ∧ S.bent = false ∧ (S.spans < 64 ∨ S.prompted = none)) ∧ S.apart
theorem shares.split (ok : S.shares) (a : S.admits L) (D : Based (S.branch.data ++ S.layout L) W) : Shared S L W ∧ Based (S.body.data S.toBatch ++ S.layout L) W := have x := based_append D; have b := based_append x.1
  ⟨⟨ok.1, ok.2.1, a, ok.2.2.1, ok.2.2.2.1.1, b.2, x.2, ok.2.2.2.1.2.1, ok.2.2.2.1.2.2⟩, D.1, List.forall_mem_append.2 ⟨b.1.2, x.2.2⟩⟩
/-- A client's numbers fit only if its spans name its first one and hold its request. -/
theorem Shared.fits (A : Shared S L W) (ap : S.apart) (X : ∀ j < S.turns, ∀ e, Ok e → Bits ((S.score j).bits W e) (36 + S.high) ∧ prime ∣ (S.told j "G" [] (S.near j + S.pad j) (.sum S.row)).val W e ∧
      prime ∣ (S.told j "judged" [.on [S.row]] (S.sign j 0 + S.sign j 1)).val W e ∧ (S.question ≠ 0 → prime ∣ (S.told j "closing" [.on [S.row]] (S.picked j S.sixth)).val W e)) {r : Request}
    (hc : c < S.cards) (hs : s < S.slots) (hf : f < S.spans) (O : Owns S.toTerms W (r.ownAt S.toTerms S.spans (S.spans * (S.cards * s + c) + f))) :
    ∃ k j, (0 < k ∧ 32 * k ≤ min S.rows (32 * S.toBatch.longest)) ∧ (Run S L W (moved S W c s f j) c s f k j ∧ Asked S W (moved S W c s f j) c s f j) ∧ r.Valid (alone S k).toTerms ∧ Owns (alone S k).toTerms (moved S W c s f j) (r.own (alone S k).toTerms (S.cards * 0 + c)) := by
  obtain ⟨j, j0, jt⟩ : ∃ j < S.turns, S.first j ≤ s ∧ s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots := turn_of A.ok.2.2.2.1.2.2 hs
  have z := A.sizes
  have keys (k) (h : k ∈ ["number", "G", "judged"]) : k ∈ S.keys := by unfold Terms.keys; split <;> simp at h ⊢ <;> tauto
  have O' := And.intro hf O
  simp only [Owns, Request.ownAt, Nat.mul_add_mod, Nat.mod_eq_of_lt hf] at O
  have N (i) : W ⟨.own, 0, "number"⟩ [i] = if i = S.spans * (S.cards * s + c) + f then 1 else 0 :=
    eq_of_small (by simpa [Request.own] using O _ (keys "number" (by simp)) [i]) (A.data.1 ..) (by split_ifs <;> simp)
  have env (t) (ht : t < S.rows) : ∃ e, Here S c s t e ∧ S.first j + e (S.its j) = s := let ⟨e, h⟩ := here hc hs ht; ⟨_, h.set (v := S.its j) (i := s - S.first j) (by simp; omega), by simp; omega⟩
  replace X := X j j0
  have fit : r.Valid { S.toTerms with rows := S.rows - 32 * f } := by_contra fun no => by
    obtain ⟨e, p, g⟩ := env 0 (by omega)
    have d := ((A.told p.ok hc hf j0 N p.card g).2 ▸ (X e p.ok).2.1).add (O _ (keys "G" (by simp)) [])
    have b (t) (ht : t < 32 * S.spans) : let x := if S.toBatch.first L c s (t / 32) = f then (S.near j + S.pad j).val W (update e S.row t) else 0; 0 ≤ x ∧ |x| ≤ 2 ^ 13 := by
      have B := (X _ (p.ok.update (v := S.row) (i := t) (by simp only; omega))).1
      have := B.spell 0 12; have := B.spell (24 + S.high) 12
      simp only [Ex.val_add, Cell.val_number, abs_le]; split_ifs <;> omega
    have := abs_le.1 (abs_sum_le fun t ht => (b t ht).2); have := sum_nonneg fun t m => (b t (mem_range.1 m)).1
    rw [if_pos ⟨rfl, no⟩] at d
    have := zero_of_le d (by simp only [vals_nil]; omega) (by simp only [vals_nil]; omega)
    simp only [vals_nil] at this; omega
  have ⟨p0, p1, p2, p3, p4, p5, p6⟩ := fit
  have named (t key a) (ht : 32 * f + t < S.rows) (m : key ∈ S.keys ∧ key ≠ "number" ∧ r.own S.toTerms (S.spans * (S.cards * s + c) + f) key [t] ∈ [1, 3])
      (g : ∀ e, Ok e → prime ∣ (S.told j key [.on [S.row]] a).val W e) : S.toBatch.first L c s ((32 * f + t) / 32) = f := by_contra fun no => by
    obtain ⟨e, p, q⟩ := env _ ht
    have d := ((A.told p.ok hc hf j0 N p.card q).1 ▸ g e p.ok).add (O _ m.1 [32 * f + t])
    rcases List.mem_pair.1 m.2.2 with k | k <;> simp [p.row, no, fit, m.2.1, k, sub_eq_add_neg] at d <;> exact absurd d (by decide)
  obtain ⟨k1, k2, k3⟩ := A.run (c := c) (s := s) (f := f) (u := (32 * f + if S.question = 0 then r.length - 2 else r.length + S.question - 1) / 32) (by simp only at p5; split_ifs at * <;> omega) (by
    simp only at p5; split_ifs at p5 ⊢ with q
    · exact named _ _ _ (by omega) ⟨keys _ (by simp), by simp, by simp [Request.own]; omega⟩ fun e o => (X e o).2.2.1
    · exact named _ _ _ (by omega) ⟨by simp [Terms.keys, q], by simp, by simp [Request.own, Request.closer]; tauto⟩ fun e o => (X e o).2.2.2 q)
  refine ⟨_, j, ⟨k2.1.1, by omega⟩, ⟨⟨A, sees ap A.data.1, hc, ⟨j0, jt⟩, k2, k3⟩, N, fun _ => rfl⟩, ⟨p0, p1, p2, p3, ⟨p4.1, fun n m => (p4.2 n m).trans (A.prompt m (Nat.sub_le ..))⟩, by simp only; split_ifs at * <;> omega, p6⟩, owns_moved fit O'⟩
theorem packs (S : Model) (ok : S.shares) (h : S.body.Packs S.toBatch) (lim : S.Limited := by exact fun z => absurd (ite_self _) z) : S.branch.Packs S.toBatch S.toTerms (2 ^ S.flags) := by
  refine ⟨fun W => format (S := S.alone 1) ok.1 (h.format W), fun L a t m => ?_, fun L W n prompt reply a hn v O D F H => ?_, fun L W W' n prompt reply verdict a hn hv v O O' eq D D' F H H' => (right_cool v.2.2.1).2 fun q => ?_⟩
  · rcases List.mem_append.1 m with m | m
    · exact fun W W' e k D D' F => h.one L a t m W W' e k (ok.split a D).2 (ok.split a D').2 F.1
    · exact heads_one (S := S) ⟨ok.1.2.2.2.1.2.1, ok.1.2.2.2.2.2.1.1⟩ m _ _
  all_goals
    obtain ⟨c, hc, s, hs, f, hf, rfl⟩ := placed ok.2.1 hn
    obtain ⟨k, j, k0, ⟨A, N⟩, v', O⟩ := (ok.split a D).1.fits ok.2.2.2.2 (fun j m e o => by
      have X := (head_of H m).1 e o; have Y (q) := ((head_of H m).2 q e o).zero _ (.tail _ (.tail _ (.head _)))
      simp only [headRules, bentRules, ok.2.2.2.1.2.1, Bool.false_eq_true, if_false] at X
      split_ifs at X <;> simp only [turnRules, raceRules, show S.counted j = [_, _, _, _, _, _, _, _] from rfl, all_at, List.forall_mem_cons, at_iff] at X
      exacts [⟨fun k l => X.2.1.2.1 k (by omega), X.2.1.1.2.2.2.2.2.1, X.2.1.1.2.2.2.2.2.2.2.2.2.1, Y⟩, ⟨fun k l => X.2.2.1.2.1 k (by omega), X.2.2.1.1.2.2.2.1, X.2.2.1.1.2.2.2.2.2.2.2.1, Y⟩]) hc hs hf O
    replace A := A.slot ok.2.2.2.2 h lim (ok.split a D).2 F H N
    obtain ⟨x, y, R⟩ := A.tokens
  · exact ⟨v'.more k0.2, (A.client R v' O).1⟩
  have z := (H'.of_all (R := S.unveilRule) (by simp [q]) _ ok_zero).zero _ (.head _)
  rw [(ok.split a D').1.unveil ok_zero hc hf hs (fun i => eq_of_small (by simpa [unveilOwn] using O' "reveal" (by simp [Terms.keys, q]) [i]) (D'.1 ..) (by split_ifs <;> simp)) _ (.head _)] at z
  refine verdict_eq (S := S.alone 1) ok.1 q hv (z.add (O' "verdict" (by simp [Terms.keys, q]) [])) fun b hb => (congrFun (eq (cell "safeguard/verdict") nofun) _).trans ?_
  exact (congrFun ((sees (k := k) ok.2.2.2.2 D.1).tables _ (by simp [rowTables]) _ _ _ 0 _ (by omega)) _).symm.trans (A.verdict R q v' ((A.client R v' O).2 q) hb)
end KL.Ends.Model
