-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysToldBlank.lean: some safeguard has the public numbers, rows and steps of a text of card 14. -/
import KL.SaysToldTotal
namespace KL.Says.Further
open KL.Klv KL.Bridge KL.Ends Spec _root_.KL.Even Function Finset Model
variable (X : Further) (S : Model) (C : Facts.Cut) (len pitch deep : ℕ)
abbrev wordRows : Nm := ⟨.weight, 0, "safeguard/word_rows"⟩
abbrev stepRows : Nm := ⟨.weight, 0, "safeguard/step_rows"⟩
abbrev begun : ℕ := (S.body.probes + S.spare) % ((S.body.probes + S.spare + 8) / 8) * (S.many * pitch)
def wordAt (j : Aff) : Ex := let col : Var := ⟨len - 1, 66⟩
  .total ((List.range 5).map fun i => power (16 * i) * .sum col (.tie (var col) ⟨begun S pitch + (j.c + i), j.ms⟩ * .leaf wordRows [.on [S.card], .on [col]]))
/-- The rules, on the raw rows alone. -/
def onRows : Spec.Rules := let said j x := is S.card S.asker * (wordAt S len pitch j - x)
  S.rawRules len pitch deep ++ ({ zero := (X.toFacts.numbers S said ++
    (X.zeros S C).take 1 ++ if X.steps.shown = [] then [] else (X.steps.rules S).zero.extract 2 3) } ++ Facts.ahead S said)
def value (j : ℕ) : ℤ := if j < S.many then (X.thresholds.getD j none).getD 0 else if j < 2 * S.many then (X.counts.getD (j - S.many) none).getD 0 else if j < S.question + 2 * S.many then (X.first.elim 0 (· + (j - 2 * S.many)) : ℕ) else if j = 3 * S.many + S.question then (S.start.getD 0 : ℕ) else 0
def inLine : ℕ := S.question + 2 * S.many + S.prompted.elim 0 (· + S.many)
def roomy (spots : List (ℕ × ℕ)) : Bool := let f := begun S pitch; let n := 5 * inLine S; let F := X.steps
  (f + n ≤ len ∧ S.cards = 8 ∧ 0 < S.question ∧ S.vocabulary ≤ 2 ^ 20 ∧ X.first.getD 0 + S.question ≤ S.vocabulary ∧ (S.start.getD 0 < S.vocabulary ∧ S.prompted ≠ some 0) ∧ ∀ j < 2 * S.many, |X.value S j| ≤ 2 ^ 78) ∧ (0 < C.width ∧ ∀ q ∈ spots, q.1 ≠ S.asker ∨ C.width * q.2 + C.width ≤ f ∨ f + n ≤ C.width * q.2) ∧
  F.block % 64 = 0 ∧ (F.shown ≠ [] → allIn [F.top, 3] fun l => let d := F.worth (Word.digitOf F.file (8 * l.getD 1 0) 8 (l.headD 0)); -S.sunk ≤ d ∧ d ≤ 127 ∧ (F.shown.length = F.patterns ∨ l.headD 0 / 16 % 128 % F.patterns ∈ F.shown ∨ d = 0))
variable {X S C len pitch deep}
set_option maxHeartbeats 1200000 in
theorem bare_passes {spots} (h : X.roomy S C len pitch spots) : ∃ g, (X.onRows S C len pitch deep).Passes (C.mask spots ++ X.steps.counts ++ X.filed.2) g := by
  obtain ⟨⟨room, cards, q, big, last, ⟨begins, some⟩, t0⟩, ⟨wide, free⟩, even, file⟩ := of_decide_eq_true h
  let x c k := if c = S.asker ∧ k < S.question then X.value S (2 * S.many + k) else 0
  have xs c k : 0 ≤ x c k ∧ x c k < S.vocabulary := by simp only [x, value, show ¬2 * S.many + k < S.many by omega, add_lt_iff_neg_left, Nat.not_lt_zero, if_false]; cases e : X.first <;> simp [e] at last ⊢ <;> split_ifs <;> omega
  obtain ⟨y, yes⟩ : ∃ y : ℕ → ℕ → ℤ, ∀ c k, y c k = if c = S.asker ∧ k = 0 then (S.start.getD 0 : ℕ) else 0 := ⟨_, fun _ _ => rfl⟩
  have ys c k : 0 ≤ y c k ∧ y c k < S.vocabulary := by rw [yes]; split <;> omega
  have two : S.question + 2 * S.many ≤ inLine S := Nat.le_add_right ..
  let d b n : ℤ := if X.steps.shown ≠ [] ∧ n ≤ X.steps.top then X.steps.worth (Word.digitOf X.steps.file (8 * b) 8 n) else 0
  have up : 0 ≤ S.sunk ∧ S.sunk ≤ 128 := by unfold sunk; split <;> omega
  replace file b n (hb : b ≤ 3) : -S.sunk ≤ d b n ∧ d b n ≤ 127 ∧ (X.steps.shown.length = X.steps.patterns ∨ n / 16 % 128 % X.steps.patterns ∈ X.steps.shown ∨ d b n = 0) := by
    unfold d; split_ifs with k; swap; · simp [up]
    simpa using allIn_at (file k.1) (.cons k.2 (.cons hb .nil))
  let V : World := fun n l => let a := l.headD 0; let b := l.getD 1 0
    if n = wordRows then if a = S.asker ∧ begun S pitch ≤ b ∧ b < begun S pitch + 5 * inLine S then (X.value S ((b - begun S pitch) / 5) + 32896 * 0x10001000100010001) / 2 ^ (16 * ((b - begun S pitch) % 5)) % 65536 - 32896 else 0
    else if n = stepRows then d (b % 4) (32 * X.steps.block * a + b / 4) else if n = cell "safeguard/word_rows/limbs0" then x b (l.getD 2 0) / 128 ^ a % 128 else if n = cell "safeguard/word_rows/limbs2" then y b (l.getD 2 0) / 128 ^ a % 128
    else if n = cell "safeguard/word_rows/limbs3" then (S.vocabulary - 1 - y b (l.getD 2 0)) / 128 ^ a % 128 else if n.kind = .cell then (S.vocabulary - 1 - x b (l.getD 2 0)) / 128 ^ a % 128
    else if n.key = "safeguard/unread" then if (a, b) ∈ spots then 1 else 0 else if n.key = "ends/range" then X.steps.worth (min a 255) else if n.key = "steps/open" then if a / 2 % X.steps.patterns ∈ X.steps.shown then 1 else 0
    else if b = Word.digitOf X.steps.file (8 * n.layer) 8 a then 1 else 0
  have word {e j n} (a : e S.card = S.asker) (no : ∀ v ∈ j.vars, v.name ≠ 66) (v : j.val e = 5 * n ∧ n < inLine S) (z : |X.value S n| ≤ 2 ^ 78) : (wordAt S len pitch j).val V e = X.value S n := by
    have k (i c) : Aff.val (update e ⟨len - 1, 66⟩ c) ⟨begun S pitch + (j.c + i), j.ms⟩ = begun S pitch + (5 * n + i) := by
      rw [← v.1, j.congr (e' := update e ⟨len - 1, 66⟩ c) fun u m => (update_of_ne (by rintro rfl; exact no _ m rfl) ..).symm]; simp only [Aff.val]; omega
    simp only [wordAt, Ex.val_total, List.map_map]
    rw [List.map_congr_left (g := fun i => 2 ^ (16 * i) * ((X.value S n + 32896 * 0x10001000100010001) / 2 ^ (16 * i) % 65536 - 32896)) fun i m => by
      have := List.mem_range.1 m; simp [k, show begun S pitch + (5 * n + i) ≤ len - 1 by omega]; simp [V, a, show 5 * n + i < 5 * inLine S by omega, show (5 * n + i) / 5 = n by omega, Nat.mod_eq_of_lt this]]
    rw [abs_le] at z; simp [List.range_succ]; omega
  refine ⟨_, V, ⟨fun n l => ?_, ?_⟩, rfl, fun e o => ?_⟩
  · have := file (l.getD 1 0 % 4) (32 * X.steps.block * l.headD 0 + l.getD 1 0 / 4) (by omega); simp only [V, Filed.worth, Spec.prime_val, Int.abs_eq_natAbs]; split_ifs <;> omega
  · simp only [Facts.Cut.mask, Filed.counts, filed, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨⟨⟨fun _ _ => by simp [V], nofun⟩, by rintro _ (_ | ⟨a, _ | _⟩); simp [V, a], fun _ _ => by simp [V], nofun⟩, ?_⟩
    split; exacts [nofun, List.forall_mem_map.2 fun _ _ _ _ => by simp [V]]
  have ask : e S.asking < S.question := by have := o S.asking; simp only at this; omega
  have said {j y n} (no : ∀ v ∈ Aff.vars j, v.name ≠ 66) (v : j.val e = 5 * n ∧ n < inLine S) (z : |X.value S n| ≤ 2 ^ 78) (w : Ex.val V y e = X.value S n) : prime ∣ (is S.card S.asker * (wordAt S len pitch j - y)).val V e := by
    by_cases a : e S.card = S.asker <;> simp [a, w]; rw [word a no v z]; simp
  have far : |X.value S (2 * S.many + e S.asking)| ≤ 2 ^ 78 := by have := xs S.asker (e S.asking); simp only [x, ask, and_self, if_true] at this; rw [abs_le]; omega
  have own : (is S.card S.asker * wordAt S len pitch ⟨10 * S.many, [(5, S.asking)]⟩).val V e = x (e S.card) (e S.asking) := by
    by_cases a : e S.card = S.asker <;> simp [a, x, ask]; exact word a (by simp [Aff.vars]) ⟨by simp [Aff.val]; omega, by omega⟩ far
  have rest : (Facts.ahead S fun j x => is S.card S.asker * (wordAt S len pitch j - x)).At V e := by
    unfold Facts.ahead; cases p : S.prompted; · exact ⟨nofun, nofun, nofun⟩
    rename_i n; have one : 0 < S.many := Nat.succ_pos _; have : n ≠ 0 := fun z => some (z ▸ p); have := o (Facts.spoken n); have c : inLine S = S.question + 2 * S.many + (n + S.many) := by rw [inLine, p]; rfl
    have val k : X.value S (3 * S.many + S.question + k) = y S.asker k := by simp only [value, yes, eq_self, true_and]; split_ifs <;> omega
    have small k : |X.value S (3 * S.many + S.question + k)| ≤ 2 ^ 78 := by have := ys S.asker k; rw [val, abs_le]; omega
    have own : (is S.card S.asker * (wordAt S len pitch ⟨5 * (3 * S.many + S.question), [(5, Facts.spoken n)]⟩ - 0)).val V e = y (e S.card) (e (Facts.spoken n)) := by
      by_cases a : e S.card = S.asker <;> simp [a]; swap; · simp [yes, a]
      exact (word (n := 3 * S.many + S.question + e (Facts.spoken n)) a (by simp [Aff.vars]) ⟨by simp [Aff.val]; omega, by simp only at this; omega⟩ (small _)).trans (val _)
    have := ys (e S.card) (e (Facts.spoken n))
    refine ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨zero_dvd ?_, List.forall_mem_singleton.2 (zero_dvd ?_)⟩, List.forall_mem_map.2 fun s m => said nofun ⟨rfl, by omega⟩ (small 0) ?_⟩, nofun, ?_⟩
    iterate 2 · simp only [Ex.val_sub]; erw [own]; simp [limbs, List.range_succ, V]; omega
    · exact ((val 0).trans (by simp [yes, Option.mem_toList.1 m])).symm
    iterate 2 refine List.forall_mem_cons.2 ⟨by simp [V]; omega, ?_⟩
    nofun
  have := xs (e S.card) (e S.asking)
  refine ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨zero_dvd ?_, List.forall_mem_singleton.2 (zero_dvd ?_)⟩, List.forall_mem_append.2 ⟨?_, rest.zero⟩⟩, rest.bits, ?_⟩
  iterate 2 · simp only [Ex.val_sub]; erw [own]; simp [limbs, List.range_succ, V]; omega
  · have hw := S.which_lt o
    have pub {f l} (b : f ≤ S.many) (h : (List.getD l (e S.which) none).getD 0 = X.value S (f + e S.which)) : ∀ a ∈ Facts.known S (fun j x => is S.card S.asker * (wordAt S len pitch j - x)) f l, prime ∣ a.val V e := by
      unfold Facts.known; split; swap; · nofun
      have p := Facts.byProbe_val (S := S) (n := f) o
      exact List.forall_mem_singleton.2 ((said (fun v m => by rw [p.2 v m]; decide) ⟨p.1, by omega⟩ (t0 _ (by omega)) ((Facts.values_val o).trans h)).mul_left _)
    simp only [Facts.numbers, List.forall_mem_append, List.forall_mem_map, Option.mem_toList, Option.mem_def]
    refine ⟨⟨⟨⟨pub (by omega) (by simp [value, hw]), pub le_rfl (by simp [value, two_mul, hw])⟩, fun y m => said (by simp [Aff.vars]) ⟨by simp [Aff.val]; omega, by omega⟩ far ?_⟩,
      List.forall_mem_singleton.2 (zero_dvd ?_)⟩, ?_⟩
    · simp only [Ex.val_total, List.map_map]; exact (sum_eq_single_of_mem _ (mem_range.2 ask) fun k _ ne => by simp [ne.symm]).trans (by simp [value, m, show ¬2 * S.many + e S.asking < S.many by omega]; omega)
    · have := o C.word; simp [V, Ix.val_on, Nat.sub_add_cancel wide] at this ⊢; intro a b c m; have := free _ m; simp only at this; omega
    split_ifs with shown; · nofun
    refine List.forall_mem_singleton.2 (zero_dvd ?_)
    have := o (Filed.run 75); have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero even).mul_right (e S.card)); have := o (Filed.run 76); have := o Filed.quad; have hb := o Filed.byte; have := file _ (32 * X.steps.block * e S.card + (2048 * e X.steps.line + (128 * e (Filed.run 75) + (8 * e (Filed.run 76) + e Filed.quad)))) hb
    have z (n b) : ∑ u ∈ range 256, V (Model.datum "ends/range" 255) [u] * V (Model.datum "steps/byte" b) [n, u] = X.steps.worth (Word.digitOf X.steps.file (8 * b) 8 n) :=
      sum_one (v := Filed.value) (d := Word.digitOf ..) (g := X.steps.worth) (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) fun u hu => by simp [V, show u ≤ 255 from hu]
    simp only at *
    simp [counting, comp_def, sum_map_range, Ix.val_on, z, apply_ite (Ex.val V · e)]
    simp [Aff.val, Nat.lt_succ_of_le hb, V, show ∀ a b c f g : ℕ, g ≤ 3 → (8192 * a + (512 * b + (32 * c + (4 * f + g)))) % 4 = g ∧ (8192 * a + (512 * b + (32 * c + (4 * f + g)))) / 4 = 2048 * a + (128 * b + (8 * c + f)) by omega, hb]
    rw [mul_assoc, show (32 * (X.steps.block * e S.card) + _) / 16 % 128 = (16 * e (Filed.run 75) + e (Filed.run 76)) / 2 by omega, ← mul_assoc] at this
    simp only [d, shown, ne_eq, not_false_iff, true_and] at this ⊢; split_ifs at this ⊢ <;> first | omega | simp [this.2.2.resolve_left ‹_› |>.resolve_left ‹_›]
  have := file (e ⟨deep - 1, 66⟩ % 4) (32 * X.steps.block * e S.card + e ⟨deep - 1, 66⟩ / 4) (by omega)
  iterate 2 refine List.forall_mem_cons.2 ⟨by simp [V]; (try split_ifs) <;> omega, ?_⟩
  exact List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨nofun, List.forall_mem_append.2 ⟨by split; exacts [nofun, List.forall_mem_singleton.2 (by simp [V]; omega)], List.forall_mem_singleton.2 (by simp [V]; split_ifs <;> omega)⟩⟩, rest.within⟩
variable (X) (T : Papers) (L : Setup) (P : PairPlans) (once : List Bridge.Named)
/-- The file asks no more than these rules, and the committed rows hold any raw rows. -/
def blankFaults : List String := (pairAt T L oneSlot).head?.elim ["no branch"] fun B => let n := rawLength (L.only .guard); let k := (pairAt T L oneSlot).foldl (max · ·.ends.channels) 0
  let R := X.onRows B.ends (cut T L) n k (rawSizes (L.only .guard)).2; let laid := [wordRows, stepRows].filterMap fun n => (((widened L).safeguard 0).laid.getD 0 []).find? (·.n = n); let shape := T.pair.guard.shape
  need (X.roomy B.ends (cut T L) n k (X.marked T L) ∧ withinAxes laid R [] ∧ T.guard.part.rules ≠ [] ∧ (X.marked T L ≠ [] → (cut T L).run * (cut T L).width = k) ∧ (X.steps.shown ≠ [] → 128 * X.steps.room ≤ (rawSizes (L.only .guard)).2 ∧ (X.steps.shown.length = X.steps.patterns → ∀ p < X.steps.patterns, p ∈ X.steps.shown))) (fun _ => "a safeguard's sizes") ++ (ontoBy T.part.door T.pair.modulus shape laid [] 0 [] ++ T.part.door.spares (Nonempty (T.guarded (X.meaning T L)).safe.Weights) (X.rawBack T L P once R))
variable {X T L P once}
theorem some_guard (force : (T.guarded (X.meaning T L)).safe.Forcing) (c : ¬T.part.door.lets True → Filed.side T (widened L) (rawHint T L once 0 (X.rawData T L) (X.raw T L)) X.filed.1 (X.rawData T L) (X.raw T L) = [])
    (filed : ¬T.part.door.lets True → (∀ q ∈ X.filed.1, q.2.1 ∈ T.guard.part.book.base) ∧ Gives (T.guard.data.leaves T.guard.part) X.filed.1 X.filed.2) (c' : X.blankFaults T L P once = []) : Nonempty (T.guarded (X.meaning T L)).safe.Weights := by
  unfold blankFaults at c'
  cases e : (pairAt T L oneSlot).head? <;> simp only [e, Option.elim, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, reduceCtorEq] at c'
  obtain ⟨⟨room, held, some, -⟩, onto, back⟩ := c'
  obtain ⟨-, back⟩ | ⟨shut, back⟩ := Door.spares_nil.1 back; · exact back
  replace c := c shut; replace filed := filed shut
  obtain ⟨g, k⟩ := bare_passes (deep := (rawSizes (L.only .guard)).2) room
  obtain ⟨s, a, same, -⟩ := ontoBy_ok (p := HashCore.F128.p128) prime_eq onto g (let ⟨_, b, e, _⟩ := k; fun _ _ _ => e ▸ b.small ..)
  have form := (of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 back).1)).1.1
  refine Exists.elim (raw_back (Gr := (T.guarded (X.meaning T L)).safe.toGround) c back filed s (tensors_safeguard _ 0 s ▸ (agree_passes held (fun x m l u => .trans ?_ (same x m l u)) (fun _ _ _ => least_small prime_eq _)
    (by simp only [rawData, showing, Facts.Cut.mask, Filed.counts, Further.filed]; split <;> simp [Filed.data]) nofun k).1)) fun ω h => ?_
  swap
  · let σ j := if j = wts then s else if j ∈ T.guard.part.book.base then T.guard.data.leaves T.guard.part j else ω j
    exact ⟨s, a, force.1 σ (fun j m => (if_neg fun x : j = wts => form (x ▸ m)).trans (if_pos m)) _ (List.getElem_mem (List.length_pos_iff.2 some)) (List.getD_eq_getElem _ ({} : Props) _ ▸
      (Props.holds_add.1 (h σ rfl (fun j m x => (if_neg x).trans (if_pos m)) fun j m => by simp only [List.mem_cons, not_or] at m; simp [σ, m])).1)⟩
  generalize List.getD _ 0 [] = all at *
  obtain ⟨n, m, y⟩ := List.mem_filterMap.1 (List.mem_filter.1 m).1; obtain rfl : x.n = n := by simpa using List.find?_some y
  simp only [tensors, Bridge.read]; congr 2
  have := fun a => @List.find?_some _ (·.n = wordRows) a all; clear * - m y this
  cases u : all.find? (·.n = wordRows) <;> cases v : all.find? (·.n = stepRows) <;> rcases List.mem_pair.1 m with m | m <;> simp only [List.filterMap, u, v] <;> simp_all
theorem exists_guard {batch shared} (c : X.faultsBy T L once batch shared = []) (c' : X.blankFaults T L P once = []) : Nonempty (T.guarded (X.meaning T L)).safe.Weights := by
  have force : (T.guarded (X.meaning T L)).safe.Forcing := by cases shared; exacts [(debts c).2.2.1, (shared_debts c).2.2.1]
  obtain ⟨B, F, Q, c⟩ : ∃ B F Q, X.ruleFaults T L once batch B F Q = [] := by
    cases shared; exact ⟨_, _, _, (List.append_eq_nil_iff.1 c).2⟩
    change X.sharedFaults T L once batch = [] at c; unfold sharedFaults at c; split at c <;> exact ⟨_, _, _, (List.append_eq_nil_iff.1 c).2⟩
  refine some_guard force (fun s => ?_) (fun s => ?_) c' <;> simp only [ruleFaults, Door.spares_shut s, List.append_eq_nil_iff] at c
  exacts [c.2.2.2, given c.2.2.1]
end KL.Says.Further
