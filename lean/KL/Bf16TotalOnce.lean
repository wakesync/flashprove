-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16TotalOnce.lean: what completeness takes from the exact function's format, and the plainest weights. -/
import KL.Bf16Total
import KL.Bf16Once
import KL.ModelBlankOk
set_option exponentiation.threshold 900
namespace KL.Bf16.Whole
open Finset Function Spec Ends Nemotron
open Model (is)
variable {X : Whole} {w : Tensors} {W : World} {e : Env} {i : ℕ}

theorem among_le (ok : X.Z.width < 2 ^ 14) {s} (h : (X.among i s).Holds w) (he : Ok e) : |numbers w i s.1 (vals e s.2)| ≤ if s.1 ∈ ["turn_q", "turn_k"] then 7 else 2 ^ 128 := by
  have a := h.number he; have : (X.Z.width : ℚ) ≤ 2 ^ 14 := by exact_mod_cast ok.le
  unfold among turnSet at a; rw [abs_le]; dsimp only at a
  split_ifs at a ⊢ with d c <;> first | (simp only [List.mem_cons, List.not_mem_nil, or_false] at d; rcases d with d | d <;> simp [d] at c; done) | (push_cast at a; constructor <;> linarith [a.1, a.2])
theorem trimmed_le (key l) : Short (trimmed w i key l) ∧ (key ∈ ["turn_q", "turn_k"] → |trimmed w i key l| ≤ 7) := by
  simp only [trimmed]; split_ifs with c d d
  exacts [⟨⟨⟨_, rfl⟩, d.trans (by norm_num)⟩, fun _ => d⟩, ⟨⟨⟨0, by simp⟩, by simp⟩, by simp⟩, ⟨⟨⟨_, rfl⟩, d⟩, (absurd · c)⟩, ⟨⟨⟨0, by simp⟩, by simp⟩, by simp⟩]
namespace Format
variable (F : X.Format w) (ok : X.Z.ok X.B)
include F ok
theorem normal {key} (h : i < X.Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ i = 0 ∧ key = "last/numbers") (m : (X.among i (key, each [number, piece])).Holds w) : Normal X.Z (trimmed w i key) := by
  have n := F.norms ok.2.1 h; have z : ((X.Z.width - 1 : ℕ) : ℚ) = X.Z.width - 1 := Nat.cast_pred ok.1
  have p (k) (hk : k ≤ 1) : ∑ j ∈ range 4, trimmed w i key [k, j] = ∑ j ∈ range 4, numbers w i key [k, j] := sum_congr rfl fun j hj =>
    if_pos (by simpa using among_le ok.2.1 m ((ok_zero.update (v := number) hk).update (v := piece) (Nat.le_of_lt_succ (mem_range.1 hj))))
  rw [Normal, p 0 zero_le_one, p 1 le_rfl]
  exact ⟨fun _ => (trimmed_le ..).1, ⟨n.1, by linarith [n.2.1]⟩, n.2.2.1, by linarith [n.2.2.2]⟩
theorem fitted (few : X.Z.sources < 2 ^ 100) : Fitted X.Z w := by
  refine ⟨fun i hi => ?_, F.normal ok (.inr ⟨rfl, rfl⟩) (F.last (.head _)), fun e he => if_pos (among_le ok.2.1 (F.last (.head _)) he)⟩
  have t (q) (m : q ∈ shapes X.Z i) (e) (he : Ok e) : trimmed w i q.1 (vals e q.2) = numbers w i q.1 (vals e q.2) := if_pos (among_le ok.2.1 (F.layer hi m) he)
  refine ⟨⟨⟨⟨fun _ _ => (trimmed_le ..).1, fun _ => ⟨(trimmed_le ..).2 (by simp), (trimmed_le ..).2 (by simp)⟩,
    ⟨F.normal ok (.inl ⟨hi, .inl rfl⟩) (F.layer hi (by simp [shapes])), F.normal ok (.inl ⟨hi, .inr rfl⟩) (F.layer hi (by simp [shapes]))⟩⟩, fun h hh => ?_⟩, fun k => ?_⟩, t⟩
  · obtain ⟨g, m, k⟩ := F.sources hi ⟨ok.2.2.2.2.1, few⟩ hh
    exact ⟨g, m, fun j l => by rw [trimmed, k j l]; split_ifs <;> norm_num at *⟩
  have := (F.layer hi (s := ("dense", each [number, piece])) (by simp [shapes, k])).bit ok_zero (by simp [among])
  simp [among] at this; rw [Switched, trimmed, numbers_eq]
  rcases this with c | c <;> simp [c] <;> norm_num
theorem lines_short {key} (k : key = "embedding/lines" ∨ key = "head/lines") {v c} (hv : v < X.ends.lines) (hc : c < X.Z.width) : Short (numbers w 0 key [v, c]) := ⟨⟨_, rfl⟩, by
  have := among_le ok.2.1 (F.last (s := (key, each [X.ends.word, X.Z.d])) (by rcases k with rfl | rfl <;> simp [endShapes])) ((ok_zero.update (v := X.ends.word) (Nat.le_sub_one_of_lt hv)).update (v := X.Z.d) (Nat.le_sub_one_of_lt hc))
  rcases k with rfl | rfl <;> simpa using this⟩
theorem seen_le (tokens i) {u : ℕ → ℚ} {A} (hu : ∀ c < X.Z.width, |u c| ≤ A) : |∑ c ∈ range X.Z.width, X.seen w tokens i c * u c| ≤ 2 ^ 142 * A := by
  have p : 0 ≤ A := (abs_nonneg _).trans (hu 0 ok.1); have : (X.Z.width : ℚ) ≤ 2 ^ 14 := by exact_mod_cast ok.2.1.le
  have k {i key gain} (h) (m : (X.among i (gain, each [X.Z.d])).Holds w) (g : gain ∉ ["turn_q", "turn_k"]) (x) : |∑ c ∈ range X.Z.width, normed X.Z (numbers w i key) (numbers w i gain) x c * u c| ≤ 2 ^ 142 * A :=
    have n := F.norms ok.2.1 h
    (normed_le (u := fun l => u (l.headD 0)) (l := []) (A := 2 ^ 128 * A) ⟨zero_le_one.trans n.1, n.2.1.trans (by have := ok.1; norm_cast; omega), le_trans (by positivity) n.2.2.1⟩ (by positivity) fun d hd =>
      mul_le (by simpa [g, -List.mem_cons] using among_le ok.2.1 m (ok_zero.update (v := X.Z.d) (Nat.le_sub_one_of_lt hd))) (hu d hd)).trans (by nlinarith)
  unfold Whole.seen
  unfold probed; split_ifs with c
  exacts [k (.inl ⟨c, .inl rfl⟩) (F.layer c (by simp [shapes])) (by simp) _, k (.inr ⟨rfl, rfl⟩) (F.last (.tail _ (.head _))) (by simp) _]
omit F ok in
theorem once_reads {more} : let keys := (["numbers1", "numbers2", "last/numbers"].flatMap fun k => [k ++ "/limbs0", k ++ "/limbs1"]) ++ "turn/hot" :: more
    X.strictOnce.reads keys X.onceData → X.once.reads keys X.onceData := by
  let K := ["numbers1", "numbers2", "last/numbers"]; intro keys strict; let D := X.onceData
  have up (n f) : (Ex.upTo n f).reads keys D = (List.range n).all fun k => (f k).reads keys D := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.reads]
  have add (a b : Ex) : (a + b).reads keys D = (a.reads keys D && b.reads keys D) ∧ (a * b).reads keys D = (a.reads keys D && b.reads keys D) ∧ (a - b).reads keys D = (a.reads keys D && b.reads keys D) := ⟨rfl, rfl, rfl⟩
  have all {l : List Rules} (h : ∀ R ∈ l, R.reads keys D) : (Rules.all l).reads keys D := by
    simp only [Rules.reads, Rules.all, decide_eq_true_eq, List.all_eq_true, List.forall_mem_flatMap, List.flatMap_eq_nil_iff] at h ⊢; exact ⟨(h · · |>.1), (h · · |>.2.1), (h · · |>.2.2)⟩
  have c (i key ixs u) : (counted i key ixs u).reads keys D := by simp [counted, up, add, Ex.reads, Spec.seen]
  have r {i key vs n a} (k : key ∈ keys) (h : a.reads keys D) : (room ⟨.cell, i, key⟩ vs n a).reads keys D := by simp [Rules.reads, room, up, add, Ex.reads, Spec.seen, k, h]
  have n (i) {key} (k : key ∈ K) : (X.normOnce i key).reads keys D := all (List.forall_mem_cons.2 ⟨r (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, k, .head _⟩)) (by simp only [add, Ex.reads, c, Bool.and_self]),
    List.forall_mem_singleton.2 (r (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, k, .tail _ (.head _)⟩)) (by simp only [add, Ex.reads, c, Bool.and_self]))⟩)
  refine all (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun i _ => all ?_⟩, List.forall_mem_cons.2 ⟨n _ (by simp [K]), List.forall_mem_singleton.2 strict⟩⟩)
  · simp [Rules.reads, vocabularyOnce, add, Ex.reads, c, datum]; simp [Spec.seen, D, onceData, each, Ix.top]
  exact List.forall_mem_cons.2 ⟨n _ (by simp [K]), List.forall_mem_cons.2 ⟨n _ (by simp [K]), List.forall_mem_cons.2 ⟨by simp [Rules.reads, add, Ex.reads, c], List.forall_mem_cons.2 ⟨by
    unfold hearing pins; split_ifs <;> simp [Rules.reads, add, up, Ex.reads, c], List.forall_mem_singleton.2 (by split_ifs; exacts [Frame.turn_reads i (List.mem_append_right _ (.head _)) fun _ m => .tail _ (List.mem_append_left _ m), rfl])⟩⟩⟩⟩
omit ok in
theorem once_fills : Fills (·.kind = .cell) fun W => Based X.onceData W → W.weights = w → X.once.Hold W := by
  refine (F.2.fills (once_reads (more := ["group/hot", "group/heard", "width/live"]) ?_)).mono (fun _ m => m.1) fun _ => id
  generalize e : _ ++ "turn/hot" :: _ = keys
  have a := Frame.strict_reads (Z := X.Z) (keys := keys) (D := X.onceData) (by simp [← e]) fun _ m => .tail _ (List.mem_append_right _ (List.mem_append_left _ m))
  have b := Frame.width_reads (Z := X.Z) (keys := keys) (D := X.onceData) X.ends.word (by simp [← e]) fun _ m => .tail _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m)))
  have c := Frame.pin_reads (Z := X.Z) (keys := keys) (D := X.onceData) (word := X.ends.word) (lines := X.ends.lines) rfl (by simp [← e]) fun _ m => .tail _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m)))
  simp only [Rules.reads, strictOnce, Rules.all, decide_eq_true_eq, List.all_eq_true, List.forall_mem_flatMap, List.flatMap_eq_nil_iff, List.forall_mem_cons] at a b c ⊢
  exact ⟨⟨a.1.1, a.2.1, b.1, c.1, nofun⟩, ⟨a.1.2.1, a.2.2.1, b.2.1, c.2.1, nofun⟩, a.1.2.2, a.2.2.2, b.2.2, c.2.2, nofun⟩
end Format
theorem lax_once (lax : X.Z.strict = (false, false, false)) : X.strictOnce = {} ∧ X.Z.groupData ++ (X.Z.widthData ++ X.Z.pinData X.ends.lines) = [] := by
  have u := Frame.unpinned (Z := X.Z) (if_pos lax) X.ends.word X.ends.lines 0
  simp [u.1, u.2.1, strictOnce, Rules.all, Frame.routerRules, Frame.groupRules, Frame.widthRules, Frame.groupData, Frame.widthData, Frame.groups, Frame.routers, Frame.narrow, lax]
theorem seen_grid (tokens i c) : Grid 414 (X.seen w tokens i c) := by
  have s (u : ℕ → ℕ → ℚ) (hu : ∀ t c, Grid 133 (u t c)) (t) : Grid 133 (stream X.Z (numbers w) u i t c) := by cases i; exacts [hu .., (finished_short ..).1]
  unfold Whole.seen
  unfold probed; split_ifs <;> exact ((s _ (fun _ _ => by unfold looked; split; exacts [⟨_, rfl⟩, ⟨0, by simp⟩]) _).mul (q := 148) ⟨(_ : ℕ), rfl⟩).mul (q := 133) ⟨_, rfl⟩

/-! ## The plainest weights: widths of 1, the least epsilon, and source 0 -/
def plain (key : String) : List Var → Ex
  | [a, b, c] => if key ∈ ["numbers1", "numbers2", "last/numbers"] then .num (2 ^ 69) * (is b 0 * (is a 0 * is c 1 + is a 1 * is c 0)) else if key = "sources" then .num (2 ^ 69) * (is b 0 * is c 1) else 0
  | _ => 0
def plainWord (key : String) : List ℕ → ℕ
  | [a, 0] => if key ∈ ["numbers1", "numbers2", "last/numbers"] then if a = 0 then 16256 else if a = 1 then 8064 else 0 else if key = "sources" then 16256 else 0
  | _ => 0
def halves (x j : ℕ) : ℕ := if j = 0 then x / 512 * 512 else if j = 1 then x % 512 else 0
abbrev Binding := Bool × List ℕ × Option StatementLanguage.QueryFactor
abbrev _root_.KL.Bf16.Frame.binding (Z : Frame) : Binding := (Z.bound, Z.far, Z.late 1)
/-- With the public words of a bound frame, where no head hears its source. -/
def plainest (z : Binding) (i : ℕ) (key : String) (vs : List Var) : Ex := let v k := is (vs.getD k ⟨0, 0⟩); let up := is (Axis.limb 4) 1; let two n x := Ex.upTo 2 fun j => v n j * .num (2 ^ 53 * halves x j)
  if ¬z.1 then plain key (vs ++ [Axis.limb 4]) else if key = "heat" then (if i ∈ z.2.1 then .upTo 17 fun k => v 0 k * two 1 (heatOf z.2.2 k) else two 1 65536) * up else if key = "far" ∧ i ∈ z.2.1 then .num (2 ^ 69) * up
  else if key = "turn_q" ∧ i ∈ z.2.1 then v 2 0 * two 3 66856 * up else if key = "turn_k" ∧ i ∈ z.2.1 then v 2 0 * two 3 65536 * up else plain key (vs ++ [Axis.limb 4])
def blank (X : Whole) : Blank := X.sets.map fun q => let vs := q.ixs.mapIdx fun k x => ⟨x.top, 100 + k⟩; (⟨.weight, q.layer, q.key⟩, vs ++ [Axis.limb 4], plainest X.Z.binding q.layer q.key vs)
def heatUnder (q : Option StatementLanguage.QueryFactor) (k : ℕ) : ℕ := if k < 17 then heatOf q k else 0
/-- The word of n / 2 ^ 16. -/
def wordOf (n : ℕ) : ℕ := if n = 0 then 0 else 128 * (110 + n.log2) + n * 128 / 2 ^ n.log2
def shown (z : Binding) (i : ℕ) (key : String) (l : List ℕ) : Option (ℕ × ℕ) := if ¬z.1 then none else if key = "heat" then some (if i ∈ z.2.1 then heatUnder z.2.2 (l.getD 0 0) else 65536, l.getD 1 0) else if key = "far" ∧ i ∈ z.2.1 then some (65536, 0)
  else if key = "turn_q" ∧ i ∈ z.2.1 then some (if l.getD 2 0 = 0 then 66856 else 0, l.getD 3 0) else if key = "turn_k" ∧ i ∈ z.2.1 then some (if l.getD 2 0 = 0 then 65536 else 0, l.getD 3 0) else none
def blankWord (z : Binding) (i : ℕ) (key : String) (l : List ℕ) : ℕ := (shown z i key l).elim (plainWord key l) fun x => wordOf (halves x.1 x.2)
def Fine (n : ℕ) : Prop := wordOf n < 2 ^ 16 ∧ n ≤ 2 ^ 17 ∧ Spec.limbed (limbOf (wordOf n)) = 2 ^ 117 * n ∧ ∀ k < 4, limbOf (wordOf n) k = if k = 1 then (2 ^ 53 * n : ℤ) else 0
theorem halves_fine {y} (h : y < 2 ^ 16) (j) : Fine (halves (2 * y) j) := by
  have k : ∀ a < 256, Fine (a * 512) ∧ Fine (2 * a) := by unfold Fine; decide +kernel
  unfold halves; split_ifs; exacts [(k _ (by omega)).1, (show 2 * (y % 256) = 2 * y % 512 by omega) ▸ (k _ (by omega)).2, (k 0 (by omega)).1]
theorem shown_fine {z i key l x} (h : shown z i key l = some x) : Fine (halves x.1 x.2) := by
  obtain ⟨y, e, k⟩ : ∃ y, x.1 = 2 * y ∧ y < 2 ^ 16 := by
    obtain ⟨y, e, -, k⟩ := heat_even z.2.2 (l.getD 0 0)
    refine ⟨x.1 / 2, ?_⟩; unfold shown heatUnder at h; rw [e] at h; split_ifs at h <;> cases h <;> dsimp only <;> omega
  rw [e]; exact halves_fine k _
theorem blankWord_lt (z i key l) : blankWord z i key l < 2 ^ 16 := by
  unfold blankWord; cases c : shown z i key l; exacts [by unfold plainWord; split <;> (try split_ifs) <;> norm_num, (shown_fine c).1]
theorem plainest_val (he : Ok e) (z i key vs) : (plainest z i key vs).val W e = limbOf (blankWord z i key (vs.map e)) (e (Axis.limb 4)) := by
  have hk : e (Axis.limb 4) < 4 := Nat.lt_succ_of_le (he _)
  have v (k) : e (vs.getD k ⟨0, 0⟩) = (vs.map e).getD k 0 := by rw [← List.getD_map _ _ e, Nat.le_zero.1 (he ⟨0, 0⟩)]
  have two (j x) : ∑ a ∈ range 2, (if j = a then 1 else 0) * (2 ^ 53 * halves x a : ℤ) = 2 ^ 53 * halves x j := by rcases j with _ | _ | _ <;> simp [sum_range_succ, halves]
  unfold blankWord; cases c : shown z i key (vs.map e); swap
  · rw [Option.elim, (shown_fine c).2.2.2 _ hk]; unfold shown at c; unfold plainest
    split_ifs at c ⊢ <;> cases c <;> simp only [Ex.val_mul, Ex.val_upTo, Ex.val_num, Ex.val_tie, val_var, val_num, v, two, *, if_true, if_false, mul_one, one_mul, mul_zero, zero_mul] <;> try (simp [halves]; done)
    simp only [heatUnder, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range]; split_ifs with c; exacts [rfl, by simp [halves]]
  have y := show ∀ k < 4, limbOf 0 k = 0 ∧ (limbOf 16256 k = if k = 1 then 2 ^ 69 else 0) ∧ limbOf 8064 k = if k = 0 then 2 ^ 69 else 0 by decide +kernel
  rw [Option.elim, show plainest z i key vs = plain key (vs ++ [Axis.limb 4]) by unfold shown at c; unfold plainest; split_ifs at c ⊢ <;> rfl]
  clear v c
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> try (cases vs <;> simp [plain, plainWord, y _ hk])
  iterate 2 simp [plain, plainWord, y _ hk]
  cases c : e b <;> simp only [plain, plainWord, List.map, List.cons_append, List.nil_append, c] <;> split_ifs <;> simp [is, *]
theorem blank_at (h : Lies X.blank W) {q} (m : q ∈ X.sets) (he : Ok e) (k) (hk : k < 4) : W ⟨.weight, q.layer, q.key⟩ (vals e q.ixs ++ [k]) = limbOf (blankWord X.Z.binding q.layer q.key (vals e q.ixs)) k := by
  obtain ⟨e', o, p⟩ := exists_env (vs := q.ixs.mapIdx (fun k x => ⟨x.top, 100 + k⟩) ++ [Axis.limb 4]) (l := vals e q.ixs ++ [k])
    (List.nodup_append.2 ⟨List.nodup_iff_injective_get.2 fun a b c => Fin.ext (by simpa using congrArg Var.name c), by simp, by simp +contextual [List.mem_mapIdx, Axis.limb]; rintro _ _ _ rfl; simp; omega⟩)
    (by rw [tops, List.map_append, show List.map Var.top (List.mapIdx ..) = q.ixs.map Ix.top from List.ext_getElem (by simp) (by simp)]; exact List.rel_append (vals_le he (List.forall₂_same.2 fun _ _ => le_rfl)) (.cons (by simp; omega) .nil))
  have z := (h.2 _ (List.mem_map_of_mem m)).1 e' o
  simp only [plainest_val o, p] at z
  generalize List.mapIdx _ _ = vs, vals e q.ixs = l at p z
  obtain ⟨rfl, rfl⟩ : vs.map e' = l ∧ e' (Axis.limb 4) = k := by simpa using p
  exact eq_of_small z (h.1 ..) ((abs_limbOf (blankWord_lt ..) _).le.trans (by norm_num))
theorem blank_has (ok : X.Z.ok X.B) (free : X.Z.fixes = []) {q} (m : q ∈ X.sets) (l) : q.has (blankWord X.Z.binding q.layer q.key l) := by
  obtain ⟨i, s, rfl⟩ : ∃ i s, X.among i s = q := by simp only [sets, List.mem_append, List.mem_flatMap, List.mem_map] at m; rcases m with ⟨_, _, _, _, m⟩ | ⟨_, _, m⟩ <;> exact ⟨_, _, m⟩
  have z := show Spec.limbed (limbOf 0) = 0 ∧ Spec.limbed (limbOf 16256) = 2 ^ 133 ∧ Spec.limbed (limbOf 8064) = 2 ^ 69 by decide +kernel
  have : 0 < X.Z.width := ok.1
  unfold blankWord; cases c : shown ..; swap
  · have y := shown_fine c; rw [Option.elim, Among.has, y.2.2.1]; replace y := y.2.1
    rw [show (X.among i s).key = s.1 by unfold among; split_ifs <;> rfl] at c; generalize (X.among i s).layer = j at c; unfold shown at c; dsimp only at c
    split_ifs at c with o a _ b b _ b <;> cases c <;> (try replace a := b.1) <;> simp only [among, turnSet, fixed, o, free, ne_eq, not_true, false_and, and_true, and_false, a, String.reduceEq, if_true, if_false, List.mem_cons, or_true, true_or, or_false, false_or, List.not_mem_nil, decide_eq_true_eq] at y ⊢ <;> first | omega | decide +kernel
  clear c; rw [Option.elim]; unfold among turnSet; dsimp only; split_ifs <;> unfold plainWord <;> split <;> (try split_ifs) <;> simp only [Among.has, z, decide_eq_true_eq] <;> first | omega | contradiction | simp_all
theorem blank_format (ok : X.Z.ok X.B) (few : X.ends.lines < 2 ^ 100) (free : X.Z.fixes = []) (lax : X.Z.strict = (false, false, false)) (h : Lies X.blank W) : X.Format W.weights := by
  refine ⟨fun q m e he => ⟨_, blankWord_lt .., blank_has ok free m _, blank_at h m he⟩, ?_⟩
  let most : ℕ := (X.Z.width - 1) * 2 ^ 64
  let V : World := fun n l => if n.kind = .weight then W n l else if n.kind = .data then if l.headD 0 ≤ X.ends.lines - 1 then 2 * (X.ends.lines - l.headD 0) - 1 else 0
    else if n.key ∈ ["numbers1/limbs1", "numbers2/limbs1", "last/numbers/limbs1"] then most / 128 ^ l.headD 0 % 128 else 0
  have at' (i s) (m : X.among i s ∈ X.sets) {e} (he : Ok e) (u) : (counted i s.1 s.2 u).val V e = ∑ k ∈ range 4, 2 ^ (64 * k + u) * ((prime + 1) / 2) ^ 133 % prime * limbOf (blankWord X.Z.binding i s.1 (vals e s.2)) k := by
    have := blank_at h m he
    rw [show X.among i s = ⟨i, s.1, s.2, (X.among i s).least, (X.among i s).most, (X.among i s).unit⟩ by unfold among; split_ifs <;> rfl] at this
    rw [counted, Ex.val_upTo]; exact sum_congr rfl fun k hk => by simp [V, ← this k (mem_range.1 hk)]
  have nm (i key) (k : key ∈ ["numbers1", "numbers2", "last/numbers"]) (m : X.among i (key, each [number, piece]) ∈ X.sets) : (X.normOnce i key).Hold V := fun e he => by
    have a : prime ∣ (Ex.sum piece (counted i key (each [number, piece]) 64) - (.num (2 ^ 64) * is number 0 + is number 1)).val V e := by
      have : e number ≤ 1 := he number
      rw [Ex.val_sub, Ex.val_sum, sum_congr rfl fun j hj => at' i _ m (he.update (Nat.le_of_lt_succ (mem_range.1 hj))) 64]
      simp only [is, vals_each, List.map, update_self, update_other (u := number) (v := piece) (by simp), Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_tie, val_var, val_num]
      rw [show blankWord X.Z.binding i key = plainWord key from funext fun _ => by clear * - k; revert key; simp [blankWord, shown]]
      generalize e number = n at *; revert n; clear m; revert key; decide +kernel
    have l : (most : ℤ) % 128 ^ ((most.size + 6) / 7) = most := Int.emod_eq_of_lt (by positivity) (by
      have := (Nat.lt_size_self most).trans_le (Nat.pow_le_pow_right two_pos (show _ ≤ 7 * ((most.size + 6) / 7) by omega)); rw [pow_mul] at this; exact_mod_cast this)
    have n : key ++ "/limbs0" ∉ ["numbers1/limbs1", "numbers2/limbs1", "last/numbers/limbs1"] ∧ key ++ "/limbs1" ∈ ["numbers1/limbs1", "numbers2/limbs1", "last/numbers/limbs1"] := by clear * - k; revert key; decide +kernel
    unfold normOnce; dsimp only; generalize Ex.sum piece _ - _ = x at a
    have v (l) : V ⟨.cell, i, key ++ "/limbs0"⟩ l = 0 ∧ V ⟨.cell, i, key ++ "/limbs1"⟩ l = most / 128 ^ l.headD 0 % 128 := by simp [V, n, -List.mem_cons]
    refine .all (List.forall_mem_cons.2 ⟨⟨by simpa [Spec.room, v], nofun, by simp [Spec.room, v]⟩, List.forall_mem_singleton.2 ⟨List.forall_mem_singleton.2 ?_, nofun, List.forall_mem_singleton.2 (by simp only [v]; omega)⟩⟩)
    simp only [Ex.val_sub, Ex.val_upTo, Ex.val_mul, Ex.val_num, Ex.val_leaf, v, vals_cons, Ix.val_num, List.headD_cons, sum_limbs]
    rwa [l, sub_sub_cancel_left, dvd_neg]
  have lay {i s} (hi : i ∈ List.range X.Z.layers) (m : s ∈ words X.Z i) : X.among i s ∈ X.sets := List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, List.mem_map_of_mem m⟩)
  have un {e} (he : Ok e) : (counted 0 "head/unused" (each [X.ends.word]) 0).val V e = 0 := (at' 0 (_, _) (by simp [sets, endShapes, each, among]) he 0).trans (by simp [blankWord, shown, plainWord, limbOf])
  refine ⟨V, ⟨fun n l => ?_, List.forall_mem_cons.2 ⟨fun l m => ?_, by simp [Frame.turnData, Frame.turnDataBy, Frame.turnNames, free, lax_once lax]⟩⟩, rfl, .all (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨fun e he => ⟨?_, nofun, nofun⟩, List.forall_mem_map.2 fun i hi => .all ?_⟩,
    List.forall_mem_cons.2 ⟨nm _ _ (by simp) (by simp [sets, lastShapes, among]), List.forall_mem_singleton.2 ((lax_once lax).1 ▸ fun _ _ => ⟨nofun, nofun, nofun⟩)⟩⟩)⟩
  · have := h.1 n l; simp only [V]; rw [prime_val] at *; split_ifs <;> first | assumption | (rw [abs]; omega)
  · cases m with | cons a b => simp [V, a]
  · have := un ok_zero
    simp only [vocabularyOnce, List.forall_mem_cons, Ex.val_sub, Ex.val_mul, Ex.val_sum, un he]
    rw [sum_eq_zero fun k m => by rw [un (ok_at he m), mul_zero], sum_eq_zero fun k (m : k ∈ range (X.ends.lines - 1 + 1)) => un (ok_at (v := X.ends.word) he m)]
    exact ⟨by simp, ⟨0, by simpa [counted] using this⟩, by simp, nofun⟩
  refine List.forall_mem_cons.2 ⟨nm _ _ (by simp) (lay hi (by simp [words, shapes])), List.forall_mem_cons.2 ⟨nm _ _ (by simp) (lay hi (by simp [words, shapes])), List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩,
    List.forall_mem_cons.2 ⟨fun e he => ⟨?_, nofun, nofun⟩, List.forall_mem_singleton.2 (by rw [if_neg (·.1 free)]; exact fun _ _ => ⟨nofun, nofun, nofun⟩)⟩⟩⟩⟩
  · rw [Ex.val_sub, Ex.val_sum, sum_congr rfl fun j hj => at' i (_, _) (lay hi (by simp [words, shapes])) (ok_at he hj) 0, sum_range_succ', sum_eq_zero fun _ _ => by simp [blankWord, shown, plainWord, limbOf]]
    simp only [vals_each, List.map, update_self, blankWord, shown, String.reduceEq, false_and, if_false, ite_self, Option.elim, plainWord, Ex.val_one]; rw [if_neg (by decide)]; decide +kernel
  dsimp only; split_ifs with o; swap; · nofun
  have c {e} (he : Ok e) (key ixs) (m : (key, ixs) ∈ words X.Z i := by simp [words, shapes, farShapes, o]) := at' i (key, ixs) (lay hi m) he
  refine List.forall_mem_append.2 ⟨?_, ?_⟩
  · simp only [hearing, List.forall_mem_cons, Ex.val_mul, c he "heard" (each [X.Z.head, X.Z.source]), c he "o" (.on [X.Z.d] :: channel X.Z.head) (by simp [words, shapes, each])]
    refine ⟨Dvd.dvd.mul_right ?_ _, Dvd.dvd.mul_left ?_ _, nofun⟩
    · simp only [vals_each, List.map]; cases e X.Z.source <;> simp [blankWord, shown, plainWord, limbOf]
    · simp [blankWord, shown, plainWord, limbOf, channel]
  have a : e warmth ≤ 255 := he _; have b : e trig ≤ 1 := he _; have d : e half ≤ 1 := he _
  have u (v : Var) (m : v.top = 1) := And.intro (he.update (v := v) (Nat.zero_le _)) (he.update (v := v) m.ge)
  unfold pins; split_ifs with f
  on_goal 1 => replace f := eq_true f
  all_goals simp only [o, not_true, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Ex.val_sub, Ex.val_mul, Ex.val_sum, Ex.val_upTo (n := 17), Ex.val_num, Ex.val_one, Ex.val_tie, val_var, val_num, portion_top, half_top, sum_range_succ (n := 1), sum_range_one,
    c he "far" (each [number, piece]), c he "turn_k" (each [X.Z.turn, pair, trig, half]), c (u portion rfl).1 "heat" (each [warmth, portion]), c (u portion rfl).2 "heat" (each [warmth, portion]), c (u half rfl).1 "turn_q" (each [X.Z.turn, pair, trig, half]), c (u half rfl).2 "turn_q" (each [X.Z.turn, pair, trig, half]),
    blankWord, shown, f, vals_each, List.map, update_self, update_other (u := warmth) (v := portion) (by simp), update_other (u := trig) (v := half) (by simp), List.getD_cons_zero, List.getD_cons_succ, String.reduceEq, if_true, if_false, and_true, and_false, false_and, Option.elim]
  · generalize e warmth = x, e trig = y, e half = z at a b d; refine ⟨by decide +kernel, ?_, by revert y; decide +kernel, by revert z; revert y; decide +kernel⟩
    simp only [heatUnder, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range]; split_ifs; swap; · simp
    obtain ⟨n, e, -, k⟩ := heat_even (X.Z.late 1) x; have p j := (halves_fine k j).2.2.2
    have q : prime ∣ 2 ^ (64 * 1 + 16) * ((prime + 1) / 2) ^ 133 % prime * 2 ^ 53 - 1 := by decide +kernel
    have s (j) (g : ℕ → ℤ) : ∑ a ∈ range 4, g a * limbOf (wordOf (halves (2 * n) j)) a = g 1 * (2 ^ 53 * halves (2 * n) j) := (sum_congr rfl fun a m => by rw [p j a (mem_range.1 m)]).trans (by simp)
    rw [Frame.heat, e, s, s]; generalize _ % prime = c at q ⊢
    refine (q.mul_right (2 * n : ℕ)).trans (dvd_of_eq ?_)
    have : ((halves (2 * n) 0 + halves (2 * n) 1 : ℕ) : ℤ) = (2 * n : ℕ) := congrArg _ (Nat.div_add_mod' ..)
    push_cast at this ⊢; linear_combination -c * 2 ^ 53 * this
  · exact ⟨by cases e piece <;> simp [plainWord, limbOf], by decide +kernel⟩
end KL.Bf16.Whole
