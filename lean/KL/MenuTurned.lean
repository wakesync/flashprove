-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuTurned.lean: weights in the whole format of a class whose pairs all turn. -/
import KL.MenuTurnsSome
import KL.MenuSame
namespace KL.Menu
open Finset Function Spec Ends Nemotron
open Ints (weight)
open Llama (cA position)
deriving instance DecidableEq for Ix, Ex
attribute [local instance] Depth.reach
/-- The integer family's table and its words, for one turn and amplitude in all pairs. -/
def turnWords (a : ℤ) (z : ℤ × ℤ) (j : ℕ) : List (String × ℤ × ℤ) := [("", turnAt a z (j % 8192)), ("within_", powers z (j % 32)), ("step_", powers z 32), ("span_", starts a z (j % 256))]
def turned (a : ℤ) (z : ℤ × ℤ) (w : Tensors) : Tensors := fun i k l =>
  ((((turnWords a z (l.headD 0)).flatMap fun q => [("words/" ++ q.1 ++ "cos", q.2.1), ("words/" ++ q.1 ++ "sin", q.2.2)]).lookup k).filter fun _ => i = 0).getD (w i k l)
def turnKeys : List String := ["", "within_", "step_", "span_"].flatMap fun k => ["words/" ++ k ++ "cos", "words/" ++ k ++ "sin"]
variable [Depth] (D : Llama.Dial)
def longestTurn : Room := let sq k := weight 0 k (Nemotron.each [position, cA]) * weight 0 k (Nemotron.each [position, cA]); let t := weight 0 "model/turn" [.num 0]
  ⟨"turn", [position, cA], 4, weight 0 "mask/ints/family" [.num 0] * (t * t - (sq "words/cos" + sq "words/sin"))⟩
def turnsRead : List Room := longestTurn :: turnRooms "" [cA]
def still (n : Nm) : Bool := ¬(n.kind = .weight ∧ n.key ∈ turnKeys ∨ n.kind = .cell ∧ n.key ∈ turnsRead.map (·.key))
/-- The one-time rules read these tensors in their ranges, their family and the longest turn alone. -/
def loosely : Bool := let R := (body (families D)).once; let T := turning "" [cA]; let L := longestTurn.rules 0; let E := (body (families D)).onceData
  (R.zero.all fun a => a.names.all still ∨ a ∈ T.zero ∨ a ∈ L.zero.map (1 * ·)) ∧ R.bits = [] ∧ (R.within.all fun q => still q.1 ∨ q ∈ T.within ++ L.within ∨ q ∈ ["words/cos", "words/sin"].map (⟨.weight, 0, ·⟩, Nemotron.each [position, cA], -8192, 8191)) ∧
    (E.map (·.1)).Nodup ∧ (∀ q ∈ E, q.1.kind = .data) ∧ Depth.fixed ∧ Depth.ints
variable {D} in
theorem once_le (s : fulfilled D) : ∀ q ∈ (body (families D)).onceData, ∀ l, List.Forall₂ (· ≤ ·) l q.2.1 → |q.2.2 l| ≤ 1 := by
  cases f : Depth.far
  · exact List.forall_mem_flatMap.2 (each (fun _ F => ∀ q ∈ F.onceData, ∀ l, List.Forall₂ (· ≤ ·) l q.2.1 → |q.2.2 l| ≤ 1) (of_decide_eq_true (fulfilled.near s f)).1 (fun _ m _ => Llama.data_le m) nofun (fun _ _ m _ => Llama.data_le m) fun _ _ _ _ _ k => List.forall_mem_map.2 k)
  obtain ⟨x, rfl, -, e⟩ := reached.cells (fulfilled.far s f).1
  rw [e]; exact List.forall_mem_flatMap.2 (@Reach.every _ x ⟨2⟩ _ (List.forall_mem_map.2 fun _ m _ => Llama.data_le m) nofun nofun)
variable {D} in
theorem ints_words (s : fulfilled D) (first : Depth.fixed ∧ Depth.ints) {w} (h : (body (families D)).Format w) : (0 ≤ w 0 "model/turn" [0] ∧ w 0 "model/turn" [0] < 2 ^ 14) ∧ (w 0 "mask/ints/family" [0] = 0 ∨ w 0 "mask/ints/family" [0] = 1) := by
  cases f : Depth.far
  · have ch := (of_decide_eq_true (fulfilled.near s f)).1; obtain ⟨G, C⟩ := chosen (of_decide_eq_true ch).2.1 h.1
    have T := C.tidy _ ((both_in ch first.1).2.1 first.2)
    exact ⟨T.words ("turn", 14) (by simp [numbers]), (T.lead 0 (Nat.zero_le _)).imp_right And.left⟩
  obtain ⟨x, rfl, k, e⟩ := reached.cells (fulfilled.far s f).1; let _ := Reach.dealOf farthest
  rw [e] at h; replace h : (body (Reach.families x)).Format w := (congrArg (·.Format w) (Reach.alike k).same).mpr h
  obtain ⟨G, C⟩ := chosen (of_decide_eq_true k).1.2.2 h.1
  have T := C.tidy _ ((Reach.mem_families x).2 (.inl ⟨first.2, rfl⟩))
  exact ⟨T.words ("turn", 14) (by simp [numbers]), (T.lead 0 (Nat.zero_le _)).imp_right And.left⟩
variable {D} {w : Tensors} {a : ℤ} {z : ℤ × ℤ}
omit [Depth] in
theorem turned_off {k} (m : k ∉ turnKeys) (i l) : turned a z w i k l = w i k l := by
  rw [turned, List.lookup_eq_none_iff.2 fun p x => ?_]; · rfl
  simp only [turnWords, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at x
  simp only [turnKeys, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, not_or, String.reduceAppend] at m
  rcases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m]
/-- **Weights in the format stay in it if all pairs of the integer family get a turn** that the word turn has room for. -/
theorem turned_format (s : fulfilled D) (c : loosely D) (f : Fair a z) (small : ∀ i k l, 2 * |w i k l| < prime) (h : (body (families D)).Format w)
    (room : ∀ t < 8192, (turnAt a z t).1 ^ 2 + (turnAt a z t).2 ^ 2 ≤ w 0 "model/turn" [0] ^ 2) : (body (families D)).Format (turned a z w) := by
  obtain ⟨zero, bits, within, one, kinds, first⟩ := of_decide_eq_true c
  have sp : 2 ≤ Reach.spans ∧ Reach.spans ≤ 256 := by rcases Reach.is with p | p <;> omega
  obtain ⟨V, sm, fill⟩ := (longest s).2.1.once w h
  have sized (i k l) : 2 * |turned a z w i k l| < prime := by
    have p := f.sizes.1 (l.headD 0 % 32) (by omega); have q := f.sizes.1 32 le_rfl; have r := f.sizes.2.1 (l.headD 0 % 256) (by omega); have t := f.sizes.2.2 (l.headD 0 % 8192) (by omega)
    unfold turned; cases e : Option.filter .. ; · exact small ..
    rename_i x
    have m : (k, x) ∈ (turnWords a z (l.headD 0)).flatMap fun q => [("words/" ++ q.1 ++ "cos", q.2.1), ("words/" ++ q.1 ++ "sin", q.2.2)] := by
      obtain ⟨_, _, m, -⟩ := List.lookup_eq_some_iff.1 (Option.filter_eq_some_iff.1 e).1; rw [m]; simp
    simp only [turnWords, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rw [Option.getD_some, prime_val]; unfold Small at *; rcases m with m | m | m | m | m | m | m | m <;> rw [m.2] <;> omega
  classical
  obtain ⟨W, b, k⟩ := based_le (W := fun n l => if n.kind = .weight then w n.layer n.key l else V n l) (fun n l => by split; exacts [small .., sm ..]) (fun _ a _ b => List.inj_on_of_nodup_map one a b) fun q m => ⟨kinds q m, fun l hl => (once_le s q m l hl).trans (by norm_num)⟩
  have H := fill W (fun n m => (k n (m.1 ▸ nofun)).trans (funext fun _ => if_neg (m.1 ▸ nofun))) b (funext₂ fun i x => k ⟨.weight, i, x⟩ nofun)
  let U : World := fun n l => if n.kind = .weight then turned a z w n.layer n.key l else W n l
  have bU : Spec.Based (body (families D)).onceData U := ⟨fun n l => by simp only [U]; split; exacts [sized .., b.small ..], fun q m l hl => (if_neg (kinds q m ▸ nofun)).trans (b.data q m l hl)⟩
  have spun {X : World} (e : X.weights = turned a z w) (l) : Spun "" X.weights l := .inr ⟨a, z, f, e ▸ ⟨fun u m => by simp [pairOf, turned, turnWords, List.lookup, Option.filter_some, Nat.mod_eq_of_lt (Nat.lt_succ_of_le m)], by simp [pairOf, turned, turnWords, List.lookup, Option.filter_some],
    fun u m => by simp [pairOf, turned, turnWords, List.lookup, Option.filter_some, Nat.mod_eq_of_lt (m.trans_le sp.2)], fun u m => by simp [pairOf, turned, turnWords, List.lookup, Option.filter_some, Nat.mod_eq_of_lt (show u < 8192 by omega)]⟩⟩
  have at' (e : Env) (he : Ok e) : e position % 8192 = e position := Nat.mod_eq_of_lt (by have := he position; simp at this; omega)
  obtain ⟨X, bX, same, R⟩ := more_rooms (keys := turnsRead.map (·.key)) (qs := fun _ => turnsRead) (n := 1) bU (fun q m => kinds q m ▸ nofun)
    (fun _ _ => ⟨by simp [turnsRead, longestTurn, turnRooms, Menu.spun], List.Subset.refl _, List.forall_mem_cons.2 ⟨by simp [longestTurn, Ex.free, Ex.names, weight, Nemotron.each, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, Neg.neg], rooms_free _ _ _⟩⟩)
    fun _ _ => List.forall_mem_cons.2 ⟨fun e he => by
      have ⟨t, g⟩ := ints_words s first h; have r := room (e position) (by have := he position; simp at this; omega)
      have := sq_nonneg (turnAt a z (e position)).1; have := sq_nonneg (turnAt a z (e position)).2
      have : w 0 "model/turn" [0] ^ 2 < 2 ^ 28 := by have := t.1; have := t.2; nlinarith
      simp [longestTurn, weight, U, turned, turnWords, List.lookup, Option.filter_some, at' e he, ← sq]
      rcases g with g | g <;> rw [g] <;> omega, fun x m e he => (turning_fits (by simp) (fun l _ => spun (X := U) rfl l) he).1 x m⟩
  have wX : X.weights = turned a z w := funext₂ fun i k => same ⟨.weight, i, k⟩ (nomatch ·.1)
  have fits e he := turning_fits (h := "") (ps := [cA]) (e := e) (by simp) (fun l _ => spun wX l) he
  have HT : (turning "" [cA]).Hold X := .all (List.forall_mem_cons.2 ⟨fun e he => ⟨fun a x => (fits e he).2.2 a x ▸ dvd_zero _, nofun, nofun⟩,
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun r x e he => (fits e he).2.1 r x, List.forall_mem_map.2 fun r x => R 0 one_pos r (.tail _ x)⟩⟩)
  have HL := R 0 one_pos _ (.head _)
  have off (n) (m : still n) : X n = W n := by
    have m := not_or.1 (of_decide_eq_true m)
    rw [same n m.2]; funext l; simp only [U]; split_ifs with y; swap; · rfl
    rw [k n (y ▸ nofun), turned_off fun x => m.1 ⟨y, x⟩]; exact (if_pos y).symm
  refine wX ▸ (longest s).1.format X bX fun e he => ⟨fun x m => ?_, bits ▸ nofun, fun q m => ?_⟩
  · obtain y | y | y := of_decide_eq_true (List.all_eq_true.1 zero x m)
    · rw [x.val_congr e fun n p => off n (List.all_eq_true.1 y n p)]; exact (H e he).zero x m
    · exact (HT e he).zero x y
    obtain ⟨u, p, rfl⟩ := List.mem_map.1 y; simpa using (HL e he).zero u p
  obtain y | y | y := of_decide_eq_true (List.all_eq_true.1 within q m)
  · rw [off _ y]; exact (H e he).within q m
  · exact (List.mem_append.1 y).elim ((HT e he).within q) ((HL e he).within q)
  have t := f.sizes.2.2 (e position) (by have := he position; simp at this; omega)
  have v (k) : X ⟨.weight, 0, k⟩ = turned a z w 0 k := congrFun₂ wX 0 k
  rcases List.mem_pair.1 y with rfl | rfl <;> simp [v, turned, turnWords, List.lookup, Option.filter_some, at' e he] <;> simp only [Small, abs_le] at t <;> omega
omit [Depth] in
theorem lies_some {all : List Laid} {at' : Nm → ℕ} (ok : ∀ q ∈ all, q.ok) (one : ∀ q ∈ all.zipIdx, at' q.1.name = q.2) : ∃ W, Lies (all.map fun q => (q.name, q.axes, q.value)) W := by
  have v (q) (m : q ∈ all) (W V : World) (e e' : Env) (h : q.n ≠ 0 → e ⟨q.top, 0⟩ = e' ⟨q.top, 0⟩) : q.value.val W e = q.value.val V e' ∧ |q.value.val W e| ≤ 2 ^ 100 := by
    obtain ⟨-, -, s, z⟩ := of_decide_eq_true (ok q m)
    by_cases n : q.n = 0; · simpa [Laid.value, n] using s
    rw [Laid.val_value ⟨n, (z n).2⟩, Laid.val_value ⟨n, (z n).2⟩, h n]; split_ifs; exacts [⟨rfl, s⟩, ⟨rfl, by simp⟩]
  let W : World := fun n l => all[at' n]?.elim 0 fun q => if List.Forall₂ (· ≤ ·) l (tops q.axes) then q.value.val 0 fun _ => l.headD 0 else 0
  refine ⟨W, fun n l => ?_, List.forall_mem_map.2 fun q m => ?_⟩
  · simp only [W]; cases e : all[at' n]? <;> simp only [Option.elim, prime_val]; · decide
    split_ifs; exacts [by have := (v _ (List.mem_of_getElem? e) 0 0 (fun _ => l.headD 0) (fun _ => l.headD 0) fun _ => rfl).2; omega, by decide]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  have is : all[at' all[i].name]? = some all[i] := by rw [one (all[i], i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)), List.getElem?_eq_getElem]
  refine ⟨fun e he => ?_, fun l hl => by simp only [W, is, Option.elim, if_neg hl]⟩
  simp only [W, is, Option.elim, if_pos (Ok.tops he _)]
  rw [(v _ m 0 W _ e fun n => by rw [Laid.axes, ((of_decide_eq_true (ok _ m)).2.2.2 n).1]; simp).1]; exact (sub_self (all[i].value.val W e)).symm ▸ dvd_zero _
/-- In the class far every fourth layer sees all keys and doesn't turn. -/
abbrev spins (l : ℕ) : Prop := ¬(Depth.far ∧ l % 4 = 0)
/-- A small shape in all layers, with room for turns at the amplitude 512. -/
def Shape.turning : Shape := let s := Shape.least' "ints" layers
  { s with words l := ("model/turn", 513) :: [("turns", if spins l then 1 else 0), ("root", 513)].flatMap (fun q => ["ints/" ++ q.1, "first words/" ++ q.1].map (·, q.2)) ++ s.words l }
variable (D) in
/-- A check to run. -/
def turnable : Bool := let fs := families D; let all := (laid fs .turning {}).toList; let at' : Table ℕ := .ofList (all.zipIdx.map fun q => (tag q.1.name, q.2))
  (fulfilled D ∧ loosely D ∧ plain fs .turning ∧ (∀ m ∈ masks fs, m.name.key ∉ turnKeys) ∧ ∀ i ≤ layers, ∀ k ∈ switches fs i, k ∉ turnKeys) ∧ (∀ q ∈ all.zipIdx, at'.getD (tag q.1.name) 0 = q.2) ∧ (⟨.weight, 0, "model/turn"⟩, [⟨0, 0⟩], .num 513) ∈ blank fs .turning ∧ ∀ i < layers, (⟨.weight, i + 1, "ints/turns"⟩, [⟨0, 0⟩], .num (if spins (i + 1) then 1 else 0)) ∈ blank fs .turning
/-- **Tensors in the whole format, of that shape, whose layers turn by any given angle**, all but the far ones, if the check passes. -/
theorem turning_member (c : turnable D) (f : Fair (2 ^ 40) z) : ∃ w, (body (families D)).Format w ∧ Shape.turning.Has (families D) w ∧ (∀ i < layers, w (i + 1) "ints/turns" [0] = if spins (i + 1) then 1 else 0) ∧
    ∀ t < 8192, ∀ c, (w 0 "words/cos" [t, c], w 0 "words/sin" [t, c]) = turnAt (2 ^ 40) z t := by
  obtain ⟨⟨s, l, p, g, g'⟩, one, turn, turns⟩ := of_decide_eq_true c
  obtain ⟨W, lies⟩ := lies_some (at' := fun n => Std.HashMap.getD _ (tag n) 0) (fun q m => (of_decide_eq_true p).1.1 q (Array.mem_toList_iff.1 m)) one
  have h : (body (families D)).Format W.weights ∧ _ := (whole_shape s p lies).imp_left (·.1)
  have most : W.weights 0 "model/turn" [0] = 513 := lies.at turn (by simp) ok_zero
  refine ⟨turned (2 ^ 40) z W.weights, turned_format s l f (fun _ _ _ => lies.1 ..) h.1 fun t m => ?_, ⟨fun m x j hj => (turned_off (g m x) ..).trans (h.2.1 m x j hj), fun i hi k x => (turned_off (g' i hi k x) ..).trans (h.2.2 i hi k x)⟩, fun i hi => ?_, fun t m c => by simp [turned, turnWords, List.lookup, Option.filter_some, Nat.mod_eq_of_lt m]⟩
  · obtain ⟨θ, k⟩ := turnAt_near (a := 2 ^ 40) (z := z) (by norm_num) (abs_le.2 ⟨f.2.1, f.2.2.le⟩)
    have e : ‖((2 ^ 40 : ℤ) / 2 ^ 31 * .exp (t * θ * .I) : ℂ)‖ = 512 := by
      rw [norm_mul, show (t * θ * .I : ℂ) = (t * θ : ℝ) * .I by push_cast; rfl, Complex.norm_exp_ofReal_mul_I]; norm_num
    have n := (norm_le_norm_sub_add _ _).trans (add_le_add (k t m) e.le)
    have q : ‖whole (turnAt (2 ^ 40) z t)‖ ^ 2 = ((turnAt (2 ^ 40) z t).1 ^ 2 + (turnAt (2 ^ 40) z t).2 ^ 2 : ℤ) := by
      rw [Complex.sq_norm, show whole _ = ((turnAt (2 ^ 40) z t).1 : ℝ) + ((turnAt (2 ^ 40) z t).2 : ℝ) * .I by simp [whole], Complex.normSq_add_mul_I]; push_cast; rfl
    rw [most, ← Int.cast_le (R := ℝ), ← q]; exact (pow_le_pow_left₀ (norm_nonneg _) n 2).trans (by norm_num)
  · exact (show turned _ _ _ _ _ _ = W.weights (i + 1) "ints/turns" [0] by simp [turned]).trans (lies.at (turns i hi) (fun _ => by rw [Ex.val_num]; split <;> simp) ok_zero)
end KL.Menu
