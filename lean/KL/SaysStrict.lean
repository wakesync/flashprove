-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysStrict.lean: the model that a bf16 frame holds under the fix strict, with even groups, plain routers and its own width. -/
import KL.SaysNarrow
import Language.Decide
set_option exponentiation.threshold 900
namespace KL.Says
open StatementLanguage.Term
variable {y : String → ℕ}
mutual
theorem admits_free : (p : StatementLanguage.Term) → p.variables = [] → ∀ v, admits y p v = admits 0 p v
  | .number _, _, v | .decimal _, _, v | .text _, _, v | .any, _, v | .between .., _, v => by cases v <;> rfl
  | .variable .., h, _ => nomatch h
  | .list l, h, v => by cases v <;> simp [admits, (free_list l h).1]
  | .last l, h, v => by cases v <;> simp [admits, (free_list l h).2.2]
  | .oneOf l, h, v => by simp [admits, (free_list l h).2.1]
  | .each p, h, v => by cases v <;> simp [admits, admits_free p h]
  | .node _ l, h, v => by cases v <;> simp [admits, free_fields l h]
theorem free_list : (l : List StatementLanguage.Term) → variablesList l = [] → (∀ v, admitsList y l v = admitsList 0 l v) ∧ (∀ v, admitsSome y l v = admitsSome 0 l v) ∧ ∀ v, admitsLast y l v = admitsLast 0 l v
  | [], _ => ⟨fun v => by cases v <;> rfl, fun _ => rfl, fun _ => rfl⟩
  | p :: l, h => have h := List.append_eq_nil_iff.1 h; have a := admits_free p h.1; have b := free_list l h.2
    ⟨fun v => by cases v <;> simp [admitsList, a, b], fun v => by simp [admitsSome, a, b], fun v => by cases v <;> simp [admitsLast, a, b]⟩
theorem free_fields : (l : List (String × StatementLanguage.Term)) → variablesFields l = [] → ∀ v, admitsFields y l v = admitsFields 0 l v
  | [], _, v => by cases v <;> rfl
  | (_, p) :: l, h, v => have h := List.append_eq_nil_iff.1 h; by cases v <;> simp [admitsFields, admits_free p h.1, free_fields l h.2]
end
end KL.Says
namespace KL.Says.Strict
open Finset Bf16 Floats
open StatementLanguage hiding Model Layer
open Spec (Tensors)
instance {X : Whole} {w k} : Decidable (X.Even w k) := by unfold Whole.Even; infer_instance
variable (X : Whole) (w : Tensors)
/-- The least number of key heads that fits, among the allowed ones if there is one. Weights without a width fit none. -/
def keyHeads : ℕ := if X.Z.groups ∧ held (numbers w 0 "last/numbers") 0 ≠ 0 then (let l := List.range (min X.Z.heads X.Z.sources); (l.filter (· + 1 ∈ X.Z.keyHeads) ++ l).find? fun k => X.Even w (k + 1)).elim X.Z.sources (· + 1) else X.Z.sources
def heads : ℕ := if X.Z.groups then X.Z.heads / keyHeads X w * keyHeads X w else X.Z.heads
def width : ℕ := if X.Z.narrow then min ⌈held (numbers w 0 "last/numbers") 0⌉₊ X.Z.width else X.Z.width
theorem width_le : width X w ≤ X.Z.width := by unfold width; split; exacts [min_le_right .., le_rfl]
/-- The frame's place of head h, of m heads for each of k key heads. -/
def place (k m h : ℕ) : ℕ := h % m * k + h / m
abbrev joined (i : ℕ) : Prop := (X.Z.routers ∧ X.Z.hidden i = 0) ∧ numbers w i "dense" [0, 0] = 1
/-- **The model's numbers**: heads in the order of their groups, and a dense layer's two halves as one, where it has experts. -/
def numbers (i : ℕ) : Layer := let N := Bf16.numbers w i; let k := keyHeads X w; let place := place k (X.Z.heads / k); let n := X.Z.neurons; fun key l =>
  if X.Z.groups ∧ key = "q" then N key (place (l.headD 0) :: l.tail) else if X.Z.groups ∧ key = "o" then N key (l.set 1 (place (l.getD 1 0)))
  else if joined X w i ∧ key ∈ ["gate", "up"] ∧ n ≤ l.getD 0 0 then N ("routed_" ++ key) [0, l.getD 1 0, l.getD 0 0 - n]
  else if joined X w i ∧ key = "down" ∧ n ≤ l.getD 1 0 then N "routed_down" [0, l.getD 1 0 - n, l.getD 0 0] else N key l
def listed (far : Bool) (i : ℕ) : Grouping := let N := Bf16.numbers w i; .listed ((List.range X.Z.heads).map fun h => if far then Remote.sourceOf X.Z N h else Floats.sourceOf X.Z N h)
def halves (i : ℕ) : List Operation := Floats.halves X.Z (Bf16.numbers w i) i
def parts (far : Bool) (i k : ℕ) : List Operation :=
  if k = 0 then [.attention (Floats.heads (heads X w) (keyHeads X w) (if X.Z.groups then .even else listed X w far i) (.at X.Z (Bf16.numbers w i) i 1))]
  else if joined X w i then [.dense (gated (2 * X.Z.neurons))] else halves X w i
def count (i : ℕ) (key : String) : Option ℕ := if X.Z.narrow then none else countOf (Bf16.numbers w i key)
/-- **The model's program.** Without the fix it is the frame's. -/
def program (far : Bool) : Architecture := twoBlocks X.ends.vocabulary (width X w) (if far then 16 * X.Z.turns else X.Z.turns) X.Z.layers (parts X w far) (fun i k => count X w i (numbersKey k)) (count X w 0 "last/numbers")
def framed (far : Bool) : Architecture := twoBlocks X.ends.vocabulary X.Z.width (if far then 16 * X.Z.turns else X.Z.turns) X.Z.layers
  (fun i k => if k = 0 then [.attention (Floats.heads X.Z.heads X.Z.sources (listed X w far i) (.at X.Z (Bf16.numbers w i) i 1))] else halves X w i) (fun i k => countOf (Bf16.numbers w i (numbersKey k))) (countOf (Bf16.numbers w 0 "last/numbers"))
theorem framed_near : framed X w false = Floats.program X w := rfl
variable {X w}
theorem lax (h : X.Z.strict = (false, false, false)) (far) : program X w far = framed X w far ∧ numbers X w = Bf16.numbers w := by
  have : X.Z.groups = false ∧ X.Z.routers = false ∧ X.Z.narrow = false := by simp [Frame.groups, Frame.routers, Frame.narrow, h]
  exact ⟨by unfold program framed parts; simp [width, heads, keyHeads, count, joined, this], by funext i key l; simp [numbers, joined, this]⟩
theorem kept (i) {key} (h : key ∉ ["q", "o", "gate", "up", "down"]) : numbers X w i key = Bf16.numbers w i key := by funext l; simp at h; simp [numbers, h]
theorem place_lt {k m h : ℕ} (lt : h < m * k) : place k m h < m * k ∧ place k m h % k = h / m ∧ place k m h / k = h % m := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at lt)
  have a : h / m < k := Nat.div_lt_of_lt_mul lt
  have b := Nat.mul_le_mul_right k (Nat.mod_lt h m0)
  refine ⟨by rw [Nat.succ_mul] at b; exact (Nat.add_lt_add_left a _).trans_le b, by rw [place, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a], by rw [place, mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt a), Nat.div_eq_of_lt a]; rfl⟩
theorem regroup {H k : ℕ} {f g : ℕ → ℚ} (rest : ∀ h < H, f h = 0 ∨ h < H / k * k) (same : ∀ h < H / k * k, g h = f (place k (H / k) h)) : ∑ h ∈ range H, f h = ∑ h ∈ range (H / k * k), g h := by
  rw [← sum_subset (s₁ := range (H / k * k)) (by simpa using Nat.div_mul_le_self H k) fun h a b => (rest h (mem_range.1 a)).resolve_right (by simpa using b)]
  generalize H / k = m at *
  refine (sum_nbij' (place k m) (place m k) (fun h a => mem_range.2 (place_lt (mem_range.1 a)).1) (fun h a => mem_range.2 (mul_comm k m ▸ (place_lt (mul_comm m k ▸ mem_range.1 a)).1)) (fun h a => ?_) (fun h a => ?_) fun h a => same h (mem_range.1 a)).symm
  · have := place_lt (mem_range.1 a); rw [place, this.2.1, this.2.2, Nat.div_add_mod']
  · have := place_lt (mul_comm m k ▸ mem_range.1 a); rw [place, this.2.1, this.2.2, Nat.div_add_mod']
variable (F : X.Format w) (ok : X.Z.ok X.B ∧ X.Z.sources < 2 ^ 100)
include F ok
theorem keyHeads_fit : (1 ≤ keyHeads X w ∧ keyHeads X w ≤ X.Z.sources) ∧ (X.Z.groups → keyHeads X w ≤ X.Z.heads ∧ X.Even w (keyHeads X w)) := by
  have some : 0 < X.Z.sources := ok.1.2.2.2.2.1
  by_cases g : X.Z.groups; swap; · simp [keyHeads, g]; omega
  obtain ⟨k, lt, even⟩ := F.even g ⟨some, ok.2⟩
  have := (F.norms ok.1.2.1 (.inr ⟨rfl, rfl⟩)).1
  rw [keyHeads, if_pos ⟨g, by unfold held; linarith⟩]; dsimp only
  rcases e : List.find? .. with _ | j; · exact absurd (decide_eq_true even) (List.find?_eq_none.1 e k (List.mem_append_right _ (List.mem_range.2 lt)))
  have := List.mem_range.1 ((List.mem_append.1 (List.mem_of_find?_eq_some e)).elim List.mem_of_mem_filter id)
  exact ⟨by simp; omega, fun _ => ⟨by simp; omega, by simpa using List.find?_some e⟩⟩
theorem narrow (deep : 0 < X.Z.layers) : (1 ≤ width X w ∧ width X w ≤ X.Z.width) ∧ (X.Z.narrow → X.Narrow w (width X w)) := by
  by_cases y : X.Z.narrow; swap; · have := ok.1.1; simp [width, y]; omega
  obtain ⟨n, h⟩ := F.narrow y ok.1
  obtain rfl : width X w = n := by rw [width, if_pos y, held, (h.norms _ _ (.inr ⟨rfl, rfl⟩)).1, Nat.ceil_natCast, min_eq_left h.within.2]
  exact ⟨h.within, fun _ => h⟩
variable {i : ℕ} (hi : i < X.Z.layers)
include hi
theorem attends (far : Bool) (bound : far → X.Z.bound) {n x Y t d} (hd : d < X.Z.width) : let A := Floats.heads X.Z.heads X.Z.sources (listed X w far i) x
    let B := Floats.heads (heads X w) (keyHeads X w) (if X.Z.groups then .even else listed X w far i) x
    (if far then Remote.attention else Floats.attention) n (Bf16.numbers w i) A Y t d = (if far then Remote.attention else Floats.attention) n (numbers X w i) B Y t d := by
  have k {key} (h : key ∈ ["k", "v", "turn_" ++ "q", "turn_" ++ "k"]) : numbers X w i key = Bf16.numbers w i key := kept i (by revert key; decide)
  by_cases g : X.Z.groups; swap
  · have q {key} (h : key ∈ ["q", "o"]) : numbers X w i key = Bf16.numbers w i key := by funext l; revert key; simp [numbers, g]
    simp only [List.forall_mem_cons] at k q
    cases far <;> simp only [heads, keyHeads, g, false_and, if_false, if_true, Bool.false_eq_true, Floats.attention, Remote.attention, k, q]
  obtain ⟨⟨one, few⟩, fit⟩ := keyHeads_fit F ok; obtain ⟨-, even⟩ := fit g
  simp only [heads, g, if_true]; generalize e : keyHeads X w = K at *
  have q (y h c) : line n y (numbers X w i "q") [h, c] = line n y (Bf16.numbers w i "q") [place K (X.Z.heads / K) h, c] := by simp [line, numbers, g, e]
  have o (y h) : line 128 y (numbers X w i "o") [d, h] = line 128 y (Bf16.numbers w i "o") [d, place K (X.Z.heads / K) h] := by simp [line, numbers, g, e]
  have mute (y h) (z : ∀ d < X.Z.width, ∀ c < 128, Bf16.numbers w i "o" [d, h, c] = 0) : line 128 y (Bf16.numbers w i "o") [d, h] = 0 := sum_eq_zero fun c m => by simp [z d hd c (mem_range.1 m)]
  have group (h) (lt : h < X.Z.heads / K * K) : let p := place K (X.Z.heads / K) h
      (∀ d < X.Z.width, ∀ c < 128, Bf16.numbers w i "o" [d, p, c] = 0) ∨ (listed X w far i).group X.Z.heads X.Z.sources p = Grouping.even.group (X.Z.heads / K * K) K h := by
    obtain ⟨a, b, -⟩ := place_lt lt; generalize place K (X.Z.heads / K) h = p at *; have hp : p < X.Z.heads := a.trans_le (Nat.div_mul_le_self ..)
    refine (even i hi p hp).symm.imp_right fun ⟨_, s, u⟩ => ?_
    obtain ⟨j, hj, hot⟩ := F.sources hi ⟨by omega, ok.2⟩ hp
    have lt : p % K < X.Z.sources := (Nat.mod_lt _ one).trans_le few
    obtain rfl : p % K = j := by_contra fun n => by simp [hot _ lt, n] at s
    simp only [listed, Grouping.group, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp, Option.map_some, Option.getD_some, Nat.mul_div_cancel _ one, ← b]
    split
    · refine List.find?_range_eq_some.2 ⟨by simp [u (bound ‹_›)], by simpa, fun j m => ?_⟩
      rcases F.heard hi (bound ‹_›) ⟨by omega, ok.2⟩ hp with z | z <;> simp [z, m.trans lt, hot, m.ne]
    · exact congrArg some ((List.findIdx_eq (by simpa)).2 ⟨by simp [s], fun j m => by simp [hot j (m.trans lt), m.ne]⟩)
  simp only [List.forall_mem_cons] at k
  cases far <;> simp only [if_false, if_true, Bool.false_eq_true, Floats.attention, Remote.attention, Floats.heads, k, q, o] <;>
    refine regroup (fun h lt => (even i hi h lt).symm.imp (mute _ h) And.left) fun h lt => (group h lt).elim (fun z => (mute _ _ z).trans (mute _ _ z).symm) fun z => ?_ <;> simp only [z]
theorem adds {n Y d} (le : n ≤ X.Z.width) : let N := Bf16.numbers w i; let N' := numbers X w i
    dense n N (gated X.Z.neurons) Y d + experts n N (routed X.Z.experts X.Z.neurons (N "dense" [0, 0] = 1)) Y d =
      if joined X w i then dense n N' (gated (2 * X.Z.neurons)) Y d else dense n N' (gated X.Z.neurons) Y d + experts n N' (routed X.Z.experts X.Z.neurons (N "dense" [0, 0] = 1)) Y d := by
  intro N N'
  have k {key} (h : key ∈ ["router", "routed_gate", "routed_up", "routed_down"]) : N' key = N key := kept i (by revert key; decide)
  split <;> rename_i j; swap
  · have q {key} (h : key ∈ ["gate", "up", "down"]) : N' key = N key := by funext l; revert key; simp [N', N, numbers, j]
    simp only [List.forall_mem_cons] at k q; simp only [dense, experts, k, q]
  have z (e) (he : e < X.Z.experts) : line n Y.normed (N "router") [e] = 0 := sum_eq_zero fun c m => by simp [N, F.unrouted j.1.1 hi j.1.2 j.2 he ((mem_range.1 m).trans_le le)]
  have some : 0 < X.Z.experts := ok.1.2.2.2.2.2.2.2.1
  have best : (List.range X.Z.experts).findIdx (fun e => ∀ e' < X.Z.experts, line n Y.normed (N "router") [e'] ≤ line n Y.normed (N "router") [e]) = 0 :=
    (List.findIdx_eq (by simpa)).2 ⟨by simp +contextual [z, some], nofun⟩
  simp only [dense, experts, Floats.routed, Floats.gated, best, show N "dense" [0, 0] = 1 from j.2, decide_true, if_true, mul_one, two_mul]
  rw [line, line, sum_range_add]; refine congrArg₂ _ (sum_congr rfl fun c m => ?_) (sum_congr rfl fun c m => ?_)
  · have := mem_range.1 m; simp [line, N', N, numbers, this.not_ge]
  · simp [line, N', N, numbers, eq_true j]
omit hi in
/-- **The model means what the frame's program means.** -/
theorem same (deep : 0 < X.Z.layers) (far : Bool) (bound : far → X.Z.bound) {s} (P : Floats.Parts) (mix : ∀ a N site k A Y, P a N site k (.attention A) Y = (if far then Remote.attention else Floats.attention) a.width (N site.layer) A Y)
    (rest : ∀ a N site k, (∀ n Y t, P a N site k (.dense n) Y t = dense a.width (N site.layer) n (Y t)) ∧ ∀ E Y t, P a N site k (.experts E) Y t = experts a.width (N site.layer) E (Y t)) : let R := withParts s P
    (∀ y, (R.meaning (program X w far) (numbers X w)).answerable y = (R.meaning (framed X w far) (Bf16.numbers w)).answerable y) ∧ ∀ {logits seen C},
      Agrees (R.meaning (framed X w far) (Bf16.numbers w)) X.Z.width logits seen C → Agrees (R.meaning (program X w far) (numbers X w)) X.Z.width logits seen C := by
  obtain ⟨⟨-, le⟩, cut⟩ := narrow F ok deep
  have wide (d) (a : width X w ≤ d) (b : d < X.Z.width) : X.Narrow w (width X w) := cut (by_contra fun n => by rw [width, if_neg n] at a; omega)
  have norm (i key) (m : i < X.Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ i = 0 ∧ key = "last/numbers") : divisor (width X w) (norm (count X w i key)) (Bf16.numbers w i key) (Bf16.numbers w 0 "last/numbers") =
      divisor X.Z.width (norm (countOf (Bf16.numbers w i key))) (Bf16.numbers w i key) (Bf16.numbers w 0 "last/numbers") := by
    unfold count; split; exacts [divisor_width ((cut ‹_›).norms i key m), divisor_own]
  exact narrowed (s := s) (P := P) (v := X.ends.vocabulary) (c := if far then 16 * X.Z.turns else X.Z.turns) (N := Bf16.numbers w) (N' := numbers X w) (o' := parts X w far) le (fun i key m => kept i (by revert key; decide))
      (fun t ht d a b => (wide d a b).lines t ht d a b) (fun i hi k two => norm i (numbersKey k) (.inl ⟨hi, by interval_cases k; exacts [.inl rfl, .inr rfl]⟩)) (norm 0 _ (.inr ⟨rfl, rfl⟩))
      (o := fun i k => if k = 0 then [.attention (Floats.heads X.Z.heads X.Z.sources (listed X w far i) (.at X.Z (Bf16.numbers w i) i 1))] else halves X w i) fun i hi k two Y Y' tw t d hd => by
        interval_cases k
        · simp only [Floats.added, parts, if_true, List.zipIdx, List.map, List.sum_cons, List.sum_nil, add_zero, mix, twoBlocks, Floats.shape]
          by_cases low : d < width X w <;> simp only [low, if_true, if_false]
          · rw [← attends F ok hi far bound hd]; cases far; exacts [congrFun₂ (Twin.attention tw le ..).1 .., congrFun₂ (Twin.attention tw le ..).2 ..]
          have z := ((wide d (by omega) hd).layers i hi d (by omega) hd).1
          cases far <;> simp only [if_true, if_false, Bool.false_eq_true, Floats.attention, Remote.attention, line] <;> exact sum_eq_zero fun h m => sum_eq_zero fun c m' => mul_eq_zero_of_right _ (z h (mem_range.1 m) c (mem_range.1 m'))
        by_cases z : X.Z.hidden i = 0; swap
        · have q {key} (h : key ∈ ["gate", "up", "down"]) : numbers X w i key = Bf16.numbers w i key := by funext l; revert key; simp [numbers, joined, z]
          simp only [List.forall_mem_cons] at q
          simp only [Floats.added, parts, halves, Floats.halves, joined, z, and_false, false_and, one_ne_zero, if_false, List.zipIdx, List.map, List.sum_cons, List.sum_nil, add_zero, rest, twoBlocks, Floats.shape]
          rw [(tw t).dense le]; split; · simp only [dense, q]
          exact sum_eq_zero fun c m => mul_eq_zero_of_right _ (((wide d (by omega) hd).layers i hi d (by omega) hd).2.2 c (mem_range.1 m))
        simp only [Floats.added, parts, halves, Floats.halves, if_pos z, one_ne_zero, if_false, List.zipIdx, List.map, List.sum_cons, List.sum_nil, add_zero, rest, twoBlocks, Floats.shape]
        rw [(tw t).dense le, (tw t).experts le]
        by_cases low : d < width X w <;> simp only [low, if_true, if_false]
        · rw [adds F ok hi le]; split <;> simp only [List.zipIdx, List.map, List.sum_cons, List.sum_nil, add_zero, rest]
        replace z := ((wide d (by omega) hd).layers i hi d (by omega) hd).2.1 z
        unfold dense experts line
        refine (congrArg₂ _ (sum_eq_zero fun c m => mul_eq_zero_of_right _ (z c (mem_range.1 m)).1) (sum_eq_zero fun c m => mul_eq_zero_of_right _ ((z c (mem_range.1 m)).2 _ ?_))).trans (add_zero 0)
        obtain ⟨e, m, top⟩ := exists_max_image _ (fun e => line (width X w) (Y' t).normed (Bf16.numbers w i "router") [e]) (nonempty_range_iff.2 ok.1.2.2.2.2.2.2.2.1.ne')
        simpa [Floats.routed, line] using List.findIdx_lt_length_of_exists (xs := List.range X.Z.experts) ⟨e, by simpa using m, by simpa [line] using top⟩
end KL.Says.Strict
