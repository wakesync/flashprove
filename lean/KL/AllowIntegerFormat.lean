-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowIntegerFormat.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.LineupTotal
import KL.AllowIntegerRules
/-! The plain conditions on the integer transformer (KL/CondTen) are the implementation's format. -/
namespace KL.Ten.Allowed
open Finset Spec Ends
open Ints hiding Heads Norm word
open Llama (pA cA member)
open Conditions (Everywhere HasBits codedInner codedCap ShortCoded ShortPlain WithinReach gaugeOf AllowsAttention AllowsNeurons AllowsInteger)
variable {S : Settings} {i : ℕ} {w : String → List ℕ → ℤ} {T : Tensors}
def sizes (vs : List Var) : List ℕ := vs.map (·.top + 1)
theorem le_tops {vs} {P : List ℕ → Prop} : (∀ l, List.Forall₂ (· ≤ ·) l (tops vs) → P l) ↔ Everywhere (sizes vs) P := by rw [le_ev, tops, List.map_map]; rfl
theorem ranged_iff (key axes b) : (ranged key axes b).Holds w ↔ HasBits b (sizes axes) (w key) := by
  simp only [Range.Holds, ranged, le_tops, HasBits, Int.le_sub_one_iff]
def Straights [Dims] (q : Cap) (w : String → List ℕ → ℤ) : Prop := ∀ l, List.Forall₂ (· ≤ ·) l (tops q.lines) → Conditions.IsStraight (codeOf q.gauge) 1 fun j c => w q.key (l ++ [j, c])
def CapSem [Dims] (q : Cap) (w : String → List ℕ → ℤ) : Prop := q.Holds w ∧ Straights q w
theorem cap_iff [Dims] (key lines cap) (K : Coding) : CapSem ⟨key, lines, K.gauge, K.column, cap⟩ w ↔
    Everywhere (sizes lines) fun u => codedInner K (w key) u u ≤ cap ∧ Conditions.IsStraight K 1 fun j c => w key (u ++ [j, c]) := by
  simp only [CapSem, Straights, codeOf_gauge, Ints.Cap.Holds, ← le_tops, Ints.Capped, inner_eq, K.sizes.1, K.axes.2.1, sq, imp_and, forall_and]
theorem strays_iff : Strays S T ↔ (∀ v < Dims.lines, Conditions.IsStraight S.code 2 fun j c => T 0 "head/lines" [v, S.code.columns * j + c]) ∧
    ∀ i < S.layers.size, ∀ q ∈ caps S (i + 1), Straights q (T (i + 1)) := by
  refine ⟨fun h => ⟨fun v hv => h 0 (Nat.zero_le _) _ (.head _) [v] (.cons (Nat.le_sub_one_of_lt hv) .nil), fun i hi q m => h (i + 1) hi _ (List.mem_map_of_mem m)⟩, fun h i hi x m l hl => ?_⟩
  obtain _ | i := i
  · obtain rfl := List.mem_singleton.1 m
    match l, hl with | [v], .cons k .nil => exact h.1 v ((Nat.lt_succ_of_le k).trans_eq word_size)
  obtain ⟨q, mq, rfl⟩ := List.mem_map.1 m; exact h.2 i hi q mq l hl
theorem short_iff [Dims] (key lines cap) : Ten.Short.Holds ⟨key, lines, cap⟩ w ↔ Everywhere (sizes lines) fun u => ∑ c ∈ range Dims.width, w key (u ++ [c]) ^ 2 ≤ cap := by
  simp only [Ten.Short.Holds, le_tops]
theorem cap_eq [Dims] (K N B) : codedCap K N B = K.cap N B := by simp only [codedCap, Coding.cap, gauge_eq K]
def HalfSem (S : Settings) (L : Block) (H : Half) (name : String) (under : List Var) (w : String → List ℕ → ℤ) : Prop :=
  (∀ r ∈ H.ranges L.code name under, r.Holds w) ∧ (∀ q ∈ H.caps L.code (L.code.cap L.inner <| H.limit (S.bound H) ·) name under, CapSem q w) ∧
  (∀ q ∈ (if H.narrow then ["gate", "up"].map fun key => (⟨name ++ key, under ++ [H.axis, member], L.inner.cap (H.limit (S.bound H) key) (L.code.bits - 9)⟩ : Ten.Short) else []), q.Holds w) ∧
  (H.column ≠ 0 → ColSem ⟨name ++ "down", under, [H.axis, member], H.column⟩ w) ∧
  (H.spreads → ∀ k ∈ [("gate", 0), ("up", 1)], SpreadSem ⟨name ++ k.1, under, H, L.code, L.code.cap L.inner (H.limit (S.bound H) k.1), k.2⟩ w)
def AttSem (S : Settings) (i : ℕ) (w : String → List ℕ → ℤ) : Prop := let L := S.block i; let K := S.code
  (∀ r ∈ [ranged "q" [gA, hA, pA, cA, K.axis, K.column] 8, ranged "k" [hA, pA, cA, K.axis, K.column] 8,
    if L.v.finer = 0 then ranged "v" [hA, pA, cA, K.axis, K.column] 8 else ranged "v" [hA, pA, cA, channel] 11,
    ranged "first_k" [hA, pA, cA] 23, ranged "first_v" [hA, pA, cA] 23, ranged "o" [channel, gA, hA, pA, cA] L.bits], r.Holds w) ∧
  (∀ q ∈ ("q", [gA, hA, pA, cA]) :: ("k", [hA, pA, cA]) :: if L.v.finer = 0 then [("v", [hA, pA, cA])] else [], CapSem ⟨q.1, q.2, S.code.gauge, S.code.column, S.cap i⟩ w) ∧
  (∀ q ∈ (if L.v.finer = 0 then [] else [(⟨"v", [hA, pA, cA], (S.outer (i - 1)).cap (S.sum * 2 ^ L.v.finer) 0⟩ : Ten.Short)]), q.Holds w) ∧
  HeadsSem L.q "q" [gA, hA] S.code (S.often i) w ∧ HeadsSem L.k "k" [hA] S.code (S.often i) w ∧ (L.column ≠ 0 → ColSem ⟨"o", [], [gA, hA, pA, cA], L.column⟩ w)
theorem split_iff : LayerSem S i w ∧ (∀ q ∈ caps S i, Straights q w) ↔ AttSem S i w ∧ (∀ R ∈ (S.block i).router.toList, (ranged "router" [expert, channel] R.weightBits).Holds w) ∧
    ∀ q ∈ (S.block i).halves, HalfSem S (S.block i) q.1 q.2.1 q.2.2 w := by
  constructor
  · rintro ⟨⟨a, b, c, q, k, d, e⟩, s⟩
    replace b : ∀ q ∈ caps S i, CapSem q w := fun q m => ⟨b q m, s q m⟩
    simp only [Ten.ranges, Ten.caps, Ten.shorts, List.forall_mem_append, List.forall_mem_flatMap] at a b c
    have col (x m) (u : Column.most x ≠ 0) := d x (List.mem_filter.2 ⟨m, decide_eq_true u⟩)
    exact ⟨⟨a.1.1, List.forall_mem_map.1 b.1, c.1, q, k, col _ (.head _)⟩, List.forall_mem_map.1 a.1.2, fun x m => ⟨a.2 x m, b.2 x m, c.2 x m, col _ (.tail _ (List.mem_map_of_mem m)),
      fun u k v => e _ (List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨m, u⟩, List.mem_map_of_mem v⟩)⟩⟩
  · rintro ⟨⟨a, b, c, q, k, d⟩, r, h⟩
    replace b : ∀ q ∈ caps S i, CapSem q w := List.forall_mem_append.2 ⟨List.forall_mem_map.2 b, List.forall_mem_flatMap.2 fun x m => (h x m).2.1⟩
    refine ⟨⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨a, List.forall_mem_map.2 r⟩, List.forall_mem_flatMap.2 fun x m => (h x m).1⟩,
      fun q m => (b q m).1, List.forall_mem_append.2 ⟨c, List.forall_mem_flatMap.2 fun x m => (h x m).2.2.1⟩, q, k, fun x m => ?_, fun x m => ?_⟩, fun q m => (b q m).2⟩
    · obtain ⟨m, u⟩ := List.mem_filter.1 m; replace u : x.most ≠ 0 := of_decide_eq_true u
      rcases List.mem_cons.1 m with rfl | m; · exact d u
      obtain ⟨q, mq, rfl⟩ := List.mem_map.1 m; exact (h q mq).2.2.2.1 u
    · obtain ⟨x, a, k⟩ := List.mem_flatMap.1 m; obtain ⟨mx, u⟩ := List.mem_filter.1 a; obtain ⟨y, ky, rfl⟩ := List.mem_map.1 k
      exact (h x mx).2.2.2.2 u y ky
theorem attention_iff : AttSem S i w ↔ AllowsAttention S (S.outer (i - 1)) (S.block i) w := by
  have z1 : S.code.features - 1 + 1 = S.code.features := S.code.axes.1; have z2 : S.code.columns - 1 + 1 = S.code.columns := S.code.axes.2.1
  have heads : (HeadsSem (S.block i).q "q" [gA, hA] S.code (S.often i) w ∧ HeadsSem (S.block i).k "k" [hA] S.code (S.often i) w) ↔ ∀ h < Dims.heads,
      WithinReach S.code (S.block i).k (S.often i) h (w "k" <| h :: ·) (w "first_k" <| h :: ·) ∧ ∀ g < Dims.queries, WithinReach S.code (S.block i).q (S.often i) (Dims.heads * g + h) (w "q" <| g :: h :: ·) 0 := by
    have a (g h) : KL.flat (tops [gA, hA]) [g, h] = Dims.heads * g + h := by simp [KL.flat, volume, mul_comm, -hA_top, hA_size]
    have b (h) : KL.flat (tops [hA]) [h] = h := by simp [KL.flat, volume]
    have c (l) : firstOf "q" w l = 0 := by funext x; simp [firstOf]
    have d (h) : firstOf "k" w [h] = (w "first_k" <| h :: ·) := by funext x; simp [firstOf]
    simp only [HeadsSem, le_tops, sizes, List.map_cons, List.map_nil, ev_cons, ev_nil, a, b, c, d, gA_size, hA_size, List.cons_append, List.nil_append]
    exact ⟨fun k h m => ⟨k.2 h m, fun g n => k.1 g n h m⟩, fun k => ⟨fun g n h m => (k h m).2 g n, fun h m => (k h m).1⟩⟩
  simp only [AttSem, AllowsAttention]
  rw [← and_assoc (a := HeadsSem ..), heads]
  by_cases f : (S.block i).v.finer = 0 <;>
  · simp only [f, if_true, if_false, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, ranged_iff, cap_iff, short_iff, ColSem, le_tops, ShortCoded, ShortPlain, cap_eq,
      gauge_eq S.code, S.code.sizes.1, sizes, List.map_cons, List.map_nil, ev_nil, List.cons_append, List.nil_append, gA_size, hA_size, Llama.pA_top, Llama.cA_top, channel_size, Coding.axis_top, Coding.column_top,
      z1, z2, Nat.reduceAdd, Settings.often, Settings.cap, Ten.Norm.cap, Ten.Norm.plain]
    constructor <;> intro h <;> casesm* _ ∧ _ <;> (repeat' with_reducible apply And.intro) <;> with_reducible assumption
theorem half_iff {L : Block} {H : Half} (pos : 0 < H.groups.size) (name under) : HalfSem S L H name under w ↔
    Everywhere (sizes under) fun l => AllowsNeurons S L H (w (name ++ "gate") <| l ++ ·) (w (name ++ "up") <| l ++ ·) (w (name ++ "down") <| l ++ ·) := by
  have z1 : L.code.features - 1 + 1 = L.code.features := L.code.axes.1; have z2 : L.code.columns - 1 + 1 = L.code.columns := L.code.axes.2.1
  have z3 : H.groups.size - 1 + 1 = H.groups.size := by omega
  have z4 (g) : g ≤ H.groups.size - 1 ↔ g < H.groups.size := by omega
  have app (b : List Var) (P : List ℕ → Prop) : Everywhere (sizes (under ++ b)) P ↔ ∀ l : {l // List.Forall₂ (· < ·) l (sizes under)}, Everywhere (b.map (·.top + 1)) fun k => P (l.1 ++ k) := by
    rw [sizes, List.map_append]
    exact ⟨fun h l k m => h _ (List.rel_append l.2 m), fun h l m => List.take_append_drop _ l ▸ h ⟨_, List.forall₂_take_append _ _ _ m⟩ _ (List.forall₂_drop_append _ _ _ m)⟩
  have one (P : List ℕ → Prop) : Everywhere (sizes under) P ↔ ∀ l : {l // List.Forall₂ (· < ·) l (sizes under)}, P l.1 := by simp [Everywhere]
  have inn (K) (f : List ℕ → ℤ) (l u v) : codedInner K (fun k => f (l ++ k)) u v = codedInner K f (l ++ u) (l ++ v) := by simp only [inner_eq, List.append_assoc]
  have gram (K) (f : List ℕ → ℤ) (l g j k) : gramOf K (fun j k => f (l ++ [g, j] ++ k)) j k = codedInner K f (l ++ [g, j]) (l ++ [g, k]) := by simp only [inner_eq, gramOf]
  have lg : H.limit (S.bound H) "gate" = if H.gates = 0 then (if H.own = 0 then S.sum else H.own) else min H.gates (2 ^ 28) := by by_cases h : H.gates = 0 <;> simp [Half.limit, Settings.bound, h]
  have lu : H.limit (S.bound H) "up" = if H.own = 0 then S.sum else H.own := by simp [Half.limit, Settings.bound]
  by_cases f : 8355711 < H.own <;> by_cases s : (H.groups.getD 0 default).spread = [] <;> by_cases c : H.column = 0 <;>
  · simp only [HalfSem, AllowsNeurons, Conditions.neuronBounds, Half.ranges, Half.caps, Half.spreads, Half.narrow, Half.group, f, s, c, decide_true, decide_false, Bool.false_eq_true, ne_eq, not_true_eq_false, not_false_eq_true, and_false, false_and, and_self,
      if_true, if_false, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, true_imp_iff, implies_true, and_true, true_and, ranged_iff, cap_iff, short_iff, ColSem, SpreadSem, Apart, gram, Spread.most, le_tops,
      ShortCoded, ShortPlain, HasBits, cap_eq, app, one, inn, lg, lu, gauge_eq L.code, L.code.sizes.1, List.cons_append, List.nil_append, channel_size, Llama.member_top, Half.axis_top, Coding.axis_top, Coding.column_top,
      z1, z2, z3, z4, Nat.reduceAdd, Ten.Norm.cap, Ten.Norm.plain, forall_and, show sizes [H.axis, member] = [H.groups.size, 128] by simp [sizes, z3]]
    try simp only [List.append_assoc]
    constructor <;> intro h <;> casesm* _ ∧ _ <;> (repeat' with_reducible apply And.intro) <;> with_reducible assumption
theorem layer_iff (ok : (S.block i).ok S) : LayerSem S i w ∧ (∀ q ∈ caps S i, Straights q w) ↔ AllowsAttention S (S.outer (i - 1)) (S.block i) w ∧ AllowsNeurons S (S.block i) (S.block i).plain (w "gate") (w "up") (w "down") ∧
    ∀ R ∈ (S.block i).router, HasBits R.weightBits [Dims.experts, Dims.width] (w "router") ∧
      ∀ e < Dims.experts, AllowsNeurons S (S.block i) R.half (w "routed_gate" <| e :: ·) (w "routed_up" <| e :: ·) (w "routed_down" <| e :: ·) := by
  have pos (q m) := (of_decide_eq_true ((of_decide_eq_true ok).2.2.1 q m)).2.1
  rw [split_iff, attention_iff]; refine and_congr_right' ?_
  unfold Block.halves at pos ⊢
  have p := half_iff (S := S) (L := S.block i) (w := w) (pos _ (.head _)) "" []
  simp only [sizes, List.map_nil, ev_nil, List.nil_append, String.empty_append] at p
  cases h : (S.block i).router with
  | none => simp [p]
  | some R =>
    rw [h] at pos
    have q := half_iff (S := S) (L := S.block i) (w := w) (pos _ (.tail _ (.head _))) "routed_" [expert]
    simp [sizes, ev_cons, ev_nil, -expert_top, expert_size] at q
    simp [p, q, ranged_iff, sizes, -expert_top, expert_size, -channel_top, channel_size]; exact and_left_comm
theorem ends_iff : (Model.ofTen S).Format T ↔ (body S).Format T ∧ ∀ v < Dims.lines, (Dims.used ≤ v → ∀ c < S.code.features * S.code.columns, T 0 "head/lines" [v, c] = 0) ∧
    (∀ c < Dims.width, -2 ^ (S.embedding - 1) ≤ T 0 "embedding/lines" [v, c] ∧ T 0 "embedding/lines" [v, c] < 2 ^ (S.embedding - 1)) ∧
    ∀ c < S.code.features * S.code.columns, -128 ≤ T 0 "head/lines" [v, c] ∧ T 0 "head/lines" [v, c] ≤ 127 := by
  have z := S.code.sizes
  set M := Model.ofTen S
  have l : M.lines = Dims.lines := S.dims.lines_eq
  have ch : M.channels = Dims.width := channel_size
  have n : M.inputs = S.code.features * S.code.columns := Nat.sub_add_cancel (Nat.mul_pos z.2.2.2.1 z.2.2.1)
  have f : M.framed = false := rfl; have g : M.gauged = true := rfl; have u : M.used = Dims.used := rfl; have hd : M.head = (-128, 127) := rfl
  have em : M.embedding = (-((2 ^ (S.embedding - 1) : ℕ) : ℤ), ((2 ^ (S.embedding - 1) : ℕ) : ℤ) - 1) := rfl
  have ga : M.gain T = 1 := rfl; have ca : M.cap T = 0 := rfl
  refine and_congr Iff.rfl ?_
  rw [l]; refine forall₂_congr fun v _ => and_congr ?_ (and_congr ?_ ?_)
  · simp only [Model.Short, f, g, u, n, Bool.false_eq_true, false_imp_iff, true_imp_iff, true_and, and_true]
    refine imp_congr_right fun h => ?_
    rw [if_neg (by omega), Nat.cast_zero, (sum_nonneg fun _ _ => sq_nonneg _).ge_iff_eq', sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]; simp
  · simp only [ch, em, Int.le_sub_one_iff, Nat.cast_pow, Nat.cast_ofNat]
  · simp [n, hd, ga, ca]
theorem allows_iff (ok : S.ok) : AllowsInteger S T ↔ ((HeadSem S T ∧ ∀ i < S.layers.size, LayerSem S (i + 1) (T (i + 1))) ∧ Strays S T) ∧
    ∀ v < Dims.lines, (Dims.used ≤ v → ∀ c < S.code.features * S.code.columns, T 0 "head/lines" [v, c] = 0) ∧
    (∀ c < Dims.width, -2 ^ (S.embedding - 1) ≤ T 0 "embedding/lines" [v, c] ∧ T 0 "embedding/lines" [v, c] < 2 ^ (S.embedding - 1)) ∧
    ∀ c < S.code.features * S.code.columns, -128 ≤ T 0 "head/lines" [v, c] ∧ T 0 "head/lines" [v, c] ≤ 127 := by
  have z := S.code.sizes
  have hd : ShortCoded S.code (S.outer S.layers.size) S.logit 2 [Dims.lines] (fun l => T 0 "head/lines" [l.headD 0, S.code.columns * l.getD 1 0 + l.getD 2 0]) ↔
      HeadSem S T ∧ ∀ v < Dims.lines, Conditions.IsStraight S.code 2 fun j c => T 0 "head/lines" [v, S.code.columns * j + c] := by
    simp only [ShortCoded, HasBits, HeadSem, gauge_eq S.code, z.1, List.cons_append, List.nil_append, ev_cons, ev_nil, cap_eq, inner_eq, Ints.Capped, sq, Settings.headCap, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, ← forall₂_and]
    exact forall₂_congr fun v _ => (and_congr (forall₂_congr fun _ _ => forall₂_congr fun _ _ => by omega) Iff.rfl).trans and_assoc.symm
  simp only [AllowsInteger, gauge_eq S.code, z.1, strays_iff]
  constructor
  · rintro ⟨a, b, c, d⟩
    replace c := hd.1 c
    simp only [HasBits, ev_cons, ev_nil] at b
    replace a i hi := (layer_iff (S.block_ok ok hi)).2 (a i hi)
    refine ⟨⟨⟨c.1, fun i hi => (a i hi).1⟩, c.2, fun i hi => (a i hi).2⟩, fun v hv => ⟨fun u => d v (mem_Ico.2 ⟨u, hv⟩), b v hv, fun k hk => ?_⟩⟩
    simpa only [Nat.div_add_mod] using (c.1 v hv).1 (k / S.code.columns) (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (k % S.code.columns) (Nat.mod_lt _ z.2.2.1)
  · rintro ⟨⟨⟨c, a⟩, s⟩, b⟩
    refine ⟨fun i hi => (layer_iff (S.block_ok ok hi)).1 ⟨a i hi, s.2 i hi⟩, ?_, hd.2 ⟨c, s.1⟩, fun v m => (b v (mem_Ico.1 m).2).1 (mem_Ico.1 m).1⟩
    simp only [HasBits, ev_cons, ev_nil]; exact fun v hv => (b v hv).2.1
/-- **The implementation's format implies the plain condition.** -/
theorem allows_of_format (ok : S.ok) (p : Modest S) (h : (Model.ofTen S).Format T) : AllowsInteger S T :=
  (allows_iff ok).2 ((ends_iff.1 h).imp_left fun F => ⟨sem_of ok p F, strays_of ok F⟩)
/-- **The plain condition implies the implementation's format.** -/
theorem format_of_allows (ok : S.ok) (full : S.full) (small : ∀ i k l, 2 * |T i k l| < prime) (h : AllowsInteger S T) : (Model.ofTen S).Format T :=
  ends_iff.2 (((allows_iff ok).1 h).imp_left fun k => of_sem ok full small k.1.1 k.1.2 k.2)
theorem format_iff (served : (Lineup.ten S).served) (small : ∀ i k l, 2 * |T i k l| < prime) : (Model.ofTen S).Format T ↔ AllowsInteger S T :=
  have k : S.ok ∧ S.full := by simpa [Lineup.served] using served
  ⟨allows_of_format k.1 (modest_of k.2), format_of_allows k.1 k.2 small⟩
end KL.Ten.Allowed
