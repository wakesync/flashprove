-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelPackKit.lean: values of the ends' tensors under a layout. -/
import KL.ModelTop
namespace KL.Ends.Model
open Finset Function Spec
/-- One slot of k spans. The body's caps are a tensor, and its rules are left out. -/
abbrev alone (S : Model) (k : ℕ) : Model :=
  { S with packed := false, slots := 1, spans := k, rows := 32 * k, body := { S.body with rules := fun _ => {}, cappedEx := fun B i => .leaf (cell "ends/capped" (2 * i)) B.token }, late := S.merged, settled := true, limits.marks B i := .leaf (cell "ends/capped" (2 * i + 1)) B.token }
def adds (S : Model) (n : ℕ) : Ex := if n % 2 = 0 then S.body.cappedEx S.toBatch (n / 2) else S.limits.marks S.toBatch (n / 2)
@[simp] theorem adds_eq (S : Model) (i) : S.adds (2 * i) = S.body.cappedEx S.toBatch i ∧ S.adds (2 * i + 1) = S.limits.marks S.toBatch i := by simp [adds, Nat.mul_add_div]
/-- The number of spans that name f. -/
def extent (B : Batch) (L : Starts) (c s f : ℕ) : ℕ := Nat.findGreatest (B.first L c s · = f) (B.spans - 1) + 1 - f
structure Shared (S : Model) (L : Starts) (W : World) : Prop where
  ok : (S.alone 1).ok
  batch : S.toBatch.broad
  admits : S.admits L
  rows : S.rows = 32 * S.spans
  packed : S.packed
  data : Based S.data W
  layout : Based (S.layout L) W
  straight : S.bent = false
  short : S.spans < 64 ∨ S.prompted = none
variable {S : Model} {L : Starts} {W : World} {e : Env} {c s f k j p : ℕ}
theorem Shared.prompt (A : Shared S L W) {n a b} (m : n ∈ S.prompted) (h : a ≤ S.rows) : promptRows a ≤ promptRows b :=
  promptRows_short (by have := A.short.resolve_right (by rw [Option.mem_def.1 m]; nofun); have := A.rows; omega)
theorem exists_run {B : Batch} {u} (hu : u < B.spans) (h : B.first L c s u = f) : let k := extent B L c s f; u < f + k ∧ f + k ≤ B.spans ∧ ∀ v < B.spans, B.first L c s v = f ↔ f ≤ v ∧ v < f + k := by
  have a := Nat.le_findGreatest (P := (B.first L c s · = f)) (Nat.le_sub_one_of_lt hu) h
  have b := Nat.findGreatest_spec (P := (B.first L c s · = f)) (Nat.le_sub_one_of_lt hu) h
  have d := Nat.findGreatest_le (P := (B.first L c s · = f)) (B.spans - 1)
  have := h ▸ Batch.first_le
  unfold extent
  refine ⟨by omega, by omega, fun v hv => ⟨fun g => ⟨g ▸ Batch.first_le, ?_⟩, fun g => ?_⟩⟩
  · have := Nat.le_findGreatest (P := (B.first L c s · = f)) (Nat.le_sub_one_of_lt hv) g; omega
  · exact (Batch.first_between (b.trans_le g.1) (by omega)).trans b
theorem sum_run {n : ℕ} {P : ℕ → Prop} [DecidablePred P] (hk : f + k ≤ n) (h : ∀ v < n, P v ↔ f ≤ v ∧ v < f + k) (F : ℕ → ℤ) :
    ∑ t ∈ range (32 * n), (if P (t / 32) then F t else 0) = ∑ t ∈ range (32 * k), F (32 * f + t) := by
  rw [← sum_filter, show {t ∈ range (32 * n) | P (t / 32)} = Ico (32 * f) (32 * f + 32 * k) from ?_, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  ext t; simp only [mem_filter, mem_range, mem_Ico]
  exact ⟨fun g => by have := (h _ (by omega)).1 g.2; omega, fun g => ⟨by omega, (h _ (by omega)).2 (by omega)⟩⟩
namespace Shared
variable (A : Shared S L W) (he : Ok e)
include A
theorem sizes : 0 < S.cards ∧ 0 < S.slots ∧ 0 < S.spans ∧ S.spans ≤ 256 ∧ S.rows = 32 * S.spans := let ⟨a, _, b, c, d⟩ := A.batch; ⟨a, b, c, by omega, A.rows⟩
theorem whole : S.spread = false := Bool.eq_false_iff.2 fun k => let ⟨a, b, _⟩ := A.ok.1.2.2.2.2.2.2 k; absurd (Nat.dvd_one.1 b) a.ne'
theorem run {u} (hu : u < S.spans) (h : S.toBatch.first L c s u = f) : let k := extent S.toBatch L c s f
    (f ≤ u ∧ u < f + k) ∧ ((0 < k ∧ k ≤ S.toBatch.longest) ∧ f + k ≤ S.spans) ∧ ∀ v < S.spans, S.toBatch.first L c s v = f ↔ f ≤ v ∧ v < f + k := by
  intro k
  obtain ⟨a, b, d⟩ : u < f + k ∧ f + k ≤ S.spans ∧ ∀ v < S.spans, _ ↔ _ ∧ v < f + k := exists_run hu h
  have := (d u hu).1 h; have := A.admits c s (f + k - 1) (by omega); have := A.sizes; have := A.batch.2.2.2.2; have := S.toBatch.longest_is
  rw [(d _ (by omega)).2 (by omega), least, Reach.short_spans] at *
  exact ⟨by omega, by split_ifs at * <;> omega, d⟩
include he
theorem atRow {n a} (hp : p < n) : Ok (update (update e (S.spanAt n) (e (S.row p) / 32)) (placeAt (n + 1)) (e (S.row p) % 32)) ∧
    (S.atRow p n a).val W e = (a (S.spanAt n) (placeAt (n + 1))).val W (update (update e (S.spanAt n) (e (S.row p) / 32)) (placeAt (n + 1)) (e (S.row p) % 32)) := by
  have := A.sizes; have := he (S.row p)
  let F (i k : ℕ) := (a (S.spanAt n) (placeAt (n + 1))).val W (update (update e (S.spanAt n) i) (placeAt (n + 1)) k)
  refine ⟨(he.update (by simp only at *; omega)).update (by simp only; omega), sum_one (v := S.spanAt n) (g := fun i => F i (e (S.row p) % 32)) (by simp only at *; omega) fun i _ =>
    sum_one (v := placeAt (n + 1)) (g := fun k => _ * F i k) (by simp only; omega) fun k hk => ?_⟩
  simp only at hk
  simp [F, hp.ne, (hp.trans n.lt_succ_self).ne]; split_ifs <;> first | rfl | omega
theorem reads {u v} : ((S.reads "layout/first" (S.spanAt u) (S.spanAt v)).val W e = if e (S.spanAt v) = S.toBatch.first L (e S.card) (e S.slot) (e (S.spanAt u)) then 1 else 0) ∧
    (S.reads "layout/depth" (S.spanAt u) (S.spanAt v)).val W e = if e (S.spanAt v) = e (S.spanAt u) - S.toBatch.first L (e S.card) (e S.slot) (e (S.spanAt u)) then 1 else 0 :=
  Batch.val_reads (B := S.toBatch) A.batch A.packed A.layout he rfl le_rfl
theorem position {a n} {G : ℕ → ℕ → ℤ} (hp : p < 60) (h : ∀ e l, (a l).val W e = G ((radix l).val e) (e (lagOf n))) : (S.byPosition p a).val W e = G (e (S.row p) - S.toBatch.start L (e S.card) (e S.slot) (e (S.row p))) (e (lagOf n)) := by
  let F := (G · (e (lagOf n)))
  obtain ⟨k, g⟩ := A.atRow he (a := fun u v => .sum (S.spanAt 64) (S.reads "layout/depth" u (S.spanAt 64) * a [S.spanAt 64, v])) hp
  have := k (S.spanAt 60); have le := Batch.first_le (B := S.toBatch) (L := L) (a := e S.card) (s := e S.slot) (j := e (S.row p) / 32)
  rw [Model.byPosition, if_pos A.packed, g]
  refine (sum_one (v := S.spanAt 64) (d := e (S.row p) / 32 - S.toBatch.first L (e S.card) (e S.slot) (e (S.row p) / 32)) (g := fun i => F (32 * i + e (S.row p) % 32)) (by simp at this ⊢; omega) fun i hi => ?_).trans
    (congrArg F (by unfold Batch.start; omega))
  rw [Ex.val_mul, (A.reads (k.update hi)).2, h]; simp [F]
theorem byPosition {a} {F : ℕ → ℤ} (hp : p < 60) (h : ∀ e l, (a l).val W e = F ((radix l).val e)) : (S.byPosition p a).val W e = F (e (S.row p) - S.toBatch.start L (e S.card) (e S.slot) (e (S.row p))) := A.position he (n := 0) (G := fun x _ => F x) hp h
omit he in
theorem placed : S.Placed W e (e S.row - S.toBatch.start L (e S.card) (e S.slot) (e S.row)) := ⟨Nat.sub_le .., fun _ _ _ _ o h k => by rw [A.position o (by omega) k, h.1, h.2.1, h.2.2]⟩
theorem back {lag a} (hl : lag = 1 ∨ lag = 2) (hp : p = 40 ∨ p = 42) : (S.back lag a p).val W e =
    if lag ≤ e (S.row p) - S.toBatch.start L (e S.card) (e S.slot) (e (S.row p)) then (a 41).val W (update e (S.row 41) (e (S.row p) - lag)) else 0 := by
  have h := he (S.row p); have q : p ≠ 41 := by omega
  have hd : S.held = S.rows := by simp [held, A.whole]
  have m1 (i) (hi : i ≤ S.rows - 1) := A.data.data (datum "ends/back" lag, [S.held - 1, S.held - 1], fun l => if l.getD 1 0 = l.headD 0 - lag then 1 else 0)
    (by rcases hl with rfl | rfl <;> simp only [Model.data, List.mem_append, List.flatMap_cons, List.mem_cons, true_or, or_true]) [e (S.row p), i] (.cons (by rw [hd]; exact h) (.cons (hd ▸ hi :) .nil))
  have m2 := A.data.data (datum "ends/inside" lag, [S.held - 1], fun l => if lag ≤ l.headD 0 then 1 else 0)
    (by rcases hl with rfl | rfl <;> simp only [Model.data, List.mem_append, List.flatMap_cons, List.mem_cons, true_or, or_true]) [e (S.row p) - S.toBatch.start L (e S.card) (e S.slot) (e (S.row p))] (.cons ((Nat.sub_le ..).trans (by rw [hd]; exact h)) .nil)
  rw [Model.back, A.whole, if_neg Bool.false_ne_true]
  refine (sum_one (v := S.row 41) (d := e (S.row p) - lag) (g := fun i => if lag ≤ e (S.row p) - S.toBatch.start L (e S.card) (e S.slot) (e (S.row p)) then (a 41).val W (update e (S.row 41) i) else 0) ((Nat.sub_le ..).trans h) fun i hi => ?_)
  rw [Ex.val_mul, Ex.val_mul, A.byPosition (he.update hi) (F := fun t => W (datum "ends/inside" lag) [t]) (by omega) fun _ _ => rfl]
  simp only at m1 m2
  simp [q, m1 i hi, m2]
theorem together : S.together.val W e = if S.toBatch.first L (e S.card) (e S.slot) (e (S.row 42) / 32) = S.toBatch.first L (e S.card) (e S.slot) (e S.row / 32) then 1 else 0 := by
  have k := (A.atRow he (p := 40) (n := 60) (a := fun _ _ => 0) (by omega)).1; have k' := (A.atRow k (p := 42) (n := 62) (a := fun _ _ => 0) (by omega)).1
  have := k (S.spanAt 60); have le := Batch.first_le (B := S.toBatch) (L := L) (a := e S.card) (s := e S.slot) (j := e S.row / 32)
  rw [Model.together, (A.atRow he (by omega)).2, (A.atRow k (by omega)).2]
  refine sum_one (v := S.spanAt 64) (d := S.toBatch.first L (e S.card) (e S.slot) (e S.row / 32)) (g := fun i => if S.toBatch.first L (e S.card) (e S.slot) (e (S.row 42) / 32) = i then 1 else 0) (by simp at this ⊢; omega) fun i hi => ?_
  rw [Ex.val_mul, (A.reads (k'.update hi)).1, (A.reads (k'.update hi)).1]; simp [eq_comm]
omit he in
theorem place {a b u} (ha : a < S.cards) (hc : c < S.cards) (hu : u < S.spans) (hf : f < S.spans) : S.cards * S.spans * b + (S.spans * a + u) = S.spans * (S.cards * s + c) + f ↔ a = c ∧ b = s ∧ u = f := by
  rw [show S.cards * S.spans * b + (S.spans * a + u) = S.spans * (S.cards * b + a) + u by ring, digit_eq hu hf, digit_eq ha hc]; tauto
variable (hc : c < S.cards) (hf : f < S.spans)
include hc hf
theorem unveil (hs : s < S.slots) (N : ∀ i, W ⟨.own, 0, "reveal"⟩ [i] = if i = S.spans * (S.cards * s + c) + f then 1 else 0) : ∀ a ∈ S.unveilRule.zero,
    a.val W e = ∑ i ∈ range S.flags, 2 ^ i * planes W (cell "safeguard/verdict") [c, s, 32 * f, i] S.verdictBits - W ⟨.own, 0, "verdict"⟩ [] := List.forall_mem_singleton.2 <| by
  have := A.sizes
  let G (a b t : ℕ) := ∑ i ∈ range S.flags, 2 ^ i * planes W (cell "safeguard/verdict") [a, b, t, i] S.verdictBits - W ⟨.own, 0, "verdict"⟩ []
  rw [if_pos A.packed]
  refine sum_one (v := S.card) (d := c) (g := fun a => G a s (32 * f)) (by simp only; omega) fun a ha => sum_one (v := S.slot) (g := fun b => _ * G a b (32 * f)) (by simp only; omega) fun b hb =>
    sum_one (v := S.row) (g := fun t => _ * (_ * G a b t)) (by simp only; omega) fun t ht => ?_
  rw [Ex.val_mul, (A.atRow (((he.update ha).update hb).update ht) (by omega)).2]
  simp only at ha ht
  simp [Ix.val_on, N, size_eq hc, size_eq hf, A.place (show a < _ by omega) hc (show t / 32 < _ by omega) hf, G, List.map_map, comp_def, sum_map_range, planes]
  split_ifs <;> first | rfl | omega
variable (hj : j < S.turns) (N : ∀ i, W ⟨.own, 0, "number"⟩ [i] = if i = S.spans * (S.cards * s + c) + f then 1 else 0)
include hj N
theorem mine : ((S.mine j).val W e = if (e S.card = c ∧ S.first j + e (S.its j) = s) ∧ S.toBatch.first L c s (e S.row / 32) = f then 1 else 0) ∧
    (S.picked j (.sum (S.spanAt 64) S.numbered)).val W e = if e S.card = c ∧ S.first j + e (S.its j) = s then 1 else 0 := by
  have a := he S.card; simp only at a
  have h := (turn_lt A.sizes.2.1 A.ok.2.2.2.1.2.2 hj he).2
  have k := he.update (v := S.slot) (Nat.le_sub_one_of_lt h); have k' := (A.atRow k (p := 40) (n := 60) (a := fun _ _ => 0) (by omega)).1
  rw [Model.mine, picked_any h, picked_any h, (A.atRow k (by omega)).2]
  refine ⟨sum_one (v := S.spanAt 64) (d := f) (g := fun _ => _) (Nat.le_sub_one_of_lt hf) fun i hi => ?_, sum_one (v := S.spanAt 64) (d := f) (g := fun _ => _) (Nat.le_sub_one_of_lt hf) fun i hi => ?_⟩
  on_goal 1 => rw [Ex.val_mul, (A.reads (k'.update hi)).1]
  all_goals
    simp [Ix.val_on, N, size_eq hc, size_eq hf, A.place (show e S.card < _ by omega) hc (show i < _ by simp only at hi; omega) hf]
    by_cases q : e S.card = c ∧ S.first j + e (S.its j) = s
    · simp only [q.1, q.2, true_and]; split_ifs <;> omega
    · split_ifs <;> omega
/-- A term of the client's rule. -/
theorem term {key ixs a} : let x (wrap : Ex → Ex) := (wrap (S.mine j * a) - S.picked j (.sum (S.spanAt 64) S.numbered) * own key ixs).val W e; let here := if e S.card = c ∧ S.first j + e (S.its j) = s then 1 else 0
    x id = here * ((if S.toBatch.first L c s (e S.row / 32) = f then a.val W e else 0) - W ⟨.own, 0, key⟩ (vals e ixs)) ∧
    x (.sum S.row) = here * (∑ t ∈ range (32 * S.spans), (if S.toBatch.first L c s (t / 32) = f then a.val W (update e S.row t) else 0) - W ⟨.own, 0, key⟩ (vals e ixs)) := by
  have r := A.sizes
  simp only [Ex.val_sub, Ex.val_mul, id, A.mine he hc hf hj N, mul_sub, mul_sum]
  refine ⟨congrArg (· - _) (by simp [ite_and]; split_ifs <;> rfl), congrArg (· - _) (sum_congr (by congr 1; simp only; omega) fun t m => ?_)⟩
  simp [(A.mine (he.update (v := S.row) (i := t) (by have := mem_range.1 m; simp only; omega)) hc hf hj N).1, ite_and]; split_ifs <;> rfl
theorem told {key ixs a} (h : e S.card = c) (g : S.first j + e (S.its j) = s) :
    (S.told j key ixs a).val W e = (if S.toBatch.first L c s (e S.row / 32) = f then a.val W e else 0) - W ⟨.own, 0, key⟩ (vals e ixs) ∧
    (S.told j key ixs a (.sum S.row)).val W e = ∑ t ∈ range (32 * S.spans), (if S.toBatch.first L c s (t / 32) = f then a.val W (update e S.row t) else 0) - W ⟨.own, 0, key⟩ (vals e ixs) := by
  have both {x : Ex} {F : Env → ℤ} (z : ∀ e, Ok e → x.val W e = (if e S.card = c ∧ S.first j + e (S.its j) = s then 1 else 0) * F e) : (Ex.sum S.card (.sum (S.its j) x)).val W e = F e := by
    refine (sum_one (v := S.card) (g := fun i => F (update (update e S.card i) (S.its j) (e (S.its j)))) (he _) fun i hi => sum_one (g := fun k => _ * F (update (update e S.card i) (S.its j) k)) (he _) fun k hk => ?_).trans (by simp)
    rw [z _ ((he.update hi).update hk)]; simp [h]; split_ifs <;> first | rfl | omega
  simp only [Model.told, if_pos A.packed]
  exact ⟨both fun e o => (A.term o hc hf hj N).1, both fun e o => (A.term o hc hf hj N).2⟩
end Shared
end KL.Ends.Model
