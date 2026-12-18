-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 5: the rounds' tables. -/
import Prover.Third.Run
import Third.Exponents
import Third.Switched
import Chain.Scores
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Thd
open KL Finset Readable.Chain Thd.Sumcheck Model
variable [Setting] [M : Far]
local notation "c" => M.cards
twinT sumTables sumAll
def worthOf (l : List Switched.V) : Load := fun θ => (l.map (·.worth θ unitG)).sum
abbrev Part := ℕ × ℕ × List (List ℕ × (List ℕ → F))
def partOf (all : ℕ) (p : Part) : Summand.V :=
  ⟨(stacked [c, g, all, 64]).set 2 ⟨p.2.1, 6⟩, p.2.2, [(List.range 4, 1)], false, none, true⟩
def across (f : (card m word : ℕ) → F) : F := ∑ card ∈ range c, ∑ m ∈ range g, ∑ word ∈ range 64, f card m word
theorem over_congr {f f'} (h : ∀ card < c, ∀ m < g, ∀ word < 64, f card m word = f' card m word) : across f = across f' :=
  sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ d => h _ (mem_range.1 a) _ (mem_range.1 b) _ (mem_range.1 d)
theorem sum_over (n) (f : ℕ → ℕ → ℕ → ℕ → F) :
    ∑ j ∈ range n, across (f j) = ∑ card ∈ range c, ∑ m ∈ range g, ∑ j ∈ range n, ∑ word ∈ range 64, f j card m word :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
section
variable {all : ℕ} {p : Part} {Y : ℕ → Values} {y : Reduced.V} {r : List CoinV}
theorem value_part : (partOf all p).value Y = ∑ j ∈ range p.2.1, across fun card m word =>
    (p.2.2.map fun q => q.2 (q.1.map ([card, m, j, word][·]!))).prod * Y 0 [card, m, j, word] := by
  simp [sum_over, partOf, Summand.V.value, stacked, overAll, List.range_succ]
theorem owed_part : y.owed (partOf all p) Y = ∑ j ∈ range p.2.1, Reduced.coef.V y 0 * Reduced.eq.V y 2 j * across fun card m word =>
    Reduced.eq.V y 0 card * Reduced.eq.V y 1 m * Reduced.eq.V y 3 word * Y 0 [card, m, j, word] := by
  simp only [across, mul_sum]; refine .trans ?_ (sum_over ..).symm
  simp [partOf, Reduced.V.owed, Summand.V.under, Summand.V.sizes, stacked, overAll, List.range_succ, mul_sum, mul_comm, mul_left_comm, mul_assoc]
theorem axes_part (left : IsLeft (Summand.placed.V (partOf all p) r.length) r y) (within : (Summand.placed.V (partOf all p) r.length).Within r.length) :
    OnAxis r y 0 (r.length - log2 c) c ∧ OnAxis r y 1 (log2 all + log2 64) g ∧ OnAxis r y 3 0 64 := by
  have a := @axis_of _ _ _ _ rfl left within
  rw [show (Summand.placed.V (partOf all p) r.length).dims = [⟨c, r.length - log2 c⟩, ⟨g, log2 all + log2 64⟩, ⟨p.2.1, 6⟩, ⟨64, 0⟩] by
    simp [Summand.placed.V, partOf, stacked]] at a
  exact ⟨@a 0 (by simp), @a 1 (by simp), @a 3 (by simp)⟩
omit M in
theorem sum_zipWith {α β} [Inhabited α] [Inhabited β] (f : α → β → F) : ∀ {l k}, List.length l = List.length k →
    (List.zipWith f l k).sum = ∑ n ∈ range l.length, f l[n]! k[n]!
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [sum_range_succ', sum_zipWith f (Nat.succ.inj h), add_comm]
omit M in
theorem sum_zipIdx [Judge] {α : Type} [Inhabited α] (l : List α) (f : α × ℕ → F) : (l.zipIdx.map f).sum = ∑ i ∈ range l.length, f (l[i]!, i) := by
  rw [← Thd.Sumcheck.sum_mapIdx l fun i a => f (a, i), List.mapIdx_eq_zipIdx_map]
theorem value_parts (l : List Part) (Y : ℕ → Values) : let k := l.filter (·.2.1 > 0)
    valueAll (k.map (partOf all)) (fun n _ => Y (k.map (·.1))[n]!) = (l.map fun p => (partOf all p).value fun _ => Y p.1).sum := by
  intro k
  rw [valueAll, ← sum_zipWith (fun (x : Summand.V) n => x.value fun _ => Y n) (by simp), List.zipWith_map, List.zipWith_self]
  induction l with
  | nil => rfl
  | cons p l ih => by_cases z : p.2.1 > 0 <;> simp_all [k, value_part]
end
theorem all_runs (tab : Tabular) {i} (lt : i < pushes) : (lengths i).sum = Chain.runs (lengths i).sum * c * 64 := by
  rw [mul_assoc, mul_comm c]; exact (Nat.div_mul_cancel (List.dvd_sum (tab i lt))).symm
variable [Judge] [Walk] {Φ : Deck} {P : Prop} {w : W} {r : Load} {x : Exponents.V}
variable (f : Framed) (cards : M.cards = cardCount) (s : Sane) (tab : Tabular) (small : ∀ l, (x.limbs l).val < 2 ^ 42)
include f cards s tab small
theorem goes_sumTables {i groups} (lt : i < pushes) (len : groups.length = g / 32) (opens : ∀ t ∈ groups, Φ.Open t.id)
    (h : Φ.I P w fun θ => r θ + ∑ m ∈ range g, x.logs.adds (pushes * m + i) (tableIn groups θ m)) :
    go (Chain.sumTables.V x i groups) w fun l w' => (∀ y ∈ l, y.W.Short ∧ ∃ t ∈ groups, y.table = Table.asHashed.V t) ∧
      Φ.I P w' fun θ => r θ + worthOf l θ := by
  unfold Chain.sumTables.V; extract_lets k all; simp -zeta only [k]
  refine Walk.then (Deck.gives (gives_undo lt s small) h) fun u _ ⟨undo, h⟩ => Walk.bind (Walk.require fun fit =>
    Walk.then (Deck.gives gives_powersOf h) fun byWord _ ⟨word, h⟩ => Walk.then (Deck.gives gives_powersOf h) fun byRun _ ⟨runs', h⟩ =>
    Walk.then (Deck.gives gives_define h) fun factors _ ⟨factor, h⟩ => ?_)
  obtain ⟨⟨first, n⟩, le⟩ := of_decide_eq_true fit
  have eight := f.cards; have big := f.g; have whole : _ = all * c * 64 := all_runs tab lt
  have top : (lengths i).head! = (pushOf i).labels ∧ (pushOf i).labels ≤ (lengths i).sum := by unfold lengths; split <;> simp
  rw [show Chain.runs u.2 = first by rw [Chain.runs, n, Nat.mul_div_cancel_left _ (by omega)]] at *
  rw [eight] at n whole; obtain ⟨rest, split⟩ := Nat.exists_eq_add_of_le (show first ≤ all by omega)
  extract_lets later parts
  refine Walk.bind (Walk.mono (Φ.move (ss := parts.map (partOf all)) (r := r) (fun θ θ' e _ _ => funext fun l => if_ctx_congr .rfl (fun q => ?_) fun _ => rfl)
    (Deck.congr h fun θ => congrArg _ ((value_parts _ (tablesFrom groups · θ)).trans ?_))) fun _ _ z => Walk.then z fun out _ ⟨moved, h⟩ => ?_)
  · unfold tableIn Hashed.pair Hashed.weighed Hashed.pairBit; rw [show θ (Table.asHashed.V _).id = θ' _ from e _ (opens _ (by rw [getElem!_pos groups _ q]; simp))]
  · let H (j card m w) := tableIn groups θ m (64 * (c * j + card) + w)
    let E (j card m w) := Gf.exp (x.logs.factor (pushes * m + i) (Chain.spotOf i (64 * (c * j + card) + w))) * H j card m w
    have step {j card m w} (a : j < all) (b : card < c) (d : m < g) (e : w < 64) : E j card m w =
        byRun [m, c * j + card] * byWord [m, w] * (if j < first then u.1 m (64 * (c * j + card) + w) else 1) * H j card m w := by
      have q : c * j + card < c * all := by rw [eight] at *; omega
      simp only [E]; rw [factor_eq lt tab q e, Gf.exp_add, Gf.exp_add, runs' m d _ q, word m d _ e, apply_ite Gf.exp, undo m d, eight] at *
      split_ifs <;> first | omega | simp
    trans ∑ j ∈ range all, across (H j) + ∑ j ∈ range (first + rest), across (E j); swap
    · symm; simp only [← split, Logs.adds, round_at lt, across, ← sum_add_distrib]
      rw [all_runs tab lt]; simp only [KL.sum_range_mul]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm.trans (by simp only [E, H, mul_add, mul_one, mul_comm (Gf.exp _)])
    rw [sum_range_add, add_left_comm]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, value_part, add_zero, show all - first = rest by omega]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_) <;> refine sum_congr rfl fun j a => over_congr fun card b m d w e => ?_ <;> rw [mem_range] at a <;>
      (try rw [step (by omega) b d e]) <;> simp [tablesFrom, show m / 32 < groups.length by omega, H, later, a, mul_comm]
    exact .inl ((congrArg (· [m, card, j, w]) factor).trans ((if_pos (by simp [tops]; omega)).trans (by simp [onFirst, onNone, mul_comm])))
  have room : ∀ p ∈ parts, p.1 + p.2.1 ≤ all := fun p m => by have := List.mem_of_mem_filter m; simp at this; rcases this with rfl | rfl | rfl <;> simp <;> omega
  have some : parts ≠ [] ∨ all = 0 := by simp [parts]; omega
  clear_value parts; extract_lets left y
  have size : parts.length = left.length := by simpa using moved.left.length_eq
  have axes n (a : n < left.length) := have q := (List.forall₂_map_left_iff.1 moved.left).get (size ▸ a) a
    getElem!_pos left n a ▸ axes_part (y := left[n]) q.1.toIsLeft q.2.1
  rw [← size] at axes
  refine Walk.then (Deck.gives gives_define h) fun onRun _ ⟨onRuns, h⟩ => Walk.then (Deck.gives gives_eqArray h) fun low _ ⟨⟨_, lows⟩, h⟩ =>
    Walk.then (Deck.gives gives_eqArray h) fun high _ ⟨⟨_, highs⟩, h⟩ => Walk.mono (Deck.gives (gives_mapM (r := fun q z => (z.W.Short ∧
      z.table = Table.asHashed.V q.1) ∧ ∀ θ, z.worth θ unitG = ∑ j ∈ range all, ∑ card ∈ range c, ∑ k ∈ range 32, ∑ w ∈ range 64, onRun [j] *
        (Reduced.eq.V y 0 card * (low [k] * high [q.2]) * Reduced.eq.V y 3 w * (Table.asHashed.V q.1).pair θ card (32 * (64 * j + w) + k)))
      fun q _ => gives_define.bind fun v e => (gives_switched (by rw [← cards])).mono fun z ⟨a, b, d⟩ => ⟨⟨b, a⟩, fun θ => ?_⟩) h)
      fun l _ ⟨each, h⟩ => ⟨fun z m => ?_, Deck.congr h fun θ => congrArg _ ?_⟩
  · rw [d, sum_comm]; refine sum_congr rfl fun card a => .trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_) sum_comm
    have := (congrArg (· [card]) e).trans (held_one _ (mem_range.1 a))
    simp [overAll, onFirst, onNone, this, Hashed.pair]; ring
  · obtain ⟨k, a, rfl⟩ := List.getElem_of_mem m; have := (each.get (each.length_eq ▸ a) a).1; exact ⟨this.1, _, by simp, this.2⟩
  let K j := across fun card m w => Reduced.eq.V y 0 card * Reduced.eq.V y 1 m * Reduced.eq.V y 3 w * tablesFrom groups j θ [card, m, 0, w]
  have head : y = left[0]! := by simp only [y]; cases left <;> rfl
  trans ∑ j ∈ range all, onRun [j] * K j
  · rw [worthOf, ← List.forall₂_eq_eq_eq.le _ _ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (each.imp fun _ _ q => (q.2 θ).symm))),
      sum_zipIdx, sum_comm]
    refine sum_congr rfl fun j a => ?_
    have ax := head ▸ (axes 0 (List.length_pos_iff.2 (some.resolve_right (by have := mem_range.1 a; omega)))).2.1
    simp only [K, across, mul_sum]; rw [sum_comm, show g = groups.length * 32 by omega]; simp only [KL.sum_range_mul]
    refine sum_congr rfl fun card b => sum_congr rfl fun k d => sum_congr rfl fun t e => sum_congr rfl fun w q => ?_
    rw [mem_range] at *
    have five : (y.points[1]!.take 5).length = 5 := by rw [List.length_take, ax.points, ax.length]; rcases big with e | e <;> rw [e] <;> decide
    rw [ax.eq _ (by omega), ← ax.points, ← List.take_append_drop 5 y.points[1]!, show 32 * k = 2 ^ (y.points[1]!.take 5).length * k by simp only [five, Nat.reducePow],
      eqAtV_append _ (by rwa [five]), lows t e, highs k d, if_neg (by omega), if_neg (by omega), List.splitAt_eq, five]
    rw [eight] at b
    simp [tablesFrom, tableIn, cardOfEntry, placeOfEntry, eight, Nat.mul_add_div, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, b, d, e, q]
  rw [sum_congr rfl fun j a => congrArg (· * K j) (((congrArg (· [j]) onRuns).trans (held_one _ (mem_range.1 a))).trans (sum_zipWith _ size))]
  simp only [sum_mul]; rw [sum_comm, owedAll, List.length_map]; refine sum_congr rfl fun n a => ?_
  rw [mem_range] at a
  rw [sum_comm, show (parts.map (partOf all))[n]! = partOf all parts[n]! by simp [a], owed_part]; refine sum_congr rfl fun j b => ?_
  have := room parts[n]! (by simp [a]); have u := axes n a; have v := head ▸ axes 0 (by omega)
  simp only [ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range] at b ⊢
  rw [if_pos (by omega)]; refine congrArg _ (over_congr fun _ p _ q _ t => ?_)
  rw [u.1.eq _ p, v.1.eq _ p, u.2.1.eq _ q, v.2.1.eq _ q, u.2.2.eq _ t, v.2.2.eq _ t]; simp [tablesFrom, a]
/-- **Step 5.** -/
theorem goes_sumAll {groups : List (List Table.V)} (len : groups.length = pushes) (each : ∀ l ∈ groups, l.length = g / 32 ∧ ∀ t ∈ l, Φ.Open t.id)
    (h : Φ.I P w fun θ => r θ + x.logs.added (tableIn groups[·]! θ)) :
    go (Chain.sumAll.V x groups) w fun l w' => (∀ y ∈ l, y.W.Short ∧ ∃ t ∈ groups.flatten, y.table = Table.asHashed.V t) ∧
      Φ.I P w' fun θ => r θ + worthOf l θ := by
  let A (q : List Table.V × ℕ) θ := ∑ m ∈ range g, x.logs.adds (pushes * m + q.2) (tableIn q.1 θ m)
  suffices ∀ k : List _, k ⊆ groups.zipIdx → ∀ w (r : Load), Φ.I P w (fun θ => r θ + (k.map (A · θ)).sum) →
      go (k.flatMapM fun q => Chain.sumTables.V x q.2 q.1) w fun l w' => (∀ y ∈ l, y.W.Short ∧ ∃ t ∈ groups.flatten, y.table = Table.asHashed.V t) ∧
        Φ.I P w' fun θ => r θ + worthOf l θ from this _ (List.Subset.refl _) _ _ (Deck.congr h fun θ => congrArg _ (by
    rw [sum_zipIdx, Logs.added, rounds, mul_comm, KL.sum_range_mul, sum_comm, len]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ a => by simp only [round_at (mem_range.1 a)]))
  intro k; induction k with
  | nil => exact fun _ _ _ h => Walk.pure ⟨nofun, h⟩
  | cons q k ih =>
    intro sub w r h; have m := sub (.head _); have own := List.fst_mem_of_mem_zipIdx m
    rw [List.flatMapM_cons]
    refine Walk.then (goes_sumTables f cards s tab small (r := fun θ => r θ + (k.map (A · θ)).sum) (len ▸ List.snd_lt_of_mem_zipIdx m)
      (each _ own).1 (each _ own).2 (Deck.congr h fun _ => by simp only [List.map_cons, List.sum_cons, A]; ring)) fun l _ ⟨a, h⟩ =>
      Walk.then (ih (fun _ u => sub (.tail _ u)) _ (fun θ => r θ + worthOf l θ) (Deck.congr h fun _ => add_right_comm ..)) fun _ _ ⟨b, h⟩ =>
      Walk.pure ⟨List.forall_mem_append.2 ⟨fun y u => (a y u).imp_right (.imp fun _ => .imp_left (List.mem_flatten_of_mem own)), b⟩,
        Deck.congr h fun _ => by simp [worthOf, add_assoc]⟩
end Readable.Direct.Thd
