-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One world has the short and long tensors of a batch of long requests. -/
import Chain.Labels
import Chain.Unread
import KL.FarFitted
import Chain.EndsFit
import Chain.DoorInside
import Dyadic.Worlds
import Dyadic.Firm
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Far Roll Readable.Chain
open Readable.Model (layers)
open Bf16 (exactly normRules streamEx secondRules middles)
variable [M : Readable.Far] (i : ℕ)
local notation "K" => M.setting
local notation "Z" => M.frame
/-- The public tensors are those of a small world. -/
def Known' (W : Spec.World) : Prop := ∃ V, Far.Known K slotted default V ∧ ∀ n : Nm, n.kind = .data → W n = V n
/-- Three short forms of weights. -/
def Shorts (W : Spec.World) : Prop := (exactly ((Far.common Z slotted i).take 3)).Hold W
def sumKeys := ["pairs/total", "pairs/other", "pairs/mix"]
/-- The names that tables and stored tensors may take. -/
def Vacant (n : Nm) : Prop := Free n ∧ n.key ∉ sumKeys ++ ["pairs/hi", "pairs/more", "turn_q/short", "heat/short", "sources/bit"]
/-- **What is known ahead of all tables.** -/
structure Footed (W : Spec.World) : Prop extends Grounded far.near far.late.data W where
  (more : Valued far.late.longData W) (shorts : ∀ i < layers, Shorts i W)
def mixed : Spec.Dy := (queryWords K Z slotted i).field "factor" * .two (-24) * mix Z slotted i
def farSites (z : Spec.Dy) : List (Bool × Bf16.Site × Spec.Dy) :=
  [(false, values Z slotted i, Bf16.times Z i (Bf16.first Z batch i z) "v" (Bf16.channel (Bf16.Frame.source Z))),
    (false, queries Z slotted i, querySum Z slotted i), (false, keys Z slotted i, keySum Z slotted i), (true, mixes Z slotted i,
        mixed i)]
/-- What attention declares ahead of the bounds. -/
def farParts (z : Spec.Dy) : List Spec.Both := (farSites i z).map (fun q => q.2.1.rules q.2.2) ++
  [exactly ((Far.given Z slotted i z).take 2), (queryWords K Z slotted i).rules, exactly (means K Z slotted i),
    { plain := tieRules K Z slotted i }, exactly ((Far.common Z slotted i).drop 3)]
abbrev Bodied (W : Spec.World) : Prop := let z := streamEx Z batch i
  (normRules Z batch i "norm1" "numbers1" z).Hold W ∧ (heldRules K Z slotted i).Hold W ∧
    ∀ R ∈ farParts i z ++ (middlePlate Z slotted i z).loose :: secondRules Z batch i, R.Hold W
/-- **The exact rules on what is committed.** -/
structure Committed (W : Spec.World) : Prop where
  body : ∀ i < layers, Bodied i W
  last : (normRules Z batch 0 "last/norm" "last/numbers" (streamEx Z batch layers)).Hold W
  chosen : (far.logitRule "chosen" far.near.ownLine (far.S.atNext Bf16.Whole.unused)).Hold W ∧ (exactly far.near.lookups).Hold W
  clear : (far.logitRule "clear" (far.near.lineOf "head/lines" (.num far.S.clear)) (Bf16.Whole.unused (.num far.S.clear))).Hold W
  (turns : ∀ j < far.turns, (far.turnExact j).Hold W) (probes : ∀ i ≤ layers, (far.probeExact i).Hold W)
variable {i} [S : Lengthy] {W W' : Spec.World} {w g : Tensors} {P : Pairs} {T : Arrays → Prop}
instance : Chain.Seated := ⟨S.seats ▸ S.ok.2.1, S.flat⟩
/-- What holds also of blank weights. -/
structure Ahead (W : Spec.World) : Prop where
  (dated : Dated far.late.data W) (long : Valued far.late.longData W) (lacks : Lacks W) (shorts : ∀ i < layers, Shorts i W)
theorem Footed.ahead (h : Footed W) : Ahead W := ⟨h.dated, h.more, h.unused, h.shorts⟩
omit S in
theorem Shorts.congr (h : Shorts i W) (s : ∀ k ∈ ["turn_q/short", "heat/short", "sources/bit", "turn_q", "heat", "heard"],
    W' ⟨.long, i, k⟩ = W ⟨.long, i, k⟩) : Shorts i W' := fun e o => Bf16.exactly_of <| by
  simpa [Far.common, Bf16.exactly, Bf16.picks, Bf16.weights, Bf16.long, Dy.val_leaf, s] using (h e o).2.1
omit S in
theorem long_taken : ∀ q ∈ far.late.longData, q.1.kind = .long ∧ q.1.key ∈ dataKeys ++ ["pairs/hi", "pairs/more"] := fun q m =>
  ⟨(far_longs _).kind q m, Far.Whole.long_keys _ (List.mem_map_of_mem m)⟩
omit M S in
theorem not_vacant {k} (m : k ∈ dataKeys ++ ["pairs/hi", "pairs/more"] ++ ["turn_q/short", "heat/short",
    "sources/bit"] ++ weightKeys) :
    ¬Vacant ⟨.long, i, k⟩ := by simp only [Vacant, Free, List.mem_append, reduceCtorEq, List.mem_cons] at *; tauto
theorem Ahead.congr' (h : Ahead W) (s : ∀ n, n.kind ≠ .cell → ¬Vacant n → W' n = W n) : Ahead W' :=
  ⟨h.1.imp fun _ => .imp_right fun u n a b => (s n a (by simp [Vacant, a, b])).trans (u n a b),
    fun ⟨⟨_, _, _⟩, _⟩ m l k => by
      obtain ⟨rfl, u⟩ := long_taken _ m; rw [s ⟨.long, _, _⟩ nofun (not_vacant (by simp only [List.mem_append, u, true_or])),
          h.long _ m l k],
    fun e o => by
      simpa only [Bf16.weights, Bf16.long, Dy.val_leaf, s ⟨.long, 0, "head/unused"⟩ nofun (not_vacant (by decide))] using
          h.lacks e o,
    fun i lt => (h.shorts i lt).congr fun k m => s _ nofun (not_vacant (by revert k; decide))⟩
theorem Ahead.congr (h : Ahead W) (s : ∀ n, ¬Vacant n → W' n = W n) : Ahead W' := h.congr' fun n _ => s n
theorem Footed.congr' (h : Footed W) (s : ∀ n, n.kind ≠ .cell → ¬Vacant n → W' n = W n) : Footed W' := have := h.ahead.congr' s
  ⟨h.toGrounded.congr fun n u => s n (u <| .inl ·) (u ·.1), this.long, this.shorts⟩
theorem Footed.congr (h : Footed W) (s : ∀ n, ¬Vacant n → W' n = W n) : Footed W' := h.congr' fun n _ => s n
theorem Footed.owning (h : Footed W) (a) : Footed (owning W a) := ⟨h.toGrounded.owning (coherent_far S.ok).kind a,
  fun q m => owning_off (n := q.1) (by simp [long_taken q m]) ▸ h.more q m, fun i lt => (h.shorts i lt).congr fun _ _ => rfl⟩
theorem known_of (h : Spec.Based far.late.data W) : Far.Known K slotted default W := S.seats ▸ known (h.mono fun q m => by
  simp only [Far.Whole.late, show far.packed = false from S.flat, Far.Whole.data, Far.Whole.layout, Bool.false_eq_true, if_false,
    List.mem_append] at m ⊢; tauto)
theorem Ahead.known (h : Ahead W) : Known' W := h.1.imp fun _ => .imp known_of fun u n e => u n (by simp [e]) (by simp [e])
theorem Footed.known (h : Footed W) : Known' W := h.ahead.known
theorem Footed.small (h : Footed W) (small : ∀ n l, n.kind ≠ .long → 2 * |W n l| < Spec.prime) : Far.Known K slotted default W :=
  have k := (coherent_far S.ok).kind
  (known_of (W := fun n => if n.kind = .long then 0 else W n) ⟨fun n l => by split; exacts [by simp [prime_val], small n l ‹_›],
    fun q m => by rw [if_neg (by simp [k q m])]; exact h.valued k q m⟩).beside fun _ u => (if_neg u).symm
omit S in
theorem near_sub : far.near.late.longData ⊆ far.late.longData := fun q m => by
  simp only [Far.Whole.late, Bf16.Whole.late, Far.Whole.bodyLong, Far.longData, List.mem_append] at m ⊢; tauto
/-- The weights that a long tensor holds, and the bits that it drops. -/
def fullForm (key : String) : String × ℕ :=
  ([("turn_q/short", "turn_q", 16), ("heat/short", "heat", 117), ("sources/bit", "heard", 133)].lookup key).getD (key, 0)
open Classical in
def farWorld (w g y : Tensors) : Spec.World := fun n => if n.kind ≠ .long then baseWorld far.late.data w g 0 n else
  if a : ∃ q ∈ far.late.longData, q.1 = n then a.choose.2.2 else if n.key ∈ sumKeys then y n.layer n.key
  else fun l => (Spec.limbed fun h => w n.layer (fullForm n.key).1 (l ++ [h])) / 2 ^ (fullForm n.key).2
section
omit S
variable {y : Tensors} {k : String}
theorem farWorld_long : Valued far.late.longData (farWorld w g y) := fun q m l _ => by
  have a : ∃ x ∈ far.late.longData, x.1 = q.1 := ⟨q, m, rfl⟩
  rw [farWorld, if_neg (by simp [long_taken q m]), dif_pos a, (far_longs _).same _ a.choose_spec.1 q m a.choose_spec.2]
theorem farWorld_off (m : k ∉ dataKeys ++ ["pairs/hi", "pairs/more"]) : farWorld w g y ⟨.long, i, k⟩ = if k ∈ sumKeys then y i k
    else fun l => (Spec.limbed fun h => w i (fullForm k).1 (l ++ [h])) / 2 ^ (fullForm k).2 := by
  rw [farWorld, if_neg (by simp), dif_neg fun ⟨x, u, v⟩ => m (by simpa only [v] using (long_taken x u).2)]
theorem farWorld_sum (m : k ∈ sumKeys) : farWorld w g y ⟨.long, i, k⟩ = y i k :=
    (farWorld_off (by revert k; decide)).trans (if_pos m)
theorem farWorld_limbs (m : k ∈ weightKeys) (l) : farWorld w g y ⟨.long, i, k⟩ l = Spec.limbed fun h => w i k (l ++ [h]) := by
  rw [farWorld_off (by revert k; decide), if_neg (by revert k; decide), show fullForm k = (k, 0) by revert k; decide]; simp
theorem farWorld_shorts (h : ∀ e, Ok e → ∀ q ∈ Far.shapes Z i, ∀ p ∈ [("turn_q", 117), ("heat", 16), ("heard", 0)], q.1 = p.1 →
    Bf16.Grid p.2 (Bf16.numbers w i q.1 (vals e q.2))) : Shorts i (farWorld w g y) := fun e o => by
  have one k x (p := 133 - (fullForm k).2) (m : ((fullForm k).1, x) ∈ Far.shapes Z i := by
        simp [fullForm, List.lookup, Far.shapes, Bf16.shapes, Bf16.farShapes])
      (u : (k ∉ dataKeys ++ ["pairs/hi", "pairs/more"] ∧ k ∉ sumKeys) ∧ (fullForm k).1 ∈ weightKeys ∧
        ((fullForm k).1, p) ∈ [("turn_q", 117), ("heat", 16), ("heard", 0)] ∧ (fullForm k).2 + p = 133 := by decide) :
      (Bf16.long i k x p - Bf16.weights i (fullForm k).1 x).val (farWorld w g y) e = 0 := by
    obtain ⟨z, v⟩ := h e o _ m _ u.2.2.1 rfl
    simp only [Dy.val_sub, Bf16.weights, Bf16.long, Dy.val_leaf, farWorld_limbs u.2.1, farWorld_off u.1.1, if_neg u.1.2]
    rw [Bf16.numbers_eq] at v; generalize Spec.limbed _ = c at *
    obtain rfl : c = z * 2 ^ (fullForm k).2 := by
      rw [← u.2.2.2, pow_add] at v; field_simp at v; rw [mul_comm]; exact_mod_cast v
    rw [Int.mul_ediv_cancel _ (by positivity), v, sub_self]
  exact Bf16.exactly_of (List.forall_mem_cons.2 ⟨one "turn_q/short" _, List.forall_mem_cons.2 ⟨one "heat/short" _,
    List.forall_mem_singleton.2 (one "sources/bit" _)⟩⟩)
end
theorem exists_blank : ∃ W, Ahead W ∧ (∀ n, n.kind = .guard → W n = 0) ∧ ∀ i, ∀ k ∈ weightKeys ++ sumKeys, W ⟨.long, i, k⟩ = 0 :=
  have z i k (m : k ∈ weightKeys) : farWorld 0 0 0 ⟨.long, i, k⟩ = 0 := funext fun l => by simp [farWorld_limbs m, Spec.limbed]
  ⟨farWorld 0 0 0, ⟨⟨_, baseWorld_based (coherent_far S.ok) (by simp [prime_val]) (by simp [prime_val]), fun _ _ u => if_pos u⟩,
    farWorld_long, fun _ _ => ⟨0, by simp [Bf16.weights, Bf16.long, Dy.val_leaf, z 0 "head/unused" (by decide)]⟩,
    fun _ _ => farWorld_shorts fun _ _ _ _ _ _ _ => ⟨0, by simp [Bf16.numbers]⟩⟩, by rintro ⟨_, _, _⟩ rfl; rfl,
    fun i => List.forall_mem_append.2 ⟨z i, fun _ => farWorld_sum⟩⟩
theorem exists_footed (a : ∀ i k l, 2 * |w i k l| < Spec.prime) (b : ∀ i k l, 2 * |g i k l| < Spec.prime) (f : far.Format w)
    (y : Tensors) : ∃ W, Footed W ∧ (W.weights = w ∧ W.guard = g) ∧ (∀ i k, W ⟨.cell, i, k⟩ = 0) ∧
    ∀ i, ∀ k ∈ sumKeys, W ⟨.long, i, k⟩ = y i k := by
  refine ⟨farWorld w g y, ⟨⟨⟨_, baseWorld_based (coherent_far S.ok) a b, fun _ _ u => if_pos u⟩,
      fun q m => farWorld_long q (near_sub m), f,
    fun q m l _ => farWorld_limbs (sets_are q m).1 l⟩, farWorld_long, fun i lt => farWorld_shorts ?_⟩, ⟨rfl, rfl⟩, fun _ _ => rfl,
    fun _ _ => farWorld_sum⟩
  rintro e o ⟨k, x⟩ m p u rfl; have ok := S.ok.2.1; have r := f.read lt ok.bound m
  have := (among_allowed ok.1.2.1 ok.bound r o ▸ allowed_is ..).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at u; obtain rfl | rfl | rfl := u; iterate 2 exact this
  rw [Bf16.numbers_eq]; obtain v | v := r.bit o ⟨rfl, rfl, rfl⟩ <;> erw [v]; exacts [⟨0, by simp⟩, ⟨1, by norm_num⟩]

/-! ## To the rules of the function, and back -/
section
open Roll.Far
omit S in
theorem solid_parts : let z := streamEx Z batch i
    All (Longly (solid false)) (farParts i z ++ (middlePlate Z slotted i z).loose :: secondRules Z batch i) := by
  simp only [farParts, farSites, List.map, Far.given, Far.common, List.take, List.drop]
  rw [show (queryWords K Z slotted i).rules = _ from apply_ite Bf16.Words.rules ..]
  solidly lets_rules lets_streamEx lets_tieRules lets_secondRules
variable (same : ∀ n : Nm, solid false n.kind n.key → W' n = W n)
include same
theorem Committed.alike (h : Committed W) : Committed W' := by
  have k {R} (r : Longly (solid false) R) (h : R.Hold W) : R.Hold W' := h.alike same r.reads
  refine ⟨fun i lt => have b := h.body i lt; ⟨k ?_ b.1, b.2.1.alike same lets_heldRules.only, fun R m => k (solid_parts.1 R m)
      (b.2.2 R m)⟩,
    k ?_ h.last, h.chosen.imp (k ?_) (k ?_), k ?_ h.clear, fun j lt => k ?_ (h.turns j lt), fun j lt => k ?_ (h.probes j lt)⟩
  iterate 2 exact lets_normRules lets_streamEx (by decide +kernel) (by decide +kernel) (by decide +kernel)
  all_goals clear * -; generalize far = X; solidly lets_rules lets_atRow lets_levels
theorem pairs_alike : (P.Of W i → P.Of W' i) ∧ (P.Summed W i → P.Summed W' i) := by
  have c k key (m : solid false k key := by decide +kernel) := same ⟨k, i, key⟩ m
  refine ⟨fun h u => ?_, ?_⟩
  · replace h := h (u.alike (fun n m => (same n m).symm) Roll.Far.lets_heldRules.only); unfold Chain.Codes Cell.bits liveAt onAt farAt
      at *
    simpa only [Far.rows, Far.codes, Far.queries, Bf16.queries, Far.keys, Bf16.site, c .cell "copies", c .cell "rows",
      c .cell ("q" ++ "_codes"), c .cell ("k" ++ "_codes")] using h
  · unfold Pairs.Summed seenIn onAt
    simp only [Far.total, revived, mix, Bf16.long, Dy.leaf, Ex.val_leaf, c .cell "copies", c .long "pairs/total",
        c .long "pairs/other",
      c .long "pairs/mix", same ((values Z slotted i).name "value") (solid_slash (.inl (by decide))), imp_self]
end
theorem Footed.spelled' (h : Footed W) (lt : i < layers) : (Bf16.spelledOut i (Far.shapes Z i)).Hold W := fun e o =>
  ⟨⟨nofun, nofun, nofun⟩, nofun, nofun, List.forall_mem_map.2 fun q m => ((forall_sets (P := fun i k x =>
    W ⟨.long, i, k⟩ (vals e x) = Spec.limbed fun h => W ⟨.weight, i, k⟩ (vals e x ++ [h]))).1
    fun q m => h.limbs q m _ (vals_le o (List.forall₂_refl _))).1 i lt q (by
      erw [Bf16.words, if_pos S.ok.2.1.bound]; exact List.mem_append.2 ((List.mem_append.1 m).imp_left List.mem_of_mem_filter))⟩
omit M S in
theorem holds_exactly {l} : (Bf16.exactly l).Hold W ↔ ∀ z ∈ l, ∀ e, Ok e → z.val W e = 0 :=
  ⟨fun h z m e o => (h e o).2.1 z m, fun h e o => Bf16.exactly_of (h · · e o)⟩
omit M S in
theorem holds_plain {R} : Spec.Both.Hold { plain := R } W ↔ R.Hold W := ⟨fun h e o => (h e o).1, fun h e o => ⟨h e o, nofun,
    nofun, nofun⟩⟩
omit M S in
theorem holds_single {s z} : (Bf16.single s z).loose.Hold W ↔ (s.rules z).Hold W := holds_all.trans
  ⟨(· _ (.head _)), fun h => List.forall_mem_cons.2 ⟨h, List.forall_mem_singleton.2 (holds_exactly.2 nofun)⟩⟩
omit M S in
theorem unread_of {s : Bf16.Site} {z} (h : (s.rules z).Hold W) : (unread s z).Hold W := fun e o => ⟨(h e o).1,
  fun a m => (h e o).2.1 a (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx m)), (h e o).2.2, (h e o).2.3⟩
theorem Footed.exact (h : Footed W) (x : Committed W) (p : ∀ i < layers, ∀ R ∈ pairRules K Z slotted i, R.Hold W) :
    far.exact.Hold W := by
  have := h.spelled.2
  simp only [Far.Whole.exact, Far.Whole.body, Far.bodyRules, Far.Whole.tokenExact, S.seats, holds_all, List.cons_append,
      List.forall_mem_cons,
    List.forall_mem_append, List.forall_mem_map, List.mem_range]
  refine ⟨⟨this.1, x.last, fun i lt => ?_⟩, ⟨this.2, x.chosen.1, x.chosen.2, nofun⟩, x.turns, ?_⟩; swap
  · split; · nofun
    exact List.forall_mem_cons.2 ⟨x.clear, List.forall_mem_map.2 fun i m => x.probes i (Nat.le_of_lt_succ (List.mem_range.1 m))⟩
  obtain ⟨a, -, b⟩ := x.body i lt; replace p := p i lt; have s := h.shorts i lt
  simp only [Far.layerRules, earlyRules, lateRules, pairRules, farParts, farSites, Shorts, Far.given, Far.common, holds_all,
      holds_exactly,
    List.map, List.take, List.drop, List.cons_append, List.nil_append, List.forall_mem_cons, valuePlate, holds_single] at b p s ⊢
  obtain ⟨v, q, k, o, b, t, m, -, c, r⟩ := b
  exact ⟨h.spelled' lt, a, ⟨b.1, b.2.1, s.1, s.2.1, s.2.2.1, c⟩, unread_of q, unread_of k, v, p.1, p.2.1, p.2.2.1, p.2.2.2.1,
      p.2.2.2.2.1,
    t, p.2.2.2.2.2.1, m, o, r⟩
theorem more_at (h : far.more.Hold W) (lt : i < layers) :
    ∀ R ∈ attentionMore K Z slotted i (streamEx Z batch i) ++ Bf16.secondMore Z batch i, R.Hold W := fun R m =>
  ((h.of_all (.head _)).of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 lt)))).of_all (S.seats ▸ m)
theorem of_exact (q : far.question ≠ 0) (x : far.exact.Hold W) (y : far.more.Hold W) : Committed W ∧ ∀ i < layers,
    ((∀ R ∈ pairRules K Z slotted i, R.Hold W) ∧ (hotSums K Z slotted i).Hold W) ∧ Shorts i W := by
  simp only [Far.Whole.exact, Far.Whole.body, Far.bodyRules, Far.Whole.tokenExact, S.seats, holds_all, List.cons_append,
      List.forall_mem_cons,
    List.forall_mem_append, List.forall_mem_map, List.mem_range, if_neg q] at x
  obtain ⟨⟨-, last, body⟩, ⟨-, a, b, -⟩, turns, clear, probes⟩ := x
  have all i (lt : i < layers) : Bodied i W ∧ ((∀ R ∈ pairRules K Z slotted i, R.Hold W) ∧ (hotSums K Z slotted i).Hold W) ∧
      Shorts i W := by
    have b := body i lt; have m n {R} (u : _[n]? = some R) := more_at y lt R (List.mem_append_left _ (List.mem_of_getElem? u))
    have t := @tie_of K Z slotted W i
    simp only [Bodied, Chain.Tied, Far.layerRules, earlyRules, lateRules, pairRules, farParts, farSites, Shorts, Far.given,
        Far.common, holds_all,
      holds_exactly, List.map, List.take, List.drop, List.cons_append, List.nil_append, List.forall_mem_cons, valuePlate,
          holds_single] at b t ⊢
    obtain ⟨-, a, ⟨b, c, d, e, f, g⟩, -, -, v, n, u, q, k, s, w, z, p, o, r⟩ := b
    exact ⟨⟨a, held_of (holds_plain.1 n) s, v, m 0 rfl, m 1 rfl, o, ⟨b, c, nofun⟩, w, p, holds_plain.2 (t ⟨q, k, nofun⟩), g, r⟩,
      ⟨⟨n, u, q, k, s, z, nofun⟩, holds_plain.1 (m 13 rfl)⟩, d, e, f, nofun⟩
  exact ⟨⟨(all · · |>.1), last, ⟨a, b⟩, clear, turns, fun i le => probes i (Nat.lt_succ_of_le le)⟩, (all · · |>.2)⟩
theorem Footed.high (h : Footed W) : Valued ((longData K Z slotted).rtake 2) W := fun q m =>
  h.more q (List.mem_append_left _ (S.seats ▸ List.mem_of_mem_drop m :))
/-- W with small cells. -/
abbrev trimmed (W : Spec.World) : Spec.World := fun n => if n.kind = .long then W n else fun l => centred (W n l)
section
variable (h : Footed W) (small : ∀ i key l, plain .cell key → 2 * |W ⟨.cell, i, key⟩ l| < Spec.prime) (of : ∀ i < layers,
    P.Of W i)
include h small
theorem Footed.trims (n) (c : n.kind = .cell → plain .cell n.key) : trimmed W n = W n :=
    ite_eq_left_iff.2 fun a => funext fun l =>
  centred_eq <| by
    by_cases z : n.kind = .cell; · obtain ⟨_, _, _⟩ := n; cases z; exact small _ _ _ (c rfl)
    obtain ⟨V, B, u⟩ := h.dated; exact u n z a ▸ B.1 n l
theorem Footed.trimmed : Footed (trimmed W) ∧ Far.Known K slotted default (trimmed W) :=
  have f := h.congr' fun n u _ => h.trims small n (absurd · u)
  ⟨f, f.small fun n l a => by simp only [Dy.trimmed, if_neg a, centred_small]⟩
include of
theorem Footed.tame (held : ∀ i < layers, (heldRules K Z slotted i).Hold W) : P.Tame :=
  have s n m := h.trims small n (solid_kept m).1.2
  tame_of (h.trimmed small).2 (fun i lt => (pairs_alike s).1 (of i lt)) fun i lt =>
      (held i lt).alike s Roll.Far.lets_heldRules.only
/-- **Soundness.** -/
theorem Footed.serves (x : Committed W) (t : P.Tabled) (s : ∀ i < layers, P.Summed W i) (r : ∀ a, T a →
    far.rules.Hold (Direct.owning W a)) :
    ServesIf (far.exact.Met far.late.longData) far.late.toBranch W.weights W.guard T := by
  have e n m := h.trims small n (solid_kept m).1.2; obtain ⟨f, k⟩ := h.trimmed small; replace x := x.alike e
  obtain ⟨V, same, k, p⟩ := pairRules_of k f.high (fun i lt => (pairs_alike e).1 (of i lt)) (fun i lt => ⟨(x.body i lt).2.1,
    holds_plain.1 ((x.body i lt).2.2 _ (by simp [farParts])), (pairs_alike e).2 (s i lt)⟩) t
  replace f := f.congr' fun n c u => same n fun z => u <| by
    obtain ⟨a, b⟩ := of_decide_eq_true ((if_neg c).symm.trans z); rw [Vacant, Free, a, b]; decide
  have d := (coherent_far S.ok).kind; have R := Roll.Far.tabular_rules (X := far)
  refine ⟨fun n => if n.kind = .long then 0 else V n, funext₂ fun i j => (same ⟨.weight, i, j⟩ nofun).trans (e _ rfl),
    funext₂ fun i j => (same ⟨.guard, i, j⟩ nofun).trans (e _ rfl), fun a u => ⟨⟨based_owning d ⟨fun n l => ?_, fun q m => ?_⟩ a,
    Rules.Hold.alike (W := fun n l => centred (Direct.owning W a n l)) (fun n m => funext fun l => ?_) R.only fun e o => ?_⟩,
    (far_longs _).met (fun _ => owning_off) ⟨V, ⟨fun _ c => (if_neg c).symm, f.more⟩,
        f.exact (x.alike fun n m => same n (solid_kept m).1.1) p⟩⟩⟩
  · split; · simp [prime_val]
    by_cases z : n.kind = .cell; · obtain ⟨_, _, _⟩ := n; cases z; exact k.small ..
    rw [same n (by simp [Unkept, *]), Dy.trimmed, if_neg ‹_›]; exact centred_small _
  · rw [if_neg (by simp [d q m])]; exact f.valued d q m
  · unfold Direct.owning; split; · exact (centred_eq (valMinAbs_small _)).symm
    simp only [if_neg (tabular_kept m).2, same n (tabular_kept m).1, Dy.trimmed]
  exact ⟨fun z m => Int.modEq_zero_iff_dvd.1 ((val_centred z e).trans (Int.modEq_zero_iff_dvd.2 ((r a u e o).zero z m))),
    fun q m j c => ((r a u e o).bits q m j c).imp (congrArg centred) (congrArg centred), fun q m => (R.3.1 q m).elim⟩
end
theorem limbs_of (x : far.exact.Hold W) {e} (o : Ok e) : ∀ q ∈ far.near.sets, solid true .long q.key →
    W ⟨.long, q.layer, q.key⟩ (vals e q.ixs) = Spec.limbed fun h => W ⟨.weight, q.layer, q.key⟩ (vals e q.ixs ++ [h]) := by
  have body := x.of_all (.head _)
  refine (forall_sets (P := fun i k x => solid true .long k →
    W ⟨.long, i, k⟩ (vals e x) = Spec.limbed fun h => W ⟨.weight, i, k⟩ (vals e x ++ [h]))).2
    ⟨fun i lt q m z => ((body.of_all (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 lt))))).of_all (.head _) e o).2.3 _
      (List.mem_map_of_mem ?_), List.forall_mem_append.2 ⟨fun q m _ => (body.of_all (.head _) e o).2.3 _ (List.mem_map_of_mem m),
      fun q m _ => ((x.of_all (.tail _ (.head _))).of_all (.head _) e o).2.3 _ (List.mem_map_of_mem m)⟩⟩
  erw [Bf16.words, if_pos S.ok.2.1.bound] at m
  exact List.mem_append.2 ((List.mem_append.1 m).imp_left (List.mem_filter.2 ⟨·, decide_eq_true (of_decide_eq_true z).1⟩))
/-- **The way back.** -/
theorem of_serves_far (q : far.question ≠ 0) (h : ServesIf (Beyond far.late far.more) far.late.toBranch w g T) (f :
    far.Format w) {a₀} (s : T a₀) :
    ∃ W : Spec.World, (W.weights = w ∧ W.guard = g) ∧ Footed W ∧ (∀ n l, n.kind ≠ .long → 2 * |W n l| < Spec.prime) ∧
    (∀ a, Committed (owning W a) ∧ far.exact.Hold (owning W a) ∧ far.more.Hold (owning W a)) ∧ (∀ a, T a →
        far.rules.Hold (owning W a)) ∧
    ∀ a, ∀ P : Pairs, (∀ i < layers, P.Of (owning W a) i) → P.Tabled ∧ ∀ i < layers, P.Summed (owning W a) i := by
  obtain ⟨V, rfl, rfl, h⟩ := h; obtain ⟨⟨B, -⟩, L, A, x, y⟩ := h _ s
  obtain ⟨W, v, v'⟩ : ∃ W : Spec.World, (∀ n, solid true n.kind n.key → W n = L n) ∧ ∀ n, ¬solid true n.kind n.key →
      W n = fun l => Spec.limbed fun h => V ⟨.weight, n.layer, n.key⟩ (l ++ [h]) :=
          ⟨fun n => if solid true n.kind n.key then _ else _,
    fun _ a => if_pos a, fun _ a => if_neg a⟩
  have u n (a : n.kind ≠ .long) : W n = owning V a₀ n := (v n (by
    revert a; cases n.kind <;> first | exact fun _ => rfl | exact fun a => (a rfl).elim)).trans (A.same n a)
  have ws : W.weights = V.weights := funext₂ fun i k => u ⟨.weight, i, k⟩ nofun
  have long : Valued far.late.longData W := fun q m => by
    obtain ⟨a, b⟩ := long_taken q m; rw [v _ (by rw [a]; generalize q.1.key = k at b; revert k; decide +kernel)]; exact A.data q m
  obtain ⟨c, p⟩ := of_exact q x y
  have F : Footed W := ⟨⟨⟨_, B, fun n _ => u n⟩, fun q m => long q (near_sub m), ws ▸ f, fun q m l c => by
    by_cases z : solid true .long q.key; swap; · rw [u ⟨.weight, _, _⟩ nofun]; exact congrFun (v' ⟨.long, _, _⟩ z) l
    obtain ⟨e, o, rfl⟩ := Bf16.Mix.exists_vals (sets_are q m).2.1 (sets_are q m).2.2 c
    rw [v ⟨.long, _, _⟩ z, v ⟨.weight, _, _⟩ rfl, limbs_of x o q m z]⟩, long,
    fun i lt => (p i lt).2.congr fun k m => v ⟨.long, i, k⟩ (show solid true .long k by revert k; decide +kernel)⟩
  have small n l (a : n.kind ≠ .long) : 2 * |W n l| < Spec.prime := by rw [u n a]; exact B.1 n l
  have all a : far.exact.Hold (owning W a) := (far_longs far).exact _ _ (fun _ => owning_off) (F.exact
    (c.alike fun n m => v n (solid_kept m).2) fun i lt R m => Roll.Far.pairRules_alike v R m ((p i lt).1.1 R m))
  have more a : far.more.Hold (owning W a) := (far_longs far).more _ _ (fun _ => owning_off) (y.alike v Roll.Far.lets_more.reads)
  refine ⟨W, ⟨ws, funext₂ fun i k => u ⟨.guard, i, k⟩ nofun⟩, F, small, fun a => ⟨(of_exact q (all a) (more a)).1, all a, more a⟩,
    fun a s => Rules.Hold.alike (fun n c => funext fun l => ?_) Roll.Far.tabular_rules.only (h a s).1.2, fun a P o => of_pairRules
      ((F.owning a).small fun n l z => ?_) (F.owning a).high o ((of_exact q (all a)
          (more a)).2 · · |>.1)⟩ <;> unfold owning <;> split
  exacts [rfl, by rw [u n (tabular_kept c).2, owning_off ‹_›], valMinAbs_small _, small n l z]
theorem firm_long (h : far.more.Hold W) (lt : i < layers) : (∀ q ∈ farSites i 0, Firmly W q.1 q.2.1) ∧
    ∀ q ∈ (@layerSites batch.reach Z batch i).drop 5, Firmly W q.1 q.2 := by
  have e : Bf16.Frame.hidden Z i = 0 := by
    have := (of_decide_eq_true S.supported).2.2.1; simp only [List.append_eq_nil_iff] at this; simp [Bf16.Frame.hidden, this]
  have := more_at h lt
  simp only [attentionMore, Bf16.secondMore, if_pos e, Bf16.expertMore, valuePlate, middlePlate, Bf16.expertPlates, Bf16.single,
      Bf16.double,
    List.map, List.cons_append, List.nil_append, List.flatMap_cons, List.forall_mem_cons, layerSites, farSites,
        List.drop] at this ⊢
  obtain ⟨-, -, q, k, s, m, o, -, -, a, b, c, f, -, -, u, v, g, x, y, z, r, t, -⟩ := this
  have w {a b : ℕ} : a ≤ a ∧ 0 + b ≤ b := by omega
  open Bf16 hiding queries keys values in
  exact ⟨⟨firmly c s (w := w), firmly a q (w := w), firmly b k (w := w), firmly_hashed (o.of_all (.head _)), nofun⟩,
    firmly f m, firmly_hashed (g.of_all (.head _)), firmly y (u.of_all (.head _)),
    firmly z (u.of_all (.tail _ (.head _))), firmly r (v.of_all (.head _)), firmly t (v.of_all (.tail _ (.head _))),
    firmly_hashed (x.of_all (.head _)), nofun⟩
end Readable.Direct.Dy
