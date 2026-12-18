-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysTold.lean: a verifier of bits who learns some bits or flags and a policy's (spec/ENDS.md, section 10; functions/ends/stated.py). -/
import KL.BridgeOk
import KL.ModelPackKit
import KL.SpecParts
import Language.SafeguardMeaning
namespace KL.Says
open Finset Function Spec Ends Model Bridge
open StatementLanguage (Policy)
variable (S : Model) (place : String → ℕ)
def entry (key : String) (r : Ix) (more : List Ix := []) : Cell := ⟨cell key, .on [S.card] :: .on [S.slot] :: r :: more⟩
def flagAt (b : ℕ) (r : Ix) : Ex := (entry S "safeguard/verdict" r [.num b]).plane S.verdictBits
/-- A sum of so many bits, the rules that make them, and the number of the next table. -/
structure Sum where
  (sum : Ix → Ex) (count : ℕ) (rules : Rules) (next : ℕ)
@[simp] def leaves : Policy → ℕ | .not a => leaves a | .and a b | .or a b => leaves a + leaves b | _ => 1
def needs : Policy → ℕ → ℕ | .and .., n => n | _, _ => 1
def Sum.table (x : Sum) (least : ℕ) : Sum := let key := "safeguard/policy" ++ x.next.repr; let k := x.count.size
  ⟨fun r => (entry S key r).plane k, 1, x.rules ++ lay (entry S key (.on [S.row])) (k + 1) (x.sum (.on [S.row]) - .num least + power k), x.next + 1⟩
def Sum.close (x : Sum) (p : Policy) : Sum := if p matches .and .. | .or .. then x.table S (needs p x.count) else x
def Sum.add (x y : Sum) : Sum := ⟨fun r => x.sum r + y.sum r, x.count + 1, x.rules ++ y.rules, y.next⟩
/-- A chain of and, or of or, has one table. -/
def summed : Policy → ℕ → Sum
  | .constant b, n => ⟨fun _ => .num b.toNat, 1, {}, n⟩ | .bit name, n => ⟨flagAt S (place name), 1, {}, n⟩
  | .not a, n => let y := (summed a n).close S a; { y with sum r := 1 - y.sum r }
  | .and a b, n => let x := summed a n; let x := if a matches .and .. then x else x.close S a; x.add ((summed b x.next).close S b)
  | .or a b, n => let x := summed a n; let x := if a matches .or .. then x else x.close S a; x.add ((summed b x.next).close S b)
def decided (p : Policy) (n : ℕ := 0) : Sum := if p matches .bit _ then (summed S place p n).table S 1 else (summed S place p n).close S p
/-- A bit by its name, or a formula. -/
def onePart (x : String ⊕ Policy) (n : ℕ) : Sum := x.elim (fun a => summed S place (.bit a) n) (decided S place · n)
/-- Tables are numbered on. -/
def partsFrom : List (String ⊕ Policy) → ℕ → List Sum | [], _ => [] | x :: l, n => onePart S place x n :: partsFrom l (onePart S place x n).next
def pastParts : List (String ⊕ Policy) → ℕ → ℕ | [], n => n | x :: l, n => pastParts l (onePart S place x n).next
def unveilBy (said : Ix → Ex) : Ex := .sum S.card (.sum S.slot (if S.packed then .sum S.row (S.atRow 40 60 (fun u v => is v 0 * own "reveal" [.on [S.slot, S.card, u]]) * (said (.on [S.row]) - own "verdict" []))
  else own "reveal" [.on [S.slot, S.card]] * (said (.num 0) - own "verdict" [])))
/-- The terms of requests, and the form of the bit check's rule. -/
structure Seat where
  (terms : Terms) (form : (Ix → Ex) → Ex)
abbrev Seat.of : Seat := ⟨S.toTerms, unveilBy S⟩
abbrev halfSlot : Var := ⟨S.slots / 2 - 1, 84⟩
def early : Ex := .total ((List.range (S.slots / 2)).map (is S.slot))
theorem early_val (W e) : (early S).val W e = if e S.slot < S.slots / 2 then 1 else 0 := by simp [early, List.map_map, Function.comp_def, sum_map_range, eq_comm]
/-- With a classifier there is one bit more, and the later half of the slots tells 0. -/
def gated (a : Ix → Ex) (r : Ix) : Ex := if S.prompted.isSome then early S * a r else a r
def wide : ℕ := S.flags + S.prompted.isSome.toNat
def flagOf : Var := if S.prompted.isSome then ⟨S.flags, 86⟩ else S.flag
def allBits (r : Ix) : Ex := .total ((List.range (wide S)).map fun b => power b * flagAt S b r)
def spelt (l : List (Ix → Ex)) (r : Ix) : Ex := l.foldr (· r + 2 * ·) 0
def number (l : List Bool) : ℕ := l.foldr (·.toNat + 2 * ·) 0
/-- A table of what is told of each verdict of eight bits, as its difference. -/
def untold (table all : ℕ) : ℕ := table / 2 ^ (16 * all) % 2 ^ 16 ^^^ all
structure Telling where
  (shown : List String) (policy : Option Policy) (last : String) (flags : List Policy := [])
variable (K : Telling)
/-- The shown bits or flags, the policy's, and the highest. -/
def Telling.bits (bit : String → Bool) : List Bool := K.shown.map (Policy.named K.flags · |>.holds bit) ++ K.policy.toList.map (·.holds bit) ++ [bit K.last]
def Telling.items : List (String ⊕ Policy) := K.shown.map (fun x => (Policy.flagged K.flags x).elim (.inl x) .inr) ++ K.policy.toList.map .inr ++ [.inl K.last]
def Telling.parts : List Sum := partsFrom S place K.items 0
theorem Telling.bits_eq (bit) : K.bits bit = K.items.map (·.elim bit (·.holds bit)) := by
  simp only [bits, items, List.map_append, List.map_map]; congr 2; exact List.map_congr_left fun x _ => by unfold Policy.named; dsimp only [comp]; cases Policy.flagged K.flags x <;> rfl
abbrev heard : Nm := ⟨.own, 0, "verdict"⟩
def Telling.on (b : Branch) (A : Seat := .of S) : Branch :=
  { b with rules := .all ({ b.rules with zero := A.form (gated S (spelt ((K.parts S place).map (·.sum)))) :: b.rules.zero.filter (heard ∉ ·.names) } :: (K.parts S place).map (·.rules))
           IsRight w g prompt reply v := (request prompt reply).Valid A.terms ∧ ∃ all, b.IsRight w g prompt reply all ∧ v = number (K.bits (all.testBit <| place ·)) }
/-- Only the bit check's rule reads the verdict. -/
def Telling.ok (b : Branch) (A : Seat := .of S) : Prop := (∀ a ∈ b.rules.zero, heard ∈ a.names → a = A.form (gated S (allBits S))) ∧ heard ∉ b.rules.bits.map (·.1.table) ++ b.rules.within.map (·.1) ++ b.data.map (·.1) ∧
  (entry S "safeguard/verdict" (.on [S.row]) [.on [flagOf S]], S.verdictBits + 1) ∈ b.rules.bits ∧ ((S.flags = S.bits ∧ S.flags ≤ 96) ∧ (S.prompted.isSome → S.packed = false ∧ 2 ≤ S.slots)) ∧ K.shown.length ≤ 99 ∧ (∀ x ∈ K.items, leaves (x.elim .bit id) ≤ 2 ^ 20) ∧
  A.terms.question ≠ 0 ∧ 0 < S.cards ∧ 0 < S.spans ∧ S.rows = 32 * S.spans
instance Telling.decides {b A} : Decidable (K.ok S b A) := by unfold Telling.ok; infer_instance
variable {S place K} {W : World} {c s t : ℕ}
/-- The value at row t of a slot. -/
def Is (S : Model) (W : World) (c s t : ℕ) (f : Ix → Ex) (x : ℤ) : Prop := ∀ e r, e S.card = c → e S.slot = s → r.val e = t → (f r).val W e = x
theorem entry_is {key more k} : Is S W c s t (fun r => (entry S key r (more.map .num)).plane k) (W (cell key) (k :: c :: s :: t :: more)) := by
  rintro e r rfl rfl rfl; simp [entry, Cell.bits, vals, Ix.val, comp_def]
def Counts (S : Model) (W : World) (c s t : ℕ) (x : Sum) (least : ℕ) (most : ℕ) (P : Bool) : Prop := x.rules.Hold W → x.count ≤ most ∧ ∃ y, Is S W c s t x.sum y ∧ 0 ≤ y ∧ y ≤ x.count ∧ (P ↔ least ≤ y)
variable (h : c < S.cards ∧ s < S.slots ∧ t < S.rows)
include h
theorem Counts.table {x n m P} (k : Counts S W c s t x n m P) (few : n ≤ m ∧ 0 < m ∧ m ≤ 2 ^ 20) : Counts S W c s t (x.table S n) 1 m P := fun H => by
  obtain ⟨a, H⟩ := hold_append H; obtain ⟨a, y, v, k⟩ := k a
  have z := lay_at.1 (H _ (((ok_zero.update (v := S.card) (Nat.le_sub_one_of_lt h.1)).update (v := S.slot) (Nat.le_sub_one_of_lt h.2.1)).update (v := S.row) (Nat.le_sub_one_of_lt h.2.2)))
  rw [Ex.val_add, Ex.val_sub, v _ _ (by simp) (by simp) (by simp)] at z
  have z := top_bit z ((Nat.size_le.2 (show _ < 2 ^ 21 by omega)).trans (by omega)) (by simp only [Ex.val, abs_le]; omega)
  refine ⟨few.2.1, _, entry_is (more := []), ?_⟩
  simp [entry, Cell.bits, vals] at z; simp only [Sum.table, z, k]; split_ifs <;> omega
variable {bit : String → Bool} (hb : ∀ name, W (cell "safeguard/verdict") [S.verdictBits, c, s, t, place name] = (bit name).toNat)
include hb
theorem counts : ∀ p n, leaves p ≤ 2 ^ 20 → let x := summed S place p n; Counts S W c s t x (needs p x.count) (leaves p) (p.holds bit) ∧ (x.close S p).count = 1 ∧ Counts S W c s t (x.close S p) 1 (leaves p) (p.holds bit) := by
  intro p; induction p with intro n few
  | constant b => have : Counts S W c s t (summed S place (.constant b) n) 1 _ b := fun _ => ⟨(by simp : 1 ≤ leaves (Policy.constant b)), _, fun _ _ _ _ _ => rfl, by cases b <;> simp [summed]⟩; exact ⟨this, rfl, this⟩
  | bit a => have : Counts S W c s t (summed S place (.bit a) n) 1 _ (bit a) := fun _ => ⟨(by simp : 1 ≤ leaves (Policy.bit a)), _, entry_is (more := [_]), by rw [hb]; cases bit a <;> simp [summed]⟩; exact ⟨this, rfl, this⟩
  | not a ih =>
    obtain ⟨-, o, k⟩ := ih n few
    have : Counts S W c s t (summed S place (.not a) n) 1 (leaves (Policy.not a)) (!a.holds bit) := fun H => let ⟨m, y, v, k⟩ := k H
      ⟨m, 1 - y, fun e r i j l => by simp [summed, v e r i j l], by simp only [summed, o, Bool.not_eq_true', ← Bool.not_eq_true, k.2.2]; omega⟩
    exact ⟨this, o, this⟩
  | and a b iha ihb | or a b iha ihb =>
    intro x; simp at few
    suffices k : Counts S W c s t x _ _ _ from ⟨k, rfl, fun H => k.table h (by have := (k (hold_append H).1).1; have : 0 < x.count := Nat.succ_pos _; simp only [needs, leaves] at *; omega) H⟩
    obtain ⟨k, o, k'⟩ := iha n (by omega); intro H; obtain ⟨G, H⟩ := hold_append H
    obtain ⟨-, o', j⟩ := ihb _ (by omega); obtain ⟨m, z, w, j⟩ := j H; rw [o'] at j m
    simp only [x, summed, Sum.add, needs, Policy.holds, Bool.and_eq_true, Bool.or_eq_true, j] at G w ⊢
    split_ifs at G w ⊢ with q
    · obtain ⟨m, y, v, k⟩ := k G; cases a <;> cases q
      exact ⟨by simp at *; omega, y + z, fun e r i j l => by rw [Ex.val_add, v e r i j l, w e r i j l], by simp only [k.2.2, needs]; omega⟩
    · obtain ⟨m, y, v, k⟩ := k' G
      exact ⟨by simp at *; omega, y + z, fun e r i j l => by rw [Ex.val_add, v e r i j l, w e r i j l], by simp only [k.2.2]; omega⟩
theorem parts_are (few : ∀ x ∈ K.items, leaves (x.elim .bit id) ≤ 2 ^ 20) (H : ∀ x ∈ K.parts S place, x.rules.Hold W) : Is S W c s t (spelt ((K.parts S place).map (·.sum))) (number (K.bits bit)) := by
  have : List.Forall₂ (fun x P => x.count = 1 ∧ ∃ m, Counts S W c s t x 1 m P) (K.parts S place) (K.bits bit) := by
    rw [K.bits_eq, Telling.parts]; clear H; generalize K.items = l, 0 = n at few ⊢
    induction l generalizing n with | nil => exact .nil | cons x l ih => ?_
    refine .cons ?_ (ih _ fun _ m => few _ (.tail _ m)); have k := counts h hb _ n (few _ (.head _))
    obtain x | p := x; · exact ⟨rfl, _, k.1⟩
    simp only [onePart, _root_.Sum.elim_inr, id] at k ⊢; unfold decided; split_ifs with q; swap; exact ⟨k.2.1, _, k.2.2⟩
    cases p <;> cases q; exact ⟨rfl, _, k.1.table h (by simp [needs])⟩
  generalize K.parts S place = l, K.bits bit = l' at *; induction this with | nil => exact fun _ _ _ _ _ => rfl | @cons _ P _ _ a _ ih => ?_
  obtain ⟨o, _, a⟩ := a; obtain ⟨-, y, v, a⟩ := a (H _ (.head _)); intro e r i j k
  have := ih (fun x m => H x (.tail _ m)) e r i j k; simp only [spelt, number, List.map, List.foldr] at this ⊢
  rw [Ex.val_add, Ex.val_mul, v e r i j k, this]; cases P <;> simp at a ⊢ <;> omega
omit h hb
theorem unveil_is {i} (sz : 0 < S.cards ∧ 0 < S.spans ∧ S.rows = 32 * S.spans) (hi : i < (if S.packed then S.spans else 1) * (S.cards * S.slots)) : ∃ c s t, (c < S.cards ∧ s < S.slots ∧ t < S.rows) ∧ (S.packed = false → (i < S.cards * (S.slots / 2) ↔ s < S.slots / 2)) ∧
    ∀ W said x e, (∀ j, W ⟨.own, 0, "reveal"⟩ [j] = if j = i then 1 else 0) → Is S W c s t said x → (unveilBy S said).val W e = x - W heard [] := by
  obtain ⟨c, hc, s, hs, f, hf, rfl⟩ : ∃ c < S.cards, ∃ s < S.slots, ∃ f < if S.packed then S.spans else 1, i = (if S.packed then S.spans else 1) * (S.cards * s + c) + f :=
    ⟨_, Nat.mod_lt _ sz.1, _, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul hi), _, Nat.mod_lt i (by split <;> omega), by rw [Nat.div_add_mod, Nat.div_add_mod]⟩
  refine ⟨c, s, 32 * f, ⟨hc, hs, by split at hf <;> omega⟩, fun p => by
    simp only [p, Bool.false_eq_true, if_false, one_mul, Nat.lt_one_iff] at hf ⊢; rw [hf, add_zero, mul_comm S.cards (_ / 2), ← Nat.div_lt_iff_lt_mul sz.1, Nat.mul_add_div sz.1, Nat.div_eq_of_lt hc, add_zero], fun W said x e N v => sum_one (v := S.card) (d := c) (g := fun _ => _) (by simp only; omega) fun a ha => sum_one (v := S.slot) (d := s) (g := fun _ => _) (by simp only; omega) fun b hb => ?_⟩
  simp only at ha; split_ifs at hf N with p
  · rw [if_pos p]; refine sum_one (v := S.row) (d := 32 * f) (g := fun _ => _) (by simp only; omega) fun t ht => ?_
    have place (u) (hu : u < S.spans) : S.cards * S.spans * b + (S.spans * a + u) = S.spans * (S.cards * s + c) + f ↔ a = c ∧ b = s ∧ u = f := by
      rw [show S.cards * S.spans * b + (S.spans * a + u) = S.spans * (S.cards * b + a) + u by ring, digit_eq hu hf, digit_eq (by omega) hc]; tauto
    rw [Ex.val_mul, show (S.atRow ..).val W _ = if t = 32 * f ∧ a = c ∧ b = s then 1 else 0 from sum_one (v := S.spanAt 60) (d := f) (g := fun _ => _) (by simp only; omega) fun u hu => sum_one (v := placeAt 61) (d := 0) (g := fun _ => _) (by simp) fun k _ => by
      simp only at hu; simp [Ix.val_on, N, size_eq hc, size_eq hf, place u (by omega)]; split_ifs <;> first | rfl | omega]
    split_ifs <;> first | omega | rw [Ex.val_sub, v _ _ (by simpa) (by simpa) (by simpa)]; simp
  · obtain rfl : f = 0 := by omega
    simp [p, Ix.val_on, N, size_eq hc, slot_iff hc (show a < S.cards by omega), ite_and]; split_ifs <;> first | rfl | rw [v _ _ (by simpa) (by simpa) rfl]
/-- The rule reads one row for each bit check, on these data, and nothing for a client. -/
def Seat.Reads (A : Seat) (S : Model) (D : Data) (slots : ℕ) : Prop := (∀ W said e, (∀ l, W ⟨.own, 0, "reveal"⟩ l = 0) → (A.form said).val W e = 0) ∧
  ∀ i < slots, ∃ c s t, (c < S.cards ∧ s < S.slots ∧ t < S.rows) ∧ (S.prompted.isSome → (i < S.cards * (S.slots / 2) ↔ s < S.slots / 2)) ∧
    ∀ W said x e, Based D W → Ok e → (∀ j, W ⟨.own, 0, "reveal"⟩ [j] = if j = i then 1 else 0) → Is S W c s t said x → (A.form said).val W e = x - W heard []
theorem Telling.ok.reads {b D slots} (k : K.ok S b) (z : slots = (if S.packed then S.spans else 1) * (S.cards * S.slots)) : (Seat.of S).Reads S D slots :=
  ⟨fun W said e h => by cases p : S.packed <;> simp [unveilBy, p, atRow, Ex.sums, h], fun i lt => let ⟨c, s, t, a, half, r⟩ := unveil_is k.2.2.2.2.2.2.2 (z ▸ lt); ⟨c, s, t, a, fun y => half (k.2.2.2.1.2 y).1, fun W f x e _ _ => r W f x e⟩⟩
theorem Is.gated {f x} (v : Is S W c s t f x) (two : S.prompted.isSome → 2 ≤ S.slots) : Is S W c s t (gated S f) (if S.prompted.isSome ∧ S.slots / 2 ≤ s then 0 else x) := fun e r i j k => by
  unfold Says.gated; by_cases y : S.prompted.isSome; swap; · simp only [y, Bool.false_eq_true, if_false, false_and, v e r i j k]
  have := two y; rw [if_pos y, Ex.val_mul, v e r i j k]; simp [early_val, y, j]; split_ifs <;> first | rfl | omega
theorem flag_bit {b : Rules} (H : b.Hold W) (m : (entry S "safeguard/verdict" (.on [S.row]) [.on [flagOf S]], S.verdictBits + 1) ∈ b.bits) (h : c ≤ S.cards - 1 ∧ s ≤ S.slots - 1 ∧ t ≤ S.rows - 1) {j} (lt : j < wide S) :
    let x := W (cell "safeguard/verdict") [S.verdictBits, c, s, t, j]; x = (decide (x = 1)).toNat := by
  have := (H _ ((((ok_zero.update (v := S.card) h.1).update (v := S.slot) h.2.1).update (v := S.row) h.2.2).update (v := flagOf S) (i := j) (by unfold flagOf wide at *; split <;> simp_all <;> omega))).bits _ m _ (Nat.lt_succ_self _)
  unfold flagOf at this; split at this <;> simp [entry, Cell.bits, vals] at this <;> rcases this with k | k <;> simp [k]
theorem all_is {β : ℕ → Bool} (F : ∀ j < wide S, W (cell "safeguard/verdict") [S.verdictBits, c, s, t, j] = (β j).toNat) : Is S W c s t (allBits S) (Nat.ofBits fun j : Fin (wide S) => β j) := fun e r i j k => by
  have (n) (o : n < wide S) := (entry_is (W := W) (more := [n]) e r i j k).trans (F n o)
  rw [allBits, Ex.val_total, List.map_map, sum_map_range, sum_congr (g := fun n => 2 ^ n * ((β n).toNat : ℤ)) rfl fun n o => by exact congrArg (2 ^ n * ·) (this n (mem_range.1 o))]; clear * -
  induction wide S generalizing β with | zero => rfl | succ n ih => rw [sum_range_succ', Nat.ofBits_succ]; push_cast; erw [← ih (β := (β <| · + 1))]; rw [mul_sum]; simp [pow_succ', mul_assoc]
theorem wide_le (fl : S.flags = S.bits ∧ S.flags ≤ 96) : 2 ^ wide S ≤ 2 ^ 97 := Nat.pow_le_pow_right two_pos (by have := S.prompted.isSome.toNat_le; unfold wide; omega)
theorem number_lt : ∀ l, number l < 2 ^ l.length | [] => one_pos | b :: l => by have := number_lt l; have := b.toNat_le; simp only [number, List.foldr, List.length, pow_succ] at *; omega
theorem Telling.owesAt {p b P Q slots n A} {M : Modes p} {E : M.Mode → Data} (k : K.ok S b A) (eight : ∀ x, place x < wide S) (h : OwesIf P Q b M E A.terms slots (2 ^ wide S)) (z : (∀ m, A.Reads S (b.data ++ E m) slots) ∧ n ≤ 2 ^ 120)
    (mute : ∀ m, heard ∉ (E m).map (·.1) ∧ ∀ r i l, M.own m r i "reveal" l = 0)
    (soon : S.prompted.isSome → ∀ m V r i, r.Valid A.terms → Owns A.terms V (M.own m r i) → Based (b.data ++ E m) V → b.rules.Hold V → i < S.cards * (S.slots / 2)) : OwesIf P Q (K.on S place b A) M E A.terms slots n := by
  obtain ⟨only, apart, bits, ⟨fl, two⟩, few, small, q, sz⟩ := k
  have keys : "reveal" ∈ A.terms.keys ∧ "verdict" ∈ A.terms.keys := by simp [Terms.keys, q]
  have back {V V' : World} (H : (K.on S place b A).rules.Hold V) (same : ∀ n ≠ heard, V' n = V n) (R : ∀ e, Ok e → prime ∣ (A.form (gated S (allBits S))).val V' e) : b.rules.Hold V' := fun e he => by
    have H := H.of_all (.head _) e he; simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at apart
    refine ⟨fun a m => ?_, fun x m => by unfold Cell.bits; rw [same _ (apart.1.1 x m)]; exact H.bits x m, fun x m => same _ (apart.1.2 x m) ▸ H.within x m⟩
    by_cases y : heard ∈ a.names; exact only a m y ▸ R e he
    exact a.val_congr e (fun n x => same n (ne_of_mem_of_not_mem x y)) ▸ H.zero a (.tail _ (List.mem_filter.2 ⟨m, decide_eq_true y⟩))
  have client {m V r i D} (O : Owns A.terms V (M.own m r i)) (B : Based D V) (H) := back (V := V) H (fun _ _ => rfl) fun e _ =>
    ((z.1 m).1 V _ e fun l => eq_of_small ((mute m).2 r i l ▸ O _ keys.1 l) (B.1 ..) (by simp)).symm ▸ dvd_zero _
  refine ⟨h.format, h.one, fun m V i x y a c O B F H => h.claim m V i x y a c O B F (client O B H), fun m V W i x y v a lt g O O' same B B' F H H' u => ?_⟩
  obtain ⟨c, s, t, at', half, read⟩ := (z.1 m).2 i a
  have gate {U f x} (v : Is S U c s t f x) : Is S U c s t (gated S f) x := by have := v.gated (two · |>.2); rwa [if_neg fun y => ((half y.1).1 (soon y.1 m V _ i g O B (client O B H))).not_ge y.2] at this
  have N (j) : W ⟨.own, 0, "reveal"⟩ [j] = if j = i then 1 else 0 := eq_of_small (by simpa [unveilOwn] using O' _ keys.1 [j]) (B'.1 ..) (by split_ifs <;> simp)
  let β j : Bool := W (cell "safeguard/verdict") [S.verdictBits, c, s, t, j] = 1
  have hβ (j) (hj : j < wide S) : W (cell "safeguard/verdict") [S.verdictBits, c, s, t, j] = (β j).toNat := flag_bit (H'.of_all (.head _)) bits (by omega) hj
  let all := Nat.ofBits fun j : Fin (wide S) => β j; have lt' : all < 2 ^ wide S := Nat.ofBits_lt_two_pow _; have := wide_le fl
  let U := update W heard (unveilOwn i all "verdict")
  have BU : Based (b.data ++ E m) U := by
    refine ⟨fun n l => ?_, fun d o l w => ?_⟩
    · by_cases y : n = heard; · simp only [U, y, update_self, unveilOwn, prime_val]; simp; omega
      simpa [U, y] using B'.1 n l
    · refine (congrFun (update_of_ne ?_ ..) l).trans (B'.2 d o l w); rintro e
      exact (List.mem_append.1 o).elim (fun o => apart (List.mem_append_right _ (List.mem_map.2 ⟨_, o, e⟩))) fun o => (mute m).1 (List.mem_map.2 ⟨_, o, e⟩)
  refine ⟨g, all, h.right m V U i x y all a lt' g O (fun key o l => ?_) (fun n o => (update_of_ne (by rintro rfl; exact o rfl) ..).trans (same n o)) B BU F (client O B H)
    (back H' (fun _ => (update_of_ne · ..)) fun e he => ?_) u, ?_⟩
  · by_cases y : key = "verdict"; · simp [U, y]
    have := O' key o l; simpa [U, y, unveilOwn] using this
  · exact (read U _ all e BU he (by simpa [U] using N) (gate (all_is fun n o => .trans (by simp [U]) (hβ n o)))).symm ▸ by simp [U, unveilOwn]
  · have := (H'.of_all (.head _) _ ok_zero).zero _ (.head _)
    rw [read W _ _ _ B' ok_zero N (gate <| parts_are at' (bit := (all.testBit <| place ·)) (fun x => by rw [hβ _ (eight x), Nat.testBit_ofBits_lt _ _ (eight x)]) small fun x o => H'.of_all (.tail _ (List.mem_map_of_mem o)))] at this
    have l := (number_lt (K.bits (all.testBit <| place ·))).trans_le (Nat.pow_le_pow_right two_pos (show _ ≤ 101 by cases e : K.policy <;> simp [Telling.bits, e] <;> omega))
    have := near_eq (x := number _) (y := v) (by simpa [unveilOwn] using this.add (O' _ keys.2 [])); omega
theorem Telling.owes {p b P Q slots n} {M : Modes p} {E : M.Mode → Data} (k : K.ok S b) (eight : ∀ x, place x < wide S) (h : OwesIf P Q b M E S.toTerms slots (2 ^ wide S)) (z : slots = (if S.packed then S.spans else 1) * (S.cards * S.slots) ∧ n ≤ 2 ^ 120)
    (mute : ∀ m, heard ∉ (E m).map (·.1) ∧ ∀ r i l, M.own m r i "reveal" l = 0)
    (soon : S.prompted.isSome → ∀ m V r i, r.Valid S.toTerms → Owns S.toTerms V (M.own m r i) → Based (b.data ++ E m) V → b.rules.Hold V → i < S.cards * (S.slots / 2)) : OwesIf P Q (K.on S place b) M E S.toTerms slots n :=
  Telling.owesAt k eight h ⟨fun _ => k.reads z.1, z.2⟩ mute soon
end KL.Says
