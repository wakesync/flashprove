-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BlockValues.lean: the values in a table of constraints, read from its raw rows and so apart from the model's branch. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import KL.SaysFacts
import KL.SaysFiled
import KL.BridgeIndex
import KL.BridgeOnto
namespace KL.Blocks
open Finset Function KL.Klv KL.Bridge KL.Ends Spec HashCore.F128 _root_.KL.Even
/-- Lines of taps, probes, words a line and probe, tokens of question and prompt, patterns, lines of steps, the vocabulary, and the lengths of a card's raw rows. -/
structure Sizes where
  (lines many pitch question prompt patterns tokens vocabulary length deep : ℕ) (start : Option ℕ) (anchored : Bool)
deriving DecidableEq, Inhabited
/-- The sizes, and each branch's tensors. -/
structure Table where
  sizes : Sizes
  laid : List (List Entry)
deriving Inhabited
def sizesOf (S : Model) (pitch : ℕ) (raw : ℕ × ℕ) : Sizes := ⟨S.body.probes + S.spare, S.many, pitch, S.question, S.prompted.getD 0, S.patterns, S.lines, S.vocabulary, raw.1, raw.2, S.start, S.anchored⟩
/-- The table of a second stack. -/
def tableOf (T : Papers) (L : Setup) : Table := let all := (pairAt T L oneSlot).map (·.ends)
  ⟨all.head?.elim default (sizesOf · (all.foldl (max · ·.channels) 0) (rawSizes (L.only .guard))), L.only .guard⟩
/-- Words by line, probe and channel; steps by token, pattern and state. The line after the taps' holds the numbers. -/
structure Values where
  (word step : ℕ → ℕ → ℕ → ℤ)
abbrev Rows := List ℕ → ZMod p128
def Table.raw (A : Table) (s : Rows) : Tensors := tensors .guard (A.laid.getD 0 []) s
def Table.values (A : Table) (s : Rows) : Values := let Z := A.sizes; let per := (Z.lines + 8) / 8
  ⟨fun i j c => A.raw s 0 "safeguard/word_rows" [i / per, (i % per * Z.many + j) * Z.pitch + c], fun v p k => A.raw s 0 "safeguard/step_rows" [v / (Z.tokens / 8), 64 * (Z.patterns * (v % (Z.tokens / 8)) + p) + k]⟩
namespace Sizes
variable (Z : Sizes)
def sunk : ℤ := if Z.anchored then 128 else 0
/-- Thresholds, counts, the question's tokens, biases, the prompt's tokens. -/
def numbers : ℕ := 3 * Z.many + Z.question + Z.prompt
def figure (x : Values) (n : ℕ) : ℤ := ∑ i ∈ range 5, 2 ^ (16 * i) * x.word Z.lines 0 (5 * n + i)
/-- Number n is free (0), a token (1), or the prompt's first token (2). -/
def kind (n : ℕ) : ℕ := if n < 2 * Z.many then 0 else if n < 2 * Z.many + Z.question then 1 else if n < 3 * Z.many + Z.question then 0 else if n = 3 * Z.many + Z.question then 2 else 1
/-- **The format of private values.** -/
def Plain (x : Values) : Prop := (∀ i ≤ Z.lines, ∀ j < Z.many, ∀ c < Z.pitch, -32896 ≤ x.word i j c ∧ x.word i j c ≤ 32639) ∧ (∀ v < Z.tokens, ∀ p < Z.patterns, ∀ k < 64, -Z.sunk ≤ x.step v p k ∧ x.step v p k ≤ 127) ∧
  ∀ n < Z.numbers, (Z.kind n ≠ 0 → 0 ≤ Z.figure x n ∧ Z.figure x n < Z.vocabulary) ∧ (Z.kind n = 2 → ∀ s ∈ Z.start, Z.figure x n = s)
def Agree (x y : Values) : Prop := (∀ i ≤ Z.lines, ∀ j < Z.many, ∀ c < Z.pitch, x.word i j c = y.word i j c) ∧ ∀ v < Z.tokens, ∀ p < Z.patterns, ∀ k < 64, x.step v p k = y.step v p k
/-- With the public values: rows that aren't read, numbers, and the steps of public patterns. -/
def Lawful (F : Says.Facts) (shown : List ℕ) (steps : ℕ → ℕ → ℕ → ℤ) (x : Values) : Prop := Z.Plain x ∧ (∀ j < Z.many, (∀ l ∈ F.reads.getD j none, ∀ i < Z.lines, i ∉ l → ∀ c < Z.pitch, x.word i j c = 0) ∧
  (∀ t ∈ F.thresholds.getD j none, Z.figure x j = t) ∧ ∀ t ∈ F.counts.getD j none, Z.figure x (Z.many + j) = t) ∧ (∀ t ∈ F.first, ∀ k < Z.question, Z.figure x (2 * Z.many + k) = t + k) ∧
  ∀ p ∈ shown, ∀ v < Z.tokens, ∀ k < 64, x.step v p k = steps v p k
def per : ℕ := (Z.lines + 8) / 8
/-- The values lie apart in the raw rows, and the numbers in one row of words. -/
def Roomy : Prop := (0 < Z.many ∧ 5 * Z.numbers ≤ Z.pitch ∧ Z.per * Z.many * Z.pitch ≤ Z.length) ∧ 8 ∣ Z.tokens ∧ 0 < Z.tokens ∧ 0 < Z.deep ∧ 64 * Z.patterns * (Z.tokens / 8) ≤ Z.deep
instance : Decidable Z.Roomy := by unfold Roomy; infer_instance
end Sizes
/-- The tensors that rules read are these values. -/
def Table.Views (A : Table) : Prop := let Z := A.sizes; Z.Roomy ∧ ∀ s : Rows,
  (∀ i < Z.per * 8, ∀ j < Z.many, ∀ c < Z.pitch, A.raw s 0 "safeguard/words" [i, Z.pitch * j + c] = (A.values s).word i j c) ∧ ∀ v < Z.tokens, ∀ p < Z.patterns, ∀ k < 64, A.raw s 0 "safeguard/steps" [v, p, k] = (A.values s).step v p k
def Reads (T : Papers) (L : Setup) : Prop := (tableOf T L).Views
/-- There is one branch. -/
theorem one (T : Papers) (L : Setup) : ∃ P, pairAt T L oneSlot = [P] ∧ (tableOf T L).sizes = sizesOf P.ends P.ends.channels (rawSizes (L.only .guard)) := by
  obtain ⟨P, e⟩ : ∃ P, pairAt T L oneSlot = [P] := by unfold pairAt Setup.members; cases L.lineup <;> exact ⟨_, rfl⟩
  exact ⟨P, e, by simp [tableOf, e]⟩
theorem raw_eq (T : Papers) (L : Setup) (s) : (tableOf T L).raw s = tensors .guard (L.laid.getD 0 []) s :=
  tensors_only (L := ⟨[], L.only .guard⟩) (L' := L.toLayout) (by simp [Layout.only, comp_def]) 0 s

/-! ## The check -/
/-- An entry of the tensor is the raw entry at a place on the same card, in rows of equal length. -/
def sameAs (key raw : String) (ixs : List Spec.Ix) (place : Aff) (rows long : ℕ) : Ex := let deck : Var := ⟨rows - 1, 77⟩; let col : Var := ⟨long / rows - 1, 66⟩
  .leaf ⟨.guard, 0, key⟩ ixs - .sum deck (.sum col (.tie ⟨0, [(long / rows, deck), (1, col)]⟩ place * .leaf ⟨.guard, 0, raw⟩ [.on [⟨7, 0⟩], .on [deck, col]]))
def nothing (laid : List Entry) (a : Ex) : Bool := let all := laid.map (·.n); let N : Names := ⟨all.toArray, all.idxOf⟩; let D := Defs.addAll {} ((all.filterMap (entryDef N laid (· < far))).map fun q => (q.1, q.2.even keen p128 {}))
  (lower p128 N a []).any fun ts => (((Eqn.opened keen p128 D ⟨none, [], ts⟩).opened keen p128 D).opened keen p128 D).terms = []
/-- Untrusted: a card's rows. -/
def Table.decks (A : Table) (key : String) : ℕ := ((A.laid.getD 0 []).find? (·.n.key = key)).elim 1 fun x => match x.groups.getD 1 [] with | [v, _, _] => v.top + 1 | _ => 1
def Table.faults (A : Table) : List String := let Z := A.sizes; let own := A.laid.getD 0 []; let v (n k : ℕ) : Var := ⟨n - 1, k⟩; let a := A.decks "safeguard/word_rows"; let b := A.decks "safeguard/step_rows"
  need (Z.Roomy ∧ a ∣ Z.length ∧ b ∣ Z.deep) (fun _ => "the sizes of a table of constraints") ++
  need (nothing own (sameAs "safeguard/words" "safeguard/word_rows" [.on [v 8 0, v Z.per 70], .on [v Z.many 71, v Z.pitch 72]] ⟨0, [(Z.many * Z.pitch, v Z.per 70), (Z.pitch, v Z.many 71), (1, v Z.pitch 72)]⟩ a Z.length)) (fun _ => "words aren't those of the rows") ++
  need (Z.patterns = 0 ∨ nothing own (sameAs "safeguard/steps" "safeguard/step_rows" [.on [v 8 0, v (Z.tokens / 8) 70], .on [v Z.patterns 71], .on [v 64 72]] ⟨0, [(64 * Z.patterns, v (Z.tokens / 8) 70), (64, v Z.patterns 71), (1, v 64 72)]⟩ b Z.deep)) fun _ => "steps aren't those of the rows"
theorem nothing_ok {laid key raw ixs place rows long} (c : nothing laid (sameAs key raw ixs place rows long)) (d : rows ∣ long) (free : ∀ v ∈ place.vars, v.name ∉ [66, 77]) (s : Rows) {e} (he : Ok e) (h : place.val e < long) :
    tensors .guard laid s 0 key (vals e ixs) = tensors .guard laid s 0 raw [e ⟨7, 0⟩, place.val e] := by
  simp only [nothing, Option.any_eq_true, decide_eq_true_eq] at c; generalize Names.mk _ _ = N at c; obtain ⟨ts, y, z⟩ := c
  have hD := (Defs.hold_empty (σ := plus N (read laid fun _ => s) fun _ => s) (i := 0)).addAll (l := ((laid.map (·.n)).filterMap (entryDef N laid (· < far))).map fun q => (q.1, q.2.even keen p128 {})) (List.forall_mem_map.2 fun q m =>
    let ⟨_, _, k⟩ := List.mem_filterMap.1 m; (Eqn.even_iff Defs.hold_empty).2 (entryDef_holds k rfl fun _ c => plus_low (of_decide_eq_true c)))
  have : sumT _ e ts 0 = (0 : ZMod p128) := (Eqn.opened_iff (q := ⟨.none, [], ts⟩) hD).1 ((Eqn.opened_iff hD).1 ((Eqn.opened_iff hD).1 (nil_of_terms z))) e ⟨he, nofun⟩
  rw [lower_val _ e y, sumT_nil, add_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, prime_eq] at this
  obtain ⟨w, rfl⟩ := d; have r := Nat.pos_of_mul_pos_right (h.trans_le' (Nat.zero_le _)); have w0 := Nat.pos_of_mul_pos_left (h.trans_le' (Nat.zero_le _))
  have v a b : place.val (update (update e ⟨rows - 1, 77⟩ a) ⟨w - 1, 66⟩ b) = place.val e := place.congr fun u m => by
    rw [update_of_ne (by rintro rfl; exact free _ m (by simp)), update_of_ne (by rintro rfl; exact free _ m (by simp))]
  have decks (f : ℕ → ℤ) (n) (hn : n < rows * w) : ∑ r ∈ range rows, ∑ q ∈ range w, (if w * r + q = n then f (w * r + q) else 0) = f n := by
    rw [sum_eq_single_of_mem (n / w) (mem_range.2 (Nat.div_lt_of_lt_mul (mul_comm rows _ ▸ hn))) fun r _ ne => sum_eq_zero fun q m => if_neg fun e => ne (by rw [← e, Nat.mul_add_div w0, Nat.div_eq_of_lt (mem_range.1 m), add_zero]),
      sum_eq_single_of_mem (n % w) (mem_range.2 (Nat.mod_lt _ w0)) fun q _ ne => if_neg fun e => ne (by have := Nat.div_add_mod n w; omega), Nat.div_add_mod, if_pos rfl]
  have k : (sameAs key raw ixs place rows (rows * w)).val (least (read laid fun _ => s)) e = tensors .guard laid s 0 key (vals e ixs) - tensors .guard laid s 0 raw [e ⟨7, 0⟩, place.val e] := by
    rw [← decks (tensors .guard laid s 0 raw [e ⟨7, 0⟩, ·]) _ h]
    simp [sameAs, Nat.mul_div_cancel_left _ r, v, Ix.val_on, Nat.sub_add_cancel r, Nat.sub_add_cancel w0]
    simp [Aff.val, Bridge.least, tensors, vals]
  have a := least_small prime_eq (read laid (fun _ => s) ⟨.guard, 0, key⟩ (vals e ixs)); have b := least_small prime_eq (read laid (fun _ => s) ⟨.guard, 0, raw⟩ [e ⟨7, 0⟩, place.val e])
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (k ▸ this) ((abs_sub ..).trans_lt (by unfold tensors; omega)))
theorem below {a b n m : ℕ} (h : a < n) (k : b < m) : a * m + b < n * m := by have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
theorem Table.faults_ok {A : Table} (c : A.faults = []) : A.Views := by
  simp only [faults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c; obtain ⟨⟨⟨room, a, b⟩, w⟩, t⟩ := c
  have env (x y z u n m k : ℕ) (hx : x < 8) (hy : y < n) (hz : z < m) (hu : u < k) : ∃ e, Ok e ∧ e ⟨7, 0⟩ = x ∧ e ⟨n - 1, 70⟩ = y ∧ e ⟨m - 1, 71⟩ = z ∧ e ⟨k - 1, 72⟩ = u :=
    ⟨_, (((ok_zero.update (v := ⟨7, 0⟩) (i := x) (by simp only; omega)).update (v := ⟨n - 1, 70⟩) (i := y) (by simp only; omega)).update (v := ⟨m - 1, 71⟩) (i := z) (by simp only; omega)).update (v := ⟨k - 1, 72⟩) (i := u) (by simp only; omega), by simp⟩
  refine ⟨room, fun s => ⟨fun i hi j hj c hc => ?_, fun v hv p hp k hk => ?_⟩⟩
  · have pos : 0 < A.sizes.per := by unfold Sizes.per; omega
    obtain ⟨e, he, x, y, z, u⟩ := env (i / A.sizes.per) _ j c _ _ _ (Nat.div_lt_of_lt_mul hi) (Nat.mod_lt i pos) hj hc
    have l : (i % A.sizes.per * A.sizes.many + j) * A.sizes.pitch + c < A.sizes.length := (below (below (Nat.mod_lt i pos) hj) hc).trans_le room.1.2.2
    have := nothing_ok w a (by simp [Aff.vars]) s he (by simp [Aff.val, y, z, u]; linarith)
    simp [vals, Ix.val_on, x, y, z, u] at this; simp [Aff.val, y, z, u] at this
    rw [Nat.sub_add_cancel pos, Nat.sub_add_cancel (show 1 ≤ _ by omega), Nat.div_add_mod] at this
    exact (List.getD_eq_getElem?_getD ▸ this :).trans (by unfold values raw Sizes.per; dsimp only; congr 3; ring)
  · obtain ⟨-, ⟨n, e8⟩, -, -, deep⟩ := room; have n8 : A.sizes.tokens / 8 = n := by omega
    have pos : 0 < n := by omega
    obtain ⟨e, he, x, y, z, u⟩ := env (v / n) _ p k _ _ _ (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt v pos) hp hk
    have l := Nat.mul_le_mul_left A.sizes.patterns (Nat.succ_le_of_lt (Nat.mod_lt v pos)); rw [n8] at t deep
    have := nothing_ok (t.resolve_left (by omega)) b (by simp [Aff.vars]) s he (by simp [Aff.val, y, z, u]; rw [Nat.mul_succ] at l; linarith)
    simp [vals, Ix.val_on, x, y, z, u] at this; simp [Aff.val, y, z, u] at this
    rw [Nat.sub_add_cancel pos, Nat.div_add_mod, ← n8] at this
    exact (List.getD_eq_getElem?_getD ▸ this :).trans (by unfold values raw; dsimp only; congr 3; ring)
/-- **The check** that rules read the values. It reads no program. -/
def readFaults (T : Papers) (L : Setup) : List String := T.part.door.spares (Reads T L) (tableOf T L).faults
theorem reads_ok {T L} (c : readFaults T L = []) : Reads T L := (Door.spares_nil.1 c).elim (·.2) (Table.faults_ok ·.2)
end KL.Blocks
