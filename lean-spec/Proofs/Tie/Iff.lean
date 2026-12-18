-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Tie.Record

/-! The definitions of the page are those of the record. -/

noncomputable section
open scoped Classical
namespace Proofs.Tie
open Statements KL KL.Eval

theorem digits_back {l : List ℕ} (n : l.length = 8) (small : ∀ u ∈ l, u < 2 ^ 32) : Nat.ofDigits (2 ^ 32) l < 2 ^ 256 ∧ (List.range 8).map (fun i => Nat.ofDigits (2 ^ 32) l / 2 ^ (32 * i) % 2 ^ 32) = l := by
  match l, n with
  | [a, b, c, d, e, f, g, h], _ =>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true] at small
    simp only [Nat.ofDigits, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.cons.injEq, Nat.cast_id, and_true]
    norm_num at small ⊢; omega

theorem digits_forth {k : ℕ} (lt : k < 2 ^ 256) : Nat.ofDigits (2 ^ 32) ((List.range 8).map fun i => k / 2 ^ (32 * i) % 2 ^ 32) = k := by
  simp only [Nat.ofDigits, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Nat.cast_id]
  norm_num at lt ⊢; omega

theorem carries_iff {r : ProofRequest} {x} : r.Carries x ↔ (r.output ≠ [] ∧ r.score < 42 ∧ 9 ≤ r.prompt.length ∧ ∀ u ∈ r.prompt.take 8, u < 2 ^ 32) ∧ x = r.decoded := by
  obtain ⟨p, o, c, b⟩ := r
  constructor
  · rintro ⟨some, e⟩
    simp only [encode] at e; unfold toWire at e; simp only [wireBits, if_true] at e
    cases n : x.score.number <;> rw [n] at e <;> dsimp only at e
    · exact absurd (congrArg (·.output) e) some
    split at e; swap; · exact absurd (congrArg (·.output) e) some
    rename_i lt
    obtain ⟨few, z⟩ := Score.number_some n
    simp only [List.cons_append, List.tail_cons, List.headD_cons, ProofRequest.mk.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have t : ((List.range 8).map (fun i => x.seed / 2 ^ (32 * i) % 2 ^ 32) ++ x.temperature :: x.prompt).take 8 = _ := List.take_left' (by simp)
    refine ⟨⟨some, few, by simp; omega, fun u m => ?_⟩, ?_⟩
    · rw [t] at m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact Nat.mod_lt _ (by norm_num)
    · obtain ⟨_, _, _, _, _⟩ := x
      simp only [ProofRequest.decoded, request, List.tail_cons, t, digits_forth lt, ← z]; simp [List.range_succ]
  · rintro ⟨⟨some, few, long, small⟩, rfl⟩
    obtain ⟨lt, back⟩ := digits_back (List.length_take_of_le (Nat.le_of_succ_le long)) small
    refine ⟨some, ?_⟩
    simp only [encode]; unfold toWire
    simp only [wireBits, if_true, ProofRequest.decoded, request, Score.number_wire few, List.tail_cons, if_pos lt, back, List.cons_append, List.headD_cons, ProofRequest.mk.injEq, and_true]
    dsimp only at long
    rw [List.getD_cons_succ, List.getD_eq_getElem _ _ long, List.getElem_cons_drop, List.take_append_drop]

variable {s : Statements.Spec} {read : TensorReaders} {r : ProofRequest}

theorem permits_eq : (s.onTensors read).Permits r ↔ (s.record read).Permits r := by
  refine ⟨fun ⟨z, n, a, b⟩ => ?_, fun ⟨few, a, b⟩ => ⟨_, Score.number_wire few, a, fun no => ⟨by rw [(b no).1]; rfl, (b no).2⟩⟩⟩
  obtain ⟨few, rfl⟩ := Score.number_some n
  refine ⟨few, a, fun no => ⟨?_, (b no).2⟩⟩
  rw [(b no).1] at n; exact (Option.some.inj n).symm

theorem scores_eq : (s.onTensors read).scores = (s.record read).scores := by
  simp only [SpecOnTensors.scores, permits_eq]
  simp only [Statements.Spec.record]
  exact List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl

theorem shaped (words : ∀ u ∈ r.prompt, u < 2 ^ 32) (a : r.decoded.prompt ≠ []) (b : r.output ≠ []) (few : r.score < 42) : r.Carries r.decoded :=
  carries_iff.2 ⟨⟨b, few, by have := List.drop_eq_nil_iff.not.1 a; omega, fun u m => words u (List.mem_of_mem_take m)⟩, rfl⟩

theorem wellFormed_eq (tokens : s.resolvedText.vocab ≤ 2 ^ 32) {n} : (s.onTensors read).WellFormed r n ↔ (s.record read).WellFormed r n := by
  constructor
  · rintro ⟨x, c, hot, all⟩
    obtain ⟨⟨-, -, long, small⟩, rfl⟩ := carries_iff.1 c
    obtain ⟨a, b, d, e, f, -⟩ := all ⟨_, n, 0, 0, 0, fun _ => vec 0 fun _ => 0, fun _ _ => vec 0 fun _ => 0, fun _ => false, fun _ => false⟩ rfl rfl
    refine ⟨fun u m => ?_, hot, a, b, d, e, f⟩
    dsimp only at long small
    rw [← List.take_append_drop 8 r.prompt, ← List.getElem_cons_drop long, List.mem_append, List.mem_cons] at m
    obtain m | rfl | m := m
    · exact small u m
    · exact lt_of_le_of_lt (le_of_eq_of_le (List.getD_eq_getElem _ 0 long).symm hot) (by norm_num)
    · exact (d u (List.mem_append_left _ m)).trans_le tokens
  · rintro ⟨words, hot, a, b, d, e, f⟩
    have c : ({ r with score := 0 } : ProofRequest).Carries _ := shaped words a b (by norm_num)
    obtain ⟨⟨-, -, long, small⟩, -⟩ := carries_iff.1 c
    exact ⟨_, c, hot, fun R v w => ⟨a, b, v ▸ d, e, w ▸ f, (digits_back (List.length_take_of_le (Nat.le_of_succ_le long)) small).1⟩⟩

variable {W G : Tensors} (words : ∀ u ∈ r.prompt, u < 2 ^ 32) (zero : s.resolvedText.blocksIn 0 = [read.constraints s.resolvedText 0])

theorem added_eq (zero : type_of% zero) : ((s.resolvedText.blocksIn 0).map (·.addedTokens)).sum = ((s.onTensors read).set 0).addedTokens := by rw [zero]; exact Nat.add_zero _

include zero in
theorem hasScore_of (k : (s.onTensors read).HasScore W r) : (s.record read).HasScore W r := by
  obtain ⟨x, c, a, b, d⟩ := k
  obtain ⟨⟨-, few, -⟩, rfl⟩ := carries_iff.1 c
  refine ⟨few, added_eq zero ▸ a, b, fun no => ?_⟩
  have n : r.decoded.score.number = _ := Score.number_wire few
  rw [d no] at n; exact (Option.some.inj n).symm

include words zero in
theorem hasScore_eq : (s.onTensors read).HasScore W r ↔ (s.record read).HasScore W r :=
  ⟨hasScore_of zero, fun ⟨few, a, b, d⟩ => ⟨_, shaped words a.1 a.2.1 few, added_eq zero ▸ a, b, fun no => by simp only [ProofRequest.decoded, d no]; rfl⟩⟩

theorem formed_of (tokens : s.resolvedText.vocab ≤ 2 ^ 32) (sized : ((s.onTensors read).run W).vocab = s.resolvedText.vocab) (cool : r.decoded.temperature ≤ 320) (k : (s.onTensors read).HasScore W r) :
    r.Carries r.decoded ∧ (s.record read).WellFormed r (request (r.score :: r.prompt) r.output).text.length := by
  obtain ⟨x, c, a, -⟩ := k
  obtain ⟨⟨u, few, long, small⟩, rfl⟩ := carries_iff.1 c
  refine ⟨c, (wellFormed_eq tokens).1 ⟨_, carries_iff.2 ⟨⟨u, by norm_num, long, small⟩, rfl⟩, cool, fun R v w => ⟨a.1, a.2.1, fun y m => ?_, a.2.2.2.1, w ▸ le_rfl, a.2.2.2.2.2⟩⟩⟩
  exact (a.2.2.1 y m).trans_eq (sized.trans v.symm)

theorem bits_at (c : r.Carries r.decoded) : (s.onTensors read).bits W G r = (encode s.resolvedText ⟨r.decoded, (read.constraints s.resolvedText G).revealed ((s.onTensors read).run W) r.decoded⟩).bits := by
  refine (congrArg sInf (Set.ext fun n => ?_)).trans (csInf_singleton _)
  exact ⟨fun ⟨_, k, e⟩ => (carries_iff.1 k).2 ▸ e, fun e => ⟨_, c, e⟩⟩

theorem number_digits (l : List Bool) : Says.number l = Nat.ofDigits 2 (l.map (·.toNat)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Nat.ofDigits_cons, ← ih]; rfl

theorem bits_same (c : r.Carries r.decoded) (one : s.resolvedText.blocksIn G = [read.constraints s.resolvedText G]) (members : List.Forall₂ (·.Instantiates ·) (s.resolvedText.blocksIn G) s.resolvedText.blocks)
    (plain : ∀ t ∈ s.resolvedText.blocks, ∀ y ∈ t.items, ∃ n f, y.2 = .node n f) : (s.onTensors read).bits W G r = (s.record read).bits W G r := by
  obtain ⟨⟨-, few, long, small⟩, -⟩ := carries_iff.1 c
  rw [bits_at c, ← List.flatMap_singleton (f := (ConstraintSet.revealed · _ _)), ← one]; simp only [encode]; unfold toWire
  rw [wireBits_revealed members plain]; erw [Score.number_wire few]
  dsimp only; erw [if_pos (digits_back (List.length_take_of_le (Nat.le_of_succ_le long)) small).1]
  exact number_digits _

theorem number_below (l : List Bool) : Says.number l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons a l ih => rw [List.length_cons, pow_succ]; change a.toNat + 2 * Says.number l < _; cases a <;> simp <;> omega

theorem wire_short {k} : ∀ {texts : List Dsl.Constraints} {b l}, wireBits k texts b = some l → l.length ≤ (texts.map (·.reveal.length)).sum + 1
  | [], _, _, u => by simp only [wireBits, Option.ite_none_right_eq_some, Option.some.injEq] at u; simp [← u.2]
  | t :: more, b, _, u => by
    simp only [wireBits, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at u; obtain ⟨-, _, u, rfl⟩ := u
    have := wire_short u
    have a : (b.take (shownNames t).length).length ≤ t.reveal.length := (List.length_take_le ..).trans (List.length_filter_le ..)
    generalize b.take _ = y at a ⊢
    have c : (y.filter fun y => y.1 ≠ "flag" ∧ !marksPiece t y.1).length + (y.filter (·.1 = "flag")).length ≤ y.length := by
      clear a; induction y with
      | nil => simp
      | cons z y ih => by_cases z.1 = "flag" <;> simp [List.filter_cons, *] at ih ⊢ <;> (try split) <;> (try simp) <;> omega
    simp only [List.length_append, List.length_map, List.map_cons, List.sum_cons]; omega

theorem few_bits (s : Statements.SpecOnTensors) (W G r) : s.bits W G r < 2 ^ s.bitCount := by
  unfold SpecOnTensors.bits
  have all (S : Set ℕ) (k : ∀ n ∈ S, n < 2 ^ s.bitCount) : sInf S < 2 ^ s.bitCount := by
    obtain rfl | some := S.eq_empty_or_nonempty; exacts [by simp, k _ (Nat.sInf_mem some)]
  refine all _ ?_
  rintro _ ⟨x, -, rfl⟩
  simp only [encode]; unfold toWire
  split; swap; · exact Nat.two_pow_pos _
  rename_i u
  split; swap; · exact Nat.two_pow_pos _
  exact (number_below _).trans_le (Nat.pow_le_pow_right (by norm_num) (wire_short u))

end Proofs.Tie
