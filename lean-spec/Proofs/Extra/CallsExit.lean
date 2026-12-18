-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceTaken
import Proofs.Executable.Lemmas
import Proofs.Goals.ExtraCalls
import Proofs.Groups.Rule
import Proofs.Outputs.Valid
import Proofs.Tie.Iff

/-! The requests of records, and the exit code. -/

noncomputable section
open scoped Classical
namespace Proofs.Calls
open Statements

theorem words_eq (r : KL.Entry.Own) : r.words = (List.range 8).map fun i => number ((r.seed.toList.drop (4 * i)).take 4) := by
  rw [KL.Bridge.Tie.toList_eq, number_eq_old]; rfl

theorem asked_eq (B : ClientBatch) (r) : match B.request r with
    | none => (KL.Entry.asked B.sent r).client.1 = []
    | some (x, client, opening) => x.score < 42 ∧ KL.Entry.asked B.sent r = ⟨(x.score :: x.prompt, x.output, client.toByteArray), x.bits, opening.toByteArray⟩ := by
  have forth (x : ByteArray) : x.toList.toByteArray = x := Quick.Run.L_inj (by rw [Quick.Run.L_toByteArray, Proofs.Surface.toList_eq])
  unfold ClientBatch.request KL.Entry.asked KL.Entry.client
  cases B.sent.find? (·.number = r.number) with
  | none => exact rfl
  | some s =>
    have e : (r.prompts.find? fun words => let q := KL.Ends.request words r.reply; q.G = s.G ∧ q.K = s.K ∧ q.E = s.E) =
        ((List.range 42).find? fun c => r.listed.testBit c ∧ scoreNumbers c r.reply.length = (s.G, s.K, s.E)).map (recordPrompt r) := by
      rw [KL.Entry.Own.prompts, List.find?_map, List.find?_filter, words_eq]
      refine congrArg₂ Option.map rfl (congrArg (List.find? · _) (funext fun c => ?_))
      simp only [Function.comp, decide_eq_true_eq, List.cons_append]
      rw [← Proofs.Groups.numbers_eq c]; simp only [Prod.mk.injEq]; rfl
    simp only [bind, pure, Option.bind_some, Option.elim_some]
    erw [e]
    cases k : (List.range 42).find? _ with
    | none => exact rfl
    | some c => exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some k), by simp only [forth]; rfl⟩

theorem request_of {B : ClientBatch} {r x} (m : x ∈ (B.request r).map (·.1)) : x.score < 42 ∧ x.output = r.reply ∧ x.score :: x.prompt = x.score :: r.words ++ r.temperature :: r.prompt ∧
    (KL.Entry.client B.sent r).1 = x.score :: x.prompt := by
  replace m := Option.map_eq_some_iff.1 m
  obtain ⟨⟨x, a, b⟩, m, rfl⟩ := m
  have k := asked_eq B r
  rw [m] at k
  refine ⟨k.1, ?_, ?_, congrArg (·.client.1) k.2⟩ <;>
  · simp only [ClientBatch.request, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at m
    obtain ⟨_, -, _, -, rfl, -⟩ := m
    first | rfl | (rw [words_eq]; rfl)

/-- The implementation's bar and rule on endings, at the request of a record. -/
theorem bar_iff (r : KL.Entry.Own) (c : ℕ) (lt : c < 42) :
    let q := KL.Ends.request (c :: r.words ++ r.temperature :: r.prompt) r.reply
    let m := r.reply.length
    let G := min (2816 * m) ((m + 128) * [0, 4, 8, 16, 32, 64].getD (c % 7) 2816)
    (KL.Entry.Bar q ↔ G ≤ 64 * (m + 128) ∧ (m < 64 → G ≤ 96 * m)) ∧ (0 < m → (q.E = 1 ∨ q.G = 0 ↔ 7 ∣ c ∨ 21 ≤ c)) ∧ (7 ∣ c → q.G = 0) := by
  intro q m G
  have length : q.replyLength = m := by
    simp [q, m, KL.Ends.Request.replyLength, KL.Ends.Request.length, KL.Ends.request, KL.Entry.Own.words]
  have g : q.G = G := by rw [KL.Ends.Request.G, length, Nat.mul_comm m]; rfl
  rw [KL.Entry.Bar, g, length, show q.E = c / 21 % 2 from rfl]
  have : c % 7 < 7 := Nat.mod_lt _ (by decide)
  clear g length
  simp only [G]
  generalize m = n
  interval_cases e : c % 7 <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;> omega

theorem passesBar_iff (x : ProofRequest) : PassesThreshold x.decoded ↔
    let m := x.output.length; let G := (scoreNumbers x.score m).1; G ≤ 64 * (m + 128) ∧ (m < 64 → G ≤ 96 * m) := by
  have e : (numbersOfScore x.decoded.score x.output.length).1 = (scoreNumbers x.score x.output.length).1 := by
    simp only [numbersOfScore, ProofRequest.decoded, scoreNumbers]
    have : x.score % 7 < 7 := Nat.mod_lt _ (by decide)
    generalize x.score % 7 = c at this
    interval_cases c <;> simp <;> omega
  unfold PassesThreshold; dsimp only; rw [← e]; rfl

theorem exact_passes {r : KL.Reading.Request} {k e} (s : r.score = some (0, k, e)) (f : r.ending = "finished") (c : r.cut = false) (n : r.reply ≠ []) : (KL.Reading.reply r).2 := by
  have n := List.length_pos_iff.2 n
  have a : (KL.Reading.row r 0).exact = true ∧ (KL.Reading.row r 0).cut = false := by simp [KL.Reading.row, s, f, c, n]
  simp [KL.Reading.reply, a]

theorem split_iff {α β} (a : List α) (v : List β) (l : List Bool) : l.splitAt a.length = (a.map fun _ => true, v.map fun _ => true) ↔ l = .replicate (a.length + v.length) true := by
  rw [List.splitAt_eq, List.map_const', List.map_const', List.replicate_add, Prod.mk.injEq]
  exact ⟨fun ⟨x, y⟩ => by rw [← x, ← y, List.take_append_drop], fun e => by rw [e]; exact ⟨List.take_left' (by simp), List.drop_left' (by simp)⟩⟩

theorem exit_split (a own) (l : List Bool) : KL.Entry.exit a [] own (l.splitAt a.length) = KL.Entry.exit a [] own (l, []) := by
  by_cases e : l = a.map fun _ => true
  · rw [(split_iff a ([] : List Unit) l).2 (by simpa using e), e]; rfl
  · unfold KL.Entry.exit
    rw [if_neg fun y => e (by simpa using (split_iff ..).1 y.1), if_neg fun y => e (congrArg Prod.fst y.1)]

theorem _root_.Proved.exitCodeTellsPass : delta% Statements.Goal.exitCodeTellsPass := by
  intro build B answers S code
  have is : code = KL.Entry.exit (B.records.map (KL.Entry.asked B.sent)) [] B.records (answers, []) := by rw [← exit_split, List.length_map]; rfl
  have one : code ≠ 1 ↔ KL.Entry.AllYes (B.records.map (KL.Entry.asked B.sent)) [] (answers, []) := by
    rw [is]; unfold KL.Entry.exit; split_ifs <;> simp [*]
  refine ⟨by rw [is]; unfold KL.Entry.exit; split_ifs <;> simp, one.trans ?_, fun zero r m x own => ?_, fun yes all => ?_, fun codes => ?_⟩
  · simp [KL.Entry.AllYes, and_comm, Function.comp_def]
  · obtain ⟨lt, out, words, prompt⟩ := request_of own
    have reply := (KL.Entry.client_own B.sent r).1
    have passes := (KL.Entry.exit_zero (is.symm.trans zero)).2 r m
    have bar := (KL.Entry.seen_bar passes).2
    obtain ⟨whole, ended⟩ := KL.Final.Proof.ended reply passes
    obtain ⟨-, -, -, -, some, -⟩ := KL.Reading.reply_passes passes
    rw [prompt, words, reply] at bar ended
    obtain ⟨u, v, -⟩ := bar_iff r _ lt
    have is : x.prompt = r.words ++ r.temperature :: r.prompt := (List.cons.inj words).2
    have eight : r.words.length = 8 := by simp [KL.Entry.Own.words]
    refine ⟨⟨_, Proofs.Tie.carries_iff.2 ⟨⟨out ▸ List.length_pos_iff.1 (reply ▸ some), lt, by simp [is, eight]; omega, ?_⟩, rfl⟩, (passesBar_iff x).2 (out ▸ u.1 bar)⟩, ?_⟩
    · rw [is, List.take_left' eight, words_eq]
      refine List.forall_mem_map.2 fun i _ => (Nat.ofDigits_lt_base_pow_length (by decide) (List.forall_mem_map.2 fun b _ => b.toNat_lt)).trans_le ?_
      exact (Nat.pow_le_pow_right (by decide) ((List.length_map _).trans_le (List.length_take_le ..))).trans (by decide)
    rw [out]
    exact ⟨whole, by rwa [v (reply ▸ some)] at ended⟩
  · replace yes := one.1 yes
    rw [is, KL.Entry.exit, if_pos yes]
    refine if_pos ⟨⟨(List.length_map _).symm, rfl⟩, List.all_eq_true.2 fun q m => ?_⟩
    rw [KL.Entry.seenAll, yes.1, List.map_map, List.map_map, List.zip_map', ← List.map_id B.records, List.map_map, List.zip_map', List.map_map] at m
    obtain ⟨r, mine, rfl⟩ := List.mem_map.1 m
    obtain ⟨f, c, x, own, n, seven⟩ := all r mine
    obtain ⟨lt, out, words, prompt⟩ := request_of own
    have reply := (KL.Entry.client_own B.sent r).1
    have z := (bar_iff r _ lt).2.2 seven
    rw [← words, ← prompt, ← reply] at z
    exact exact_passes (r := KL.Entry.seen r (KL.Entry.client B.sent r) true) (congrArg (fun g => some (g, _, _)) z) f c (reply.trans_ne (out ▸ n))
  · show (KL.Entry.worst codes = 1 ↔ _) ∧ (KL.Entry.worst codes = 0 ↔ _)
    unfold KL.Entry.worst
    split_ifs with a b
    · replace a : codes = [] ∨ 1 ∈ codes := by simpa using a
      exact ⟨iff_of_true rfl a, iff_of_false (by decide) fun k => a.elim k.1 fun m => absurd (k.2 _ m) (by decide)⟩
    · replace a : ¬(codes = [] ∨ 1 ∈ codes) := by simpa using a
      exact ⟨iff_of_false (by decide) a, iff_of_true rfl ⟨fun e => a (.inl e), by simpa using b⟩⟩
    · exact ⟨iff_of_false (by decide) (by simpa using a), iff_of_false (by decide) fun k => b (by simpa using k.2)⟩

end Proofs.Calls
