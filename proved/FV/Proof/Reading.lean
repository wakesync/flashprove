-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- reading.rs computes the yes of KL.Reading.reply, on which klv's exit code 0 depends (KL.Entry.code). -/
import FV.Given
import FV.Ok
import KL.Entry
open Aeneas Aeneas.Std Result Tie fv
namespace FV.Reading
open KL.Reading (price)

/-- 2 ^ (a - 1), for the class a of KL.Reading.row. -/
def factor (g n : ℕ) : ℕ := 2 ^ (([1, 2, 3, 4, 5].find? fun a => g ≤ 4 * price n a).getD 6 - 1)

def Whole (ending : String) (limit : Option ℕ) (n : ℕ) : Prop := ending ≠ "" ∧ ending ≠ "closed" ∧ (ending = "finished" ∨ limit.all (n < ·) = false)

/-- The rule as one condition. -/
theorem reply_iff {r : KL.Reading.Request} {g k e n} (h : r.score = some (g, k, e)) (hn : r.reply.length = n) : (KL.Reading.reply r).2 ↔
    ((Whole r.ending r.limit n ∧ 0 < n) ∧ r.cut = false) ∧
    (g = 0 ∨ (((r.beyond = none ∧ (r.temperature = 0 ∨ r.temperature = 256)) ∧ g ≠ 2816 * n) ∧ (r.ending = "finished" → n ≠ 1 ∧ e = 1)) ∧
      (64 ≤ n ∨ r.prompt.length ≤ 1024 ∧ (n + 128) * factor g n ≤ 24 * n)) := by
  obtain ⟨a, ha, pos, one⟩ : ∃ a, ([1, 2, 3, 4, 5].find? fun a => g ≤ 4 * price n a).getD 6 = a ∧ a ≠ 0 ∧ (g = 0 → a = 1) := by
    refine ⟨_, rfl, ?_, by rintro rfl; simp⟩
    cases f : [1, 2, 3, 4, 5].find? fun a => g ≤ 4 * price n a with
    | none => simp
    | some a => have := List.mem_of_find?_eq_some f; rintro rfl; simp at this
  have cost (c : Prop) [Decidable c] : (n + 128) * 2 ^ ((if c then a else 0) - 1) = if c then (n + 128) * 2 ^ (a - 1) else n + 128 := by split <;> simp
  simp only [KL.Reading.reply, apply_ite Prod.snd]
  simp only [KL.Reading.row, KL.Reading.Request.unlisted, h, Option.getD_some, factor, Whole, hn, ha, cost]
  clear ha h hn cost
  generalize (n + 128) * 2 ^ (a - 1) = cost
  generalize r.limit.all _ = short
  cases r.beyond <;> by_cases z : g = 0 <;> by_cases f : r.ending = "finished" <;> simp [z, f, pos, one] <;> grind

@[step] theorem least_spec (a b : U64) : reading.least a b ⦃ r => r.val = min a.val b.val ⦄ok := by
  unfold reading.least; split <;> oend <;> scalar_tac

@[step] theorem rate_spec (level : U64) : reading.rate level ⦃ r => r.val = [0, 4, 8, 16, 32, 64].getD level.val 2816 ⦄ok := by
  unfold reading.rate
  split <;> oend
  iterate 6 rfl
  rename_i a b c d e f
  have : 6 ≤ level.val := by
    by_contra! small
    interval_cases h : level.val
    exacts [a (UScalar.eq_of_val_eq h), b (UScalar.eq_of_val_eq h), c (UScalar.eq_of_val_eq h), d (UScalar.eq_of_val_eq h), e (UScalar.eq_of_val_eq h), f (UScalar.eq_of_val_eq h)]
  rw [List.getD_eq_default [0, 4, 8, 16, 32, 64] _ this]; rfl

@[step] theorem factor_spec (g n : U64) : reading.factor g n ⦃ r => r.val = factor g.val n.val ⦄ok := by
  unfold reading.factor
  step*
  all_goals
    simp only [factor, price, List.find?_cons, List.find?_nil, Nat.reduceSub, Nat.reducePow, mul_one]
    simp_all only [UScalar.le_equiv, decide_true, decide_false]
    rfl

@[step] theorem under_spec (n : U64) (limit) : reading.under n limit ⦃ r => r = (limit.map (·.val)).all (n.val < ·) ⦄ok := by
  cases limit <;> simp [reading.under]

theorem ends_spec {own ending limit cut beyond} (told : Told own ending limit cut beyond) (n e : U64) : reading.ends n e own ⦃ r =>
    (r.1 ↔ Whole ending limit n.val) ∧ (r.2 ↔ ending = "finished" → n.val ≠ 1 ∧ e.val = 1) ⦄ok := by
  unfold reading.ends Whole
  rw [told.ending, ← told.limit, endingOf]
  split_ifs with a b c <;> dsimp only
  · simp [a]
  · simp [b, UScalar.eq_equiv]
  · simp [c]
  · ob under_spec _ _ => r hr
    rw [← hr]; simp [a, b, c]

theorem judged_spec {r : KL.Reading.Request} {n g e : U64} {k} {temperature : U32} {tokens : Usize} {own}
    (told : Told own r.ending r.limit r.cut r.beyond) (score : r.score = some (g.val, k, e.val)) (hn : r.reply.length = n.val)
    (ht : r.temperature = temperature.val) (hp : r.prompt.length = tokens.val) :
    reading.judged n g e temperature tokens own ⦃ yes => yes = (KL.Reading.reply r).2 ⦄ok := by
  unfold reading.judged
  ob ends_spec told n e => ⟨whole, confirmed⟩ ⟨hw, hc⟩
  step*
  rw [Bool.eq_iff_iff, reply_iff score hn, ← hw, ← hc]
  clear hw hc
  simp [UScalar.eq_equiv, told.cut, told.beyond, *]

/-- The Rust's answer is klv's, for a line of the client's with these words. -/
theorem passes_spec (client : files.Client) {own} {o : KL.Entry.Own} (receipt) (told : Told own o.ending o.limit o.cut o.beyond)
    (temperature : o.temperature = (client.prompt.val.map (·.val)).getD 9 0) (prompt : o.prompt = (client.prompt.val.map (·.val)).drop 10) :
    reading.passes client own ⦃ yes =>
      yes = (KL.Reading.reply (KL.Entry.seen o (client.prompt.val.map (·.val), client.output.val.map (·.val), receipt) true)).2 ⦄ok := by
  unfold reading.passes
  step*
  refine judged_spec (k := (KL.Ends.request (client.prompt.val.map (·.val)) (client.output.val.map (·.val))).K) told ?_ ?_ ?_ ?_
  all_goals simp_all [KL.Entry.seen, KL.Ends.request, KL.Ends.Request.G, KL.Ends.Request.E, KL.Ends.Request.replyLength, KL.Ends.Request.length,
    KL.Ends.Request.clip, List.head?_eq_getElem?]

theorem passes_bar (client : files.Client) (own) : reading.passes client own ⦃ yes => yes →
    KL.Entry.Bar (KL.Ends.request (client.prompt.val.map (·.val)) (client.output.val.map (·.val))) ⦄ok := by
  obtain ⟨ending, named⟩ : ∃ s, own.ending = endingOf s := by
    cases own.ending; exacts [⟨"finished", by simp [endingOf]⟩, ⟨"closed", by simp [endingOf]⟩, ⟨"cut at length", by simp [endingOf]⟩, ⟨"", rfl⟩]
  let words := client.prompt.val.map (·.val)
  let o : KL.Entry.Own := ⟨0, words.getD 9 0, .empty, words.drop 10, [], own.limit.map (·.val), ending, own.cut, false, if own.beyond then some 0 else none, 0⟩
  have told : Told own o.ending o.limit o.cut o.beyond := ⟨named, rfl, rfl, by cases h : own.beyond <;> simp [o, h]⟩
  exact fun yes h y => (KL.Entry.seen_bar ((passes_spec client .empty told rfl rfl yes h).symm.trans y)).2
end FV.Reading
