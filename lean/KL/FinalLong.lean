-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalLong.lean: a yes needs a valid request, and setups for long requests in integers aren't empty. -/
import KL.FinalMore
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
namespace Proof
variable (setup : Setup)
theorem whole (far : setup.layout.lineup.spread) : setup.layout.lineup.suits (unshared setup.schedules setup.layout) ∧ ∀ P ∈ setup.functions, P.ends.toTerms = setup.schedules.terms ∧ P.ends.ok ∧ ∀ n ∈ setup.schedules.terms.prompted, setup.layout.lineup matches .every .. → 5 * (3 + P.ends.question + n) ≤ P.ends.channels ∧ promptRows P.ends.rows = P.ends.rows := by
  have use {T L} (z : sized T L (unshared T L)) (k : ∀ P ∈ pair T L, ∀ n ∈ T.terms.prompted, L.lineup matches .every .. → 5 * (3 + P.ends.question + n) ≤ P.ends.channels ∧ promptRows P.ends.rows = P.ends.rows) : L.lineup.suits (unshared T L) ∧ ∀ P ∈ pair T L, P.ends.toTerms = T.terms ∧ P.ends.ok ∧ ∀ n ∈ T.terms.prompted, L.lineup matches .every .. → 5 * (3 + P.ends.question + n) ≤ P.ends.channels ∧ promptRows P.ends.rows = P.ends.rows :=
    ⟨z.1, fun P m => ⟨(z.2.1 P m).1, (z.2.1 P m).2.2, k P m⟩⟩
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨X, a⟩, _ | _⟩, yes, _⟩ := setup <;> obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  · have r := pair_parts _ _ (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1)
    exact use (flat_facts _ _ r.1).1.2.1 fun _ _ _ m => nomatch (of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 r.2.1).1)).1.symm.trans m
  · exact absurd far (Single.sized_shared yes).2.1.1
  all_goals have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1
  · exact use (T := Says.Further.full T.thin.unfed) (flat_facts _ _ (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).1).1.2.1 fun _ _ _ m =>
      nomatch (of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).2)).symm.trans m
  · replace r : X.sharedFaults T.thin.unfed L once batch = [] := r; unfold Says.Further.sharedFaults at r; split at r
    · exact use (T := Says.Further.full T.thin.unfed) (flat_facts _ _ (Says.Further.behind_facts r).1).1.2.1 (Says.Further.behind_facts r).2.2
    obtain ⟨⟨-, -, -, -, z, -⟩, -⟩ := packed_sizes _ _ (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).2
    cases far.symm.trans (show L.lineup.spread = false from z.near)
theorem spread {U : Lineup} (long : U matches .every ..) : U.spread := by cases U <;> cases long <;> rfl
theorem long (two : setup.layout.lineup matches .every ..) : (setup.schedules.terms.added ≤ 1636 ∧ ∀ _ ∈ setup.schedules.terms.prompted, promptRows setup.schedules.terms.rows = setup.schedules.terms.rows) ∧ 1792 ≤ Single.rows setup.schedules setup.layout := by
  have far := spread two; have z := whole setup far; have r := reaches setup
  obtain ⟨P, m⟩ := List.exists_mem_of_length_pos (l := pair setup.schedules setup.layout) Lineup.length_members.1
  obtain ⟨e, ok, fits⟩ := z.2 P m
  have k {U : Lineup} {t B q} (far : U matches .every ..) (m : P ∈ U.members t B q) (a : U.suits B) : P.ends.channels ≤ 8192 ∧ 48 < B.spans ∧ 8 ∣ B.spans := by
    cases U <;> cases far; cases List.mem_singleton.1 m
    exact ⟨(@Ten.channel_size (_)).trans_le (@Ten.Dims.sizes (_)).1.2.1, (of_decide_eq_true (Bool.and_eq_true_iff.1 a).2).2.1.2.2, (ok.1.2.2.2.2.2.2 rfl).2.1⟩
  obtain ⟨b, d⟩ := k two m z.1
  have q : P.ends.question ≤ 1636 := by_contra fun n => by have := (ok.2.2.2.2.2.2 (by omega)).2.2.2.2.2.2; omega
  refine ⟨⟨?_, fun n k => e ▸ (fits n k two).2⟩, by simp only [r] at d ⊢; omega⟩
  replace e : P.ends.question = setup.schedules.terms.question := congrArg (·.question) e
  unfold Manner.added; revert fits; rcases setup.schedules.terms.prompted with _ | n <;> intro fits; · simp only [Option.getD_none]; omega
  have := (fits n rfl two).1; simp only [Option.getD_some]; omega
theorem shutsLate (two : setup.layout.lineup matches .every ..) (shut : setup.schedules.terms.shut ≠ 0) : 1791 ≤ setup.schedules.terms.shut := by
  have z := whole setup (spread two); obtain ⟨P, m⟩ := List.exists_mem_of_length_pos (l := pair setup.schedules setup.layout) Lineup.length_members.1
  have k {U : Lineup} {t c s r q} (far : U matches .every ..) (m : P ∈ U.members t ⟨c, s, r, false⟩ q) (a : U.suits ⟨c, s, r, false⟩) (ok : P.ends.ok) : (48 < r ∧ 8 ∣ r) ∧ ∃ n, P.ends.shut = if n = 32 * Spec.Batch.longest ⟨c, s, r, false⟩ then n - 1 else 0 := by
    cases U <;> cases far <;> cases List.mem_singleton.1 m <;> exact ⟨⟨(of_decide_eq_true (Bool.and_eq_true_iff.1 a).2).2.1.2.2, (ok.1.2.2.2.2.2.2 rfl).2.1⟩, _, rfl⟩
  obtain ⟨⟨a, _⟩, n, b⟩ := k two m z.1 (z.2 P m).2.1; rw [← (z.2 P m).1, b] at shut ⊢
  simp only [Spec.Batch.longest, a, Bool.false_eq_true, false_and, not_false_eq_true, and_self, if_true] at shut ⊢; split_ifs at shut ⊢ <;> omega
theorem behind (classified : setup.classifier.isSome) : setup.shared ∧ setup.schedules.spans = 0 ∧ 0 < setup.schedules.slots / 2 ∧ Single.rows setup.schedules setup.layout = setup.schedules.terms.rows := by
  have y : setup.shared := by_contra fun n => by simp [unclassified setup n] at classified
  revert classified y; obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨X, a⟩, s⟩, yes, _⟩ := setup <;> rintro classified rfl; · cases classified
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  have r : X.sharedFaults T.thin.unfed L once batch = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1
  unfold Says.Further.sharedFaults at r; split at r <;> rename_i z
  · exact ⟨rfl, z, (Says.Further.behind_half z r).2, (Single.sized_flat (Says.Further.behind_facts r).1).2.2.1.1⟩
  have : T.terms.prompted = none := (of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).1))
  simp [PublicFiles.classifier, this] at classified
end Proof
/-- Shared files cut their slots into spans, unless they have a classifier. -/
theorem classifier_iff (setup : Setup) : setup.classifier.isSome ↔ setup.shared ∧ setup.schedules.spans = 0 := by
  refine ⟨fun c => ⟨(Proof.behind setup c).1, (Proof.behind setup c).2.1⟩, ?_⟩
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, F, s⟩, yes, _⟩ := setup; rintro ⟨rfl, z⟩; replace z : T.spans = 0 := z
  unfold PublicFiles.Accepted at yes; rw [Proof.ahead_eq] at yes; obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes; replace h := (before_ok h).2.2.2.2
  rcases F with _ | ⟨F, a⟩ <;> have r := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1
  · replace r : sharedFaults T.unfed L once batch = [] := r
    obtain ⟨-, -, -, ⟨s, -⟩, -⟩ := of_decide_eq_true (KL.Even.need_nil.1 (show packedSizes T.unfed L = [] from (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).1))
    replace z : T.unfed.spans = 0 := z; omega
  replace r : F.sharedFaults T.thin.unfed L once batch = [] := r; unfold Says.Further.sharedFaults at r; rw [if_pos (show T.thin.unfed.spans = 0 from z)] at r
  simp only [Says.Further.behindFaults, List.append_eq_nil_iff, KL.Even.need_nil, decide_eq_true_eq, Option.any_eq_true] at r; obtain ⟨⟨-, -, -, -, l, p, -⟩, -⟩ := r
  exact Option.isSome_iff_exists.2 ⟨l, p⟩
/-- With a classifier, well-formed requests fill up to half of the slots. -/
theorem classifierServesHalf (setup : Setup) (classified : setup.classifier.isSome) : 0 < setup.schedules.slots / 2 ∧ ∀ places requests, requests.length ≤ setup.schedules.slots / 2 →
    (∀ member ∈ requests, setup.WellFormed member.prompt member.output) → setup.Admitted places requests := by
  obtain ⟨y, z, a, r⟩ := Proof.behind setup classified; refine ⟨a, fun _ l few fit => ?_⟩
  replace fit (m : ClientRequest) (k : m ∈ l) : (request m.prompt m.output).Valid setup.schedules.terms := by have := (fit m k).2.2; rwa [r] at this
  obtain ⟨⟨_, _, _⟩, _⟩ := setup; cases y
  exact ⟨few.trans (Nat.div_le_self ..), (if_pos z).mpr ⟨(List.length_map _).trans_le few, List.forall_mem_map.2 fit⟩⟩
/-- Setups whose requests lie on all cards have whole slots, and places only with a classifier. -/
theorem longIsWhole (setup : Setup) (far : setup.layout.lineup.spread) (plain : setup.classifier = none) : ¬setup.shared := by
  obtain ⟨⟨⟨T, proofs, L, once, batch⟩, _ | ⟨X, a⟩, s⟩, yes, _⟩ := setup <;> rintro rfl; · exact (Single.sized_shared yes).2.1.1 far
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  have r : X.sharedFaults T.thin.unfed L once batch = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).1
  unfold Says.Further.sharedFaults at r; split at r; · exact Says.Further.unprompted r plain
  cases far.symm.trans (show L.lineup.spread = false from (packed_sizes _ _ (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).1).2).1.2.2.2.2.1.near)
/-- In integers their language has texts, and lacks some that are well formed. -/
theorem longIsNotEmpty (setup : Setup) (long : setup.layout.lineup matches .every ..) (weights : setup.Weights) :
    (∃ text : List Token × List Token, setup.ValidOutput weights text.1 text.2) ∧ ∃ text : List Token × List Token, setup.WellFormed text.1 text.2 ∧ ¬setup.ValidOutput weights text.1 text.2 := by
  obtain ⟨⟨a, b⟩, c⟩ := Proof.long setup long
  have r : Single.rows setup.schedules setup.layout = setup.schedules.terms.rows := if_pos (Lineup.spread_long (Proof.spread long))
  have k : setup.schedules.terms.added + 2 ≤ Single.rows setup.schedules setup.layout := by omega
  exact (Proof.files setup).neither_of weights.plain (Terms.le_upTo.2 ⟨k, fun z => le_trans (show setup.schedules.terms.added + 2 ≤ 1791 by omega) (Proof.shutsLate setup long z)⟩)
    (fun n m => k.trans_eq (r.trans ((b n m).symm.trans (congrArg promptRows r.symm)))) (Proof.facts setup).2.2.2
end KL.Final
