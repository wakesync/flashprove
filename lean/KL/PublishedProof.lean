-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PublishedProof.lean: lemmas under KL/Published. -/
import KL.FinalLater
import KL.PublishedKit
import KL.WorkPaid
noncomputable section
namespace KL.Published.Proof
open KL.Klv KL.Bridge KL.Ends KL.Final FlashProve FlashProve.Compiler VerifiableInference AtEveryRequest Counted
open CodeToy.Argument (noFiles)
open scoped ENNReal Classical
variable {setup : Final.Setup} (provider : Provider setup) (s : setup.Safeguard)
abbrev base : ArgumentSystem := Single.system setup.kernel provider.planned provider.tables s provider.somePlaces
abbrev fine : ℕ → ℕ → ℝ≥0∞ := Single.Files.finePrivacyError { Final.Proof.files setup with X := provider.plans }
theorem sound : SoundForWith (base provider s) setup.extractor setup.ValidOutput soundnessError := by
  obtain ⟨c, calls, -⟩ := Final.Proof.checked setup.accepted; let S := setup.kernel; let m := provider.somePlaces
  obtain ⟨a⟩ := c.rounds S.bareKinds id m (goal := (S.spoken S.bareKinds id m).replyGoal setup.ValidOutput) fun _ _ _ _ _ => Final.Proof.toReply setup m
  obtain ⟨_, b, _⟩ := Iop.Proof.laidOutRoundByRound a (c.regular S.bareKinds id m)
  exact fun u v w x y z k => ((FlashProve.Final.compilerSound b (Final.Proof.few setup m) (fun _ _ => none) (.done (fun _ => 0, fun _ => [])) fun _ _ _ _ => .done noFiles).underRule endRule_rare u v w x y z k).trans
    (Cards.Thin.one_wider (show setup.schedules.pair.calls ≤ _ by omega))
theorem binds : BindsWith (base provider s) setup.extractor soundnessError := fun a b c d e f g =>
  have k := Final.Proof.checked setup.accepted
  (((((Final.Proof.offered provider).1 0 (Nat.zero_le _) 0 0).1.closed _ _ _ _ k.1 (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Final.Proof.planned provider)).1).2).1 fun _ => id).bitChecked.binds s provider.somePlaces a b c d e f g).trans
    (Cards.Thin.one_wider (show setup.schedules.pair.calls + 69 ≤ _ by omega)))
include provider in
theorem efforts : setup.schedules.pair.sizes.start ≤ 2 ^ 48 ∧ setup.schedules.pair.batchEffort ≤ 4 * tier setup.schedules.pair :=
  have a := Bool.and_eq_true_iff.1 (Final.Proof.planned provider)
  ⟨(of_decide_eq_true a.2).2.2.2.2.2.1, (of_decide_eq_true (Bool.and_eq_true_iff.1 a.1).2).2.2.1⟩
theorem yes {w p o} (valid : setup.ValidOutput w p o) : VerifiableInference.Proof.Yes (base provider s) w p o := fun hash r _ proof made => by
  have c := (Final.Proof.checked setup.accepted).1; let S := setup.kernel; let H := provider.planned; let W := provider.tables
  obtain ⟨⟨plans, -, light, -⟩, -⟩ := honest_plain (S := S) (Final.Proof.planned provider) rfl rfl rfl
  have fit : (S.staff H W).FitFound S.spun := fun mode secrets r tape texts slot le =>
    let f := S.fitsFound H W S.bareKinds id id c.passes light mode secrets r.1 tape.1 texts slot le; ⟨f.1, f.2, f.3, f.4, f.5⟩
  have alone := (provider.admits ..).2 (provider.takesAnyOne p o valid.1)
  rw [← Final.Proof.relation_iff setup w provider.somePlaces] at valid
  have := proveFound (T := S.bitCheckKinds H) (S.lots H) (fun _ _ _ => none) (S.papers H W)
    (Spun.staffComplete 0 0 0 c.passes plans (Spun.settled c) provider.meets ⟨fun s => (c.forces s).2.2, c.blind⟩ s w) fit valid alone rfl _ (searchesFind_on hash) r proof (run_underRule hash _ ▸ made)
  exact (evaluate_underRule ..).trans ((congrArg (fun c => (((S.bitCheckedService H W 0 0 0).system s provider.somePlaces).verify c p o proof).evaluate _) (evaluate_underRule ..)).trans this)
theorem refuses {w p o} (no : ¬setup.ValidOutput w p o) (r h) : ((base provider s).prove w r p o).run h = PMF.pure noFiles := by
  rw [← Final.Proof.relation_iff setup w provider.somePlaces] at no
  have e : ((setup.kernel.bitCheckedService provider.planned provider.tables 0 0 0).system s provider.somePlaces).prove w r p o = pure noFiles := if_neg no
  exact (run_underRule ..).trans (congrArg _ e)
theorem hides (words model) : ZeroKnowledgeWhereBy (behind (base provider s) words model) (oneBit noFiles words provider.simulatorAtPlaces) (fun _ => True)
    (fun w x => if setup.ValidOutput w (words ++ x.1) x.2 then .served else .refused) (fine provider) :=
  everyRequest (A := base provider s) (claim := setup.ValidOutput) (Final.Proof.arguesFinely provider s).indexPrivacy
    (fun _ _ e => by_contra fun n => nomatch (if_neg n).symm.trans e) fun _ r h _ n => refuses provider s (fun y => n (if_pos y)) r h
theorem small {q n} (asked : q ≤ 2 ^ 64) (few : n ≤ provider.batchLimit) : let ζ := (fine provider) q n
    ζ ≤ zeroKnowledgeError setup ∧ (n ≤ (if tier setup.schedules.pair = 2 ^ 48 then 1000 else 900) → ζ ≤ finalZeroKnowledgeError) := by
  have k := le_min_iff.1 few
  have e : (fine provider) q n = closedError (1 / 2 ^ 180) (2 ^ 24) (tier setup.schedules.pair) n q + 1 / 2 ^ 250 := if_pos k.1
  rw [e]
  refine ⟨(add_le_add_left (closedError_mono le_rfl le_rfl (by omega)) _).trans (Final.Proof.tiers setup k.2), fun le => (add_le_add_left (closedError_mono le_rfl le le_rfl) _).trans ?_⟩
  unfold tier; split
  · rw [if_pos rfl]; exact (leak_published asked).1
  · rw [if_neg (by norm_num)]; exact (leak_published asked).2
theorem budget (words model) : WithinBudget (behind (base provider s) words model) (3 * (2 ^ 48 + 4 * tier setup.schedules.pair)) := by
  have yes := (Final.Proof.checked setup.accepted).1.passes; let S := setup.kernel
  have none {α : Type} [Fintype α] [Nonempty α] first : (withSalts (CodeToy.uniform α) S.forest (2 ^ 35) first).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
  have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have n := S.index.length_pieces
  have calls : S.queries + S.guard.queries + 2 * S.index.counts.sum ≤ 2 ^ 48 := (Final.Proof.checked setup.accepted).2.1
  have effort : S.toPair.batchEffort ≤ _ := (efforts provider).2
  refine ⟨0, 3 * 2 ^ 48 + 0, 3 * (S.toPair.batchEffort - 1) + 0, by omega, Credit.quiet (none _), fun w r => ?_, fun w r p o => ?_⟩
  · show (((S.model.scheme.dress S.spun.model).salted.commit S.spun.randomString w ((S.staff provider.planned provider.tables).randomness r, ((S.lots provider.planned).salts r).1)).underRule endRule).asExperimentStep.QueryBound _
    exact FewAlg.queryBound ((Credit.commit _ LeafRule.noConfusion ..).few
      (few_le (few_commit _ (small_salted (S.model.sizes (Guarded.sides yes).1).1) rfl (Nat.zero_le _) ..) (show 41 * S.code.n + 46 + S.index.pieces.length ≤ _ by omega)))
  show ((((S.bitCheckedService provider.planned provider.tables 0 0 0).system s provider.somePlaces).prove w r (words ++ p) o).underRule endRule).QueryBound _
  by_cases y : S.relation w provider.somePlaces (words ++ p) o
  · have e : ((S.bitCheckedService provider.planned provider.tables 0 0 0).system s provider.somePlaces).prove w r (words ++ p) o = _ := if_pos y
    rw [e]
    refine Credit.after (none _) fun tape => Credit.Paid.then (Spun.paid_prove (W := provider.tables) yes provider.somePlaces (w, s) r tape _ _) (Spun.few_prove (W := provider.tables) yes provider.somePlaces (w, s) r tape _ _) fun _ => ?_
    trivial
  · have e : ((S.bitCheckedService provider.planned provider.tables 0 0 0).system s provider.somePlaces).prove w r (words ++ p) o = pure noFiles := if_neg y
    rw [e]; trivial
theorem asks (w) : (provider.service s w).AsksAtMost (3 * 2 ^ 48) (3 * (4 * tier setup.schedules.pair)) 0 :=
  have k := efforts provider
  Spun.scoredAsks (S := setup.kernel) (Final.Proof.checked setup.accepted).1.passes provider.somePlaces _ _ _ _ s w k.1 k.2
omit provider s
theorem accepted {m h c p o f} (yes : (((setup.protocolAt m).verify c p o f).underRule endRule).evaluate h = true) : f.client ≠ [] ∧ (¬setup.shared → setup.WellFormed p o) := by
  obtain ⟨a, outcome, slot, masks, _, b⟩ := verify_true ((evaluate_underRule ..).symm.trans yes)
  have c : setup.kernel.client m outcome slot masks p o := b
  simp only [Guarded.client, System.input, System.wellFormed, decide_eq_true_eq, List.cons_append, List.forall_mem_cons, List.forall_mem_append] at c
  refine ⟨a, fun whole => ⟨(Final.Proof.facts setup).1 ▸ c.1.2.1, c.1.2.2.2.2.1, by_contra fun n => ?_⟩⟩
  have e : setup.kernel.inputs m p o = none := by
    rw [Final.Proof.allRows setup whole] at n; obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup; exacts [if_neg n, absurd rfl whole]
  simp [e] at c
theorem next (w : setup.Weights) (words) : ∃ t ∈ setup.nextToken w words, setup.schedules.terms.heats = 0 → t < setup.schedules.terms.vocabulary := by
  obtain ⟨_, m, -⟩ := w.plain.2.2.1.1
  obtain ⟨P, m, -⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  replace m : P ∈ w.function := m
  refine ⟨_, congrArg (Option.map _) m, fun one => ?_⟩
  suffices k : 0 < setup.schedules.terms.vocabulary → _ from k (Nat.zero_lt_of_lt (Final.Proof.facts setup).2.2.2.2.1.1)
  have plain (x) : P.sampler x = .plain P.ends.vocabulary (P.logits x) := by
    have := List.mem_of_getElem? m
    simp only [PublicFiles.functions, pair, pairAt, Bridge.Setup.members, Lineup.members, List.mem_append, List.mem_map, Option.mem_toList] at this
    obtain ⟨M, -, rfl⟩ | ⟨_, k, rfl⟩ := this; · exact if_pos (.inl one)
    obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := Lineup.late_cases k <;> rfl
  rw [← show P.ends.vocabulary = setup.schedules.terms.vocabulary from congrArg (·.vocabulary) ((Final.Proof.facts setup).2.2.2.2.2 P (List.mem_of_getElem? m))]
  simp only [Player.sampled, plain]
  exact (first_spec ..).1
/-- A prompt of the start token and one more, with any next token. -/
theorem formed (room : setup.schedules.terms.added + 3 ≤ setup.schedules.terms.upTo (min (Single.rows setup.schedules setup.layout) 1024)) : ∃ start, ∀ c < 42, ∀ seed : List ℕ, seed.length = 8 → (∀ x ∈ seed, x < 2 ^ 32) →
    ∀ a < setup.schedules.terms.vocabulary, ∀ b < setup.schedules.terms.vocabulary, setup.WellFormed (c :: (seed ++ [0]) ++ [start, a]) [b] := by
  obtain ⟨room, free⟩ := Ends.Terms.le_upTo.1 room
  obtain ⟨-, small, first⟩ := (Final.Proof.facts setup).2.2.2.2.1
  have z : ∀ s ∈ setup.schedules.terms.start, setup.schedules.terms.start.getD 0 = s := fun s m => by rw [m]; rfl
  refine ⟨setup.schedules.terms.start.getD 0, fun c hc seed eight words a ha b hb => ?_⟩
  generalize setup.schedules.terms.start.getD 0 = t at first z
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ : ∃ a b c d e f g h, seed = [a, b, c, d, e, f, g, h] := by
    iterate 8 obtain _ | ⟨_, seed⟩ := seed; · cases eight
    cases seed; exacts [⟨_, _, _, _, _, _, _, _, rfl⟩, by simp at eight]
  refine ⟨hc, fun x m => ?_, by simp [request], by simp [request, Request.length], by simp [request], by simp [request, *], ⟨z, fun n m => by have := room; rw [Manner.added, show setup.schedules.terms.prompted = some n from m] at this; refine le_trans ?_ (promptRows_short (a := 0) (by omega)); simp [request, Request.length, promptRows] at this ⊢; omega⟩, ?_, fun k => (Nat.add_comm ..).trans_le (free k)⟩
  · simp only [List.cons_append, List.tail_cons] at m
    obtain m | m := List.mem_append.1 (show x ∈ [_, _, _, _, _, _, _, _] ++ [0, t, a] from m); · exact words x m
    simp at m; obtain rfl | rfl | rfl := m; exacts [by decide, first.trans_le (small.trans (by decide)), ha.trans_le (small.trans (by decide))]
  · have := room; unfold Manner.added at this; simp [request, Request.length]; omega
end KL.Published.Proof
