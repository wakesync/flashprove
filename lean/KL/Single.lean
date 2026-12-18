-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Single.lean: steps under statement 6: the relation for one request a proof, for a doubly zero-knowledge commit-and-prove argument in the random oracle model,
in the definition of Library/ZKCP/Definitions.lean (FlashProve 0.16.0's, but for names). It closes the field "card" of card 9.
There is no witness, so only the index is hidden and extracted. -/
import KL.CardsThinHide
import KL.CardsSaysAll
import KL.CardsSaysMenu
import KL.RequestShut
namespace KL.Single
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference CommitAndProve HashCore.F128
open scoped ENNReal NNRat

/-! ## Public files, relation, errors -/

/-- The most rows of a request with its question: 1,024, or the texts' own number where the line-up takes more. -/
def rows (T : Papers) (L : Bridge.Setup) : ℕ := if L.lineup.lengthy then T.terms.rows else 1024

/-- The public files: texts and schedules, certificates, layout and line-up, names, and the plans of the honest prover. They are fixed ahead of the oracle. -/
structure Files where
  T : Papers
  proofs : Run.Proofs
  laid : Bridge.Setup
  (once batch : List Named)
  X : Scrolls
namespace Files
variable (σ : Files)
/-- **The index**: a vector in the format of the branch that it names. -/
def Index : Type := {w : List ℕ → ZMod p128 // clip σ.T.pair.shape w = w ∧ Bridge.Whole σ.laid.toLayout ((pair σ.T σ.laid).map (·.branch)) w}
/-- The prompt's words are the class, eight words of the seed, the temperature and the tokens. -/
def Fit (prompt reply : List Token) : Prop := let r := request prompt reply
  r.scoreClass < 42 ∧ (∀ word ∈ prompt.tail, word < 2 ^ 32) ∧ r.Valid { σ.T.terms with rows := rows σ.T σ.laid }
/-- **The relation.** An instance is a prompt's words and a reply, and there is no witness: the request fits, and its class holds of the gaps under the branch's sampler at these weights. -/
def relation : IndexedRelation σ.Index (List Token × List Token) Unit Unit where
  rel w x _ := σ.Fit x.1 x.2 ∧ ∃ P ∈ (pair σ.T σ.laid)[σ.laid.branch w.1]?, let r := request x.1 x.2; r.ScoredBy (r.gaps (P.sampler (σ.laid.at .weight w.1 w.1)))
  pp _ := ()
/-- How many proofs a copy serves, and the bound on the hashes of a batch, 2^48 or 2^51 at every line-up: klq prints both. -/
abbrev serves : ℕ := σ.X.serves σ.T.pair
abbrev hashes : ℕ := tier σ.T.pair
/-- **Index privacy**, after tV queries and N proofs. -/
noncomputable def privacyError (tV N : ℕ) : ℝ≥0∞ := if tV ≤ 2 ^ 64 ∧ N ≤ σ.serves ∧ N ≤ 2 ^ 15 then (if σ.hashes = 2 ^ 48 then 1 / 2 ^ 148 else 1 / 2 ^ 146) else 1
/-- The same as a formula, for all tV. -/
noncomputable def finePrivacyError (tV N : ℕ) : ℝ≥0∞ := if N ≤ σ.serves then closedError (1 / 2 ^ 180) (2 ^ 24) σ.hashes N tV + 1 / 2 ^ 250 else 1
end Files
/-- **Index binding**, after tC queries of the committer and tP of the prover. -/
noncomputable def bindingError (tC tP : ℕ) : ℝ≥0∞ := let q : ℕ := tC + tP
  q / 2 ^ 128 + 23 / 2 ^ 124 + 8 * (q + 2 ^ 49 + 1) * (q + 2 ^ 49 + 2) / 2 ^ 256 + 1 / 2 ^ 250 + stringError

/-! ## The algorithms -/

section
variable (S : Spun p128) (H : PairPlans) (W : S.Witnesses) (safeguard : S.Bare) (first mode : S.Mode)
/-- The compiled system, under the rule that ends a search for work. The service's limits are not read. -/
noncomputable abbrev system : ArgumentSystem := (ruledBitCheck (S.bitCheckedService H W 0 0 0)).system safeguard mode
/-- It reads the commitment and the committer's queries. -/
noncomputable def extractor : Extractor 256 S.model.Weights (List Token × List Token) Unit Commitment ProofFiles := ⟨Iop.Family.extractor (T := S.bitCheckKinds H) S.strings S.spun, fun _ _ _ _ _ => ()⟩
/-- It has neither weights nor safeguard among its arguments. -/
noncomputable def simulator := (S.kernel H W first).argumentSimulator (T := S.bitCheckKinds H) id mode (PMF.pure 0)
end
theorem coarser {lam I X W PP IVK ISK Pf} {R : IndexedRelation I X W PP} {A : Argument lam I X W IVK ISK Pf} {E S α ε ζ ζ'} (h : IsZKCPArgWith R A E S α ε ζ)
    (le : ∀ a b, ζ a b ≤ ζ' a b ∨ ζ' a b = 1) : IsZKCPArgWith R A E S α ε ζ' :=
  ⟨h.completeness, h.indexBinding, fun i Z valid tV V N bound => ⟨(le tV N).elim (h.indexPrivacy i Z valid tV V N bound).1.trans fun e =>
    e ▸ iSup_le fun _ => max_le (tsub_le_self.trans (Pr_le_one ..)) (tsub_le_self.trans (prob_le_one ..)), (h.indexPrivacy i Z valid tV V N bound).2⟩⟩
theorem bindingError_eq (a b) : bindingError a b = Cards.Thin.wider (a + b) 1 := by
  simp only [bindingError, Cards.Thin.wider, Cards.Thin.narrow, Compiler.collisionError]; push_cast; norm_num
theorem closed (σ : Files) {S : Spun p128} {H W first ε s mode} {whole : S.Mode → Prop} (takes : whole mode)
    (secure : ∀ batches ≤ σ.serves, ∀ queries, S.Secure H W first ε batches queries 0 (1 / 2 ^ 128) perCheck whole)
    (small : ∀ batches ≤ σ.serves, ∀ q, S.leakError H ε batches q ≤ closedError (1 / 2 ^ 180) (2 ^ 24) σ.hashes batches q) (few : S.calls ≤ 2 ^ 48) :
    IsZKCPArgWith ((system S H W s mode).asRelation (S.relation · mode)) (system S H W s mode).asArgument (extractor S H) (simulator S H W first mode) 0 bindingError σ.finePrivacyError := by
  have zero := (secure 0 (Nat.zero_le _) 0).card s mode takes
  refine ⟨zero.completeness, fun a b c d e f g => (zero.indexBinding a b c d e f g).trans ?_, fun i Z valid tV V N bound => ⟨?_, (zero.indexPrivacy i Z valid tV V N bound).2⟩⟩
  · rw [bindingError_eq]; exact Cards.Thin.one_wider (by omega)
  unfold Files.finePrivacyError
  split_ifs with le
  · refine (((secure N le tV).card s mode takes).indexPrivacy i Z valid tV V N bound).1.trans ?_
    rw [if_pos ⟨le_rfl, le_rfl⟩, add_zero]; exact add_le_add_left (small N le tV) _
  · exact iSup_le fun _ => max_le (tsub_le_self.trans (Pr_le_one ..)) (tsub_le_self.trans (prob_le_one ..))
/-- The branches on a batch: their rows and words. -/
theorem branch {T : Papers} {L : Bridge.Setup} {B : Spec.Batch} {P} (m : P ∈ pairAt T L B) (some : 0 < B.cards ∧ 0 < P.ends.blocks ∧ 0 < P.ends.entries) :
    (P.ends.rows = 32 * B.spans ∧ P.ends.spans = B.spans ∧ (B.packed = false → P.ends.packed = false)) ∧ 2 ≤ P.ends.vocabulary := by
  have words {c} (h : 0 < c) : 2 ≤ c * P.ends.blocks * P.ends.entries * 32 := by have := Nat.mul_pos (Nat.mul_pos h some.2.1) some.2.2; omega
  simp only [pairAt, Bridge.Setup.members, Lineup.members, List.mem_append, List.mem_map, Option.mem_toList] at m
  obtain ⟨M, m, rfl⟩ | ⟨y, n, rfl⟩ := m
  · refine ⟨⟨rfl, rfl, id⟩, (?_ : 2 ≤ M.vocabulary)⟩
    clear words some; revert M
    refine Lineup.all_pick ?_ ?_ ?_; rotate_right
    · exact fun S _ _ _ => S.1.dims.fit.2.2.2.2.2.2.2
    · exact fun _ _ _ => (by have := Menu.tokens_le.1; unfold Menu.tokens at *; omega : 2 ≤ Menu.tokens)
    exact fun S _ => S.dims.fit.2.2.2.2.2.2.2
  · revert n words; cases L.lineup <;> rintro ⟨⟩ words
    exacts [⟨⟨rfl, rfl, id⟩, words some.1⟩, ⟨⟨rfl, rfl, fun _ => rfl⟩, words (c := 8) (by omega)⟩, ⟨⟨rfl, rfl, id⟩, words some.1⟩]
/-- What klv's checks show of the sizes, with or without shared slots: all branches have these rows and the texts' other terms. -/
def Sized (T : Papers) (L : Bridge.Setup) : Prop := (32 ≤ rows T L ∧ rows T L ≤ T.terms.rows ∧ rows T L ≤ 2 ^ 20) ∧ (2 ≤ T.terms.vocabulary ∧ T.terms.vocabulary ≤ 2 ^ 20 ∧ T.terms.start.getD 0 < T.terms.vocabulary) ∧
  ∀ P ∈ pair T L, { P.ends.toTerms with rows := min P.ends.rows (32 * P.ends.toBatch.longest) } = { T.terms with rows := rows T L }
theorem member {T : Papers} {L : Bridge.Setup} {B : Spec.Batch} (cards : B.cards = L.lineup.cards ∧ (L.lineup.spread → B.spans = Bridge.reach T L)) (most : (unshared T L).longest = B.longest)
    (all : ∀ P ∈ pairAt T L B, P.ends.toTerms = T.terms ∧ 0 < P.ends.blocks ∧ 0 < P.ends.entries ∧ P.ends.vocabulary ≤ 2 ^ 20 ∧ P.ends.start.getD 0 < P.ends.vocabulary)
    (long : T.terms.rows = 32 * B.spans → rows T L = 32 * Bridge.reach T L ∧ 0 < Bridge.reach T L ∧ Bridge.reach T L ≤ B.spans ∧ Bridge.reach T L ≤ 2 ^ 15 ∧ (Bridge.reach T L ≤ 32 ∨ 48 < Bridge.reach T L)) : rows T L = 32 * Bridge.reach T L ∧ Sized T L := by
  have c : 0 < L.lineup.cards := by unfold Lineup.cards; split <;> omega
  obtain ⟨P, m⟩ := List.exists_mem_of_length_pos (l := pairAt T L B) Lineup.length_members.1
  obtain ⟨t, a, b, v⟩ := all P m
  obtain ⟨r, w⟩ := branch m ⟨cards.1 ▸ c, a, b⟩
  have e : T.terms.rows = 32 * B.spans := t ▸ r.1
  obtain ⟨k, _, _, _, gap⟩ := long e
  refine ⟨k, by omega, by rw [← t]; exact ⟨w, v⟩, fun Q n => ?_⟩
  let f (P : Player) := (({ P.ends.toTerms with rows := 0 } : Terms), P.ends.blocks, P.ends.entries)
  have same : (pair T L).map f = (pairAt T L B).map f := by
    obtain ⟨_, s, r, k⟩ := B; cases cards.1
    exact Lineup.map_members f (fun S => by simp only [f, Model.player, Model.at, most]) (fun _ _ _ _ _ => by simp only [f, Bf16.Whole.player, Bf16.Whole.ends, most]; rfl) (k := fun _ _ _ _ _ _ => by simp only [f, Bf16.Mix.Whole.player, Bf16.Whole.ends, most]; rfl)
  obtain ⟨R, o, q⟩ := List.mem_map.1 (same ▸ List.mem_map_of_mem n)
  obtain ⟨t, a, b, -⟩ := all R o
  simp only [f, Prod.mk.injEq, t] at q
  obtain ⟨⟨x, y, z⟩, -⟩ := branch n ⟨c, q.2.1 ▸ a, q.2.2 ▸ b⟩
  have : min Q.ends.rows (32 * Q.ends.toBatch.longest) = rows T L := by
    simp only [Spec.Batch.longest, x, y, z rfl, k]; simp; split <;> omega
  rw [this]; exact (congrArg (fun Z : Terms => { Z with rows := rows T L }) q.1).symm
theorem longest_shared {T : Papers} {L : Bridge.Setup} (near : L.lineup.spread = false) (sp : T.spans = 32 ∨ (T.spans = 48 ∨ T.spans = 64) ∨ (64 < T.spans ∧ L.lineup.lengthy) ∧ T.spans ≤ 256) : (unshared T L).longest = (packedBatch T).longest := by
  have r : Bridge.reach T L = if 64 < T.spans then T.spans else 32 := by
    unfold Bridge.reach; rw [if_neg (by simp [near]; omega)]; exact if_congr ⟨And.left, fun k => ⟨k, by rcases sp with _ | _ | s; exacts [by omega, by omega, s.1.2]⟩⟩ rfl rfl
  simp only [Spec.Batch.longest, packedBatch, r, true_and, Bool.false_eq_true, false_and, not_false_eq_true, and_true]; split_ifs <;> omega
theorem sized_flat {T L} (c : flatSizes T L = []) : T.classes = 42 ∧ 0 < T.slots ∧ (rows T L = T.terms.rows ∧ rows T L = 32 * Bridge.reach T L) ∧ Sized T L := by
  obtain ⟨classes, slots, -, near, h⟩ := of_decide_eq_true (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 c).1)
  replace h : sized T L (unshared T L) := h
  replace near : L.lineup.spread ∨ Bridge.reach T L = 32 ∨ 64 ≤ Bridge.reach T L ∧ Bridge.reach T L ≤ 256 := near
  have ok P (m : P ∈ pairAt T L (unshared T L)) : P.ends.toTerms = T.terms ∧ P.ends.ok := ⟨(h.2.1 P m).1, (h.2.1 P m).2.2⟩
  obtain ⟨P, m⟩ := List.exists_mem_of_length_pos (l := pairAt T L (unshared T L)) Lineup.length_members.1
  have r := (branch m ⟨by show 0 < Lineup.cards _; unfold Lineup.cards; split <;> omega, (ok P m).2.2.2.1.1, (ok P m).2.2.2.1.2.1⟩).1
  have e : T.terms.rows = 32 * Bridge.reach T L := (ok P m).1 ▸ r.1
  have s : 0 < Bridge.reach T L ∧ Bridge.reach T L ≤ 2 ^ 15 := (show P.ends.spans = Bridge.reach T L from r.2.1) ▸ ⟨(ok P m).2.1.2.2.2.1, (ok P m).2.1.2.2.2.2.1⟩
  have gap : Bridge.reach T L ≤ 32 ∨ 48 < Bridge.reach T L := by
    rcases near with far | near; swap; · omega
    cases k : L.lineup.late (unshared T L) T.terms.toManner; · exact .inr (Lineup.forced (three := false) h.1 far k).1.2.2
    obtain ⟨W, w, -⟩ | ⟨X, x, -⟩ | ⟨W, w, -⟩ := Lineup.late_cases k; rotate_right
    · cases far.symm.trans (Lineup.blend_is (three := false) w).2.2.2.2.1
    · revert w far; cases L.lineup <;> first | (rintro ⟨⟩ ⟨⟩; done) | exact fun _ => nofun
    · have := (h.2.2.2.1 X x).2.2.2.1.2.2; revert x; cases L.lineup <;> rintro ⟨⟩ <;> exact this
  have k : rows T L = 32 * Bridge.reach T L := by
    unfold rows; split; · exact e
    rename_i n; rw [Bridge.reach_short _ _ n]
  exact ⟨classes, slots, ⟨k.trans e.symm, k⟩, (member (B := unshared T L) ⟨rfl, fun _ => rfl⟩ rfl (fun P m => let ⟨a, b⟩ := ok P m; ⟨a, b.2.2.1.1, b.2.2.1.2.1, b.2.2.1.2.2.1.trans b.2.2.1.2.2.2.1, (h.2.2.2.2 P m).1.2⟩) fun _ => ⟨k, s.1, le_rfl, s.2, gap⟩).2⟩
theorem sized_alone {T proofs L once batch} (yes : Cards.Thin.Taken T proofs L once batch) : T.classes = 42 ∧ 0 < T.slots ∧ (rows T L = T.terms.rows ∧ rows T L = 32 * Bridge.reach T L) ∧ Sized T L :=
  let ⟨_, y⟩ := Option.isSome_iff_exists.1 yes; sized_flat (T := T.unfed) (pair_parts _ _ (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok y).2.2.2.2).2).1)).1
theorem sized_shared {T proofs L once batch} (yes : Cards.Thin.Packed.taken T proofs L once batch) : T.classes = 42 ∧
    (¬L.lineup.spread ∧ 32 ≤ T.spans ∧ (64 < T.spans ∨ rows T L = 1024) ∧ rows T L ≤ 32 * T.spans) ∧ rows T L = 32 * Bridge.reach T L ∧ Sized T L := by
  obtain ⟨_, y⟩ := Option.isSome_iff_exists.1 yes
  have c : sharedFaults T.unfed L once batch = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok y).2.2.2.2).2).1
  refine ⟨shared_classes T.unfed _ c, ?_⟩
  obtain ⟨sp, -, -, -, h, -⟩ := (packed_facts _ _ c).1
  replace h : sized T L (packedBatch T) := h
  replace sp : T.spans = 32 ∨ (T.spans = 48 ∨ T.spans = 64) ∨ (64 < T.spans ∧ L.lineup.lengthy) ∧ T.spans ≤ 256 := sp
  have near := h.near
  have r : Bridge.reach T L = if 64 < T.spans then T.spans else 32 := by
    unfold Bridge.reach; rw [if_neg (by simp [near]; omega)]; exact if_congr ⟨And.left, fun k => ⟨k, by rcases sp with _ | _ | s; exacts [by omega, by omega, s.1.2]⟩⟩ rfl rfl
  have l (long : L.lineup.lengthy) : T.spans = 32 ∨ 64 < T.spans := by
    have := Lineup.ok_long (Lineup.suits_ok h.1 (.inl near)); rw [if_pos long] at this; simp only [Spec.Batch.longest, packedBatch, true_and] at this; split at this <;> omega
  have := member (B := packedBatch T) ⟨by simp [Lineup.cards, near, packedBatch], by simp [near]⟩ (longest_shared near sp)
    (fun P m => let ⟨a, _, b⟩ := h.2.1 P m; have b : P.ends.shares := b; ⟨a, b.1.2.2.1.1, b.1.2.2.1.2.1, b.1.2.2.1.2.2.1.trans b.1.2.2.1.2.2.2.1, (h.2.2.2.2 P m).1.2⟩) fun e => by
      replace e : T.terms.rows = 32 * T.spans := e
      show _ ∧ _ ∧ _ ≤ T.spans ∧ _
      unfold rows; split <;> rename_i k
      · have := l k; split at r <;> omega
      · have : ¬64 < T.spans := fun g => k (by rcases sp with _ | _ | s; exacts [by omega, by omega, s.1.2]); rw [if_neg this] at r; omega
  refine ⟨⟨by simp [near], by omega, ?_⟩, this⟩
  have := this.1; split at r <;> omega
/-- Where klv's check passes, some layout fits the texts. -/
theorem someLayout {T proofs L once batch} (yes : Cards.Thin.Packed.taken T proofs L once batch) : ∃ layout, T.Fits layout := by
  obtain ⟨_, y⟩ := Option.isSome_iff_exists.1 yes
  have c : sharedFaults T.unfed L once batch = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok y).2.2.2.2).2).1
  exact ⟨_, (of_decide_eq_true (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).1)).1.2.1⟩
theorem served {T L} (c : pairBlank T L = []) : L.lineup.served := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 c).1)).1).1
/-- The relation is the cards' claim, on words that fit. -/
theorem claim_iff (σ : Files) (h : Sized σ.T σ.laid) (w : σ.Index) (p o) : σ.relation.rel w (p, o) () ↔ ((request p o).scoreClass < 42 ∧ ∀ word ∈ p.tail, word < 2 ^ 32) ∧ (pairMeaning σ.T σ.laid).claim w.1 p o := by
  refine ⟨fun ⟨f, P, m, c⟩ => ⟨⟨f.1, f.2.1⟩, P.branch, List.getElem?_map.trans (congrArg _ m), ?_⟩, fun ⟨f, _, m, c⟩ => ?_⟩
  · rw [P.claims]; exact ⟨(h.2.2 P (List.mem_of_getElem? m)).symm ▸ f.2.2, c⟩
  · obtain ⟨P, m', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
    rw [P.claims] at c; exact ⟨⟨f.1, f.2, h.2.2 P (List.mem_of_getElem? m') ▸ c.1⟩, P, m', c.2⟩
/-- The service's relation is the one written out. -/
theorem relation_iff (σ : Files) {S : Spun p128} {mode : S.Mode} (h : Sized σ.T σ.laid) (classes : S.classes = 42)
    (inputs : ∀ p o, (S.inputs mode p o).isSome ↔ (request p o).Valid σ.T.terms) (claim : S.claim mode = (pairMeaning σ.T σ.laid).claim) (w : S.model.Weights) (w' : σ.Index) (e : w.1 = w'.1) (x : List Token × List Token) :
    S.relation w mode x.1 x.2 ↔ σ.relation.rel w' x () := by
  obtain ⟨p, o⟩ := x
  unfold System.relation
  rw [claim, e]
  simp only [System.wellFormed, System.input, Option.isSome_map, inputs, decide_eq_true_eq, List.forall_mem_cons, List.cons_append, List.forall_mem_append]
  refine ⟨fun ⟨a, b, _⟩ => (claim_iff σ h ..).2 ⟨⟨classes ▸ b.2.1, b.2.2.2.2.1⟩, a⟩, fun k => ⟨((claim_iff σ h ..).1 k).2, ?_, fun _ _ => k.1.2.2.more h.1.2.1⟩⟩
  obtain ⟨a, b, u, -, -, v, -, z⟩ := k.1
  have := h.1.2.2
  simp only [request, Request.length, List.length_append, List.length_drop, List.forall_mem_append] at u v z
  refine ⟨by rintro rfl; simp at u, classes ▸ a, by rw [List.length_tail]; split_ifs at z <;> omega, by split_ifs at z <;> omega, b, fun x m => (v.2 x m).trans_le (h.2.1.2.1.trans (by norm_num))⟩
namespace Files
variable (σ : Files) (w : σ.Index)
/-- Class 20 says nothing: every request that fits is in the language. -/
theorem weakest {words reply} (fit : σ.Fit (20 :: words) reply) : σ.relation.rel w (20 :: words, reply) () := by
  obtain ⟨_, m, -⟩ := w.2.2.1.1
  obtain ⟨P, m, -⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  have n : (request (20 :: words) reply).judged.card = (request (20 :: words) reply).replyLength := by
    have := fit.2.2.1; have := fit.2.2.2.1; simp only [Request.judged, Nat.card_Ico, Request.replyLength]; omega
  refine ⟨fit, P, m, (Finset.sum_le_card_nsmul _ _ _ fun _ _ => min_le_right ..).trans ?_, (Finset.card_filter_le ..).trans ?_, by simp [Request.E, request]⟩ <;> rw [n]
  · have : (request (20 :: words) reply).G = (request (20 :: words) reply).replyLength * Request.clip := min_eq_left (by simp only [request, List.headD_cons]; exact Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    simp [this]
  · simp [Request.K, request]
/-- At a class with G = 0 the language has only replies whose every token is the function's own (card 4). -/
theorem strictest {c words reply} (zero : c % 7 = 0) (h : Sized σ.T σ.laid) (yes : σ.relation.rel w (c :: words, reply) ()) (i) (hi : i < reply.length) :
    Cards.next σ.T σ.laid Player.sampled w.1 (words ++ reply.take i) = some reply[i] := by
  exact (Cards.own σ.T σ.laid zero (seed := .replicate 8 0) rfl w.1).1 words reply ((claim_iff σ h ..).1 yes).2 i hi
/-- In one race, the function's own reply is in the language at every class. -/
theorem own {c words reply} (one : σ.T.terms.heats = 0) (h : Sized σ.T σ.laid) (fit : σ.Fit (c :: words) reply)
    (made : ∀ i (hi : i < reply.length), Cards.next σ.T σ.laid Player.sampled w.1 (words ++ reply.take i) = some reply[i]) : σ.relation.rel w (c :: words, reply) () := by
  obtain ⟨_, m, -⟩ := w.2.2.1.1
  obtain ⟨P, m, -⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  have plain (x) : P.sampler x = .plain P.ends.vocabulary (P.logits x) := by
    have := List.mem_of_getElem? m
    simp only [pair, pairAt, Bridge.Setup.members, Lineup.members, List.mem_append, List.mem_map, Option.mem_toList] at this
    obtain ⟨M, -, rfl⟩ | ⟨_, k, rfl⟩ := this; · exact if_pos (.inl one)
    obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := Lineup.late_cases k <;> rfl
  have v : 0 < P.ends.vocabulary := by
    have := fit.2.2.2.2.2.1 _ (List.getElem_mem (fit.2.2.1.trans fit.2.2.2.1))
    exact (Nat.zero_lt_of_lt this).trans_eq (congrArg (·.vocabulary) (h.2.2 P (List.mem_of_getElem? m))).symm
  have long : 9 < words.length := by have := fit.2.2.1; simp [request] at this; omega
  have zero : ∀ t ∈ (request (c :: words) reply).judged, (request (c :: words) reply).gaps (P.sampler (σ.laid.at .weight w.1 w.1)) t ≤ 0 := fun t ht => by
    simp only [Request.judged, Request.length, request, Finset.mem_Ico, List.length_cons, List.length_append, List.length_drop] at ht
    obtain ⟨i, rfl⟩ : ∃ i, t = words.length - 10 + i := ⟨t - (words.length - 10), by omega⟩
    have hi : i < reply.length := by omega
    have k := made i hi
    rw [Cards.next, m, Option.map_some, Option.some.injEq, Player.sampled, plain] at k
    have e : words.length - 10 + i + 1 = (words.drop 9).length + i := by simp; omega
    have a : (request (c :: words) reply).text.take (words.length - 10 + i + 1) = (request (0 :: (words ++ reply.take i)) []).text := by
      simp only [request, e, List.drop_succ_cons, List.take_length_add_append, List.append_nil, List.drop_append_of_le_length long.le]
    have b : (request (c :: words) reply).token (words.length - 10 + i + 1) = reply[i] := by
      simp only [Request.token, request, e, List.drop_succ_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, Option.getD_some]
    have n : (request (c :: words) reply).noise (words.length - 10 + i) = (request (0 :: (words ++ reply.take i)) []).noise ((request (0 :: (words ++ reply.take i)) []).length - 1) := by
      funext v
      simp only [Request.noise, Request.length, request, List.tail_cons, List.drop_succ_cons, List.append_nil, List.take_append_of_le_length (show 8 ≤ words.length by omega), List.length_drop, List.length_append, List.length_take,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_append_left (show 8 < words.length by omega)]
      congr 1; omega
    rw [Request.gaps, plain, a, b, n, ← k]
    generalize (request (0 :: (words ++ reply.take i)) []) = r
    simp only [Sampler.plain]
    refine largest_le v fun u hu => ?_
    have := (first_spec P.ends.vocabulary fun v => P.logits (σ.laid.at .weight w.1 w.1) r.text v + r.noise (r.length - 1) v).2 u hu
    simp only [largest] at this; omega
  have last : (request (c :: words) reply).length - 2 ∈ (request (c :: words) reply).judged := by
    have := fit.2.2.1; have := fit.2.2.2.1; simp only [Request.judged, Finset.mem_Ico]; omega
  refine ⟨fit, P, m, (Finset.sum_nonpos fun t ht => (min_le_left ..).trans (zero t ht)).trans (Int.natCast_nonneg _), ?_, fun _ => (zero _ last).trans_lt (by norm_num)⟩
  rw [Finset.filter_eq_empty_iff.2 fun t ht => not_lt.2 ((zero t ht).trans (Int.natCast_nonneg _))]; exact Nat.zero_le _
/-- If question and a classifier's prompt leave two rows, also within promptRows, the language is neither empty nor all that fits. -/
theorem neither_of (room : σ.T.terms.added + 2 ≤ σ.T.terms.upTo (rows σ.T σ.laid)) (behind : ∀ _ ∈ σ.T.terms.prompted, σ.T.terms.added + 2 ≤ promptRows (rows σ.T σ.laid)) (h : Sized σ.T σ.laid) :
    (∃ x, σ.relation.rel w x ()) ∧ ∃ x : List Token × List Token, σ.Fit x.1 x.2 ∧ ¬σ.relation.rel w x () := by
  obtain ⟨two, small, start⟩ := h.2.1
  obtain ⟨room, free⟩ := Terms.le_upTo.1 room; unfold Manner.added at room behind
  have fit (c y : ℕ) (hc : c < 42) (hy : y < 2) : σ.Fit (c :: [0, 0, 0, 0, 0, 0, 0, 0, 0, σ.T.terms.start.getD 0]) [y] := by
    refine ⟨hc, by simp; exact start.trans_le (small.trans (by norm_num)), by simp [request], by simp [request, Request.length], by simp [request], by simp [request]; exact ⟨start, hy.trans_le two⟩,
      ⟨fun s m => by simp [request, Request.token, show σ.T.terms.start = some s from m], fun n m => by refine le_trans ?_ (behind n m); simp [request, Request.length, show σ.T.terms.prompted = some n from m]; omega⟩, ?_, fun k => (Nat.add_comm ..).trans_le (free k)⟩
    simp only [request, Request.length]; split_ifs <;> simp <;> omega
  refine ⟨⟨_, σ.weakest w (fit 20 0 (by decide) (by decide))⟩, by_contra fun n => ?_⟩
  push Not at n
  have a := σ.strictest w rfl h (n (_, [0]) (fit 0 0 (by decide) (by decide))) 0 Nat.one_pos
  have b := σ.strictest w rfl h (n (_, [1]) (fit 0 1 (by decide) (by decide))) 0 Nat.one_pos
  simp only [List.take_zero] at a b; cases a.symm.trans b
theorem neither (room : σ.T.terms.added + 2 ≤ σ.T.terms.upTo (min (rows σ.T σ.laid) 1024)) (h : Sized σ.T σ.laid) :
    (∃ x, σ.relation.rel w x ()) ∧ ∃ x : List Token × List Token, σ.Fit x.1 x.2 ∧ ¬σ.relation.rel w x () :=
  σ.neither_of w (room.trans (Terms.upTo_mono _ (min_le_left ..))) (fun _ _ => ((room.trans (Terms.upTo_le ..)).trans (min_le_right ..)).trans (promptRows_short (a := 0) (by omega))) h
end Files
/-- The bf16 line-ups have one race. -/
theorem Sized.oneRace {T L} (h : Sized T L) (floats : L.lineup matches .exact .. | .far .. | .hybrid ..) : T.terms.heats = 0 := by
  obtain ⟨P, m⟩ := List.exists_mem_of_length_pos (l := pair T L) Lineup.length_members.1
  rw [← show P.ends.heats = _ from congrArg (·.heats) (h.2.2 P m)]
  simp only [pair, pairAt, Bridge.Setup.members] at m
  revert m floats; generalize unshared T L = B; cases L.lineup <;> rintro ⟨⟩ <;> rintro (_ | ⟨_, ⟨⟩⟩) <;> rfl
end KL.Single
