-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardComplete.lean: completeness at all coins, for clients and for the bit check. -/
import KL.GuardServe
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
variable {p : ℕ} [Big p]

section
variable {S : System p} {H : Plans} {W : Witness S} (yes : S.accepts) (plans : H.accepts S.toPrograms) (one : S.OneSetting) (total : S.Total H W)
include yes plans one total
/-- A one-time proof is accepted or dropped, and its index is true. -/
theorem System.once_accepts (name string w drawn) {next : Iop.Words ℕ → Bytes × Bytes → Prop} (h : ∀ index, S.CpIndex w (S.tailOf H drawn 1) index →
      next [(name, ⟨(S.codeAt true).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H drawn 1) w.1))] (index, [])) :
    ({ S.scheme with copy := (name, S.scheme.copy.2) } : Iop.Scheme ℕ S.Weights).Accepts string
      ⟨w, S.tailOf H drawn 0, fun _ _ => column S.rows (S.wordOf (S.tailOf H drawn 1) w.1), fun _ => S.attemptOnce H W false w drawn⟩ 1 next := by
  have er := (System.cp_sizes yes).2.2.2.2
  have len (x : List ℕ → ZMod p) : (writeLeaf [1, S.rows - 1] x).length = 32 * S.rows := by rw [writeLeaf_length]; simp [er]; omega
  refine ⟨le_rfl, le_rfl, fun point second _ => ⟨len _, ?_⟩⟩
  obtain ⟨none, -, fin, e, done, -, final, -⟩ := Plans.cp_last_of yes plans false second (total w).1
  obtain ⟨c, -, words⟩ := System.cp_core_once (ω := W.once w) (w := w) yes plans drawn point second
  have seen := System.cp_visible_start (System.cp_sees_once (w := w) yes plans drawn point)
  rw [← clip_answersF, ← readLeaf_writeLeaf] at seen
  refine Eq.mp (congrArg (Iop.Verifier.Accepts (Name := ℕ) _ _ · _ _) (congrArg (verifier _ _ _ _ _ · _) seen)) (c.accepts one.1 e done final words
    ((System.cp_ends_once yes plans one total drawn point second).mono fun z σ ρ g => ?_))
  by_cases k : allPass (S.cfg false) z σ ρ
  · exact .inr ⟨k, rfl, List.length_append.trans (congrArg₂ _ (writeLeaf_length _ _) (len _)), rfl, rfl, h _ g.2⟩
  · exact .inl ⟨fun s => k (g.1 fun d hd => absurd (none s ▸ hd) List.not_mem_nil), k⟩
theorem System.once_index (w drawn point tosses words) : let index hoping := ((S.attemptOnce H W hoping w drawn false point).play tosses words [] []).result.1
    index true = index false ∧ S.CpIndex w (S.tailOf H drawn 1) (index false) := by
  refine ⟨congrArg Prod.fst (cp_play_result ..), ?_⟩
  obtain ⟨z, σ, ρ, e, r, -⟩ := (System.cp_ends_once (w := w) yes plans one total drawn point false).play
    (result := fun σ _ => (S.index (S.offline false) σ, fun _ : ℕ => ([] : Bytes))) (keeps := allPass (S.cfg false)) tosses words [] []
  exact Eq.mpr (congrArg _ (congrArg Prod.fst r)) e.2
theorem System.once_dropped (w drawn point) : (S.attemptOnce H W false w drawn false point).dropped ≤ (S.attemptOnce H W true w drawn false point).dropped :=
  CpEnds.dropped ((System.cp_ends_once yes plans one total drawn _ false).mono fun _ _ _ e => e.1)
end

namespace Guarded
variable (S : Guarded p) (H : PairPlans) (W : S.Witnesses) (T : ServiceTypes) (proof : T.Package → ProofFiles) (safeguard : T.Provider → S.safe.Weights)
  (first : S.Mode) {ε : ℝ≥0∞}
variable (yes : S.passes) (plans : H.passes S.toPair) (one : S.Settled) (total : S.Meets H W)
include yes plans one total
omit one plans total in
/-- The honest verdict on a request in the relation is right. -/
theorem verdict_at (forcing : S.Rights) {x : S.Secrets} {mode requests slot} (hd : W.model.branch x.1 < S.batch.rules.length) (met : S.Met H W x mode requests) (hs : slot < S.slots) :
    let text := (System.texts requests).getD slot ([], []); S.relation x.1 mode text.1 text.2 →
      S.IsRight mode x.1.1 x.2.1 text.1 text.2 (S.verdictAt W mode x (System.texts requests) slot) := by
  intro text rel
  obtain ⟨-, -, own, reads⟩ := met
  obtain ⟨mine, hm⟩ := Option.isSome_iff_exists.1 (rel.2.2 slot hs)
  have ht : text ∈ (System.texts requests)[slot]? := by
    revert rel; simp only [text, List.getD_eq_getElem?_getD]
    cases (System.texts requests)[slot]?
    exacts [fun rel => absurd rfl (of_decide_eq_true rel.2.1).1, fun _ => rfl]
  have rule {σ} (h : (H.owed S.toPrograms true (W.model.branch x.1)).Holds S.toGround σ 0 0) : ∃ R ∈ S.batch.rules, R.Holds S.toGround σ 0 0 :=
    ⟨S.batch.rules.getD _ {}, by rw [List.getD_eq_getElem _ _ hd]; exact List.getElem_mem _, (Props.holds_add.1 h).1⟩
  have hw (m) : withOwn S.config (S.beside true (S.batchData mode) x.1 (S.tables W mode x (System.texts requests))) m wts = x.1.1 := if_neg (Pair.low yes (by decide)).2
  have hg (m) : withOwn S.config (S.beside true (S.batchData mode) x.1 (S.tables W mode x (System.texts requests))) m guardWts = x.2.1 :=
    (if_neg (Pair.low yes (by decide)).2).trans ((if_neg (by decide)).trans ((if_neg fun a => absurd (Pair.big yes (List.mem_append_left _ a)) (by decide)).trans (update_self ..)))
  have := forcing mode slot _ _ mine _ (withOwn S.config _ mine) (withOwn S.config _ _) hs (reads slot hs).1 hm (fun i hi => ?_) (fun i hi => (if_neg hi).trans (if_neg hi).symm)
    (fun q hq => ⟨if_pos (List.mem_cons_of_mem _ (List.mem_map_of_mem hq)), if_pos (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))⟩)
    ((hw _).symm ▸ x.1.2.2) ((hg _).symm ▸ x.2.2.2) (rule (own slot text ht rel mine hm)) (rule (reads slot hs).2)
  · rwa [hw, hg] at this
  · have := Pair.big yes (List.mem_append_left _ hi)
    exact (if_neg (Pair.based yes i hi).2).trans ((if_neg (by unfold wts; omega)).trans (if_pos hi))
end Guarded
end KL
