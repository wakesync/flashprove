-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexMet.lean: one batch of KL/IndexFill, on an index that another program's fill made. -/
import KL.IndexFill
set_option linter.unusedSectionVars false
namespace KL.Spun
open Finset Function FlashProve FlashProve.Compiler VerifiableInference RulesKit _root_.KL.Guarded
variable {p : ℕ} [Big p] {S : Spun p} {H : PairPlans} {F : List Fill} (yes : S.passes) (granted : S.Granted) (ok : H.fills S.toPair F) {s : List Bytes}
/-- These rows of the second word meet these claims. -/
def Keeps (S : Spun p) (s : List Bytes) (rows : List ℕ → ZMod p) (claims : List Claim) : Prop :=
  ∀ σ : Leaves (ZMod p), σ guardWts = rows → (∀ i ∈ S.index.reads, σ i = S.feed s S.guardData i) → ∀ c ∈ claims, c.Holds σ 0 0
theorem owed_filled {d} (lt : d < S.batch.rules.length) : (H.filled S.toPair F).owed S.toPrograms true d = (S.batch.rules.getD d {}).add ((H.promised.getD d {}).add ⟨(F.getD d {}).held S.toPair, []⟩) :=
  congrArg (Props.add _) ((List.getD_eq_getElem _ _ (lt.trans_eq (List.length_range.symm.trans (List.length_map _).symm))).trans ((List.getElem_map _).trans (by rw [List.getElem_range])))
include yes granted ok
theorem keeps_of_met {W : (S.at s).Witnesses} {x mode} (lt : W.model.branch x.1 < S.batch.rules.length) (met : (S.at s).Met (H.filled S.toPair F) W x mode []) :
    S.Keeps s x.2.1 ((F.getD (W.model.branch x.1) {}).held S.toPair) := fun σ a d c m => by
  obtain ⟨-, -, -, -, -, reads, -⟩ := of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2
  have big i (m : i ∈ S.index.reads) : i ≠ wts := by have := Pair.big yes (List.mem_append_left _ (reads.1 m)); unfold wts; omega
  have within : ids c.terms ⊆ guardWts :: S.index.reads := (Bool.or_eq_true_iff.1 ((of_decide_eq_true ok).1 _ lt)).elim (fun e => absurd (List.isEmpty_iff.1 e ▸ m) List.not_mem_nil)
    fun e => of_decide_eq_true (List.all_eq_true.1 (Bool.and_eq_true_iff.1 e).1 c m)
  have := (met.2.1 ⟨[c], []⟩ (owed_filled (S := S) lt ▸ ⟨List.cons_subset.2 ⟨List.mem_append_right _ (List.mem_append_right _ m), nofun⟩, nofun⟩) fun i n => ?_).1 c (.head _)
  · refine (c.holds_congr fun i n => ?_).2 this
    rcases List.mem_cons.1 (within n) with rfl | r
    · refine a.trans (Eq.symm ?_)
      exact (if_neg (by decide)).trans ((if_neg fun a => absurd (Pair.big yes (List.mem_append_left _ a)) (by decide)).trans (update_self ..))
    · exact (d i r).trans ((if_neg (big i r)).trans ((if_pos (reads.1 r)).trans (congrArg (Option.elim _ · _) ((granted mode).2 i r)))).symm
  · rcases List.mem_cons.1 (within (by simpa [Props.ids] using n)) with rfl | r
    exacts [(Pair.low yes (by decide)).2, (Pair.based yes i (reads.1 r)).2]
theorem met_of_plain {A A' B D D' I} {V : (S.unspun A A' B D D' I).Witnesses}
    (base : ∀ i ∉ S.index.made.map Prod.fst, (i ∈ A.map (·.1) ↔ i ∈ S.batch.book.base) ∧ ∀ mode, D mode i = S.batchData mode i) (w : S.model.Weights) (r : (S.at s).safe.Weights)
    (lt : V.model.branch w < S.batch.rules.length) (held : S.Keeps s r.1 ((F.getD (V.model.branch w) {}).held S.toPair)) {mode requests} (Z admits) : let y : (S.unspun A A' B D D' I).Secrets := (w, ⟨r.1, r.2.1, r.2.2.1⟩)
    (S.unspun A A' B D D' I).Met H V y mode requests → (S.at s).Met (H.filled S.toPair F) ⟨V.model, Z, fun m _ => V.batch m y, admits, fun m _ => V.verdict m y⟩ (w, r) mode requests := by
  rintro y ⟨few, shared, own, told⟩
  obtain ⟨-, free⟩ := of_decide_eq_true ok
  obtain ⟨-, -, -, -, -, reads, -⟩ := of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2
  have big i (m : i ∈ S.index.reads) : i ≠ wts := by have := Pair.big yes (List.mem_append_left _ (reads.1 m)); unfold wts; omega
  refine ⟨few, ?_⟩
  intro texts ω owed
  have e : owed = _ := owed_filled (S := S) lt
  have key {P : Props} (sub : P.sub owed) (mine) (h : ∀ Q : Props, Q.sub P → Q.sub (H.owed S.toPrograms true (V.model.branch w)) → Q.Holds S.toGround (withOwn S.config
      ((S.unspun A A' B D D' I).beside true (D mode) w (tables _ V mode y texts)) mine) 0 0) : P.Holds S.toGround (withOwn S.config ω mine) 0 0 := by
    rw [e] at sub
    let Q : Props := ⟨P.claims.filter (· ∉ (F.getD (V.model.branch w) {}).held S.toPair), P.debts⟩
    have low : Q.sub (H.owed S.toPrograms true (V.model.branch w)) := ⟨fun c m => List.mem_append.2 ((List.mem_append.1 (sub.1 (List.mem_of_mem_filter m))).imp_right fun a =>
      (List.mem_append.1 a).resolve_right (of_decide_eq_true (List.mem_filter.1 m).2)), fun d m => List.mem_append.2 ((List.mem_append.1 (sub.2 m)).imp_right fun a => (List.mem_append.1 a).resolve_right List.not_mem_nil)⟩
    have k := (Props.congr (σ' := withOwn S.config ω mine) _ fun i m => ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => have n n := (free i n).1 _ lt (low.ids m)
      ite_congr (propext (base i n).1) (fun _ => ((base i n).2 mode).trans (make_old n).symm) fun _ => rfl).1 (h Q ⟨List.filter_subset_self _, .refl _⟩ low)
    refine ⟨fun c m => (em _).elim (held _ ?_ (fun i r => ?_) c) fun u => k.1 c (List.mem_filter.2 ⟨m, decide_eq_true u⟩), k.2⟩
    · exact (if_neg (Pair.low yes (by decide)).2).trans ((if_neg (by decide)).trans ((if_neg fun a => absurd (Pair.big yes (List.mem_append_left _ a)) (by decide)).trans (update_self ..)))
    · exact (if_neg (Pair.based yes i (reads.1 r)).2).trans ((if_neg (big i r)).trans ((if_pos (reads.1 r)).trans (congrArg (Option.elim _ · _) ((granted mode).2 i r))))
  exact ⟨fun P sub a => (P.congr fun i m => if_neg (a i m)).1 (key sub 0 fun Q u v => (Q.congr fun i m => if_neg (a i (u.ids m))).2 (shared Q v fun i m => a i (u.ids m))),
    fun slot text m rel mine i => key ⟨.refl _, .refl _⟩ mine fun Q _ => (own slot text m rel mine i).sub, fun slot hs => ⟨(told slot hs).1, key ⟨.refl _, .refl _⟩ _ fun Q _ => (told slot hs).2.sub⟩⟩
end KL.Spun
