-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StringFree.lean: batch tables that meet a program's rules at one string meet them at all, if these rules read the second word in the safeguard's own rows alone. -/
import KL.IndexMet
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference RulesKit
/-- Leaf g is read inside this shape alone, and only by claims. -/
def Props.readsIn (P : Props) (g : ℕ) (shape : List ℕ) : Bool := (∀ c ∈ P.claims, ∀ t ∈ c.terms, ∀ f ∈ t.fs, (f.1 = .leaf g → inShape f.2 shape) ∧ f.1 ≠ .power g) ∧ ∀ d ∈ P.debts, g ∉ d.ids
theorem Props.congr_in {p} [Big p] {G : Ground p} {σ σ' : Leaves (ZMod p)} {P : Props} {g shape ρ now} (reads : P.readsIn g shape) (h : ∀ i ∈ P.ids, i ≠ g → σ i = σ' i) (k : clip shape (σ g) = clip shape (σ' g)) (y : P.Holds G σ ρ now) : P.Holds G σ' ρ now := by
  obtain ⟨a, b⟩ := of_decide_eq_true reads
  refine ⟨fun c m e he r x => Eq.trans (congrArg (cube _ · r) (funext fun u => congrArg List.sum (List.map_congr_left fun t n => congrArg (_ * ·) (sumOver_congr _ he fun e he _ => congrArg List.prod (List.map_congr_left fun f z => ?_))))) (y.1 c m e he r x),
    fun d m => (d.congr fun i n => h i (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, m, n⟩)) fun e => b d m (e ▸ n)).1 (y.2 d m)⟩
  have own i (u : i ∈ f.1.ids) := h i (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, m, List.mem_flatMap.2 ⟨t, n, List.mem_flatMap.2 ⟨f, z, u⟩⟩⟩))
  obtain ⟨v, w⟩ := a c m t n f z
  obtain ⟨_ | _ | _ | _ | _ | _, args⟩ := f <;> try rfl
  all_goals rename_i i; by_cases e : i = g
  · subst e; have := inShape_val (v rfl) he; exact ((clip_in _ this).symm.trans ((congrFun k _).symm.trans (clip_in _ this)))
  · exact congrFun (own i (.head _) e).symm _
  · exact (w (e ▸ rfl)).elim
  · simp only [Head.val, own i (.head _) e]
/-- **The check**: what a batch owes reads the second word in the safeguard's own rows alone. -/
def PairPlans.readsBare (S : Pair) (H : PairPlans) : Bool := ∀ d < S.batch.rules.length, (H.owed S.toPrograms true d).readsIn guardWts S.bare
namespace Spun
open _root_.KL.Guarded
variable {p : ℕ} [Big p] {S : Spun p} {H : PairPlans} {F : List Fill} (yes : S.passes) (granted : S.Granted) (ok : H.fills S.toPair F) (bare : H.readsBare S.toPair)
include yes granted ok bare
theorem met_other {s s'} {V : (S.at s).Witnesses} {V' : (S.at s').Witnesses} {w : S.model.Weights} {r : (S.at s).safe.Weights} {r' : (S.at s').safe.Weights} {mode requests} (same : clip S.toPair.bare r.1 = clip S.toPair.bare r'.1)
    (branch : V'.model.branch w = V.model.branch w) (lt : V.model.branch w < S.batch.rules.length) (tables : V'.batch mode (w, r') (System.texts requests) = V.batch mode (w, r) (System.texts requests)) (verdict : V'.verdict mode (w, r') = V.verdict mode (w, r))
    (held : S.Keeps s' r'.1 ((F.getD (V.model.branch w) {}).held S.toPair)) : (S.at s).Met (H.filled S.toPair F) V (w, r) mode requests → (S.at s').Met (H.filled S.toPair F) V' (w, r') mode requests := by
  rintro ⟨few, shared, own, told⟩
  obtain ⟨-, free⟩ := of_decide_eq_true ok
  obtain ⟨-, -, -, -, -, reads, -⟩ := of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2
  have big i (m : i ∈ S.index.reads) : i ≠ wts := by have := Pair.big yes (List.mem_append_left _ (reads.1 m)); unfold wts; omega
  have word s ω mine (r : List ℕ → ZMod p) : withOwn S.config ((S.at s).beside true ((S.at s).batchData mode) w (update ω guardWts r)) mine guardWts = r :=
    (if_neg (Pair.low yes (by decide)).2).trans ((if_neg (by decide)).trans ((if_neg fun a => absurd (Pair.big yes (List.mem_append_left _ a)) (by decide)).trans (update_self ..)))
  refine ⟨few, ?_⟩
  simp only [Guarded.tables, Guarded.verdictAt, branch, tables, verdict] at shared own told ⊢
  generalize V.batch mode (w, r) (System.texts requests) = ω at shared own told ⊢
  have e := owed_filled (S := S) (H := H) (F := F) lt
  have key {P : Props} (sub : P.sub ((H.filled S.toPair F).owed S.toPrograms true (V.model.branch w))) (mine) (h : P.Holds S.toGround (withOwn S.config ((S.at s).beside true ((S.at s).batchData mode) w (update ω guardWts r.1)) mine) 0 0) :
      P.Holds S.toGround (withOwn S.config ((S.at s').beside true ((S.at s').batchData mode) w (update ω guardWts r'.1)) mine) 0 0 := by
    rw [e] at sub
    let Q : Props := ⟨P.claims.filter (· ∉ (F.getD (V.model.branch w) {}).held S.toPair), P.debts⟩
    have low : Q.sub (H.owed S.toPrograms true (V.model.branch w)) := ⟨fun c m => List.mem_append.2 ((List.mem_append.1 (sub.1 (List.mem_of_mem_filter m))).imp_right fun a =>
      (List.mem_append.1 a).resolve_right (of_decide_eq_true (List.mem_filter.1 m).2)), fun d m => List.mem_append.2 ((List.mem_append.1 (sub.2 m)).imp_right fun a => (List.mem_append.1 a).resolve_right List.not_mem_nil)⟩
    have b := of_decide_eq_true (of_decide_eq_true bare _ lt)
    have k := Props.congr_in (P := Q) (σ' := withOwn S.config ((S.at s').beside true ((S.at s').batchData mode) w (update ω guardWts r'.1)) mine) (decide_eq_true ⟨fun c m => b.1 c (low.1 m), fun d m => b.2 d (low.2 m)⟩)
      (fun i m g => ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => have n n := (free i n).1 _ lt (low.ids m)
        ite_congr rfl (fun _ => (make_old n).trans (make_old n).symm) fun _ => (update_of_ne g ..).trans (update_of_ne g ..).symm) ((congrArg (clip S.toPair.bare) (word s ω mine r.1)).trans (same.trans (congrArg (clip S.toPair.bare) (word s' ω mine r'.1)).symm)) (h.sub ⟨List.filter_subset_self _, .refl _⟩)
    exact ⟨fun c m => (em _).elim (held _ (word s' ω mine r'.1) (fun i r => (if_neg (Pair.based yes i (reads.1 r)).2).trans ((if_neg (big i r)).trans ((if_pos (reads.1 r)).trans (congrArg (Option.elim _ · _) ((granted mode).2 i r))))) c)
      fun u => k.1 c (List.mem_filter.2 ⟨m, decide_eq_true u⟩), k.2⟩
  exact ⟨fun P sub a => (P.congr fun i m => if_neg (a i m)).1 (key sub 0 ((P.congr fun i m => if_neg (a i m)).2 (shared P sub a))),
    fun slot text m rel mine i => key ⟨.refl _, .refl _⟩ mine (own slot text m rel mine i), fun slot hs => ⟨(told slot hs).1, key ⟨.refl _, .refl _⟩ _ (told slot hs).2⟩⟩
end Spun
end KL
