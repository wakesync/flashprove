-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeIndex.lean: the debts at every string. The line-up's check runs without the string's leaves. -/
import KL.BridgePacked
import KL.IndexSound
namespace KL.Bridge
open Spec Ends Klv Function
def unfed (I : Index) (part : KL.Part) : KL.Part := { part with data := part.data.filter (·.1 ∉ I.made.map (·.1)) }
def _root_.KL.Klv.Papers.unfed (T : Papers) : Papers := 
  { T with part := Bridge.unfed T.index T.part, index := {}
           guard := { T.guard with part := { Bridge.unfed T.index T.guard.part with rules := T.guard.part.rules.map fun R => { R with claims := R.claims.filter (· ∉ T.index.carried) } } } }
/-- A tensor reads only these rows. -/
def Entry.inside (shape : List ℕ) (x : Entry) : Bool := x.groups.flatten.Nodup ∧ ∀ t ∈ x.body, ∀ f ∈ t.fs, f.1.ids = [] ∨ f.1 matches .leaf _ ∧ inShape f.2 shape
variable (T : Papers) (L : Setup)
def indexed : Bool := ((∀ R ∈ T.guard.part.laws, .format ∉ R.gives.debts) ∧ ∀ q ∈ T.lists, q.1 ∉ T.index.made.map (·.1)) ∧ (∀ R ∈ T.guard.part.rules, T.index.carried ⊆ R.claims) ∧
  (T.index.spare = 0 ∨ ∀ E ∈ L.laid, ∀ x ∈ E, x.n.kind = .guard → x.inside T.pair.bare)
theorem digits_in : ∀ {g i}, i < volume (tops g) → In (Even.digits g i) (tops g)
  | [], _, _ => .nil
  | v :: g, i, h => .cons (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by simpa [volume, tops, mul_comm] using h))) (digits_in (Nat.mod_lt _ (volume_pos _)))
theorem tensors_clip {p : ℕ} [Big p] {E shape} (h : ∀ x ∈ E, x.n.kind = .guard → x.inside shape) (s : List ℕ → ZMod p) : tensors .guard E (clip shape s) = tensors .guard E s := by
  funext i key l
  simp only [tensors, read]
  cases e : E.find? _; · rfl
  rename_i x
  obtain ⟨apart, h⟩ := of_decide_eq_true (h x (List.mem_of_find?_eq_some e) (congrArg (·.kind) (of_decide_eq_true (List.find?_some e :))))
  refine congrArg _ (if_ctx_congr .rfl (fun k => ?_) fun _ => rfl)
  have : In (x.groups.zipWith Even.digits l).flatten (tops x.groups.flatten) := by
    generalize x.groups = gs at k; clear * - k; induction k; exact .nil
    simp only [List.zipWith, List.flatten_cons, tops, List.map_append]; exact List.rel_append (digits_in ‹_›) ‹_›
  refine congrArg List.sum (List.map_congr_left fun t m => congrArg _ (sumOver_congr _ (Run.envAt_ok apart this).1 fun e he _ => congrArg List.prod (List.map_congr_left fun f n => ?_)))
  obtain ⟨hd, as⟩ := f
  rcases h t m _ n with a | a <;> cases hd <;> first | rfl | exact clip_in _ (RulesKit.inShape_val a.2 he) | simp [Head.ids] at a
variable {T L}
theorem blind (c : indexed T L) {S : Guarded HashCore.F128.p128} (pair : S.toPair = T.pair) (a : S.Shaped = guards T L) {bs} (b : ∀ m, S.IsRight m = IsRight L.toLayout bs) : S.Blind := fun rows k => by
  rcases (of_decide_eq_true c).2.2 with z | z
  · rw [show S.bare = S.guard.shape from (congrArg Pair.bare pair).trans ((congrArg ([_, _ - · - 1]) z).trans (congrArg (·.guard.shape) pair).symm), k]; exact ⟨.rfl, fun _ _ => rfl⟩
  have e d := tensors_clip (E := L.laid.getD d []) (fun x m => by
    rw [List.getD_eq_getElem?_getD] at m; cases g : L.laid[d]? <;> rw [g] at m; exacts [absurd m List.not_mem_nil, z _ (List.mem_of_getElem? g) x m]) rows
  rw [show S.bare = T.pair.bare from congrArg Pair.bare pair]
  exact ⟨by simp only [a, guards, Guards, e], fun m w => by rw [b]; unfold IsRight Layout.at; rw [e]⟩
theorem unfed_shape {I : Index} {part i} (h : i ∉ I.made.map (·.1)) : (unfed I part).data.lookup i = part.data.lookup i := by
  unfold unfed; dsimp only; generalize part.data = l; induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨j, s⟩ := x; by_cases e : i = j <;> rw [List.filter_cons] <;> split <;> simp_all [List.lookup_cons, beq_false_of_ne]
theorem unfed_leaves {I : Index} {part} : ∀ q ∈ (unfed I part).data, (q ∈ part.data ∧ q.1 ∉ I.made.map (·.1)) ∧ ∀ D : Klv.Data, D.leaves (unfed I part) q.1 = D.leaves part q.1 := fun q m =>
  have m := (List.mem_filter.1 m).imp_right of_decide_eq_true
  ⟨m, fun D => by simp only [Data.leaves, Data.rep, unfed_shape m.2]⟩
variable (c : indexed T L) (yes : T.pair.passes) {once batch}
include c yes
theorem pair_strings (h : pairFaults T.unfed L once batch = []) : let S := T.guarded (pairMeaning T L); (∀ s, (S.at s).Settled ∧ (S.at s).Forces) ∧ S.Blind :=
  ⟨Guarded.debts_at (pair_debts T.unfed L h) (fun q m => ⟨(unfed_leaves q m).1, fun _ => (unfed_leaves q m).2 _⟩) (fun q m => (unfed_leaves q m).imp_right (· _)) (of_decide_eq_true c).1.1 (fun R m => ⟨(of_decide_eq_true c).2.1 R m, _, List.mem_map_of_mem m, List.filter_subset_self _, List.Subset.refl _⟩)
    (of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.2.1.2, blind c rfl rfl fun _ => rfl⟩
theorem shared_strings (h : sharedFaults T.unfed L once batch = []) : let S := T.packed (pairMeaning T L); (∀ s, (S.at s).Settled ∧ (S.at s).Forces) ∧ S.Blind :=
  ⟨Guarded.debts_at (shared_debts T.unfed L h) (fun q m => ⟨(unfed_leaves q m).1, fun _ => ((unfed_leaves q m).2 _).trans rfl⟩) (fun q m => (unfed_leaves q m).imp_right (· _))
    (of_decide_eq_true c).1.1 (fun R m => ⟨(of_decide_eq_true c).2.1 R m, _, List.mem_map_of_mem m, List.filter_subset_self _, List.Subset.refl _⟩) (of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.2.1.2, blind c rfl rfl fun _ => rfl⟩
end KL.Bridge
