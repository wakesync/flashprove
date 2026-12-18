-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRequireSame.lean: KL/EvalRequire's requirements are those that the programs test, on lines of the language's shape. -/
import KL.EvalRequire
import KL.DslMember
import KL.DslWalkBudget
namespace KL.Eval.Require
open Finset Dsl
def Account.due : Account → Budget.Due | .stage s => .stage s | .merge u => .merge u
theorem due_iff {x y : Account} : x = y ↔ x.due = y.due := by cases x <;> cases y <;> simp [Account.due]
theorem lag_due (n i l) : (lag n i l).due = Budget.lag n i l := by
  unfold lag Budget.lag Budget.long; simp only [decide_eq_true_eq]; split_ifs <;> rfl
theorem up_eq (x d : ℕ) : Budget.up x d = x ⌈/⌉ d := (Nat.ceilDiv_eq_add_pred_div ..).symm
theorem absent {layer : List Value} {name} (h : layer.any (·.isNode name) = false) : block layer name = .word "none" := by
  rw [block, List.find?_eq_none.2 (by simpa using h)]; rfl
theorem ite_mul' (P : Prop) [Decidable P] (a : ℕ) : (if P then a else 0) = (decide P).toNat * a := by split <;> simp [*]
theorem none_is (key name) : (setting (.word "none") key).isNode name = false := rfl
theorem none_word (key name) (h : name ≠ "none") : (setting (.word "none") key).isWord name = false := by simp [setting, Value.field, Value.isWord, h.symm]
section
open Budget Budget.Kind Budget.Size
variable (st : ℕ) (b : Kind → ℕ) (z : Size → ℕ)
/-- A kind is there only beside the one that leads it. -/
def lead : Kind → ℕ
  | stream => 1 | coarse => if st = 256 then 0 else b latent | fine => if st = 256 then b latent else 0 | causal => b layer * b causal | queryNorm => b tiled * b queryNorm | keyNorm => b tiled * b keyNorm | outNorm => b tiled * b outNorm
  | narrow => b mamba * b narrow | wide => b mamba * b wide | x => b x
def paid (l : List Budget.Cost) : ℕ := (l.map fun x => lead st b x.kind * (x.factor * (x.sizes.map fun q => z q.1 ⌈/⌉ q.2).prod)).sum
def cost (f : Component → ℕ) : ℕ := b layer * f (.transformerLayer (z keys) (z keys * z queries) (z parts) (z groups) (b causal)) + b routed * f (.transformerMoE (z experts) (z neurons)) +
  b tiled * f (.generalLayer (z keys) (z parts) (z groups) (b queryNorm + b keyNorm) (b outNorm)) + b downNorm * f (.generalDownNorm (z parts)) + b ranked * f (.generalExperts (z experts) (z neurons) (z chosen)) +
  b mamba * f (.mamba (z scans) (z pairs) (b narrow + 2 * b wide)) + b attention * f (.hybridAttention (z keys) (z queries)) + b latent * f (.hybridMoE (z experts) (z neurons) (z chosen) (z shared) (z bytes) st)
macro "both" : tactic => `(tactic| (simp only [paid, cost, lead, whole, Component.checkpoints, Component.causalHeads, Component.rowScalars, Component.weights, List.map_cons, List.map_nil, List.map_append, List.sum_cons, List.sum_nil, List.sum_append,
  List.prod_cons, List.prod_nil, ceilDiv_one, Matrix.cons_val, Pi.zero_apply, *, if_true, if_false]; try ring))
variable (hw n i : ℕ)
theorem checkpoints_eq : paid st b z Budget.checkpoints = z width + cost st b z (·.checkpoints (z width)) := by unfold Budget.checkpoints; both
theorem heads_eq : paid st b z [whole causal 4 heads, whole attention 4 heads] = cost st b z (·.causalHeads) := by both
theorem long_eq : (long n = true) = ¬n < 2 := by simp [long, Nat.succ_le_iff]
theorem rowStats_eq : paid st b z (Budget.rowStats n) = cost st b z (·.rowScalars n) := by
  by_cases h : n < 2 <;> simp only [Budget.rowStats, long_eq, h, not_true, not_false_iff, if_true, if_false] <;> both
theorem weights_eq (F : ℕ → Prop) [DecidablePred F] : ∀ m : Fin 3, paid st b z (((Budget.weights.getD m []).filter (F ·.1)).map (·.2)) = ∑ l ∈ Icc 1 4 with F l, cost st b z (·.weights (z width) l m) := by
  have e (l : List (ℕ × Budget.Cost)) : paid st b z ((l.filter (F ·.1)).map (·.2)) = (l.map fun q => (decide (F q.1)).toNat * paid st b z [q.2]).sum := by
    induction l with | nil => rfl | cons q l ih => rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]; cases decide (F q.1) <;> simp [paid]
  simp only [e, sum_filter, ite_mul', show Icc 1 4 = {1, 2, 3, 4} from rfl]; clear e
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  by_cases o : st = 256 <;> (try subst o) <;> refine ⟨?_, ?_, ?_⟩ <;> rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] <;> simp only [Budget.weights, Fin.val_zero, List.getD_cons_zero, List.getD_cons_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_one, Fin.val_two] <;> both
theorem activations_eq (x : Account) : ((Budget.activations hw n i).map fun q => if q.1 = x.due then paid st b z q.2 else 0).sum =
    (if i = 0 ∧ x = .stage 1 then 4 * z width else 0) + cost st b z fun c => ((c.activations hw n (z width) i).map fun y => if y.1 = x then y.2 else 0).sum := by
  have s (k) : (Account.stage k).due = .stage k := rfl
  have m (k) : (Account.merge k).due = .merge k := rfl
  have e : (if i = 0 ∧ x = .stage 1 then 4 * z width else 0) = if Due.stage 1 = x.due then paid st b z (if i = 0 then [whole stream 4 [width]] else []) else 0 := by
    rw [← s, ← if_congr due_iff rfl rfl, if_congr (eq_comm (b := x)) rfl rfl]; by_cases o : i = 0 <;> simp [o, paid, lead, whole]
  rw [e, Budget.activations, List.map_cons, List.sum_cons]; congr 1; clear e
  simp only [ite_mul' (_ = x.due), due_iff (y := x)]; generalize x.due = u
  by_cases h : n < 2 <;> simp only [cost, Component.activations, List.map_cons, lag_due, s, m, long_eq, h, not_true, not_false_iff, if_true, if_false, true_and, false_and] <;> both
end
variable {S : Scheme} {layer : List Value} {st : ℕ}
theorem has_lead (k) : (Cost.has S st layer k).toNat = lead st (fun k => (Cost.has S st layer k).toNat) k := by
  have a := @absent layer "Attention"; have b := @absent layer "Mamba2"
  have e1 : Cost.block = block := rfl; have e2 : Cost.plain = setting := rfl
  cases k <;> (try rfl) <;> simp only [lead, Cost.has, Cost.causal, e1, e2] <;> cases S <;> (try rfl) <;> by_cases o : st = 256 <;>
  rcases Bool.eq_false_or_eq_true (layer.any (·.isNode "Attention")) with x | x <;> rcases Bool.eq_false_or_eq_true (layer.any (·.isNode "Mamba2")) with y | y <;> (try rw [a x]) <;> (try rw [b y]) <;> simp [o, x, y, none_is, none_word]
theorem components_eq (d p) (f : Component → ℕ) : ((components S layer p st).map f).sum = cost st (fun k => (Cost.has S st layer k).toNat) (Cost.steps S st layer d p) f := by
  have e (t : Bool) (c) : ((if t then [c] else []).map f).sum = t.toNat * f c := by cases t <;> simp
  have e1 : Cost.block = block := rfl; have e2 : Cost.plain = setting := rfl; have e3 : Cost.size = size := rfl; have e4 : Cost.dense = denseTiles := rfl
  cases S <;> simp only [components, List.map_append, List.sum_append, e, cost, Cost.has, Cost.steps, Cost.causal, Cost.hidden, isCausal, e1, e2, e3, e4, reduceCtorEq, false_and, true_and, decide_false, Bool.decide_eq_true, Bool.toNat_false,
    zero_mul, add_zero, zero_add, if_true, if_false, List.map_nil, List.sum_nil]
variable {M : Model} {Λ : ℕ} {p : ℕ → ℕ}
theorem paid_eq (i) (l : List Budget.Cost) : (l.map (·.at (M.counts st p) i)).sum = paid st (fun k => (Cost.has M.scheme st (M.blocks i) k).toNat) (Cost.steps M.scheme st (M.blocks i) M.width.most (p i)) l := by
  unfold paid; congr 2; funext x; rw [← has_lead, Budget.Cost.at, ite_mul', Bool.decide_eq_true]; simp only [up_eq]; rfl
theorem sum_flat {α β} (l : List α) (f : α → List β) (g : β → ℕ) : ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by induction l <;> simp [*]
theorem sum_kept {α} (l : List α) (P : α → Prop) [DecidablePred P] (g : α → ℕ) : ((l.filter (P ·)).map g).sum = (l.map fun x => if P x then g x else 0).sum := by
  induction l with | nil => rfl | cons x l ih => by_cases h : P x <;> simp [*]
theorem near {hw n i} : ∀ q ∈ Budget.activations hw n i, match q.1 with | .stage s => 1 ≤ s ∧ s ≤ i + 6 | .merge u => u ≤ i / 4 := by
  simp only [Budget.activations, Budget.lag, List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> (try split_ifs) <;> (try dsimp only) <;> omega
theorem holds_iff : ∀ x : Requirement, ¬(x matches .causal_layer _) → ((∀ l ∈ Budget.lines Λ (Cost.numbers x.written), l.sum (M.counts st p) ≤ l.most) ↔ x.Holds M Λ st p)
  | .causal_layer _, h => (h rfl).elim
  | .causal_heads bound, _ => by
    rw [show Cost.numbers (Requirement.causal_heads bound).written = [2, bound] from rfl]
    have e (i) : ([(i, Budget.whole .causal 4 Budget.heads), (i, Budget.whole .attention 4 Budget.heads)].map fun q => q.2.at (M.counts st p) q.1).sum = _ := (paid_eq i [_, _]).trans ((heads_eq ..).trans (components_eq ..).symm)
    simp only [Budget.lines, Budget.Line.sum, Requirement.Holds, List.forall_mem_map, List.mem_range, sum_flat, sum_kept, e, sum_filter]
    refine ⟨fun h u => ?_, fun h u _ => h u⟩
    by_cases k : u < (Λ + 3) / 4; · exact h u k
    rw [sum_eq_zero fun i m => if_neg (by have := mem_range.1 m; omega)]; exact Nat.zero_le _
  | .weights pair last, _ => by
    rw [show Cost.numbers (Requirement.weights pair last).written = [1, pair 0, pair 1, pair 2, last 0, last 1, last 2] from rfl]
    have e (u) (m : Fin 3) : Budget.Line.sum ⟨(List.range Λ).flatMap fun i => ((Budget.weights.getD m []).filter fun q => max ((i + q.1) / 2) 1 = u).map (i, ·.2), 0⟩ (M.counts st p) =
        ∑ i ∈ range Λ, ∑ l ∈ Icc 1 4 with max ((i + l) / 2) 1 = u, ((components M.scheme (M.blocks i) (p i) st).map (·.weights (M.width.most / 512) l m)).sum := by
      rw [Budget.Line.sum, sum_flat]; refine sum_congr (s₁ := range Λ) rfl fun i _ => ?_
      simp only [components_eq M.width.most]; refine .trans ?_ ((paid_eq i _).trans (weights_eq _ _ _ (fun l => max ((i + l) / 2) 1 = u) m)); rw [List.map_map, List.map_map]; rfl
    rw [Budget.lines, show Budget.weights = [Budget.weights.getD (0 : Fin 3) [], Budget.weights.getD (1 : Fin 3) [], Budget.weights.getD (2 : Fin 3) []] from rfl]
    simp only [Requirement.Holds, ← e, List.zip_cons_cons, List.zip_nil_left, List.forall_mem_flatMap, List.forall_mem_cons, List.forall_mem_map, List.mem_range'_1, mem_Icc, Fin.forall_fin_succ, IsEmpty.forall_iff, List.not_mem_nil, implies_true, and_true,
      Nat.lt_one_add_iff]
    exact ⟨fun h u k => ⟨h.1 u k, h.2.1 u k, h.2.2 u k⟩, fun h => ⟨fun u k => (h u k).1, fun u k => (h u k).2.1, fun u k => (h u k).2.2⟩⟩
  | .activations hw n bound tail checks stats merge, _ => by
    rw [show Cost.numbers (Requirement.activations hw n bound tail checks stats merge).written = [0, hw, n, bound, tail 0, tail 1, tail 2, checks, stats, merge.getD 0] by cases merge <;> rfl]
    generalize a : (fun u => ((Budget.dueAt Λ hw n u).map fun q => q.2.at (M.counts st p) q.1).sum) = A
    have e (x : Account) : ∑ i ∈ range Λ, ((if i = 0 ∧ x = .stage 1 then 4 * (M.width.most / 512) else 0) + ((components M.scheme (M.blocks i) (p i) st).map fun c =>
        ((c.activations hw n (M.width.most / 512) i).map fun y => if y.1 = x then y.2 else 0).sum).sum) = A x.due := by
      rw [← congrFun a _, Budget.dueAt, sum_flat]; refine sum_congr (s₁ := range Λ) rfl fun i _ => ?_
      rw [components_eq M.width.most, sum_flat, sum_kept]; refine (activations_eq _ _ (Cost.steps M.scheme st (M.blocks i) M.width.most (p i)) hw n i x).symm.trans ?_; simp only [← paid_eq, List.map_map]; rfl
    have z (u) (h : ∀ i < Λ, ∀ q ∈ Budget.activations hw n i, q.1 ≠ u) : A u = 0 := by
      rw [← congrFun a _, Budget.dueAt, List.flatMap_eq_nil_iff.2 fun i m => by rw [List.filter_eq_nil_iff.2 fun q k => by simpa using h i (List.mem_range.1 m) q k]; rfl]; rfl
    have s (u) (h : ¬(1 ≤ u ∧ u < 1 + (Λ + 5))) : A (.stage u) = 0 := z _ fun i l q k e => by have := near q k; rw [e] at this; dsimp only at this; omega
    have m (u) (h : ¬u < (Λ + 3) / 4) : A (.merge u) = 0 := z _ fun i l q k e => by have := near q k; rw [e] at this; dsimp only at this; omega
    have c (i) : ((Budget.checkpoints.map (i, ·)).map fun q => q.2.at (M.counts st p) q.1).sum = _ := (congrArg _ (List.map_map ..)).trans ((paid_eq i _).trans (checkpoints_eq ..))
    have r (i) : (((Budget.rowStats n).map (i, ·)).map fun q => q.2.at (M.counts st p) q.1).sum = _ := (congrArg _ (List.map_map ..)).trans ((paid_eq i _).trans (rowStats_eq ..))
    simp only [Requirement.Holds, e]
    simp only [Budget.lines, Budget.Line.sum, List.forall_mem_append, List.forall_mem_map, List.mem_range, List.mem_range'_1, congrFun a, c, r, Account.due, components_eq M.width.most]
    refine ⟨fun ⟨⟨⟨h, c⟩, r⟩, g⟩ => ?_, fun ⟨h, t, v, w, g, k⟩ => ⟨⟨⟨fun u _ => ?_, fun i l => (k i l).1⟩, fun i l => (k i l).2⟩, fun u _ => g u⟩⟩
    · have k (u) : A (.stage u) ≤ _ := (em _).elim (h u) fun o => (s u o).trans_le (Nat.zero_le _)
      refine ⟨fun u => (k u).trans ?_, (k _).trans ?_, (k _).trans ?_, fun u l => (k u).trans ?_, fun u => (em _).elim (g u) fun o => (m u o).trans_le (Nat.zero_le _), fun i l => ⟨c i l, r i l⟩⟩ <;> split_ifs <;> omega
    · have := h u; have := w u; split_ifs <;> subst_vars <;> omega
theorem shaped {line} (h : Cost.shaped line) : ∃ x : Requirement, line = x.written := by
  unfold Cost.shaped at h; split at h
  · rename_i a b c _ _ merge; rcases Bool.or_eq_true _ _ ▸ h with h | h
    · split at h; exacts [⟨.activations _ _ _ ![a, b, c] _ _ (some _), rfl⟩, nomatch h]
    · exact ⟨.activations _ _ _ ![a, b, c] _ _ none, by rw [of_decide_eq_true h]; rfl⟩
  · rename_i a b c d e f; exact ⟨.weights ![a, b, c] ![d, e, f], rfl⟩
  exacts [⟨.causal_heads _, rfl⟩, ⟨.causal_layer _, rfl⟩, nomatch h]
theorem isNode_eq (x : Requirement) : x.written.isNode "causal_layer" = (x matches .causal_layer _) := by cases x <;> rfl
theorem hybrid_holds (h : M.scheme = .hybrid) (q) (x : Requirement) : x.Holds M Λ st p = x.Holds M Λ st q := by unfold Requirement.Holds; rw [h]; rfl
theorem keeps_iff (l : List Requirement) : M.KeepsAll Λ st (l.map (·.written)) ↔ ∃ p, ∀ x ∈ l, x.Holds M Λ st p ∧
    (x matches .causal_layer _ ∨ M.scheme = .hybrid ∨ ∀ i < Λ, p i ∈ Icc 1 4 ∧ ∃ g ≤ 64, denseTiles (M.blocks i) = p i * g) := by
  have k (p) : Budget.Keeps Λ (Cost.bounds (l.map (·.written))) (M.counts st p) ↔ ∀ x ∈ l, ¬(x matches .causal_layer _) → x.Holds M Λ st p := by
    simp only [Budget.Keeps, Cost.bounds, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_filter, isNode_eq, Bool.not_eq_true', ← Bool.not_eq_true]
    exact forall₃_congr fun x _ => holds_iff x
  have b : Cost.bounds (l.map (·.written)) ≠ [] ↔ ∃ x ∈ l, ¬(x matches .causal_layer _) := by simp [Cost.bounds, isNode_eq]
  have s (h : M.scheme ≠ .hybrid) (i q) : q ∈ Cost.partings M.scheme (M.blocks i) ↔ q ∈ Icc 1 4 ∧ ∃ g ≤ 64, denseTiles (M.blocks i) = q * g := by
    rw [Cost.partings, if_neg h, show Cost.dense = denseTiles from rfl, List.mem_filter, decide_eq_true_iff, mem_Icc]
    refine and_congr_left_iff.2 (fun _ => by simp; omega) |>.trans (and_congr_right fun o => ⟨fun e => ⟨_, e.2, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e.1)).symm⟩, fun ⟨g, c, e⟩ => ?_⟩)
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ o.1]; exact ⟨rfl, c⟩
  have c (p) : (∀ line ∈ l.map (·.written), line.isNode "causal_layer" → let n := (line.field "group").number; ∀ g < M.depth / n, ∃ j < n, Cost.causal (M.blocks (n * g + j))) ↔ ∀ x ∈ l, (x matches .causal_layer _) → x.Holds M Λ st p := by
    rw [List.forall_mem_map]; refine forall₂_congr fun x _ => ?_; rw [isNode_eq]; cases x <;> first | rfl | exact ⟨fun _ => nofun, fun _ => nofun⟩
  rw [Model.KeepsAll, b]; simp only [k]
  refine ⟨fun ⟨h, t⟩ => ?_, fun ⟨p, h⟩ => ⟨fun ⟨x, m, o⟩ => ?_, (c p).2 fun x m _ => (h x m).1⟩⟩
  · by_cases o : ∃ x ∈ l, ¬(x matches .causal_layer _)
    · obtain ⟨p, a, h⟩ := h o
      exact ⟨p, fun x m => ⟨(em _).elim ((c p).1 t x m) (h x m), .inr ((em _).imp_right fun y i j => (s y i _).1 (a i j))⟩⟩
    · exact ⟨0, fun x m => have := not_not.1 fun y => o ⟨x, m, y⟩; ⟨(c 0).1 t x m this, .inl this⟩⟩
  · by_cases y : M.scheme = .hybrid
    · exact ⟨fun _ => 1, fun i _ => by simp [Cost.partings, y], fun x m _ => hybrid_holds y _ x ▸ (h x m).1⟩
    · exact ⟨p, fun i j => (s y i _).2 ((((h x m).2.resolve_left o).resolve_left y) i j), fun x m _ => (h x m).1⟩
theorem step_eq (spec : Spec) : expertStep spec = spec.step := by
  refine if_congr (and_congr ?_ ?_) rfl rfl
  · simp only [ne_eq, List.eq_nil_iff_forall_not_mem, List.mem_flatMap, Model.valuesOf, List.mem_eraseDups, List.foldl]
  · simp only [List.all_eq_true, List.forall_mem_flatMap, Model.valuesOf, List.mem_eraseDups, List.forall_mem_map, List.foldl]
    refine forall₄_congr fun _ _ x _ => ?_; generalize (x.field "expert").field "hidden" = y
    split <;> simp_all [Value.integer]
theorem meets_nil {spec : Spec} {family : Model} (h : family.requires ++ spec.requires = []) : Meets M spec family := ⟨[], 0, h, nofun⟩
theorem Meets.affords {spec : Spec} {family : Model} : Meets M spec family → spec.Affords family M := fun ⟨l, p, e, k⟩ _ => by rw [Spec.Requires, e, ← step_eq]; exact (keeps_iff l).2 ⟨p, k⟩
/-- **KL/EvalRequire's requirements are those that the programs test**, on lines of the language's shape. -/
theorem meets_iff {spec : Spec} {family : Model} (h : (family.requires ++ spec.requires).all Cost.shaped) : spec.Affords family M ↔ Meets M spec family := by
  refine ⟨fun k => ?_, Meets.affords⟩
  by_cases o : family.requires ++ spec.requires = []; · exact meets_nil o
  unfold Meets; rw [step_eq]; unfold Spec.Affords Spec.Requires at k; generalize family.requires ++ spec.requires = lines at *
  obtain ⟨l, rfl⟩ : ∃ l : List Requirement, lines = l.map (·.written) := by
    have := List.all_eq_true.1 h; clear * - this
    induction lines with
    | nil => exact ⟨[], rfl⟩
    | cons x _ ih => obtain ⟨l, rfl⟩ := ih fun y m => this y (.tail _ m); obtain ⟨y, rfl⟩ := shaped (this x (.head _)); exact ⟨y :: l, rfl⟩
  obtain ⟨p, k⟩ := (keeps_iff l).1 (k o); exact ⟨l, p, rfl, k⟩
theorem meets_iff_shaped {spec : Spec} {family : Model} : Meets M spec family ↔ (family.requires ++ spec.requires).all Cost.shaped ∧ spec.Affords family M := by
  refine ⟨fun h => ⟨?_, h.affords⟩, fun h => (meets_iff h.1).1 h.2⟩
  obtain ⟨l, -, e, -⟩ := h; rw [e, List.all_map, List.all_eq_true]; rintro (⟨_, _, _, _, _, _, _ | _⟩ | _ | _ | _) - <;> rfl
open Walk in
/-- The same for a spec whose lines a frame takes. -/
theorem meets_iff_of_budgets {spec : Spec} {family b} (h : spec.budgets = .ok b) (m : family ∈ spec.families) : spec.Affords family M ↔ Meets M spec family := by
  obtain ⟨_, a, -⟩ := bind_ok h; replace a := forM_ok a family m
  iterate 5 obtain ⟨_, -, a⟩ := bind_ok a
  exact meets_iff (need_ok a)
end KL.Eval.Require
