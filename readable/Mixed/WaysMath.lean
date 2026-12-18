-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The brackets that the ways of a scan move. -/
import Direct.TensorForms
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Ways
open Function
variable {R : Type} [CommRing R] {f g h : Place → R} {l l' : Axes} {η : Place}
/-- f doesn't read these variables. -/
def Off (l : Axes) (f : Place → R) : Prop := ReadsOnly f (· ∉ l)
theorem Off.mul (a : Off l f) (b : Off l g) : Off l (f * g) := ReadsOnly.mul a b
theorem Off.sum (a : Off l f) (l') : Off l (sumOn l' f) := (ReadsOnly.sumOn a l').mono fun _ => And.left
theorem off_sum (l) (f : Place → R) : Off l (sumOn l f) := (ReadsOnly.sumOn (p := ⊤) (fun _ _ e => congrArg f (funext fun v => e v trivial)) l).mono fun _ => And.right
theorem push (a : Off l g) (f) : g * sumOn l f = sumOn l (g * f) := funext fun _ => (sumOn_mul a).symm
theorem push' (a : Off l g) (f) : sumOn l f * g = sumOn l (f * g) := by rw [mul_comm, push a, mul_comm]
theorem swap (l l') (f : Place → R) : sumOn l (sumOn l' f) = sumOn l' (sumOn l f) := funext fun _ => by
  rw [← sumOn_append, sumOn_perm List.perm_append_comm, sumOn_append]
theorem both (l l') (f : Place → R) : sumOn (l ++ l') f = sumOn l (sumOn l' f) := funext fun _ => sumOn_append
theorem plus (l) (f g : Place → R) : sumOn l (f + g) = sumOn l f + sumOn l g := funext fun _ => sumOn_add
/-- f under other names. -/
def by' (σ : Axis → Axis) (f : Place → R) : Place → R := fun η => f (η ∘ σ)
theorem by_mul (σ) : by' σ (f * g) = by' σ f * by' σ g := rfl
section
variable {P K : Axes}
theorem name_off {v} (n : v ∉ P) : newName P K v = v := (newName_cases P K v).resolve_right fun m => n (List.of_mem_zip m).1
theorem name_in {v} (n : newName P K v ∉ K) : newName P K v = v := (newName_cases P K v).resolve_right fun m => n (List.of_mem_zip m).2
theorem Off.same (a : Off P f) : by' (newName P K) f = f := funext fun _ => a _ _ fun _ n => congrArg _ (name_off n)
theorem Off.named (a : Off l f) (d : l.Disjoint K) : Off l (by' (newName P K) f) := fun _ _ e => a _ _ fun v n => e _ fun m =>
  n (name_in (d m) ▸ m)
theorem by_sum (d : l.Disjoint P) (d' : l.Disjoint K) : by' (newName P K) (sumOn l f) = sumOn l (by' (newName P K) f) := funext fun η => by
  have e : l.map (newName P K) = l := (List.map_congr_left fun v m => name_off (d m)).trans (List.map_id _)
  have := sumOn_rename (f := f) (l := l) (η := η) (p := ⊤) (newName P K) (fun _ _ e => congrArg f (funext fun v => e v trivial))
    (fun v m => by rw [name_off (d m)]) fun v m w _ u => by
      rw [name_off (d m)] at u; exact (name_in (u ▸ d' m)).symm.trans u
  rw [e] at this; exact this.symm
end
section
variable {a b c d : Axis} (n : [a, b, c, d].Nodup) (s : a.size = c.size ∧ b.size = d.size)
include n
theorem names : newName [a, b] [c, d] a = c ∧ newName [a, b] [c, d] b = d := by simp_all [newName, List.lookup_cons, eq_comm, beq_false_of_ne]
theorem off_named (f : Place → R) : Off [a, b] (by' (newName [a, b] [c, d]) f) := fun _ _ e => congrArg f <| funext fun v => e _ <| by
  intro m; have k := name_in (List.disjoint_of_nodup_append (l₁ := [a, b]) n m); rw [k] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m; have := names n; rcases m with rfl | rfl <;> simp_all
include s
/-- A sum over keys is one over positions. -/
theorem keys_positions (u : Off [a, b] f) (v : Off [c, d] g) :
    sumOn [c, d] (f * by' (newName [a, b] [c, d]) g) = sumOn [a, b] (by' (newName [c, d] [a, b]) f * g) := funext fun η => by
  have n' : [c, d, a, b].Nodup := by simp_all [eq_comm]
  have x := names n; have y := names n'
  have := sumOn_rename (l := [a, b]) (η := η) (newName [a, b] [c, d]) ((off_named n' f).mul v) (by simp [x, s]) fun z m w p e => by
    by_cases k : w ∈ [a, b]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m k
      have : c ≠ d := by simp_all
      rcases m with rfl | rfl <;> rcases k with rfl | rfl <;> first | rfl | exact absurd (by rwa [x.1, x.2] at e) this | exact absurd (by rwa [x.1, x.2] at e) this.symm
    · rw [name_off k] at e; exact absurd (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> simp [e, x]) p
  rw [off_sum [a, b] _ (η ∘ newName [a, b] [c, d]) η fun _ m => congrArg η (name_off m), List.map, List.map, x.1, x.2] at this
  refine Eq.trans (congrFun (congrArg _ (funext fun ξ => congrArg (· * _) (u _ _ fun z m => ?_))) η) this
  by_cases k : z ∈ [c, d]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at k; rcases k with rfl | rfl <;> simp [x, y]
  · simp [name_off k, name_off m]
end
/-- f where the variable has this index. -/
def at' (e : Axis) (n : ℕ) (f : Place → R) : Place → R := fun η => f (update η e n)
theorem at_mul (e n) : at' e n (f * g) = at' e n f * at' e n g := rfl
theorem Off.at (a : Off l f) (e n) : Off l (at' e n f) := fun η ξ u => a _ _ fun v m => by
  by_cases k : v = e <;> simp [k, u v m]
theorem off_at (e n) : Off [e] (at' e n f) := fun η ξ u => congrArg f <| funext fun v => by
  by_cases k : v = e <;> simp [k]; exact u v (by simpa)
theorem Off.at_eq {e} (a : Off [e] f) (n) : at' e n f = f := funext fun _ => ReadsOnly.update a (by simp) n
theorem sum_picked {e : Axis} {n} (lt : n < e.size) : sumOn [e] (fun η => if index [e] η = n then f η else 0) = at' e n f := funext fun η => by
  simp [sumOn, index, at', lt]
theorem at_sum {e n} (m : e ∉ l) : at' e n (sumOn l f) = sumOn l (at' e n f) := by
  induction l with
  | nil => rfl
  | cons v l ih => funext η; simp only [List.mem_cons, not_or] at m; simp only [at', sumOn, ← ih m.2, update_comm m.1]

theorem folded {e : Axis} {n} (lt : n < e.size) (m : e ∉ l) (a : Off [e] f) :
    sumOn [e] ((fun η => if index [e] η = n then 1 else 0) * g * sumOn l (f * h)) = at' e n g * sumOn l (f * at' e n h) := by
  rw [show f * at' e n h = at' e n (f * h) by rw [at_mul, a.at_eq], ← at_sum m, ← at_mul, ← sum_picked lt]; congr; funext η; simp
variable {P K C M S : Axes} {E : (Place → R) → Place → R} {x b c p q u k m o w z s y D : Place → R}
theorem by_heads (d : C.Disjoint P ∧ C.Disjoint K) (fP : Off P f) (fK : Off K f) (gC : Off C g) (qC : Off C q) (kC : Off C k) (pC : Off C p) :
    sumOn C (f * g * (q * sumOn K (p * by' (newName P K) x) + k * x)) =
      q * (g * sumOn K (p * by' (newName P K) (sumOn C (f * x)))) + g * k * sumOn C (f * x) := by
  rw [by_sum d.1 d.2, by_mul, fP.same, push pC, ← swap, push gC, push qC, push (gC.mul kC), ← plus, mul_left_comm p, ← push fK]
  congr 1; ring
theorem by_states (oS : Off S o) (oM : Off M o) (cK : Off K c) (cM : Off M c) (mK : Off K m) (mS : Off S m) (pS : Off S p) (xS : Off S x) :
    sumOn M (m * o * sumOn K (p * sumOn S (c * b) * x)) = sumOn S (o * sumOn (K ++ M) (m * p * (x * b)) * c) := by
  rw [push pS, push' xS, swap K, push (mS.mul oS), swap M, both, swap K, push oM, push' cM]
  congr 2; rw [mul_assoc o, push' cK, mul_comm m, mul_assoc o, push mK]; congr 2; ring
theorem by_keys {a a' d d' : Axis} (n : [a, a', d, d'].Nodup) (z : a.size = d.size ∧ a'.size = d'.size) (e : S.Disjoint [a, a'] ∧ S.Disjoint [d, d'])
    (sP : Off [a, a'] s) (sK : Off [d, d'] s) (sM : Off M s) (qS : Off S q) (qK : Off [d, d'] q) (qM : Off M q)
    (oP : Off [a, a'] o) (oM : Off M o) (mP : Off [a, a'] m) (mK : Off [d, d'] m) (wS : Off S w)
    (yK : Off [d, d'] y) (bK : Off [d, d'] b) (oS : Off S o) (mS : Off S m) (yS : Off S y) :
    sumOn [a, a'] (sumOn S (s * (q * o) * sumOn ([d, d'] ++ M) (m * w * by' (newName [a, a'] [d, d']) (y * b)))) =
      sumOn M (sumOn [a, a'] (o * m * (by' (newName [d, d'] [a, a']) (sumOn [a, a'] (q * w)) * (y * sumOn S (s * b))))) := by
  have yP := off_named n y; have bP := off_named n b; replace yS := yS.named (P := [a, a']) e.2
  rw [← push (oP.mul mP), ← keys_positions n z (off_sum _ _) (yK.mul ((sK.mul bK).sum S)), by_mul, by_mul, by_sum e.1 e.2, by_mul, sP.same]
  generalize by' _ y = y at *; generalize by' _ b = b at *; generalize [a, a'] = P at *; generalize [d, d'] = K at *
  rw [push' (yP.mul ((sP.mul bP).sum S)), push yS, push (qS.mul wS), swap K P, swap K S, push (oP.mul mP), push (oS.mul mS), swap M P, swap M S,
    both, swap K M, push (sM.mul (qM.mul oM))]
  congr 3
  rw [show s * (q * o) = o * (q * s) by ring, mul_assoc o, mul_assoc o, push (qK.mul sK), push mK]; congr 2; ring
theorem by_keys' {a a' d d' : Axis} (eP : P = [a, a']) (eK : K = [d, d']) (n : (P ++ K).Nodup) (z : a.size = d.size ∧ a'.size = d'.size)
    (e : S.Disjoint P ∧ S.Disjoint K) (sP : Off P s) (sK : Off K s) (sM : Off M s) (qS : Off S q) (qK : Off K q) (qM : Off M q)
    (oP : Off P o) (oM : Off M o) (mP : Off P m) (mK : Off K m) (wS : Off S w)
    (yK : Off K (c * u * x)) (bK : Off K b) (oS : Off S o) (mS : Off S m) (yS : Off S (c * u * x)) :
    sumOn M (sumOn P (o * m * c * by' (newName K P) (sumOn P (q * w)) * x * (u * sumOn S (s * b)))) =
      sumOn P (sumOn S (s * (q * o) * sumOn (K ++ M) (m * (w * by' (newName P K) (c * u)) * by' (newName P K) (x * b)))) := by
  subst eP eK
  refine Eq.trans ?_ ((by_keys n z e sP sK sM qS qK qM oP oM mP mK wS yK bK oS mS yS).symm.trans ?_)
  · congr 2; ring
  · congr 4; simp only [by_mul]; ring
end Readable.Direct.Ways
