-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Definitions along a line through the words. -/
import Protocol.Hiding.Rerun
import KL.Algebra
namespace Readable
open KL Function Polynomial Finset
variable {F : Type} [CommRing F] {ρ : Coins F} {d : DegreeOf} {n m : ℕ} {f g : F → F}

/-- A polynomial function of at most this degree. -/
def OfDegree (n : ℕ) (f : F → F) : Prop := ∃ p : F[X], p.natDegree ≤ n ∧ ∀ t, f t = p.eval t
namespace OfDegree
theorem const (c : F) : OfDegree n fun _ => c := ⟨C c, by simp, by simp⟩
theorem mono (h : OfDegree n f) (le : n ≤ m) : OfDegree m f := h.imp fun _ h => ⟨h.1.trans le, h.2⟩
theorem add : OfDegree n f → OfDegree n g → OfDegree n fun t => f t + g t
  | ⟨p, a, b⟩, ⟨q, c, e⟩ => ⟨p + q, natDegree_add_le_of_degree_le a c, by simp [b, e]⟩
theorem mul : OfDegree n f → OfDegree m g → OfDegree (n + m) fun t => f t * g t
  | ⟨p, a, b⟩, ⟨q, c, e⟩ => ⟨p * q, natDegree_mul_le_of_le a c, by simp [b, e]⟩
theorem pow (k) : OfDegree n f → OfDegree (n * k) fun t => f t ^ k
  | ⟨p, a, b⟩ => ⟨p ^ k, natDegree_pow_le_of_le k a |>.trans_eq (mul_comm ..), by simp [b]⟩
theorem added {ι : Type} {s : Finset ι} {f : ι → F → F} (h : ∀ i ∈ s, OfDegree n (f i)) : OfDegree n fun t => ∑ i ∈ s, f i t := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons a s _ ih => simpa only [sum_cons] using (h a (mem_cons_self ..)).add (ih fun i m => h i (mem_cons_of_mem m))
theorem line (a b : F) : OfDegree 1 fun t => a + t * b := (const a).add (mul (m := 0) ⟨X, natDegree_X_le, by simp⟩ (const b))
end OfDegree

/-- Arrays along a line, of the degrees d. -/
def DegreeOf.Bounds (d : DegreeOf) (σ : F → Leaves F) : Prop := ∀ i l, OfDegree (d.getD i 0) (σ · i l)
theorem DegreeOf.Bounds.body {σ : F → Leaves F} (h : d.Bounds σ) (vs body l) : OfDegree (d.body body) fun t => bodyVal (σ t) ρ vs [] body l := by
  have prod (fs : List Factor) e (he : Ok e) : OfDegree (fs.map d.factor).sum fun t => prodF (σ t) ρ fs e := by
    induction fs with
    | nil => exact .const 1
    | cons x fs ih =>
      refine OfDegree.mul (f := fun t => x.1.val (σ t) ρ _) ?_ ih
      obtain ⟨id | id | _ | _ | _ | _, args⟩ := x
      · exact h ..
      · cases args with
        | nil => simpa [Head.val] using OfDegree.const 1
        | cons a args => exact ((h ..).pow _).mono (Nat.mul_le_mul_left _ (a.val_le he))
      all_goals exact .const _
  have all {n} (vs : List Var) (f : F → Env → F) (a : ∀ e, Ok e → OfDegree n (f · e)) : ∀ e, Ok e → OfDegree n fun t => sumOver vs (f t) e := by
    induction vs with
    | nil => exact a
    | cons v vs ih => exact fun e he => .added fun i m => ih _ (he.update (Nat.le_of_lt_succ (mem_range.1 m)))
  unfold bodyVal clip; split; swap; · exact .const 0
  have ok : Ok (envAt vs l) := ok_envAt ‹_›
  induction body with
  | nil => exact .const 0
  | cons x body ih =>
    exact OfDegree.add (((OfDegree.const (n := 0) _).mul (all _ _ (prod _) _ ok)).mono (by simp [DegreeOf.body])) (ih.mono (le_max_right ..))

/-- The arrays after these definitions have run again. -/
def rerun (ρ : Coins F) (l : List Definition) (σ : Leaves F) : Leaves F := l.foldl (fun σ q => update σ q.1 (bodyVal σ ρ q.2.1 [] q.2.2)) σ
theorem DegreeOf.Bounds.rerun {steps} {σ : F → Leaves F} (h : d.Bounds σ) :
    (dependent steps d).2.Bounds fun t => rerun ρ (dependent steps d).1 (σ t) := by
  fun_induction dependent steps d generalizing σ
  · exact h
  · rename_i ih; exact ih h
  · rename_i id _ _ _ _ u _ ih
    refine ih (σ := fun t => update (σ t) id _) fun i l => ?_
    rw [Std.HashMap.getD_insert]; split
    · cases eq_of_beq ‹_›; simpa using h.body ..
    · simpa [update_of_ne (show i ≠ id by rintro rfl; simp at *)] using h i l
  · rename_i ih; exact ih h
theorem mem_dependent {steps q} (h : q ∈ (dependent steps d).1) : .define q.1 q.2.1 q.2.2 ∈ steps := by
  fun_induction dependent steps d <;> simp_all; exact h.imp (by rintro rfl; simp) ‹_›
theorem rerun_same {l : List Definition} {τ : Leaves F} (h : ∀ q ∈ l, τ q.1 = bodyVal τ ρ q.2.1 [] q.2.2) : rerun ρ l τ = τ :=
  List.foldlRecOn (motive := (· = τ)) l _ rfl fun _ e q m => by rw [e, ← h q m, update_eq_self]
/-- Φ has the value y at w, and this degree along lines. -/
def Along (n : ℕ) (w y : List ℕ → F) (Φ : (List ℕ → F) → List ℕ → F) : Prop :=
  Φ w = y ∧ ∀ (a b : List ℕ → F) l, OfDegree n fun t => Φ (fun j => a j + t * b j) l
theorem Along.clip {w y Φ a b} (h : Along (F := F) n w y Φ) (boxed : clip a w = w) : Along n w (clip b y) fun x => clip b (Φ (clip a x)) := by
  refine ⟨by simp only [boxed, h.1], fun u v l => ?_⟩
  have this (t : F) : KL.clip a (fun j => u j + t * v j) = fun j => KL.clip a u j + t * KL.clip a v j := funext fun j => by unfold KL.clip; split <;> simp
  simp only [this]; generalize KL.clip a u = u, KL.clip a v = v; unfold KL.clip; split; exacts [h.2 .., .const 0]
theorem free_reid (r : ℕ → ℕ) (t : KL.Term) : (t.reid r).free = t.free := by simp only [Term.free, Term.vars, Term.reid, varsOf, List.flatMap_map]; rfl
theorem ids_reid (r : ℕ → ℕ) (ts : List KL.Term) : ids (ts.map (.reid r)) = (ids ts).map r := by
  have this (h : Head) : (h.reid r).ids = h.ids.map r := by cases h <;> rfl
  simp [ids, Term.reid, List.flatMap_map, List.map_flatMap, this]
theorem along {steps} {τ : Leaves F} (h : ∀ id vs body, .define id vs body ∈ steps → τ id = bodyVal τ ρ vs [] body) (words y : ℕ) :
    let x := dependent steps {(words, 1)}; Along (x.2.getD y 0) (τ words) (τ y) fun w => rerun ρ x.1 (update τ words w) y := by
  refine ⟨by simp only [update_eq_self, rerun_same fun _ m => h _ _ _ (mem_dependent m)], fun w m => DegreeOf.Bounds.rerun (fun i l => ?_) _⟩
  obtain rfl | ne := eq_or_ne i words
  · simpa using OfDegree.line (w l) (m l)
  · simpa [update_of_ne ne] using OfDegree.const _
/-- A polynomial that vanishes at s if s is 0 or f is 0 at the inverse. -/
theorem OfDegree.turned {F : Type} [Field F] {f : F → F} (h : OfDegree n f) :
    ∃ q : F[X], q.natDegree ≤ n + 1 ∧ (q = 0 → f 0 = 0) ∧ ∀ s, (s ≠ 0 → f s⁻¹ = 0) → q.eval s = 0 := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨p.reverse * X, natDegree_mul_le_of_le ((reverse_natDegree_le p).trans a) natDegree_X_le, fun e => by simp_all, fun s u => ?_⟩
  obtain rfl | ne := eq_or_ne s 0; · simp
  let _ := invertibleOfNonzero (inv_ne_zero ne)
  have := (eval₂_reverse_eq_zero_iff (RingHom.id F) s⁻¹ p).2 (by simpa [b] using u ne)
  simp_all [eval₂_id]
/-- The coefficients from 1 on. -/
theorem OfDegree.coefs (h : OfDegree n f) : ∃ g : ℕ → F, ∀ t, f t = f 0 + ∑ k ∈ range n, g k * t ^ (k + 1) := by
  obtain ⟨p, a, b⟩ := h
  exact ⟨fun k => p.coeff (k + 1), fun t => by rw [b, b, eval_eq_sum_range' (Nat.lt_succ_of_le a), sum_range_succ', ← coeff_zero_eq_eval_zero]; simp [add_comm]⟩
end Readable
